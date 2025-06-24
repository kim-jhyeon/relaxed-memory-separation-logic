From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.lock Require Import code_peterson spec_peterson.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.

(* Type of states synchronized by SC fence, appearing in the SC protocol (§4.2) *)
Record HistFence_type :=
  mkHistFence {
    (* Observation of flag locations *)
    flag_obs : list nat;
    (* Observation of yield location *)
    yield_obs : time;
  }.
Global Instance HistFence_type_inhabited : Inhabited HistFence_type := populate (mkHistFence inhabitant inhabitant).
Global Instance HistFence_type_dec_eq : EqDecision HistFence_type.
Proof. solve_decision. Qed.
Global Instance HistFence_type_countable : Countable HistFence_type.
Proof.
  apply (inj_countable'
    (λ o, encode (o.(flag_obs), o.(yield_obs)))
    (λ x,
        match decode x with
        | Some x => mkHistFence x.1 x.2
        | None => inhabitant
        end)).
  intros x. rewrite decode_encode. simpl. destruct x. done.
Qed.

Record YieldMsg_type :=
  mkYieldMsg {
    (* Timestamp of specific message *)
    v_time : time;
    (* Upper bound of message view *)
    v_view : view;
  }.
Global Instance YieldMsg_type_inhabited : Inhabited YieldMsg_type := populate (mkYieldMsg inhabitant inhabitant).
Global Instance YieldMsg_type_dec_eq : EqDecision YieldMsg_type.
Proof. solve_decision. Qed.
Global Instance YieldMsg_type_countable : Countable YieldMsg_type.
Proof.
  apply (inj_countable'
    (λ o, encode (o.(v_time), o.(v_view)))
    (λ x,
        match decode x with
        | Some x => mkYieldMsg x.1 x.2
        | None => inhabitant
        end)).
  intros x. rewrite decode_encode. simpl. destruct x. done.
Qed.

Class petersonG Σ := PetersonG {
  #[local] peterson_omoG :: omoGeneralG Σ;
  #[local] peterson_aolG :: appendOnlyLocG Σ;
  #[local] peterson_fence_histG :: mono_listG HistFence_type Σ;
  #[local] peterson_gnameG :: ghost_mapG Σ nat (gname * gname * gname * gname * gname);
  #[local] peterson_wrG :: mono_listG event_id Σ;
  #[local] peterson_ownerG :: ghost_varG Σ bool;
  #[local] peterson_yield_monoG :: mono_listG YieldMsg_type Σ;
}.

Definition petersonΣ : gFunctors := #[
  omoGeneralΣ;
  appendOnlyLocΣ;
  mono_listΣ HistFence_type;
  ghost_mapΣ nat (gname * gname * gname * gname * gname);
  mono_listΣ event_id;
  ghost_varΣ bool;
  mono_listΣ YieldMsg_type
].

Global Instance subG_petersonΣ {Σ} : subG petersonΣ Σ → petersonG Σ.
Proof. solve_inG. Qed.

Section proof_peterson.
Context `{!noprolG Σ, !atomicG Σ, !petersonG Σ}.
Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Definition ptN : namespace := nroot .@ "peterson".

Implicit Types
  (γg γfen γi γo γy γgy : gname) (l : loc) (i : nat) (Vi : view)
  (Hfen : list HistFence_type) (hfen : HistFence_type)
  (Ymsg : list YieldMsg_type) (ymsg : YieldMsg_type)
  (ζ : absHist) (ti : time)
.

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* Observation of flag message view of all messages with value 0 *)
Definition FlagMsgViewObs (γl : gname) (esl : list event_id) : vProp :=
  [∗ list] el ∈ esl,
    ∃ eVl (n : nat) V,
      OmoEinfo γl el eVl ∗ ⌜ loc_event_msg eVl.(type) = (#n, V) ⌝ ∗
      match n with
      | 0 => ⊒V
      | S _ => emp
      end.

(* Inv 1: Values are either 0 or 1 *)
(* Inv 2: Message view grows monotonically between all messages with value 0 *)
Definition AllFlagMsgs (γl γwl : gname) (esl : list event_id) : vProp :=
  [∗ list] gen↦el ∈ esl,
    ∃ eVl (n : nat) V,
      OmoEinfo γl el eVl ∗ ⌜ loc_event_msg eVl.(type) = (#n, V) ∧ (0 ≤ n ≤ 1) ⌝ ∗
      match n with
      | 0 =>
          ∃ esl',
            ⎡ mono_list_lb_own γwl esl' ⎤ ∗ ⌜ gen ≤ length esl' ⌝ ∗
            @{V} FlagMsgViewObs γl (take gen esl')
      | S _ => emp
      end
  .

Definition AllGlobalYieldMsgs γi ti ζ i : vProp :=
  [∗ map] t↦m ∈ ζ,
    if decide (t = ti)
    then emp
    else
      ∃ (j : nat) V γb' γsb' γwb' γyb' γfb' yidx,
        (* Yield message `j` is either me `i` or the opposite party `1 - i` *)
        ⌜ m = (#j, V) ∧ (j = i ∨ j = (1 - i)) ⌝ ∗
        ⎡ j ↪[γi]□ (γb', γsb', γwb', γyb', γfb') ⎤ ∗
        ⎡ mono_list_idx_own γyb' yidx (mkYieldMsg t V) ⎤.

Definition YieldMsgViewObs Ymsg : vProp :=
  [∗ list] ymsg ∈ Ymsg, ⊒ymsg.(v_view).

Definition YieldMsgInv l γgy γv Ymsg (j : nat) : vProp :=
  [∗ list] gen↦ymsg ∈ Ymsg,
    ∃ Ymsg',
      ⎡ mono_list_lb_own γv Ymsg' ⎤ ∗ ⌜ gen ≤ length Ymsg' ⌝ ∗
      (* 1. Timestamps monotonically increase *)
      ⌜ ∀ gen' ymsg', take gen Ymsg' !! gen' = Some ymsg' → (ymsg'.(v_time) ≤ ymsg.(v_time))%positive ⌝ ∗
      (* 2. Views monotonically increase *)
      @{ymsg.(v_view)} YieldMsgViewObs (take gen Ymsg') ∗
      (* 3. This yield message actually exists in yield location's history *)
      (∃ Vb V, @{Vb} (l >> 2) sn⊒{γgy} {[ymsg.(v_time) := (#j, V)]} ∗ ⌜ V ⊑ ymsg.(v_view) ⌝).

Definition LastReleasedBy γfen γi Vb j : vProp :=
  ∃ (γa' γsa' γwa' γya' γfa' γb' γsb' γwb' γyb' γfb' : gname) fidx₁ fidx₂ (hfen₁ hfen₂ : HistFence_type)
      gena ea ea' eVa eVa' yidxa ymsga,
    ⎡ j ↪[γi]□ (γa', γsa', γwa', γya', γfa') ⎤ ∗
    ⎡ (1 - j) ↪[γi]□ (γb', γsb', γwb', γyb', γfb') ⎤ ∗

    (* Last owner `j` acquired the mutex by `fidx₁`th and `fidx₂`th fence *)
    ⎡ mono_list_idx_own γfen fidx₁ hfen₁ ⎤ ∗ ⎡ mono_list_idx_own γfen fidx₂ hfen₂ ⎤ ∗ ⌜ fidx₁ < fidx₂ ⌝ ∗

    (* `j` released its flag message 1 by `fidx₁`th fence *)
    ⌜ hfen₁.(flag_obs) !! j = Some gena ⌝ ∗
    ⎡ mono_list_idx_own γwa' gena ea ⎤ ∗
    OmoEinfo γa' ea eVa ∗ ⌜ (loc_event_msg eVa.(type)).1 = #1%nat ⌝ ∗

    (* `j` wrote flag message 0 that releases view of `P` when releasing the mutex *)
    ⎡ mono_list_idx_own γwa' (gena + 1)%nat ea' ⎤ ∗
    OmoEinfo γa' ea' eVa' ∗ ⌜ loc_event_msg eVa'.(type) = (#0%nat, Vb) ⌝ ∗

    (* `j` wrote `j` in yield location between the two fences,
       and it will write yield messages with message view at least `Vb` from now on *)
    ⎡ mono_list_idx_own γya' yidxa ymsga ⎤ ∗
    ⌜ (hfen₁.(yield_obs) < ymsga.(v_time) ≤ hfen₂.(yield_obs))%positive ∧ ymsga.(v_view) = Vb ⌝ ∗

    (* `j` was able to either (1) read 0 from opposite party's flag or (2) read `1 - j` from yield location *)
    ( (* Case 1 *)
      (∃ genb genb' eb eVb,
          ⌜ hfen₂.(flag_obs) !! (1 - j) = Some genb ∧ genb ≤ genb' ⌝ ∗
          ⎡ mono_list_idx_own γwb' genb' eb ⎤ ∗
          OmoEinfo γb' eb eVb ∗ ⌜ (loc_event_msg eVb.(type)).1 = #0%nat ⌝)
    ∨ (* Case 2 *)
      (∃ yidxb ymsgb,
          ⎡ mono_list_idx_own γyb' yidxb ymsgb ⎤ ∗
          ⌜ (hfen₂.(yield_obs) ≤ ymsgb.(v_time))%positive ⌝)).

(* Corresponds to `acquirable` assertion in Fig. 9 (§4.2) *)
(* Asserts that thread `j` was able to acquire the lock *)
Definition acquirable γfen γi j : vProp :=
  ∃ γa' γsa' γwa' γya' γfa' γb' γsb' γwb' γyb' γfb' fidx₁ fidx₂ hfen₁ hfen₂ esl Ymsg ymsga ea eVa,
    ⎡ j ↪[γi]□ (γa', γsa', γwa', γya', γfa') ⎤ ∗
    ⎡ (1 - j) ↪[γi]□ (γb', γsb', γwb', γyb', γfb') ⎤ ∗
    ⎡ mono_list_auth_own γwa' (1/2/2)%Qp esl ⎤ ∗
    ⎡ mono_list_auth_own γya' (1/2/2)%Qp Ymsg ⎤ ∗

    (* `j` acquired the lock by `fidx₁`th and `fidx₂`th fences *)
    ⎡ mono_list_idx_own γfen fidx₁ hfen₁ ⎤ ∗ ⎡ mono_list_idx_own γfen fidx₂ hfen₂ ⎤ ∗
    ⌜ fidx₁ < fidx₂ ⌝ ∗

    (* (A1) `j`'s last flag messsage is 1 and is delivered through `fidx₁`th fence *)
    OmoEinfo γa' ea eVa ∗
    ⌜ hfen₁.(flag_obs) !! j = Some (length esl - 1) ∧ last esl = Some ea
    ∧ (loc_event_msg eVa.(type)).1 = #1%nat ⌝ ∗

    (* (A2) `j` wrote `j` in the yield location between the two fences *)
    ⌜ last Ymsg = Some ymsga ∧ (hfen₁.(yield_obs) < ymsga.(v_time) ≤ hfen₂.(yield_obs))%positive ⌝ ∗

    (* `j` was able to either (O1) read 0 from opposite party's flag or (O2) read `1 - j` from yield location *)
    ( (* (O1) *)
      (∃ genb genb' eb eVb,
          ⌜ hfen₂.(flag_obs) !! (1 - j) = Some genb ∧ genb ≤ genb' ⌝ ∗
          ⎡ mono_list_idx_own γwb' genb' eb ⎤ ∗
          OmoEinfo γb' eb eVb ∗ ⌜ (loc_event_msg eVb.(type)).1 = #0%nat ⌝)
    ∨ (* (O2) *)
      (∃ yidxb ymsgb,
          ⎡ mono_list_idx_own γyb' yidxb ymsgb ⎤ ∗
          ⌜ (hfen₂.(yield_obs) ≤ ymsgb.(v_time))%positive ⌝)).

Definition MutexInnerRes γfen γi γfa γfb Vi (P : vProp) i : vProp :=
  ∃ (Aa Ab : bool),
    (* `Aa`: Is the thread `i` holding the lock? *)
    (* `Ab`: Is the thread `1-i` holding the lock? *)
    ⎡ ghost_var γfa (1/2)%Qp Aa ⎤ ∗ ⎡ ghost_var γfb (1/2)%Qp Ab ⎤ ∗

    (* It should not happen that both threads are holding the lock at the same time *)
    ⌜ ¬(Aa && Ab) ⌝ ∗

    (* If thread `i` is holding the lock, then it was able to acquire the lock *)
    (if Aa then acquirable γfen γi i else emp) ∗

    (* If thread `1-i` is holding the lock, then it was able to acquire the lock *)
    (if Ab then acquirable γfen γi (1 - i) else emp) ∗

    (* If no thread is holding the lock, then the lock-protected resource `P` is stored here *)
    if decide (¬(Aa || Ab))
    then
      ∃ Vb, @{Vb} P ∗ (* `P` holds under a particular view `Vb` *)
        ( (* If no thread has taken `P` so far, then `Vb` is the initial view `Vi` *)
          ⌜ Vb = Vi ⌝
        ∨ (* Condition on `Vb` if the last owner of `P` was thread `i` *)
          LastReleasedBy γfen γi Vb i
        ∨ (* Condition on `Vb` if the last owner of `P` was thread `1 - i` *)
          LastReleasedBy γfen γi Vb (1 - i))
    else emp.

(* `Seen` predicate in the SC protocol (§4.2 in the paper) *)
Definition Seen l γgy γa γb ea eb t m : vProp :=
  OmoEview γa {[ea]} ∗ OmoEview γb {[eb]} ∗ (l >> 2) sn⊒{γgy} {[t := m]}.

Definition HistFenceRes l γgy γa γwa γb γwb i Hfen : vProp :=
  [∗ list] hfen ∈ Hfen,
    ∃ gena genb ea eb m,
      ⌜ hfen.(flag_obs) !! i = Some gena ∧ hfen.(flag_obs) !! (1 - i) = Some genb ⌝ ∗
      ⎡ mono_list_idx_own γwa gena ea ⎤ ∗
      ⎡ mono_list_idx_own γwb genb eb ⎤ ∗
      <sc> (Seen l γgy γa γb ea eb hfen.(yield_obs) m).

Definition HistFenceMono γfen Hfen i : vProp :=
  [∗ list] gen↦hfen ∈ Hfen,
    ∃ Hfen',
      ⎡ mono_list_lb_own γfen Hfen' ⎤ ∗
      ⌜ gen ≤ length Hfen'
      ∧ ∀ fidx hfen',
          Hfen' !! fidx = Some hfen' → fidx < gen →
          (∃ gena gena', hfen.(flag_obs) !! i = Some gena
            ∧ hfen'.(flag_obs) !! i = Some gena' ∧ gena' ≤ gena) ∧
          (∃ genb genb', hfen.(flag_obs) !! (1 - i) = Some genb
            ∧ hfen'.(flag_obs) !! (1 - i) = Some genb' ∧ genb' ≤ genb) ∧
          (hfen'.(yield_obs) ≤ hfen.(yield_obs))%positive ⌝.

(* SC history assertion *)
(* l: Mutex memory location
   γfen, γgy, γa, γwa, γb, γwb: unique identifiers for ghost resources.
      `γfen` corresponds to the ghost name for the SC protocol (§4.2 in the paper),
      `γgy`: atomic points-to resource of yield location
      `γa`, `γwa`: ghost resources for the thread `i`
      `γb`, `γwb`: ghost resources for the thread `1-i`
   i: thread index, either 0 or 1
   Hfen: history (list) of states of resources synchronized by SC fences *)
Definition ScHist l γfen γgy γa γwa γb γwb i Hfen : vProp :=
  (* Authoritative ownership of the list `Hfen` *)
  ⎡ mono_list_auth_own γfen 1 Hfen ⎤ ∗
  (* `Hfen` is sorted in the increasing order of states *)
  HistFenceMono γfen Hfen i ∗
  (* Observation of each state in `Hfen` under SC modality `<sc>` *)
  HistFenceRes l γgy γa γwa γb γwb i Hfen.

(* Main invariant of Peterson's mutex *)
(* Note that this is parametric w.r.t. thread index `i` (i ∈ {0, 1}).
   See "MutexInternalInv_wlog" lemma for reference.
   We take this approach to make our verification generic to the thread index `i`.
   Otherwise, we have to do case analysis on `i`
    and choose approrpriate points-to resources whenever reading from flag location. *)
Definition MutexInternalInv γfen γi γgy ti Vi l (P : vProp) i : vProp :=
  ∃ (γa γsa γwa γya γfa : gname) Ea omoa moa ufa Vba Ymsga (γb γsb γwb γyb γfb : gname) Eb omob mob ufb Vbb Ymsgb Vbv ζ Hfen,
    (* Points to resource on the flag location for thread `i` *)
    ⎡ i ↪[γi]□ (γa, γsa, γwa, γya, γfa) ⎤  ∗
    OmoAuth γa γsa (1/2)%Qp Ea omoa moa loc_interpretable ∗
    @{Vba} append_only_loc (l >> i) γa ufa swriter ∗
    ⎡ mono_list_auth_own γwa (1/2)%Qp (omo_write_op omoa) ⎤ ∗
    AllFlagMsgs γa γwa (omo_write_op omoa) ∗
    ⎡ mono_list_auth_own γya (1/2)%Qp Ymsga ⎤ ∗
    YieldMsgInv l γgy γya Ymsga i ∗

    (* Points to resource on the flag location for thread `1-i` *)
    ⎡ (1 - i) ↪[γi]□ (γb, γsb, γwb, γyb, γfb) ⎤ ∗
    OmoAuth γb γsb (1/2)%Qp Eb omob mob loc_interpretable ∗
    @{Vbb} append_only_loc (l >> (1 - i)) γb ufb swriter ∗
    ⎡ mono_list_auth_own γwb (1/2)%Qp (omo_write_op omob) ⎤ ∗
    AllFlagMsgs γb γwb (omo_write_op omob) ∗
    ⎡ mono_list_auth_own γyb (1/2)%Qp Ymsgb ⎤ ∗
    YieldMsgInv l γgy γyb Ymsgb (1 - i) ∗

    (* Points to resource for yield location *)
    @{Vbv} (l >> 2) at↦{γgy} ζ ∗
    AllGlobalYieldMsgs γi ti ζ i ∗

    (* Global fence history *)
    ScHist l γfen γgy γa γwa γb γwb i Hfen ∗

    (* Ownership of protected resource *)
    MutexInnerRes γfen γi γfa γfb Vi P i.

Definition InternInv γfen γi γgy ti Vi l P i := inv ptN (MutexInternalInv γfen γi γgy ti Vi l P i).

(* Ownership of the mutex resource by thread `i` (i ∈ {0, 1}) *)
Definition Mutex γg l P i (locked : bool) : vProp :=
  ∃ γfen γi γgy (ti : positive) Vi (γa γsa γwa γya γfa : gname) esla Ymsga
      (γb γsb γwb γyb γfb : gname) (tb : time) (mb : val * view),
    ⌜ γg = encode (γfen, γi, γgy, ti, Vi) ∧ (0 ≤ i ≤ 1) ⌝ ∗
    InternInv γfen γi γgy ti Vi l P i ∗

    (* Observation of initial view *)
    ⊒Vi ∗

    (* Observation of initialization of each field *)
    ⎡ i ↪[γi]□ (γa, γsa, γwa, γya, γfa) ⎤  ∗
    ⎡ mono_list_idx_own γwa 0 0 ⎤ ∗ OmoEview γa {[0]} ∗
    ⎡ (1 - i) ↪[γi]□ (γb, γsb, γwb, γyb, γfb) ⎤ ∗
    ⎡ mono_list_idx_own γwb 0 0 ⎤ ∗ OmoEview γb {[0]} ∗
    (l >> 2) sn⊒{γgy} {[tb := mb]} ∗ ⌜ (ti ≤ tb)%positive ⌝ ∗

    (* Single-writer permission and full observation *)
    swriter_token (l >> i) γa esla ∗
    ⎡ mono_list_auth_own γwa (1/2/2)%Qp esla ⎤ ∗
    FlagMsgViewObs γa esla ∗

    (* Ownership and observations of yield messages written by myself *)
    ⎡ mono_list_auth_own γya (1/2/2)%Qp Ymsga ⎤ ∗
    YieldMsgViewObs Ymsga ∗
    ⌜ ∀ ymsga, ymsga ∈ Ymsga → (ymsga.(v_time) ≤ tb)%positive ⌝ ∗

    (* Ghost resource on `locked`. Am I holding the lock? *)
    ⎡ ghost_var γfa (1/2)%Qp locked ⎤ ∗
    match locked with
    | true => emp
    | false =>
        ⎡ mono_list_auth_own γwa (1/2/2)%Qp esla ⎤ ∗
        ⎡ mono_list_auth_own γya (1/2/2)%Qp Ymsga ⎤
    end.

Local Instance MutexInternalInv_objective γfen γi γgy ti Vi l P i :
  Objective (MutexInternalInv γfen γi γgy ti Vi l P i).
Proof. apply _. Qed.

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma MutexInternalInv_wlog γfen γi γgy ti Vi l P i :
  (0 ≤ i ≤ 1) →
  MutexInternalInv γfen γi γgy ti Vi l P 0 ⊣⊢ MutexInternalInv γfen γi γgy ti Vi l P i.
Proof.
  intros CONDi. destruct (decide (i = 0)) as [->|NEQi]; [done|].
  have EQi : i = 1 by lia. subst i. clear CONDi NEQi.
  iSplit; iIntros "Inv".
  - iDestruct "Inv" as (?????????????????????????) "H".
    simpl. iExists γb,γsb,γwb,γyb,γfb,Eb,omob,mob,ufb,Vbb,Ymsgb.
    iExists γa,γsa,γwa,γya,γfa,Ea,omoa,moa,ufa,Vba,Ymsga,Vbv,ζ,Hfen.
    iDestruct "H" as "($&$&$&$&$&$&$&$&$&$&$&$&$&$&$& AGY & ($ & HFM & HFR) & MIR)".
    iSplitL "AGY"; last iSplitR "MIR". 2: iSplitL "HFM".
    + iApply (big_sepM_impl with "AGY"). iModIntro.
      iIntros (t m ζt) "H". destruct (decide (t = ti)) as [->|NEQt]; [done|].
      iDestruct "H" as (????????) "[[-> %CASE] $]".
      iPureIntro. split; [done|]. lia.
    + iApply (big_sepL_impl with "HFM"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (?) "[$ [%Le %COND]]". iPureIntro. split; [done|].
      intros fidx' hfen' Hfidx' LT.
      eapply COND in LT as COND'; [|done]. destruct COND' as (H1 & H2 & H3). done.
    + iApply (big_sepL_impl with "HFR"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (?????) "([%Hgena %Hgenb] & IDXgena & IDXgenb & SC)".
      iExists genb,gena,eb,ea,m. iSplitR; [done|]. iFrame.
      iApply (sc_mono with "SC"). iIntros "($&$&$)".
    + iDestruct "MIR" as (??) "($&$& %NTAaAb & $ & $ & HAaAb)". iSplitR.
      { iPureIntro. destruct Aa, Ab; done. }
      destruct (decide (¬(Ab || Aa))) as [Cond|Cond]; [|done].

      iAssert (⌜ Aa = false ∧ Ab = false ⌝)%I with "[]" as %[-> ->].
      { iPureIntro. destruct Aa, Ab; try done. }
      iSimpl in "HAaAb". iDestruct "HAaAb" as (?) "[$ [CASE|[CASE|CASE]]]".
      * iLeft. iFrame "CASE".
      * iRight. iRight. iFrame "CASE".
      * iRight. iLeft. iFrame "CASE".
  - iDestruct "Inv" as (?????????????????????????) "H".
    simpl. iExists γb,γsb,γwb,γyb,γfb,Eb,omob,mob,ufb,Vbb,Ymsgb.
    iExists γa,γsa,γwa,γya,γfa,Ea,omoa,moa,ufa,Vba,Ymsga,Vbv,ζ,Hfen.
    iDestruct "H" as "($&$&$&$&$&$&$&$&$&$&$&$&$&$&$& AGY & ($ & HFM & HFR) & MIR)".
    iSplitL "AGY"; last iSplitR "MIR". 2: iSplitL "HFM".
    + iApply (big_sepM_impl with "AGY"). iModIntro.
      iIntros (t m ζt) "H". destruct (decide (t = ti)) as [->|NEQt]; [done|].
      iDestruct "H" as (????????) "[[-> %CASE] $]".
      iPureIntro. split; [done|]. lia.
    + iApply (big_sepL_impl with "HFM"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (?) "[$ [%Le %COND]]". iPureIntro. split; [done|].
      intros fidx' hfen' Hfidx' LT.
      eapply COND in LT as COND'; [|done]. destruct COND' as (H1 & H2 & H3). done.
    + iApply (big_sepL_impl with "HFR"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (?????) "([%Hgena %Hgenb] & IDXgena & IDXgenb & SC)".
      iExists genb,gena,eb,ea,m. iSplitR; [done|]. iFrame.
      iApply (sc_mono with "SC"). iIntros "($&$&$)".
    + iDestruct "MIR" as (??) "($&$& %NTAaAb & $ & $ & HAaAb)". iSplitR.
      { iPureIntro. destruct Aa, Ab; done. }
      destruct (decide (¬(Ab || Aa))) as [Cond|Cond]; [|done].

      iAssert (⌜ Aa = false ∧ Ab = false ⌝)%I with "[]" as %[-> ->].
      { iPureIntro. destruct Aa, Ab; try done. }
      iSimpl in "HAaAb". iDestruct "HAaAb" as (?) "[$ [CASE|[CASE|CASE]]]".
      * iLeft. iFrame "CASE".
      * iRight. iRight. iFrame "CASE".
      * iRight. iLeft. iFrame "CASE".
Qed.

Lemma Fence_SC_hist gena ea genb eb t m i Hfen l γgy γfen γi γa γsa γwa γya γfa γb γsb γwb γyb γfb tid (E : coPset) :
  ↑histN ⊆ E →
  (0 ≤ i ≤ 1) → (* `i` is a valid thread id, i.e., either 0 or 1 *)
  ⎡ i ↪[γi]□ (γa, γsa, γwa, γya, γfa) ⎤  -∗
  ⎡ (1 - i) ↪[γi]□ (γb, γsb, γwb, γyb, γfb) ⎤ -∗
  ⎡ mono_list_idx_own γwa gena ea ⎤ -∗
  ⎡ mono_list_idx_own γwb genb eb ⎤ -∗
  {{{ (* SC history assertion  *)
      ScHist l γfen γgy γa γwa γb γwb i Hfen ∗
      (* New observation to transfer to other threads *)
      Seen l γgy γa γb ea eb t m }}}
    FenceSC @ tid; E
  {{{ hfen gena' genb' ea' eb' m', RET #☠;
      let Hfen' := Hfen ++ [hfen] in
      (* Updated SC history assertion with new state `hfen` added *)
      ScHist l γfen γgy γa γwa γb γwb i Hfen' ∗

      (* New observation from SC fence *)
      ⎡ mono_list_idx_own γwa gena' ea' ⎤ ∗
      ⎡ mono_list_idx_own γwb genb' eb' ⎤ ∗
      Seen l γgy γa γb ea' eb' hfen.(yield_obs) m' ∗

      (* Guarantees that our observation was transferred by SC fence *)
      ⌜ hfen.(flag_obs) !! i = Some gena' ∧ hfen.(flag_obs) !! (1 - i) = Some genb'
      ∧ (t ≤ hfen.(yield_obs))%positive ∧ gena ≤ gena' ∧ genb ≤ genb'⌝ }}}.
Proof.
  iIntros (SubE CONDi) "#i↪γi #ni↪γi #IDXγwa@gena #IDXγwb@genb".
  iIntros (Φ) "!> [(Hγfen● & #HFM & #HFR) (#⊒ea & #⊒eb & #⊒l₂@t)] HΦ". wp_apply wp_fupd.

  (* Case analysis: is there previous SC fence? *)
  destruct (decide (Hfen = [])) as [->|NEQHfen].
  - iMod sc_True_intro as "#True@sc".

    wp_apply (wp_sc_fence false false _
      (OmoEview γa {[ea]} ∗ OmoEview γb {[eb]} ∗ (l >> 2) sn⊒{γgy} {[t := m]})%I
      with "[$True@sc]"); [solve_ndisj|iFrame "#"|].
    iIntros "[_ #Res@sc]".

    set hfen := mkHistFence (if decide (i = 0) then [gena; genb] else [genb; gena]) t.
    iMod (mono_list_auth_own_update [hfen] with "Hγfen●") as "[Hγfen● #Hγfen◯]".
    { by apply prefix_nil. }

    iModIntro. iApply "HΦ". iFrame "Hγfen●".
    iSplitL; first iSplitL.
    + iApply big_sepL_singleton. iFrame "Hγfen◯". iPureIntro. simpl. split; [lia|].
      intros fidx hfen' Hfidx LT. lia.
    + iApply big_sepL_singleton. repeat iExists _. iFrame "IDXγwa@gena IDXγwb@genb Res@sc".
      iPureIntro. destruct (decide (i = 0)) as [->|NEQi]; [done|].
      have EQi : i = 1 by lia. subst i. done.
    + iFrame "IDXγwa@gena IDXγwb@genb ⊒ea ⊒eb ⊒l₂@t". iPureIntro.
      destruct (decide (i = 0)) as [->|NEQi]; [done|].
      have EQi : i = 1 by lia. subst i. done.
  - have [hfenf LASTHfen] : is_Some (last Hfen) by rewrite last_is_Some.
    rewrite last_lookup' in LASTHfen.
    iDestruct (big_sepL_lookup with "HFR") as "H"; [exact LASTHfen|].
    iDestruct "H" as (genaf genbf eaf ebf mf) "([%Hgenaf %Hgenbf] & IDXγwa@genaf & IDXγwb@genbf & Obs@sc)".

    wp_apply (wp_sc_fence false false _
      (OmoEview γa {[ea]} ∗ OmoEview γb {[eb]} ∗ (l >> 2) sn⊒{γgy} {[t := m]})%I
      with "[$Obs@sc]"); [solve_ndisj|iFrame "#"|].
    iIntros "[(#⊒eaf & #⊒ebf & #⊒l₂@hfenf) #Res@sc]".

    set gena' := gena `max` genaf.
    set genb' := genb `max` genbf.
    set t' := if decide (t ≤ hfenf.(yield_obs))%positive then hfenf.(yield_obs) else t.
    set hfen := mkHistFence (if decide (i = 0) then [gena'; genb'] else [genb'; gena']) t'.
    iMod (mono_list_auth_own_update (Hfen ++ [hfen]) with "Hγfen●") as "[Hγfen● #Hγfen◯]".
    { by apply prefix_app_r. }

    set ea' := if decide (gena ≤ genaf) then eaf else ea.
    set eb' := if decide (genb ≤ genbf) then ebf else eb.
    set m' := if decide (t ≤ hfenf.(yield_obs))%positive then mf else m.

    iAssert (OmoEview γa {[ea']})%I with "[]" as "⊒ea'".
    { subst ea'. destruct (decide (gena ≤ genaf));
        [iFrame "⊒eaf"|iFrame "⊒ea"]. }

    iAssert (OmoEview γb {[eb']})%I with "[]" as "⊒eb'".
    { subst eb'. destruct (decide (genb ≤ genbf));
        [iFrame "⊒ebf"|iFrame "⊒eb"]. }

    iAssert (⎡ mono_list_idx_own γwa gena' ea' ⎤)%I with "[]" as "IDXγwa@gena'".
    { subst gena' ea'. destruct (decide (gena ≤ genaf)) as [Cond|Cond].
      - iEval (rewrite Nat.max_r; [|lia]). iFrame "IDXγwa@genaf".
      - iEval (rewrite Nat.max_l; [|lia]). iFrame "IDXγwa@gena". }

    iAssert (⎡ mono_list_idx_own γwb genb' eb' ⎤)%I with "[]" as "IDXγwb@genb'".
    { subst genb' eb'. destruct (decide (genb ≤ genbf)) as [Cond|Cond].
      - iEval (rewrite Nat.max_r; [|lia]). iFrame "IDXγwb@genbf".
      - iEval (rewrite Nat.max_l; [|lia]). iFrame "IDXγwb@genb". }

    iAssert ((l >> 2) sn⊒{γgy} {[t' := m']})%I with "[]" as "⊒l₂@t'".
    { subst t' m'. destruct (decide (t ≤ hfenf.(yield_obs))%positive) as [Cond|Cond];
        [iFrame "⊒l₂@hfenf"|iFrame "⊒l₂@t"]. }

    iModIntro. iApply ("HΦ" $! _ gena' genb' ea' eb' m').
    iFrame "Hγfen●". iSplitL; first iSplitL.
    + iApply big_sepL_snoc. iFrame "HFM". iFrame "Hγfen◯".
      rewrite app_length /=. iSplit; [iPureIntro; lia|].
      iIntros (fidx hfen' Hfidx LTfidx).
      rewrite lookup_app_l in Hfidx; [|lia].
      destruct (decide (fidx = length Hfen - 1)) as [->|NEQhfen].
      { rewrite LASTHfen in Hfidx. inversion Hfidx. subst hfen'. clear Hfidx.
        iPureIntro. split_and!.
        - exists gena',genaf. destruct (decide (i = 0)) as [->|NEQi].
          + split_and!; try done; try lia.
          + have EQi : i = 1 by lia. subst i.
            split_and!; try done; try lia.
        - exists genb',genbf. destruct (decide (i = 0)) as [->|NEQi].
          + split_and!; try done; try lia.
          + have EQi : i = 1 by lia. subst i.
            split_and!; try done; try lia.
        - destruct (decide (t ≤ hfenf.(yield_obs))%positive); lia. }

      iDestruct (big_sepL_lookup with "HFM") as "H"; [exact LASTHfen|].
      iDestruct "H" as (?) "[Hγfen◯' [%Le %COND]]".

      have [hfen'' Hfidx'] : is_Some (Hfen' !! fidx).
      { rewrite lookup_lt_is_Some. lia. }
      iDestruct (mono_list_idx_own_get fidx with "Hγfen◯") as "IDX".
      { rewrite lookup_app_l; [done|lia]. }
      iDestruct (mono_list_idx_own_get fidx with "Hγfen◯'") as "IDX'"; [done|].
      iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-.

      apply COND in Hfidx' as (H1 & H2 & H3); [|lia]. iPureIntro. split_and!.
      * destruct H1 as (genaf' & gena'' & Hgenaf' & Hgena'' & LE).
        rewrite Hgenaf in Hgenaf'. inversion Hgenaf'. subst genaf'. clear Hgenaf'.
        exists gena',gena''. destruct (decide (i = 0)) as [->|NEQi].
        -- split_and!; try done; try lia.
        -- have EQi : i = 1 by lia. subst i. split_and!; try done; try lia.
      * destruct H2 as (genbf' & genb'' & Hgenbf' & Hgenb'' & LE).
        rewrite Hgenbf in Hgenbf'. inversion Hgenbf'. subst genbf'. clear Hgenbf'.
        exists genb',genb''. destruct (decide (i = 0)) as [->|NEQi].
        -- split_and!; try done; try lia.
        -- have EQi : i = 1 by lia. subst i. split_and!; try done; try lia.
      * destruct (decide (t ≤ hfenf.(yield_obs))%positive); lia.
    + iApply big_sepL_snoc. iFrame "HFR".
      destruct (le_lt_dec gena genaf) as [LE1|LT1];
      destruct (le_lt_dec genb genbf) as [LE2|LT2];
      destruct (decide (t ≤ hfenf.(yield_obs))%positive) as [LE3|LT3].
      * iFrame "IDXγwa@genaf IDXγwb@genbf Obs@sc". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite !Nat.max_r; [|lia..]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite !Nat.max_r; [|lia..]. done.
      * repeat iExists _. iFrame "IDXγwa@genaf IDXγwb@genbf". rewrite -!sc_sep.
        iDestruct "Obs@sc" as "($&$&_)". iDestruct "Res@sc" as "(_ & _ & $)". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite !Nat.max_r; [|lia..]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite !Nat.max_r; [|lia..]. done.
      * repeat iExists _. iFrame "IDXγwa@genaf IDXγwb@genb". rewrite -!sc_sep.
        iDestruct "Obs@sc" as "($&_&$)". iDestruct "Res@sc" as "(_&$&_)". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite Nat.max_r; [|lia]. rewrite Nat.max_l; [|lia]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite Nat.max_l; [|lia]. rewrite Nat.max_r; [|lia]. done.
      * repeat iExists _. iFrame "IDXγwa@genaf IDXγwb@genb". rewrite -!sc_sep.
        iDestruct "Obs@sc" as "[$ _]". iDestruct "Res@sc" as "(_&$&$)". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite Nat.max_r; [|lia]. rewrite Nat.max_l; [|lia]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite Nat.max_l; [|lia]. rewrite Nat.max_r; [|lia]. done.
      * repeat iExists _. iFrame "IDXγwa@gena IDXγwb@genbf". rewrite -!sc_sep.
        iDestruct "Obs@sc" as "(_&$&$)". iDestruct "Res@sc" as "[$ _]". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite Nat.max_l; [|lia]. rewrite Nat.max_r; [|lia]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite Nat.max_r; [|lia]. rewrite Nat.max_l; [|lia]. done.
      * repeat iExists _. iFrame "IDXγwa@gena IDXγwb@genbf". rewrite -!sc_sep.
        iDestruct "Obs@sc" as "(_&$&_)". iDestruct "Res@sc" as "($&_&$)". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite Nat.max_l; [|lia]. rewrite Nat.max_r; [|lia]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite Nat.max_r; [|lia]. rewrite Nat.max_l; [|lia]. done.
      * repeat iExists _. iFrame "IDXγwa@gena IDXγwb@genb". rewrite -!sc_sep.
        iDestruct "Obs@sc" as "(_&_&$)". iDestruct "Res@sc" as "($&$&_)". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite !Nat.max_l; [|lia..]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite !Nat.max_l; [|lia..]. done.
      * repeat iExists _. iFrame "IDXγwa@gena IDXγwb@genb Res@sc". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite !Nat.max_l; [|lia..]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite !Nat.max_l; [|lia..]. done.
    + iFrame "IDXγwa@gena' IDXγwb@genb' ⊒ea' ⊒eb' ⊒l₂@t'".
      iPureIntro. split_and!; try lia.
      * subst hfen. destruct (decide (i = 0)) as [->|NZi]; [done|].
        have EQi : i = 1 by lia. subst i. done.
      * subst hfen. destruct (decide (i = 0)) as [->|NZi]; [done|].
        have EQi : i = 1 by lia. subst i. done.
      * subst hfen t'. simpl. destruct (decide (t ≤ hfenf.(yield_obs))%positive) as [LE|LT]; lia.
Qed.

Lemma fence_history_monotone fidx1 fidx2 hfen1 hfen2 i l γfen γgy γa γwa γb γwb Hfen q :
  fidx1 ≤ fidx2 →
  ⎡ mono_list_idx_own γfen fidx1 hfen1 ⎤ -∗
  ⎡ mono_list_idx_own γfen fidx2 hfen2 ⎤ -∗
  ⎡ mono_list_auth_own γfen q Hfen ⎤ -∗
  HistFenceMono γfen Hfen i -∗
  HistFenceRes l γgy γa γwa γb γwb i Hfen -∗
  ⌜ (∃ gena gena', hfen1.(flag_obs) !! i = Some gena
      ∧ hfen2.(flag_obs) !! i = Some gena' ∧ gena ≤ gena') ∧
    (∃ genb genb', hfen1.(flag_obs) !! (1 - i) = Some genb
      ∧ hfen2.(flag_obs) !! (1 - i) = Some genb' ∧ genb ≤ genb') ∧
    (hfen1.(yield_obs) ≤ hfen2.(yield_obs))%positive ⌝.
Proof.
  iIntros (LEfidx1fidx2) "#IDXfidx1 #IDXfidx2 Hγfen● #HFM #HFR".
  iDestruct (mono_list_auth_idx_lookup with "Hγfen● IDXfidx2") as %Hfenfidx2.
  destruct (decide (fidx2 = fidx1)) as [->|NEQfidx2fidx1].
  { iDestruct (mono_list_idx_agree with "IDXfidx1 IDXfidx2") as %<-.
    iDestruct (big_sepL_lookup with "HFR") as "H"; [exact Hfenfidx2|].
    iDestruct "H" as (?????) "[[%hfen1i %hfen1ni] _]".
    iPureIntro. split_and!; [..|done].
    - exists gena,gena. done.
    - exists genb,genb. done. }

  iDestruct (big_sepL_lookup with "HFM") as "H"; [exact Hfenfidx2|].
  iDestruct "H" as (?) "[Hγfen◯ [%Le %COND]]".
  have [hfen Hfen'fidx1] : is_Some (Hfen' !! fidx1).
  { rewrite lookup_lt_is_Some. lia. }
  iDestruct (mono_list_idx_own_get with "Hγfen◯") as "IDX"; [exact Hfen'fidx1|].
  iDestruct (mono_list_idx_agree with "IDXfidx1 IDX") as %<-. iClear "IDX".

  apply COND in Hfen'fidx1 as COND'; [|lia]. destruct COND' as (H1 & H2 & H3).
  iPureIntro. split_and!; [..|done].
  - des. do 2 eexists. done.
  - des. do 2 eexists. done.
Qed.

Lemma peterson_new_spec :
  peterson_new_spec' code_peterson.peterson_new Mutex.
Proof.
  rewrite /peterson_new_spec'. intros.
  iIntros "P HΦ". wp_apply wp_fupd. wp_lam.
  wp_apply new_delete.wp_new; [done|lia|done|].
  iIntros (l) "([†l|%] & l↦ & _)"; [|lia].
  do 2 rewrite own_loc_na_vec_cons. rewrite own_loc_na_vec_singleton.
  rewrite shift_lblock_assoc /=.
  iDestruct "l↦" as "(l↦ & l₁↦ & l₂↦)".

  wp_pures. rewrite shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

  iCombine "l↦ l₁↦ l₂↦ P" as "RES".
  iDestruct (view_at_intro with "RES") as (V) "[#⊒V (l↦ & l₁↦ & l₂↦ & P)]".

  (* Allocate ghost resources *)
  iAssert (|==> @{V} (∃ γa γsa V' (eVa : omo_event loc_event), ⊒V' ∗ swriter_token l γa [0] ∗
    OmoAuth γa γsa (1/2)%Qp [eVa] (omo_append_w [] 0 []) [(0, (#0%nat, V'))] _ ∗ OmoEview γa {[0]} ∗
    append_only_loc l γa ∅ swriter ∗ OmoEinfo γa 0 eVa ∗ ⌜ eVa.(type) = WriteE (#0%nat, V') ∧ V ⊑ V' ⌝))%I
      with "[l↦]" as ">(%γa & %γsa & %V' & %eVa & #⊒V'@V & SWa@V & Hγa● & #⊒Ma@V & omoa↦ & #ea✓eVa & [%eVaEV %LeVV'])".
  { iAssert (@{V} ⊒V)%I with "[]" as "#⊒V@V"; [done|].
    iCombine "l↦ ⊒V@V" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|]. iIntros "[l↦ #⊒V]".
    iMod (append_only_loc_swriter_from_na_rel with "⊒V l↦") as (γa γsa V' eVa)
      "(#⊒V' & Hγa● & (#⊒Ma@V' & #⊒V@V' & SW) & omoa↦ & _ & #ea✓eVa & [%eVEV _])"; [done|].
    iDestruct (view_at_elim with "⊒V' ⊒Ma@V'") as "⊒Ma".
    iDestruct (view_at_elim with "⊒V' SW") as "SW".
    iModIntro. repeat iExists _. iFrame "∗#".
    iDestruct (view_at_unfold with "⊒V@V'") as "⊒V@V''". rewrite monPred_at_in. iDestruct "⊒V@V''" as %?.
    iPureIntro. split_and!; try done. }
  iEval (rewrite view_at_objective_iff) in "ea✓eVa Hγa●".
  iEval (rewrite view_at_unfold monPred_at_in) in "⊒V'@V".
  iDestruct "⊒V'@V" as %LeV'V.
  have EQ : V' = V by solve_lat. subst V'. clear LeV'V LeVV'.

  iAssert (|==> @{V} (∃ γb γsb V' (eVb : omo_event loc_event), ⊒V' ∗ swriter_token (l >> 1) γb [0] ∗
    OmoAuth γb γsb (1/2)%Qp [eVb] (omo_append_w [] 0 []) [(0, (#0%nat, V'))] _ ∗ OmoEview γb {[0]} ∗
    append_only_loc (l >> 1) γb ∅ swriter ∗ OmoEinfo γb 0 eVb ∗ ⌜ eVb.(type) = WriteE (#0%nat, V') ∧ V ⊑ V' ⌝))%I
      with "[l₁↦]" as ">(%γb & %γsb & %V' & %eVb & #⊒V'@V & SWb@V & Hγb● & #⊒Mb@V & omob↦ & #eb✓eVb & [%eVbEV %LeVV'])".
  { iAssert (@{V} ⊒V)%I with "[]" as "#⊒V@V"; [done|].
    iCombine "l₁↦ ⊒V@V" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|]. iIntros "[l₁↦ #⊒V]".
    iMod (append_only_loc_swriter_from_na_rel with "⊒V l₁↦") as (γb γsb V' eVb)
      "(#⊒V' & Hγb● & (#⊒Mb@V' & #⊒V@V' & SW) & omob↦ & _ & #eb✓eVb & [%eVEV _])"; [done|].
    iDestruct (view_at_elim with "⊒V' ⊒Mb@V'") as "⊒Mb".
    iDestruct (view_at_elim with "⊒V' SW") as "SW".
    iModIntro. repeat iExists _. iFrame "∗#".
    iDestruct (view_at_unfold with "⊒V@V'") as "⊒V@V''". rewrite monPred_at_in. iDestruct "⊒V@V''" as %?.
    iPureIntro. split_and!; try done. }
  iEval (rewrite view_at_objective_iff) in "eb✓eVb Hγb●".
  iEval (rewrite view_at_unfold monPred_at_in) in "⊒V'@V".
  iDestruct "⊒V'@V" as %LeV'V.
  have EQ : V' = V by solve_lat. subst V'. clear LeV'V LeVV'.

  iAssert (|==> @{V} (∃ γgy ti V', ⊒V' ∗ ⌜ V ⊑ V' ⌝ ∗ (l >> 2) at↦{γgy} {[ti := (#☠, V')]} ∗
  (l >> 2) sn⊒{γgy} {[ti := (#☠, V')]}))%I with "[l₂↦]" as ">(%γgy & %ti & %V' & #⊒V'@V & %LeVV' & l₂↦ & #⊒l₂@ti)".
  { iAssert (@{V} ⊒V)%I with "[]" as "#⊒V@V"; [done|].
    iCombine "l₂↦ ⊒V@V" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|]. iIntros "[l₂↦ #⊒V]".

    iMod (AtomicPtsToX_from_na_cofinite_rel_view _ _ ∅ with "⊒V l₂↦")
      as (γgy ti V') "(_ & #⊒V' & ⊒V@V' & lsw & l₂↦)".
    iAssert (@{V'} (l >> 2) sw↦{γgy} {[ti := (#☠, V')]})%I with "[l₂↦]" as "l₂↦".
    { rewrite AtomicPtsTo_eq. iExists ti. done. }
    iAssert (@{V'} ((l >> 2) at↦{γgy} {[ti := (#☠, V')]} ∗ (l >> 2) sn⊒{γgy} {[ti := (#☠, V')]}))%I
      with "[l₂↦ lsw]" as "[l₂↦ #⊒l₂]".
    { iCombine "l₂↦ lsw" as "RES". iApply (view_at_mono with "RES"); [done|]. iIntros "[l₂↦ lsw]".
      iDestruct (AtomicPtsTo_SW_to_CON_1 with "l₂↦ lsw") as "[l₂↦ sync]".
      rewrite AtomicSync_AtomicSeen. iFrame. }

    iDestruct (view_at_elim with "⊒V' ⊒l₂") as "Seen".
    iDestruct (view_at_elim with "⊒V' l₂↦") as "l₂↦".
    iEval (rewrite view_at_unfold monPred_at_in) in "⊒V@V'".
    iDestruct "⊒V@V'" as %LeVV'.

    iModIntro. repeat iExists _. iFrame "l₂↦ Seen ⊒V'". iPureIntro. done. }
  iEval (rewrite view_at_unfold monPred_at_in) in "⊒V'@V".
  iDestruct "⊒V'@V" as %LeV'V.
  have EQ : V' = V by solve_lat. subst V'. clear LeV'V LeVV'.

  iMod (mono_list_own_alloc [0]) as (γwa) "[[Hγwa● Hγwa●'] #Hγwa◯]".
  iMod (mono_list_own_alloc [0]) as (γwb) "[[Hγwb● Hγwb●'] #Hγwb◯]".
  iMod (mono_list_own_alloc (@nil YieldMsg_type)) as (γya) "[[Hγya● Hγya●'] _]".
  iMod (mono_list_own_alloc (@nil YieldMsg_type)) as (γyb) "[[Hγyb● Hγyb●'] _]".
  iMod (ghost_var_alloc false) as (γfa) "[Hγfa● Hγfa●']".
  iMod (ghost_var_alloc false) as (γfb) "[Hγfb● Hγfb●']".
  iMod (@ghost_map_alloc_empty _ nat (gname * gname * gname * gname * gname)) as (γi) "Hγi●".
  iMod (ghost_map_insert_persist 0 (γa, γsa, γwa, γya, γfa) with "Hγi●") as "[Hγi● #u0↪γi]"; [done|].
  iMod (ghost_map_insert_persist 1 (γb, γsb, γwb, γyb, γfb) with "Hγi●") as "[Hγi● #u1↪γi]"; [done|].
  iMod (mono_list_own_alloc (@nil HistFence_type)) as (γfen) "[Hγfen● _]".

  remember (encode (γfen, γi, γgy, ti, V)) as γg eqn:Hγg.

  (* Prepare invariant *)
  iAssert (AllFlagMsgs γa γwa [0])%I with "[-]" as "#AMa".
  { iApply big_sepL_singleton. repeat iExists _. iFrame "ea✓eVa".
    rewrite eVaEV. iSplitR; [iPureIntro; split; [done|]; lia|]. simpl.
    iExists _. iFrame "Hγwa◯". simpl. iSplitR; [iPureIntro; lia|].
    rewrite /FlagMsgViewObs big_sepL_nil. done. }

  iAssert (YieldMsgInv l γgy γya [] 0)%I with "[-]" as "#YMIa".
  { iApply big_sepL_nil. done. }

  iAssert (AllFlagMsgs γb γwb [0])%I with "[-]" as "#AMb".
  { iApply big_sepL_singleton. repeat iExists _. iFrame "eb✓eVb".
    rewrite eVbEV. iSplitR; [iPureIntro; split; [done|]; lia|]. simpl.
    iExists _. iFrame "Hγwb◯". simpl. iSplitR; [iPureIntro; lia|].
    rewrite /FlagMsgViewObs big_sepL_nil. done. }

  iAssert (YieldMsgInv l γgy γyb [] 1)%I with "[-]" as "#YMIb".
  { iApply big_sepL_nil. done. }

  iAssert (AllGlobalYieldMsgs γi ti {[ti := (#☠, V)]} 0)%I with "[-]" as "#AGY".
  { iApply big_sepM_singleton. rewrite decide_True; [|done]. done. }

  iAssert (HistFenceRes l γgy γa γwa γb γwb 0 [])%I with "[-]" as "#HFR".
  { iApply big_sepL_nil. done. }

  iAssert (HistFenceMono γfen [] 0)%I with "[-]" as "#HFM".
  { iApply big_sepL_nil. done. }

  iAssert (MutexInnerRes γfen γi γfa γfb V P 0)%I with "[P Hγfa●' Hγfb●']" as "MIR".
  { iFrame "Hγfa●' Hγfb●' P". iSplitR. { iPureIntro. unfold not. intros H. done. }
    iLeft. done. }

  (* Create an invariant *)
  iMod (inv_alloc (ptN) _ (MutexInternalInv γfen γi γgy ti V l P 0)
    with "[-HΦ Hγwa● Hγwb● Hγya● Hγyb● SWa@V SWb@V Hγfa● Hγfb●]") as "#MInv".
  { repeat iExists _. iFrame "u0↪γi u1↪γi". simpl. rewrite shift_0.
    iFrame "Hγa● omoa↦ Hγb● omob↦". simpl.
    iFrame. iFrame "AMa AMb HFR HFM YMIa YMIb AGY". }

  iDestruct (view_at_elim with "⊒V ⊒Ma@V") as "⊒Ma".
  iDestruct (view_at_elim with "⊒V ⊒Mb@V") as "⊒Mb".
  iDestruct (view_at_elim with "⊒V SWa@V") as "SWa".
  iDestruct (view_at_elim with "⊒V SWb@V") as "SWb".
  iDestruct (view_at_elim with "⊒V ⊒l₂@ti") as "⊒l₂".
  iDestruct (mono_list_idx_own_get 0 with "Hγwa◯") as "IDXa"; [done|].
  iDestruct (mono_list_idx_own_get 0 with "Hγwb◯") as "IDXb"; [done|].

  iModIntro. iApply ("HΦ" $! γg). iSplitL "Hγwa● Hγya● SWa Hγfa●".
  - repeat iExists _. iSplitR; [iPureIntro; split; [done|lia]|].
    iDestruct "Hγwa●" as "[Hγwa● Hγwa●']".
    iDestruct "Hγya●" as "[Hγya● Hγya●']".
    iFrame "u0↪γi u1↪γi MInv ⊒V ⊒l₂". rewrite shift_0. iFrame "∗#". simpl.
    iSplitL; last iSplitL; last iSplitL.
    + iPureIntro. lia.
    + iSplitL; [|done]. rewrite eVaEV. repeat iExists _. iSplitL; [done|].
      iFrame "⊒V".
    + iApply big_sepL_nil. done.
    + iPureIntro. intros ymsg IN. rewrite elem_of_list_lookup in IN.
      destruct IN as [i Hi]. done.
  - repeat iExists _. iSplitR; [iPureIntro; split; [done|lia]|].
    rewrite (MutexInternalInv_wlog _ _ _ _ _ _ _ 1); [|lia].
    iDestruct "Hγwb●" as "[Hγwb● Hγwb●']".
    iDestruct "Hγyb●" as "[Hγyb● Hγyb●']".
    iFrame "u0↪γi u1↪γi MInv ⊒V ⊒l₂". iFrame "∗#". simpl.
    iSplitL; last iSplitL; last iSplitL.
    + iPureIntro. lia.
    + iSplitL; [|done]. rewrite eVbEV. repeat iExists _. iSplitL; [done|].
      iFrame "⊒V".
    + iApply big_sepL_nil. done.
    + iPureIntro. intros ymsg IN. rewrite elem_of_list_lookup in IN.
      destruct IN as [i Hi]. done.
Qed.

Lemma peterson_acquire_spec :
  peterson_acquire_spec' code_peterson.peterson_acquire Mutex.
Proof.
  rewrite /peterson_acquire_spec'. intros.
  iIntros "M HΦ".

  iDestruct "M" as (???????????????????) "([%Hγg %CONDi] & #MInv & #⊒Vi & #i↪γi &
    #IDXγwa@0 & #⊒Ma & #ni↪γi & #IDXγwb@0 & #⊒Mb & #⊒l₂@tb & %LEtitb & SW & Hγwa● &
    #⊒esla & Hγya● & #⊒Ymsga & %LEYmsgatb & Hγfa● & Hγwa●' & Hγya●')".
  iCombine "Hγwa● Hγwa●'" as "Hγwa●". iCombine "Hγya● Hγya●'" as "Hγya●".
  iCombine "⊒Vi ⊒esla ⊒Ymsga" as "RES".
  iDestruct (view_at_intro with "RES") as (V0) "[#⊒V0 (⊒Vi@V0 & ⊒esla@V0 & ⊒Ymsga@V0)]".
  iClear "RES".

  wp_lam. wp_pure _ credit:"£". wp_pures. wp_bind (_ <-ʳˡˣ _)%E.
  rewrite (_: Z.to_nat (Z.of_nat i) = i); [|lia].

  (* Inv access 1: write 1 to my location *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea1 omoa1 moa1 ufa1 Vba1 Ymsga1 ????? Eb1 omob1 mob1 ufb1 Vbb1
    Ymsgb1 Vbv1 ζ1 Hfen1) "(i↪γi' & Hγa●1 & omoa↦ & Hγwa●1 & #AMa1 & Hγya●1 & #YMIa1 &
    ni↪γi' & Hγb●1 & omob↦ & Hγwb●1 & #AMb1 & Hγyb●1 & #YMIb1 & l₂↦ & #AGY1 & (Hγfen●1 & #HFM1 & #HFR1) & MIR1)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●1") as %[_ ->].

  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅".
  { iApply objective_objectively. iApply monPred_in_bot. }
  wp_apply (append_only_loc_write with "[$Hγa●1 $⊒Ma $SW $omoa↦ $⊒V0 ⊒∅]").
  { done. } { solve_ndisj. } { done. } { iFrame "⊒∅". }
  iIntros (Vl1 V1 eVln1 el1 eVl1) "((%LASTel1 & %LeV0V1 & %NEqV0V1 & %NLeV1V0 & [_ %LeVl1V1] &
    %eVln1EV & %eVln1SYNC) & #⊒V1 & Hγa●1 & _ & #el1✓eVl1 & #eln1✓eVln1 & [SW@V1 #⊒Ma1@V1] & omoa↦)".
  set omoa1' := omo_append_w omoa1 (length Ea1) [].
  rewrite (_: LitInt 1 = LitInt (Z.of_nat 1)) in eVln1EV; last first.
  { rewrite (_: 1 = Z.of_nat 1)%Z; [|lia]. done. }

  iCombine "Hγwa● Hγwa●1" as "Hγwa●1".
  iMod (mono_list_auth_own_update (omo_write_op omoa1') with "Hγwa●1") as "[[Hγwa●1 Hγwa●] #Hγwa◯1]".
  { rewrite omo_append_w_write_op. apply prefix_app_r. done. }

  iAssert (AllFlagMsgs γa γwa (omo_write_op omoa1')) with "[-]" as "#AMa1'".
  { rewrite omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AMa1".
    repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV.
    iSplitR. { iPureIntro. split; [done|]. lia. } done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●1 omoa↦ Hγwa●1 Hγya●1 Hγb●1 omob↦ Hγwb●1 Hγyb●1 l₂↦ Hγfen●1 MIR1]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●1 omoa↦ Hγwa●1 Hγb●1 omob↦ Hγwb●1 Hγfen●1".
    iFrame "Hγya●1 Hγyb●1 l₂↦ MIR1 AMa1' AMb1 HFR1 HFM1 YMIa1 YMIb1 AGY1". }

  iModIntro. wp_pure _ credit:"£". wp_bind FenceSC.

  (* Inv access 2: 1st SC fence *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea2 omoa2 moa2 ufa2 Vba2 Ymsga2 ????? Eb2 omob2 mob2 ufb2 Vbb2
    Ymsgb2 Vbv2 ζ2 Hfen2) "(i↪γi' & Hγa●2 & omoa↦ & Hγwa●2 & #AMa2 & Hγya●2 & #YMIa2 &
    ni↪γi' & Hγb●2 & omob↦ & Hγwb●2 & #AMb2 & Hγyb●2 & #YMIb2 & l₂↦ & #AGY2 & (Hγfen●2 & #HFM2 & #HFR2) & MIR2)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●2") as %[_ EQwromoa1'omoa2].
  iDestruct (mono_list_idx_own_get (length omoa1) with "Hγwa◯1") as "IDXeln1".
  { rewrite omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }

  wp_apply (wp_sc_fence_rel_intro with "⊒V1"); [solve_ndisj|].
  wp_apply (Fence_SC_hist with "i↪γi ni↪γi IDXeln1 IDXγwb@0
    [$Hγfen●2 $HFR2 $HFM2 $⊒Mb $⊒l₂@tb]"); [solve_ndisj|lia|..].
  { iDestruct (view_at_elim with "⊒V1 ⊒Ma1@V1") as "⊒Ma1".
    iApply (OmoEview_mono with "⊒Ma1"); set_solver-. }

  iIntros (hfen2 gena2 genb2 ea2 eb2 m2) "((Hγfen●2 & #HFM2' & #HFR2') & _ & #IDXγwb@genb2 &
    (_ & #⊒eb2 & #⊒l₂@hfen2) & (%Hgena2 & %Hgenb2 & %LEtbhfen2 & %GEgena2 & _))". clear ea2.
  iIntros "#△⊒V1".

  iDestruct (mono_list_lb_own_get with "Hγfen●2") as "#Hγfen◯2".
  set fidx2 := length Hfen2.
  iDestruct (mono_list_idx_own_get fidx2 with "Hγfen◯2") as "IDXfidx2".
  { rewrite lookup_app_1_eq. done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●2 omoa↦ Hγwa●2 Hγya●2 Hγb●2 omob↦ Hγwb●2 Hγyb●2 l₂↦ Hγfen●2 MIR2]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●2 omoa↦ Hγwa●2 Hγb●2 omob↦ Hγwb●2 Hγfen●2".
    iFrame "Hγya●2 Hγyb●2 l₂↦ MIR2 AMa2 AMb2 HFR2' HFM2' YMIa2 YMIb2 AGY2". }

  iModIntro. wp_pure _ credit:"£". wp_pures. wp_bind (_ <-ʳˡˣ _)%E.
  rewrite -[Z.to_nat 2]/(2%nat).

  (* Inv access 3: write `i` to the yield location *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea3 omoa3 moa3 ufa3 Vba3 Ymsga3 ????? Eb3 omob3 mob3 ufb3 Vbb3
    Ymsgb3 Vbv3 ζ3 Hfen3) "(i↪γi' & Hγa●3 & omoa↦ & Hγwa●3 & #AMa3 & Hγya●3 & #YMIa3 &
    ni↪γi' & Hγb●3 & omob↦ & Hγwb●3 & #AMb3 & Hγyb●3 & #YMIb3 & l₂↦ & #AGY3 & (Hγfen●3 & #HFM3 & #HFR3) & MIR3)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●3") as %[_ EQwromoa1'omoa3].

  rewrite (_: 1 - Z.of_nat i = Z.of_nat (1 - i))%Z; [|lia].
  wp_apply (AtomicSeen_concurrent_write _ _ _ _ _ _ V1 _ _ #i with "[$⊒l₂@hfen2 $l₂↦ $⊒V1]").
  { done. } { solve_ndisj. } { iFrame "△⊒V1". }
  iIntros (t3 Vl3 V3) "((%FRESHt3 & %ζ3t3 & %LeV1V3 & %NEqV1V3 & %NLeVl3V1 & %LeV1Vl3 & %LeVl3V3) &
    #⊒V3 & #⊒l₂@t3hfen2 & l₂↦)".
  have LThfen2t3 : (hfen2.(yield_obs) < t3)%positive.
  { apply FRESHt3. rewrite lookup_singleton. done. }

  set Ymsga' := Ymsga ++ [mkYieldMsg t3 Vl3].
  iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●3") as %[_ <-].
  iCombine "Hγya● Hγya●3" as "Hγya●".
  iMod (mono_list_auth_own_update Ymsga' with "Hγya●") as "[[Hγya● Hγya●3] #Hγya◯3]".
  { by apply prefix_app_r. }
  set yidxa3 := length Ymsga.
  iDestruct (mono_list_idx_own_get yidxa3 with "Hγya◯3") as "IDXyidxa3".
  { rewrite lookup_app_1_eq. done. }

  iAssert (YieldMsgInv l γgy γya Ymsga' i)%I with "[-]" as "#YMIa3'".
  { iApply big_sepL_snoc. iFrame "YMIa3". iExists _. iFrame "Hγya◯3".
    rewrite take_app_le; [|lia]. rewrite take_ge; [|lia]. iFrame "⊒Ymsga@V0".
    iSplitR; last iSplitR.
    - iPureIntro. rewrite app_length /=. lia.
    - iPureIntro. intros gen ymsg Hgen. simpl.
      have Le : (ymsg.(v_time) ≤ tb)%positive.
      { apply LEYmsgatb. rewrite elem_of_list_lookup. by eexists. }
      lia.
    - iEval (erewrite (AtomicSeen_mono_lookup_singleton _ _ _ t3);
        [|by rewrite lookup_insert]) in "⊒l₂@t3hfen2".
      repeat iExists _. iFrame "⊒l₂@t3hfen2". iPureIntro. simpl. solve_lat. }

  iAssert (AllGlobalYieldMsgs γi ti (<[t3:=(#i, Vl3)]> ζ3) i)%I with "[-]" as "#AGY3'".
  { iApply big_sepM_insert; [done|]. iFrame "AGY3".
    rewrite (@decide_False _ (t3 = ti)); [|lia].
    iExists i. repeat iExists _.
    iFrame "i↪γi IDXyidxa3". iPureIntro. split; [done|]. lia. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●3 omoa↦ Hγwa●3 Hγya●3 Hγb●3 omob↦ Hγwb●3 Hγyb●3 l₂↦ Hγfen●3 MIR3]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●3 omoa↦ Hγwa●3 Hγb●3 omob↦ Hγwb●3 Hγfen●3".
    iFrame "Hγya●3 Hγyb●3 l₂↦ MIR3 AMa3 AMb3 HFR3 HFM3 YMIa3' YMIb3 AGY3'". }

  iModIntro. wp_pure _ credit:"£". wp_bind FenceSC.

  (* Inv access 4: 2nd SC fence *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea4 omoa4 moa4 ufa4 Vba4 Ymsga4 ????? Eb4 omob4 mob4 ufb4 Vbb4
    Ymsgb4 Vbv4 ζ4 Hfen4) "(i↪γi' & Hγa●4 & omoa↦ & Hγwa●4 & #AMa4 & Hγya●4 & #YMIa4 &
    ni↪γi' & Hγb●4 & omob↦ & Hγwb●4 & #AMb4 & Hγyb●4 & #YMIb4 & l₂↦ & #AGY4 & (Hγfen●4 & #HFM4 & #HFR4) & MIR4)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●4") as %[_ EQwromoa1'omoa4].
  iDestruct (mono_list_auth_idx_lookup with "Hγfen●4 IDXfidx2") as %Hfen4fidx2.
  apply lookup_lt_Some in Hfen4fidx2 as LTfidx2fidx4.

  wp_apply (Fence_SC_hist with "i↪γi ni↪γi IDXeln1 IDXγwb@0 [$Hγfen●4 $HFR4 $HFM4 $⊒Mb]"); [solve_ndisj|lia|..].
  { iSplitL.
    - iDestruct (view_at_elim with "⊒V1 ⊒Ma1@V1") as "⊒Ma1".
      iApply (OmoEview_mono with "⊒Ma1"); set_solver-.
    - iDestruct (view_at_elim with "⊒V3 ⊒l₂@t3hfen2") as "Seen".
      iApply (AtomicSeen_mono_lookup_singleton _ _ _ t3 with "Seen").
      rewrite lookup_insert. done. }

  iIntros (hfen4 gena4 genb4 ea4 eb4 m4) "((Hγfen●4 & #HFM4' & #HFR4') & _ & #IDXγwb@genb4 &
    (_ & #⊒eb4 & #⊒l₂@hfen4) & (%Hgena4 & %Hgenb4 & %LEt3hfen4 & %GEgena4 & _))". clear ea4.

  iDestruct (mono_list_lb_own_get with "Hγfen●4") as "#Hγfen◯4".
  set fidx4 := length Hfen4.
  iDestruct (mono_list_idx_own_get fidx4 with "Hγfen◯4") as "IDXfidx4".
  { rewrite lookup_app_1_eq. done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●4 omoa↦ Hγwa●4 Hγya●4 Hγb●4 omob↦ Hγwb●4 Hγyb●4 l₂↦ Hγfen●4 MIR4]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●4 omoa↦ Hγwa●4 Hγb●4 omob↦ Hγwb●4 Hγfen●4".
    iFrame "Hγya●4 Hγyb●4 l₂↦ MIR4 AMa4 AMb4 HFR4' HFM4' YMIa4 YMIb4 AGY4". }

  iModIntro. wp_seq. iLöb as "IH". wp_pure _ credit:"£". wp_pures. wp_bind (!ᵃᶜ _)%E.
  rewrite (_: Z.to_nat (Z.of_nat (1 - i)) = 1 - i); [|lia].

  (* Inv access 5: read opposite party's flag location *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea5 omoa5 moa5 ufa5 Vba5 Ymsga5 ????? Eb5 omob5 mob5 ufb5 Vbb5
    Ymsgb5 Vbv5 ζ5 Hfen5) "(i↪γi' & Hγa●5 & omoa↦ & Hγwa●5 & #AMa5 & Hγya●5 & #YMIa5 &
    ni↪γi' & Hγb●5 & omob↦ & Hγwb●5 & #AMb5 & Hγyb●5 & #YMIb5 & l₂↦ & #AGY5 & (Hγfen●5 & #HFM5 & #HFR5) & MIR5)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●5") as %[_ EQwromoa1'omoa5].

  wp_apply (append_only_loc_acquire_read with "[$Hγb●5 $⊒eb4 $omob↦ $⊒V3]"); [solve_ndisj|].
  iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
    "(Pures & Hγb●5 & _ & #UBl5 & #el5✓eVl5 & #eln5✓eVln5 & #el5=eln5 & #⊒V5 & #⊒Mb5@V5 & omob↦)".
  iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV3Vl5V5 & eVln5EV & eVln5SYNC).

  iAssert (∃ (n5 : nat), ⌜ vl5 = #n5 ∧ (n5 = 0 ∨ n5 = 1) ⌝)%I with "[-]" as (n5) "[-> %CASEn5]".
  { iDestruct (big_sepL_lookup with "AMb5") as "H"; [exact Eqgenl5|].
    iDestruct "H" as (???) "(EINFO & [%EV %CONDn] & _)".
    iDestruct (OmoEinfo_agree with "el5✓eVl5 EINFO") as %<-. iClear "EINFO".
    rewrite eVl5EV in EV. inversion EV. subst vl5 V. clear EV.
    iExists _. iPureIntro. split; [done|]. lia. }

  iAssert (⌜ genb4 ≤ genl5 ⌝)%I with "[-]" as %LEgenb4genl5.
  { iDestruct (big_sepS_elem_of _ _ eb4 with "UBl5") as "eb4≤el5"; [set_solver-|].
    iDestruct (mono_list_auth_idx_lookup with "Hγwb●5 IDXγwb@genb4") as %Hgenb4'.
    iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event genb4) (wr_event genl5) with "Hγb●5 eb4≤el5") as %Le.
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. done. }

  destruct CASEn5 as [-> | ->].
  { (* Read 0. Acquired the lock *)

    (* Take the protected resource *)
    iDestruct "MIR5" as (Aa5 Ab5) "(Hγfa●' & Hγfb● & %NTAa5Ab5 & HAa5 & HAb5 & HAa5Ab5)".
    iDestruct (ghost_var_agree with "Hγfa● Hγfa●'") as %<-. iClear "HAa5".

    (* Is the other thread holding the lock? *)
    destruct Ab5.
    { (* The other thread is holding the lock. Derive contradiction. *)
      iDestruct "HAb5" as (???????????????? ymsgb eb eVb) "(ni↪γi' & i↪γi' & Hγwb● & Hγyb● & #IDXfidx₁ & #IDXfidx₂ &
        %LTfidx₁fidx₂ & #eb✓eVb & (%hfen₁ni & %LASTeb & %eVbEV) & [%LASTYmsgb5 %CONDymsgb] & CASEni)".
      rewrite (_: 1 - (1 - i) = i); [|lia].
      iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iClear "i↪γi' ni↪γi'".
      iDestruct (mono_list_auth_own_agree with "Hγwb●5 Hγwb●") as %[_ <-].
      iDestruct (mono_list_auth_own_agree with "Hγyb●5 Hγyb●") as %[_ <-].
      rewrite -omo_write_op_length in hfen₁ni.

      (* Compare timing of SC fences *)
      destruct (le_lt_dec fidx₁ fidx4) as [LEfidx₁fidx4|LTfidx4fidx₁].
      - (* Their first SC fence was earlier than our second SC fence *)
        (* We cannot read 0 from their flag location
           since their last message (value = 1) is transferred by SC fence *)
        iDestruct (fence_history_monotone with "IDXfidx₁ IDXfidx4 Hγfen●5 HFM5 HFR5") as %COND; [lia|].
        destruct COND as (_ & COND & _). destruct COND as (genb & genb' & hfen₁ni' & hfen4ni & LEgenbgenb').
        rewrite hfen₁ni in hfen₁ni'. inversion hfen₁ni'. subst genb. clear hfen₁ni'.
        rewrite Hgenb4 in hfen4ni. inversion hfen4ni. subst genb'. clear hfen4ni.

        apply lookup_lt_Some in Eqgenl5 as LTgenl5. rewrite -omo_write_op_length in LTgenl5.
        have EQ : genl5 = length omob5 - 1 by lia. subst genl5.

        rewrite last_lookup' -omo_write_op_length Eqgenl5 in LASTeb.
        inversion LASTeb. subst eb. clear LASTeb.
        iDestruct (OmoEinfo_agree with "el5✓eVl5 eb✓eVb") as %<-. iClear "eb✓eVb".
        rewrite eVl5EV in eVbEV. inversion eVbEV.
      - (* Our second SC fence was earlier than their first SC fence *)
        iDestruct "CASEni" as "[CASE|CASE]".
        + (* They read 0 from my location *)
          (* This is impossible since our write to 1 (latest msg) is transferred to them *)
          iDestruct "CASE" as (gena gena' ea eVa) "([%hfen₂i %LEgenagena'] & #IDXγwa@gena' & #ea✓eVa & %eVaEV)".
          iDestruct (fence_history_monotone with "IDXfidx4 IDXfidx₂ Hγfen●5 HFM5 HFR5") as %COND; [lia|].
          destruct COND as [COND _]. destruct COND as (?&?& hfen4i & hfen₂i' & LEgena4gena).
          rewrite Hgena4 in hfen4i. inversion hfen4i. subst x. clear hfen4i.
          rewrite hfen₂i in hfen₂i'. inversion hfen₂i'. subst x0. clear hfen₂i'.

          iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@gena'") as %Hgena'.
          rewrite omo_append_w_write_op in Hgena'. apply lookup_lt_Some in Hgena' as LTgena'.
          rewrite app_length -omo_write_op_length /= in LTgena'.
          have EQ : gena' = length omoa1 by lia. subst gena'.
          rewrite omo_write_op_length lookup_app_1_eq in Hgena'. inversion Hgena'. subst ea. clear Hgena'.

          iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea✓eVa") as %<-. iClear "ea✓eVa".
          rewrite eVln1EV in eVaEV. inversion eVaEV.
        + (* They read `i` from yield location *)
          (* Reason why this is impossible:
             By SC fence sync, our latest yield write -hb-> their latest yield write.
             So they cannot read any yield message written by us *)
          iDestruct "CASE" as (yidxa ymsga) "[#IDXyidxa %LEhfen₂ymsga]".
          iDestruct (fence_history_monotone with "IDXfidx4 IDXfidx₁ Hγfen●5 HFM5 HFR5") as %COND; [lia|].
          destruct COND as (_ & _ & LEhfen4hfen₁).
          have LTt3ymsga : (t3 < ymsga.(v_time))%positive by lia.

          iDestruct (mono_list_auth_idx_lookup with "Hγya● IDXyidxa") as %Ymsga'yidxa.
          apply lookup_lt_Some in Ymsga'yidxa as LTyidxa. rewrite app_length /= in LTyidxa.
          destruct (decide (yidxa = length Ymsga)) as [->|NEQyidxa].
          { rewrite lookup_app_1_eq in Ymsga'yidxa. inversion Ymsga'yidxa. subst ymsga. clear Ymsga'yidxa.
            simpl in LTt3ymsga. lia. }

          iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●5") as %[_ <-].
          iDestruct (big_sepL_lookup _ _ (length Ymsga) with "YMIa5") as "H".
          { rewrite lookup_app_1_eq. done. }
          iDestruct "H" as (?) "(Hγya◯ & %LElen & %INCtime & _)".

          have [ymsg Hymsg] : is_Some (Ymsg' !! yidxa).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγya◯") as "IDX"; [exact Hymsg|].
          iDestruct (mono_list_idx_agree with "IDXyidxa IDX") as %<-. iClear "IDX".

          have Hymsg' : take (length Ymsga) Ymsg' !! yidxa = Some ymsga.
          { rewrite lookup_take_Some. split; [done|]. lia. }
          apply INCtime in Hymsg'. simpl in Hymsg'. lia. }

    (* Resource is not taken by anyone.
       Now prove that we have observed enough view to get the resource *)
    iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●5") as %[_ <-].
    iAssert (P ∗ ⎡ mono_list_auth_own γwa (1/2)%Qp (omo_write_op omoa1') ⎤ ∗
      ⎡ mono_list_auth_own γwb (1 / 2) (omo_write_op omob5) ⎤ ∗
      ⎡ mono_list_auth_own γfen 1 Hfen5 ⎤ ∗
      ⎡ mono_list_auth_own γya (1 / 2) Ymsga' ⎤)%I
      with "[HAa5Ab5 Hγwa● Hγwb●5 Hγfen●5 Hγya●]" as "(P & Hγwa● & Hγwb●5 & Hγfen●5 & Hγya●)".
    { iDestruct "HAa5Ab5" as (Vb) "[P [CASE|[CASE|CASE]]]".
      - (* Resource holds at initial view *)
        iDestruct "CASE" as %->.
        iDestruct (view_at_elim with "⊒Vi P") as "P". iFrame.
      - (* Resource was previously released by me *)
        iDestruct "CASE" as (?????????????????????) "(i↪γi' & _ & #IDXfidx₁ & #IDXfidx₂ & %LTfidx₁fidx₂ &
          %hfen₁i & #IDXγwa@gena & #ea✓eVa & %eVaEV & #IDXγwa@Sgena & #ea'✓eVa' & %eVa'EV & _ & _ & _)".
        iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
        iClear "i↪γi'".

        iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@Sgena") as %HSgena.
        rewrite omo_append_w_write_op in HSgena. apply lookup_lt_Some in HSgena as LTSgena.
        rewrite app_length /= in LTSgena.
        destruct (decide (gena + 1 = length (omo_write_op omoa1))) as [EQ|NEQ].
        + rewrite EQ lookup_app_1_eq in HSgena. inversion HSgena. subst ea'. clear HSgena.
          iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea'✓eVa'") as %<-.
          rewrite eVln1EV in eVa'EV. inversion eVa'EV.
        + rewrite lookup_app_1_ne in HSgena; [|lia].
          iDestruct (big_sepL_lookup with "⊒esla") as "H"; [exact HSgena|].
          iDestruct "H" as (???) "(EINFO & %EV & ⊒V)".
          iDestruct (OmoEinfo_agree with "ea'✓eVa' EINFO") as %<-. iClear "EINFO".
          rewrite eVa'EV in EV. inversion EV. subst Vb. clear EV.
          have EQn : n = 0 by lia. subst n. clear H0.
          iDestruct (view_at_elim with "⊒V P") as "P". iFrame.
      - (* Resource was previously released by the opposite party *)
        iDestruct "CASE" as (?????????????? genb eb eb' eVb eVb' yidxb ymsgb) "(ni↪γi' & i↪γi' & #IDXfidx₁ & #IDXfidx₂ &
          %LTfidx₁fidx₂ & %hfen₁ni & #IDXγwb@genb & #eb✓eVb & %eVbEV & #IDXγwb@Sgenb & #eb'✓eVb' & %eVb'EV & #IDXyidxb &
          [%CONDymsgb %EQymsgbV] & CASEj)".
        rewrite (_: 1 - (1 - i) = i); [|lia].
        iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
        iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
        iClear "i↪γi' ni↪γi'".

        destruct (le_lt_dec fidx₁ fidx4) as [LEfidx₁fidx4|LTfidx4fidx₁].
        + (* Their first SC fence was earlier than our second SC fence *)
          (* Prove that we acquired enough view *)
          iDestruct (fence_history_monotone with "IDXfidx₁ IDXfidx4 Hγfen●5 HFM5 HFR5") as %COND; [lia|].
          destruct COND as (_ & COND & _). destruct COND as (?&?& hfen₁ni' & hfen4ni & LEgenbgenb4).
          rewrite hfen₁ni in hfen₁ni'. inversion hfen₁ni'. subst x. clear hfen₁ni'.
          rewrite Hgenb4 in hfen4ni. inversion hfen4ni. subst x0. clear hfen4ni.

          destruct (decide (genl5 = genb)) as [<-|NEQgenl5].
          { iDestruct (mono_list_auth_idx_lookup with "Hγwb●5 IDXγwb@genb") as %Hgenb.
            rewrite Eqgenl5 in Hgenb. inversion Hgenb. subst eb. clear Hgenb.
            iDestruct (OmoEinfo_agree with "el5✓eVl5 eb✓eVb") as %<-.
            rewrite eVl5EV in eVbEV. inversion eVbEV. }

          destruct (decide (genl5 = genb + 1)) as [->|NEQgenl5'].
          { iDestruct (mono_list_auth_idx_lookup with "Hγwb●5 IDXγwb@Sgenb") as %HSgenb.
            rewrite Eqgenl5 in HSgenb. inversion HSgenb. subst eb'. clear HSgenb.
            iDestruct (OmoEinfo_agree with "el5✓eVl5 eb'✓eVb'") as %<-.
            rewrite eVl5EV in eVb'EV. inversion eVb'EV. subst Vl5. clear eVb'EV.
            iDestruct (view_at_mono_2 _ V5 with "P") as "P"; [solve_lat|].
            iDestruct (view_at_elim with "⊒V5 P") as "P". iFrame. }

          iDestruct (big_sepL_lookup with "AMb5") as "H"; [exact Eqgenl5|].
          iDestruct "H" as (???) "(EINFO & [%EV _] & H)".
          iDestruct (OmoEinfo_agree with "el5✓eVl5 EINFO") as %<-. iClear "EINFO".
          rewrite eVl5EV in EV. inversion EV. subst Vb. clear EV.
          have EQn : n = 0 by lia. subst n. clear H0.

          iDestruct "H" as (?) "(Hγwb◯ & %LElen & Seen)".
          have [e He] : is_Some (esl' !! (genb + 1)).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγwb◯") as "IDX"; [exact He|].
          iDestruct (mono_list_idx_agree with "IDXγwb@Sgenb IDX") as %<-. iClear "IDX".

          have He' : take genl5 esl' !! (genb + 1) = Some eb'.
          { rewrite lookup_take_Some. split; [|lia]. done. }
          iEval (rewrite /FlagMsgViewObs big_sepL_lookup; [|exact He']) in "Seen".
          iDestruct "Seen" as (???) "(EINFO & %EV & ⊒V@Vl5)".
          iEval (rewrite view_at_objective_iff) in "EINFO".
          iDestruct (OmoEinfo_agree with "eb'✓eVb' EINFO") as %<-. iClear "EINFO".
          rewrite eVb'EV in EV. inversion EV. subst V2. clear EV.
          have EQn : n = 0 by lia. subst n. clear H0.

          iEval (rewrite view_at_unfold monPred_at_in) in "⊒V@Vl5".
          iDestruct "⊒V@Vl5" as %LeVVl5. subst V.
          iDestruct (view_at_mono_2 _ V5 with "P") as "P"; [solve_lat|].
          iDestruct (view_at_elim with "⊒V5 P") as "P". iFrame.
        + (* Our second SC fence was earlier than their first SC fence *)
          iDestruct "CASEj" as "[CASE|CASE]".
          * (* They read 0 from my flag location *)
            (* This is impossible since they must have seen our latest flag message 1 *)
            iDestruct "CASE" as (gena gena' ea eVa) "([%hfen₂i %LEgenagena'] & #IDXγwa@gena' & #ea✓eVa & %eVaEV)".
            iDestruct (fence_history_monotone with "IDXfidx4 IDXfidx₂ Hγfen●5 HFM5 HFR5") as %COND; [lia|].
            destruct COND as [COND _]. destruct COND as (?&?& hfen4i & hfen₂i' & LEgena4gena).
            rewrite Hgena4 in hfen4i. inversion hfen4i. subst x. clear hfen4i.
            rewrite hfen₂i in hfen₂i'. inversion hfen₂i'. subst x0. clear hfen₂i'.

            iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@gena'") as %Hgena'.
            rewrite omo_append_w_write_op in Hgena'. apply lookup_lt_Some in Hgena' as LTgena'.
            rewrite app_length -omo_write_op_length /= in LTgena'.
            have EQ : gena' = length omoa1 by lia. subst gena'.
            rewrite omo_write_op_length lookup_app_1_eq in Hgena'. inversion Hgena'. subst ea. clear Hgena'.

            iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea✓eVa") as %<-. iClear "ea✓eVa".
            rewrite eVln1EV in eVaEV. inversion eVaEV.
          * (* They read `j` from yield location *)
            (* Reason why this is impossible:
               By SC fence sync, our latest yield write -hb-> their latest yield write.
               So they cannot read any yield message written by us *)
            iDestruct "CASE" as (yidxa ymsga) "[#IDXyidxa %LEhfen₂ymsga]".
            iDestruct (fence_history_monotone with "IDXfidx4 IDXfidx₁ Hγfen●5 HFM5 HFR5") as %COND; [lia|].
            destruct COND as (_ & _ & LEhfen4hfen₁).
            have LTt3ymsga : (t3 < ymsga.(v_time))%positive by lia.

            iDestruct (mono_list_auth_idx_lookup with "Hγya● IDXyidxa") as %Ymsga'yidxa.
            apply lookup_lt_Some in Ymsga'yidxa as LTyidxa. rewrite app_length /= in LTyidxa.
            destruct (decide (yidxa = length Ymsga)) as [->|NEQyidxa].
            { rewrite lookup_app_1_eq in Ymsga'yidxa. inversion Ymsga'yidxa. subst ymsga. clear Ymsga'yidxa.
              simpl in LTt3ymsga. lia. }

            iDestruct (big_sepL_lookup _ _ (length Ymsga) with "YMIa5") as "H".
            { rewrite lookup_app_1_eq. done. }
            iDestruct "H" as (?) "(Hγya◯ & %LElen & %INCtime & _)".

            have [ymsg Hymsg] : is_Some (Ymsg' !! yidxa).
            { rewrite lookup_lt_is_Some. lia. }
            iDestruct (mono_list_idx_own_get with "Hγya◯") as "IDX"; [exact Hymsg|].
            iDestruct (mono_list_idx_agree with "IDXyidxa IDX") as %<-. iClear "IDX".

            have Hymsg' : take (length Ymsga) Ymsg' !! yidxa = Some ymsga.
            { rewrite lookup_take_Some. split; [done|]. lia. }
            apply INCtime in Hymsg'. simpl in Hymsg'. lia. }

    iAssert (⌜ gena2 = length omoa1 ⌝)%I with "[-]" as %->.
    { destruct (decide (gena2 = length omoa1)) as [->|NEQgena2]; [done|].
      iDestruct (mono_list_auth_idx_lookup with "Hγfen●5 IDXfidx2") as %Hfen5fidx2.
      iDestruct (big_sepL_lookup with "HFR5") as "H"; [exact Hfen5fidx2|].
      iDestruct "H" as (?????) "([%hfen2i _] & IDX & _)".
      rewrite Hgena2 in hfen2i. inversion hfen2i. subst gena. clear hfen2i.

      iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDX") as %Hlookup.
      apply lookup_lt_Some in Hlookup as LT.
      rewrite -omo_write_op_length omo_append_w_length in LT. lia. }

    iCombine "Hγfa● Hγfa●'" as "Hγfa●".
    iMod (ghost_var_update true with "Hγfa●") as "[Hγfa● Hγfa●']".
    iDestruct "Hγwa●" as "[Hγwa● Hγwa●']".
    iDestruct "Hγya●" as "[Hγya● Hγya●']".
    iDestruct (mono_list_lb_own_get with "Hγwb●5") as "#Hγwb◯5".

    iAssert (MutexInnerRes γfen γi γfa γfb Vi P i)%I with "[Hγfa●' Hγfb● Hγwa●' Hγya●']" as "MIR5".
    { iFrame "Hγfa●' Hγfb●". iSimpl. iSplitR.
      { iPureIntro. unfold not. intros H. done. } iSplitL; [|done].
      do 10 iExists _. iExists fidx2,fidx4. repeat iExists _.
      iFrame "i↪γi ni↪γi Hγwa●' Hγya●' IDXfidx2 IDXfidx4 eln1✓eVln1".
      rewrite -omo_write_op_length omo_append_w_length Nat.add_sub omo_append_w_write_op.
      rewrite eVln1EV !last_snoc. iSplitR; [iPureIntro; lia|]. iSplitR; [done|]. iSplitR; [done|].
      iLeft. repeat iExists _. iFrame "Hγwb◯5 el5✓eVl5". iPureIntro. rewrite eVl5EV. split_and!; try done. }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγa●5 omoa↦ Hγwa●5 Hγya●5 Hγb●5 omob↦ Hγwb●5 Hγyb●5 l₂↦ Hγfen●5 MIR5]") as "_".
    { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●5 omoa↦ Hγwa●5 Hγb●5 omob↦ Hγfen●5".
      rewrite omo_insert_r_write_op. iFrame "Hγwb●5".
      iFrame "Hγya●5 Hγyb●5 l₂↦ MIR5 AMa5 AMb5 HFR5 HFM5 YMIa5 YMIb5 AGY5". }

    iModIntro. wp_pures. iApply "HΦ". iFrame "P".
    iDestruct (view_at_elim with "⊒V1 SW@V1") as "SW".
    repeat iExists _. iSplitR; [done|]. iFrame "MInv ⊒Vi i↪γi ni↪γi IDXγwa@0 ⊒Ma IDXγwb@0 ⊒Mb".
    iFrame "⊒l₂@hfen4 SW Hγwa● Hγya● Hγfa●". iSplitL; last iSplitL; last iSplitL.
    - iPureIntro. lia.
    - rewrite !omo_append_w_write_op. iApply big_sepL_snoc. iFrame "⊒esla".
      repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitL; [done|]. done.
    - iApply big_sepL_snoc. iFrame "⊒Ymsga". simpl.
      iApply (monPred_in_mono with "⊒V3"). simpl. solve_lat.
    - iPureIntro. intros ymsga IN.
      rewrite elem_of_list_lookup in IN. destruct IN as [idx Hidx].
      destruct (decide (idx = length Ymsga)) as [->|NEQidx].
      + rewrite lookup_app_1_eq in Hidx. inversion Hidx. subst ymsga. clear Hidx.
        simpl. lia.
      + rewrite lookup_app_1_ne in Hidx; [|done].
        have IN' : ymsga ∈ Ymsga by rewrite elem_of_list_lookup; eexists.
        apply LEYmsgatb in IN'. lia. }

  (* Read 1. Continue operation *)
  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●5 omoa↦ Hγwa●5 Hγya●5 Hγb●5 omob↦ Hγwb●5 Hγyb●5 l₂↦ Hγfen●5 MIR5]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●5 omoa↦ Hγwa●5 Hγb●5 omob↦ Hγfen●5".
    rewrite omo_insert_r_write_op. iFrame "Hγwb●5".
    iFrame "Hγya●5 Hγyb●5 l₂↦ MIR5 AMa5 AMb5 HFR5 HFM5 YMIa5 YMIb5 AGY5". }

  iModIntro. wp_pure _ credit:"£". wp_pures. wp_bind (!ᵃᶜ _)%E. rewrite -[Z.to_nat 2]/(2%nat).

  (* Inv access 6: read yield location *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea6 omoa6 moa6 ufa6 Vba6 Ymsga6 ????? Eb6 omob6 mob6 ufb6 Vbb6
    Ymsgb6 Vbv6 ζ6 Hfen6) "(i↪γi' & Hγa●6 & omoa↦ & Hγwa●6 & #AMa6 & Hγya●6 & #YMIa6 &
    ni↪γi' & Hγb●6 & omob↦ & Hγwb●6 & #AMb6 & Hγyb●6 & #YMIb6 & l₂↦ & #AGY6 & (Hγfen●6 & #HFM6 & #HFR6) & MIR6)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●6") as %[_ EQwromoa1'omoa6].

  wp_apply (AtomicSeen_acquire_read with "[$⊒l₂@hfen4 $l₂↦ $⊒V5]"); [solve_ndisj|].
  iIntros (t6 v6 Vl6 V6 sζ6) "((%CONDsζ6 & %sζ6t6 & %LEhfen4t6 & %LeV5Vl6V6) & #⊒V6 & #⊒l₂@sζ6 & l₂↦)".
  have LEhfen4t6' : (hfen4.(yield_obs) ≤ t6)%positive.
  { apply LEhfen4t6. rewrite lookup_singleton. done. }
  have ζ6t6 : ζ6 !! t6 = Some (v6, Vl6).
  { destruct CONDsζ6 as [_ Sub]. rewrite map_subseteq_spec in Sub.
    apply Sub. done. }

  iDestruct (big_sepM_lookup with "AGY6") as "H"; [exact ζ6t6|].
  iEval (rewrite decide_False; [|lia]) in "H".
  iDestruct "H" as (?) "H".

  destruct (decide (j = i)) as [->|NEQji].
  { (* Read `i` from yield location. Retry *)
    iAssert (⌜ v6 = #i ⌝)%I with "[-]" as %->.
    { iDestruct "H" as (???????) "[[%EQ _] _]". inversion EQ. done. }
    iClear "H".

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγa●6 omoa↦ Hγwa●6 Hγya●6 Hγb●6 omob↦ Hγwb●6 Hγyb●6 l₂↦ Hγfen●6 MIR6]") as "_".
    { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●6 omoa↦ Hγwa●6 Hγb●6 omob↦ Hγwb●6 Hγfen●6".
      iFrame "Hγya●6 Hγyb●6 l₂↦ MIR6 AMa6 AMb6 HFR6 HFM6 YMIa6 YMIb6 AGY6". }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia]. wp_let. wp_op. wp_if.
    iApply ("IH" with "Hγfa● HΦ SW@V1 Hγwa● Hγya●"). }

  (* Read `1 - i` from yield location. Acquired the mutex *)
  iDestruct "H" as (?????? yidxb6) "([%EQ %CASE] & ni↪γi' & #IDXyidxb6)".
  destruct CASE as [-> | ->]; [lia|]. clear NEQji.
  inversion EQ. subst v6 V. clear EQ.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "ni↪γi'".

  (* Take the protected resource *)
  iDestruct "MIR6" as (Aa6 Ab6) "(Hγfa●' & Hγfb● & %NTAa6Ab6 & HAa6 & HAb6 & HAa6Ab6)".
  iDestruct (ghost_var_agree with "Hγfa● Hγfa●'") as %<-. iClear "HAa6".

  (* Is the other thread holding the lock? *)
  destruct Ab6.
  { (* The other thread is holding the lock. Derive contradiction *)
    iDestruct "HAb6" as (???????????????? ymsgb eb eVb) "(ni↪γi' & i↪γi' & Hγwb● & Hγyb● & #IDXfidx₁ & #IDXfidx₂ &
      %LTfidx₁fidx₂ & #eb✓eVb & (%hfen₁ni & %LASTeb & %eVbEV) & [%LASTYmsgb6 %CONDymsgb] & CASEni)".
    rewrite (_: 1 - (1 - i) = i); [|lia].
    iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
    iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
    iClear "i↪γi' ni↪γi'".
    iDestruct (mono_list_auth_own_agree with "Hγwb●6 Hγwb●") as %[_ <-].
    iDestruct (mono_list_auth_own_agree with "Hγyb●6 Hγyb●") as %[_ <-].
    rewrite -omo_write_op_length in hfen₁ni.

    destruct (le_lt_dec fidx₂ fidx2) as [LEfidx₂fidx2|LTfidx2fidx₂].
    - (* Their second SC fence was earlier than my first SC fence *)
      (* Reason for impossibility:
         Their last yield write -hb-> Our last yield write -po-> Our yield read.
         So we cannot read their yield message *)
      iDestruct (fence_history_monotone with "IDXfidx₂ IDXfidx2 Hγfen●6 HFM6 HFR6") as %COND; [lia|].
      destruct COND as (_ & _ & LEhfen₂hfen2).
      have LTymsgbt6 : (ymsgb.(v_time) < t6)%positive by lia.

      iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb6") as %Ymsgb6yidxb6.
      apply lookup_lt_Some in Ymsgb6yidxb6 as LTyidxb6.
      rewrite last_lookup' in LASTYmsgb6.

      destruct (decide (yidxb6 = length Ymsgb6 - 1)) as [->|NEQyidxb6].
      { rewrite Ymsgb6yidxb6 in LASTYmsgb6. inversion LASTYmsgb6. subst ymsgb.
        simpl in LTymsgbt6. lia. }

      iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact LASTYmsgb6|].
      iDestruct "H" as (?) "(Hγyb◯ & %LElen & %INCtime & _)".
      have [ymsg Hymsg] : is_Some (Ymsg' !! yidxb6).
      { rewrite lookup_lt_is_Some. lia. }
      iDestruct (mono_list_idx_own_get with "Hγyb◯") as "IDX"; [exact Hymsg|].
      iDestruct (mono_list_idx_agree with "IDXyidxb6 IDX") as %<-. iClear "IDX".

      have Hymsg' : take (length Ymsgb6 - 1) Ymsg' !! yidxb6 = Some (mkYieldMsg t6 Vl6).
      { rewrite lookup_take_Some. split; [done|]. lia. }
      apply INCtime in Hymsg'. simpl in Hymsg'. lia.
    - (* My first SC fence was earlier than their second SC fence *)
      iDestruct "CASEni" as "[CASE|CASE]".
      + (* They read 0 from our flag location *)
        (* This is impossible since we sent the observation of latest message of value 1 via fence *)
        iDestruct "CASE" as (gena gena' ea eVa) "([%hfen₂i %LEgenagena'] & #IDXγwa@gena' & #ea✓eVa & %eVaEV)".
        iDestruct (fence_history_monotone with "IDXfidx2 IDXfidx₂ Hγfen●6 HFM6 HFR6") as %COND; [lia|].
        destruct COND as [COND _]. destruct COND as (?&?& hfen2i & hfen₂i' & LEgena2gena).
        rewrite Hgena2 in hfen2i. inversion hfen2i. subst x. clear hfen2i.
        rewrite hfen₂i in hfen₂i'. inversion hfen₂i'. subst x0. clear hfen₂i'.

        iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@gena'") as %Hgena'.
        rewrite omo_append_w_write_op in Hgena'.
        apply lookup_lt_Some in Hgena' as LTgena'. rewrite app_length /= -omo_write_op_length in LTgena'.
        have EQ : gena' = length omoa1 by lia. subst gena'.
        rewrite omo_write_op_length lookup_app_1_eq in Hgena'. inversion Hgena'. subst ea. clear Hgena'.
        iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea✓eVa") as %<-. iClear "ea✓eVa".
        rewrite eVln1EV in eVaEV. inversion eVaEV.
      + (* They read `i` from yield location *)
        (* Reason why this is impossible: if we compare timestamps,
           Their last yield write < Their yield read ≤ My yield write
           < My yield read (their message) ≤ Their last yield message *)
        iDestruct "CASE" as (yidxa ymsga) "[#IDXyidxa %LEhfen₂ymsga]".

        (* Their last yield write ≤ Their yield read *)
        have LE1 : (ymsgb.(v_time) ≤ ymsga.(v_time))%positive by lia.

        (* Their yield read ≤ My yield write *)
        iAssert (⌜ (ymsga.(v_time) ≤ t3)%positive ⌝)%I with "[-]" as %LE2.
        { iDestruct (mono_list_auth_idx_lookup with "Hγya● IDXyidxa") as %Ymsga'yidxa.
          apply lookup_lt_Some in Ymsga'yidxa as LTyidxa. rewrite app_length /= in LTyidxa.

          destruct (decide (yidxa = length Ymsga)) as [->|NEQyidxa].
          { rewrite lookup_app_1_eq in Ymsga'yidxa. inversion Ymsga'yidxa. subst ymsga.
            iPureIntro. simpl. lia. }

          iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●6") as %[_ <-].
          iDestruct (big_sepL_lookup _ _ (length Ymsga) with "YMIa6") as "H".
          { rewrite lookup_app_1_eq. done. }
          iDestruct "H" as (?) "(Hγya◯ & %LElen & %INCtime & _)".

          have [ymsg Hymsg] : is_Some (Ymsg' !! yidxa).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγya◯") as "IDX"; [exact Hymsg|].
          iDestruct (mono_list_idx_agree with "IDXyidxa IDX") as %<-. iClear "IDX".

          have Hymsg' : take (length Ymsga) Ymsg' !! yidxa = Some ymsga.
          { rewrite lookup_take_Some. split; [done|]. lia. }
          apply INCtime in Hymsg'. simpl in Hymsg'. iPureIntro. done. }

        (* My yield write ≤ My yield read *)
        have LE3 : (t3 ≤ t6)%positive by lia.

        (* My yield read ≤ Their last yield write *)
        iAssert (⌜ (t6 ≤ ymsgb.(v_time))%positive ⌝)%I with "[-]" as %LE4.
        { iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb6") as %Hyidxb6.
          apply lookup_lt_Some in Hyidxb6 as LTyidxb6.
          rewrite last_lookup' in LASTYmsgb6.

          destruct (decide (yidxb6 = length Ymsgb6 - 1)) as [->|NEQyidxb6].
          { rewrite LASTYmsgb6 in Hyidxb6. inversion Hyidxb6. subst ymsgb.
            iPureIntro. simpl. done. }

          iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact LASTYmsgb6|].
          iDestruct "H" as (?) "(Hγyb◯ & %LElen & %INCtime & _)".

          have [ymsg Hymsg] : is_Some (Ymsg' !! yidxb6).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγyb◯") as "IDX"; [exact Hymsg|].
          iDestruct (mono_list_idx_agree with "IDXyidxb6 IDX") as %<-. iClear "IDX".

          have Hymsg' : take (length Ymsgb6 - 1) Ymsg' !! yidxb6 = Some (mkYieldMsg t6 Vl6).
          { rewrite lookup_take_Some. split; [done|]. lia. }
          apply INCtime in Hymsg'. simpl in Hymsg'. iPureIntro. done. }

        (* Finish the proof by showing that there should be strict inequality *)
        have EQ : t6 = t3 by lia. subst t6.
        iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●6") as %[_ <-].
        iDestruct (big_sepL_lookup _ _ (length Ymsga) with "YMIa6") as "H".
        { rewrite lookup_app_1_eq. done. }
        iDestruct "H" as (?) "(_ & _ & _ & _ & H)". simpl.
        iDestruct "H" as (??) "[Seen _]".

        iDestruct (AtomicPtsTo_AtomicSeen_latest with "l₂↦ Seen") as %Sub.
        have ζ6t3 : ζ6 !! t3 = Some (#i, V).
        { rewrite map_subseteq_spec in Sub. apply Sub. rewrite lookup_singleton. done. }
        rewrite ζ6t6 in ζ6t3. inversion ζ6t3. lia. }

  (* Resource is not taken by anyone.
     Now prove that we have observed enough view to get the resource *)
  iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●6") as %[_ <-].
  iAssert (P ∗ ⎡ mono_list_auth_own γwa (1/2)%Qp (omo_write_op omoa1') ⎤ ∗
    ⎡ mono_list_auth_own γwb (1 / 2) (omo_write_op omob6) ⎤ ∗
    ⎡ mono_list_auth_own γfen 1 Hfen6 ⎤ ∗
    ⎡ mono_list_auth_own γya (1 / 2) Ymsga' ⎤ ∗
    ⎡ mono_list_auth_own γyb (1 / 2) Ymsgb6 ⎤)%I
    with "[HAa6Ab6 Hγwa● Hγwb●6 Hγfen●6 Hγya● Hγyb●6]" as "(P & Hγwa● & Hγwb●6 & Hγfen●6 & Hγya● & Hγyb●6)".
  { iDestruct "HAa6Ab6" as (Vb) "[P [CASE|[CASE|CASE]]]".
    - (* Resource holds at initial view *)
      iDestruct "CASE" as %->.
      iDestruct (view_at_elim with "⊒Vi P") as "P". iFrame.
    - (* Resource was previously released by me *)
      iDestruct "CASE" as (?????????????????????) "(i↪γi' & _ & #IDXfidx₁ & #IDXfidx₂ & %LTfidx₁fidx₂ &
        %hfen₁i & #IDXγwa@gena & #ea✓eVa & %eVaEV & #IDXγwa@Sgena & #ea'✓eVa' & %eVa'EV & _ & _ & _)".
      iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iClear "i↪γi'".

      iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@Sgena") as %HSgena.
      rewrite omo_append_w_write_op in HSgena. apply lookup_lt_Some in HSgena as LTSgena.
      rewrite app_length /= in LTSgena.
      destruct (decide (gena + 1 = length (omo_write_op omoa1))) as [EQ|NEQ].
      + rewrite EQ lookup_app_1_eq in HSgena. inversion HSgena. subst ea'. clear HSgena.
        iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea'✓eVa'") as %<-.
        rewrite eVln1EV in eVa'EV. inversion eVa'EV.
      + rewrite lookup_app_1_ne in HSgena; [|lia].
        iDestruct (big_sepL_lookup with "⊒esla") as "H"; [exact HSgena|].
        iDestruct "H" as (???) "(EINFO & %EV & ⊒V)".
        iDestruct (OmoEinfo_agree with "ea'✓eVa' EINFO") as %<-. iClear "EINFO".
        rewrite eVa'EV in EV. inversion EV. subst Vb. clear EV.
        have EQn : n = 0 by lia. subst n. clear H0.
        iDestruct (view_at_elim with "⊒V P") as "P". iFrame.
    - (* Resource was previously released by the opposite party *)
      iDestruct "CASE" as (?????????????? genb eb eb' eVb eVb' yidxb ymsgb) "(ni↪γi' & i↪γi' & #IDXfidx₁ & #IDXfidx₂ &
        %LTfidx₁fidx₂ & %hfen₁ni & #IDXγwb@genb & #eb✓eVb & %eVbEV & #IDXγwb@Sgenb & #eb'✓eVb' & %eVb'EV & #IDXyidxb &
        [%CONDymsgb %EQymsgbV] & CASEj)".
      rewrite (_: 1 - (1 - i) = i); [|lia].
      iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iClear "i↪γi' ni↪γi'".

      destruct (le_lt_dec fidx₂ fidx2) as [LEfidx₂fidx2|LTfidx2fidx₂].
      + (* Their second SC fence was earlier than our first SC fence *)
        (* Prove that we acquired the view *)
        iDestruct (fence_history_monotone with "IDXfidx₂ IDXfidx2 Hγfen●6 HFM6 HFR6") as %COND; [lia|].
        destruct COND as (_ & _ & LEhfen₂hfen2).
        have LTymsgbv6 : (ymsgb.(v_time) < t6)%positive by lia.

        iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb6") as %Hyidxb6.
        iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb") as %Hyidxb.
        apply lookup_lt_Some in Hyidxb6 as LTyidxb6.
        apply lookup_lt_Some in Hyidxb as LTyidxb.

        destruct (le_lt_dec yidxb6 yidxb) as [LEyidxb6yidxb|LTyidxbyidxb6].
        { destruct (decide (yidxb = yidxb6)) as [->|NEQyidxb].
          { iDestruct (mono_list_idx_agree with "IDXyidxb6 IDXyidxb") as %<-.
            simpl in LTymsgbv6. lia. }

          iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact Hyidxb|].
          iDestruct "H" as (?) "(Hγyb◯ & %LElen & %INCtime & _)".
          have [ymsg Hymsg] : is_Some (Ymsg' !! yidxb6).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγyb◯") as "IDX"; [exact Hymsg|].
          iDestruct (mono_list_idx_agree with "IDXyidxb6 IDX") as %<-. iClear "IDX".

          have Hymsg' : take yidxb Ymsg' !! yidxb6 = Some (mkYieldMsg t6 Vl6).
          { rewrite lookup_take_Some. split; [done|]. lia. }
          apply INCtime in Hymsg'. simpl in Hymsg'. lia. }

        iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact Hyidxb6|].
        iDestruct "H" as (?) "(Hγyb◯ & %LElen & %INCtime & Seen & _)". simpl.
        have [ymsg Hymsg] : is_Some (Ymsg' !! yidxb).
        { rewrite lookup_lt_is_Some. lia. }
        iDestruct (mono_list_idx_own_get with "Hγyb◯") as "IDX"; [exact Hymsg|].
        iDestruct (mono_list_idx_agree with "IDXyidxb IDX") as %<-. iClear "IDX".

        have Hymsg' : take yidxb6 Ymsg' !! yidxb = Some ymsgb.
        { rewrite lookup_take_Some. split; [done|]. lia. }
        iEval (rewrite /YieldMsgViewObs big_sepL_lookup; [|exact Hymsg']) in "Seen".
        iEval (rewrite EQymsgbV view_at_unfold monPred_at_in) in "Seen".
        iDestruct "Seen" as %LeVVl6. subst Vb.
        iDestruct (view_at_mono_2 _ V6 with "P") as "P"; [solve_lat|].
        iDestruct (view_at_elim with "⊒V6 P") as "P". iFrame.
      + (* Our first SC fence was earlier than their second SC fence *)
        iDestruct "CASEj" as "[CASE|CASE]".
        * (* They read 0 from our flag location *)
          (* This is impossible since they must have seen our latest flag message 1 *)
          iDestruct "CASE" as (gena gena' ea eVa) "([%hfen₂i %LEgenagena'] & #IDXγwa@gena' & #ea✓eVa & %eVaEV)".
          iDestruct (fence_history_monotone with "IDXfidx2 IDXfidx₂ Hγfen●6 HFM6 HFR6") as %COND; [lia|].
          destruct COND as [COND _]. destruct COND as (?&?& hfen2i & hfen₂i' & LEgena2gena).
          rewrite Hgena2 in hfen2i. inversion hfen2i. subst x. clear hfen2i.
          rewrite hfen₂i in hfen₂i'. inversion hfen₂i'. subst x0. clear hfen₂i'.

          iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@gena'") as %Hgena'.
          rewrite omo_append_w_write_op in Hgena'.
          apply lookup_lt_Some in Hgena' as LTgena'. rewrite app_length /= -omo_write_op_length in LTgena'.
          have EQ : gena' = length omoa1 by lia. subst gena'.
          rewrite omo_write_op_length lookup_app_1_eq in Hgena'. inversion Hgena'. subst ea. clear Hgena'.
          iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea✓eVa") as %<-. iClear "ea✓eVa".
          rewrite eVln1EV in eVaEV. inversion eVaEV.
        * (* They read `i` from yield location *)
          (* Prove that we acquired view *)
          iDestruct "CASE" as (yidxa ymsga) "[#IDXyidxa %LEhfen₂ymsga]".
          iDestruct (fence_history_monotone with "IDXfidx2 IDXfidx₂ Hγfen●6 HFM6 HFR6") as %COND; [lia|].
          destruct COND as (_ & _ & LEhfen2hfen₂).

          iAssert (⌜ (ymsga.(v_time) ≤ t3)%positive ⌝)%I with "[-]" as %LTymsgat3.
          { iDestruct (mono_list_auth_idx_lookup with "Hγya● IDXyidxa") as %Hyidxa.
            apply lookup_lt_Some in Hyidxa as LTyidxa. rewrite app_length /= in LTyidxa.

            destruct (decide (yidxa = length Ymsga)) as [->|NEQyidxa].
            { rewrite lookup_app_1_eq in Hyidxa. inversion Hyidxa. subst ymsga. clear Hyidxa.
              iPureIntro. simpl. done. }

            iDestruct (big_sepL_lookup _ _ (length Ymsga) with "YMIa6") as "H".
            { rewrite lookup_app_1_eq. done. }
            iDestruct "H" as (?) "(Hγya◯ & %LElen & %INCtime & _)".
            have [ymsg Hymsg] : is_Some (Ymsg' !! yidxa).
            { rewrite lookup_lt_is_Some. lia. }
            iDestruct (mono_list_idx_own_get with "Hγya◯") as "IDX"; [exact Hymsg|].
            iDestruct (mono_list_idx_agree with "IDXyidxa IDX") as %<-. iClear "IDX".

            have Hymsg' : take (length Ymsga) Ymsg' !! yidxa = Some ymsga.
            { rewrite lookup_take_Some. split; [done|]. lia. }
            apply INCtime in Hymsg'. simpl in Hymsg'. iPureIntro. done. }

          iAssert (⌜ (ymsgb.(v_time) < t6)%positive ⌝)%I with "[-]" as %LTymsgbt6.
          { destruct (decide (ymsga.(v_time) = ymsgb.(v_time)))
              as [EQymsgaymsgb|NEQymsgaymsgb]; [|iPureIntro; lia].

            iDestruct (mono_list_auth_idx_lookup with "Hγya● IDXyidxa") as %Hyidxa.
            iDestruct (big_sepL_lookup with "YMIa6") as "H"; [exact Hyidxa|].
            iDestruct "H" as (?) "(_ & _ & _ & _ & (%&%& Seen1 & _))".

            iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb") as %Hyidxb.
            iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact Hyidxb|].
            iDestruct "H" as (?) "(_ & _ & _ & _ & (%&%& Seen2 & _))".

            iDestruct (AtomicSeen_union_equiv with "Seen1 Seen2") as %EQ.
            rewrite -EQymsgaymsgb in EQ.
            apply (f_equal ((!!) ymsga.(v_time))) in EQ.
            rewrite lookup_union_l' in EQ; [|by rewrite lookup_singleton].
            rewrite lookup_union_l' in EQ; [|by rewrite lookup_singleton].
            rewrite !lookup_singleton in EQ. inversion EQ. lia. }

          iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb6") as %Hyidxb6.
          iDestruct (mono_list_auth_idx_lookup with "Hγyb●6 IDXyidxb") as %Hyidxb.
          destruct (le_lt_dec yidxb6 yidxb) as [LEyidxb6yidxb|LTyidxbyidxb6].
          { destruct (decide (yidxb = yidxb6)) as [->|NEQyidxb].
            { iDestruct (mono_list_idx_agree with "IDXyidxb6 IDXyidxb") as %<-.
              simpl in LTymsgbt6. lia. }

            iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact Hyidxb|].
            iDestruct "H" as (?) "(Hγyb◯ & %LElen & %INCtime & _)".
            have [ymsg Hymsg] : is_Some (Ymsg' !! yidxb6).
            { rewrite lookup_lt_is_Some. lia. }
            iDestruct (mono_list_idx_own_get with "Hγyb◯") as "IDX"; [exact Hymsg|].
            iDestruct (mono_list_idx_agree with "IDXyidxb6 IDX") as %<-. iClear "IDX".

            have Hymsg' : take yidxb Ymsg' !! yidxb6 = Some (mkYieldMsg t6 Vl6).
            { rewrite lookup_take_Some. split; [done|]. lia. }
            apply INCtime in Hymsg'. simpl in Hymsg'. lia. }

          iDestruct (big_sepL_lookup with "YMIb6") as "H"; [exact Hyidxb6|].
          iDestruct "H" as (?) "(Hγyb◯ & %LElen & %INCtime & Seen & _)". simpl.
          have [ymsg Hymsg] : is_Some (Ymsg' !! yidxb).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγyb◯") as "IDX"; [exact Hymsg|].
          iDestruct (mono_list_idx_agree with "IDXyidxb IDX") as %<-. iClear "IDX".

          have Hymsg' : take yidxb6 Ymsg' !! yidxb = Some ymsgb.
          { rewrite lookup_take_Some. split; [done|]. lia. }
          iEval (rewrite /YieldMsgViewObs big_sepL_lookup; [|exact Hymsg']) in "Seen".
          iEval (rewrite EQymsgbV view_at_unfold monPred_at_in) in "Seen".
          iDestruct "Seen" as %LeVVl6. subst Vb.
          iDestruct (view_at_mono_2 _ V6 with "P") as "P"; [solve_lat|].
          iDestruct (view_at_elim with "⊒V6 P") as "P". iFrame. }

  iAssert (⌜ gena2 = length omoa1 ⌝)%I with "[-]" as %->.
  { destruct (decide (gena2 = length omoa1)) as [->|NEQgena2]; [done|].
    iDestruct (mono_list_auth_idx_lookup with "Hγfen●6 IDXfidx2") as %Hfen6fidx2.
    iDestruct (big_sepL_lookup with "HFR6") as "H"; [exact Hfen6fidx2|].
    iDestruct "H" as (?????) "([%hfen2i _] & IDX & _)".
    rewrite Hgena2 in hfen2i. inversion hfen2i. subst gena. clear hfen2i.

    iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDX") as %Hlookup.
    apply lookup_lt_Some in Hlookup as LT.
    rewrite -omo_write_op_length omo_append_w_length in LT. lia. }

  iCombine "Hγfa● Hγfa●'" as "Hγfa●".
  iMod (ghost_var_update true with "Hγfa●") as "[Hγfa● Hγfa●']".
  iDestruct "Hγwa●" as "[Hγwa● Hγwa●']".
  iDestruct "Hγya●" as "[Hγya● Hγya●']".
  iDestruct (mono_list_lb_own_get with "Hγwb●6") as "#Hγwb◯6".

  iAssert (MutexInnerRes γfen γi γfa γfb Vi P i)%I with "[Hγfa●' Hγfb● Hγwa●' Hγya●']" as "MIR6".
  { iFrame "Hγfa●' Hγfb●". iSimpl. iSplitR.
    { iPureIntro. unfold not. intros H. done. } iSplitL; [|done].
    do 10 iExists _. iExists fidx2,fidx4. repeat iExists _.
    iFrame "i↪γi ni↪γi Hγwa●' Hγya●' IDXfidx2 IDXfidx4 eln1✓eVln1".
    rewrite -omo_write_op_length omo_append_w_length Nat.add_sub omo_append_w_write_op.
    rewrite eVln1EV !last_snoc. iSplitR; [iPureIntro; lia|]. iSplitR; [done|]. iSplitR; [done|].
    iRight. repeat iExists _. iFrame "IDXyidxb6". iPureIntro. simpl. lia. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●6 omoa↦ Hγwa●6 Hγya●6 Hγb●6 omob↦ Hγwb●6 Hγyb●6 l₂↦ Hγfen●6 MIR6]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●6 omoa↦ Hγwa●6 Hγb●6 omob↦ Hγwb●6 Hγfen●6".
    iFrame "Hγya●6 Hγyb●6 l₂↦ MIR6 AMa6 AMb6 HFR6 HFM6 YMIa6 YMIb6 AGY6". }

  iModIntro. wp_pures. rewrite bool_decide_true; [|lia]. wp_pures.
  iApply "HΦ". iFrame "P".
  iDestruct (view_at_elim with "⊒V1 SW@V1") as "SW".
  repeat iExists _. iSplitR; [done|]. iFrame "MInv ⊒Vi i↪γi ni↪γi IDXγwa@0 ⊒Ma IDXγwb@0 ⊒Mb".
  iFrame "⊒l₂@hfen4 SW Hγwa● Hγya● Hγfa●". iSplitL; last iSplitL; last iSplitL.
  - iPureIntro. lia.
  - rewrite !omo_append_w_write_op. iApply big_sepL_snoc. iFrame "⊒esla".
    repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitL; [done|]. done.
  - iApply big_sepL_snoc. iFrame "⊒Ymsga". simpl.
    iApply (monPred_in_mono with "⊒V3"). simpl. solve_lat.
  - iPureIntro. intros ymsga IN.
    rewrite elem_of_list_lookup in IN. destruct IN as [idx Hidx].
    destruct (decide (idx = length Ymsga)) as [->|NEQidx].
    + rewrite lookup_app_1_eq in Hidx. inversion Hidx. subst ymsga. clear Hidx.
      simpl. lia.
    + rewrite lookup_app_1_ne in Hidx; [|done].
      have IN' : ymsga ∈ Ymsga by rewrite elem_of_list_lookup; eexists.
      apply LEYmsgatb in IN'. lia.
Qed.

Lemma peterson_release_spec :
  peterson_release_spec' code_peterson.peterson_release Mutex.
Proof.
  rewrite /peterson_release_spec'. intros.
  iIntros "[M P] HΦ".

  iDestruct "M" as (???????????????????) "([%Hγg %CONDi] & #MInv & #⊒Vi & #i↪γi &
    #IDXγwa@0 & #⊒Ma & #ni↪γi & #IDXγwb@0 & #⊒Mb & #⊒l₂@tb & %LEtitb & SW & Hγwa● &
    #⊒esla & Hγya● & #⊒Ymsga & %LEYmsgatb & Hγfa● & _)".
  iCombine "⊒Vi ⊒esla ⊒Ymsga P" as "RES".
  iDestruct (view_at_intro with "RES") as (V0) "[#⊒V0 (#⊒Vi@V0 & #⊒esla@V0 & #⊒Ymsga@V0 & P@V0)]".

  wp_lam. wp_pure _ credit:"£".
  rewrite (_: Z.to_nat (Z.of_nat i) = i); [|lia].

  (* Inv access 1: release write 0 *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (????? Ea1 omoa1 moa1 ufa1 Vba1 Ymsga1 ????? Eb1 omob1 mob1 ufb1 Vbb1
    Ymsgb1 Vbv1 ζ1 Hfen1) "(i↪γi' & Hγa●1 & omoa↦ & Hγwa●1 & #AMa1 & Hγya●1 & #YMIa1 &
    ni↪γi' & Hγb●1 & omob↦ & Hγwb●1 & #AMb1 & Hγyb●1 & #YMIb1 & l₂↦ & #AGY1 & (Hγfen●1 & #HFM1 & #HFR1) & MIR1)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●1") as %[_ ->].

  wp_apply (append_only_loc_write _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Hγa●1 $⊒Ma $SW $omoa↦ $⊒V0]").
  { done. } { solve_ndisj. } { done. } { done. }
  iIntros (Vl1 V1 eVln1 el1 eVl1) "((%LASTel1 & %LeV0V1 & %NEqV0V1 & %NLeV1V0 & <- &
    %eVln1EV & %eVln1SYNC) & #⊒V1 & Hγa●1 & _ & #el1✓eVl1 & #eln1✓eVln1 & [SW@V1 #⊒Ma1@V1] & omoa↦)".
  set omoa1' := omo_append_w omoa1 (length Ea1) [].
  rewrite (_: LitInt 0 = LitInt (Z.of_nat 0)) in eVln1EV; last first.
  { rewrite (_: 0 = Z.of_nat 0)%Z; [|lia]. done. }

  (* Update ghost resources *)
  iDestruct "MIR1" as (Aa1 Ab1) "(Hγfa●' & Hγfb● & %NTAa1Ab1 & HAa1 & HAb1 & HAa1Ab1)".
  iDestruct (ghost_var_agree with "Hγfa● Hγfa●'") as %<-.
  iCombine "Hγfa● Hγfa●'" as "Hγfa●".
  iMod (ghost_var_update false with "Hγfa●") as "[Hγfa● Hγfa●']".

  iAssert (⌜ Ab1 = false ⌝)%I with "[]" as %->.
  { destruct Ab1; done. } iClear "HAb1 HAa1Ab1".

  iDestruct "HAa1" as (???????????????????) "(i↪γi' & ni↪γi' & Hγwa●' & Hγya●' & #IDXfidx₁ & #IDXfidx₂ & %LTfidx₁fidx₂ &
    #ea✓eVa & (%hfen₁i & %LASTea & %eVaEV) & [%LASTYmsga %CONDymsga] & CASE)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●'") as %[_ <-]. iCombine "Hγwa● Hγwa●'" as "Hγwa●".
  iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●'") as %[_ <-]. iCombine "Hγya● Hγya●'" as "Hγya●".
  iDestruct (mono_list_auth_own_agree with "Hγya● Hγya●1") as %[_ <-]. iCombine "Hγya● Hγya●1" as "Hγya●".
  iDestruct (mono_list_lb_own_get with "Hγya●") as "#Hγya◯".

  set Ymsga' := Ymsga ++ [mkYieldMsg ymsga.(v_time) V1].
  iMod (mono_list_auth_own_update Ymsga' with "Hγya●") as "[[Hγya● Hγya●1] #Hγya◯']".
  { by apply prefix_app_r. }
  iDestruct (mono_list_idx_own_get (length Ymsga) with "Hγya◯'") as "IDXyidxa1".
  { rewrite lookup_app_1_eq. done. }

  iCombine "Hγwa● Hγwa●1" as "Hγwa●".
  iMod (mono_list_auth_own_update (omo_write_op omoa1') with "Hγwa●") as "[[Hγwa● Hγwa●1] #Hγwa◯]".
  { rewrite omo_append_w_write_op. by apply prefix_app_r. }

  (* Put the resource into the invariant *)
  iAssert (MutexInnerRes γfen γi γfa γfb Vi P i)%I with "[P@V0 Hγfa●' Hγfb● CASE]" as "MIR1".
  { iFrame "Hγfa●' Hγfb●". iSplitR.
    { iPureIntro. unfold not. intros H. done. } iSplitR; [done|]. iSplitR; [done|].
    iDestruct (view_at_mono_2 _ V1 with "P@V0") as "$"; [solve_lat|].
    iRight. iLeft. rewrite -omo_write_op_length in hfen₁i.
    rewrite last_lookup' -omo_write_op_length in LASTea.
    iDestruct (mono_list_idx_own_get (length omoa1 - 1) with "Hγwa◯") as "IDXea".
    { rewrite omo_append_w_write_op lookup_app_l; [done|]. by apply lookup_lt_Some in LASTea. }
    iDestruct (mono_list_idx_own_get (length omoa1) with "Hγwa◯") as "IDXeln1".
    { rewrite omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }
    apply lookup_lt_Some in LASTea as LTomoa1. rewrite -omo_write_op_length in LTomoa1.

    do 10 iExists _. iExists fidx₁,fidx₂,_,_,(length omoa1 - 1),ea,(length Ea1),_,_,(length Ymsga),_.
    rewrite Nat.sub_add; [|lia]. iFrame "i↪γi ni↪γi IDXfidx₁ IDXfidx₂ IDXea ea✓eVa IDXeln1 eln1✓eVln1".
    iFrame "IDXyidxa1 CASE". iPureIntro. rewrite eVaEV eVln1EV /=. split_and!; try done; lia. }

  iAssert (AllFlagMsgs γa γwa (omo_write_op omoa1'))%I with "[-]" as "#AMa1'".
  { rewrite !omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AMa1".
    repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitR; [iPureIntro; split; [done|]; lia|].
    simpl. iExists _. iFrame "Hγwa◯". rewrite app_length /=. iSplitR; [iPureIntro; lia|].
    rewrite take_app_le; [|lia]. rewrite take_ge; [|lia]. iFrame "⊒esla@V0". }

  iAssert (YieldMsgInv l γgy γya Ymsga' i)%I with "[-]" as "#YMIa1'".
  { iApply big_sepL_snoc. iFrame "YMIa1". iExists _. iFrame "Hγya◯". iSplitR; [done|].
    rewrite take_ge; [|lia]. simpl. iFrame "⊒Ymsga@V0". iSplit.
    - iIntros (gen ymsg Hymsg). apply lookup_lt_Some in Hymsg as LTgen.
      rewrite last_lookup' in LASTYmsga.
      destruct (decide (gen = length Ymsga - 1)) as [->|NEQgen].
      { rewrite LASTYmsga in Hymsg. inversion Hymsg. done. }

      iDestruct (big_sepL_lookup with "YMIa1") as "H"; [exact LASTYmsga|].
      iDestruct "H" as (?) "(Hγya◯'' & %LElen & %INCkey & _)".
      have [ymsg' Hymsg'] : is_Some (Ymsg' !! gen).
      { rewrite lookup_lt_is_Some. lia. }
      iDestruct (mono_list_idx_own_get with "Hγya◯''") as "IDX"; [exact Hymsg'|].
      iDestruct (mono_list_idx_own_get with "Hγya◯") as "IDX'"; [exact Hymsg|].
      iDestruct (mono_list_idx_agree with "IDX' IDX") as %<-. iClear "IDX IDX'".

      have Hymsg'' : take (length Ymsga - 1) Ymsg' !! gen = Some ymsg.
      { rewrite lookup_take_Some. split; [done|]. lia. }
      apply INCkey in Hymsg''. simpl in Hymsg''. iPureIntro. lia.
    - rewrite last_lookup' in LASTYmsga.
      iDestruct (big_sepL_lookup with "YMIa1") as "H"; [exact LASTYmsga|].
      iDestruct "H" as (?) "(_ & _ & _ & _ & (%&%& Seen & %Le))".
      repeat iExists _. iFrame "Seen".

      iEval (rewrite /YieldMsgViewObs big_sepL_lookup; [|exact LASTYmsga]) in "⊒Ymsga@V0".
      iEval (rewrite view_at_unfold monPred_at_in) in "⊒Ymsga@V0".
      iDestruct "⊒Ymsga@V0" as %LeymsgaV0. iPureIntro. solve_lat. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●1 omoa↦ Hγwa●1 Hγya●1 Hγb●1 omob↦ Hγwb●1 Hγyb●1 l₂↦ Hγfen●1 MIR1]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●1 omoa↦ Hγwa●1 Hγb●1 omob↦ Hγwb●1 Hγfen●1".
    iFrame "Hγya●1 Hγyb●1 l₂↦ MIR1 AMa1' AMb1 HFR1 HFM1 YMIa1' YMIb1 AGY1". }

  iModIntro. iApply "HΦ".
  iDestruct (view_at_elim with "⊒V1 SW@V1") as "SW".
  iDestruct "Hγwa●" as "[Hγwa● Hγwa●']".
  iDestruct "Hγya●" as "[Hγya● Hγya●']".
  repeat iExists _. iSplitR; [done|]. iFrame "MInv ⊒Vi i↪γi ni↪γi IDXγwa@0 ⊒Ma IDXγwb@0 ⊒Mb Hγfa●".
  iFrame "⊒l₂@tb SW Hγwa● Hγya● Hγwa●' Hγya●'". iSplitR; [done|]. iSplitL; last iSplitL.
  - rewrite !omo_append_w_write_op. iApply big_sepL_snoc. iFrame "⊒esla".
    repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitR; [done|]. iFrame "⊒V1".
  - iApply big_sepL_snoc. iFrame "⊒Ymsga". simpl. iFrame "⊒V1".
  - iPureIntro. intros ymsg IN. rewrite elem_of_app elem_of_list_singleton in IN.
    destruct IN as [IN | ->]; [by apply LEYmsgatb|]. simpl.
    rewrite last_lookup' in LASTYmsga. apply LEYmsgatb.
    rewrite elem_of_list_lookup. by eexists.
Qed.

End proof_peterson.

Definition peterson_impl `{!noprolG Σ, !atomicG Σ, !petersonG Σ}
  : peterson_spec Σ := {|
    spec_peterson.peterson_new_spec := peterson_new_spec;
    spec_peterson.peterson_acquire_spec := peterson_acquire_spec;
    spec_peterson.peterson_release_spec := peterson_release_spec;
 |}.
