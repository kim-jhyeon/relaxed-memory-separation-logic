From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.lock Require Import code_flag_mutex spec_flag_mutex.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.

(* Type of states synchronized by SC fence, appearing in the SC protocol (§4.2) *)
(* length 2 tuple of observed generations of each flag *)
Definition HistFence_type := list nat.

Class flagMutexG Σ := FlagMutexG {
  #[local] flagMutex_omoG :: omoGeneralG Σ;
  #[local] flagMutex_aolG :: appendOnlyLocG Σ;
  #[local] flagMutex_fence_histG :: mono_listG HistFence_type Σ;
  #[local] flagMutex_gnameG :: ghost_mapG Σ nat (gname * gname * gname * gname);
  #[local] flagMutex_wrG :: mono_listG event_id Σ;
  #[local] flagMutex_ownerG :: ghost_varG Σ bool;
}.

Definition flagMutexΣ : gFunctors := #[
  omoGeneralΣ;
  appendOnlyLocΣ;
  mono_listΣ HistFence_type;
  ghost_mapΣ nat (gname * gname * gname * gname);
  mono_listΣ event_id;
  ghost_varΣ bool
].

Global Instance subG_flagMutexΣ {Σ} : subG flagMutexΣ Σ → flagMutexG Σ.
Proof. solve_inG. Qed.

Section proof_flag_mutex.
Context `{!noprolG Σ, !atomicG Σ, !flagMutexG Σ}.
Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Definition fmN : namespace := nroot .@ "flag_mutex".

Implicit Types
  (γg γfen γi γo γf : gname) (l : loc) (i : nat) (Vi : view)
  (Hfen : list HistFence_type) (hfen : HistFence_type)
.

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* Observation of message view of all messages with value 0 *)
Definition MsgViewObs (γl : gname) (esl : list event_id) : vProp :=
  [∗ list] el ∈ esl,
    ∃ eVl (n : nat) V,
      OmoEinfo γl el eVl ∗ ⌜ loc_event_msg eVl.(type) = (#n, V) ⌝ ∗
      match n with
      | 0 => ⊒V
      | S _ => emp
      end.

(* Inv 1: Values are either 0 or 1 *)
(* Inv 2: Message view grows monotonically between all messages with value 0 *)
Definition AllMsgs (γl γwl : gname) (esl : list event_id) : vProp :=
  [∗ list] gen↦el ∈ esl,
    ∃ eVl (n : nat) V,
      OmoEinfo γl el eVl ∗ ⌜ loc_event_msg eVl.(type) = (#n, V) ∧ (0 ≤ n ≤ 1) ⌝ ∗
      match n with
      | 0 =>
          ∃ esl',
            ⎡ mono_list_lb_own γwl esl' ⎤ ∗ ⌜ gen ≤ length esl' ⌝ ∗
            @{V} MsgViewObs γl (take gen esl')
      | S _ => emp
      end
  .

Definition LastReleasedBy γfen γi Vb j : vProp :=
  ∃ (γa' γsa' γwa' γfa' γb' γsb' γwb' γfb' : gname) fidx (hfen : HistFence_type) genb genb' eb eVb
      gena ea ea' eVa eVa',
    ⎡ j ↪[γi]□ (γa', γsa', γwa', γfa') ⎤ ∗
    ⎡ (1 - j) ↪[γi]□ (γb', γsb', γwb', γfb') ⎤ ∗

    (* Last released party `j` acquired the mutex by `fidx`th fence *)
    ⎡ mono_list_idx_own γfen fidx hfen ⎤ ∗
    ⌜ hfen !! j = Some gena ∧ hfen !! (1 - j) = Some genb ∧ genb ≤ genb' ⌝ ∗

    (* `j` was able to read 0 from opposite party *)
    ⎡ mono_list_idx_own γwb' genb' eb ⎤ ∗
    OmoEinfo γb' eb eVb ∗ ⌜ (loc_event_msg eVb.(type)).1 = #0%nat ⌝ ∗

    (* Message view written when releasing the mutex contains the view
       at which the lock-protected resource `P` holds *)
    ⎡ mono_list_idx_own γwa' gena ea ⎤ ∗
    OmoEinfo γa' ea eVa ∗ ⌜ (loc_event_msg eVa.(type)).1 = #1%nat ⌝ ∗
    ⎡ mono_list_idx_own γwa' (gena + 1)%nat ea' ⎤ ∗
    OmoEinfo γa' ea' eVa' ∗ ⌜ loc_event_msg eVa'.(type) = (#0%nat, Vb) ⌝.

(* Corresponds to `acquirable` assertion in Fig. 8 (§4.2) *)
(* Asserts that thread `j` was able to acquire the lock *)
Definition acquirable γfen γa' γb' γwb' esla' j : vProp :=
  ∃ fidx hfen ea eVa eb eVb genb genb',
    (* Announcement of intention (i.e., thread `j` wrote 1 to its flag location and performed SC fence) *)
    OmoEinfo γa' ea eVa ∗ ⎡ mono_list_idx_own γfen fidx hfen ⎤ ∗
    ⌜ hfen !! j = Some (length esla' - 1) ∧ last esla' = Some ea ∧ (loc_event_msg eVa.(type)).1 = #1%nat ⌝ ∗
    (* Opponent's lack of intention *)
    ⌜ hfen !! (1 - j) = Some genb ∧ genb ≤ genb' ⌝ ∗
    ⎡ mono_list_idx_own γwb' genb' eb ⎤ ∗
    OmoEinfo γb' eb eVb ∗ ⌜ (loc_event_msg eVb.(type)).1 = #0%nat ⌝.

Definition MutexInnerRes γfen γa γwa γfa γb γwb γfb γi Vi (P : vProp) i (esla eslb : list event_id) : vProp :=
  ∃ (Aa Ab : bool),
    (* `Aa`: Is the thread `i` holding the lock? *)
    (* `Ab`: Is the thread `1-i` holding the lock? *)
    ⎡ ghost_var γfa (1/2)%Qp Aa ⎤ ∗ ⎡ ghost_var γfb (1/2)%Qp Ab ⎤ ∗

    (* It should not happen that both threads are holding the lock at the same time *)
    ⌜ ¬(Aa && Ab) ⌝ ∗

    (* If thread `i` is holding the lock, then it was able to acquire the lock *)
    (if Aa then acquirable γfen γa γb γwb esla i else emp) ∗

    (* If thread `1-i` is holding the lock, then it was able to acquire the lock *)
    (if Ab then acquirable γfen γb γa γwa eslb (1 - i) else emp) ∗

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
Definition Seen γa γb ea eb : vProp :=
  OmoEview γa {[ea]} ∗ OmoEview γb {[eb]}.

Definition HistFenceRes γa γwa γb γwb i Hfen : vProp :=
  [∗ list] hfen ∈ Hfen,
    ∃ gena genb ea eb,
      ⌜ hfen !! i = Some gena ∧ hfen !! (1 - i) = Some genb ⌝ ∗
      ⎡ mono_list_idx_own γwa gena ea ⎤ ∗
      ⎡ mono_list_idx_own γwb genb eb ⎤ ∗
      <sc> Seen γa γb ea eb.

Definition HistFenceMono γfen Hfen i : vProp :=
  [∗ list] gen↦hfen ∈ Hfen,
    ∃ Hfen',
      ⎡ mono_list_lb_own γfen Hfen' ⎤ ∗
      ⌜ gen ≤ length Hfen'
      ∧ ∀ fidx hfen',
          Hfen' !! fidx = Some hfen' → fidx < gen →
          ∃ gena gena' genb genb',
            hfen !! i = Some gena ∧ hfen' !! i = Some gena' ∧ gena' ≤ gena ∧
            hfen !! (1 - i) = Some genb ∧ hfen' !! (1 - i) = Some genb' ∧ genb' ≤ genb ⌝.

(* SC history assertion *)
(* γfen, γa, γwa, γb, γwb: unique identifiers for ghost resources.
      `γfen` corresponds to the ghost name for the SC protocol (§4.2 in the paper),
      `γa`, `γwa`: ghost resources for the thread `i`
      `γb`, `γwb`: ghost resources for the thread `1-i`
   i: thread index, either 0 or 1
   Hfen: history (list) of states of resources synchronized by SC fences *)
Definition ScHist γfen γa γwa γb γwb i Hfen : vProp :=
  (* Authoritative ownership of the list `Hfen` *)
  ⎡ mono_list_auth_own γfen 1 Hfen ⎤ ∗
  (* `Hfen` is sorted in the increasing order of states *)
  HistFenceMono γfen Hfen i ∗
  (* Observation of each state in `Hfen` under SC modality `<sc>` *)
  HistFenceRes γa γwa γb γwb i Hfen.

(* Main invariant of flag mutex *)
(* Note that this is parametric w.r.t. thread index `i` (i ∈ {0, 1}).
   See "MutexInternalInv_wlog" lemma for reference.
   We take this approach to make our verification generic to the thread index `i`.
   Otherwise, we have to do case analysis on `i`
    and choose approrpriate points-to resources whenever reading from flag location. *)
Definition MutexInternalInv γfen γi Vi l (P : vProp) i : vProp :=
  ∃ (γa γsa γwa γfa : gname) Ea omoa moa ufa Vba (γb γsb γwb γfb : gname) Eb omob mob ufb Vbb Hfen,
    (* Points to resource on the flag location for thread `i` *)
    ⎡ i ↪[γi]□ (γa, γsa, γwa, γfa) ⎤  ∗
    OmoAuth γa γsa (1/2)%Qp Ea omoa moa loc_interpretable ∗
    @{Vba} append_only_loc (l >> i) γa ufa swriter ∗
    ⎡ mono_list_auth_own γwa (1/2)%Qp (omo_write_op omoa) ⎤ ∗
    AllMsgs γa γwa (omo_write_op omoa) ∗

    (* Points to resource on the flag location for thread `1-i` *)
    ⎡ (1 - i) ↪[γi]□ (γb, γsb, γwb, γfb) ⎤ ∗
    OmoAuth γb γsb (1/2)%Qp Eb omob mob loc_interpretable ∗
    @{Vbb} append_only_loc (l >> (1 - i)) γb ufb swriter ∗
    ⎡ mono_list_auth_own γwb (1/2)%Qp (omo_write_op omob) ⎤ ∗
    AllMsgs γb γwb (omo_write_op omob) ∗

    (* Global fence history *)
    ScHist γfen γa γwa γb γwb i Hfen ∗

    (* Ownership of lock-protected resource `P` *)
    MutexInnerRes γfen γa γwa γfa γb γwb γfb γi Vi P i (omo_write_op omoa) (omo_write_op omob).

Definition InternInv γfen γi Vi l P i := inv fmN (MutexInternalInv γfen γi Vi l P i).

(* Ownership of the mutex resource by thread `i` (i ∈ {0, 1}) *)
Definition Mutex γg l P i (locked : bool) : vProp :=
  ∃ γfen γi Vi (γa γsa γwa γfa : gname) esla (γb γsb γwb γfb : gname),
    ⌜ γg = encode (γfen, γi, Vi) ∧ (0 ≤ i ≤ 1) ⌝ ∗
    InternInv γfen γi Vi l P i ∗

    (* Observation of initial view *)
    ⊒Vi ∗

    (* Observation of initialization of each field *)
    ⎡ i ↪[γi]□ (γa, γsa, γwa, γfa) ⎤  ∗
    ⎡ mono_list_idx_own γwa 0 0 ⎤ ∗ OmoEview γa {[0]} ∗
    ⎡ (1 - i) ↪[γi]□ (γb, γsb, γwb, γfb) ⎤ ∗
    ⎡ mono_list_idx_own γwb 0 0 ⎤ ∗ OmoEview γb {[0]} ∗

    (* Single-writer permission and full observation *)
    swriter_token (l >> i) γa esla ∗
    ⎡ mono_list_auth_own γwa (1/2)%Qp esla ⎤ ∗
    MsgViewObs γa esla ∗

    (* Ghost resource on `locked`. Am I holding the lock? *)
    ⎡ ghost_var γfa (1/2)%Qp locked ⎤.

Local Instance MutexInternalInv_objective γfen γi Vi l P i :
  Objective (MutexInternalInv γfen γi Vi l P i).
Proof. apply _. Qed.

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma MutexInternalInv_wlog γfen γi Vi l P i :
  (0 ≤ i ≤ 1) →
  MutexInternalInv γfen γi Vi l P 0 ⊣⊢ MutexInternalInv γfen γi Vi l P i.
Proof.
  intros CONDi. destruct (decide (i = 0)) as [->|NEQi]; [done|].
  have EQi : i = 1 by lia. subst i. clear CONDi NEQi.
  iSplit; iIntros "Inv".
  - iDestruct "Inv" as (???????????????????) "H".
    simpl. iExists γb,γsb,γwb,γfb,Eb,omob,mob,ufb,Vbb,γa,γsa,γwa,γfa,Ea,omoa,moa,ufa,Vba,Hfen.
    iDestruct "H" as "($&$&$&$&$&$&$&$&$&$& ($& HFM & HFR) & MIR)".
    iSplitR "MIR"; first iSplitL "HFM".
    + iApply (big_sepL_impl with "HFM"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (?) "[$ [%Le %COND]]". iPureIntro. split; [done|].
      intros fidx' hfen' Hfidx' LT.
      eapply COND in LT as COND'; [|done]. des.
      exists genb,genb',gena,gena'. done.
    + iApply (big_sepL_impl with "HFR"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (????) "([%Hgena %Hgenb] & IDXgena & IDXgenb & SC)".
      iExists genb,gena,eb,ea. iSplitR; [done|]. iFrame.
      iApply (sc_mono with "SC"). iIntros "[$ $]".
    + iDestruct "MIR" as (??) "($ & $ & %NTAaAb & $ & $ & HAaAb)". iSplitR.
      { iPureIntro. by destruct Aa, Ab. }
      destruct (decide (¬(Ab || Aa))) as [Cond|Cond]; [|done].
      have [EQa EQb] : Aa = false ∧ Ab = false by destruct Aa, Ab.
      subst Aa Ab. iSimpl in "HAaAb".
      iDestruct "HAaAb" as (?) "[$ [CASE|[CASE|CASE]]]".
      * iLeft. iFrame "CASE".
      * iRight. iRight. iFrame "CASE".
      * iRight. iLeft. iFrame "CASE".
  - iDestruct "Inv" as (???????????????????) "H".
    simpl. iExists γb,γsb,γwb,γfb,Eb,omob,mob,ufb,Vbb,γa,γsa,γwa,γfa,Ea,omoa,moa,ufa,Vba,Hfen.
    iDestruct "H" as "($&$&$&$&$&$&$&$&$&$& ($& HFM & HFR) & MIR)".
    iSplitR "MIR"; first iSplitL "HFM".
    + iApply (big_sepL_impl with "HFM"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (?) "[$ [%Le %COND]]". iPureIntro. split; [done|].
      intros fidx' hfen' Hfidx' LT.
      eapply COND in LT as COND'; [|done]. des.
      exists genb,genb',gena,gena'. done.
    + iApply (big_sepL_impl with "HFR"). iModIntro.
      iIntros (fidx hfen Hfidx) "H". simpl.
      iDestruct "H" as (????) "([%Hgena %Hgenb] & IDXgena & IDXgenb & SC)".
      iExists genb,gena,eb,ea. iSplitR; [done|]. iFrame.
      iApply (sc_mono with "SC"). iIntros "[$ $]".
    + iDestruct "MIR" as (??) "($ & $ & %NTAaAb & $ & $ & HAaAb)". iSplitR.
      { iPureIntro. by destruct Aa, Ab. }
      destruct (decide (¬(Ab || Aa))) as [Cond|Cond]; [|done].
      have [EQa EQb] : Aa = false ∧ Ab = false by destruct Aa, Ab.
      subst Aa Ab. iSimpl in "HAaAb".
      iDestruct "HAaAb" as (?) "[$ [CASE|[CASE|CASE]]]".
      * iLeft. iFrame "CASE".
      * iRight. iRight. iFrame "CASE".
      * iRight. iLeft. iFrame "CASE".
Qed.

Lemma Fence_SC_hist gena ea genb eb i Hfen γfen γi γa γsa γwa γfa γb γsb γwb γfb tid (E : coPset) :
  ↑histN ⊆ E →
  (0 ≤ i ≤ 1) → (* `i` is a valid thread id, i.e., either 0 or 1 *)
  ⎡ i ↪[γi]□ (γa, γsa, γwa, γfa) ⎤  -∗
  ⎡ (1 - i) ↪[γi]□ (γb, γsb, γwb, γfb) ⎤ -∗
  ⎡ mono_list_idx_own γwa gena ea ⎤ -∗
  ⎡ mono_list_idx_own γwb genb eb ⎤ -∗
  {{{ (* SC history assertion  *)
      ScHist γfen γa γwa γb γwb i Hfen ∗
      (* New observation to transfer to other threads *)
      Seen γa γb ea eb }}}
    FenceSC @ tid; E
  {{{ hfen gena' genb' ea' eb', RET #☠;
      let Hfen' := Hfen ++ [hfen] in
      (* Updated SC history assertion with new state `hfen` added *)
      ScHist γfen γa γwa γb γwb i Hfen' ∗

      (* New observation from SC fence *)
      ⎡ mono_list_idx_own γwa gena' ea' ⎤ ∗
      ⎡ mono_list_idx_own γwb genb' eb' ⎤ ∗
      Seen γa γb ea' eb' ∗

      (* Guarantees that our observation was transferred by SC fence *)
      ⌜ hfen !! i = Some gena' ∧ hfen !! (1 - i) = Some genb'
      ∧ gena ≤ gena' ∧ genb ≤ genb' ⌝ }}}.
Proof.
  iIntros (SubE CONDi) "#i↪γi #ni↪γi #IDXγwa@gena #IDXγwb@genb".
  iIntros (Φ) "!> [(Hγfen● & #HFM & #HFR) [#⊒ea #⊒eb]] HΦ". wp_apply wp_fupd.

  (* Case analysis: is there previous SC fence? *)
  destruct (decide (Hfen = [])) as [->|NEQHfen].
  - iMod sc_True_intro as "#True@sc".

    wp_apply (wp_sc_fence false false _ (OmoEview γa {[ea]} ∗ OmoEview γb {[eb]})%I
      with "[$True@sc]"); [solve_ndisj|iFrame "#"|].
    iIntros "[_ #Res@sc]".

    set hfen := if decide (i = 0) then [gena; genb] else [genb; gena].
    iMod (mono_list_auth_own_update [hfen] with "Hγfen●") as "[Hγfen● #Hγfen◯]".
    { by apply prefix_nil. }

    iModIntro. iApply "HΦ". iFrame "Hγfen●".
    iSplitL; first iSplitL.
    + iApply big_sepL_singleton. iFrame "Hγfen◯". iPureIntro. simpl. split; [lia|].
      intros fidx hfen' Hfidx LT. lia.
    + iApply big_sepL_singleton. repeat iExists _. iFrame "IDXγwa@gena IDXγwb@genb Res@sc".
      iPureIntro. destruct (decide (i = 0)) as [->|NEQi]; [done|].
      have EQi : i = 1 by lia. subst i. done.
    + iFrame "IDXγwa@gena IDXγwb@genb ⊒ea ⊒eb". iPureIntro.
      destruct (decide (i = 0)) as [->|NEQi]; [done|].
      have EQi : i = 1 by lia. subst i. done.
  - have [hfenf LASTHfen] : is_Some (last Hfen) by rewrite last_is_Some.
    rewrite last_lookup' in LASTHfen.
    iDestruct (big_sepL_lookup with "HFR") as "H"; [exact LASTHfen|].
    iDestruct "H" as (genaf genbf eaf ebf) "([%Hgenaf %Hgenbf] & IDXγwa@genaf & IDXγwb@genbf & Obs@sc)".

    wp_apply (wp_sc_fence false false _ (OmoEview γa {[ea]} ∗ OmoEview γb {[eb]})%I
      with "[$Obs@sc]"); [solve_ndisj|iFrame "#"|].
    iIntros "[[#⊒eaf #⊒ebf] #Res@sc]".

    set gena' := gena `max` genaf.
    set genb' := genb `max` genbf.
    set hfen := if decide (i = 0) then [gena'; genb'] else [genb'; gena'].
    iMod (mono_list_auth_own_update (Hfen ++ [hfen]) with "Hγfen●") as "[Hγfen● #Hγfen◯]".
    { by apply prefix_app_r. }

    set ea' := if decide (gena ≤ genaf) then eaf else ea.
    set eb' := if decide (genb ≤ genbf) then ebf else eb.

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

    iModIntro. iApply ("HΦ" $! _ gena' genb' ea' eb').
    iFrame "Hγfen● ⊒ea' ⊒eb'". iSplitL; first iSplitL.
    + iApply big_sepL_snoc. iFrame "HFM". iFrame "Hγfen◯".
      rewrite app_length /=. iSplit; [iPureIntro; lia|].
      iIntros (fidx hfen' Hfidx LTfidx).
      rewrite lookup_app_l in Hfidx; [|lia].
      destruct (decide (fidx = length Hfen - 1)) as [->|NEQhfen].
      { rewrite LASTHfen in Hfidx. inversion Hfidx. subst hfen'. clear Hfidx.
        iPureIntro. exists gena',genaf,genb',genbf.
        destruct (decide (i = 0)) as [->|NEQi].
        - split_and!; try done; try lia.
        - have EQi : i = 1 by lia. subst i.
          split_and!; try done; try lia. }

      iDestruct (big_sepL_lookup with "HFM") as "H"; [exact LASTHfen|].
      iDestruct "H" as (?) "[Hγfen◯' [%Le %COND]]".

      have [hfen'' Hfidx'] : is_Some (Hfen' !! fidx).
      { rewrite lookup_lt_is_Some. lia. }
      iDestruct (mono_list_idx_own_get fidx with "Hγfen◯") as "IDX".
      { rewrite lookup_app_l; [done|lia]. }
      iDestruct (mono_list_idx_own_get fidx with "Hγfen◯'") as "IDX'"; [done|].
      iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-.

      apply COND in Hfidx' as H; [|lia].
      destruct H as (genaf' & gena'' & genbf' & genb'' & Hgenaf' & Hgena'' &
        LEgena''genaf' & Hgenbf' & Hgenb'' & LEgenb''genbf').
      rewrite Hgenaf in Hgenaf'. inversion Hgenaf'. subst genaf'. clear Hgenaf'.
      rewrite Hgenbf in Hgenbf'. inversion Hgenbf'. subst genbf'. clear Hgenbf'.
      iPureIntro. exists gena',gena'',genb',genb''.
      destruct (decide (i = 0)) as [->|NEQi].
      * split_and!; try done; try lia.
      * have EQi : i = 1 by lia. subst i. split_and!; try done; try lia.
    + iApply big_sepL_snoc. iFrame "HFR".
      destruct (le_lt_dec gena genaf) as [LE1|LT1];
      destruct (le_lt_dec genb genbf) as [LE2|LT2].
      * iFrame "IDXγwa@genaf IDXγwb@genbf Obs@sc". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite !Nat.max_r; [|lia..]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite !Nat.max_r; [|lia..]. done.
      * iFrame "IDXγwa@genaf IDXγwb@genb".
        iDestruct "Obs@sc" as "[H1 _]".
        iDestruct "Res@sc" as "[_ H2]".
        rewrite -sc_sep. iFrame "H1 H2". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite Nat.max_r; [|lia]. rewrite Nat.max_l; [|lia]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite Nat.max_l; [|lia]. rewrite Nat.max_r; [|lia]. done.
      * iFrame "IDXγwa@gena IDXγwb@genbf".
        iDestruct "Obs@sc" as "[_ H1]".
        iDestruct "Res@sc" as "[H2 _]".
        rewrite -sc_sep. iFrame "H1 H2". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite Nat.max_l; [|lia]. rewrite Nat.max_r; [|lia]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite Nat.max_r; [|lia]. rewrite Nat.max_l; [|lia]. done.
      * iFrame "IDXγwa@gena IDXγwb@genb Res@sc". iPureIntro.
        destruct (decide (i = 0)) as [->|NEQi].
        -- subst hfen gena' genb'. rewrite !Nat.max_l; [|lia..]. done.
        -- have EQi : i = 1 by lia. subst i hfen gena' genb'.
           rewrite !Nat.max_l; [|lia..]. done.
    + iFrame "IDXγwa@gena' IDXγwb@genb'". iPureIntro.
      destruct (decide (i = 0)) as [->|NEQi].
      * split_and!; try done; try lia.
      * have EQi : i = 1 by lia. subst i. split_and!; try done; try lia.
Qed.

Lemma fence_history_monotone fidx1 fidx2 hfen1 hfen2 i γfen γa γwa γb γwb Hfen q :
  fidx1 ≤ fidx2 →
  ⎡ mono_list_idx_own γfen fidx1 hfen1 ⎤ -∗
  ⎡ mono_list_idx_own γfen fidx2 hfen2 ⎤ -∗
  ⎡ mono_list_auth_own γfen q Hfen ⎤ -∗
  HistFenceMono γfen Hfen i -∗
  HistFenceRes γa γwa γb γwb i Hfen -∗
  ⌜ ∃ gena gena' genb genb',
      hfen1 !! i = Some gena ∧ hfen2 !! i = Some gena' ∧ gena ≤ gena' ∧
      hfen1 !! (1 - i) = Some genb ∧ hfen2 !! (1 - i) = Some genb' ∧ genb ≤ genb' ⌝.
Proof.
  iIntros (LEfidx1fidx2) "#IDXfidx1 #IDXfidx2 Hγfen● #HFM #HFR".
  iDestruct (mono_list_auth_idx_lookup with "Hγfen● IDXfidx2") as %Hfenfidx2.
  destruct (decide (fidx2 = fidx1)) as [->|NEQfidx2fidx1].
  { iDestruct (mono_list_idx_agree with "IDXfidx1 IDXfidx2") as %<-.
    iDestruct (big_sepL_lookup with "HFR") as "H"; [exact Hfenfidx2|].
    iDestruct "H" as (????) "[[%hfen1i %hfen1ni] _]".
    iPureIntro. exists gena,gena,genb,genb. split_and!; try done. }

  iDestruct (big_sepL_lookup with "HFM") as "H"; [exact Hfenfidx2|].
  iDestruct "H" as (?) "[Hγfen◯ [%Le %COND]]".
  have [hfen Hfen'fidx1] : is_Some (Hfen' !! fidx1).
  { rewrite lookup_lt_is_Some. lia. }
  iDestruct (mono_list_idx_own_get with "Hγfen◯") as "IDX"; [exact Hfen'fidx1|].
  iDestruct (mono_list_idx_agree with "IDXfidx1 IDX") as %<-. iClear "IDX".

  apply COND in Hfen'fidx1 as COND'; [|lia].
  iPureIntro. des. do 4 eexists. done.
Qed.

Lemma flag_mutex_new_spec :
  flag_mutex_new_spec' code_flag_mutex.flag_mutex_new Mutex.
Proof.
  rewrite /flag_mutex_new_spec'. intros.
  iIntros "P HΦ". wp_apply wp_fupd. wp_lam.
  wp_apply new_delete.wp_new; [done|lia|done|].
  iIntros (l) "([†l|%] & l↦ & _)"; [|lia].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "l↦" as "[l↦ l₁↦]".

  wp_pures. rewrite shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

  iCombine "l↦ l₁↦ P" as "RES".
  iDestruct (view_at_intro with "RES") as (V) "[#⊒V (l↦ & l₁↦ & P)]".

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

  iMod (mono_list_own_alloc [0]) as (γwa) "[[Hγwa● Hγwa●'] #Hγwa◯]".
  iMod (mono_list_own_alloc [0]) as (γwb) "[[Hγwb● Hγwb●'] #Hγwb◯]".
  iMod (ghost_var_alloc false) as (γfa) "[Hγfa● Hγfa●']".
  iMod (ghost_var_alloc false) as (γfb) "[Hγfb● Hγfb●']".
  iMod (@ghost_map_alloc_empty _ nat (gname * gname * gname * gname)) as (γi) "Hγi●".
  iMod (ghost_map_insert_persist 0 (γa, γsa, γwa, γfa) with "Hγi●") as "[Hγi● #u0↪γi]"; [done|].
  iMod (ghost_map_insert_persist 1 (γb, γsb, γwb, γfb) with "Hγi●") as "[Hγi● #u1↪γi]"; [done|].
  iMod (mono_list_own_alloc (@nil HistFence_type)) as (γfen) "[Hγfen● _]".

  remember (encode (γfen, γi, V)) as γg eqn:Hγg.

  (* Prepare invariant *)
  iAssert (AllMsgs γa γwa [0])%I with "[-]" as "#AMa".
  { iApply big_sepL_singleton. repeat iExists _. iFrame "ea✓eVa".
    rewrite eVaEV. iSplitR; [iPureIntro; split; [done|]; lia|]. simpl.
    iExists _. iFrame "Hγwa◯". simpl. iSplitR; [iPureIntro; lia|].
    rewrite /MsgViewObs big_sepL_nil. done. }

  iAssert (AllMsgs γb γwb [0])%I with "[-]" as "#AMb".
  { iApply big_sepL_singleton. repeat iExists _. iFrame "eb✓eVb".
    rewrite eVbEV. iSplitR; [iPureIntro; split; [done|]; lia|]. simpl.
    iExists _. iFrame "Hγwb◯". simpl. iSplitR; [iPureIntro; lia|].
    rewrite /MsgViewObs big_sepL_nil. done. }

  iAssert (HistFenceRes γa γwa γb γwb 0 [])%I with "[-]" as "#HFR".
  { iApply big_sepL_nil. done. }

  iAssert (HistFenceMono γfen [] 0)%I with "[-]" as "#HFM".
  { iApply big_sepL_nil. done. }

  iAssert (MutexInnerRes γfen γa γwa γfa γb γwb γfb γi V P 0 [0] [0])%I
    with "[P Hγfa●' Hγfb●']" as "MIR".
  { iFrame "Hγfa●' Hγfb●' P". iSimpl. iSplitR.
    { iPureIntro. unfold not. intros H. done. }
    iLeft. iPureIntro. done. }

  (* Create an invariant *)
  iMod (inv_alloc (fmN) _ (MutexInternalInv γfen γi V l P 0)
    with "[-HΦ Hγwa● Hγwb● SWa@V SWb@V Hγfa● Hγfb●]") as "#MInv".
  { repeat iExists _. iFrame "u0↪γi u1↪γi". simpl. rewrite shift_0.
    iFrame "Hγa● omoa↦ Hγb● omob↦". simpl.
    iFrame. iFrame "AMa AMb HFR HFM". }

  iDestruct (view_at_elim with "⊒V ⊒Ma@V") as "⊒Ma".
  iDestruct (view_at_elim with "⊒V ⊒Mb@V") as "⊒Mb".
  iDestruct (view_at_elim with "⊒V SWa@V") as "SWa".
  iDestruct (view_at_elim with "⊒V SWb@V") as "SWb".
  iDestruct (mono_list_idx_own_get 0 with "Hγwa◯") as "IDXa"; [done|].
  iDestruct (mono_list_idx_own_get 0 with "Hγwb◯") as "IDXb"; [done|].

  iModIntro. iApply ("HΦ" $! γg). iSplitL "Hγwa● SWa Hγfa●".
  - repeat iExists _. iSplitR; [iPureIntro; split; [done|lia]|].
    iFrame "u0↪γi u1↪γi MInv ⊒V Hγfa●". rewrite shift_0. iFrame "∗#". simpl. iSplitL; [|done].
    repeat iExists _. rewrite eVaEV. iSplitL; [done|]. iFrame "⊒V".
  - repeat iExists _. iSplitR; [iPureIntro; split; [done|lia]|].
    rewrite (MutexInternalInv_wlog _ _ _ _ _ 1); [|lia].
    iFrame "u0↪γi u1↪γi MInv ⊒V Hγfb●". iFrame "∗#". simpl. iSplitL; [|done].
    repeat iExists _. rewrite eVbEV. iSplitL; [done|]. iFrame "⊒V".
Qed.

Lemma flag_mutex_try_acquire_spec :
  flag_mutex_try_acquire_spec' code_flag_mutex.flag_mutex_try_acquire Mutex.
Proof.
  rewrite /flag_mutex_try_acquire_spec'. intros.
  iIntros "M HΦ".

  iDestruct "M" as (????????????) "([%Hγg %CONDi] & #MInv & #⊒Vi & #i↪γi & #IDXγwa@0 & #⊒Ma &
    #ni↪γi & #IDXγwb@0 & #⊒Mb & SW & Hγwa● & #⊒esla & Hγfa●)".
  iCombine "⊒Vi ⊒esla" as "RES".
  iDestruct (view_at_intro with "RES") as (V0) "[#⊒V0 [⊒Vi@V0 ⊒esla@V0]]".
  iClear "RES".

  wp_pure _ credit:"£". wp_bind (_ <-ʳˡˣ _)%E.

  (* Inv access 1: write 1 to my location *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (???? Ea1 omoa1 moa1 ufa1 Vba1 ???? Eb1 omob1 mob1 ufb1 Vbb1 Hfen1) "(i↪γi' & Hγa●1 &
    omoa↦ & Hγwa●1 & #AMa1 & ni↪γi' & Hγb●1 & omob↦ & Hγwb●1 & #AMb1 & (Hγfen●1 & #HFM1 & #HFR1) & MIR1)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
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

  iAssert (AllMsgs γa γwa (omo_write_op omoa1')) with "[-]" as "#AMa1'".
  { rewrite omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AMa1".
    repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV.
    iSplitR. { iPureIntro. split; [done|]. lia. } done. }

  iAssert (MutexInnerRes γfen γa γwa γfa γb γwb γfb γi Vi P i (omo_write_op omoa1') (omo_write_op omob1) ∗
    ⎡ ghost_var γfa (1/2)%Qp false ⎤)%I with "[MIR1 Hγfa●]" as "[MIR1 Hγfa●]".
  { iDestruct "MIR1" as (??) "(Hγfa●' &$&$& HAa & $ & $)".
    iDestruct (ghost_var_agree with "Hγfa● Hγfa●'") as %<-. iFrame "Hγfa● Hγfa●'". }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●1 omoa↦ Hγwa●1 Hγb●1 omob↦ Hγwb●1 Hγfen●1 MIR1]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●1 omoa↦ Hγwa●1 Hγb●1 omob↦ Hγwb●1 Hγfen●1".
    iFrame "MIR1 AMa1' AMb1 HFR1 HFM1". }

  iModIntro. wp_pure _ credit:"£". wp_bind FenceSC.

  (* Inv access 2: SC fence *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (???? Ea2 omoa2 moa2 ufa2 Vba2 ???? Eb2 omob2 mob2 ufb2 Vbb2 Hfen2) "(i↪γi' & Hγa●2 &
    omoa↦ & Hγwa●2 & #AMa2 & ni↪γi' & Hγb●2 & omob↦ & Hγwb●2 & #AMb2 & (Hγfen●2 & #HFM2 & #HFR2) & MIR2)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●2") as %[_ EQwromoa1'omoa2].

  iDestruct (mono_list_idx_own_get (length omoa1) with "Hγwa◯1") as "IDXeln1".
  { rewrite omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }
  wp_apply (Fence_SC_hist with "i↪γi ni↪γi IDXeln1 IDXγwb@0 [$Hγfen●2 $HFM2 $HFR2 $⊒Mb]"); [solve_ndisj|lia|..].
  { iDestruct (view_at_elim with "⊒V1 ⊒Ma1@V1") as "⊒Ma1".
    iApply (OmoEview_mono with "⊒Ma1"); set_solver-. }
  iIntros (hfen2 gena2 genb2 ea2 eb2) "((Hγfen●2 & #HFM2' & #HFR2') & _ & #IDXγwb@genb2 &
    [_ #⊒eb2] & (%Hgena2 & %Hgenb2 & %GEgena2 & _))". clear ea2.
  iDestruct (mono_list_lb_own_get with "Hγfen●2") as "#Hγfen◯2".
  set fidx2 := length Hfen2.
  iDestruct (mono_list_idx_own_get fidx2 with "Hγfen◯2") as "IDXfidx2".
  { rewrite lookup_app_1_eq. done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●2 omoa↦ Hγwa●2 Hγb●2 omob↦ Hγwb●2 Hγfen●2 MIR2]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●2 omoa↦ Hγwa●2 Hγb●2 omob↦ Hγwb●2 Hγfen●2".
    iFrame "MIR2 AMa2 AMb2 HFR2' HFM2'". }

  iModIntro. wp_pure _ credit:"£". wp_bind (!ᵃᶜ _)%E.

  (* Inv access 3: read opposite party's location *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (???? Ea3 omoa3 moa3 ufa3 Vba3 ???? Eb3 omob3 mob3 ufb3 Vbb3 Hfen3) "(i↪γi' & Hγa●3 &
    omoa↦ & Hγwa●3 & #AMa3 & ni↪γi' & Hγb●3 & omob↦ & Hγwb●3 & #AMb3 & (Hγfen●3 & #HFM3 & #HFR3) & MIR3)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●3") as %[_ EQwromoa1'omoa3].

  wp_apply (append_only_loc_acquire_read with "[$Hγb●3 $⊒eb2 $omob↦ $⊒V1]"); [solve_ndisj|].
  iIntros (el3 genl3 vl3 Vl3 V3 eVl3 eVln3)
    "(Pures & Hγb●3 & _ & #UBl3 & #el3✓eVl3 & #eln3✓eVln3 & #el3=eln3 & #⊒V3 & #⊒Mb3@V3 & omob↦)".
  iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV1Vl3V3 & eVln3EV & eVln3SYNC).

  iAssert (∃ (n3 : nat), ⌜ vl3 = #n3 ∧ (n3 = 0 ∨ n3 = 1) ⌝)%I with "[-]" as (n3) "[-> %CASEn3]".
  { iDestruct (big_sepL_lookup with "AMb3") as "H"; [exact Eqgenl3|].
    iDestruct "H" as (???) "(EINFO & [%EV %CONDn] & _)".
    iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-. iClear "EINFO".
    rewrite eVl3EV in EV. inversion EV. subst vl3 V. clear EV.
    iExists _. iPureIntro. split; [done|]. lia. }

  destruct CASEn3 as [-> | ->]; last first.
  { (* Read 1. Fail to acquire the lock *)

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγa●3 omoa↦ Hγwa●3 Hγb●3 omob↦ Hγwb●3 Hγfen●3 MIR3]") as "_".
    { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●3 omoa↦ Hγwa●3 Hγb●3 omob↦ Hγfen●3".
      rewrite omo_insert_r_write_op. iFrame "Hγwb●3".
      iFrame "MIR3 AMa3 AMb3 HFR3 HFM3". }

    iModIntro. wp_pure _ credit:"£". wp_bind (_ <-ʳᵉˡ _)%E.

    (* Inv access 4: write 0 to my location *)
    iInv "MInv" as "H" "Hclose".
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (???? Ea4 omoa4 moa4 ufa4 Vba4 ???? Eb4 omob4 mob4 ufb4 Vbb4 Hfen4) "(i↪γi' & Hγa●4 &
      omoa↦ & Hγwa●4 & #AMa4 & ni↪γi' & Hγb●4 & omob↦ & Hγwb●4 & #AMb4 & (Hγfen●4 & #HFM4 & #HFR4) & MIR4)".
    iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
    iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
    iClear "i↪γi' ni↪γi'".
    iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●4") as %[_ EQwromoa1'omoa4].

    iDestruct (view_at_elim with "⊒V1 SW@V1") as "SW".
    wp_apply (append_only_loc_write _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Hγa●4 $⊒Ma $SW $omoa↦ $⊒V3]").
    { done. } { solve_ndisj. } { done. } { done. }
    iIntros (Vl4 V4 eVln4 el4 eVl4) "((%LASTel4 & %LeV3V4 & %NEqV3V4 & %NLeV4V3 & <- &
      %eVln4EV & %eVln4SYNC) & #⊒V4 & Hγa●4 & _ & #el4✓eVl4 & #eln4✓eVln4 & [SW@V4 #⊒Ma4@V4] & omoa↦)".
    set omoa4' := omo_append_w omoa4 (length Ea4) [].
    rewrite (_: LitInt 0 = LitInt (Z.of_nat 0)) in eVln4EV; last first.
    { rewrite (_: 0 = Z.of_nat 0)%Z; [|lia]. done. }

    iEval (rewrite EQwromoa1'omoa4) in "Hγwa●".
    iCombine "Hγwa● Hγwa●4" as "Hγwa●4".
    iMod (mono_list_auth_own_update (omo_write_op omoa4') with "Hγwa●4") as "[[Hγwa●4 Hγwa●] #Hγwa◯4]".
    { rewrite omo_append_w_write_op. apply prefix_app_r. done. }

    iAssert (AllMsgs γa γwa (omo_write_op omoa4')) with "[-]" as "#AMa4'".
    { rewrite !omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AMa4".
      repeat iExists _. iFrame "eln4✓eVln4". rewrite eVln4EV.
      iSplitR. { iPureIntro. split; [done|]. lia. } simpl.
      iExists _. iFrame "Hγwa◯4". rewrite app_length /=. iSplitR; [iPureIntro; lia|].
      rewrite take_app_le; [|lia]. rewrite take_ge; [|lia]. rewrite -EQwromoa1'omoa4.
      rewrite !omo_append_w_write_op /MsgViewObs big_sepL_app. iFrame "⊒esla@V0".
      rewrite big_sepL_singleton. repeat iExists _. iFrame "eln1✓eVln1".
      rewrite eVln1EV. iSplitR; [done|]. done. }

    iAssert (MutexInnerRes γfen γa γwa γfa γb γwb γfb γi Vi P i (omo_write_op omoa4') (omo_write_op omob4) ∗
      ⎡ ghost_var γfa (1/2)%Qp false ⎤)%I with "[MIR4 Hγfa●]" as "[MIR4 Hγfa●]".
    { iDestruct "MIR4" as (??) "(Hγfa●' &$&$& HAa & $ & $)".
      iDestruct (ghost_var_agree with "Hγfa● Hγfa●'") as %<-. iFrame "Hγfa● Hγfa●'". }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγa●4 omoa↦ Hγwa●4 Hγb●4 omob↦ Hγwb●4 Hγfen●4 MIR4]") as "_".
    { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●4 omoa↦ Hγwa●4 Hγb●4 omob↦ Hγwb●4 Hγfen●4".
      iFrame "MIR4 AMa4' AMb4 HFR4 HFM4". }

    iModIntro. wp_pures. iApply "HΦ". iSplitL; [|done].
    iDestruct (view_at_elim with "⊒V4 SW@V4") as "SW".
    repeat iExists _. iSplitR; [done|]. iFrame "MInv ⊒Vi i↪γi ni↪γi IDXγwa@0 ⊒Ma IDXγwb@0 ⊒Mb SW Hγwa● Hγfa●".
    rewrite !omo_append_w_write_op -EQwromoa1'omoa4 omo_append_w_write_op.
    rewrite /MsgViewObs. rewrite !big_sepL_snoc. iFrame "⊒esla". iSplitL.
    - repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitR; [done|]. done.
    - repeat iExists _. iFrame "eln4✓eVln4". rewrite eVln4EV. iSplitR; [done|]. iFrame "⊒V4". }

  (* Read 0. We acquired the lock *)
  iAssert (⌜ genb2 ≤ genl3 ⌝)%I with "[-]" as %LEgenb2genl3.
  { iDestruct (big_sepS_elem_of _ _ eb2 with "UBl3") as "eb2≤el3"; [set_solver-|].
    iDestruct (mono_list_auth_idx_lookup with "Hγwb●3 IDXγwb@genb2") as %Hgenb2'.
    iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event genb2) (wr_event genl3) with "Hγb●3 eb2≤el3") as %Le.
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. done. }

  (* Get the protected resource from the invariant *)
  iDestruct "MIR3" as (Aa3 Ab3) "(Hγfa●' & Hγfb● & %NTAa3Ab3 & HAa3 & HAb3 & HAa3Ab3)".
  iDestruct (ghost_var_agree with "Hγfa● Hγfa●'") as %<-. iClear "HAa3".

  (* Is the other thread holding the lock? *)
  destruct Ab3.
  { (* The other thread is holding the lock *)
    iDestruct "HAb3" as (?? eb eVb ea eVa gena gena') "(#eb✓eVb & #IDXfidx & (%hfenni & %LASTeb & %eVbEV) &
      [%Hgena %LEgenagena'] & #IDXγwa@gena' & #ea✓eVa & %eVaEV)".
    rewrite (_: 1 - (1 - i) = i) in Hgena; [|lia].

    (* Whose SC fence was earlier? *)
    destruct (le_lt_dec fidx2 fidx) as [LEfidx2fidx|LTfidxfidx2].
    - (* Use monotonicity of SC fence resource *)
      iAssert (⌜ gena2 ≤ gena ⌝)%I with "[-]" as %LEgena2gena.
      { iDestruct (fence_history_monotone with "IDXfidx2 IDXfidx Hγfen●3 HFM3 HFR3") as %COND; [lia|].
        destruct COND as (?&?&?&?& hfen2i & hfeni & Le & _).
        rewrite Hgena in hfeni. inversion hfeni. subst x0. clear hfeni.
        rewrite Hgena2 in hfen2i. inversion hfen2i. subst x. clear hfen2i. iPureIntro. lia. }

      iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDXγwa@gena'") as %Hlookup.
      apply lookup_lt_Some in Hlookup as LTgena'.
      rewrite -omo_write_op_length omo_append_w_length in LTgena'.
      have EQ : gena' = length omoa1 by lia. subst gena'.
      rewrite omo_write_op_length omo_append_w_write_op lookup_app_1_eq in Hlookup.
      inversion Hlookup. subst ea. clear Hlookup.
      iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea✓eVa") as %<-.
      rewrite eVln1EV in eVaEV. inversion eVaEV.
    - (* Use monotonicity of SC fence resource *)
      rewrite -omo_write_op_length in hfenni.
      iAssert (⌜ length omob3 - 1 ≤ genb2 ⌝)%I with "[-]" as %GEgenb2.
      { iDestruct (fence_history_monotone with "IDXfidx IDXfidx2 Hγfen●3 HFM3 HFR3") as %COND; [lia|].
        destruct COND as (?&?&?&?& _ & _ & _ & hfenni' & hfen2ni & Le').
        rewrite Hgenb2 in hfen2ni. inversion hfen2ni. subst x2. clear hfen2ni.
        rewrite hfenni in hfenni'. inversion hfenni'. subst x1. clear hfenni'. iPureIntro. lia. }

      apply lookup_lt_Some in Eqgenl3 as LTgenb2.
      rewrite -omo_write_op_length in LTgenb2.
      have EQgenl3 : genl3 = length omob3 - 1 by lia. subst genl3.
      rewrite last_lookup' -omo_write_op_length in LASTeb.
      rewrite Eqgenl3 in LASTeb. inversion LASTeb. subst eb. clear LASTeb.
      iDestruct (OmoEinfo_agree with "el3✓eVl3 eb✓eVb") as %<-.
      rewrite eVl3EV in eVbEV. inversion eVbEV. }

  iClear "HAb3". iSimpl in "HAa3Ab3".
  iCombine "Hγfa● Hγfa●'" as "Hγfa●".
  iMod (ghost_var_update true with "Hγfa●") as "[Hγfa● Hγfa●']".

  iAssert (P ∗ ⎡ mono_list_auth_own γwa (1/2)%Qp (omo_write_op omoa3) ⎤ ∗
    ⎡ mono_list_auth_own γwb (1 / 2) (omo_write_op omob3) ⎤ ∗
    ⎡ mono_list_auth_own γfen 1 Hfen3 ⎤)%I
    with "[HAa3Ab3 Hγwa●3 Hγwb●3 Hγfen●3]" as "(P & Hγwa●3 & Hγwb●3 & Hγfen●3)".
  { iDestruct "HAa3Ab3" as (Vb) "[P [CASE|[CASE|CASE]]]".
    - (* Case 1: `P` has not been taken by anyone so far *)
      iDestruct "CASE" as %->.
      iDestruct (view_at_elim with "⊒Vi P") as "P". iFrame.
    - (* Case 2: `P` was previously taken by me *)
      iDestruct "CASE" as (???????????????????) "(i↪γi' & ni↪γi' & #IDXfidx & (%hfeni & %hfenni & %LEgenbgenb') &
        #IDXγwb@genb' & #eb✓eVb & %eVbEV & #IDXγwa@gena & #ea✓eVa & %eVaEV & #IDXγwa@Sgena & #ea'✓eVa' & %eVa'EV)".
      iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iClear "i↪γi' ni↪γi'".

      rewrite -EQwromoa1'omoa3.
      iDestruct (mono_list_auth_idx_lookup with "Hγwa●3 IDXγwa@Sgena") as %HSgena.
      rewrite omo_append_w_write_op in HSgena.

      destruct (decide (gena + 1 = length (omo_write_op omoa1))) as [EQ|NEQ].
      + rewrite EQ lookup_app_1_eq in HSgena. inversion HSgena. subst ea'. clear HSgena.
        iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea'✓eVa'") as %<-.
        rewrite eVln1EV in eVa'EV. inversion eVa'EV.
      + rewrite lookup_app_1_ne in HSgena; [|done].
        iEval (rewrite /MsgViewObs big_sepL_lookup; [|exact HSgena]) in "⊒esla@V0".
        iDestruct "⊒esla@V0" as (???) "(EINFO & %EV & ⊒Vb@V0)".
        iEval (rewrite view_at_objective_iff) in "EINFO".
        iDestruct (OmoEinfo_agree with "ea'✓eVa' EINFO") as %<-. iClear "EINFO".
        rewrite eVa'EV in EV. inversion EV. subst V. clear EV.
        have EQn : n = 0 by lia. subst n. clear H0.
        iEval (rewrite view_at_unfold monPred_at_in) in "⊒Vb@V0".
        iDestruct "⊒Vb@V0" as %LeVbV0.
        iDestruct (view_at_mono_2 _ V0 with "P") as "P"; [done|].
        iDestruct (view_at_elim with "⊒V0 P") as "P". iFrame.
    - (* Case 3: `P` was previously taken by the opposite party *)
      iDestruct "CASE" as (?????????? gena gena' ea eVa genb eb eb' eVb eVb') "(ni↪γi' & i↪γi' & #IDXfidx & (%hfenni & %hfeni & %LEgenagena') &
        #IDXγwa@gena' & #ea✓eVa & %eVaEV & #IDXγwb@genb & #eb✓eVb & %eVbEV & #IDXγwb@Sgenb & #eb'✓eVb' & %eVb'EV)".
      rewrite (_: 1 - (1 - i) = i); [|lia]. rewrite (_: 1 - (1 - i) = i) in hfeni; [|lia].
      iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
      iClear "i↪γi' ni↪γi'".

      (* Whose fence was earlier? *)
      destruct (le_lt_dec fidx2 fidx) as [LEfidx2fidx|LTfidxfidx2].
      + (* Their fence was earlier. Then they should have failed to acquire the lock. Contradiction *)
        iDestruct (fence_history_monotone with "IDXfidx2 IDXfidx Hγfen●3 HFM3 HFR3") as %COND; [lia|].
        destruct COND as (?&?&?&?& hfen2i & hfeni' & LEgena2gena & _). clear x1 x2.
        rewrite Hgena2 in hfen2i. inversion hfen2i. subst x. clear hfen2i.
        rewrite hfeni in hfeni'. inversion hfeni'. subst x0. clear hfeni'.

        rewrite -EQwromoa1'omoa3.
        iDestruct (mono_list_auth_idx_lookup with "Hγwa●3 IDXγwa@gena'") as %Hlookup.
        rewrite omo_append_w_write_op in Hlookup.
        apply lookup_lt_Some in Hlookup as LTgena'. rewrite app_length /= -omo_write_op_length in LTgena'.
        have EQgena' : gena' = length omoa1 by lia. subst gena'.
        rewrite omo_write_op_length lookup_app_1_eq in Hlookup. inversion Hlookup. subst ea. clear Hlookup.
        iDestruct (OmoEinfo_agree with "eln1✓eVln1 ea✓eVa") as %<-.
        rewrite eVln1EV in eVaEV. inversion eVaEV.
      + (* Our fence was earlier. Then we already got the view by acquire read *)
        iDestruct (fence_history_monotone with "IDXfidx IDXfidx2 Hγfen●3 HFM3 HFR3") as %COND; [lia|].
        destruct COND as (?&?&?&?& _ & _ & _ & hfenni' & hfen2ni & LEgenbgenb2). clear x x0.
        rewrite Hgenb2 in hfen2ni. inversion hfen2ni. subst x2. clear hfen2ni.
        rewrite hfenni in hfenni'. inversion hfenni'. subst x1. clear hfenni'.

        destruct (decide (genl3 = genb)) as [->|NEQgenl3genb].
        { iDestruct (mono_list_auth_idx_lookup with "Hγwb●3 IDXγwb@genb") as %Hgenb.
          rewrite Eqgenl3 in Hgenb. inversion Hgenb. subst eb. clear Hgenb.
          iDestruct (OmoEinfo_agree with "el3✓eVl3 eb✓eVb") as %<-.
          rewrite eVl3EV in eVbEV. inversion eVbEV. }

        destruct (decide (genl3 = genb + 1)) as [->|NEQgenl3Sgenb].
        * iDestruct (mono_list_auth_idx_lookup with "Hγwb●3 IDXγwb@Sgenb") as %HSgenb.
          rewrite Eqgenl3 in HSgenb. inversion HSgenb. subst eb'. clear HSgenb.
          iDestruct (OmoEinfo_agree with "el3✓eVl3 eb'✓eVb'") as %<-.
          rewrite eVl3EV in eVb'EV. inversion eVb'EV. subst Vl3. clear eVb'EV.
          iDestruct (view_at_mono_2 _ V3 with "P") as "P"; [solve_lat|].
          iDestruct (view_at_elim with "⊒V3 P") as "P". iFrame.
        * iDestruct (big_sepL_lookup with "AMb3") as "H"; [exact Eqgenl3|].
          iDestruct "H" as (???) "(EINFO & [%EV _] & H)".
          iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-. iClear "EINFO".
          rewrite eVl3EV in EV. inversion EV. subst Vl3. clear EV.
          have EQn : n = 0 by lia. subst n. clear H0.

          iDestruct "H" as (esl) "(Hγwb◯ & %LElen & ⊒esl@Vl3)".
          have [e He] : is_Some (esl !! (genb + 1)).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "Hγwb◯") as "IDX"; [exact He|].
          iDestruct (mono_list_idx_agree with "IDXγwb@Sgenb IDX") as %<-. iClear "IDX".

          have He' : take genl3 esl !! (genb + 1) = Some eb'.
          { rewrite lookup_take_Some. split; [|lia]. done. }
          iEval (rewrite /MsgViewObs big_sepL_lookup; [|exact He']) in "⊒esl@Vl3".
          iDestruct "⊒esl@Vl3" as (???) "(EINFO & %EV & ⊒V@Vl3)".
          iEval (rewrite view_at_objective_iff) in "EINFO".
          iDestruct (OmoEinfo_agree with "eb'✓eVb' EINFO") as %<-. iClear "EINFO".
          rewrite eVb'EV in EV. inversion EV. subst V2. clear EV.
          have EQn : n = 0 by lia. subst n. clear H0.
          iEval (rewrite view_at_unfold monPred_at_in) in "⊒V@Vl3".
          iDestruct "⊒V@Vl3" as %LeVVl3.

          iDestruct (view_at_mono_2 _ V3 with "P") as "P"; [solve_lat|].
          iDestruct (view_at_elim with "⊒V3 P") as "P". iFrame. }

  iAssert (⌜ gena2 = length omoa1 ⌝)%I with "[-]" as %->.
  { destruct (decide (gena2 = length omoa1)) as [->|NEQgena2]; [done|].
    iDestruct (mono_list_auth_idx_lookup with "Hγfen●3 IDXfidx2") as %Hfen3fidx2.
    iDestruct (big_sepL_lookup with "HFR3") as "H"; [exact Hfen3fidx2|].
    iDestruct "H" as (????) "([%hfen2i _] & IDX & _)".
    rewrite Hgena2 in hfen2i. inversion hfen2i. subst gena. clear hfen2i.

    iDestruct (mono_list_auth_idx_lookup with "Hγwa● IDX") as %Hlookup.
    apply lookup_lt_Some in Hlookup as LT.
    rewrite -omo_write_op_length omo_append_w_length in LT. lia. }

  set omob3' := omo_insert_r omob3 genl3 (length Eb3).
  iDestruct (mono_list_lb_own_get with "Hγwb●3") as "#Hγwb◯3".
  iAssert (MutexInnerRes γfen γa γwa γfa γb γwb γfb γi Vi P i (omo_write_op omoa3) (omo_write_op omob3'))%I
    with "[Hγfa●' Hγfb●]" as "MIR3".
  { iFrame "Hγfa●' Hγfb●". iSimpl. iSplitR; [|iSplitL; [|done]].
    { iPureIntro. unfold not. intros H. done. }
    repeat iExists _. iFrame "IDXfidx2 eln1✓eVln1 el3✓eVl3".
    iDestruct (mono_list_idx_own_get genl3 with "Hγwb◯3") as "$"; [done|].
    iPureIntro. rewrite eVln1EV eVl3EV.
    rewrite -EQwromoa1'omoa3 -omo_write_op_length omo_append_w_length Nat.add_sub.
    rewrite omo_append_w_write_op last_snoc. split_and!; try done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●3 omoa↦ Hγwa●3 Hγb●3 omob↦ Hγwb●3 Hγfen●3 MIR3]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●3 omoa↦ Hγwa●3 Hγb●3 omob↦ Hγfen●3".
    rewrite omo_insert_r_write_op. iFrame "Hγwb●3".
    iFrame "MIR3 AMa3 AMb3 HFR3 HFM3". }

  iModIntro. wp_pures. iApply "HΦ". iFrame "P".
  repeat iExists _. iSplitR; [done|]. iFrame "MInv ⊒Vi i↪γi ni↪γi IDXγwa@0 ⊒Ma IDXγwb@0 ⊒Mb".
  iDestruct (view_at_elim with "⊒V1 SW@V1") as "$". iFrame.
  rewrite omo_append_w_write_op. iApply big_sepL_snoc. iFrame "⊒esla".
  repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitR; [done|]. done.
Qed.

Lemma flag_mutex_release_spec :
  flag_mutex_release_spec' code_flag_mutex.flag_mutex_release Mutex.
Proof.
  rewrite /flag_mutex_release_spec'. intros.
  iIntros "[M P] HΦ".

  iDestruct "M" as (????????????) "([%Hγg %CONDi] & #MInv & #⊒Vi & #i↪γi & #IDXγwa@0 & #⊒Ma &
    #ni↪γi & #IDXγwb@0 & #⊒Mb & SW & Hγwa● & #⊒esla & Hγfa●)".
  iCombine "⊒Vi ⊒esla P" as "RES".
  iDestruct (view_at_intro with "RES") as (V0) "[#⊒V0 (#⊒Vi@V0 & #⊒esla@V0 & P@V0)]".

  wp_pure _ credit:"£".

  (* Inv access 1: release write 0 *)
  iInv "MInv" as "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (???? Ea1 omoa1 moa1 ufa1 Vba1 ???? Eb1 omob1 mob1 ufb1 Vbb1 Hfen1) "(i↪γi' & Hγa●1 &
    omoa↦ & Hγwa●1 & #AMa1 & ni↪γi' & Hγb●1 & omob↦ & Hγwb●1 & #AMb1 & (Hγfen●1 & #HFM1 & #HFR1) & MIR1)".
  iDestruct (ghost_map_elem_agree with "i↪γi i↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iDestruct (ghost_map_elem_agree with "ni↪γi ni↪γi'") as %[[[<- <-]%pair_inj <-]%pair_inj <-]%pair_inj.
  iClear "i↪γi' ni↪γi'".
  iDestruct (mono_list_auth_own_agree with "Hγwa● Hγwa●1") as %[_ ->].
  iDestruct (OmoAuth_omo_nonempty with "Hγa●1") as %Nomoa1.
  have NZomo1 : length omoa1 ≠ 0 by destruct omoa1; try done.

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

  iAssert (⌜ Ab1 = false ⌝)%I with "[-]" as %->.
  { iPureIntro. destruct Ab1; done. } iClear "HAb1 HAa1Ab1".

  iCombine "Hγwa● Hγwa●1" as "Hγwa●1".
  iMod (mono_list_auth_own_update (omo_write_op omoa1') with "Hγwa●1") as "[[Hγwa● Hγwa●1] #Hγwa◯1]".
  { rewrite omo_append_w_write_op. by apply prefix_app_r. }
  iDestruct (mono_list_idx_own_get (length omoa1 - 1 + 1) with "Hγwa◯1") as "IDXeln1".
  { rewrite omo_append_w_write_op Nat.sub_add; [|lia].
    rewrite omo_write_op_length lookup_app_1_eq. done. }

  (* Put the resource `P` into the invariant *)
  iAssert (MutexInnerRes γfen γa γwa γfa γb γwb γfb γi Vi P i (omo_write_op omoa1') (omo_write_op omob1))%I
    with "[Hγfa●' Hγfb● P@V0 HAa1]" as "MIR1".
  { iFrame "Hγfa●' Hγfb●". iSimpl. iSplitR.
    { iPureIntro. unfold not. intros H. done. }
    iSplitR; [done|]. iSplitR; [done|].
    iDestruct (view_at_mono_2 _ V1 with "P@V0") as "P@V1"; [solve_lat|].

    iDestruct "HAa1" as (????????) "(#ea✓eVa & #IDXfidx & (%hfeni & %LASTea & %eVaEV) &
      [%hfenni %LEgenbgenb'] & #IDXγwb@genb' & #eb✓eVb & %eVbEV)".
    iFrame "P@V1". iRight. iLeft.

    rewrite last_lookup' -omo_write_op_length in LASTea.
    iDestruct (mono_list_idx_own_get (length omoa1 - 1) with "Hγwa◯1") as "IDXea".
    { rewrite omo_append_w_write_op lookup_app_l; [done|].
      apply lookup_lt_Some in LASTea. done. }

    rewrite -omo_write_op_length in hfeni.
    do 10 iExists _. iExists genb,genb',eb,eVb,(length omoa1 - 1),ea,(length Ea1),_,_.
    iFrame "i↪γi ni↪γi IDXfidx IDXea IDXeln1 IDXγwb@genb' eb✓eVb ea✓eVa eln1✓eVln1".
    iPureIntro. rewrite eVbEV eVaEV eVln1EV. split_and!; try done. }

  iAssert (AllMsgs γa γwa (omo_write_op omoa1')) with "[-]" as "#AMa1'".
  { rewrite !omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AMa1".
    repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV.
    iSplitR. { iPureIntro. split; [done|]. lia. } simpl.
    iExists _. iFrame "Hγwa◯1". rewrite app_length /=. iSplitR; [iPureIntro; lia|].
    rewrite take_app_le; [|lia]. rewrite take_ge; [|lia]. iFrame "⊒esla@V0". }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγa●1 omoa↦ Hγwa●1 Hγb●1 omob↦ Hγwb●1 Hγfen●1 MIR1]") as "_".
  { repeat iExists _. iFrame "i↪γi ni↪γi Hγa●1 omoa↦ Hγwa●1 Hγb●1 omob↦ Hγwb●1 Hγfen●1".
    iFrame "MIR1 AMa1' AMb1 HFR1 HFM1". }

  iModIntro. iApply "HΦ".
  repeat iExists _. iSplitR; [done|]. iFrame "MInv ⊒Vi i↪γi ni↪γi IDXγwa@0 ⊒Ma IDXγwb@0 ⊒Mb".
  iDestruct (view_at_elim with "⊒V1 SW@V1") as "$". iFrame.
  rewrite omo_append_w_write_op. iApply big_sepL_snoc. iFrame "⊒esla".
  repeat iExists _. iFrame "eln1✓eVln1". rewrite eVln1EV. iSplitR; [done|]. iFrame "⊒V1".
Qed.

End proof_flag_mutex.

Definition flag_mutex_impl `{!noprolG Σ, !atomicG Σ, !flagMutexG Σ}
  : flag_mutex_spec Σ := {|
    spec_flag_mutex.flag_mutex_new_spec := flag_mutex_new_spec;
    spec_flag_mutex.flag_mutex_try_acquire_spec := flag_mutex_try_acquire_spec;
    spec_flag_mutex.flag_mutex_release_spec := flag_mutex_release_spec;
 |}.
