From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.base_logic Require Import lib.mono_nat.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.examples.logic Require Import mono_list.
From gpfsl.logic Require Import logatom atomics invariants view_invariants readonly_ptsto.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import map_seq loc_helper.
From gpfsl.examples.queue Require Import spec_composition code_ms_tailinv.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.

Require Import iris.prelude.options.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

#[local] Notation link := 0%nat (only parsing).
#[local] Notation data := 1%nat (only parsing).
#[local] Notation head := 0%nat (only parsing).
#[local] Notation tail := 1%nat (only parsing).
#[local] Notation null := 0%nat (only parsing).

(** Namespace for our internal invariant. See `QueueInternalInv`. *)
Definition msqN (N : namespace) (idx : Z) := N .@ idx.

Record node_info_type :=
  mkNodeInfo {
    enq_eid : event_id;
    γ_link : gname;
    γs_link : gname;
    γ_data : gname;
    γ_link_inv : gname;
    γ_data_inv : gname;
    data_val : val;
    node_loc : loc;
    base_view : view
  }.
Local Instance node_info_type_inhabited : Inhabited node_info_type :=
  populate (mkNodeInfo inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant).
Local Instance node_info_type_dec_eq : EqDecision node_info_type.
Proof. solve_decision. Qed.
Local Instance node_info_type_countable : Countable node_info_type.
Proof.
  apply (inj_countable'
    (λ o, encode (o.(enq_eid), o.(γ_link), o.(γs_link), o.(γ_data), o.(γ_link_inv),
                  o.(γ_data_inv), o.(data_val), o.(node_loc), o.(base_view)))
    (λ x,
        match decode x with
        | Some x =>
          mkNodeInfo x.1.1.1.1.1.1.1.1 x.1.1.1.1.1.1.1.2 x.1.1.1.1.1.1.2 x.1.1.1.1.1.2
            x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2
        | None => inhabitant
        end)).
  intros x. rewrite decode_encode. simpl. destruct x. done.
Qed.

(** * Ghost state construction *)
Class msqueueG Σ := MSQueueG {
  #[local] ms_generalG :: omoGeneralG Σ;
  #[local] ms_omoG :: omoSpecificG Σ qevent queue_state;
  #[local] ms_aolocG :: appendOnlyLocG Σ;
  #[local] ms_enq_list_monoG :: mono_listG node_info_type Σ;
  #[local] ms_vinvG :: view_invG Σ;
  #[local] ms_roptsG :: ro_ptstoG Σ;
  #[local] ms_agreeG :: mono_listG (gname * gname * gname * gname *
    gname * gname * gname * gname * view) Σ
}.

Definition msqueueΣ : gFunctors := #[
  omoGeneralΣ;
  omoSpecificΣ qevent queue_state;
  appendOnlyLocΣ;
  mono_listΣ node_info_type;
  view_invΣ;
  ro_ptstoΣ;
  mono_listΣ (gname * gname * gname * gname *
    gname * gname * gname * gname * view)
].

Global Instance subG_msqueueΣ {Σ} : subG msqueueΣ Σ → msqueueG Σ.
Proof. solve_inG. Qed.

(** * The invariant and local assertions *)
Section msqueue.
Context `{!noprolG Σ, !msqueueG Σ, !atomicG Σ}.
Local Existing Instances ms_omoG ms_aolocG ms_enq_list_monoG.

#[local] Notation iProp := (iProp Σ).
#[local] Notation vProp := (vProp Σ).
Local Open Scope nat_scope.

Implicit Types
  (qu st : queue_state) (node : event_id * Z * view * eView)
  (M : eView) (Eh Et El : history loc_event) (tid : thread_id)
  (γh γt γs γsh γst γcl γl γsl γm γi γih γit γid γd γa : gname)
  (e et : event_id)
  (es : list event_id)
  (ninfo : node_info_type)
  (nidx : nat)
  (CL : list node_info_type).

(* TODO: move to gpfsl/logic/view_invariants.v? *)
Local Instance view_inv_objective γ N P : Objective (view_inv γ N P).
Proof. rewrite view_inv_eq. apply _. Qed.

Definition AllTailMsgInner γg γt γcl gen et : vProp :=
  ∃ eVt ninfo V (eVenq : omo_event qevent),
    OmoEinfo γt et eVt ∗
    OmoEinfo γg ninfo.(enq_eid) eVenq ∗
    ⎡mono_list_idx_own γcl gen ninfo⎤ ∗
    ⌜ loc_event_msg eVt.(type) = (#(ninfo.(node_loc)), V)
    ∧ eVenq.(sync) ⊑ V ∧ ninfo.(base_view) ⊑ V ⌝.

Definition AllTailMsg γg γt γcl es : vProp :=
  [∗ list] gen↦e ∈ es, AllTailMsgInner γg γt γcl gen e.

Definition AllHeadMsgInner γg γh γs γcl γm genh eh : vProp :=
  ∃ deqid eVh ninfo (V : view) st Ml,
    OmoEinfo γh eh eVh ∗
    OmoCW γg γh deqid eh ∗ CWMonoValid γm deqid ∗
    OmoLe γg ninfo.(enq_eid) deqid ∗ (* gen of enq ≤ gen of deq *)
    OmoSnap γg γs deqid st ∗
    ⎡mono_list_idx_own γcl genh ninfo⎤ ∗
    ⌜ loc_event_msg eVh.(type) = (#(ninfo.(node_loc)), V)
    ∧ ninfo.(base_view) ⊑ V ⌝ ∗
    @{V} OmoEview ninfo.(γ_link) Ml ∗
    match st with
    | [] => emp
    | hd :: _ => ∃ ninfo' el omol',
      OmoSnapOmo ninfo.(γ_link) ninfo.(γs_link) omol' ∗
      ⎡mono_list_idx_own γcl (genh + 1) ninfo'⎤ ∗
      ⌜ Ml = {[el; 0]} ∧ omo_write_op omol' = [0; el] ⌝
    end.

Definition AllHeadMsg γg γh γs γcl γm es : vProp :=
  [∗ list] gen↦e ∈ es, AllHeadMsgInner γg γh γs γcl γm gen e.

(* All [Enq] events in [M] are exactly ones in [CL] *)
Definition eView_Enq_exact γg M CL : vProp :=
  ([∗ list] ninfo ∈ CL, ⌜ ninfo.(enq_eid) ∈ M ⌝) ∗
  ([∗ set] e ∈ M,
      ∃ eV,
        OmoEinfo γg e eV ∗
        match eV.(type) with
        | Enq _ => ⌜ e ∈ enq_eid <$> CL ⌝
        | _ => True
        end).

Definition HeadLastMsg γg γh γs γcl es esh CL : vProp :=
  ∃ eh deqid st gen CLh (eVh : omo_event loc_event) M',
    OmoCW γg γh deqid eh ∗
    OmoSnap γg γs deqid st ∗
    OmoEinfo γh eh eVh ∗

    ⎡mono_list_lb_own γcl CLh⎤ ∗ ⌜ (length CLh = length esh + length st)%nat ⌝ ∗
    @{(loc_event_msg eVh.(type)).2} OmoEview γg M' ∗
    eView_Enq_exact γg M' CLh ∗
    OmoUB γg M' deqid ∗

    ⌜ last esh = Some eh
    ∧ es !! gen = Some deqid
    ∧ st.*1.*1.*1 ++ drop (gen + 1) es = drop (length esh) (enq_eid <$> CL) ⌝ ∗

    ([∗ list] gen↦state ∈ st,
      ∃ ninfo' (z' : Z) eV',
        OmoEinfo γg ninfo'.(enq_eid) eV' ∗
        ⎡mono_list_idx_own γcl (length esh + gen) ninfo'⎤ ∗
        ⌜ state = (ninfo'.(enq_eid), z', eV'.(sync), eV'.(eview))
        ∧ ninfo'.(data_val) = #z'
        ∧ eV'.(type) = Enq z'
        ∧ (z' > 0)%Z ⌝).

Definition NextFieldInfo γg ninfo γcl es gen : vProp :=
  ∃ eVl0,
    OmoEinfo ninfo.(γ_link) 0 eVl0 ∗ ⌜ (loc_event_msg eVl0.(type)).1 = #0 ⌝ ∗
    (⌜ es = [0] ⌝ ∨
    (∃ el eVl ninfo' (eVenq' : omo_event qevent) (V' : view),
        ⌜ es = [0; el] ∧ el ≠ 0 ∧ loc_event_msg eVl.(type) = (#(ninfo'.(node_loc)), V')
        ∧ ninfo'.(base_view) ⊑ V' ⌝ ∗
        ⎡mono_list_idx_own γcl (gen + 1) ninfo'⎤ ∗
        OmoEinfo ninfo.(γ_link) el eVl ∗
        OmoEinfo γg ninfo'.(enq_eid) eVenq' ∗ ⌜ eVenq'.(sync) ⊑ V' ⌝ ∗
        OmoCW γg ninfo.(γ_link) ninfo'.(enq_eid) el ∗
        OmoHb γg ninfo.(γ_link) ninfo'.(enq_eid) el ∗
        @{eVenq'.(sync)} (OmoEview ninfo.(γ_link) {[el; 0]}))).

Definition NodeResource N gen ninfo : vProp :=
  (* Cancellable invariants protecting points-to resources *)
  view_inv ninfo.(γ_link_inv) (msqN N (Z.of_nat gen))
    (append_only_loc (ninfo.(node_loc) >> link) ninfo.(γ_link) ∅ cas_only) ∗
  view_inv ninfo.(γ_data_inv) (msqN N (Z.of_nat gen))
    ((ninfo.(node_loc) >> data) ro↦{ninfo.(γ_data)} ninfo.(data_val)) ∗

  (* Accessors to the cancellable invariants *)
  (∃ q, @{ninfo.(base_view)} view_tok ninfo.(γ_link_inv) q) ∗
  (∃ q, @{ninfo.(base_view)} view_tok ninfo.(γ_data_inv) q) ∗

  (* Observation of each field *)
  @{ninfo.(base_view)} (OmoEview ninfo.(γ_link) {[0]} ∗
    (ninfo.(node_loc) >> data) ro⊒{ninfo.(γ_data)} ninfo.(data_val)).

Definition AllNodesInner N γg γcl gen ninfo : vProp :=
  ∃ eVenq El omol mol,
    OmoAuth ninfo.(γ_link) ninfo.(γs_link) (1/2) El omol mol _ ∗
    OmoEinfo γg ninfo.(enq_eid) eVenq ∗

    NodeResource N gen ninfo ∗

    NextFieldInfo γg ninfo γcl (omo_write_op omol) gen ∗
    ⌜ ∃ (z : Z), ninfo.(data_val) = #z ∧ eVenq.(type) = Enq z ∧ (z > 0)%Z ⌝.

Definition AllNodes N γg γcl CL : vProp :=
  [∗ list] gen↦ninfo ∈ CL, AllNodesInner N γg γcl gen ninfo.

(* This is used to derive the fact that every non-last node has nonnull value written in next field *)
Definition PrevLinkInfo γg γcl gen ninfo : vProp :=
  match gen with
  | 0 => emp
  | S gen' => ∃ ninfo' omol',
      ⎡mono_list_idx_own γcl gen' ninfo'⎤ ∗
      OmoLe γg ninfo'.(enq_eid) ninfo.(enq_eid) ∗
      OmoSnapOmo ninfo'.(γ_link) ninfo'.(γs_link) omol' ∗
      ⌜ length omol' = 2 ⌝
  end.

Definition AllPrevLinks γg γcl CL : vProp :=
  [∗ list] gen↦ninfo ∈ CL, PrevLinkInfo γg γcl gen ninfo.

(* Each [enq] event observes all previous [enq] events *)
Definition EnqSeen γg γcl CL : vProp :=
  [∗ list] gen↦ninfo ∈ CL,
    ∃ CL' (eVl : omo_event qevent) M,
      ⎡mono_list_lb_own γcl CL'⎤ ∗ ⌜ length CL' = (gen + 1)%nat ⌝ ∗
      OmoEinfo γg ninfo.(enq_eid) eVl ∗
      OmoUB γg ({[ninfo.(enq_eid)]} ∪ eVl.(eview) ∪ M) ninfo.(enq_eid) ∗
      @{eVl.(sync)} OmoEview γg ({[ninfo.(enq_eid)]} ∪ eVl.(eview) ∪ M) ∗
      eView_Enq_exact γg ({[ninfo.(enq_eid)]} ∪ eVl.(eview) ∪ M) CL'.

Definition AllEvents γg γh γcl γm E : vProp :=
  [∗ list] e↦eV ∈ E,
    match eV.(type) with
    | Enq _ => emp
    | _ => ∃ e' eh eh',
      OmoHb γg γh e eh ∗ OmoEq γg e e' ∗ OmoEq γh eh eh' ∗
      OmoCW γg γh e' eh' ∗ CWMonoValid γm e'
    end.

(* Each head message observes a tail message no earlier than current generation *)
Definition HeadSeenTail γh γt γst (esh : list event_id) : vProp :=
  [∗ list] gen↦eh ∈ esh,
    ∃ eVh V omot eidxt et,
      OmoEinfo γh eh eVh ∗

      OmoSnapOmo γt γst omot ∗
      @{V} OmoEview γt {[et]} ∗

      ⌜ (loc_event_msg eVh.(type)).2 = V
      ∧ lookup_omo omot eidxt = Some et
      ∧ gen ≤ gen_of eidxt ⌝.

(* Persistent knowledge that remembers variables used throughout the verification *)
Definition QueueBaseInfo γg γh γt γsh γst γih γit γcl γm Vb : vProp :=
  ∃ γa,
    OmoGname γg γa ∗
    ⎡mono_list_idx_own γa 0 (γh, γt, γsh, γst, γih, γit, γcl, γm, Vb)⎤.

Definition QueueInternalInv N γg E : vProp :=
  ∃ γh γt γs γsh γst γih γit γcl γm Vb Eh Et omo omoh omot stlist moh mot CL Mono,
    QueueBaseInfo γg γh γt γsh γst γih γit γcl γm Vb ∗

    OmoAuth γg γs (1/2) E omo stlist _ ∗
    OmoAuth γh γsh (1/2) Eh omoh moh _ ∗
    OmoAuth γt γst (1/2) Et omot mot _ ∗
    ⎡mono_list_auth_own γcl 1 CL⎤ ∗

    (∃ q, @{Vb} view_tok γih q) ∗
    (∃ q, @{Vb} view_tok γit q) ∗

    AllNodes N γg γcl CL ∗
    AllPrevLinks γg γcl CL ∗
    AllHeadMsg γg γh γs γcl γm (omo_write_op omoh) ∗
    HeadLastMsg γg γh γs γcl (omo_write_op omo) (omo_write_op omoh) CL ∗
    AllTailMsg γg γt γcl (omo_write_op omot) ∗
    CWMono γg γh γm Mono ∗
    EnqSeen γg γcl CL ∗
    AllEvents γg γh γcl γm E ∗
    HeadSeenTail γh γt γst (omo_write_op omoh) ∗
    ⌜ NoDup (node_loc <$> CL) ⌝.

Definition QueueInv (γg γs : gname) (q : loc) (E : history qevent) omo stlist : vProp :=
  OmoAuth γg γs (1/2)%Qp E omo stlist _.

Definition InternalInv_inner N γg : vProp := ∃ E, QueueInternalInv N γg E.
Definition InternInv N γg := inv (msqN N (-1)%Z) (InternalInv_inner N γg).

Definition QueueLocal (N : namespace) γg q M : vProp :=
  ∃ γh γt γsh γst γih γit γcl γm Vb Mh Mt CL,
    QueueBaseInfo γg γh γt γsh γst γih γit γcl γm Vb ∗
    InternInv N γg ∗

    ⊒Vb ∗
    view_inv γih (msqN N 0%Z) (append_only_loc (q >> head) γh ∅ cas_only) ∗
    view_inv γit (msqN N 0%Z) (append_only_loc (q >> tail) γt ∅ cas_only) ∗

    OmoEview γg M ∗
    OmoEview γh Mh ∗
    OmoEview γt Mt ∗
    ⎡mono_list_lb_own γcl CL⎤ ∗

    eView_Enq_exact γg M CL ∗
    ⌜ CL ≠ [] ⌝.

Local Instance eView_Enq_exact_persistent γg M CL : Persistent (eView_Enq_exact γg M CL).
Proof.
  apply @bi.sep_persistent; [apply _|].
  apply big_sepS_persistent. intros. apply @bi.exist_persistent. intros.
  apply @bi.sep_persistent; [apply _|]. destruct (x0.(type)); apply _.
Qed.
Local Instance eView_Enq_exact_objective γg M CL : Objective (eView_Enq_exact γg M CL).
Proof.
  apply sep_objective; try apply _.
  apply big_sepS_objective; intros. apply exists_objective; intros.
  apply sep_objective; try apply _. destruct (x.(type)); apply _.
Qed.
Local Instance eView_Enq_exact_timeless γg M CL : Timeless (eView_Enq_exact γg M CL).
Proof.
  apply @bi.sep_timeless; try apply _.
  apply big_sepS_timeless; intros. apply @bi.exist_timeless; intros.
  apply @bi.sep_timeless; try apply _. destruct (x0.(type)); apply _.
Qed.
Local Instance PrevLinkInfo_objective γg γcl gen ninfo : Objective (PrevLinkInfo γg γcl gen ninfo).
Proof. destruct gen; apply _. Qed.
Local Instance PrevLinkInfo_persistent γg γcl gen ninfo : Persistent (PrevLinkInfo γg γcl gen ninfo).
Proof. destruct gen; apply _. Qed.
Local Instance PrevLinkInfo_timeless γg γcl gen ninfo : Timeless (PrevLinkInfo γg γcl gen ninfo).
Proof. destruct gen; apply _. Qed.
Local Instance AllHeadMsgInner_persistent γg γh γs γcl γm genh eh : Persistent (AllHeadMsgInner γg γh γs γcl γm genh eh).
Proof.
  repeat (apply @bi.exist_persistent; intros).
  repeat (apply @bi.sep_persistent; [apply _|]).
  destruct x3; apply _.
Qed.
Local Instance AllHeadMsgInner_objective γg γh γs γcl γm genh eh : Objective (AllHeadMsgInner γg γh γs γcl γm genh eh).
Proof.
  repeat (apply exists_objective; intros).
  repeat (apply sep_objective; try apply _).
  destruct x3; apply _.
Qed.
Local Instance AllHeadMsgInner_timeless γg γh γs γcl γm genh eh : Timeless (AllHeadMsgInner γg γh γs γcl γm genh eh).
Proof.
  repeat (apply @bi.exist_timeless; intros).
  repeat (apply @bi.sep_timeless; try apply _).
  destruct x3; apply _.
Qed.
Local Instance QueueInternalInv_objective N γg E : Objective (QueueInternalInv N γg E).
Proof.
  repeat (apply exists_objective; intros).
  do 14 (apply sep_objective; [apply _|]).
  apply sep_objective; [|apply _].
  apply big_sepL_objective. intros. destruct x19.(type); apply _.
Qed.
Local Instance QueueLocal_persistent N γg q M : Persistent (QueueLocal N γg q M) := _.
Local Instance AllPrevLinks_timeless γg γcl CL : Timeless (AllPrevLinks γg γcl CL) := _.
Local Instance AllPrevLinks_persistent γg γcl CL : Persistent (AllPrevLinks γg γcl CL) := _.
Local Instance AllHeadMsg_timeless γg γh γs γcl γm esh : Timeless (AllHeadMsg γg γh γs γcl γm esh) := _.
Local Instance AllHeadMsg_persistent γg γh γs γcl γm esh : Persistent (AllHeadMsg γg γh γs γcl γm esh) := _.
Local Instance HeadLastMsg_timeless γg γh γs γcl es esh CL : Timeless (HeadLastMsg γg γh γs γcl es esh CL) := _.
Local Instance HeadLastMsg_persistent γg γh γs γcl es esh CL : Persistent (HeadLastMsg γg γh γs γcl es esh CL) := _.
Local Instance AllTailMsg_timeless γg γt γcl est : Timeless (AllTailMsg γg γt γcl est) := _.
Local Instance AllTailMsg_persistent γg γt γcl est : Persistent (AllTailMsg γg γt γcl est) := _.
Local Instance EnqSeen_timeless γg γcl CL : Timeless (EnqSeen γg γcl CL) := _.
Local Instance EnqSeen_persistent γg γcl CL : Persistent (EnqSeen γg γcl CL) := _.
Local Instance AllEvents_timeless γg γh γcl γm E : Timeless (AllEvents γg γh γcl γm E).
Proof. apply big_sepL_timeless. intros. destruct x.(type); apply _. Qed.
Local Instance AllEvents_persistent γg γh γcl γm E : Persistent (AllEvents γg γh γcl γm E).
Proof. apply big_sepL_persistent. intros. destruct (x.(type)); apply _. Qed.
Local Instance HeadSeenTail_timeless γh γt γst esh : Timeless (HeadSeenTail γh γt γst esh) := _.
Local Instance HeadSeenTail_persistent γh γt γst esh : Persistent (HeadSeenTail γh γt γst esh) := _.
Local Instance NextFieldInfo_persistent γg ninfo γcl es gen : Persistent (NextFieldInfo γg ninfo γcl es gen) := _.

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma NodeResource_dup N gen ninfo :
  NodeResource N gen ninfo -∗ NodeResource N gen ninfo ∗ NodeResource N gen ninfo.
Proof.
  iDestruct 1 as "(#Inv1 & #Inv2 & [%q1 [H1 H1']] & [%q2 [H2 H2']] & #Seen)".
  iSplitL "H1 H2"; iFrame "Inv1 Inv2 Seen"; [iSplitL "H1"|iSplitL "H1'"]; iExists _; iFrame.
Qed.

Lemma gen_le_enq_deq γg γh γs γsh γcl γm q Eh CL ninfo omoh moh gen1 gen2 deqid eh Mono :
  CL !! gen1 = Some ninfo →
  omo_write_op omoh !! gen2 = Some eh →
  gen1 ≤ gen2 →
  AllHeadMsg γg γh γs γcl γm (omo_write_op omoh) -∗
  OmoCW γg γh deqid eh -∗
  CWMonoValid γm deqid -∗
  OmoAuth γh γsh q Eh omoh moh _ -∗
  CWMono γg γh γm Mono -∗
  ⎡mono_list_auth_own γcl 1 CL⎤ -∗
  OmoLe γg ninfo.(enq_eid) deqid.
Proof.
  iIntros "%Hgen1 %Hgen2 %LE".
  iInduction LE as [|gen2'] "IH" forall (eh deqid Hgen2);
  iIntros "#AllHeadMsg #deqid↦eh #MONO✓deqid Mh● MONO CL●".
  - iDestruct (big_sepL_lookup with "AllHeadMsg") as "Inner"; [exact Hgen2|].
    iDestruct "Inner" as (??????) "(_ & #deqid'↦eh & _ & #enqid≤deqid' & _ & #CL@gen1 & _)".
    iDestruct (mono_list_auth_idx_lookup with "CL● CL@gen1") as %Hgen1'.
    rewrite Hgen1 in Hgen1'. inversion Hgen1'. subst ninfo0. clear Hgen1'.
    iDestruct (OmoCW_agree_2 with "deqid↦eh deqid'↦eh") as %[_ <-]. done.
  - have [eh' Hgen2'] : is_Some (omo_write_op omoh !! gen2').
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgen2. lia. }
    iDestruct (big_sepL_lookup with "AllHeadMsg") as "Inner"; [exact Hgen2'|].
    iDestruct "Inner" as (deqid' ?????) "(_ & deqid'↦eh' & #MONO✓deqid' & _ & #CL@gen2' & _)".
    iDestruct ("IH" with "[] AllHeadMsg deqid'↦eh' MONO✓deqid' Mh● MONO CL●") as "#enqid≤deqid'"; [done|].
    iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event gen2') (wr_event (S gen2')) with "Mh●") as "#eh'≤eh".
    { by rewrite lookup_omo_wr_event. } { by rewrite lookup_omo_wr_event. } { simpl. lia. }
    iDestruct (CWMono_acc with "MONO MONO✓deqid' MONO✓deqid deqid'↦eh' deqid↦eh eh'≤eh") as "#deqid'≤deqid".
    iDestruct (OmoLe_trans with "enqid≤deqid' deqid'≤deqid") as "#enqid≤deqid". iFrame "#".
Qed.

Lemma gen_le_enq_enq γg γs γcl q (E : history qevent) omo stlist CL eidx1 eidx2 gen1 gen2 ninfo1 ninfo2 :
  CL !! gen1 = Some ninfo1 →
  CL !! gen2 = Some ninfo2 →
  gen1 ≤ gen2 →
  lookup_omo omo eidx1 = Some ninfo1.(enq_eid) →
  lookup_omo omo eidx2 = Some ninfo2.(enq_eid) →
  AllPrevLinks γg γcl CL -∗
  OmoAuth γg γs q E omo stlist _ -∗
  ⎡mono_list_auth_own γcl 1 CL⎤ -∗
  ⌜ gen_of eidx1 ≤ gen_of eidx2 ⌝.
Proof.
  iIntros "%Hgen1 %Hgen2 %LE %Heidx1 %Heidx2 #AllPrevLinks M● CL●".
  iDestruct (OmoAuth_wf with "M●") as %[OMO_GOOD _].
  iInduction LE as [|gen2'] "IH" forall (eidx2 ninfo2 Hgen2 Heidx2).
  - rewrite Hgen1 in Hgen2. inversion Hgen2. subst ninfo2.
    by specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD Heidx1 Heidx2) as <-.
  - have [ninfo3 Hgen2'] : is_Some (CL !! gen2').
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgen2. lia. }

    iDestruct (big_sepL_lookup with "AllPrevLinks") as "Sgen2Info"; [exact Hgen2|].
    iDestruct "Sgen2Info" as (??) "(CL@gen2' & enqid3≤enqid2 & _)".
    iDestruct (mono_list_auth_idx_lookup with "CL● CL@gen2'") as %Hgen2''.
    rewrite Hgen2' in Hgen2''. inversion Hgen2''. subst ninfo'. clear Hgen2''.
    iDestruct (OmoAuth_OmoLe_l with "M● enqid3≤enqid2") as %[eidx3 Heidx3].
    iDestruct ("IH" with "[] [] M● CL●") as %LE1; [iPureIntro; exact Hgen2'|iPureIntro; exact Heidx3|].
    iDestruct (OmoLe_Le with "M● enqid3≤enqid2") as %LE2; try done. iPureIntro. lia.
Qed.

Lemma eView_Enq_exact_insert_nonenq γg M CL e eV :
  (∀ v, eV.(type) ≠ Enq v) →
  eView_Enq_exact γg M CL -∗
  OmoEinfo γg e eV -∗
  eView_Enq_exact γg ({[e]} ∪ M) CL.
Proof.
  iIntros "%NEQEnq [#M_CL1 M_CL2] #e✓eV".
  destruct (decide (e ∈ M)) as [IN|NIN].
  { replace ({[e]} ∪ M) with M; [|set_solver]. iFrame "∗#". }
  iSplitL "M_CL1".
  - iApply big_sepL_intro. iIntros "!> % % %".
    iDestruct (big_sepL_lookup with "M_CL1") as "%"; [done|]. iPureIntro. set_solver.
  - rewrite big_sepS_union; [|set_solver]. iFrame.
    rewrite big_sepS_singleton. iExists eV. iFrame "#". destruct (eV.(type)); try done.
    by specialize (NEQEnq v).
Qed.

Lemma eView_Enq_exact_union γg γcl M1 M2 CL1 CL2 :
  eView_Enq_exact γg M1 CL1 -∗
  eView_Enq_exact γg M2 CL2 -∗
  ⎡mono_list_lb_own γcl CL1⎤ -∗
  ⎡mono_list_lb_own γcl CL2⎤ -∗
  ∃ CL, eView_Enq_exact γg (M1 ∪ M2) CL ∗ ⎡mono_list_lb_own γcl CL⎤ ∗ ⌜ (length CL = (length CL1) `max` (length CL2))%nat ⌝.
Proof.
  iIntros "#M1_CL1 #M2_CL2 #CL1◯ #CL2◯".
  iDestruct (mono_list_lb_valid with "CL1◯ CL2◯") as %[LECL1CL2|LECL2CL1].
  - iExists CL2. iFrame "CL2◯". iSplitR; [|by apply prefix_length in LECL1CL2; iPureIntro; lia]. iSplit.
    + rewrite big_sepL_forall. iIntros "%gen %ninfo %Hninfo".
      iDestruct "M2_CL2" as "[M2_CL2 _]". iDestruct (big_sepL_lookup with "M2_CL2") as %M2INCL; [done|]. iPureIntro. set_solver.
    + iApply big_sepS_intro. iIntros "%e %eIncl !>". rewrite elem_of_union in eIncl. destruct eIncl as [eIncl|eIncl].
      * iDestruct "M1_CL1" as "[_ M1_CL1]". iDestruct (big_sepS_elem_of with "M1_CL1") as (eV) "[e✓eV CASE]"; [done|].
        iExists eV. iFrame "e✓eV". destruct (eV.(type)); try done. iDestruct "CASE" as %eInclCL. iPureIntro.
        eapply elem_of_prefix; [done|]. apply fmap_prefix. done.
      * iDestruct "M2_CL2" as "[_ M2_CL2]". iDestruct (big_sepS_elem_of with "M2_CL2") as "H"; [done|]. iFrame "H".
  - iExists CL1. iFrame "CL1◯". iSplitR; [|by apply prefix_length in LECL2CL1; iPureIntro; lia]. iSplit.
    + rewrite big_sepL_forall. iIntros "%gen %ninfo %Hninfo".
      iDestruct "M1_CL1" as "[M1_CL1 _]". iDestruct (big_sepL_lookup with "M1_CL1") as %M2INCL; [done|]. iPureIntro. set_solver.
    + iApply big_sepS_intro. iIntros "%e %eIncl !>". rewrite elem_of_union in eIncl. destruct eIncl as [eIncl|eIncl].
      * iDestruct "M1_CL1" as "[_ M1_CL1]". iDestruct (big_sepS_elem_of with "M1_CL1") as "H"; [done|]. iFrame "H".
      * iDestruct "M2_CL2" as "[_ M2_CL2]". iDestruct (big_sepS_elem_of with "M2_CL2") as (eV) "[e✓eV CASE]"; [done|].
        iExists eV. iFrame "e✓eV". destruct (eV.(type)); try done. iDestruct "CASE" as %eInclCL. iPureIntro.
        eapply elem_of_prefix; [done|]. apply fmap_prefix. done.
Qed.

Lemma QueueBaseInfo_agree γg γh γh' γt γt' γsh γsh' γst γst' γih γih' γit γit' γcl γcl' γm γm' Vb Vb' :
  QueueBaseInfo γg γh γt γsh γst γih γit γcl γm Vb -∗
  QueueBaseInfo γg γh' γt' γsh' γst' γih' γit' γcl' γm' Vb' -∗
  ⌜ γh = γh' ∧ γt = γt' ∧ γsh = γsh' ∧ γst = γst' ∧ γih = γih' ∧ γit = γit'
  ∧ γcl = γcl' ∧ γm = γm' ∧ Vb = Vb' ⌝.
Proof.
  iDestruct 1 as (γa) "[#H1 #IDX1]". iDestruct 1 as (γa') "[#H2 #IDX2]".
  iDestruct (OmoGname_agree with "H1 H2") as %<-.
  iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %H.
  inversion H. iPureIntro. done.
Qed.

Lemma CL_idx_agree γcl q CL idx1 idx2 ninfo1 ninfo2 :
  NoDup (node_loc <$> CL) →
  ninfo1.(node_loc) = ninfo2.(node_loc) →
  mono_list_auth_own γcl q CL -∗
  mono_list_idx_own γcl idx1 ninfo1 -∗
  mono_list_idx_own γcl idx2 ninfo2 -∗
  ⌜ idx1 = idx2 ⌝.
Proof.
  iIntros (NDCL EQloc) "CL● #IDX1 #IDX2".
  iDestruct (mono_list_auth_idx_lookup with "CL● IDX1") as %Hidx1.
  iDestruct (mono_list_auth_idx_lookup with "CL● IDX2") as %Hidx2.
  iPureIntro. eapply NoDup_lookup; try done.
  - rewrite list_lookup_fmap Hidx1. done.
  - rewrite list_lookup_fmap Hidx2 EQloc. done.
Qed.

Local Tactic Notation "base_agree" "with" constr(Hs) :=
  iDestruct (QueueBaseInfo_agree with Hs) as %(<- & <- & <- & <- & <- & <- & <- & <- & <-).

Lemma QueueInv_Linearizable_instance :
  ∀ γg γs q E omo stlist, QueueInv γg γs q E omo stlist ⊢ ⌜ Linearizability_omo E omo stlist ⌝.
Proof. intros. iIntros "M●". by iDestruct (OmoAuth_Linearizable with "M●") as %?. Qed.

Lemma QueueInv_OmoAuth_acc_instance :
  ∀ γg γs q E omo stlist,
    QueueInv γg γs q E omo stlist
    ⊢ OmoAuth γg γs (1/2)%Qp E omo stlist _ ∗ (OmoAuth γg γs (1/2)%Qp E omo stlist _ -∗ QueueInv γg γs q E omo stlist).
Proof. intros. iIntros "M●". iFrame. iIntros "M●". iFrame. Qed.

Lemma QueueLocal_OmoEview_instance :
  ∀ N γg q M, QueueLocal N γg q M ⊢ OmoEview γg M.
Proof. intros. by iDestruct 1 as (????????????) "(_ & _ & _ & _ & _ & M◯ & _)". Qed.

Lemma new_queue_spec :
  new_queue_spec' new_queue QueueLocal QueueInv.
Proof.
  iIntros (N tid V0 Φ) "⊒V0 Post". wp_lam.
  (* Allocate sentinel node *)
  wp_apply wp_new; [done..|].
  iIntros (n) "([n†|%] & n↦ & Hmn & _)"; [|done].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "n↦" as "[n0↦ n1↦]".
  wp_pures. rewrite -[Z.to_nat 0]/(0%nat) shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  (* Allocate head/tail location *)
  wp_apply wp_new; [done..|].
  iIntros (q) "([q†|%] & q↦ & Hmq & _)"; [|done].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iDestruct "q↦" as "[hd↦ tl↦]".
  wp_pures. rewrite -[Z.to_nat 0]/(0%nat) shift_0.
  wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_apply wp_fupd. wp_write.

  (* Create [append_only_loc] *)
  iCombine "n0↦ n1↦ hd↦ tl↦" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1) "(#⊒V1 & %LeV0V1 & (n0↦@V1 & n1↦@V1 & hd↦@V1 & tl↦@V1))".

  iAssert (|={⊤}=> @{V1} (∃ Vn γln γsn eVn0 γiln, ⊒Vn ∗
    view_inv γiln (msqN N 0%Z) (append_only_loc n γln ∅ cas_only) ∗
    view_tok γiln 1%Qp ∗
    OmoAuth γln γsn (1/2)%Qp [eVn0] (omo_append_w [] 0 []) [(0, (#0, Vn))] _ ∗
    OmoEview γln {[0]} ∗ OmoEinfo γln 0 eVn0 ∗ OmoTokenW γln 0 ∗
    ⌜ eVn0.(type) = WriteE (#0, Vn) ∧ eVn0.(sync) = Vn
    ∧ V1 ⊑ Vn ⌝))%I
    with "[n0↦@V1]" as ">(%&%&%&%&%& #⊒Vn@V1 & #Iγiln@V1 & Accγiln & Mn●@V1 & #Mn◯@V1 &
      #en0✓eVn0@V1 & WCOMMITn@V1 & (%eVn0EV & %eVn0SYNC & %LeV1Vn))".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "n0↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[n0↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 n0↦") as (γln γsn Vn eVn0)
      "(#⊒Vn & Mn● & [#Mn◯@Vn #⊒V1@Vn] & omon↦ & WCOMMITn & #en0✓eVn0 & [%eVn0EV %eVn0SYNC])"; [done|].
    iDestruct (view_at_unfold with "⊒V1@Vn") as "LeV1Vn". rewrite monPred_at_in.
    iDestruct "LeV1Vn" as %LeV1Vn.
    iDestruct (view_at_elim with "⊒Vn Mn◯@Vn") as "Mn◯".

    iMod (view_inv_alloc (msqN N 0%Z) _) as (γiln) "Inv".
    iMod ("Inv" $! (append_only_loc n γln ∅ cas_only) with "[omon↦]")
      as "[#Inv Acc]"; [iFrame|].

    iModIntro. repeat iExists _. iFrame "⊒Vn Inv Acc Mn● WCOMMITn Mn◯ en0✓eVn0".
    iPureIntro. done. }
  iAssert (⌜ Vn = V1 ⌝)%I with "[-]" as %->.
  { iDestruct (view_at_unfold with "⊒Vn@V1") as "LeVnV1". rewrite monPred_at_in.
    iDestruct "LeVnV1" as %LeVnV1. iPureIntro. solve_lat. }
  clear LeV1Vn. iClear "⊒Vn@V1".
  iDestruct (view_at_elim with "⊒V1 Mn●@V1") as "Mn●".
  iDestruct (view_at_elim with "⊒V1 WCOMMITn@V1") as "WCOMMITn".
  iDestruct (view_at_elim with "⊒V1 Iγiln@V1") as "Iγiln". iClear "Iγiln@V1".
  iDestruct (view_at_elim with "⊒V1 en0✓eVn0@V1") as "en0✓eVn0". iClear "en0✓eVn0@V1".

  iAssert (|={⊤}=> @{V1} (∃ γdn γidn,
    view_inv γidn (msqN N 0%Z) ((n >> data) ro↦{γdn} #1) ∗
    view_tok γidn 1%Qp ∗ (n >> data) ro⊒{γdn} #1))%I
    with "[n1↦@V1]" as ">(%&%& #Iγidn@V1 & Accγidn & #Seenγdn@V1)".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "n1↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[n1↦ #⊒V1]".
    iMod (ROPtsTo_from_na with "n1↦") as (γdn) "n1↦".
    iDestruct (ROPtsTo_ROSeen with "n1↦") as "#⊒n1".

    iMod (view_inv_alloc (msqN N 0%Z) _) as (γidn) "Inv".
    iMod ("Inv" $! ((n >> data) ro↦{γdn} #1)%I with "n1↦") as "[#Inv Acc]".

    iModIntro. repeat iExists _. iFrame "Inv Acc ⊒n1". }
  iDestruct (view_at_elim with "⊒V1 Iγidn@V1") as "Iγidn". iClear "Iγidn@V1".

  iAssert (|={⊤}=> @{V1} (∃ Vt γt γst eVt0 γit, ⊒Vt ∗
    view_inv γit (msqN N 0%Z) (append_only_loc (q >> 1) γt ∅ cas_only) ∗
    view_tok γit 1%Qp ∗
    OmoAuth γt γst (1/2)%Qp [eVt0] (omo_append_w [] 0 []) [(0, (#n, Vt))] _ ∗
    OmoEview γt {[0]} ∗ OmoEinfo γt 0 eVt0 ∗ OmoTokenW γt 0 ∗
    ⌜ eVt0.(type) = WriteE (#n, Vt) ∧ eVt0.(sync) = Vt
    ∧ V1 ⊑ Vt ⌝))%I
    with "[tl↦@V1]" as ">(%&%&%&%&%& #⊒Vt@V1 & #Iγit@V1 & Accγit & Mt●@V1 & #Mt◯@V1 &
      #et0✓eVt0@V1 & WCOMMITt@V1 & (%eVt0EV & %eVt0SYNC & %LeV1Vt))".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "tl↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[tl↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 tl↦") as (γt γst Vt eVt0)
      "(#⊒Vt & Mt● & [#Mt◯@Vt #⊒V1@Vt] & omot↦ & WCOMMITt & #et0✓eVt0 & [%eVt0EV %eVt0SYNC])"; [done|].
    iDestruct (view_at_unfold with "⊒V1@Vt") as "LeV1Vt". rewrite monPred_at_in.
    iDestruct "LeV1Vt" as %LeV1Vt.
    iDestruct (view_at_elim with "⊒Vt Mt◯@Vt") as "Mt◯".

    iMod (view_inv_alloc (msqN N 0%Z) _) as (γit) "Inv".
    iMod ("Inv" $! (append_only_loc (q >> 1) γt ∅ cas_only) with "omot↦") as "[#Inv Acc]".

    iModIntro. repeat iExists _. iFrame "⊒Vt Inv Acc Mt● WCOMMITt Mt◯ et0✓eVt0".
    iPureIntro. done. }
  iAssert (⌜ Vt = V1 ⌝)%I with "[-]" as %->.
  { iDestruct (view_at_unfold with "⊒Vt@V1") as "LeVtV1". rewrite monPred_at_in.
    iDestruct "LeVtV1" as %LeVtV1. iPureIntro. solve_lat. }
  clear LeV1Vt. iClear "⊒Vt@V1".
  iDestruct (view_at_elim with "⊒V1 Mt●@V1") as "Mt●".
  iDestruct (view_at_elim with "⊒V1 WCOMMITt@V1") as "WCOMMITt".
  iDestruct (view_at_elim with "⊒V1 Iγit@V1") as "Iγit". iClear "Iγit@V1".
  iDestruct (view_at_elim with "⊒V1 et0✓eVt0@V1") as "et0✓eVt0". iClear "et0✓eVt0@V1".

  iAssert (|={⊤}=> @{V1} (∃ Vh γh γsh eVh0 γih, ⊒Vh ∗
    view_inv γih (msqN N 0%Z) (append_only_loc q γh ∅ cas_only) ∗
    view_tok γih 1%Qp ∗
    OmoAuth γh γsh (1/2)%Qp [eVh0] (omo_append_w [] 0 []) [(0, (#n, Vh))] _ ∗
    OmoEview γh {[0]} ∗ OmoEinfo γh 0 eVh0 ∗ OmoTokenW γh 0 ∗
    ⌜ eVh0.(type) = WriteE (#n, Vh) ∧ eVh0.(sync) = Vh
    ∧ V1 ⊑ Vh ⌝))%I
    with "[hd↦@V1]" as ">(%&%&%&%&%& #⊒Vh@V1 & #Iγih@V1 & Accγih & Mh●@V1 & #Mh◯@V1 &
      #eh0✓eVh0@V1 & WCOMMITh@V1 & (%eVh0EV & %eVh0SYNC & %LeV1Vh))".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "hd↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[hd↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 hd↦") as (γh γsh Vh eVh0)
      "(#⊒Vh & Mh● & [#Mh◯@Vh #⊒V1@Vh] & omoh↦ & WCOMMITh & #eh0✓eVh0 & [%eVh0EV %eVh0SYNC])"; [done|].
    iDestruct (view_at_unfold with "⊒V1@Vh") as "LeV1Vh". rewrite monPred_at_in.
    iDestruct "LeV1Vh" as %LeV1Vh.
    iDestruct (view_at_elim with "⊒Vh Mh◯@Vh") as "Mh◯".

    iMod (view_inv_alloc (msqN N 0%Z) _) as (γih) "Inv".
    iMod ("Inv" $! (append_only_loc q γh ∅ cas_only) with "omoh↦") as "[#Inv Acc]".

    iModIntro. repeat iExists _. iFrame "⊒Vh Inv Acc Mh● WCOMMITh Mh◯ eh0✓eVh0".
    iPureIntro. done. }
  iAssert (⌜ Vh = V1 ⌝)%I with "[-]" as %->.
  { iDestruct (view_at_unfold with "⊒Vh@V1") as "LeVhV1". rewrite monPred_at_in.
    iDestruct "LeVhV1" as %LeVhV1. iPureIntro. solve_lat. }
  clear LeV1Vh. iClear "⊒Vh@V1".
  iDestruct (view_at_elim with "⊒V1 Mh●@V1") as "Mh●".
  iDestruct (view_at_elim with "⊒V1 WCOMMITh@V1") as "WCOMMITh".
  iDestruct (view_at_elim with "⊒V1 Iγih@V1") as "Iγih". iClear "Iγih@V1".
  iDestruct (view_at_elim with "⊒V1 eh0✓eVh0@V1") as "eh0✓eVh0". iClear "eh0✓eVh0@V1".

  set Menq := {[0%nat]}.
  set eVenq := mkOmoEvent (Enq 1) V1 Menq.

  iMod (@mono_list_own_alloc (gname * gname * gname * gname *
    gname * gname * gname * gname * view) _ _ nil) as (γa) "[Hγa● _]".

  (* Initial events are two consecutive events: Dummy Enqueue & Dummy Dequeue *)
  iMod (@OmoAuth_alloc_Gname _ _ _ _ _ eVenq ([] ++ [(0, 1%Z, eVenq.(sync), eVenq.(eview))]) _ γa _
    queue_interpretable with "WCOMMITn") as (γg γs) "(M● & #M◯1@V1 & #e0↦en0 & #e0✓eVenq & #e0↪st0 & #GNγa & WCOMMIT1)".
  { by eapply queue_step_Enq. } { done. }
  iDestruct (OmoHbToken_finish with "M●") as "M●".

  set Mdeq := {[1%nat]} ∪ Menq.
  set eVdeq := mkOmoEvent (Deq 1) V1 Mdeq.

  iMod (OmoAuth_insert_last with "M● M◯1@V1 WCOMMITh []")
    as "(M● & #M◯2@V1 & #e1↦eh0 & #e1✓eVdeq & #e1↪st1 & WCOMMIT2)".
  { have ? : step 1%nat eVdeq [(0, 1%Z, eVenq.(sync), eVenq.(eview))] []; [|by iPureIntro; split_and!].
    eapply queue_step_Deq; try done. }
  iMod (OmoHb_new_1 with "M● e1✓eVdeq eh0✓eVh0") as "[M● #e1⊒eh0]"; [rewrite eVh0SYNC; solve_lat|].
  iDestruct (OmoHbToken_finish with "M●") as "M●".
  iDestruct (OmoLe_get_append_w with "M● e0✓eVenq") as "#e0≤e1".
  iMod (CWMono_new γg γh) as (γm) "MONO".
  iMod (CWMono_insert_last_last (wr_event 1) with "MONO M● Mh● e1↦eh0")
    as "(MONO & #MONO✓e1 & M● & Mh●)"; [done|done|].

  set ninfo1 := mkNodeInfo 0 γln γsn γdn γiln γidn #1 n V1.
  set CL := [ninfo1].
  iMod (mono_list_own_alloc CL) as (γcl) "[CL● #CL◯]".

  iAssert (eView_Enq_exact γg Mdeq CL)%I with "[-]" as "#M_CL".
  { subst Mdeq Menq CL. iSplit.
    - rewrite big_sepL_singleton. iPureIntro. set_solver-.
    - iApply big_sepS_intro. iIntros "%e %eIn". destruct (decide (e = 0)) as [->|NEQ]; iModIntro.
      + iExists eVenq. iFrame "e0✓eVenq". subst eVenq. iPureIntro. set_solver-.
      + have EQ : e = 1 by set_solver. subst e. iExists eVdeq. iFrame "e1✓eVdeq". }

  iAssert (OmoUB γg Mdeq 1)%I with "[-]" as "#MAXgen_e1".
  { subst Mdeq Menq. iApply big_sepS_forall.
    iIntros "%e %eIn". destruct (decide (e = 0)) as [->|NEQ]; [done|].
    have EQ : e = 1 by set_solver. subst e.
    iDestruct (OmoEq_get_from_Einfo with "e1✓eVdeq") as "e1=e1".
    iDestruct (OmoLe_get_from_Eq with "e1=e1") as "e1≤e1". done. }

  iMod (mono_list_auth_own_update with "Hγa●") as "[_ #Hγa◯]".
  { have H : [] ⊑ [(γh, γt, γsh, γst, γih, γit, γcl, γm, V1)]; [|exact H].
    by apply prefix_nil. }

  iAssert (QueueBaseInfo γg γh γt γsh γst γih γit γcl γm V1)%I with "[-]" as "#QInfo".
  { iDestruct (mono_list_idx_own_get 0 with "Hγa◯") as "IDX"; [done|].
    iExists γa. iFrame "GNγa IDX". }

  iAssert (AllNodes N γg γcl CL)%I with "[Mn● Accγiln Accγidn]" as "AllNodes1".
  { subst CL. iApply big_sepL_singleton.
    repeat iExists _. iFrame "Mn● e0✓eVenq". iSplitL; last iSplitL.
    - rewrite /NodeResource !shift_0 /= -[Z.of_nat 0]/(0%Z).
      iFrame "Iγiln Iγidn Mn◯@V1 Seenγdn@V1". iSplitL "Accγiln"; iExists _; iFrame.
    - repeat iExists _. iFrame "en0✓eVn0". iSplit; [iPureIntro; rewrite eVn0EV; done|]. iLeft. iPureIntro. done.
    - iPureIntro. exists 1%Z. split_and!; try done. }

  iDestruct "M●" as "[M● M●']".
  iDestruct (OmoSnapOmo_get with "Mt●") as "#Mt◯".
  iMod (inv_alloc (msqN N (-1)%Z) _ (InternalInv_inner N γg) with "[-M●' Post WCOMMIT1 WCOMMIT2]") as "#I".
  { iNext. repeat iExists _. iFrame "QInfo M● CL● Mh● Mt● MONO AllNodes1".
    iSplitL "Accγih"; [iExists _; iFrame|]. iSplitL "Accγit"; [iExists _; iFrame|]. simpl.
    iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
    - iApply big_sepL_singleton. done.
    - iApply big_sepL_singleton. iExists 1,eVh0,ninfo1,V1,[],{[0]}.
      iDestruct (mono_list_idx_own_get 0 with "CL◯") as "{CL◯}CL◯"; [done|].
      iFrame "#". iPureIntro. rewrite eVh0EV. split; [done|]. solve_lat.
    - iExists 0,1,[],1,[ninfo1],eVh0,Mdeq. rewrite eVh0EV. simpl. by iFrame "#".
    - iApply big_sepL_singleton. iExists eVt0,ninfo1,V1,eVenq.
      iDestruct (mono_list_idx_own_get 0 with "CL◯") as "{CL◯}CL◯"; [done|].
      iFrame "#". iPureIntro. rewrite eVt0EV. split; [done|]. solve_lat.
    - iApply big_sepL_singleton. iExists [ninfo1],eVenq,{[0]}. subst eVenq. simpl. iFrame "#".
      have EQ : {[0]} ∪ Menq ∪ {[0]} = {[0]} by set_solver. rewrite !EQ. clear EQ.
      iFrame "#". iSplit; [done|]. iSplit; last iSplit.
      + rewrite /OmoUB big_sepS_singleton.
        iDestruct (OmoEq_get_from_Einfo with "e0✓eVenq") as "e0=e0".
        by iDestruct (OmoLe_get_from_Eq with "e0=e0") as "e0≤e0".
      + rewrite big_sepL_singleton. set_solver-.
      + rewrite big_sepS_singleton. iExists _. iFrame "e0✓eVenq". iPureIntro. set_solver-.
    - rewrite /AllEvents /=. iSplit; [done|]. iSplit; [|done].
      repeat iExists _. iFrame "e1↦eh0 MONO✓e1 e1⊒eh0".
      by iSplit; [iApply OmoEq_get_from_Einfo|iApply (@OmoEq_get_from_Einfo loc_event)].
    - iApply big_sepL_singleton. iExists _,_,_,(wr_event 0),_. iFrame "#".
      iPureIntro. rewrite eVh0EV. split_and!; try done.
    - iPureIntro. apply NoDup_singleton. }

  iDestruct ("Post" $! γg γs q V1 V1 Menq Mdeq with "[M●' WCOMMIT1 WCOMMIT2]")
    as "HΦ"; [|iModIntro; by iApply "HΦ"].
  iFrame "⊒V1 WCOMMIT1 WCOMMIT2 M●'". iSplit; [|done]. repeat iExists _. iFrame "#".
  rewrite shift_0. iFrame "#". iSplit; [|done]. done.
Qed.

Lemma try_enq_spec :
  try_enq_spec' try_enq QueueLocal QueueInv.
Proof.
  intros N DISJ q tid γg M V0 v VGTZ. iIntros "#⊒V0 #QueueLocal" (Φ) "AU".
  iDestruct "QueueLocal" as (????????? Mh Mt CL0) "(QInfo & QInv & ⊒Vb & Iγih & Iγit &
    M◯ & Mh◯ & Mt◯ & CL◯0 & M_CL0 & %CL0NEQ)".

  iCombine "⊒Vb Iγih Iγit M◯ Mh◯" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' &
    (#⊒Vb@V0' & #Iγih@V0' & #Iγit@V0' & #M◯@V0' & #Mh◯@V0'))".
  iClear "RES".

  wp_lam. wp_apply wp_new; [done..|].
  iIntros (n) "([n†|%] & n↦ & Hms & _)"; [|done].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iDestruct "n↦" as "[n↦ n_1↦]".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 0]/(0%nat). rewrite !shift_0. wp_write.
  iLöb as "IH". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ #(q >> tail))%E.

  (* Inv access 1 *)
  iInv "QInv" as (E1) "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%Eh1 & %Et1 & %omo1 & %omoh1 & %omot1 & %stlist1 & %moh1 &
    %mot1 & %CL1 & %Mono1 & >QInfo' & >M●1 & >Mh●1 & >Mt●1 & >CL●1 & >Accγih & >Accγit & AllNodes1 &
    >#AllPrevLinks1 & >#AllHeadMsg1 & >#HeadLastMsg1 & >#AllTailMsg1 & >MONO1 & >#EnqSeen1 & >#AllEvents1 &
    >#HeadSeenTail1 & >%NDCL1)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoSnapOmo_get with "Mt●1") as "#OMOt1◯".

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "Accγit" as (qit1) "[Accγit Accγit']".
  iDestruct (view_at_elim with "⊒Vb Accγit'") as "Accγit'".
  iMod (view_inv_acc_base' with "[$Iγit $Accγit']") as "[Accγit' H]"; [solve_ndisj|].
  iDestruct "H" as (Vbt1) "[omot↦1 IγitClose]".
  iDestruct (view_join_elim' with "omot↦1 ⊒V0'") as (V0'') "(#⊒V0'' & %LeV0'V0'' & omot↦1)".
  rewrite view_at_later. iDestruct "omot↦1" as ">omot↦1".

  wp_apply (append_only_loc_acquire_read with "[$Mt●1 $Mt◯ $omot↦1 $⊒V0'']"); [solve_ndisj|].
  iIntros (et1 gent1 vt1 Vt1 V1 eVt1 eVtn1)
    "(Pures & Mt●1 & _ & #MAXgen_et1 & #et1✓eVt1 & #etn1✓eVtn1 & #et1=etn1 & #⊒V1 & #Mt◯1'@V1 & omot↦1)".
  iDestruct "Pures" as %(Eqgent1 & eVt1EV & LeV0''Vt1V1 & eVtn1EV & eVtn1SYNC).

  (* Close the view_inv immediately *)
  iDestruct "IγitClose" as "[IγitClose _]".
  iMod ("IγitClose" with "Accγit' [omot↦1]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦1] ⊒V1").
    have ? : (Vbt1 ⊔ V0'') ⊔ V1 ⊑ V1 ⊔ Vbt1 by solve_lat.
    iFrame "omot↦1". }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllTailMsg1") as (eVt1' ninfo1 Vt1' eVenq1)
    "(et1✓eVt1' & ninfo1✓eVenq1 & CL@gent1 & (%eVt1'EV & %LeSYNCVtl & %Leninfo1Vt1'))"; [exact Eqgent1|].
  iDestruct (OmoEinfo_agree with "et1✓eVt1 et1✓eVt1'") as %<-.
  rewrite eVt1EV in eVt1'EV. inversion eVt1'EV. subst vt1 Vt1'. clear eVt1'EV.

  (* Get node resource of ninfo1.(node_loc) *)
  iDestruct (mono_list_auth_idx_lookup with "CL●1 CL@gent1") as %CL1gent1.
  iAssert (AllNodes N γg γcl CL1 ∗ NodeResource N gent1 ninfo1)%I
    with "[AllNodes1]" as "[AllNodes1 RESninfo1]".
  { iDestruct (big_sepL_lookup_acc with "AllNodes1") as "[H AllNodes1]"; [exact CL1gent1|].
    iDestruct "H" as (????) "(H1 & H2 & Res & H4)".
    iDestruct (NodeResource_dup with "Res") as "[Res Res']". iFrame "Res'".
    iApply "AllNodes1". repeat iExists _. iFrame "H1 H2 Res H4". }

  (* Close the invariant *)
  iMod ("Hclose" with "[-AU n† n↦ n_1↦ Hms RESninfo1]") as "_".
  { repeat iExists _. iFrame "QInfo". iFrame. iSplitL; [iExists _; iFrame|].
    rewrite omo_insert_r_write_op.
    iFrame "AllPrevLinks1 AllHeadMsg1 AllTailMsg1 EnqSeen1 AllEvents1 HeadLastMsg1 HeadSeenTail1".
    iPureIntro. done. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 0]/(0%nat).
  wp_bind (!ᵃᶜ #(ninfo1.(node_loc) >> link))%E.

  (* Inv access 2 *)
  iInv "QInv" as (E2) "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%Eh2 & %Et2 & %omo2 & %omoh2 & %omot2 & %stlist2 & %moh2 &
    %mot2 & %CL2 & %Mono2 & >QInfo' & >M●2 & >Mh●2 & >Mt●2 & >CL●2 & >Accγih & >Accγit & AllNodes2 &
    >#AllPrevLinks2 & >#AllHeadMsg2 & >#HeadLastMsg2 & >#AllTailMsg2 & >MONO2 & >#EnqSeen2 & >#AllEvents2 &
    >#HeadSeenTail2 & >%NDCL2)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "RESninfo1" as "(#Ininfo1_l & #Ininfo1_d & [%q1 Accninfo1_l] & _ & [#Ml1◯@Vninfo1 _])".
  iDestruct (view_at_mono_2 _ V1 with "Ml1◯@Vninfo1") as "Ml1◯@V1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 Ml1◯@V1") as "Ml1◯".
  iDestruct (view_at_mono_2 _ V1 with "Accninfo1_l") as "Accninfo1_l"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 Accninfo1_l") as "Accninfo1_l".

  iMod (view_inv_acc_base' with "[$Ininfo1_l $Accninfo1_l]") as "[Accninfo1_l H]".
  { have ? : (Z.of_nat gent1 ≠ -1)%Z by lia. solve_ndisj. }
  iDestruct "H" as (Vbl1) "[omol1↦ Ininfo1_l_close]".
  iDestruct (view_join_elim' with "omol1↦ ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & omol1↦)".
  rewrite view_at_later. iDestruct "omol1↦" as ">omol1↦".

  iDestruct (mono_list_auth_idx_lookup with "CL●2 CL@gent1") as %HCL2gent1.
  iDestruct (big_sepL_later with "AllNodes2") as "AllNodes2".
  iDestruct (big_sepL_lookup_acc with "AllNodes2") as "[Inner Close]"; [exact HCL2gent1|].
  iDestruct "Inner" as (eVenq1' El1 omol1 mol1)
    "(>Ml1● & >#ninfo1✓eVenq1' & RESninfo1 & >#Fieldl1 & Hgent1)".
  iDestruct (OmoEinfo_agree with "ninfo1✓eVenq1 ninfo1✓eVenq1'") as %<-.
  iClear "ninfo1✓eVenq1'".

  wp_apply (append_only_loc_acquire_read with "[$Ml1● $Ml1◯ $omol1↦ $⊒V1']"); [solve_ndisj|].
  iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
    "(Pures & Ml1● & _ & #MAXgen_el2 & #el2✓eVl2 & #eln2✓eVln2 & #el2=eln2 & #⊒V2 & #Ml1◯'@V2 & omol1↦)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1'Vl2V2 & eVln2EV & eVln2SYNC).

  (* Close the view_inv *)
  iDestruct "Ininfo1_l_close" as "[H _]".
  iMod ("H" with "Accninfo1_l [omol1↦]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol1↦] ⊒V2").
    have ? : (Vbl1 ⊔ V1') ⊔ V2 ⊑ V2 ⊔ Vbl1 by solve_lat.
    iFrame "omol1↦". }
  iModIntro.

  destruct genl2; last first.
  { (* Read pointer to next node from next field. Retry *)
    iPoseProof "Fieldl1" as (eVl0) "(#e0✓eVl0 & %eVl0EV & [%Homol1|CASE2])".
    { rewrite Homol1 in Eqgenl2. inversion Eqgenl2. }
    iDestruct "CASE2" as (?? ninfo2 eVenq2 ?) "((%Homol1 & %NZel2 & %eVl2EV' & %Leninfo2Vl2) &
      #CL@Sgent1 & #el2✓eVl2' & #ninfo2✓eVenq2 & %LeeVenq2Vl2 & _)".
    iAssert (⌜ el = el2 ⌝)%I with "[-]" as %->. { rewrite Homol1 /= in Eqgenl2. by destruct genl2; inversion Eqgenl2. }
    iDestruct (OmoEinfo_agree with "el2✓eVl2 el2✓eVl2'") as %<-.
    rewrite eVl2EV in eVl2EV'. inversion eVl2EV'. subst vl2 V'. clear eVl2EV'. iClear "el2✓eVl2'".

    iDestruct ("Close" with "[Ml1● RESninfo1 Hgent1]") as "AllNodes2".
    { repeat iExists _. iFrame "ninfo1✓eVenq1 Ml1● RESninfo1". rewrite omo_insert_r_write_op.
      iFrame "Fieldl1 Hgent1". }
    rewrite -big_sepL_later.
    iMod ("Hclose" with "[-AU n† n↦ n_1↦ Hms]") as "_".
    { repeat iExists _. iFrame "QInfo". iFrame.
      iFrame "AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2 EnqSeen2".
      iFrame "AllEvents2 HeadSeenTail2". iPureIntro. done. }
    iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casʳᵉˡ(_, _, _))%E.

    (* Inv access 3 *)
    iInv "QInv" as (E3) "H" "Hclose".
    iDestruct "H" as (?? γs3 ???????) "(%Eh3 & %Et3 & %omo3 & %omoh3 & %omot3 & %stlist3 & %moh3 &
      %mot3 & %CL3 & %Mono3 & >QInfo' & >M●3 & >Mh●3 & >Mt●3 & >CL●3 & >Accγih & >Accγit & AllNodes3 &
      >#AllPrevLinks3 & >#AllHeadMsg3 & >#HeadLastMsg3 & >#AllTailMsg3 & >MONO3 & >#EnqSeen3 & >#AllEvents3 &
      >#HeadSeenTail3 & >%NDCL3)".
    base_agree with "QInfo QInfo'". iClear "QInfo'".
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●3 OMOt1◯") as %[_ LEomot1wr].
    iDestruct (OmoAuth_wf with "Mt●3") as %[OMO_GOODt3 _].
    iDestruct (OmoAuth_omo_nonempty with "Mt●3") as %Nomot3.
    have NZomot3 : length omot3 ≠ 0 by destruct omot3; try done; lia.

    (* Get `append_only_loc` by accessing view_inv *)
    iDestruct "Accγit" as (qit3) "[Accγit Accγit']".
    iDestruct (view_at_elim with "⊒Vb Accγit'") as "Accγit'".
    iMod (view_inv_acc_base' with "[$Iγit $Accγit']") as "[Accγit' H]"; [solve_ndisj|].
    iDestruct "H" as (Vbt3) "[omot↦3 IγitClose]".
    iDestruct (view_join_elim' with "omot↦3 ⊒V2") as (V2') "(#⊒V2' & %LeV2V2' & omot↦3)".
    rewrite view_at_later. iDestruct "omot↦3" as ">omot↦3".

    wp_apply (append_only_loc_cas_only_cas_live_loc _ _ _ _ _ _ _ ∅ _ _ _ ninfo1.(node_loc)
      ninfo2.(node_loc) _ ∅ with "[$Mt●3 $Mt◯ $omot↦3 $⊒V2']"); try done; [solve_ndisj|..].

    iIntros (b3 et3 gent3 vt3 Vt3 V3 mot3' omot3' eVt3 eVtn3)
      "(Pures & #MAXgen_et3 & #et3✓eVt3 & #etn3✓eVtn3 & Mt●3 & #⊒V3 & #Mt◯3@V3 & omot↦3 & CASE)".
    iDestruct "Pures" as %(Eqgent3 & eVt3EV & LeV2V3).

    (* Close the view_inv immediately *)
    iDestruct "IγitClose" as "[IγitClose _]".
    iMod ("IγitClose" with "Accγit' [omot↦3]") as "_".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[omot↦3] ⊒V3").
      have ? : (Vbt3 ⊔ V2') ⊔ V3 ⊑ V3 ⊔ Vbt3 by solve_lat.
      iFrame "omot↦3". }
    iModIntro.

    iAssert (AllTailMsg γg γt γcl (omo_write_op omot3'))%I with "[-]" as "#AllTailMsg3'".
    { iDestruct "CASE" as "[(Pures & _) | [Pures sVw3]]".
      - (* CAS failed, nothing to update *)
        iDestruct "Pures" as %(-> & NEq & -> & Homot3' & eVtn3EV & eVtn3SYNC).
        subst omot3'. rewrite omo_insert_r_write_op. done.
      - (* CAS success *)
        iDestruct "Pures" as %(-> & -> & ->).
        iDestruct "sVw3" as (Vw3 (Eqmot3' & Homot3' & eVtn3EV & eVtn3SYNC & LeVt3Vw3 &
          NEqVt3Vw3 & NLeV3Vt3 & NEqV2'V3 & LeV3Vw3)) "_".

        iAssert (⌜ gent1 = length omot3 - 1 ⌝)%I with "[-]" as %->.
        { iDestruct (big_sepL_lookup with "AllTailMsg3") as "H"; [exact Eqgent3|].
          iDestruct "H" as (? ninfo3 ??) "(EINFO & _ & IDX & [%EV _])".
          iDestruct (OmoEinfo_agree with "et3✓eVt3 EINFO") as %<-. iClear "EINFO".
          rewrite eVt3EV in EV. inversion EV. subst V. clear EV.

          iDestruct (CL_idx_agree with "CL●3 CL@gent1 IDX") as %?; [done..|].
          iPureIntro. done. }

        rewrite Nat.sub_add; [|lia].
        subst omot3'. rewrite omo_append_w_write_op /AllTailMsg big_sepL_snoc.
        iFrame "AllTailMsg3". iExists eVtn3,ninfo2,Vw3,eVenq2. rewrite -omo_write_op_length.
        iFrame "etn3✓eVtn3 ninfo2✓eVenq2 CL@Sgent1". iPureIntro. rewrite eVtn3EV.
        split_and!; try done; solve_lat. }

    iMod ("Hclose" with "[-AU n† n↦ n_1↦ Hms]") as "_".
    { repeat iExists _. iFrame "QInfo AllTailMsg3'". iFrame.
      iFrame "AllPrevLinks3 AllHeadMsg3 HeadLastMsg3 EnqSeen3 AllEvents3 HeadSeenTail3".
      iSplitL; [iExists _; iFrame|]. iPureIntro. done. }
    iModIntro. wp_let. wp_let. wp_op. wp_if. iApply ("IH" with "AU n† n↦ n_1↦ Hms"). }

  (* Read [None] from next field. Proceed *)
  iPoseProof "Fieldl1" as (eVl0) "(#e0✓eVl0 & %eVl0EV & CASE)".
  iAssert (⌜ el2 = 0 ⌝)%I with "[-]" as %->.
  { iDestruct "CASE" as "[%Homol1|(%&%&%&%&%& [%Homol1 _] & _)]";
    rewrite Homol1 in Eqgenl2; by inversion Eqgenl2. }
  iDestruct (OmoEinfo_agree with "el2✓eVl2 e0✓eVl0") as %<-.
  rewrite eVl2EV in eVl0EV. simpl in eVl0EV. subst vl2.
  iClear "CASE".

  iDestruct (NodeResource_dup with "RESninfo1") as "[RESninfo1 RESninfo1']".
  iDestruct ("Close" with "[Ml1● Hgent1 RESninfo1]") as "AllNodes2".
  { repeat iExists _. iFrame "ninfo1✓eVenq1 Ml1● RESninfo1".
    rewrite omo_insert_r_write_op. iFrame "Fieldl1". iFrame. }
  rewrite -big_sepL_later.

  iMod ("Hclose" with "[-AU n† n↦ n_1↦ Hms RESninfo1']") as "_".
  { repeat iExists _. iFrame "QInfo". iFrame.
    iFrame "AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2 EnqSeen2".
    iFrame "AllEvents2 HeadSeenTail2". iPureIntro. done. }
  iClear "IH". iModIntro. wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (casʳᵉˡ(_, _, _))%E.

  (* Inv access 3 *)
  iInv "QInv" as (E3) "H" "Hclose".
  iDestruct "H" as (?? γs3 ???????) "(%Eh3 & %Et3 & %omo3 & %omoh3 & %omot3 & %stlist3 & %moh3 &
    %mot3 & %CL3 & %Mono3 & >QInfo' & >M●3 & >Mh●3 & >Mt●3 & >CL●3 & >Accγih & >Accγit & AllNodes3 &
    >#AllPrevLinks3 & >#AllHeadMsg3 & >#HeadLastMsg3 & >#AllTailMsg3 & >MONO3 & >#EnqSeen3 & >#AllEvents3 &
    >#HeadSeenTail3 & >%NDCL3)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@gent1") as %HCL3gent1.
  iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[Inner Close]"; [exact HCL3gent1|].
  iDestruct "Inner" as (eVenq1' El1' omol1' mol1') "(>Ml1● & >#ninfo1✓eVenq1' & RESninfo1 & >#Fieldl1' & Hgent1)".
  iDestruct (OmoEinfo_agree with "ninfo1✓eVenq1 ninfo1✓eVenq1'") as %<-.
  iClear "ninfo1✓eVenq1'".

  iAssert (⌜ if decide (gent1 = (length CL3 - 1)%nat) then length (omo_write_op omol1') = 1
              else length (omo_write_op omol1') = 2 ⌝)%I with "[-]" as %Hgent1.
  { iDestruct "Fieldl1'" as (eVl0) "(#e0✓eVl0' & %eVl0EV & CASE)".
    destruct (decide (gent1 = (length CL3 - 1)%nat)) as [->|NEQ].
    - iDestruct "CASE" as "[%Homol1'|(%&%&%&%&%& _ & CL@next & _)]"; [by rewrite Homol1'|].
      rewrite (Nat.sub_add 1 (length CL3)); [|by destruct CL3; simpl; try lia].
      iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@next") as %HCL3Lookup%lookup_lt_Some. lia.
    - have [ninfo Hninfo] : is_Some (CL3 !! (S gent1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HCL3gent1. lia. }
      iDestruct (big_sepL_lookup with "AllPrevLinks3") as "PrevLinkInfo"; [exact Hninfo|].
      iDestruct "PrevLinkInfo" as (??) "(CL@gent1' & _ & OMOl'◯ & %LEN)".
      iDestruct (mono_list_idx_agree with "CL@gent1 CL@gent1'") as %<-. iClear "CL@gent1'".
      iDestruct "CASE" as "[%Homol1'|(%&%&%&%&%& [%Homol1' _] & CL@next & _)]"; [|by rewrite Homol1'].
      iDestruct (OmoAuth_OmoSnapOmo with "Ml1● OMOl'◯") as %[_ LEwr%prefix_length].
      rewrite Homol1' -omo_write_op_length LEN /= in LEwr. lia. }

  iMod (append_only_loc_cas_only_from_na_rel _ _ ((n >> 1) ↦ #v) with "n_1↦ n↦") as (γln γsn V2' eVn0)
    "(#⊒V2' & Mn● & [#Mn◯ n_1↦] & omon↦ & WCOMMITn & #en0✓eVn0 & [%eVn0EV _])"; [done|].
  iDestruct (view_at_intro_incl with "omon↦ ⊒V2'") as (V2'') "(#⊒V2'' & %LeV2'V2'' & omon↦)".

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "RESninfo1'" as "(_ & _ & [%q3 Accninfo1_l] & _)".
  iDestruct (view_at_mono_2 _ V1 with "Accninfo1_l") as "Accninfo1_l"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 Accninfo1_l") as "Accninfo1_l".

  iMod (view_inv_acc_base' with "[$Ininfo1_l $Accninfo1_l]") as "[Accninfo1_l H]".
  { have ? : (Z.of_nat gent1 ≠ -1)%Z by lia. solve_ndisj. }
  iDestruct "H" as (Vbl3) "[omol1↦ Ininfo1_l_close]".
  iDestruct (view_join_elim' with "omol1↦ ⊒V2''") as (V2''') "(#⊒V2''' & %LeV2''V2''' & omol1↦)".
  rewrite view_at_later. iDestruct "omol1↦" as ">omol1↦".

  set V2'''' := V2 ⊔ V2'''.
  iCombine "⊒V2 ⊒V2'''" as "⊒V2''''".
  rewrite monPred_in_view_op. replace (V2 ⊔ V2''') with V2'''' by done.
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ ∅ _ _ _ (LitInt 0%Z) n _ ∅
    with "[$Ml1● $Ml1◯ $omol1↦ $⊒V2'''']"); try done; [solve_ndisj|].

  iIntros (b3 el3 genl3 vl3 Vl3 V3 mol3 omol3 eVl3 eVln3)
    "(Pures & #MAXgen_el3 & #el3✓eVl3 & #eln3✓eVln3 & Ml1● & #⊒V3 & #Ml1◯3@V3 & omol1↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV2''''V3).

  (* Close the view_inv *)
  iDestruct "Ininfo1_l_close" as "[H _]".
  iMod ("H" with "Accninfo1_l [omol1↦]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol1↦] ⊒V3").
    have ? : (Vbl3 ⊔ V2''') ⊔ V3 ⊑ V3 ⊔ Vbl3 by solve_lat.
    iFrame "omol1↦". }
  iModIntro.

  have LeV1V3 : V1 ⊑ V3 by solve_lat.
  have LeV0'V1 : V0' ⊑ V1 by solve_lat.
  have LeV0'V3 : V0' ⊑ V3 by solve_lat.
  iDestruct (view_at_mono_2 _ V3 with "M◯@V0'") as "#M◯@V3"; [done|].
  iDestruct (view_at_mono_2 _ V3 with "Mh◯@V0'") as "#Mh◯@V3"; [done|].
  iDestruct (view_at_mono_2 _ V3 with "Mt◯1'@V1") as "#Mt◯1'@V3"; [done|].

  iDestruct "CASE" as "[[Pures _] | [Pures sVw3]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEq & -> & Homol3 & eVln3EV & eVln3SYNC).
    iDestruct ("Close" with "[Ml1● RESninfo1 Hgent1]") as "AllNodes3".
    { repeat iExists _. iFrame "Ml1● ninfo1✓eVenq1 RESninfo1".
      subst omol3. rewrite omo_insert_r_write_op. iFrame "Fieldl1' Hgent1". }

    iMod ("Hclose" with "[-AU n† omon↦ Mn● WCOMMITn n_1↦ Hms]") as "_".
    { repeat iExists _. iFrame "QInfo AllTailMsg3 AllPrevLinks3 EnqSeen3". iFrame.
      iFrame "AllHeadMsg3 HeadLastMsg3 AllEvents3 HeadSeenTail3". iPureIntro. done. }

    iMod "AU" as (γs3' E3' omo3' stlist3') "[>M●3 [_ Commit]]".

    iMod ("Commit" $! false V3 E3' _ _ M with "[M●3]") as "HΦ".
    { iFrame "⊒V3 M●3". iSplit; [|done]. repeat iExists _. rewrite !shift_0.
      iFrame "QInfo QInv ⊒Vb@V0' Iγih@V0' Iγit@V0' M◯@V0' Mh◯@V0' Mt◯1'@V3 CL◯0 M_CL0".
      iPureIntro. done. }

    iModIntro. wp_if. iApply wp_hist_inv; [done|]. iIntros "HINV".
    iDestruct (view_at_elim with "⊒V2'' omon↦") as "omon↦".
    iMod (append_only_loc_to_na with "HINV Mn● omon↦") as (???) "[n↦ _]"; [solve_ndisj|].
    iDestruct (view_at_elim with "⊒V2' n_1↦") as "n_1↦".
    wp_apply (wp_delete _ tid 2 _ [ v0; #v] with "[$n† n↦ n_1↦]"); [done|done|..].
    { rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  (* CAS success, commit [Enq] *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw3" as (Vw3 (Eqmol3 & Homol3 & eVln3EV & eVln3SYNC & LeVl3Vw3 & NEqVl3Vw3 &
    NLeV3Vl3 & NEqV2'''V3 & LeV3Vw3)) "(_ & _ & WCOMMIT)".

  iPoseProof "Fieldl1'" as (eVl0) "(#e0✓eVl0' & %eVl0EV & CASE)".
  iDestruct (OmoEinfo_agree with "e0✓eVl0 e0✓eVl0'") as %<-. iClear "e0✓eVl0'".
  iDestruct "CASE" as "[%Homol1'|(%&%&%&%&%& (%Homol1' & _ & %eVlEV & _) & _ & el✓eVl & _)]"; last first.
  { rewrite omo_write_op_length !Homol1' /= in Eqgenl3. inversion Eqgenl3. subst el.
    iDestruct (OmoEinfo_agree with "el3✓eVl3 el✓eVl") as %<-.
    rewrite eVl3EV in eVlEV. inversion eVlEV. }

  destruct (decide (gent1 = (length CL3 - 1)%nat)) as [->|NEQ]; [|rewrite Homol1' /= in Hgent1; lia].
  iDestruct (big_sepL_lookup with "EnqSeen3") as "Info"; [exact HCL3gent1|].
  iDestruct "Info" as (CLp eVenq1' Mp) "(CLp◯ & %LENeq & ninfo1✓eVenq1' & _ & Mp◯@SYNC & Mp_CLp)".
  iDestruct (OmoEinfo_agree with "ninfo1✓eVenq1 ninfo1✓eVenq1'") as %<-. iClear "ninfo1✓eVenq1'". simpl.
  iDestruct (view_at_mono_2 _ V3 with "Mp◯@SYNC") as "#Mp◯@V3".
  { clear -LeSYNCVtl LeV0''Vt1V1 LeV1V1' LeV1'Vl2V2 LeV2''''V3. solve_lat. }

  iDestruct (OmoEview_union_obj with "M◯@V3 Mp◯@V3") as "M◯'@V3".
  iDestruct (eView_Enq_exact_union with "M_CL0 Mp_CLp CL◯0 CLp◯") as (CLp') "(#Mp'_CLp' & #CLp◯' & %LENCLp')".
  iAssert (⌜ length CLp' = length CL3 ⌝)%I with "[-]" as %LENCLp''.
  { rewrite Nat.sub_add in LENeq; [|by destruct CL3; simpl; try lia]. rewrite LENeq in LENCLp'.
    iDestruct (mono_list_auth_lb_valid with "CL●3 CL◯0") as %[_ LECL3CL0%prefix_length].
    iPureIntro. lia. }

  have LeV0V3 : V0 ⊑ V3 by solve_lat.
  set enqId := length E3.
  set M' := {[enqId]} ∪ (M ∪ ({[ninfo1.(enq_eid)]} ∪ eVenq1.(eview) ∪ Mp)).
  set egV' := mkOmoEvent (Enq v) V3 M'.
  set E3' := E3 ++ [egV'].
  have SubE3E3' : E3 ⊑ E3' by apply prefix_app_r.

  iMod "AU" as (????) "[>M●3' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●3 M●3'") as %(<- & <- & <- & <-).
  iCombine "M●3 M●3'" as "M●3".

  iDestruct (OmoAuth_stlist_nonempty with "M●3") as %NEQstlist3.
  have [st Hst] : is_Some (last stlist3) by rewrite last_is_Some.
  iMod (OmoAuth_insert_last with "M●3 M◯'@V3 WCOMMIT []")
    as "(M●3 & #M◯''@V3 & #enqId↦eln3 & #enqId✓egV' & #enqId↪st & WCOMMIT)".
  { have ? : step enqId egV' st (st ++ [(enqId, v, egV'.(sync), egV'.(eview))]); [|by iPureIntro; split_and!].
    eapply queue_step_Enq; try done. subst egV' M'. set_solver-. }
  iMod (OmoHb_new_1 with "M●3 enqId✓egV' eln3✓eVln3") as "[M●3 #enqId⊒eln3]"; [rewrite eVln3SYNC;solve_lat|].
  iDestruct (OmoHbToken_finish with "M●3") as "[M●3 M●3']".
  iDestruct (OmoLe_get_append_w with "M●3 ninfo1✓eVenq1") as "#ninfo1≤enqId".

  iDestruct "HeadLastMsg3" as (eh deqid st' gen CLh eVh M'') "(#deqid↦eh & #deqid↪st' & #eh✓eVh &
    #CLh◯ & %LENCLh & #M''◯ & #M''_CLh & #MAXgen_deqid & (%LAST & %Hgen & %Hst'dropdrop) & BIG1)".
  iDestruct (mono_list_auth_lb_valid with "CL●3 CLh◯") as %[_ LECLhCL3%prefix_length].

  (* Allocate/update resources *)
  iAssert (|={_}=> @{V3} (∃ γiln,
    view_inv γiln
      (msqN N (Z.of_nat (length CL3)))
      (append_only_loc n γln ∅ cas_only) ∗
    view_tok γiln 1%Qp))%I with "[omon↦]" as ">(%γiln & #Iγiln@V3 & Accγiln)".
  { rewrite -view_at_fupd. iApply (view_at_mono with "omon↦"); [clear -LeV2''V2''' LeV2''''V3;solve_lat|].

    iIntros "omon↦".
    iMod (view_inv_alloc (msqN N (Z.of_nat (length CL3))) _) as (γiln) "Inv".
    iMod ("Inv" $! (append_only_loc n γln ∅ cas_only) with "[omon↦]")
      as "[#Inv Acc]"; [iFrame|].
    iModIntro. iExists _. iFrame "Inv Acc". }
  iDestruct (view_at_elim with "⊒V3 Iγiln@V3") as "Iγiln".

  iAssert (|={_}=> @{V3} (∃ γdn γidn,
    view_inv γidn
      (msqN N (Z.of_nat (length CL3)))
      ((n >> data) ro↦{γdn} #v) ∗
    view_tok γidn 1%Qp ∗
    (n >> data) ro⊒{γdn} #v))%I with "[n_1↦]" as ">(%γdn & %γidn & #Iγidn@V3 & Accγidn & #⊒Mγdn@V3)".
  { rewrite -view_at_fupd. iApply (view_at_mono with "n_1↦").
    { clear -LeV2'V2'' LeV2''V2''' LeV2''''V3. solve_lat. }

    iIntros "n_1↦".
    iMod (ROPtsTo_from_na with "n_1↦") as (γdn) "n_1↦".
    iDestruct (ROPtsTo_ROSeen with "n_1↦") as "#⊒Mγdn".
    iMod (view_inv_alloc (msqN N (Z.of_nat (length CL3))) _) as (γidn) "Inv".
    iMod ("Inv" $! ((n >> 1) ro↦{γdn} #v)%I with "[n_1↦]")
      as "[#Inv Acc]"; [iFrame|].
    iModIntro. iExists _,_. iFrame "Inv Acc ⊒Mγdn". }
  iDestruct (view_at_elim with "⊒V3 Iγidn@V3") as "Iγidn".

  set ninfo3 := mkNodeInfo enqId γln γsn γdn γiln γidn #v n V3.
  set CL3' := CL3 ++ [ninfo3].
  iMod (mono_list_auth_own_update with "CL●3") as "[CL●3 #CL◯3]".
  { have ? : CL3 ⊑ CL3' by apply prefix_app_r. done. }
  iDestruct (mono_list_idx_own_get with "CL◯3") as "CL@new"; [by apply lookup_app_1_eq|].

  iAssert (⌜ length El1' ≠ 0 ⌝)%I with "[-]" as %NEQlenEl1'.
  { destruct El1'; [|done]. iDestruct (OmoAuth_wf with "Ml1●") as %[OMO_GOOD _].
    have EQ1 : lookup_omo omol3 (wr_event 0) = Some 0 by rewrite lookup_omo_wr_event Homol3 omo_append_w_write_op Homol1'.
    have EQ2 : lookup_omo omol3 (wr_event 1) = Some 0 by rewrite lookup_omo_wr_event Homol3 omo_append_w_write_op Homol1'.
    eapply lookup_omo_inj in EQ2 as INJ; [|exact OMO_GOOD|exact EQ1]. inversion INJ. }
  iDestruct (OmoSnapOmo_get with "Ml1●") as "#OMOl3◯".
  iDestruct ("Close" with "[Ml1● Hgent1 RESninfo1]") as "AllNodes3".
  { repeat iExists _. iFrame "ninfo1✓eVenq1 RESninfo1". iFrame.
    iExists eVl2. iFrame "e0✓eVl0". iSplit; [by rewrite eVl2EV|]. iRight.
    iExists (length El1'),eVln3,ninfo3,egV',Vw3. subst omol3. rewrite omo_append_w_write_op.
    rewrite (Nat.sub_add 1 (length CL3)); [|by destruct CL3; simpl; try lia].
    iDestruct (view_at_mono_2 _ V3 with "Mn◯") as "Mn◯@V3".
    { clear -LeV2'V2'' LeV2''V2''' LeV2''''V3. solve_lat. }
    iFrame "#". iPureIntro. rewrite eVln3EV. split_and!; try done.
    rewrite Homol1'. clear. simplify_list_eq. done. }

  iAssert (AllNodes N γg γcl CL3')%I with "[Mn● AllNodes3 Accγiln Accγidn]" as "AllNodes3".
  { subst CL3'. rewrite /AllNodes big_sepL_snoc. iFrame "AllNodes3".
    repeat iExists _. iFrame "enqId✓egV' Mn●". iSplitL.
    { rewrite /NodeResource !shift_0.
      have ? : V2' ⊑ V3 by clear -LeV2'V2'' LeV2''V2''' LeV2''''V3; solve_lat.
      iFrame "Iγiln Iγidn ⊒Mγdn@V3 Mn◯". iSplitL "Accγiln"; iExists _; iFrame. }
    iSplitL; [|iPureIntro; exists v; split_and!; try done; lia].
    iExists eVn0. iFrame "en0✓eVn0". iSplit; [by rewrite eVn0EV|]. by iLeft. }

  iAssert (AllPrevLinks γg γcl CL3')%I with "[-]" as "#AllPrevLinks3'".
  { subst CL3'. rewrite /AllPrevLinks big_sepL_snoc. iFrame "AllPrevLinks3".
    replace (length CL3) with (S (length CL3 - 1)); last first.
    { destruct CL3; [done|]. rewrite cons_length /=. lia. }
    replace (S (length CL3 - 1) - 1) with (length CL3 - 1) by lia.
    repeat iExists _. iFrame "CL@gent1 ninfo1≤enqId OMOl3◯".
    iPureIntro. subst omol3. rewrite omo_append_w_length omo_write_op_length Hgent1. lia. }

  set omo3' := omo_append_w omo3 enqId [].
  iAssert (HeadLastMsg γg γh γs3 γcl (omo_write_op omo3') (omo_write_op omoh3) CL3')%I
    with "[BIG1 WCOMMITn]" as "HeadLastMsg3".
  { repeat iExists _. iFrame "deqid↦eh deqid↪st' eh✓eVh CLh◯ M''◯ M''_CLh MAXgen_deqid BIG1".
    iSplitR; [done|].
    have Hgen' : omo_write_op omo3' !! gen = Some deqid.
    { subst omo3'. rewrite omo_append_w_write_op. by apply lookup_app_l_Some. }
    iPureIntro. split_and!; try done. subst omo3' CL3'. rewrite omo_append_w_write_op.
    rewrite (drop_app_le (omo_write_op omo3)); [|by apply lookup_lt_Some in Hgen; lia].
    rewrite -fmap_drop. rewrite drop_app_le; [|lia].
    clear -Hst'dropdrop. simplify_list_eq. rewrite -Hst'dropdrop. simplify_list_eq. done. }

  iAssert (eView_Enq_exact γg M' CL3')%I with "[-]" as "#M'_CL3'".
  { iDestruct (mono_list_auth_lb_valid with "CL●3 CLp◯'") as %[_ SubCLp'CL3']. iSplit.
    - subst CL3'. iApply big_sepL_forall. iIntros "%i %ninfo %Hi".
      destruct (decide (i = length CL3)) as [->|NEQ].
      + rewrite lookup_app_1_eq in Hi. inversion Hi. subst M'. iPureIntro. set_solver-.
      + apply (prefix_lookup_inv CLp') in Hi; [..|done]; last first.
        { rewrite lookup_lt_is_Some LENCLp''. apply lookup_lt_Some in Hi. rewrite app_length /= in Hi. lia. }
        iDestruct "Mp'_CLp'" as "[Mp'_CLp' _]". iDestruct (big_sepL_lookup with "Mp'_CLp'") as %INCL; [exact Hi|].
        iPureIntro. subst M'. clear -INCL. set_solver.
    - iApply big_sepS_intro. iIntros "%e %eIncl". subst M'.
      destruct (decide (e = enqId)) as [->|NEQ].
      + iModIntro. iExists egV'. iFrame "enqId✓egV'".
        subst egV' CL3'. simpl. iPureIntro. rewrite !fmap_app /=. set_solver-.
      + have INCL : e ∈ (M ∪ {[ninfo1.(enq_eid)]} ∪ eVenq1.(eview) ∪ Mp) by clear -eIncl NEQ; set_solver.
        iDestruct "Mp'_CLp'" as "[_ Mp'_CLp']".
        iDestruct (big_sepS_elem_of _ _ e with "Mp'_CLp'") as (eV) "[e✓eV HeV]"; [clear -INCL; set_solver|].
        iModIntro. iExists eV. iFrame "e✓eV". destruct (eV.(type)); try done;
        iDestruct "HeV" as %HeV; iPureIntro; eapply elem_of_prefix; try done; apply fmap_prefix; done. }

  replace ({[length E3]} ∪ (M ∪ ({[ninfo1.(enq_eid)]} ∪ eVenq1.(eview) ∪ Mp))) with M' by set_solver-.
  iAssert (OmoUB γg M' enqId)%I with "[-]" as "#MAXgen_enqId".
  { rewrite /OmoUB (big_sepS_forall _ M'). iIntros "%e %eIncl".
    iDestruct (OmoAuth_OmoEview_obj with "M●3 M◯''@V3") as %MIncl.
    specialize (MIncl _ eIncl).
    iDestruct (OmoEinfo_get' with "M●3") as (eV) "#e✓eV"; [exact MIncl|].
    iDestruct (OmoLe_get_append_w with "M●3 e✓eV") as "#e≤enqId". done. }

  iDestruct (OmoUB_singleton with "enqId✓egV'") as "MAXenqId".
  iDestruct (big_sepS_subseteq _ _ M with "MAXenqId") as "MAXenqId'"; [set_solver-|].
  iMod ("Commit" $! true V3 E3' _ _ M' with "[M●3' WCOMMIT]") as "HΦ".
  { iFrame "⊒V3 M●3' WCOMMIT MAXenqId'". iSplit.
    - repeat iExists _. iFrame "QInfo QInv M◯''@V3 Mh◯@V3 Mt◯1'@V3 CL◯3 M'_CL3'".
      rewrite !shift_0. iFrame "⊒Vb@V0' Iγih@V0' Iγit@V0'". iPureIntro.
      unfold not. intros H. apply (f_equal length) in H. subst CL3'. rewrite app_length /= in H. lia.
    - iPureIntro. split_and!; try done; [|set_solver-]. by eexists. }

  (* Prove that `n` is fresh. Thus we can derive `NoDup (node_loc <$> CL3')` *)
  destruct (decide (n ∈ node_loc <$> CL3))%I as [nINCL3|nNINCL3].
  { rewrite elem_of_list_lookup in nINCL3. destruct nINCL3 as [i Hi].
    apply lookup_lt_Some in Hi as LTi. rewrite fmap_length in LTi.

    have [ninfo Hi'] : is_Some (CL3 !! i) by rewrite lookup_lt_is_Some.
    rewrite list_lookup_fmap Hi' in Hi. inversion Hi. subst n. clear Hi. rename Hi' into Hi.

    iDestruct (big_sepL_snoc with "AllNodes3") as "[AllNodes3 H]".
    iAssert (NodeResource N (length CL3) ninfo3)%I with "[H]" as "RESninfo3".
    { iDestruct "H" as (????) "(_ & _ & H & _)". iFrame "H". }
    iAssert (NodeResource N i ninfo)%I with "[AllNodes3]" as "RESninfo".
    { iDestruct (big_sepL_lookup with "AllNodes3") as "H"; [exact Hi|].
      iDestruct "H" as (????) "(_ & _ & H & _)". iFrame "H". }

    iDestruct "RESninfo3" as "(_ & _ & [% Tok1] & _)".
    iDestruct "RESninfo" as "(#Inv & _ & [% Tok2] & _)".

    iAssert (|={_}=> @{ninfo3.(base_view) ⊔ ninfo.(base_view)} False)%I
      with "[-]" as ">%H"; [|exfalso; done].

    iDestruct (view_at_mono_2 _ (ninfo3.(base_view) ⊔ ninfo.(base_view)) with "Tok1")
      as "Tok1"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (ninfo3.(base_view) ⊔ ninfo.(base_view)) with "Tok2")
      as "Tok2"; [solve_lat|].
    iCombine "Iγiln Inv" as "RES".
    iDestruct (view_at_objective_iff _ (ninfo3.(base_view) ⊔ ninfo.(base_view)) with "RES") as "RES'".
    iCombine "RES' Tok1 Tok2" as "RES''".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES''"); [done|].

    iIntros "([#Inv1 #Inv2] & Tok1 & Tok2)".

    iMod (view_inv_acc_base' with "[$Inv1 $Tok1]") as "[Tok1 H]".
    { have ? : (Z.of_nat (length CL3) ≠ -1)%Z by lia. solve_ndisj. }
    iDestruct "H" as (V) "[pts1 _]".
    iDestruct (view_at_intro emp%I with "[]") as (V') "[#⊒V' _]"; [done|].
    iDestruct (view_join_elim' with "pts1 ⊒V'") as (V'') "(_ & _ & pts1)".

    iMod (view_inv_acc_base' with "[$Inv2 $Tok2]") as "[Tok2 H]".
    { have ? : (Z.of_nat i ≠ -1)%Z by lia.
      have ? : (Z.of_nat i ≠ Z.of_nat (length CL3)) by lia. solve_ndisj. }
    iDestruct "H" as (?) "[pts2 _]".
    iDestruct (view_join_elim' with "pts2 ⊒V'") as (V''') "(_ & _ & pts2)".

    rewrite shift_0 !view_at_later.
    iDestruct "pts1" as ">pts1". iDestruct "pts2" as ">pts2". iModIntro.
    iDestruct (append_only_loc_exclusive_obj with "pts1 pts2") as %?. done. }

  have NDCL3' : NoDup (node_loc <$> CL3').
  { subst ninfo3. rewrite fmap_app /=. apply NoDup_app. split; [done|].
    split; [|apply NoDup_singleton].
    intros n' n'IN. unfold not. intros Hn'.
    rewrite elem_of_list_singleton in Hn'. subst n'.
    by apply nNINCL3. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "QInfo M●3 AllPrevLinks3' AllTailMsg3". iFrame.
    iFrame "AllHeadMsg3 HeadSeenTail3". iNext. iSplitL; last iSplitL; [..|iPureIntro; done].
    - subst CL3'. iApply big_sepL_snoc. iFrame "EnqSeen3".
      iExists (CL3 ++ [ninfo3]),egV',M'. simpl.
      replace ({[enqId]} ∪ M' ∪ M') with M' by set_solver-.
      iFrame "CL◯3 enqId✓egV' MAXgen_enqId M◯''@V3 M'_CL3'".
      iPureIntro. rewrite app_length /=. done.
    - iApply big_sepL_snoc. iFrame "AllEvents3". }

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casʳᵉˡ(_, _, _))%E.

  (* Inv access 4 *)
  iInv "QInv" as (E4) "H" "Hclose".
  iDestruct "H" as (?? γs4 ???????) "(%Eh4 & %Et4 & %omo4 & %omoh4 & %omot4 & %stlist4 & %moh4 &
    %mot4 & %CL4 & %Mono4 & >QInfo' & >M●4 & >Mh●4 & >Mt●4 & >CL●4 & >Accγih & >Accγit & AllNodes4 &
    >#AllPrevLinks4 & >#AllHeadMsg4 & >#HeadLastMsg4 & >#AllTailMsg4 & >MONO4 & >#EnqSeen4 & >#AllEvents4 &
    >#HeadSeenTail4 & >%NDCL4)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 OMOt1◯") as %[_ LEomot1wr].
  iDestruct (OmoAuth_omo_nonempty with "Mt●4") as %Nomot4.
  have NZomot4 : length omot4 ≠ 0 by destruct omot4; try done; simpl; lia.

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "Accγit" as (qit4) "[Accγit Accγit']".
  iDestruct (view_at_elim with "⊒Vb Accγit'") as "Accγit'".
  iMod (view_inv_acc_base' with "[$Iγit $Accγit']") as "[Accγit' H]"; [solve_ndisj|].
  iDestruct "H" as (Vbt4) "[omot↦4 IγitClose]".
  iDestruct (view_join_elim' with "omot↦4 ⊒V3") as (V3') "(#⊒V3' & %LeV3V3' & omot↦4)".
  rewrite view_at_later. iDestruct "omot↦4" as ">omot↦4".

  wp_apply (append_only_loc_cas_only_cas_live_loc _ _ _ _ _ _ _ ∅ _ _ _ ninfo1.(node_loc) n _ ∅
    with "[$Mt●4 $Mt◯ $omot↦4 $⊒V3']"); try done; [solve_ndisj|..].

  iIntros (b4 et4 gent4 vt4 Vt4 V4 mot4' omot4' eVt4 eVtn4)
    "(Pures & #MAXgen_et4 & #et4✓eVt4 & #etn4✓eVtn4 & Mt●4 & #⊒V4 & #Mt◯4@V4 & omot↦4 & CASE)".
  iDestruct "Pures" as %(Eqgent4 & eVt4EV & LeV3'V4).

  (* Close the view_inv *)
  iDestruct "IγitClose" as "[H _]".
  iMod ("H" with "Accγit' [omot↦4]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦4] ⊒V4").
    have ? : (Vbt4 ⊔ V3') ⊔ V4 ⊑ V4 ⊔ Vbt4 by solve_lat.
    iFrame "omot↦4". }
  iModIntro.

  iAssert (AllTailMsg γg γt γcl (omo_write_op omot4'))%I with "[-]" as "#AllTailMsg4'".
  { iDestruct "CASE" as "[(Pures & _) | [Pures sVw3]]".
    - (* CAS failed, nothing to update *)
      iDestruct "Pures" as %(-> & NEq & -> & Homot4' & eVtn4EV & eVtn4SYNC).
      subst omot4'. rewrite omo_insert_r_write_op. done.
    - (* CAS success *)
      iDestruct "Pures" as %(-> & -> & ->).
      iDestruct "sVw3" as (Vw4 (Eqmot4' & Homot4' & eVtn4EV & eVtn4SYNC & LeVt4Vw4 &
        NEqVt4Vw4 & NLeV4Vt4 & NEqV3V4 & LEV4Vw4)) "_".
      subst omot4'. rewrite omo_append_w_write_op.
      iApply big_sepL_snoc. iFrame "AllTailMsg4".
      rewrite -!omo_write_op_length.

      iAssert (⌜ length omot4 = length CL3 ⌝)%I with "[-]" as %EQlen.
      { iDestruct (big_sepL_lookup with "AllTailMsg4") as "H"; [exact Eqgent4|].
        iDestruct "H" as (? ninfo4 ??) "(EINFO & _ & IDX & [%EV _])".
        iDestruct (OmoEinfo_agree with "et4✓eVt4 EINFO") as %<-. iClear "EINFO".
        rewrite eVt4EV in EV. inversion EV. subst V. clear EV.

        iDestruct (CL_idx_agree with "CL●4 CL@gent1 IDX") as %?; [done..|].
        iPureIntro. lia. }
      rewrite EQlen.

      iExists _,ninfo3,_,_. iFrame "etn4✓eVtn4 enqId✓egV' CL@new".
      iPureIntro. rewrite eVtn4EV. split_and!; try done; solve_lat. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "QInfo AllTailMsg4'". iFrame.
    iFrame "AllPrevLinks4 AllHeadMsg4 HeadLastMsg4 EnqSeen4".
    iFrame "AllEvents4 HeadSeenTail4". iSplitL; [|iPureIntro; done].
    iExists _. iFrame. }
  iModIntro. wp_pures. by iApply "HΦ".
Qed.

Lemma enqueue_spec :
  enqueue_spec' enqueue QueueLocal QueueInv.
Proof.
  intros N DISJ q tid γg M0 V0 z LTz. iIntros "#⊒V0 #M◯0" (Φ) "AU".
  iLöb as "IH". wp_lam.
  awp_apply (try_enq_spec with "⊒V0 M◯0"); [eauto..|].
  iApply (aacc_aupd with "AU"); [done|].
  iIntros (γs E omo stlist) "QInv".
  iAaccIntro with "QInv"; [eauto with iFrame|].
  iIntros (b V1 E' omo' stlist' M1) "(⊒V1 & QInv & ⊒M1@V1 & CASE) !>".

  destruct b.
  - iRight. iDestruct "CASE" as "((%HE' & %Homo' & [%st %Hst] & %LeV0V1 & %SubM0M1) & WCOMMIT & MAX)".
    iExists V1,st,M1. subst E' omo' stlist'. iFrame. iSplit; [done|]. iIntros "HΦ !> _". wp_pures. by iApply "HΦ".
  - iLeft. iDestruct "CASE" as %(-> & -> & -> & ->). iFrame. iIntros "AU !> _". wp_if. by iApply ("IH" with "AU").
Qed.

Lemma try_deq_move_tail_spec :
  ∀ (N : namespace) (DISJ : N ## histN) (tid : thread_id) (q : loc)
  γg γh γt γsh γst γih γit γcl γm Vb V0 genh ninfoh ninfosh omoh eh eVh eVenqsh,
    omo_write_op omoh !! genh = Some eh →
    Vb ⊑ V0 →
    ninfosh.(base_view) ⊑ V0 →
    (loc_event_msg eVh.(type)).2 ⊑ V0 →
    eVenqsh.(sync) ⊑ V0 →
    ⊒V0 -∗
    QueueBaseInfo γg γh γt γsh γst γih γit γcl γm Vb -∗
    InternInv N γg -∗
    view_inv γit (msqN N 0) (append_only_loc (q >> 1) γt ∅ cas_only) -∗
    ⎡mono_list_idx_own γcl genh ninfoh⎤ -∗
    ⎡mono_list_idx_own γcl (genh + 1)%nat ninfosh⎤ -∗
    OmoSnapOmo γh γsh omoh -∗
    OmoEinfo γh eh eVh -∗
    OmoEinfo γg ninfosh.(enq_eid) eVenqsh -∗
    {{{ True }}}
      try_deq_move_tail [ #q; #(ninfoh.(node_loc)); #(ninfosh.(node_loc))] @ tid; ⊤
    {{{ omot et, RET #☠;
        OmoSnapOmo γt γst omot ∗ OmoEview γt {[et]} ∗
        ⌜ ∃ eidxt, lookup_omo omot eidxt = Some et ∧ genh < gen_of eidxt ⌝ }}}.
Proof.
  intros. rename H into Hgenh. rename H0 into LeVbV0.
  rename H1 into LeninfoshV0. rename H2 into LeeVhV0. rename H3 into LeeVenqshV0.
  iIntros "#⊒V0 #QInfo #QInv #Iγit #IDXgenh #IDXSgenh #omoh◯ #eh✓eVh #ninfosh✓eVenqsh".
  iIntros (Φ) "!> _ HΦ".

  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (!ʳˡˣ _)%E.

  (* Inv access 1 *)
  iInv "QInv" as (E1) "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%Eh1 & %Et1 & %omo1 & %omoh1 & %omot1 & %stlist1 & %moh1 &
    %mot1 & %CL1 & %Mono1 & >QInfo' & >M●1 & >Mh●1 & >Mt●1 & >CL●1 & >Accγih & >Accγit & AllNodes1 &
    >#AllPrevLinks1 & >#AllHeadMsg1 & >#HeadLastMsg1 & >#AllTailMsg1 & >MONO1 & >#EnqSeen1 & >#AllEvents1 &
    >#HeadSeenTail1 & >%NDCL1)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "Accγit" as (qit1) "[Accγit Accγit']".
  iDestruct (view_at_mono_2 _ V0 with "Accγit'") as "Accγit'"; [done|].
  iDestruct (view_at_elim with "⊒V0 Accγit'") as "Accγit'".
  iMod (view_inv_acc_base' with "[$Iγit $Accγit']") as "[Accγit' H]"; [solve_ndisj|].
  iDestruct "H" as (Vbt1) "[omot↦1 IγitClose]".
  iDestruct (view_join_elim' with "omot↦1 ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & omot↦1)".
  rewrite view_at_later. iDestruct "omot↦1" as ">omot↦1".

  (* Get observation on the tail pointer *)
  iDestruct (OmoAuth_OmoSnapOmo with "Mh●1 omoh◯") as %PREomoh.
  rewrite -lookup_omo_wr_event in Hgenh.
  eapply lookup_omo_mono in Hgenh as Hgenh'; [|done].
  rewrite !lookup_omo_wr_event in Hgenh Hgenh'.
  iDestruct (big_sepL_lookup with "HeadSeenTail1") as "H"; [exact Hgenh'|].
  iDestruct "H" as (?? omot0 eidxt0 et0) "(EINFO & omot0◯ & ⊒et0@eVh &
    (%EV & %Het0 & %LEgenhgent0))".
  iDestruct (OmoEinfo_agree with "eh✓eVh EINFO") as %<-. iClear "EINFO". subst V.
  iDestruct (view_at_mono_2 _ V0 with "⊒et0@eVh") as "⊒et0@V0"; [done|].
  iDestruct (view_at_elim with "⊒V0 ⊒et0@V0") as "⊒et0".
  iDestruct (OmoAuth_OmoSnapOmo with "Mt●1 omot0◯") as %PREomot0.
  iDestruct (OmoSnapOmo_get with "Mt●1") as "#omot1◯".

  wp_apply (append_only_loc_relaxed_read with "[$Mt●1 $⊒et0 $omot↦1 $⊒V0']"); [solve_ndisj|].
  iIntros (et1 gent1 vt1 Vt1 V1 eVt1 eVtn1)
    "(Pures & Mt●1 & _ & #MAXgen_et1 & #et1✓eVt1 & #etn1✓eVtn1 & #et1=etn1 & #⊒V1 & _ & #Mt◯1@V1 & omot↦1)".
  iDestruct "Pures" as %(Eqgent1 & eVt1EV & LeV0'V1 & eVtn1EV & eVtn1SYNC).

  (* Close the view_inv immediately *)
  iDestruct "IγitClose" as "[IγitClose _]".
  iMod ("IγitClose" with "Accγit' [omot↦1]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦1] ⊒V1").
    have ? : (Vbt1 ⊔ V0') ⊔ V1 ⊑ V1 ⊔ Vbt1 by solve_lat.
    iFrame "omot↦1". }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllTailMsg1") as "H"; [exact Eqgent1|].
  iDestruct "H" as (? ninfo1 ? eVenq1) "(EINFO & ninfo1✓eVenq1 & IDXgent1 &
    (%EV & %LeeVenq1Vt1 & %Leninfo1Vt1))".
  iDestruct (OmoEinfo_agree with "et1✓eVt1 EINFO") as %<-. iClear "EINFO".
  rewrite eVt1EV in EV. inversion EV. subst vt1 V. clear EV.

  iDestruct (OmoSnapOmo_get with "Mt●1") as "#omot1'◯".
  iAssert (⌜ genh ≤ gent1 ⌝)%I with "[-]" as %LEgenhgent1.
  { iDestruct (big_sepS_elem_of _ _ et0 with "MAXgen_et1") as "LE"; [set_solver-|].
    eapply lookup_omo_mono in Het0 as Het0'; [|done].

    iDestruct (OmoAuth_OmoSnapOmo with "Mt●1 omot1◯") as %PREomot1.
    eapply lookup_omo_mono in Het0' as Het0''; [|done].
    rewrite -lookup_omo_wr_event in Eqgent1.
    eapply lookup_omo_mono in Eqgent1 as Eqgent1'; [|done].

    iDestruct (OmoLe_Le with "Mt●1 LE") as %LE; [done..|].
    simpl in LE. iPureIntro. lia. }

  destruct (decide (gent1 = genh)) as [->|NEQgent1genh]; last first.
  { (* We read sufficiently new value from the tail. No need to perform CAS *)
    iAssert (⌜ ninfo1.(node_loc) ≠ ninfoh.(node_loc) ⌝)%I with "[-]" as %NEQninfo1ninfoh.
    { iIntros (EQ). by iDestruct (CL_idx_agree with "CL●1 IDXgenh IDXgent1") as %?. }

    (* Close the invariant *)
    iMod ("Hclose" with "[M●1 Mh●1 CL●1 Accγih Accγit AllNodes1 MONO1 Mt●1]") as "_".
    { repeat iExists _. iFrame "QInfo". iFrame. rewrite omo_insert_r_write_op.
      iFrame "AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1 EnqSeen1 AllEvents1 HeadSeenTail1".
      iSplitL; [iExists _;iFrame|]. iPureIntro. done. }

    iModIntro. wp_pures. rewrite bool_decide_false; last first.
    { unfold not. intros H. inversion H. done. }

    wp_pures. iApply ("HΦ" $! (omo_insert_r omot1 gent1 (length Et1)) (length Et1)).
    iFrame "omot1'◯". iSplit.
    - iDestruct (view_at_elim with "⊒V1 Mt◯1@V1") as "Mt◯1".
      iApply (OmoEview_mono with "Mt◯1"); set_solver-.
    - iPureIntro.
      have [es Hes] : is_Some (omo_read_op omot1 !! gent1).
      { rewrite lookup_lt_is_Some -omo_read_op_length.
        apply lookup_lt_Some in Eqgent1 as LT.
        rewrite -omo_write_op_length in LT. done. }

      exists (ro_event gent1 (length es)).
      rewrite lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter.
      rewrite Hes /= lookup_app_1_eq. split; [done|]. lia. }

  (* We got the same node. Now we should perform CAS to push tail pointer to back *)
  iDestruct (mono_list_idx_agree with "IDXgenh IDXgent1") as %<-. iClear "IDXgent1".

  (* Close the invariant *)
  iMod ("Hclose" with "[M●1 Mh●1 CL●1 Accγih Accγit AllNodes1 MONO1 Mt●1]") as "_".
  { repeat iExists _. iFrame "QInfo". iFrame. rewrite omo_insert_r_write_op.
    iFrame "AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1 EnqSeen1 AllEvents1 HeadSeenTail1".
    iSplitL; [iExists _;iFrame|]. iPureIntro. done. }

  iModIntro. wp_pures. rewrite bool_decide_true; [|done].
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casʳᵉˡ(_,_,_))%E.

  (* Inv access 2 *)
  iInv "QInv" as (E2) "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%Eh2 & %Et2 & %omo2 & %omoh2 & %omot2 & %stlist2 & %moh2 &
    %mot2 & %CL2 & %Mono2 & >QInfo' & >M●2 & >Mh●2 & >Mt●2 & >CL●2 & >Accγih & >Accγit & AllNodes2 &
    >#AllPrevLinks2 & >#AllHeadMsg2 & >#HeadLastMsg2 & >#AllTailMsg2 & >MONO2 & >#EnqSeen2 & >#AllEvents2 &
    >#HeadSeenTail2 & >%NDCL2)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoSnapOmo_get with "Mt●2") as "#omot2◯".
  iDestruct (OmoAuth_omo_nonempty with "Mt●2") as %Nomot2.
  have NZomot2 : length omot2 ≠ 0 by destruct omot2; try done; simpl; lia.

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "Accγit" as (qit2) "[Accγit Accγit']".
  iDestruct (view_at_mono_2 _ V0 with "Accγit'") as "Accγit'"; [done|].
  iDestruct (view_at_elim with "⊒V0 Accγit'") as "Accγit'".
  iMod (view_inv_acc_base' with "[$Iγit $Accγit']") as "[Accγit' H]"; [solve_ndisj|].
  iDestruct "H" as (Vbt2) "[omot↦2 IγitClose]".
  iDestruct (view_join_elim' with "omot↦2 ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & omot↦2)".
  rewrite view_at_later. iDestruct "omot↦2" as ">omot↦2".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Mt●2 $⊒et0 $omot↦2 $⊒V1']"); try done; [solve_ndisj|].
  iIntros (b2 et2 gent2 vt2 Vt2 V2 mot2' omot2' eVt2 eVtn2)
    "(Pures & #MAXgen_et2 & #et2✓eVt2 & #etn2✓eVtn2 & Mt●2 & #⊒V2 & #Mt◯2@V2 & omot↦2 & CASE)".
  iDestruct "Pures" as %(Eqgent2 & eVt2EV & LeV1'V2).

  (* Close the view_inv immediately *)
  iDestruct "IγitClose" as "[IγitClose _]".
  iMod ("IγitClose" with "Accγit' [omot↦2]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦2] ⊒V2").
    have ? : (Vbt2 ⊔ V1') ⊔ V2 ⊑ V2 ⊔ Vbt2 by solve_lat.
    iFrame "omot↦2". }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllTailMsg2") as "H"; [exact Eqgent2|].
  iDestruct "H" as (? ninfo2 ? eVenq2) "(EINFO & ninfo2✓eVenq2 & IDXgent2 &
    (%EV & %LeeVenq2Vt2 & %Leninfo2Vt2))".
  iDestruct (OmoEinfo_agree with "et2✓eVt2 EINFO") as %<-. iClear "EINFO".
  rewrite eVt2EV in EV. inversion EV. subst vt2 V. clear EV.

  iDestruct (OmoAuth_OmoSnapOmo with "Mt●2 omot0◯") as %PREomot0'.
  iDestruct (OmoAuth_OmoSnapOmo with "Mt●2 omot2◯") as %PREomot2.
  iDestruct (OmoSnapOmo_get with "Mt●2") as "#omot2◯'".
  iAssert (⌜ genh ≤ gent2 ⌝)%I with "[-]" as %LEgenhgent2.
  { iDestruct (big_sepS_elem_of _ _ et0 with "MAXgen_et2") as "LE"; [set_solver-|].
    eapply lookup_omo_mono in Het0 as Het0'; [|exact PREomot0'].

    rewrite -lookup_omo_wr_event in Eqgent2.
    eapply lookup_omo_mono in Eqgent2 as Eqgent2'; [|done].

    iDestruct (OmoLe_Le with "Mt●2 LE") as %LE; [done..|].
    simpl in LE. iPureIntro. lia. }

  iDestruct "CASE" as "[[Pures _] | [Pures sVw2]]".
  - (* CAS failed. Then we've already read later value *)
    iDestruct "Pures" as %(-> & NEq2 & -> & Homot2' & eVhn2EV & eVhn2SYNC).

    (* Close the invariant *)
    iMod ("Hclose" with "[M●2 Mh●2 CL●2 Accγih Accγit AllNodes2 MONO2 Mt●2]") as "_".
    { repeat iExists _. iFrame "QInfo". iFrame. rewrite Homot2' omo_insert_r_write_op.
      iFrame "AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2 EnqSeen2 AllEvents2 HeadSeenTail2".
      iSplitL; [iExists _;iFrame|]. iPureIntro. done. }

    iModIntro. wp_pures. iApply ("HΦ" $! omot2' (length Et2)).

    iAssert (⌜ genh ≠ gent2 ⌝)%I with "[-]" as %NEQgenhgent2.
    { iIntros (EQ). subst gent2.
      iDestruct (mono_list_idx_agree with "IDXgenh IDXgent2") as %<-.
      inversion NEq2. done. }

    iFrame "omot2◯'". iSplit.
    + iDestruct (view_at_elim with "⊒V2 Mt◯2@V2") as "Mt◯2".
      iApply (OmoEview_mono with "Mt◯2"); set_solver-.
    + iPureIntro.
      have [es Hes] : is_Some (omo_read_op omot2 !! gent2).
      { rewrite lookup_lt_is_Some -omo_read_op_length.
        apply lookup_lt_Some in Eqgent2 as LT.
        rewrite -omo_write_op_length in LT. done. }

      exists (ro_event gent2 (length es)).
      rewrite Homot2' lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter.
      rewrite Hes /= lookup_app_1_eq. split; [done|]. lia.
  - (* CAS success *)
    iDestruct "Pures" as %(-> & EQninfo2ninfoh & ->).
    iDestruct "sVw2" as (Vw2 (Eqmoh2' & Homot2' & eVtn2EV & eVtn2SYNC & LeVt2Vw2 & NEqVt2Vw2 &
      NLeV2Vt2 & NEqV1'V2 & LeV2Vw2)) "(_ & _ & WCOMMIT)".

    iDestruct (CL_idx_agree with "CL●2 IDXgenh IDXgent2") as %->.
    { done. } { inversion EQninfo2ninfoh. done. }
    rewrite Nat.sub_add; [|lia].
    iDestruct (mono_list_idx_agree with "IDXgenh IDXgent2") as %<-. iClear "IDXgent2".

    iAssert (AllTailMsg γg γt γcl (omo_write_op omot2'))%I with "[-]" as "#AllTailMsg2'".
    { rewrite Homot2' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AllTailMsg2".
      repeat iExists _. rewrite -omo_write_op_length. iFrame "etn2✓eVtn2 IDXSgenh ninfosh✓eVenqsh".
      iPureIntro. rewrite eVtn2EV. split_and!; try done; solve_lat. }

    (* Close the invariant *)
    iMod ("Hclose" with "[M●2 Mh●2 CL●2 Accγih Accγit AllNodes2 MONO2 Mt●2]") as "_".
    { repeat iExists _. iFrame "QInfo". iFrame.
      iFrame "AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2' EnqSeen2 AllEvents2 HeadSeenTail2".
      iSplitL; [iExists _;iFrame|]. iPureIntro. done. }

    iModIntro. wp_pures.
    iApply ("HΦ" $! omot2' (length Et2)). iFrame "omot2◯'". iSplit.
    + iDestruct (view_at_elim with "⊒V2 Mt◯2@V2") as "Mt◯2".
      iApply (OmoEview_mono with "Mt◯2"); set_solver-.
    + iPureIntro. exists (wr_event (length omot2)). split; [|simpl;lia].
      rewrite Homot2' lookup_omo_wr_event omo_append_w_write_op.
      rewrite omo_write_op_length lookup_app_1_eq. done.
Qed.

Lemma try_deq_spec :
  try_deq_spec' try_deq QueueLocal QueueInv.
Proof.
  intros N DISJ q tid γg M V0. iIntros "#⊒V0 #QueueLocal" (Φ) "AU".
  iDestruct "QueueLocal" as (????????? Mh Mt CL0) "(QInfo & QInv & ⊒Vb & Iγih & Iγit &
    M◯ & Mh◯ & Mt◯ & CL◯0 & M_CL0 & %CL0NEQ)".

  iCombine "⊒Vb Iγih Iγit M◯ Mh◯ Mt◯" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' &
    (#⊒Vb@V0' & #Iγih@V0' & #Iγit@V0' & #M◯@V0' & #Mh◯@V0' & #Mt◯@V0'))".
  iClear "RES".

  wp_lam. wp_op. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (!ᵃᶜ #(q >> head))%E.

  (* Inv access 1 *)
  iInv "QInv" as (E1) "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%Eh1 & %Et1 & %omo1 & %omoh1 & %omot1 & %stlist1 & %moh1 &
    %mot1 & %CL1 & %Mono1 & >QInfo' & >M●1 & >Mh●1 & >Mt●1 & >CL●1 & >Accγih & >Accγit & AllNodes1 &
    >#AllPrevLinks1 & >#AllHeadMsg1 & >#HeadLastMsg1 & >#AllTailMsg1 & >MONO1 & >#EnqSeen1 & >#AllEvents1 &
    >#HeadSeenTail1 & >%NDCL1)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (OmoSnapOmo_get with "Mh●1") as "#OMOh1◯".
  iDestruct (OmoEview_update with "M●1 M◯ Mh◯") as (Mh') "(M●1 & #Mh◯' & M⊢Mh' & %SubMhMh')".

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "Accγih" as (qih1) "[Accγih Accγih']".
  iDestruct (view_at_elim with "⊒Vb Accγih'") as "Accγih'".
  iMod (view_inv_acc_base' with "[$Iγih $Accγih']") as "[Accγih' H]"; [solve_ndisj|].
  iDestruct "H" as (Vbh1) "[omoh↦1 IγihClose]".
  iDestruct (view_join_elim' with "omoh↦1 ⊒V0'") as (V0'') "(#⊒V0'' & %LeV0'V0'' & omoh↦1)".
  rewrite view_at_later. iDestruct "omoh↦1" as ">omoh↦1".

  wp_apply (append_only_loc_acquire_read with "[$Mh●1 $Mh◯' $omoh↦1 $⊒V0'']"); [solve_ndisj|].
  iIntros (eh1 genh1 vh1 Vh1 V1 eVh1 eVhn1)
    "(Pures & Mh●1 & _ & #MAXgen_eh1 & #eh1✓eVh1 & #ehn1✓eVhn1 & #eh1=ehn1 & #⊒V1 & #Mh◯1' & omoh↦1)".
  iDestruct "Pures" as %(Eqgenh1 & eVh1EV & LeV0''Vh1V1 & eVhn1EV & eVhn1SYNC).

  (* Close the view_inv immediately *)
  iDestruct "IγihClose" as "[IγihClose _]".
  iMod ("IγihClose" with "Accγih' [omoh↦1]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omoh↦1] ⊒V1").
    have ? : (Vbh1 ⊔ V0'') ⊔ V1 ⊑ V1 ⊔ Vbh1 by solve_lat.
    iFrame "omoh↦1". }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllHeadMsg1") as "#HMsg_eh1"; [exact Eqgenh1|].
  iDestruct "HMsg_eh1" as (deqid1 eVh1' ninfo1 Vh1' st1 ?)
    "(eh1✓eVh1' & _ & _ & _ & _ & CL@genh1 & [%eVh1'EV %Leninfo1Vh1] & _)".
  iDestruct (OmoEinfo_agree with "eh1✓eVh1 eh1✓eVh1'") as %<-.
  rewrite eVh1EV in eVh1'EV. inversion eVh1'EV. subst vh1 Vh1'.
  clear eVh1'EV st1 deqid1 Ml. iClear "eh1✓eVh1'".

  (* Get accessor to the node *)
  iDestruct (mono_list_auth_idx_lookup with "CL●1 CL@genh1") as %HCL1genh1.
  iAssert (AllNodes N γg γcl CL1 ∗ NodeResource N genh1 ninfo1)%I
    with "[AllNodes1]" as "[AllNodes1 RESninfo1]".
  { iDestruct (big_sepL_lookup_acc with "AllNodes1") as "[H AllNodes1]"; [exact HCL1genh1|].
    iDestruct "H" as (????) "(H1 & H2 & RES & H3)".
    iDestruct (NodeResource_dup with "RES") as "[RES RES']". iFrame "RES'".
    iApply "AllNodes1". repeat iExists _. iFrame "H1 H2 RES H3". }

  iMod ("Hclose" with "[-AU M⊢Mh' RESninfo1]") as "_".
  { iExists E1. repeat iExists _. iFrame "QInfo". iFrame. rewrite omo_insert_r_write_op.
    iFrame "AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1 EnqSeen1 AllEvents1 HeadSeenTail1".
    iSplitL; [iExists _; iFrame|]. iPureIntro. done. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 0]/(0%nat).
  wp_bind (!ᵃᶜ #(ninfo1.(node_loc) >> 0))%E.

  (* Inv access 2 *)
  iInv "QInv" as (E2) "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%Eh2 & %Et2 & %omo2 & %omoh2 & %omot2 & %stlist2 & %moh2 &
    %mot2 & %CL2 & %Mono2 & >QInfo' & >M●2 & >Mh●2 & >Mt●2 & >CL●2 & >Accγih & >Accγit & AllNodes2 &
    >#AllPrevLinks2 & >#AllHeadMsg2 & >#HeadLastMsg2 & >#AllTailMsg2 & >MONO2 & >#EnqSeen2 & >#AllEvents2 &
    >#HeadSeenTail2 & >%NDCL2)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (OmoAuth_OmoSnapOmo with "Mh●2 OMOh1◯") as %[_ LEomoh2wr].
  iDestruct (big_sepL_lookup with "AllHeadMsg2") as "#HMsg_eh2"; [by eapply prefix_lookup_Some in Eqgenh1|].
  iDestruct "HMsg_eh2" as (deqid1 eVh1' ninfo1' Vh1' st1 Ml1)
    "(eh1✓eVh1' & deqid1↦eh1 & MONO✓deqid1 & _ & deqid1↪st1 & CL@genh1' & [%eVh1'EV _] & Ml1◯A & Hst1)".
  iDestruct (mono_list_idx_agree with "CL@genh1 CL@genh1'") as %<-. iClear "CL@genh1'".
  iDestruct (OmoEinfo_agree with "eh1✓eVh1 eh1✓eVh1'") as %<-. iClear "eh1✓eVh1'".
  rewrite eVh1EV in eVh1'EV. inversion eVh1'EV. subst Vh1'. clear eVh1'EV.

  iDestruct (view_at_mono_2 _ V1 with "Ml1◯A") as "#Ml1◯A'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 Ml1◯A'") as "#Ml1◯".

  iDestruct (mono_list_auth_idx_lookup with "CL●2 CL@genh1") as %HCL2genh1.
  iDestruct (big_sepL_lookup_acc with "AllNodes2") as "[AllNodesInner AllNodesClose]"; [exact HCL2genh1|].
  iDestruct "AllNodesInner" as (eVenq1 El1 omol1 mol1)
    "(>Ml1● & >#ninfo1✓eVenq1 & RESninfo1' & >#Fieldl1 & >Hgenh1)".
  iDestruct (OmoEview_update with "M●2 M◯ Ml1◯") as (Ml1') "(M●2 & #Ml1◯' & M⊢Ml1' & %SubMl1Ml1')".
  iDestruct (OmoSnapOmo_get with "Ml1●") as "#OMOl1◯".

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "RESninfo1" as "(#Ininfo1_l & #Ininfo1_d & [%q1 Accninfo1_l] & _)".
  iDestruct (view_at_mono_2 _ V1 with "Accninfo1_l") as "Accninfo1_l"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 Accninfo1_l") as "Accninfo1_l".
  iMod (view_inv_acc_base' with "[$Ininfo1_l $Accninfo1_l]") as "[Accninfo1_l H]".
  { have ? : (Z.of_nat genh1 ≠ -1)%Z by lia. solve_ndisj. }
  iDestruct "H" as (Vbl1) "[omol1↦ Ininfo1_l_close]".
  iDestruct (view_join_elim' with "omol1↦ ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & omol1↦)".
  rewrite view_at_later. iDestruct "omol1↦" as ">omol1↦".

  wp_apply (append_only_loc_acquire_read with "[$Ml1● $Ml1◯' $omol1↦ $⊒V1']"); [solve_ndisj|].
  iIntros (el1 genl1 vl1' Vl1 V2 eVl1 eVl1n)
    "(Pures & Ml1● & RCOMMIT & #MAXgen_el1 & #el1✓eVl1 & #el1n✓eVl1n & #el1=el1n & #⊒V2 & #Ml1◯'' & omol1↦)".
  iDestruct "Pures" as %(Hgenl1 & eVl1EV & LeV1'Vl1V2 & eVl1nEV & eVl1nSYNC).

  (* Close the view_inv *)
  iDestruct "Ininfo1_l_close" as "[H _]".
  iMod ("H" with "Accninfo1_l [omol1↦]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol1↦] ⊒V2").
    have ? : (Vbl1 ⊔ V1') ⊔ V2 ⊑ V2 ⊔ Vbl1 by solve_lat.
    iFrame "omol1↦". }
  iModIntro.

  destruct genl1.
  { (* Read None value from next field. [EmpDeq] case *)
    iAssert (⌜ st1 = [] ∧ vl1' = #0 ∧ el1 = 0 ⌝)%I with "[Ml1● Fieldl1]" as %(-> & -> & ->).
    { iDestruct "Fieldl1" as (eVl0) "(#e0✓eVl0 & %eVl0EV & CASE)".
      destruct st1.
      - iAssert (⌜ el1 = 0 ⌝)%I with "[CASE]" as %->.
        { by iDestruct "CASE" as "[%Homol1|(%&%&%&%&%& [%Homol1 _] & _)]";
          rewrite Homol1 in Hgenl1; inversion Hgenl1. }
        iDestruct (OmoEinfo_agree with "e0✓eVl0 el1✓eVl1") as %<-.
        rewrite eVl1EV /= in eVl0EV. by subst vl1'.
      - iDestruct "Hst1" as (???) "(OMOl1◯' & _ & [-> %Homol1'])".
        iDestruct (OmoAuth_OmoSnapOmo with "Ml1● OMOl1◯'") as %[_ LEomol1wr].
        iDestruct "CASE" as "[%Homol1|CASE2]".
        + rewrite omo_insert_r_write_op Homol1 Homol1' in LEomol1wr.
          apply prefix_length in LEomol1wr. simpl in *. lia.
        + iDestruct "CASE2" as (?????) "[(%Homol1 & %NEQ & _) _]".
          rewrite omo_insert_r_write_op Homol1 Homol1' in LEomol1wr.
          rewrite Homol1 /= in Hgenl1. inversion Hgenl1. subst el1. clear Hgenl1.
          have EQ : el = el0; [|subst el0].
          { have Lookup : [0; el] !! 1 = Some el by done.
            eapply prefix_lookup_Some in Lookup; [|exact LEomol1wr]. by inversion Lookup. }
          iDestruct (big_sepS_elem_of _ _ el with "MAXgen_el1") as "#el≤e0"; [set_solver|].
          set omol1n := omo_insert_r omol1 0 (length El1).
          have Lookup1 : lookup_omo omol1n (wr_event 0) = Some 0.
          { rewrite lookup_omo_wr_event omo_insert_r_write_op Homol1. done. }
          have Lookup2 : lookup_omo omol1n (wr_event 1) = Some el.
          { rewrite lookup_omo_wr_event omo_insert_r_write_op Homol1. done. }
          iDestruct (OmoLe_Le with "Ml1● el≤e0") as %LE; [done|done|simpl in *; lia]. }

    iAssert (OmoUB γg M deqid1)%I with "[-]" as "#MAXgen_deqid1".
    { iApply big_sepS_forall. iIntros "%e %eM".
      iDestruct (OmoAuth_OmoEview with "M●2 M◯") as %MIncl.
      specialize (MIncl _ eM) as [eV He].
      iDestruct (big_sepL_lookup with "AllEvents2") as "eInfo"; [exact He|].
      destruct (eV.(type)) eqn:HeVev.
      - iAssert (∃ gen ninfo, ⌜ CL0 !! gen = Some ninfo ∧ ninfo.(enq_eid) = e ⌝)%I
          with "[-]" as (gen ninfo) "[%HCL0gen %EQe]".
        { iDestruct "M_CL0" as "[M_CL0 M_CL0']".
          iDestruct (big_sepS_elem_of with "M_CL0'") as (eV0) "[e✓eV0 HeV0]"; [exact eM|].
          iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV0") as %He'.
          rewrite He in He'. inversion He'. subst eV0. clear He'. rewrite HeVev.
          iDestruct "HeV0" as %eIn. rewrite elem_of_list_lookup in eIn.
          destruct eIn as [gen Hgen]. rewrite !list_lookup_fmap in Hgen.
          destruct (CL0 !! gen) eqn:Heq; [|done]. rename n into ninfo.
          inversion Hgen. subst e. clear Hgen. iExists gen,ninfo. iPureIntro. done. }
        iDestruct (mono_list_auth_lb_valid with "CL●2 CL◯0") as %[_ LECL0CL2].
        apply (prefix_lookup_Some _ CL2) in HCL0gen as HCL2gen; [|done].
        destruct (le_lt_dec gen genh1) as [LE|LT].
        { iDestruct (gen_le_enq_deq with "AllHeadMsg2 deqid1↦eh1 MONO✓deqid1
            Mh●2 MONO2 CL●2") as "H".
          { done. } { by eapply prefix_lookup_Some in Eqgenh1. } { done. }
          rewrite EQe. iFrame "H". }

        have [ninfo' Hlookup] : is_Some (CL0 !! (genh1 + 1)).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HCL0gen. lia. }
        iAssert (∃ omol', OmoSnapOmo ninfo1.(γ_link) ninfo1.(γs_link) omol' ∗ ⌜ length omol' = 2 ⌝)%I
          with "[-]" as (?) "[#OMOl1◯n %LEN]".
        { iDestruct (big_sepL_lookup with "AllPrevLinks2") as "Info"; [by eapply prefix_lookup_Some in Hlookup|].
          replace (genh1 + 1) with (S genh1) by lia.
          iDestruct "Info" as (? omol') "(CL@genh1' & _ & Ml1◯n & %LEN)".
          iDestruct (mono_list_idx_agree with "CL@genh1 CL@genh1'") as %<-.
          iExists omol'. by iFrame "Ml1◯n". }

        iDestruct "Fieldl1" as (eVl0) "(_ & _ & [%Homol1|CASE2])".
        { iDestruct (OmoAuth_OmoSnapOmo with "Ml1● OMOl1◯n") as %[_ LE].
          rewrite omo_insert_r_write_op Homol1 in LE. apply prefix_length in LE.
          rewrite -omo_write_op_length LEN /= in LE. lia. }

        iDestruct "CASE2" as (?????) "((%Homol1 & %NEQ & _) & CL@Sgenh1 & el✓eVl & _ & _ &
          ninfo'↦el & ninfo'⊒el & _)".
        iDestruct (mono_list_auth_idx_lookup with "CL●2 CL@Sgenh1") as %Hlookup'.
        apply (prefix_lookup_Some _ CL2) in Hlookup as HCL2lookup; [|done].
        rewrite HCL2lookup in Hlookup'. inversion Hlookup'. subst ninfo'0. clear Hlookup'.

        iAssert (⌜ el ∈ Ml1' ⌝)%I with "[-]" as %elMl1'.
        { iDestruct "M_CL0" as "[M_CL0 _]".
          iDestruct (big_sepL_lookup with "M_CL0") as %?; [exact Hlookup|].
          by iDestruct (OmoHb_HbIncluded with "ninfo'⊒el M⊢Ml1'") as %?. }
        iDestruct (big_sepS_elem_of with "MAXgen_el1") as "#el≤e0"; [exact elMl1'|].
        iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event 1) (wr_event 0) with "Ml1● el≤e0") as %LE;
          try by rewrite lookup_omo_wr_event omo_insert_r_write_op Homol1. simpl in LE. lia.
      - iDestruct "eInfo" as (???) "(e⊒eh & e=e' & eh=eh' & e'↦eh' & MONO✓e')".
        iDestruct (OmoHb_HbIncluded with "e⊒eh M⊢Mh'") as %ehMh'; [done|].
        iDestruct (big_sepS_elem_of with "MAXgen_eh1") as "#eh≤eh1"; [exact ehMh'|].
        iDestruct (OmoEq_Le_trans with "[] eh≤eh1") as "eh'≤eh1"; [by iApply OmoEq_sym|].
        iApply OmoEq_Le_trans; [done|].
        iApply (CWMono_acc with "MONO2 MONO✓e' MONO✓deqid1 e'↦eh' deqid1↦eh1 eh'≤eh1").
      - iDestruct "eInfo" as (???) "(e⊒eh & e=e' & eh=eh' & e'↦eh' & MONO✓e')".
        iDestruct (OmoHb_HbIncluded with "e⊒eh M⊢Mh'") as %ehMh'; [done|].
        iDestruct (big_sepS_elem_of with "MAXgen_eh1") as "#eh≤eh1"; [exact ehMh'|].
        iDestruct (OmoEq_Le_trans with "[] eh≤eh1") as "eh'≤eh1"; [by iApply OmoEq_sym|].
        iApply OmoEq_Le_trans; [done|].
        iApply (CWMono_acc with "MONO2 MONO✓e' MONO✓deqid1 e'↦eh' deqid1↦eh1 eh'≤eh1"). }

    iMod "AU" as (????) "[>M●2' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-).
    iCombine "M●2 M●2'" as "M●2".

    have LeV0V2 : V0 ⊑ V2 by solve_lat.
    set deqId := length E2.
    set M' := {[deqId]} ∪ M.
    set egV' := mkOmoEvent EmpDeq V2 M'.
    set E2' := E2 ++ [egV'].
    have SubE2E2' : E2 ⊑ E2' by apply prefix_app_r.

    have LeV1V2 : V1 ⊑ V2 by clear -LeV1V1' LeV1'Vl1V2; solve_lat.
    iDestruct (view_at_mono_2 _ V2 with "M◯@V0'") as "#M◯@V2"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V2 with "Mh◯1'") as "#Mh◯1''"; [solve_lat|].

    iMod (OmoAuth_insert_ro with "M●2 M◯@V2 RCOMMIT deqid1↪st1 MAXgen_deqid1 []")
      as (gen) "(M●2 & #M◯n & #deqId↦el1n & #deqid1=deqId & #deqId✓egV' & RCOMMIT & _)".
    { have ? : step deqId egV' [] [] by subst; apply queue_step_EmpDeq; [done|set_solver-].
      iPureIntro. by split_and!. }
    iMod (OmoHb_new_1 with "M●2 deqId✓egV' ehn1✓eVhn1") as "[M●2 #deqId⊒ehn1]";
      [rewrite eVhn1SYNC;solve_lat|].
    iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".
    iDestruct (OmoLe_get_from_Eq with "deqid1=deqId") as "deqid1≤deqId".
    iDestruct (OmoUB_mono with "MAXgen_deqid1 deqid1≤deqId") as "MAXdeqId".

    iMod ("Commit" $! 0%Z V2 EmpDeq γs2 E2' _ _ M' with "[M●2' RCOMMIT]") as "HΦ".
    { iFrame "⊒V2 M●2' RCOMMIT MAXdeqId". iSplit.
      - repeat iExists _. iFrame "QInfo".
        iDestruct (eView_Enq_exact_insert_nonenq with "M_CL0 deqId✓egV'") as "#M_CL0'"; [by subst egV'|].
        have ? : V0' ⊑ V2 by solve_lat.
        iFrame "QInv ⊒Vb@V0' Iγih@V0' Iγit@V0' M◯n M_CL0' CL◯0 Mh◯@V0' Mt◯@V0'".
        iPureIntro. done.
      - iPureIntro. split_and!; try done; [set_solver-|]. by eexists. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { iDestruct ("AllNodesClose" with "[Ml1● Hgenh1 RESninfo1']") as "AllNodes2".
      { repeat iExists _. iFrame "Ml1● RESninfo1' Hgenh1 ninfo1✓eVenq1".
        rewrite omo_insert_r_write_op. iFrame "Fieldl1". }

      repeat iExists _. iFrame "QInfo". iFrame. rewrite omo_insert_r_write_op.
      iFrame "AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2 EnqSeen2 HeadSeenTail2".
      iSplitL; [|iPureIntro; done]. iNext.
      iApply big_sepL_snoc. iFrame "AllEvents2". simpl. repeat iExists _.
      iFrame "deqId⊒ehn1 MONO✓deqid1 deqid1↦eh1". by iSplit; iApply OmoEq_sym. }

    iModIntro. wp_pures. by iApply "HΦ". }

  (* Successfully read nonnull value from next field. Prepare for CAS and close the invariant *)
  iPoseProof "Fieldl1" as (eVl0) "(_ & _ & [%Homol1|CASE2])"; [by rewrite Homol1 /= in Hgenl1|clear eVl0].
  iDestruct "CASE2" as (el1' eVl1' ninfo2 eVenq2 Vl1')
    "((%Homol1' & %NEQel1 & %eVl1EV' & %Leninfo2Vl1) & CL@Sgenh1 & el1'✓eVl1' & ninfo2✓eVenq2 &
      %Leeinfo2SYNCVl1 & #ninfo2↦el2 & #ninfo2⊒el2 & _)".
  rewrite Homol1' /= in Hgenl1. destruct genl1; [|done]. inversion Hgenl1. subst el1'. clear Hgenl1.
  iDestruct (OmoEinfo_agree with "el1✓eVl1 el1'✓eVl1'") as %<-. iClear "el1'✓eVl1'".
  rewrite eVl1EV in eVl1EV'. inversion eVl1EV'. subst vl1' Vl1'. clear eVl1EV'.

  iDestruct ("AllNodesClose" with "[Hgenh1 Ml1● RESninfo1']") as "AllNodes2".
  { repeat iExists _. iFrame "RESninfo1' Ml1● Hgenh1 ninfo1✓eVenq1".
    rewrite omo_insert_r_write_op. iFrame "Fieldl1". }

  iDestruct (mono_list_auth_idx_lookup with "CL●2 CL@Sgenh1") as %HCL2Sgenh1.
  iDestruct (big_sepL_lookup_acc with "AllNodes2") as "[AllNodesInner AllNodesClose]"; [exact HCL2Sgenh1|].
  rewrite /AllNodesInner.
  iDestruct "AllNodesInner" as (????) "(H1 & H2 & H3 & H4 & (%zl2 & -> & %eVenq2EV & %GTzl2))".
  iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 H2") as %<-.
  iDestruct ("AllNodesClose" with "[H1 H2 H3 H4]") as "AllNodes2".
  { repeat iExists _. iFrame "H1 H2 H3 H4". iPureIntro. exists zl2. done. }

  iMod ("Hclose" with "[-AU M⊢Mh']") as "_".
  { repeat iExists _. iFrame "QInfo". iFrame.
    iFrame "AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2 EnqSeen2".
    iFrame "AllEvents2 HeadSeenTail2". iPureIntro. done. }

  iModIntro. wp_let. wp_op. wp_if.

  (* Call `try_deq_move_tail` to prevent tail pointer lagging behind the head pointer *)
  iAssert (⌜ Vb ⊑ V0' ⌝)%I with "[-]" as %LeVbV0'.
  { iDestruct (view_at_unfold with "⊒Vb@V0'") as "H".
    rewrite monPred_at_in. iDestruct "H" as %?. iPureIntro. done. }
  wp_apply (try_deq_move_tail_spec with "⊒V2 QInfo QInv Iγit CL@genh1
    CL@Sgenh1 OMOh1◯ eh1✓eVh1 ninfo2✓eVenq2 []").
  { done. } { done. } { solve_lat. } { solve_lat. }
  { rewrite eVh1EV /=. solve_lat. } { solve_lat. } { done. }

  iIntros (omot2' et2) "(#omot2'◯ & #⊒et2 & (%eidxt2 & %Het2 & %LTgenh1eidxt2))".
  iDestruct (view_at_intro_incl with "⊒et2 ⊒V2") as (V2') "(⊒V2' & %LeV2V2' & ⊒et2@V2')".

  wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (casʳᵉˡ(_, _, _))%E.

  (* Inv access 3 *)
  iInv "QInv" as (E3) "H" "Hclose".
  iDestruct "H" as (?? γs3 ???????) "(%Eh3 & %Et3 & %omo3 & %omoh3 & %omot3 & %stlist3 & %moh3 &
    %mot3 & %CL3 & %Mono3 & >QInfo' & >M●3 & >Mh●3 & >Mt●3 & >CL●3 & >Accγih & >Accγit & AllNodes3 &
    >#AllPrevLinks3 & >#AllHeadMsg3 & >#HeadLastMsg3 & >#AllTailMsg3 & >MONO3 & >#EnqSeen3 & >#AllEvents3 &
    >#HeadSeenTail3 & >%NDCL3)".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoAuth_OmoSnapOmo with "Mh●3 OMOh1◯") as %[_ LEh1h3wr].
  iDestruct (OmoAuth_omo_nonempty with "Mh●3") as %Nomoh3.
  have NZomoh3 : length omoh3 ≠ 0 by destruct omoh3; try done; simpl; lia.

  (* Get `append_only_loc` by accessing view_inv *)
  iDestruct "Accγih" as (qih3) "[Accγih Accγih']".
  iDestruct (view_at_elim with "⊒Vb Accγih'") as "Accγih'".
  iMod (view_inv_acc_base' with "[$Iγih $Accγih']") as "[Accγih' H]"; [solve_ndisj|].
  iDestruct "H" as (Vbh3) "[omoh↦3 IγihClose]".
  iDestruct (view_join_elim' with "omoh↦3 ⊒V2'") as (V2'') "(#⊒V2'' & %LeV2'V2'' & omoh↦3)".
  rewrite view_at_later. iDestruct "omoh↦3" as ">omoh↦3".

  wp_apply (append_only_loc_cas_only_cas_live_loc _ _ _ _ _ _ _ ∅ _ _ _ ninfo1.(node_loc)
    ninfo2.(node_loc) _ ∅ with "[$Mh●3 $Mh◯' $omoh↦3 $⊒V2'']"); try done; [solve_ndisj|..].

  iIntros (b3 eh3 genh3 vh3 Vh3 V3 moh3' omoh3' eVh3 eVhn3)
    "(Pures & #MAXgen_eh3 & #eh3✓eVh3 & #ehn3✓eVhn3 & Mh●3 & #⊒V3 & #Mh◯3 & omoh↦3 & CASE)".
  iDestruct "Pures" as %(Eqgenh3 & eVh3EV & LeV2''V3).

  (* Close the view_inv immediately *)
  iDestruct "IγihClose" as "[IγihClose _]".
  iMod ("IγihClose" with "Accγih' [omoh↦3]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omoh↦3] ⊒V3").
    have ? : (Vbh3 ⊔ V2'') ⊔ V3 ⊑ V3 ⊔ Vbh3 by solve_lat.
    iFrame "omoh↦3". }
  iModIntro.

  iDestruct "CASE" as "[[Pures _] | [Pures sVw3]]".
  { (* CAS failed, FAIL_RACE case *)
    iDestruct "Pures" as %(-> & NEq & -> & Homoh3' & eVhn3EV & eVhn3SYNC).

    (* Close the invariant *)
    iMod ("Hclose" with "[-AU]") as "_".
    { repeat iExists _. iFrame "QInfo". iFrame. rewrite Homoh3' omo_insert_r_write_op.
      iFrame "AllPrevLinks3 AllHeadMsg3 HeadLastMsg3 AllTailMsg3 EnqSeen3 AllEvents3 HeadSeenTail3".
      iSplitL; [iExists _; iFrame|]. iPureIntro. done. }

    iMod "AU" as (γs E omo stlist) "[>M●3 [_ Commit]]".
    iMod ("Commit" $! FAIL_RACE V3 dummy_qevt γs E _ _ M with "[M●3]") as "HΦ".
    { iFrame "⊒V3 M●3". iSplit; [|done]. repeat iExists _.
      have ? : V0' ⊑ V3 by solve_lat.
      iFrame "QInfo QInv Iγih Iγit M_CL0 M◯@V0' CL◯0 ⊒Vb@V0' Mh◯@V0' Mt◯@V0'".
      iPureIntro. done. }

    iModIntro. wp_pures. by iApply "HΦ". }

  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw3" as (Vw3 (Eqmoh3' & Homoh3' & eVhn3EV & eVhn3SYNC &
    LeVh3Vw3 & NEqVh3Vw3 & NLeV3Vh3 & NEqV2'V3 & LeV3Vw3)) "(_ & _ & WCOMMIT)".

  iDestruct (big_sepL_lookup with "AllHeadMsg3") as "HMsg_eh3"; [exact Eqgenh3|].
  iDestruct "HMsg_eh3" as (deqid3 eVh3' ninfo3 Vh3' st3 Ml3) "(eh3✓eVh3' & deqid3↦eh3 &
    MONO✓deqid3 & _ & deqid3↪st3 & CL@genh3 & [%eVh3'EV %Leninfo1Vh3] & Ml3◯A & Hst3)".
  iDestruct (OmoEinfo_agree with "eh3✓eVh3 eh3✓eVh3'") as %<-. iClear "eh3✓eVh3'".
  rewrite eVh3EV in eVh3'EV. inversion eVh3'EV. subst Vh3'. clear eVh3'EV. rename H0 into EQninfo1ninfo3.
  iDestruct (CL_idx_agree with "CL●3 CL@genh1 CL@genh3") as %->; [done..|].
  iDestruct (mono_list_idx_agree with "CL@genh1 CL@genh3") as %<-. iClear "CL@genh3". clear EQninfo1ninfo3.

  iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@genh1") as %HCL3genh1.
  iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[AllNodesInner AllNodesClose]"; [exact HCL3genh1|].
  iDestruct "AllNodesInner" as (eVenq3 El3 omol3 mol3) "(Ml1● & #ninfo3✓eVenq3 & RESninfo3 & #Fieldl3 & Hgenh3)".
  iDestruct (OmoEinfo_agree with "ninfo1✓eVenq1 ninfo3✓eVenq3") as %<-. iClear "ninfo3✓eVenq3".

  iPoseProof "Fieldl3" as (eVl0) "(_ & _ & [%Homol3|CASE2])".
  { iDestruct (OmoAuth_OmoSnapOmo with "Ml1● OMOl1◯") as %[_ LEwr].
    apply prefix_length in LEwr. rewrite Homol1' Homol3 /= in LEwr. lia. }
  iDestruct "CASE2" as (el3 eVl3 ninfo3n eVenq3n Vl3n) "((%Homol3 & %NEQel3 & %eVl3EV' & %Leninfo2Vl3n) &
    CL@Sgenh3 & el3✓eVl3 & ninfo3n✓eVenq3n & %LeeVenq2Vl3n & ninfo3n↦el3 & ninfo3n⊒el3 & _)".

  rewrite Nat.sub_add; [|lia].
  iDestruct (mono_list_idx_agree with "CL@Sgenh1 CL@Sgenh3") as %<-. iClear "CL@Sgenh3".
  iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo3n✓eVenq3n") as %<-. iClear "ninfo3n✓eVenq3n".

  iAssert (⌜ eh1 = eh3 ⌝)%I with "[-]" as %<-.
  { eapply prefix_lookup_Some in Eqgenh1 as Eqgenh1'; [|exact LEh1h3wr].
    rewrite Eqgenh3 in Eqgenh1'. inversion Eqgenh1'. iPureIntro. done. }
  iDestruct (OmoEinfo_agree with "eh1✓eVh1 eh3✓eVh3") as %<-. iClear "eh3✓eVh3".
  rewrite eVh1EV in eVh3EV. inversion eVh3EV. subst Vh3. clear eVh3EV.

  (** 3 possible positions to insert a [Deq] event
      1. right after last [Deq] event
      2. right after matching [Enq] event
      3. right after latest [Enq] event that the thread has observed
      Among them, we should choose the latest event *)

  (* Candidate #1 *)
  iDestruct (OmoAuth_OmoCW_l' with "M●3 deqid3↦eh3") as %[eidx3 Heidx3].
  iDestruct (OmoAuth_OmoSnap with "M●3 deqid3↪st3") as %Hst3; [exact Heidx3|].
  set gen1 := gen_of eidx3.

  (* Candidate #2 *)
  iDestruct (OmoAuth_OmoEinfo' with "M●3 ninfo2✓eVenq2") as %[eidx2 Heidx2].
  set gen2 := gen_of eidx2.

  (* Candidate #3 *)
  have [ninfoL HninfoL] : is_Some (last CL0) by rewrite last_is_Some.
  iAssert (∃ eVL, OmoEinfo γg ninfoL.(enq_eid) eVL)%I with "[-]" as (eVL) "#ninfoL✓eVL".
  { iDestruct "M_CL0" as "[M_CL0 M_CL0']".
    iDestruct (big_sepL_lookup with "M_CL0") as %INCL; [by rewrite last_lookup in HninfoL|].
    iDestruct (big_sepS_elem_of with "M_CL0'") as (eVL) "[#ninfoL✓eVL _]"; [done|]. by iExists eVL. }
  iDestruct (OmoAuth_OmoEinfo' with "M●3 ninfoL✓eVL") as %[eidxL HeidxL].
  set gen3 := gen_of eidxL.

  set gen := gen1 `max` gen2 `max` gen3.
  have LEgen1gen : gen1 ≤ gen by lia.
  have LEgen2gen : gen2 ≤ gen by lia.
  have LEgen3gen : gen3 ≤ gen by lia.

  iDestruct "HeadLastMsg3" as (eh3' deqid3' st3' gen1' CLh eVh3' M') "(deqid3'↦eh3' & deqid3'↪st3' &
    eh3'✓eVh3' & CLh◯ & %LENCLh & M◯hlast & M'_CLh & MAXgen_deqid3' & (%Hgenh3' & %Hgen1' & %HstCL) & Hst3')".
  have EQ : eh3' = eh1.
  { rewrite last_lookup' -omo_write_op_length Eqgenh3 in Hgenh3'.
    by inversion Hgenh3'. } subst eh3'.
  iDestruct (OmoCW_agree_2 with "deqid3↦eh3 deqid3'↦eh3'") as %[_ <-].
  iDestruct (OmoSnap_agree with "deqid3↪st3 deqid3'↪st3'") as %<-.
  iDestruct (OmoEinfo_agree with "eh1✓eVh1 eh3'✓eVh3'") as %<-.
  iClear "deqid3'↦eh3' deqid3'↪st3' eh3'✓eVh3'".
  rewrite eVh1EV /=. iDestruct (OmoAuth_wf with "M●3") as %[OMO_GOOD3 _].
  rewrite -lookup_omo_wr_event in Hgen1'.
  specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD3 Heidx3 Hgen1') as H%(f_equal gen_of).
  simpl in H. subst gen1'.

  (* Every newer event is Enq v *)
  iAssert ([∗ list] e ∈ drop (gen1 + 1) (omo_write_op omo3),
    ∃ eV z, OmoEinfo γg e eV ∗ ⌜ eV.(type) = Enq z ⌝)%I with "[-]" as "#AllEnqs".
  { iClear "Hst3'". rewrite big_sepL_forall. iIntros "%g %e %Lookup".
    apply (f_equal ((!!) (length st3 + g)%nat)) in HstCL as HstCL'.
    rewrite lookup_app_r in HstCL'; [|by rewrite !fmap_length; lia].
    rewrite !fmap_length in HstCL'. replace (length st3 + g - length st3) with g in HstCL' by lia.
    rewrite !lookup_drop in HstCL', Lookup. rewrite Lookup in HstCL'. symmetry in HstCL'.
    set ng := length omoh3 + (length st3 + g). clear HninfoL.
    have [ninfo Hninfo] : is_Some (CL3 !! ng).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HstCL'. rewrite !fmap_length in HstCL'. done. }
    rewrite !list_lookup_fmap Hninfo in HstCL'. inversion HstCL'. subst e.
    iDestruct ("AllNodesClose" with "[Ml1● Hgenh3 RESninfo3]") as "AllNodes3".
    { repeat iExists _. iFrame "Ml1● RESninfo3 ninfo1✓eVenq1 Fieldl3 Hgenh3". }

    iDestruct (big_sepL_lookup with "AllNodes3") as "Inner"; [exact Hninfo|].
    iDestruct "Inner" as (????) "(_ & #enqid✓eVenq & _ & _ & [%z (_ & %EV & _)])".
    repeat iExists _. iFrame "enqid✓eVenq". iPureIntro. done. }

  (* Since all later events are [Enq], abstract state is monotone increasing *)
  iAssert (∀ g1 g2 st1 st2, ⌜ stlist3 !! g1 = Some st1 → stlist3 !! g2 = Some st2 →
      gen1 ≤ g1 → g1 ≤ g2 → st1 ⊑ st2 ∧ (length st2 = length st1 + (g2 - g1))%nat ⌝)%I
    with "[M●3]" as %LEst.
  { iIntros "%g1 %g2 %qu1 %qu2 %Lookup1 %Lookup2 %LE1 %LE2".
    iInduction LE2 as [|] "IH" forall (qu2 Lookup2 LE1).
    - rewrite Lookup1 in Lookup2. inversion Lookup2. iPureIntro. split; [done|lia].
    - replace (S m) with (m + 1) in Lookup2; [|lia].
      have [qu2p Hqu2p] : is_Some (stlist3 !! m).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Lookup2. lia. }
      have [e He] : is_Some (omo_write_op omo3 !! (m + 1)).
      { rewrite lookup_lt_is_Some -omo_write_op_length (omo_stlist_length E3 _ stlist3); [|done].
        apply lookup_lt_Some in Lookup2. lia. }
      have [eV HeV] : is_Some (E3 !! e).
      { eapply (lookup_omo_event_valid _ _ _ (wr_event (m + 1))); [done|]. by rewrite lookup_omo_wr_event. }
      have STEP : step e eV qu2p qu2  by eapply omo_write_op_step.
      iAssert (∃ z, ⌜ eV.(type) = Enq z ⌝)%I with "[-]" as %[z EV].
      { iDestruct (big_sepL_lookup _ _ (m - gen1) with "AllEnqs") as (eV0 z) "[#e✓eV0 %NEQ]".
        { rewrite lookup_drop. replace (gen1 + 1 + (m - gen1)) with (m + 1); [done|lia]. }
        iDestruct (OmoAuth_OmoEinfo with "M●3 e✓eV0") as %HeV0.
        rewrite HeV in HeV0. inversion HeV0. subst eV0. by iExists z. }
      iDestruct ("IH" with "[] [] M●3") as %[LEqu1qu2p LENqu2pqu1]; try done.
      inversion STEP; [|by rewrite EV in DEQ|by rewrite EV in EMPDEQ].
      have ? : qu2p ⊑ qu2p ++ [(e, v, eV.(sync), eV.(eview))] by apply prefix_app_r.
      iPureIntro. split; [solve_lat|]. rewrite app_length LENqu2pqu1 /=. lia. }

  iAssert (∀ gen st', ⌜ gen1 ≤ gen → stlist3 !! gen = Some st' →
    st'.*1.*1.*1 ++ drop (gen + 1) (omo_write_op omo3) = drop (length omoh3) (enq_eid <$> CL3) ⌝)%I
    with "[M●3]" as %Hstdropdrop.
  { subst gen. iIntros "%gen %st' %LE %Hgen".
    iInduction LE as [|gen'] "IH" forall (st' Hgen).
    - subst gen1. rewrite Hst3 in Hgen. inversion Hgen. subst st'. rewrite omo_write_op_length. done.
    - have [st'' Hgen'] : is_Some (stlist3 !! gen').
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgen. lia. }
      iDestruct ("IH" with "[] M●3") as %IH; [done|].
      replace (S gen') with (gen' + 1) in Hgen by lia.
      have [e He] : is_Some (lookup_omo omo3 (wr_event (gen' + 1))).
      { rewrite lookup_omo_wr_event lookup_lt_is_Some. apply lookup_lt_Some in Hgen.
        rewrite -(omo_stlist_length _ _ _ OMO_GOOD3) in Hgen. rewrite -omo_write_op_length. done. }
      eapply lookup_omo_event_valid in He as HeV; [|done]. destruct HeV as [eV HeV].
      rewrite lookup_omo_wr_event in He.
      eapply omo_write_op_step in Hgen as STEP; try done.
      iDestruct (big_sepL_lookup _ _ (gen' - gen1) with "AllEnqs") as (eV' z) "[e✓eV' %EV]".
      { rewrite lookup_drop. replace (gen1 + 1 + (gen' - gen1)) with (gen' + 1) by lia. done. }
      iDestruct (OmoAuth_OmoEinfo with "M●3 e✓eV'") as %HeV'. rewrite HeV in HeV'. inversion HeV'. subst eV'.
      inversion STEP; [|by rewrite EV in DEQ|by rewrite EV in EMPDEQ].
      iPureIntro. rewrite (drop_S _ e) in IH; [|done]. rewrite -IH. clear. by simplify_list_eq. }

  set tst := (ninfo2.(enq_eid), zl2, eVenq2.(sync), eVenq2.(eview)).
  iAssert (∃ st', ⌜ stlist3 !! gen = Some (tst :: st') ⌝)%I with "[-]" as %[st' Hstgen].
  { have [st Hgen] : is_Some (stlist3 !! gen).
    { rewrite lookup_lt_is_Some. apply lookup_omo_lt_Some in Heidx3, Heidx2, HeidxL.
      rewrite -(omo_stlist_length _ _ _ OMO_GOOD3). lia. }
    have ? : length omoh3 ≠ 0 by destruct omoh3.

    destruct st3.
    - simpl in HstCL.
      have Lookup : (drop (gen1 + 1) (omo_write_op omo3)) !! 0
        = (drop (length (omo_write_op omoh3)) (enq_eid <$> CL3)) !! 0 by rewrite HstCL.
      rewrite !lookup_drop !Nat.add_0_r -omo_write_op_length in Lookup.
      iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@Sgenh1") as %HCL3Sgenh1.
      rewrite list_lookup_fmap in Lookup. rewrite HCL3Sgenh1 /= in Lookup.

      have [st' Hst'] : is_Some (stlist3 !! (gen1 + 1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Lookup.
        rewrite -omo_write_op_length in Lookup.
        rewrite -(omo_stlist_length _ _ _ OMO_GOOD3). lia. }

      iDestruct (OmoAuth_OmoEinfo with "M●3 ninfo2✓eVenq2") as %Hninfo2.
      eapply omo_write_op_step in Hst' as STEP; try done.
      inversion STEP; [|by rewrite eVenq2EV in EMPDEQ].
      rewrite app_nil_l in H2. subst st' u uV qu.
      rewrite eVenq2EV in ENQ. inversion ENQ. subst v.
      rewrite -lookup_omo_wr_event in Lookup.
      eapply lookup_omo_inj in OMO_GOOD3 as INJ; [|exact Heidx2|exact Lookup]. subst eidx2.
      have LE1 : gen1 ≤ gen1 + 1 by lia.
      have LE2 : gen1 + 1 ≤ gen by simpl in *; lia.
      specialize (LEst _ _ _ _ Hst' Hgen LE1 LE2) as [LEst' _].
      destruct st. { apply prefix_length in LEst'. simpl in *. lia. }
      have EQ : p = tst.
      { have Lookup' : [tst] !! 0 = Some tst by done.
        eapply prefix_lookup_Some in Lookup'; [|done]. by inversion Lookup'. }
      subst p. by iExists st.
    - iDestruct (big_sepL_lookup _ _ 0 with "Hst3'") as (?? eVenq2')
        "(ninfo2✓eVenq2' & CL@Sgenh3 & (%EQ & _ & %eVenq3nEV & %GT0))"; [done|].
      rewrite Nat.add_0_r -omo_write_op_length.
      iDestruct (mono_list_idx_agree with "CL@Sgenh1 CL@Sgenh3") as %<-. iClear "CL@Sgenh3".
      iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo2✓eVenq2'") as %<-. iClear "ninfo2✓eVenq2'".

      rewrite eVenq2EV in eVenq3nEV. inversion eVenq3nEV. subst z'. clear eVenq3nEV. subst p.

      have LE1 : gen1 ≤ gen1 by lia.
      specialize (LEst _ _ _ _ Hst3 Hgen LE1 LEgen1gen) as [LEst' _].
      destruct st. { apply prefix_length in LEst'. simpl in *. lia. }

      have EQ : p = tst.
      { have Lookup : (tst :: st3) !! 0 = Some tst by done.
        eapply prefix_lookup_Some in Lookup; [|done]. by inversion Lookup. }
      subst p. by iExists st. }

  iAssert (∀ g st, ⌜ stlist3 !! g = Some st ⌝ -∗ ⌜ gen1 ≤ g ⌝ -∗
              [∗ list] gen'↦state ∈ st,
                ∃ ninfo' (z' : Z) (eV' : omo_event qevent),
                OmoEinfo γg ninfo'.(enq_eid) eV' ∗
                ⎡mono_list_idx_own γcl (length (omo_write_op omoh3) + gen') ninfo'⎤ ∗
                ⌜ state = (ninfo'.(enq_eid), z', eV'.(sync), eV'.(eview))
                ∧ ninfo'.(data_val) = #z'
                ∧ eV'.(type) = Enq z' ∧ (z' > 0)%Z ⌝)%I with "[-]" as "#Hst3n".
  { iIntros "%g %st %Hst %LE".
    iDestruct ("AllNodesClose" with "[-M●3 CL●3]") as "AllNodes3".
      { repeat iExists _. iFrame "Ml1● RESninfo3 Hgenh3 ninfo1✓eVenq1 Fieldl3". }
    iInduction LE as [|g'] "IH" forall (st Hst).
    - rewrite Hst3 in Hst. inversion Hst. done.
    - clear st' Hstgen.
      have [st' Hst'] : is_Some (stlist3 !! g').
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. lia. }
      iDestruct ("IH" $! st' with "[] M●3 CL●3 AllNodes3") as "#IH'"; [done|].
      replace (S g') with (g' + 1) in Hst by lia.
      have [e He] : is_Some (lookup_omo omo3 (wr_event (g' + 1))).
      { rewrite lookup_omo_wr_event lookup_lt_is_Some. apply lookup_lt_Some in Hst.
        rewrite -(omo_stlist_length _ _ _ OMO_GOOD3) in Hst. rewrite -omo_write_op_length. done. }
      eapply lookup_omo_event_valid in He as HeV; [|done]. destruct HeV as [eV HeV].
      eapply omo_write_op_step in Hst as STEP; try done.
      iDestruct (big_sepL_lookup _ _ (g' - gen1) with "AllEnqs") as (eV' z) "[e✓eV' %EV]".
      { rewrite lookup_drop. replace (gen1 + 1 + (g' - gen1)) with (g' + 1) by lia. done. }
      iDestruct (OmoAuth_OmoEinfo with "M●3 e✓eV'") as %HeV'.
      rewrite HeV in HeV'. inversion HeV'. subst eV'.
      inversion STEP; [|by rewrite EV in DEQ|by rewrite EV in EMPDEQ].
      rewrite EV in ENQ. inversion ENQ. subst v.
      rewrite big_sepL_snoc. iFrame "IH'".

      have LE' : gen1 ≤ g' + 1 by lia.
      specialize (Hstdropdrop _ _ LE' Hst).
      apply (f_equal ((!!) (length st'))) in Hstdropdrop.
      rewrite lookup_app_l in Hstdropdrop; last first.
      { subst st. rewrite !fmap_length app_length /=. lia. }
      rewrite -H2 !list_lookup_fmap lookup_app_1_eq lookup_drop /= in Hstdropdrop. symmetry in Hstdropdrop.
      have [ninfo Hlookup] : is_Some (CL3 !! (length omoh3 + length st')).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstdropdrop. by rewrite !fmap_length in Hstdropdrop. }
      rewrite !list_lookup_fmap Hlookup in Hstdropdrop. inversion Hstdropdrop. subst e.

      iDestruct (big_sepL_lookup with "AllNodes3") as "Inner"; [exact Hlookup|].
      iDestruct "Inner" as (????) "(_ & #e✓eVenq & _ & _ & CASE)".
      iDestruct (OmoEinfo_agree with "e✓eV' e✓eVenq") as %<-.
      destruct (length omoh3 + length st') eqn:Heq.
      { destruct omoh3; [done|]. rewrite cons_length in Heq. lia. }
      rewrite -Heq in Hlookup.
      iDestruct "CASE" as "(%z' & %DV & %EV' & _)".
      rewrite EV in EV'. inversion EV'. subst z'.

      iExists ninfo,z,eV.
      rewrite -omo_write_op_length.
      iDestruct (mono_list_lb_own_get with "CL●3") as "#CL◯3".
      iDestruct (@mono_list_idx_own_get _ _ _ γcl CL3 (length omoh3 + length st')
        with "CL◯3") as "{CL◯3}CL◯3"; [done|].
      iFrame "#". iPureIntro. split_and!; try done. lia. }

  have LeV0'V2 : V0' ⊑ V2 by solve_lat.
  have LeV0'V3 : V0' ⊑ V3 by solve_lat.
  have LeV0V2 : V0 ⊑ V2 by solve_lat.
  have LeV0V3 : V0 ⊑ V3 by solve_lat.
  have LeVl1V2 : Vl1 ⊑ V2 by clear -LeV1'Vl1V2; solve_lat.
  have LeVl1V3 : Vl1 ⊑ V3 by solve_lat.

  iDestruct (view_at_mono_2 _ V3 with "M◯@V0'") as "#M◯3"; [done|].
  iDestruct (view_at_mono_2 _ V3 with "M◯hlast") as "#M◯hlast'".
  { clear -LeV0''Vh1V1 LeV1V1' LeV1'Vl1V2 LeV2V2' LeV2'V2'' LeV2''V3. solve_lat. }
  iDestruct (OmoEview_union_obj with "M◯3 M◯hlast'") as "#M◯3'".

  iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@Sgenh1") as %HCL3Sgenh1.
  iDestruct (big_sepL_lookup with "EnqSeen3") as (CLe eVenq2' M'') "(#CLe◯ & %LENCL' & #ninfo2✓eVenq2' &
    #MAXgen_ninfo2 & #M''◯ & #M''_CLe)"; [exact HCL3Sgenh1|].
  simpl. iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo2✓eVenq2'") as %<-. iClear "ninfo2✓eVenq2'".
  iDestruct (view_at_mono_2 _ V3 with "M''◯") as "#M'◯V3"; [solve_lat|].
  iDestruct (OmoEview_union_obj with "M◯3' M'◯V3") as "#M◯3''".

  iDestruct (eView_Enq_exact_union with "M_CL0 M'_CLh CL◯0 CLh◯")
    as (CL0h) "(#MM'_CL0h & #CL0h◯ & %LENCL0h)".
  iDestruct (eView_Enq_exact_union with "MM'_CL0h M''_CLe CL0h◯ CLe◯")
    as (CL3') "(#M'''_CL3' & #CL3'◯ & %LENCL3')".
  rewrite LENCL0h in LENCL3'.

  iAssert (⌜ (length CL0 - length CLh = gen3 - gen1)%nat ⌝)%I with "[-]" as %Hgen3gen1.
  { destruct (le_lt_dec (length CL0) (length CLh)) as [LE|LT].
    - iDestruct (mono_list_auth_lb_valid with "CL●3 CL◯0") as %[_ SubCL0CL3].
      iDestruct (mono_list_auth_lb_valid with "CL●3 CLh◯") as %[_ SubCLhCL3].
      rewrite last_lookup' in HninfoL.
      eapply prefix_lookup_Some in HninfoL as Hlookup; [|exact SubCL0CL3].
      eapply (prefix_lookup_inv CLh) in Hlookup; try done; last first.
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HninfoL. lia. }
      iDestruct "M'_CLh" as "[M'_CLh _]".
      iDestruct (big_sepL_lookup with "M'_CLh") as "%ninfoLM'"; [exact Hlookup|].
      iDestruct (big_sepS_elem_of _ _ ninfoL.(enq_eid) with "MAXgen_deqid3'")
        as "ninfoL≤deqid3"; [done|].
      iDestruct (OmoLe_Le with "M●3 ninfoL≤deqid3") as %LE'; try done.
      subst gen1 gen3. iPureIntro. simpl in LE'. lia.
    - rewrite LENCLh in LT.
      set idx := length CL0 - 1 - length (omo_write_op omoh3).
      apply (f_equal ((!!) idx)) in HstCL.
      rewrite lookup_drop in HstCL. subst idx.
      replace (length (omo_write_op omoh3) + (length CL0 - 1 - length (omo_write_op omoh3)))
        with (length CL0 - 1) in HstCL by lia.
      iDestruct (mono_list_auth_lb_valid with "CL●3 CL◯0") as %[_ SubCL0CL3].
      have Lookup : CL3 !! (length CL0 - 1) = Some ninfoL.
      { rewrite last_lookup' in HninfoL.
        by eapply prefix_lookup_Some in HninfoL. }
      rewrite !list_lookup_fmap Lookup /= lookup_app_r in HstCL;
        [|by rewrite !fmap_length omo_write_op_length; lia].
      rewrite !fmap_length lookup_drop -lookup_omo_wr_event in HstCL.
      eapply lookup_omo_inj in HstCL as INJ; [|exact OMO_GOOD3|exact HeidxL].
      subst eidxL gen3 gen1. simpl. iPureIntro. rewrite LENCLh omo_write_op_length. lia. }

  iAssert (⌜ (length CLe - length CLh = gen2 - gen1)%nat ⌝)%I with "[-]" as %Hgen2gen1.
  { destruct (le_lt_dec (length CLe) (length CLh)) as [LE|LT].
    - iDestruct "M''_CLe" as "[M''_CLe _]".
      iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@Sgenh1") as %Hlookup.
      iDestruct (mono_list_auth_lb_valid with "CL●3 CLh◯") as %[_ SubCLhCL3].

      iDestruct "M'_CLh" as "[M'_CLh _]".
      iDestruct (big_sepL_lookup with "M'_CLh") as "%enqid2M'".
      { apply (prefix_lookup_inv CLh) in Hlookup; try done.
        rewrite lookup_lt_is_Some. rewrite LENCL' in LE. lia. }
      iDestruct (big_sepS_elem_of _ _ ninfo2.(enq_eid) with "MAXgen_deqid3'")
        as "ninfo2≤deqid3"; [done|].
      iDestruct (OmoLe_Le with "M●3 ninfo2≤deqid3") as %LE'; try done.
      subst gen1 gen2. iPureIntro. simpl in LE'. lia.
    - rewrite LENCLh LENCL' omo_write_op_length in LT.
      destruct st3; [|simpl in LT; lia].

      simpl in HstCL.
      iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@Sgenh1") as %Hlookup.
      apply (f_equal ((!!) 0)) in HstCL.
      rewrite !lookup_drop !Nat.add_0_r -omo_write_op_length in HstCL.
      rewrite list_lookup_fmap in HstCL.
      rewrite Hlookup -lookup_omo_wr_event in HstCL.
      eapply lookup_omo_inj in Heidx2; try done.
      subst eidx2 gen1 gen2.
      rewrite LENCL' LENCLh. iPureIntro. rewrite omo_write_op_length /=. lia. }

  iAssert (⌜ (length CL3' = length omoh3 + length (tst :: st'))%nat ⌝)%I with "[-]" as %HCL3'LEN.
  { rewrite -omo_write_op_length in LENCLh. rewrite LENCLh in LENCL3'. rewrite LENCL3'.
    have LE1 : gen1 ≤ gen_of eidx3 by done.
    have LE2 : gen_of eidx3 ≤ gen by done.
    specialize (LEst _ _ _ _ Hst3 Hstgen LE1 LE2) as [_ EQlenst]. rewrite EQlenst LENCL'.
    replace ((length CL0 `max` (length omoh3 + length st3)) `max` (length omoh3 + 1))
      with ((length omoh3 + length st3) `max` ((length CL0) `max` (length omoh3 + 1))) by lia.
    have MAXeq : ∀ (a b : nat), a `max` b = a + (b - a) by intros; lia.
    rewrite (MAXeq (length omoh3 + length st3)). iPureIntro. lia. }

  have bLeV0V3 : bool_decide (V0 ⊑ V3) by eapply bool_decide_unpack; eauto.
  set deqId := length E3.
  set Mdeq := {[deqId; ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M'' ∪ M' ∪ M.
  set egV' := mkOmoEvent (Deq zl2) V3 Mdeq.
  set E3' := E3 ++ [egV'].
  set omo3' := omo_insert_w omo3 (gen + 1) deqId [].
  have SubE3E3' : E3 ⊑ E3' by apply prefix_app_r.

  iAssert (⌜ OmoUBgen omo3 ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M'') gen ⌝)%I
    with "[-]" as %MAXgenp1.
  { iDestruct (OmoUB_into_gen with "M●3 MAXgen_ninfo2") as %MAXgen; [done|].
    apply (OmoUBgen_mono _ _ (gen_of eidx2) gen) in MAXgen; [|lia]. done. }

  iAssert (⌜ OmoUBgen omo3 M' gen ⌝)%I with "[-]" as %MAXgenp2.
  { iDestruct (OmoUB_into_gen with "M●3 MAXgen_deqid3'") as %MAXgen; [done|].
    apply (OmoUBgen_mono _ _ (gen_of (wr_event (gen_of eidx3))) gen)
      in MAXgen; [|simpl;lia]. done. }

  iAssert (⌜ OmoUBgen omo3 M gen ⌝)%I with "[-]" as %MAXgenp3.
  { have [e He] : is_Some (omo_write_op omo3 !! gen).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstgen as LT.
      by rewrite -omo_write_op_length (omo_stlist_length _ _ _ OMO_GOOD3). }
    rewrite -lookup_omo_wr_event in He.
    eapply lookup_omo_event_valid in He as HeV; [|done]. destruct HeV as [eV HeV].

    iIntros "%e' %e'M". iDestruct (OmoAuth_wf with "M●3") as %[OMO_GOOD _].
    iDestruct (OmoAuth_OmoEview with "M●3 M◯") as %MIncl.
    apply MIncl in e'M as HeV'. eapply lookup_omo_surjective in HeV' as Heidx'; [|done]. destruct Heidx' as [eidx' Heidx'].
    destruct HeV' as [eV' HeV']. iDestruct (big_sepL_lookup with "AllEvents3") as "e'Info"; [exact HeV'|].

    iAssert (⌜ (∀ z, eV'.(type) ≠ Enq z) → gen_of eidx' ≤ gen ⌝)%I with "[-]" as %condLE.
    { iIntros "%NEnq".
      iAssert (∃ e'' eh' eh'', OmoHb γg γh e' eh' ∗ OmoEq γg e' e'' ∗ OmoEq γh eh' eh'' ∗
        OmoCW γg γh e'' eh'' ∗ CWMonoValid γm e'')%I
        with "[-]" as (???) "(#e'⊒eh' & #e'=e'' & #eh'=eh'' & #e''↦eh'' & #MONO✓e'')".
      { destruct (eV'.(type)); try done. by specialize (NEnq v). }
      iDestruct (OmoHb_HbIncluded with "e'⊒eh' M⊢Mh'") as %eh'Mh'; [done|].
      iDestruct (big_sepS_elem_of with "MAXgen_eh3") as "#eh'≤eh3"; [exact eh'Mh'|].
      rewrite -lookup_omo_wr_event in Eqgenh3.
      iDestruct (CWMono_acc with "MONO3 MONO✓e'' MONO✓deqid3 e''↦eh'' deqid3↦eh3 []") as "#e''≤deqid3".
      { by iApply OmoEq_Le_trans; first iApply OmoEq_sym. }
      iDestruct (OmoEq_Le_trans with "e'=e'' e''≤deqid3") as "e'≤deqid3".
      iDestruct (OmoLe_Le with "M●3 e'≤deqid3") as %LE; try done. iPureIntro. simpl in LE. lia. }

    iExists eidx'. iSplit; [done|].
    destruct (eV'.(type)) eqn:HeV'EV; try (iPureIntro; by apply condLE).
    iDestruct "M_CL0" as "[M_CL0 M_CL0']".
    iDestruct (big_sepS_elem_of with "M_CL0'") as (eV'') "[e'✓eV'' HeV'']"; [exact e'M|].
    iDestruct (OmoAuth_OmoEinfo with "M●3 e'✓eV''") as %HeV''.
    rewrite HeV' in HeV''. inversion HeV''. subst eV''. clear HeV''.
    rewrite HeV'EV. iDestruct "HeV''" as %e'CL0.
    rewrite elem_of_list_lookup in e'CL0. destruct e'CL0 as [idx He'].
    rewrite !list_lookup_fmap in He'.
    destruct (CL0 !! idx) eqn:Hidx; [|done]. rename n into ninfo.
    inversion He'. subst e'.
    iDestruct (mono_list_auth_lb_valid with "CL●3 CL◯0") as %[_ SubCL0CL3].
    rewrite last_lookup' in HninfoL.
    eapply prefix_lookup_Some in Hidx as Hidx', HninfoL; try exact SubCL0CL3.
    iDestruct (gen_le_enq_enq _ _ _ _ _ _ _ _ eidx' eidxL idx (length CL0 - 1)%nat
      with "AllPrevLinks3 M●3 CL●3") as %?; try done;
      [apply lookup_lt_Some in Hidx; lia|iPureIntro; lia]. }

  eapply OmoUBgen_union in MAXgenp2 as MAXgenp2'; [|exact MAXgenp1].
  eapply OmoUBgen_union in MAXgenp2' as MAXgen; [|exact MAXgenp3].

  iAssert (∀ len, ∃ stlist3', ⌜ interp_omo E3' ((deqId, []) :: take len (drop (gen + 1) omo3)) (tst :: st') stlist3'
    ∧ stlist3' !! 0 = Some st' ⌝)%I with "[M●3]" as %Hgengood.
  { iIntros "%len". iInduction len as [|] "IH".
    - iPureIntro. exists ([] ++ [st']). split; [|done]. rewrite -(app_nil_l [(deqId, [])]).
      apply (interp_omo_snoc E3' _ _ egV' _ _
        ((ninfo2.(enq_eid), zl2, eVenq2.(sync), eVenq2.(eview)) :: st')).
      split_and!; try done.
      + subst E3' deqId. by rewrite lookup_app_1_eq.
      + constructor.
      + subst deqId egV' Mdeq. constructor; try done; simpl; [lia|solve_lat|set_solver-].
    - iDestruct ("IH" with "M●3") as %[stlist3' [IH IHst']].
      destruct (le_lt_dec (length (drop (gen + 1) omo3)) len) as [LE|LT].
      { rewrite take_ge in IH; [|done]. iExists stlist3'. iPureIntro. rewrite take_ge; [|lia]. done. }
      have [ees Hlast] : is_Some ((drop (gen + 1) omo3) !! len) by rewrite lookup_lt_is_Some.
      destruct ees as [e es]. rewrite (take_S_r _ _ (e, es)); [|done]. rewrite lookup_drop in Hlast.
      specialize (omo_gen_info _ _ _ _ _ _ OMO_GOOD3 Hlast) as
        (eV & eeVs & st & EID_MATCH & EEVS_VALID & E3e & Lookup_stlist3 & Interp & ES).

      have [stp Hstp] : is_Some (stlist3 !! (gen + len)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Lookup_stlist3. lia. }
      have STEP : step e eV stp st.
      { eapply omo_write_op_step; try done; replace (gen + len + 1) with (gen + 1 + len) by lia; try done.
        rewrite list_lookup_omo_destruct in Hlast. by destruct Hlast as [? _]. }

      inversion STEP.
      + apply interp_omo_length in IH as IHlen.
        have [stl Hstl] : is_Some (last stlist3') by rewrite last_is_Some; destruct stlist3'.
        destruct es as [|e' es']; last first.
        { (* es ≠ []: contradiction *)
          have LE2 : gen ≤ gen + 1 + len by lia.
          rewrite Forall_lookup in ES.
          have Lookup : (e' :: es') !! 0 = Some e' by done.
          specialize (ES _ _ Lookup) as [eV' (E3e' & STEP' & _)].
          inversion STEP'.
          - exfalso. apply (f_equal length) in H6. rewrite app_length /= in H6. lia.
          - exfalso. apply (f_equal length) in H6. rewrite cons_length /= in H6. lia.
          - exfalso. subst. apply (f_equal length) in H5. rewrite app_length /= in H5. lia. }

        iPureIntro. exists (stlist3' ++ [stl ++ [(e, v, eV.(sync), eV.(eview))]]).
        replace ((deqId, []) :: take len (drop (gen + 1) omo3) ++ [(e, [])])
          with (((deqId, []) :: take len (drop (gen + 1) omo3)) ++ [(e, [])]); last first.
        { clear. by simplify_list_eq. }
        split; last first. { rewrite lookup_app_l; [done|]. destruct stlist3'; try done. simpl. lia. }

        eapply (interp_omo_snoc _ _ _ eV _ _ stl). split_and!; try done.
        * subst E3'. rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in E3e.
        * by rewrite last_cons Hstl.
        * by apply queue_step_Enq.
      + iDestruct (big_sepL_lookup _ _ (gen + len - gen1) with "AllEnqs") as (eV' z) "[#e✓eV' %EV]".
        { rewrite lookup_drop. replace (gen1 + 1 + (gen + len - gen1)) with (gen + 1 + len) by lia.
          rewrite list_lookup_omo_destruct in Hlast. by destruct Hlast as [? _]. }
        iDestruct (OmoAuth_OmoEinfo with "M●3 e✓eV'") as %HeV'.
        rewrite /= E3e in HeV'. inversion HeV'. subst eV'. by rewrite DEQ in EV.
      + subst. have LE2 : gen ≤ gen + len by lia.
        specialize (LEst _ _ _ _ Hstgen Hstp LEgen1gen LE2) as [LEst' _].
        apply prefix_length in LEst'. simpl in LEst'. lia. }

  specialize (Hgengood (length (drop (gen + 1) omo3))) as [stlist3' [Hstlist3' Hhdstlist3']].
  rewrite take_ge in Hstlist3'; [|done].

  iMod "AU" as (????) "[>M●3' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●3 M●3'") as %(<- & <- & <- & <-).
  iCombine "M●3 M●3'" as "M●3".
  iDestruct (OmoSnapStates_get with "M●3") as "#STLIST3◯".
  iMod (OmoAuth_insert with "M●3 M◯3'' WCOMMIT []") as (γs3') "(M●3 & #M◯3''' & #deqId↦ehn3 & #deqId✓egV' & WCOMMIT)".
  { iPureIntro. split_and!; try done; subst egV' Mdeq deqId; simpl; try done; [set_solver-|].
    replace (M ∪ M' ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M''))
      with (M ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M'' ∪ M')) by set_solver-. done. }
  iMod (OmoHb_new_1 with "M●3 deqId✓egV' ehn3✓eVhn3") as "[M●3 #deqId⊒ehn3]";
    [rewrite eVhn3SYNC;solve_lat|].
  iDestruct (OmoHbToken_finish with "M●3") as "[M●3 M●3']".

  iDestruct (OmoLt_get _ _ _ _ _ _ eidx3 (wr_event (gen + 1)) with "M●3") as "#deqid3<deqId".
  { have Lookup : lookup_omo (take (gen1 + 1) omo3) eidx3 = Some deqid3 by rewrite lookup_omo_take; [done|lia].
    apply (omo_prefix_lookup_Some _ omo3') in Lookup; [done|].
    apply omo_insert_w_prefix; [apply omo_prefix_take|].
    rewrite take_length Nat.min_l; [lia|].
    apply lookup_omo_lt_Some in Heidx3. subst gen1. lia. }
  { have EQ : length (take (gen + 1) (omo_write_op omo3)) = gen + 1.
    { rewrite take_length -omo_write_op_length.
      apply lookup_lt_Some in Hstgen. rewrite -(omo_stlist_length _ _ _ OMO_GOOD3) in Hstgen. lia. }
    rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r; [|lia].
    rewrite EQ. replace (gen + 1 - (gen + 1)) with 0 by lia. done. } { simpl. lia. }
  iDestruct (OmoLe_get_from_Lt with "deqid3<deqId") as "deqid3≤deqId".
  iMod (@CWMono_insert_last loc_event _ _ _ _ (wr_event (length omoh3 - 1)%nat) _ _ _ _ _ _ omoh3
    with "MONO3 [Mh●3] MONO✓deqid3 deqid3↦eh3 deqId↦ehn3 deqid3≤deqId")
    as "(MONO3 & #MONO✓deqId & Mh●3)"; [|done|subst omoh3';iFrame|..].
  { rewrite lookup_omo_wr_event -Hgenh3' last_lookup -omo_write_op_length.
    replace (Init.Nat.pred (length omoh3)) with (length omoh3 - 1)%nat by lia. done. }

  iDestruct ("AllNodesClose" with "[Ml1● Hgenh3 RESninfo3]") as "AllNodes3".
  { repeat iExists _. iFrame "Ml1● Hgenh3 RESninfo3 ninfo1✓eVenq1 Fieldl3". }

  have HdeqId : lookup_omo (omo_insert_w omo3 (gen + 1) (length E3) []) (wr_event (gen + 1))
                = Some (length E3).
  { rewrite lookup_omo_wr_event omo_insert_w_write_op.
    have EQ : length (take (gen + 1) (omo_write_op omo3)) = gen + 1.
    { rewrite take_length.
      have ? : gen + 1 ≤ length (omo_write_op omo3); [|lia].
      rewrite -omo_write_op_length. apply lookup_lt_Some in Hstgen.
      rewrite -(omo_stlist_length _ _ _ OMO_GOOD3) in Hstgen. lia. }
    rewrite lookup_app_r; [|lia].
    rewrite EQ. replace (gen + 1 - (gen + 1)) with 0 by lia. done. }

  iDestruct (OmoSnap_get _ _ _ _ _ _ _ (wr_event (gen + 1)) (gen + 1)
    with "M●3") as "#deqId↪st'"; try done.
  { have EQ : length (take (gen + 1) stlist3) = gen + 1.
    { rewrite take_length. apply lookup_lt_Some in Hstgen as LT.
      clear -LT. apply PeanoNat.Nat.min_l.
      have COMP : ∀ (a b : nat), a < b → a + 1 ≤ b by lia. by apply COMP. }
    rewrite lookup_app_r; [|lia]. rewrite EQ.
    replace (gen + 1 - (gen + 1)) with 0 by lia. done. }

  iAssert (@{V3} OmoEview ninfo2.(γ_link) {[0]})%I with "[-]" as "#Ml3n◯".
  { iDestruct (big_sepL_lookup with "AllNodes3") as "H"; [exact HCL3Sgenh1|].
    iDestruct "H" as (????) "(_ & _ & RES & _)".
    iDestruct "RES" as "(_ & _ & _ & _ & [H _])".
    iFrame "H". }

  iAssert (AllHeadMsg γg γh γs3' γcl γm (omo_write_op omoh3'))%I with "[-]" as "#AllHeadMsg3'".
  { subst omoh3'. rewrite omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
    - iApply big_sepL_forall. iIntros "%genh %eh %Lookup".
      iDestruct (big_sepL_lookup with "AllHeadMsg3") as "ehInfo"; [exact Lookup|].
      iDestruct "ehInfo" as (??????) "(eh✓eVh & deqid↦eh & MONO✓deqid & ninfo≤deqid & deqid↪st & RES)".
      iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event genh) (wr_event (length omoh3 - 1))
        with "Mh●3") as "#eh≤eh3".
      { rewrite lookup_omo_wr_event omo_append_w_write_op lookup_app_l; [done|].
        by apply lookup_lt_Some in Lookup. }
      { rewrite lookup_omo_wr_event omo_append_w_write_op lookup_app_l; [done|].
        by apply lookup_lt_Some in Eqgenh3. }
      { simpl. apply lookup_lt_Some in Lookup. rewrite -omo_write_op_length in Lookup. lia. }
      iDestruct (CWMono_acc with "MONO3 MONO✓deqid MONO✓deqid3 deqid↦eh deqid3↦eh3 eh≤eh3") as "#deqid≤deqid3".
      iDestruct (OmoLe_Lt_trans with "deqid≤deqid3 deqid3<deqId") as "deqid<deqId".
      iDestruct (OmoAuth_OmoCW_l' with "M●3 deqid↦eh") as %[eidx Heidx].
      iDestruct (OmoLt_Lt with "M●3 deqid<deqId") as %LT; try done.
      have Heidx' : lookup_omo omo3 eidx = Some deqid.
      { have NEQ : eidx ≠ wr_event (gen + 1) by unfold not; intros; subst; simpl in *; lia.
        have LEgen : gen + 1 ≤ length omo3.
        { apply lookup_lt_Some in Hstgen. rewrite -(omo_stlist_length _ _ _ OMO_GOOD3) in Hstgen. lia. }
        specialize (lookup_omo_before_insert_w _ _ _ _ _ Heidx NEQ LEgen) as [eidx' [Heidx' CASE]].
        rewrite decide_True in CASE; [|done]. by subst eidx'. }
      iDestruct (OmoSnapStates_OmoSnap with "STLIST3◯ deqid↪st") as %Hstlist3; [exact Heidx'|].
      iDestruct (OmoSnap_get _ _ _ _ _ _ _ eidx (gen_of eidx) with "M●3") as "#deqid↪st'"; try done.
      { rewrite lookup_app_l; [by rewrite lookup_take|].
        rewrite take_length. apply lookup_lt_Some in Hstlist3. simpl in *. lia. }
      repeat iExists _. iFrame "eh✓eVh deqid↦eh RES MONO✓deqid ninfo≤deqid deqid↪st'".
    - iAssert (∃ Ml2, OmoAuth γg γs3' (1/2)%Qp (E3 ++ [egV']) omo3' (take (gen + 1) stlist3 ++ stlist3') _ ∗
                      ⎡mono_list_auth_own γcl 1 CL3⎤ ∗ AllNodes N γg γcl CL3 ∗ @{V3} OmoEview ninfo2.(γ_link) Ml2 ∗
                      match st' with
                      | [] => emp
                      | _ => ∃ el omol2, OmoSnapOmo ninfo2.(γ_link) ninfo2.(γs_link) omol2 ∗
                          ⌜ omo_write_op omol2 = [0; el] ∧ Ml2 = {[0; el]}
                          ∧ is_Some (CL3 !! (length (omo_write_op omoh3) + 1)%nat) ⌝
                      end)%I with "[M●3 CL●3 AllNodes3]" as (Ml2 ) "(M●3 & CL●3 & AllNodes3 & #Ml2◯' & Hst')".
      { destruct st'.
        { iExists {[0]}. iFrame "M●3 CL●3 AllNodes3 Ml3n◯". }
        specialize (Hstdropdrop _ _ LEgen1gen Hstgen).
        apply (f_equal ((!!) 1)) in Hstdropdrop.
        rewrite lookup_drop /= in Hstdropdrop. symmetry in Hstdropdrop. clear HninfoL.
        have [ninfo Hninfo] : is_Some (CL3 !! (length omoh3 + 1)).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstdropdrop. rewrite !fmap_length in Hstdropdrop. done. }
        iDestruct (big_sepL_lookup with "AllPrevLinks3") as "Info"; [exact Hninfo|].
        replace (length omoh3 + 1) with (S (length omoh3)) by lia.
        iDestruct "Info" as (??) "(CL@Sgenh3' & _ & OMOl'◯ & %LEN)".

        iDestruct (mono_list_idx_agree with "CL@Sgenh1 CL@Sgenh3'") as %<-. iClear "CL@Sgenh3'".
        iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[Inner Close]"; [exact HCL3Sgenh1|].
        iDestruct "Inner" as (????) "(Ml2● & H1 & H2 & #Field & H3)".
        iDestruct (OmoAuth_OmoSnapOmo with "Ml2● OMOl'◯") as %[_ LEwr].
        iPoseProof "Field" as (?) "(_ & _ & [%EQ|CASE2])".
        { apply prefix_length in LEwr. rewrite EQ -omo_write_op_length LEN /= in LEwr. lia. }
        iDestruct "CASE2" as (?????) "((%Hwr & _ & _) & CL@SSgenh3 & _ &
          enqid'✓eVenq' & %LeeVenq'V' & _ & _ & Ml2◯')".

        iDestruct (mono_list_auth_lb_valid with "CL●3 CL3'◯") as %[_ SubCL3'CL3].
        iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@SSgenh3") as %Hlookup'.
        iDestruct "M'''_CL3'" as "[M'''_CL3' _]".
        iDestruct (big_sepL_lookup _ _ (length omoh3 + 1) with "M'''_CL3'") as %INCL.
        { eapply (prefix_lookup_inv CL3') in Hlookup'; try done.
          rewrite lookup_lt_is_Some HCL3'LEN /=. apply lookup_lt_Some in Hlookup'. lia. }
        iDestruct (OmoEinfo_OmoEview_obj with "enqid'✓eVenq' M◯3'''") as %LE; [clear -INCL; set_solver|].
        iDestruct (view_at_mono_2 _ V3 with "Ml2◯'") as "#Ml2◯''"; [solve_lat|].
        iDestruct (OmoSnapOmo_get with "Ml2●") as "#OMOl2◯".
        iDestruct ("Close" with "[-M●3 CL●3]") as "AllNodes3". { repeat iExists _. by iFrame. }
        iExists {[el;0]}. iFrame "M●3 CL●3 AllNodes3 Ml2◯''". iExists el,omol0. iFrame "OMOl2◯".
        iPureIntro. split_and!; try done.
        - set_solver-.
        - rewrite lookup_lt_is_Some -omo_write_op_length. apply lookup_lt_Some in Hlookup'. done. }

      iDestruct (OmoLe_get _ _ _ _ _ _ eidx2 _ ninfo2.(enq_eid) deqId with "M●3") as "#ninfo2≤deqId".
      { have Lookup : lookup_omo (take (gen2 + 1) omo3) eidx2 = Some ninfo2.(enq_eid)
          by subst; rewrite lookup_omo_take; [|lia].
        apply (omo_prefix_lookup_Some _ (omo_insert_w omo3 (gen + 1) (length E3) [])) in Lookup; [done|].
        apply omo_insert_w_prefix; [apply omo_prefix_take|].
        rewrite take_length Nat.min_l; [lia|].
        apply lookup_omo_lt_Some in Heidx2. subst gen2. lia. }
      { done. } { subst gen2. simpl. lia. }
      iExists deqId,eVhn3,ninfo2,Vw3,st',Ml2.
      (* iExists deqId,eVhn3,enqid2,γl2,γsl2,#zl2,l2,V3. iExists st',Ml2. *)
      rewrite -omo_write_op_length. iFrame "#". iSplit. { iPureIntro. rewrite eVhn3EV. split; [done|]. solve_lat. }
      destruct st'; [done|].
      iDestruct "Hst'" as (el omol2) "[#OMOl2◯ (%Homol2 & %HMl2 & [%ninfo' %Hninfo'])]".
      iDestruct (mono_list_lb_own_get with "CL●3") as "#CL◯3".
      iDestruct (@mono_list_idx_own_get _ _ _ γcl CL3 (length omoh3 + 1) with "CL◯3") as "{CL◯3}CL◯3"; [done|].
      repeat iExists _. iFrame "OMOl2◯ CL◯3". iPureIntro. split_and!; [|done]. subst Ml2. set_solver-. }

  iDestruct (OmoUB_from_gen with "M●3") as "#MAXgen_deqId".
  { done. } { eapply (OmoUBgen_insert_w _ _ gen (gen + 1)) in MAXgen; [done|lia]. } { simpl. lia. }
  iAssert (HeadLastMsg γg γh γs3' γcl (omo_write_op omo3') (omo_write_op omoh3') CL3)%I with "[]" as "HeadLastMsg3".
  { iExists (length Eh3),deqId,st',(gen + 1),CL3',eVhn3,_. rewrite eVhn3EV /=.
    replace (M ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M'' ∪ M'))
      with (M ∪ M' ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M'')) by set_solver-.
    iFrame "M◯3'' MAXgen_deqId M'''_CL3' deqId↦ehn3 ehn3✓eVhn3 CL3'◯ deqId↪st'".
    iSplitR; last iSplitR.
    - iPureIntro. subst omoh3'.
      rewrite HCL3'LEN omo_append_w_write_op app_length cons_length omo_write_op_length /=. lia.
    - iPureIntro. split_and!; try done; subst omoh3'.
      + by rewrite omo_append_w_write_op last_app.
      + specialize (Hstdropdrop _ _ LEgen1gen Hstgen). subst omo3'.
        rewrite omo_append_w_write_op omo_insert_w_write_op app_length -omo_write_op_length /=.
        have EQ : take (gen + 1) (omo_write_op omo3) ++ deqId :: drop (gen + 1) (omo_write_op omo3) =
                  (take (gen + 1) (omo_write_op omo3) ++ [deqId]) ++ drop (gen + 1) (omo_write_op omo3)
        by clear; simplify_list_eq.
        rewrite EQ. clear EQ.
        have EQ : gen + 1 + 1 = length (take (gen + 1) (omo_write_op omo3) ++ [deqId]).
        { rewrite app_length take_length /= Nat.min_l; [done|].
          rewrite -omo_write_op_length. apply lookup_lt_Some in Hstgen.
          rewrite -(omo_stlist_length _ _ _ OMO_GOOD3) in Hstgen. lia. }
        rewrite EQ drop_app_length. clear EQ.
        have EQ : (enq_eid <$> CL3) !! (length omoh3) = Some ninfo2.(enq_eid).
        { apply (f_equal ((!!) 0)) in Hstdropdrop. by rewrite lookup_drop Nat.add_0_r /= in Hstdropdrop. }
        rewrite (drop_S (enq_eid <$> CL3) tst.1.1.1) in Hstdropdrop; [|done].
        clear -Hstdropdrop. simplify_list_eq.
        replace (S (length omoh3)) with (length omoh3 + 1) in Hstdropdrop by lia. done.
    - iDestruct ("Hst3n" $! gen (tst :: st') with "[] []") as "Hst3n'"; try done.
      rewrite (big_sepL_forall _ st'). iIntros "%gen' %state %Hstate".
      iDestruct (big_sepL_lookup _ _ (gen' + 1) with "Hst3n'") as (???) "(H1 & H2 & H3)".
      { replace (gen' + 1) with (S gen') by lia. by rewrite lookup_cons. }
      replace (length (omo_write_op omoh3) + (gen' + 1))
        with (length (omo_write_op omoh3') + gen'); last first.
      { subst omoh3'. rewrite omo_append_w_write_op app_length /=. lia. }
      repeat iExists _. iFrame "#". }

  iAssert (HeadSeenTail γh γt γst (omo_write_op omoh3'))%I with "[-]" as "#HeadSeenTail3'".
  { rewrite Homoh3' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "HeadSeenTail3".
    repeat iExists _. iFrame "ehn3✓eVhn3 omot2'◯". iSplitL; last first.
    { iPureIntro. rewrite eVhn3EV. split_and!; try done. rewrite -omo_write_op_length. lia. }
    simpl. iFrame "⊒et2@V2'". }

  iDestruct (big_sepS_subseteq _ _ M with "MAXgen_deqId") as "MAXdeqId"; [set_solver-|].
  iMod ("Commit" $! zl2 V3 (Deq zl2) γs3' (E3 ++ [egV']) _ _ Mdeq with "[M●3' WCOMMIT]") as "HΦ".
  { do 2 (rewrite decide_False; [|lia]). iFrame "⊒V3 M●3' WCOMMIT MAXdeqId". iSplit.
    - repeat iExists _.
      iDestruct (eView_Enq_exact_insert_nonenq with "M'''_CL3' deqId✓egV'")
        as "#M'''_CL3''"; try by subst egV'.
      have EQ : Mdeq = {[length E3]} ∪ (M ∪ M' ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ M'')) by set_solver-.
      rewrite -!EQ. iFrame "QInfo QInv M◯3''' M'''_CL3'' ⊒Vb@V0' Iγih Iγit".
      iFrame "CL3'◯ Mh◯@V0' Mt◯@V0'". iPureIntro.
      destruct CL3'; [|done]. rewrite cons_length /= in HCL3'LEN. lia.
    - iPureIntro. split_and!; try done; [set_solver-|lia|]. by eexists. }

  (* Get accessor to the data field of `ninfo2` *)
  iAssert (AllNodes N γg γcl CL3 ∗ NodeResource N (length omoh3) ninfo2 ∗ ⌜ ninfo2.(data_val) = #zl2 ⌝)%I
    with "[AllNodes3]" as "(AllNodes3 & RESninfo2 & %DVninfo2)".
  { iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[H AllNodes3]"; [exact HCL3Sgenh1|].
    iDestruct "H" as (????) "(H1 & H2 & RES & H3 & %H)".
    iDestruct (NodeResource_dup with "RES") as "[RES RES']". iFrame "RES'".
    iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 H2") as %<-. iClear "H2".
    destruct H as (? & DV & eVenq2EV' & _).
    rewrite eVenq2EV in eVenq2EV'. inversion eVenq2EV'. subst x. clear eVenq2EV'.
    iSplitL; [|iPureIntro; done]. iApply "AllNodes3".
    repeat iExists _. iFrame "H1 ninfo2✓eVenq2 H3 RES". iPureIntro. eexists. split_and!; try done. }

  iMod ("Hclose" with "[-HΦ RESninfo2]") as "_".
  { repeat iExists _. iFrame "QInfo". iFrame. subst omoh3'.
    iFrame "AllPrevLinks3 AllHeadMsg3' HeadLastMsg3 AllTailMsg3 EnqSeen3 HeadSeenTail3'".
    iSplitL; [iExists _;iFrame|]. iSplitL; [|iPureIntro; done].
    iNext. iApply big_sepL_snoc. iFrame "AllEvents3". repeat iExists _.
    iFrame "deqId⊒ehn3 deqId↦ehn3 MONO✓deqId".
    by iSplit; [iApply OmoEq_get_from_Einfo|iApply (@OmoEq_get_from_Einfo loc_event)]. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat).

  (* Non-atomically read the data field *)
  iDestruct "RESninfo2" as "(_ & #Inv & _ & [% Acc] & [_ #Seen@ninfo2])".
  have ? : ninfo2.(base_view) ⊑ V3 by solve_lat.
  iDestruct (view_at_mono_2 _ V3 with "Acc") as "Acc"; [done|].
  iDestruct (view_at_mono_2 _ V3 with "Seen@ninfo2") as "Seen@V3"; [done|].
  iDestruct (view_at_elim with "⊒V3 Acc") as "Acc".
  iDestruct (view_at_elim with "⊒V3 Seen@V3") as "Seen".

  iMod (view_inv_acc_base' with "[$Inv $Acc]") as "[Acc H]"; [solve_ndisj|].
  iDestruct "H" as (Vbpts) "[Pts Close]".
  iDestruct (view_join_elim' with "Pts ⊒V3") as (V3') "(#⊒V3' & %LeV3V3' & Pts)".
  rewrite view_at_later. iDestruct "Pts" as ">Pts".

  wp_apply (ROSeen_read_non_atomic with "[$Pts $Seen $⊒V3']"); [solve_ndisj|].
  iIntros (V4) "([_ %Le] & #⊒V4 & Pts)".

  (* Close the view_inv *)
  iDestruct "Close" as "[H _]".
  iMod ("H" with "Acc [Pts]") as "_".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[Pts] ⊒V4"). iFrame "Pts". }

  iModIntro. rewrite DVninfo2. by iApply "HΦ".
Qed.

Lemma dequeue_spec :
  dequeue_spec' dequeue QueueLocal QueueInv.
Proof.
  intros N DISJ q tid γg M0 V0. iIntros "#⊒V0 #M◯0" (Φ) "AU".
  iLöb as "IH". wp_lam.
  awp_apply (try_deq_spec with "⊒V0 M◯0"); [eauto..|].
  iApply (aacc_aupd with "AU"); [done|].
  iIntros (γs E omo stlist) "QInv".
  iAaccIntro with "QInv"; [eauto with iFrame|].
  iIntros (z V1 deq γs' E' omo' stlist' M1) "(⊒V1 & QInv & ⊒M1@V1 & CASE) !>".

  destruct (decide (z = (-1)%Z)) as [->|NEQ].
  - iLeft. iDestruct "CASE" as %(-> & -> & -> & -> & ->). iFrame. iIntros "AU !> _". wp_pures.
    rewrite bool_decide_false; [|lia]. by iApply ("IH" with "AU").
  - iRight. iDestruct "CASE" as "((%HE' & %LeV0V1 & %SubM0M1) & MAX & CASE)".
    iExists z,V1,deq,γs',omo',stlist',M1. subst E'.
    iAssert (⌜ (0 ≤ z)%Z ⌝)%I with "[-]" as %LE.
    { destruct (decide (z = 0%Z)) as [->|NEz0]; [iPureIntro; lia|].
      iDestruct "CASE" as "[[%GZ _] _]". iPureIntro. lia. }
    iFrame. iSplit; [done|]. iIntros "HΦ !> _". wp_pures. rewrite bool_decide_true; [|lia]. wp_pures. by iApply "HΦ".
Qed.

End msqueue.

Definition msqueue_impl_composition `{!noprolG Σ, !atomicG Σ, !msqueueG Σ}
  : queue_spec Σ := {|
    spec_composition.QueueInv_Linearizable := QueueInv_Linearizable_instance;
    spec_composition.QueueInv_OmoAuth_acc := QueueInv_OmoAuth_acc_instance;
    spec_composition.QueueLocal_OmoEview := QueueLocal_OmoEview_instance;
    spec_composition.QueueLocal_Persistent := QueueLocal_persistent;
    spec_composition.new_queue_spec := new_queue_spec;
    spec_composition.try_enq_spec := try_enq_spec;
    spec_composition.enqueue_spec := enqueue_spec;
    spec_composition.try_deq_spec := try_deq_spec;
    spec_composition.dequeue_spec := dequeue_spec;
  |}.
