From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.base_logic Require Import lib.mono_nat.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.examples.logic Require Import mono_list.
From gpfsl.logic Require Import logatom atomics invariants readonly_ptsto.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import map_seq loc_helper.
From gpfsl.examples.queue Require Import spec_rcu code_ms_rcu.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From gpfsl.examples.smr Require Import rcu.traversal_spec.

Require Import iris.prelude.options.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

#[local] Notation link := 0%nat (only parsing).
#[local] Notation data := 1%nat (only parsing).
#[local] Notation head := 0%nat (only parsing).
#[local] Notation tail := 1%nat (only parsing).
#[local] Notation null := 0%nat (only parsing).

(** Namespace for our internal invariant. See `QueueInternalInv`. *)
Definition msqN (N : namespace) := N .@ "msq".

Record node_info_type :=
  mkNodeInfo {
    enq_eid : event_id;
    γ_link : gname;
    γs_link : gname;
    γ_data : gname;
    data_val : val;
    node_loc : loc;
    node_aid : aid;
    base_view : view
  }.
Local Instance node_info_type_inhabited : Inhabited node_info_type :=
  populate (mkNodeInfo inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant).
Local Instance node_info_type_dec_eq : EqDecision node_info_type.
Proof. solve_decision. Qed.
Local Instance node_info_type_countable : Countable node_info_type.
Proof.
  apply (inj_countable'
    (λ o, encode (o.(enq_eid), o.(γ_link), o.(γs_link), o.(γ_data), o.(data_val),
                  o.(node_loc), o.(node_aid), o.(base_view)))
    (λ x,
        match decode x with
        | Some x =>
          mkNodeInfo x.1.1.1.1.1.1.1 x.1.1.1.1.1.1.2 x.1.1.1.1.1.2 x.1.1.1.1.2
            x.1.1.1.2 x.1.1.2 x.1.2 x.2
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
  #[local] ms_roptsG :: ro_ptstoG Σ;
  #[local] ms_agreeG :: mono_listG (gname * gname * gname * gname *
    gname * gname * gname * loc * loc * loc * positive * positive * view) Σ
}.

Definition msqueueΣ : gFunctors := #[
  omoGeneralΣ;
  omoSpecificΣ qevent queue_state;
  appendOnlyLocΣ;
  mono_listΣ node_info_type;
  ro_ptstoΣ;
  mono_listΣ (gname * gname * gname * gname * gname * gname * gname *
    loc * loc * loc * positive * positive * view)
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
  (γh γt γs γsh γst γcl γl γsl γm γi γih γit γid γrdom γa γma : gname)
  (e et : event_id) (qh qt lrdom : loc) (aidh aidt : aid)
  (es : list event_id)
  (ninfo : node_info_type)
  (nidx : nat)
  (CL : list node_info_type).

Hypothesis (N rcuN : namespace).
Hypothesis (DISJ_N_rcuN : N ## rcuN).
Hypothesis (DISJ_N_histN : N ## histN).
Hypothesis (DISJ_rcuN_histN : rcuN ## histN).
Hypothesis (rcu : rcu_traversal_spec Σ rcuN).

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* Observation of a message strictly later than `gen`th generation *)
Definition SeenNextMsg γl γsl gen : vProp :=
  ∃ omo e eidx,
    OmoSnapOmo γl γsl omo ∗
    OmoEview γl {[e]} ∗
    ⌜ lookup_omo omo eidx = Some e ∧ gen < gen_of eidx ⌝.

(* Protected resource by the Hazard pointers scheme: points-to resources *)
Definition ms_protected_res γcl (l : loc) (a : aid) : vProp :=
  ∃ gen ninfo,
    ⎡mono_list_idx_own γcl gen ninfo⎤ ∗ ⌜ ninfo.(node_aid) = a ⌝ ∗
    (* Needed to transform append_only_loc into na points-to resource *)
    ⎡ hist_inv ⎤ ∗

    (* Next field *)
    append_only_loc (l >> link) ninfo.(γ_link) ∅ cas_only ∗

    (* Data field *)
    (l >> data) ro↦{ninfo.(γ_data)} ninfo.(data_val).

(* Node type of normal nodes *)
Program Definition ms_node_type γcl : smr.common.type Σ := {|
  ty_res := ms_protected_res γcl;
  ty_unlinked := (λ _ _, emp)%I; (* We don't need unlink condition here *)
  ty_size := 2;
|}.
Next Obligation.
  intros. iIntros "RES".

  iDestruct "RES" as (??) "(_ & _ & #HInv & l↦ & l₁↦)".
  iMod (append_only_loc_to_na_without_OmoAuth with "HInv l↦") as "H"; [done|].
  iDestruct "H" as (???????) "[l↦ _]".
  iDestruct (ROPtsTo_to_na with "l₁↦") as "l₁↦".

  iModIntro. iExists [v; ninfo.(data_val)]. iSplitR; [iPureIntro; done|].
  rewrite own_loc_na_vec_cons shift_0 own_loc_na_vec_singleton. iFrame.
Qed.

Program Definition ms_node_rtype γcl : rcutype Σ := {|
  rty_ty := ms_node_type γcl;
  rty_linked := (λ _ _, emp)%I;
|}.

Definition ms_base_node_res γl (l : loc) (a : aid) : vProp :=
  ⎡ hist_inv ⎤ ∗
  append_only_loc l γl ∅ cas_only.

(* Node type of head/tail locations *)
Program Definition ms_base_node_type γl : smr.common.type Σ := {|
  ty_res := ms_base_node_res γl;
  ty_unlinked := (λ _ _, emp)%I;
  ty_size := 1
|}.
Next Obligation.
  intros. iIntros "[#HInv pts]".
  iMod (append_only_loc_to_na_without_OmoAuth with "HInv pts") as "H"; [done|].
  iDestruct "H" as (???????) "[pts _]".

  iModIntro. iExists [v]. iSplitR; [done|].
  rewrite own_loc_na_vec_singleton. iFrame "pts".
Qed.

Definition ms_linked γl γls (a : aid) (n : nat) : vProp :=
  ∃ omo e eidx,
    OmoSnapOmo γl γls omo ∗ OmoEview γl {[e]} ∗
    ⌜ lookup_omo omo eidx = Some e ∧ n = gen_of eidx ⌝.

Program Definition ms_base_node_rtype γl γls : rcutype Σ := {|
  rty_ty := ms_base_node_type γl;
  rty_linked := ms_linked γl γls
|}.

Definition AllTailMsgInner γg γt γcl γrdom aidt gen et : vProp :=
  ∃ eVt ninfo V (eVenq : omo_event qevent),
    OmoEinfo γt et eVt ∗
    OmoEinfo γg ninfo.(enq_eid) eVenq ∗
    ⎡mono_list_idx_own γcl gen ninfo⎤ ∗
    rcu.(RcuPointsToSnap) γrdom aidt gen (Some ninfo.(node_aid)) ∗
    ⌜ loc_event_msg eVt.(omo_event.type) = (#(ninfo.(node_loc)), V)
    ∧ eVenq.(sync) ⊑ V ∧ ninfo.(base_view) ⊑ V ⌝.

Definition AllTailMsg γg γt γcl γrdom aidt es : vProp :=
  [∗ list] gen↦e ∈ es, AllTailMsgInner γg γt γcl γrdom aidt gen e.

Definition AllHeadMsgInner γg γh γs γcl γm γrdom aidh genh eh : vProp :=
  ∃ deqid eVh ninfo (V : view) st Ml,
    OmoEinfo γh eh eVh ∗
    OmoCW γg γh deqid eh ∗ CWMonoValid γm deqid ∗
    OmoLe γg ninfo.(enq_eid) deqid ∗ (* gen of enq ≤ gen of deq *)
    OmoSnap γg γs deqid st ∗
    ⎡mono_list_idx_own γcl genh ninfo⎤ ∗
    rcu.(RcuPointsToSnap) γrdom aidh genh (Some ninfo.(node_aid)) ∗
    ⌜ loc_event_msg eVh.(omo_event.type) = (#(ninfo.(node_loc)), V)
    ∧ ninfo.(base_view) ⊑ V ⌝ ∗
    @{V} OmoEview ninfo.(γ_link) Ml ∗
    match st with
    | [] => emp
    | hd :: _ => ∃ ninfo' el omol',
      OmoSnapOmo ninfo.(γ_link) ninfo.(γs_link) omol' ∗
      ⎡mono_list_idx_own γcl (genh + 1) ninfo'⎤ ∗
      ⌜ Ml = {[el; 0]} ∧ omo_write_op omol' = [0; el] ⌝
    end.

Definition AllHeadMsg γg γh γs γcl γm γrdom aidh es : vProp :=
  [∗ list] gen↦e ∈ es, AllHeadMsgInner γg γh γs γcl γm γrdom aidh gen e.

(* All [Enq] events in [M] are exactly ones in [CL] *)
Definition eView_Enq_exact γg M CL : vProp :=
  ([∗ list] ninfo ∈ CL, ⌜ ninfo.(enq_eid) ∈ M ⌝) ∗
  ([∗ set] e ∈ M,
      ∃ eV,
        OmoEinfo γg e eV ∗
        match eV.(omo_event.type) with
        | Enq _ => ⌜ e ∈ enq_eid <$> CL ⌝
        | _ => True
        end).

Definition HeadLastMsg γg γh γs γcl es esh CL : vProp :=
  ∃ eh deqid st gen CLh (eVh : omo_event loc_event) M',
    OmoCW γg γh deqid eh ∗
    OmoSnap γg γs deqid st ∗
    OmoEinfo γh eh eVh ∗

    ⎡mono_list_lb_own γcl CLh⎤ ∗ ⌜ (length CLh = length esh + length st)%nat ⌝ ∗
    @{(loc_event_msg eVh.(omo_event.type)).2} OmoEview γg M' ∗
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
        ∧ eV'.(omo_event.type) = Enq z'
        ∧ (z' > 0)%Z ⌝).

Definition NextFieldInfo γg ninfo γcl es gen : vProp :=
  ∃ eVl0,
    OmoEinfo ninfo.(γ_link) 0 eVl0 ∗ ⌜ (loc_event_msg eVl0.(omo_event.type)).1 = #0 ⌝ ∗
    (⌜ es = [0] ⌝ ∨
    (∃ el eVl ninfo' (eVenq' : omo_event qevent) (V' : view),
        ⌜ es = [0; el] ∧ el ≠ 0 ∧ loc_event_msg eVl.(omo_event.type) = (#(ninfo'.(node_loc)), V')
        ∧ ninfo'.(base_view) ⊑ V' ⌝ ∗
        ⎡mono_list_idx_own γcl (gen + 1) ninfo'⎤ ∗
        OmoEinfo ninfo.(γ_link) el eVl ∗
        OmoEinfo γg ninfo'.(enq_eid) eVenq' ∗ ⌜ eVenq'.(sync) ⊑ V' ⌝ ∗
        OmoCW γg ninfo.(γ_link) ninfo'.(enq_eid) el ∗
        OmoHb γg ninfo.(γ_link) ninfo'.(enq_eid) el ∗
        @{eVenq'.(sync)} (OmoEview ninfo.(γ_link) {[el; 0]}))).

Definition NodeResource γcl γrdom ninfo : vProp :=
  (* Block information *)
  rcu.(RcuBlockInfo) γrdom ninfo.(node_loc) ninfo.(node_aid) (ms_node_rtype γcl) ∗

  (* Observation of each field *)
  OmoEview ninfo.(γ_link) {[0]} ∗
  (ninfo.(node_loc) >> data) ro⊒{ninfo.(γ_data)} ninfo.(data_val).

Definition AllNodesInner γg γcl γrdom gen ninfo : vProp :=
  ∃ eVenq El omol mol,
    OmoAuth ninfo.(γ_link) ninfo.(γs_link) (1/2) El omol mol _ ∗
    OmoEinfo γg ninfo.(enq_eid) eVenq ∗

    @{ninfo.(base_view)} NodeResource γcl γrdom ninfo ∗

    NextFieldInfo γg ninfo γcl (omo_write_op omol) gen ∗
    ⌜ ∃ (z : Z), ninfo.(data_val) = #z ∧ eVenq.(omo_event.type) = Enq z ∧ (z > 0)%Z ⌝.

Definition AllNodes γg γcl γrdom CL : vProp :=
  [∗ list] gen↦ninfo ∈ CL, AllNodesInner γg γcl γrdom gen ninfo.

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
    match eV.(omo_event.type) with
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

      ⌜ (loc_event_msg eVh.(omo_event.type)).2 = V
      ∧ lookup_omo omot eidxt = Some et
      ∧ gen ≤ gen_of eidxt ⌝.

(* RcuPointedBy resources for all nodes (except for head/tail locations) *)
(* Note that RcuPointsTo resources are unnecessary
   because we will not track outgoing edges from each node *)
Definition NodePointedBy γrdom aidh aidt CL (head_cnt tail_cnt : nat) : vProp :=
  [∗ list] gen↦ninfo ∈ CL,
    if decide (gen < head_cnt)
    then emp
    else
      ∃ Bn,
        @{ninfo.(base_view)} rcu.(RcuPointedBy) γrdom ninfo.(node_aid) Bn ∗
        ⌜ if decide (gen = head_cnt)
        then Bn = {[ (aidh, gen); (aidt, gen) ]}
        else if decide (gen ≤ tail_cnt)
        then Bn = {[ (aidt, gen) ]}
        else Bn = ∅ ⌝.

(* RcuPointsTo, RcuPointedBy, RcuBlockInfo resources for head/tail locations *)
Definition BaseNodeRcuRes γrdom γcl γl γls l aidn Vi (esl : list event_id) : vProp :=
  ∃ Hn ninfo,
    rcu.(RcuPointsTo) γrdom aidn Hn ∗ @{Vi} rcu.(RcuPointedBy) γrdom aidn ∅ ∗
    @{Vi} rcu.(RcuBlockInfo) γrdom l aidn (ms_base_node_rtype γl γls) ∗
    ⎡mono_list_idx_own γcl (length esl - 1) ninfo⎤ ∗
    ⌜ length Hn = length esl ∧ last Hn = Some (Some ninfo.(node_aid)) ⌝.

Definition BasePointsTo (q qh qt lrdom : loc) : vProp :=
  ∃ qp,
    q ↦{qp} #qh ∗ (q >> 1) ↦{qp} #qt ∗ (q >> 2) ↦{qp} #lrdom.

(* Persistent knowledge that remembers variables used throughout the verification *)
Definition QueueBaseInfo γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi : vProp :=
  ∃ γa,
    OmoGname γg γa ∗
    ⎡mono_list_idx_own γa 0 (γh, γt, γsh, γst, γcl, γm, γrdom, lrdom, qh, qt, aidh, aidt, Vi)⎤.

Definition QueueInternalInv γg (q : loc) E : vProp :=
  ∃ γh γt γs γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi Eh Et omo omoh omot stlist moh mot CL Mono,
    (* Agreement of parameters *)
    QueueBaseInfo γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi ∗

    (* Some ghost resources *)
    OmoAuth γg γs (1/2) E omo stlist _ ∗
    OmoAuth γh γsh (1/2) Eh omoh moh _ ∗
    OmoAuth γt γst (1/2) Et omot mot _ ∗
    ⎡mono_list_auth_own γcl 1 CL⎤ ∗

    (* Resources for head/tail pointers *)
    @{Vi} BasePointsTo q qh qt lrdom ∗
    BaseNodeRcuRes γrdom γcl γh γsh qh aidh Vi (omo_write_op omoh) ∗
    BaseNodeRcuRes γrdom γcl γt γst qt aidt Vi (omo_write_op omot) ∗

    (* Invariants *)
    AllNodes γg γcl γrdom CL ∗
    NodePointedBy γrdom aidh aidt CL (length omoh - 1) (length omot - 1) ∗
    AllPrevLinks γg γcl CL ∗
    AllHeadMsg γg γh γs γcl γm γrdom aidh (omo_write_op omoh) ∗
    HeadLastMsg γg γh γs γcl (omo_write_op omo) (omo_write_op omoh) CL ∗
    AllTailMsg γg γt γcl γrdom aidt (omo_write_op omot) ∗
    CWMono γg γh γm Mono ∗
    EnqSeen γg γcl CL ∗
    AllEvents γg γh γcl γm E ∗
    HeadSeenTail γh γt γst (omo_write_op omoh) ∗
    ⌜ NoDup (node_aid <$> CL) ∧ aidh ≠ aidt ⌝.

Definition QueueInv (γg γs : gname) (q : loc) (E : history qevent) omo stlist : vProp :=
  OmoAuth γg γs (1/2)%Qp E omo stlist _.

Definition InternalInv_inner γg q : vProp := ∃ E, QueueInternalInv γg q E.
Definition InternInv γg q := inv (msqN N) (InternalInv_inner γg q).

Definition QueueLocal γg γrdom q M : vProp :=
  ∃ γh γt γsh γst γcl γm lrdom qh qt aidh aidt Vi Mh Mt CL,
    QueueBaseInfo γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi ∗
    InternInv γg q ∗
    rcu.(RcuDomain) γrdom lrdom ∗

    OmoEview γg M ∗
    OmoEview γh Mh ∗
    OmoEview γt Mt ∗
    ⎡mono_list_lb_own γcl CL⎤ ∗
    ⊒Vi ∗

    eView_Enq_exact γg M CL ∗
    ⌜ CL ≠ [] ⌝.

Local Instance eView_Enq_exact_persistent γg M CL : Persistent (eView_Enq_exact γg M CL).
Proof. apply _. Qed.
Local Instance eView_Enq_exact_objective γg M CL : Objective (eView_Enq_exact γg M CL).
Proof. apply _. Qed.
Local Instance eView_Enq_exact_timeless γg M CL : Timeless (eView_Enq_exact γg M CL).
Proof. apply _. Qed.
Local Instance PrevLinkInfo_objective γg γcl gen ninfo : Objective (PrevLinkInfo γg γcl gen ninfo).
Proof. destruct gen; apply _. Qed.
Local Instance PrevLinkInfo_persistent γg γcl gen ninfo : Persistent (PrevLinkInfo γg γcl gen ninfo).
Proof. destruct gen; apply _. Qed.
Local Instance PrevLinkInfo_timeless γg γcl gen ninfo : Timeless (PrevLinkInfo γg γcl gen ninfo).
Proof. destruct gen; apply _. Qed.
Local Instance AllHeadMsgInner_persistent γg γh γs γcl γm γrdom aidh genh eh :
  Persistent (AllHeadMsgInner γg γh γs γcl γm γrdom aidh genh eh).
Proof. apply _. Qed.
Local Instance AllHeadMsgInner_objective γg γh γs γcl γm γrdom aidh genh eh :
  Objective (AllHeadMsgInner γg γh γs γcl γm γrdom aidh genh eh).
Proof. apply _. Qed.
Local Instance AllHeadMsgInner_timeless γg γh γs γcl γm γrdom aidh genh eh :
  Timeless (AllHeadMsgInner γg γh γs γcl γm γrdom aidh genh eh).
Proof. apply _. Qed.
Local Instance QueueInternalInv_objective γg q E : Objective (QueueInternalInv γg q E).
Proof. apply _. Qed.
Local Instance QueueLocal_persistent γg γrdom q M : Persistent (QueueLocal γg γrdom q M).
Proof. apply _. Qed.
Local Instance AllPrevLinks_timeless γg γcl CL : Timeless (AllPrevLinks γg γcl CL).
Proof. apply _. Qed.
Local Instance AllPrevLinks_persistent γg γcl CL : Persistent (AllPrevLinks γg γcl CL).
Proof. apply _. Qed.
Local Instance AllHeadMsg_timeless γg γh γs γcl γm γrdom aidh esh : Timeless (AllHeadMsg γg γh γs γcl γm γrdom aidh esh).
Proof. apply _. Qed.
Local Instance AllHeadMsg_persistent γg γh γs γcl γm γrdom aidh esh : Persistent (AllHeadMsg γg γh γs γcl γm γrdom aidh esh).
Proof. apply _. Qed.
Local Instance HeadLastMsg_timeless γg γh γs γcl es esh CL : Timeless (HeadLastMsg γg γh γs γcl es esh CL).
Proof. apply _. Qed.
Local Instance HeadLastMsg_persistent γg γh γs γcl es esh CL : Persistent (HeadLastMsg γg γh γs γcl es esh CL).
Proof. apply _. Qed.
Local Instance AllTailMsg_timeless γg γt γcl γrdom aidt est : Timeless (AllTailMsg γg γt γcl γrdom aidt est).
Proof. apply _. Qed.
Local Instance AllTailMsg_persistent γg γt γcl γrdom aidt est : Persistent (AllTailMsg γg γt γcl γrdom aidt est).
Proof. apply _. Qed.
Local Instance EnqSeen_timeless γg γcl CL : Timeless (EnqSeen γg γcl CL).
Proof. apply _. Qed.
Local Instance EnqSeen_persistent γg γcl CL : Persistent (EnqSeen γg γcl CL).
Proof. apply _. Qed.
Local Instance AllEvents_timeless γg γh γcl γm E : Timeless (AllEvents γg γh γcl γm E).
Proof. apply _. Qed.
Local Instance AllEvents_persistent γg γh γcl γm E : Persistent (AllEvents γg γh γcl γm E).
Proof. apply _. Qed.
Local Instance HeadSeenTail_timeless γh γt γst esh : Timeless (HeadSeenTail γh γt γst esh).
Proof. apply _. Qed.
Local Instance HeadSeenTail_persistent γh γt γst esh : Persistent (HeadSeenTail γh γt γst esh).
Proof. apply _. Qed.
Local Instance NextFieldInfo_persistent γg ninfo γcl es gen : Persistent (NextFieldInfo γg ninfo γcl es gen).
Proof. apply _. Qed.

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma RcuDomain_register_obj V (rty : rcutype Σ) (A : gset aid) Rest l (E : coPset) γd d :
  ↑rcuN ⊆ E →
  @{V} rcu.(RcuDomain) γd d -∗
  ⎡ †l…(rty.(ty_size)) ⎤ -∗
  @{V} (∀ a, ⌜a ∉ A⌝ ={∅}=∗ rty.(ty_res) l a ∗ Rest a)
  ={E}=∗
  ∃ a, ⌜a ∉ A⌝ ∗
    @{V} rcu.(RcuBlockInfo) γd l a rty ∗
    rcu.(RcuPointsTo) γd a [] ∗
    @{V} rcu.(RcuPointedBy) γd a ∅ ∗
    @{V} Rest a.
Proof.
  iIntros (SubN) "#IRD †l UPD".

  iAssert (|={E}=> @{V} (∃ a, ⌜ a ∉ A ⌝ ∗
    rcu.(RcuBlockInfo) γd l a rty ∗
    rcu.(RcuPointsTo) γd a [] ∗
    rcu.(RcuPointedBy) γd a ∅ ∗
    Rest a))%I with "[-]" as ">H".
  { iDestruct (view_at_objective_iff _ V with "†l") as "†l".
    iCombine "IRD †l UPD" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "(#IRD & †l & UPD)".
    iMod (rcu.(RcuDomain_register) with "IRD †l UPD") as "$"; [..|done]; solve_ndisj. }

  iDestruct "H" as (?) "(%Ha & BI & pts & ptb & Rest)".
  iEval (rewrite view_at_objective_iff) in "pts".
  iModIntro. iExists _. iFrame. done.
Qed.

Lemma RcuPointsTo_link_obj V γd a1 Ha1 a2 B2 :
  rcu.(RcuPointsTo) γd a1 Ha1 -∗
  @{V} rcu.(RcuPointedBy) γd a2 B2
  ==∗
  rcu.(RcuPointsTo) γd a1 (Ha1 ++ [Some a2]) ∗
  @{V} rcu.(RcuPointedBy) γd a2 (B2 ∪ {[ (a1, length Ha1) ]}).
Proof.
  iIntros "pts ptb".

  iAssert (|==> @{V} (rcu.(RcuPointsTo) γd a1 (Ha1 ++ [Some a2]) ∗
    rcu.(RcuPointedBy) γd a2 (B2 ∪ {[ (a1, length Ha1) ]})))%I with "[-]" as ">[pts ptb]".
  { iDestruct (view_at_objective_iff _ V with "pts") as "pts".
    iCombine "pts ptb" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "[pts ptb]".
    iMod (rcu.(RcuPointsTo_link) with "pts ptb") as "[$ $]"; done. }
  iEval (rewrite view_at_objective_iff) in "pts". iModIntro. iFrame.
Qed.

Lemma RcuPointsTo_unlink_obj V V' (E : coPset) γd l1 a1 rty1 Ha1 a2 B2 :
  ↑rcuN ⊆ E →
  last Ha1 = Some (Some a2) →
  @{V'} rcu.(RcuBlockInfo) γd l1 a1 rty1 -∗
  rcu.(RcuPointsTo) γd a1 Ha1 -∗
  @{V} rcu.(RcuPointedBy) γd a2 B2 -∗
  @{V} rty1.(rty_linked) a1 (length Ha1)
  ={E}=∗
  rcu.(RcuPointsTo) γd a1 (Ha1 ++ [None]) ∗
  @{V} rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]}).
Proof.
  iIntros (SubN LASTHa1) "BI pts ptb linked".

  iAssert (|={E}=> @{V} (rcu.(RcuPointsTo) γd a1 (Ha1 ++ [None]) ∗
    rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]})))%I with "[-]" as ">[pts ptb]".
  { iCombine "BI pts" as "RES".
    iDestruct (view_at_objective_iff _ V with "RES") as "RES".
    iCombine "RES ptb linked" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "([BI pts] & ptb & linked)".
    iApply (rcu.(RcuPointsTo_unlink) with "BI pts ptb linked"); [solve_ndisj|done]. }

  iEval (rewrite view_at_objective_iff) in "pts". iModIntro. iFrame.
Qed.

Lemma RcuPointsTo_update_obj V V' (E : coPset) γd l1 a1 rty1 Ha1 a2 B2 a3 B3 :
  ↑rcuN ⊆ E →
  last Ha1 = Some (Some a2) →
  @{V'} rcu.(RcuBlockInfo) γd l1 a1 rty1 -∗
  rcu.(RcuPointsTo) γd a1 Ha1 -∗
  @{V} rcu.(RcuPointedBy) γd a2 B2 -∗
  @{V} rcu.(RcuPointedBy) γd a3 B3 -∗
  @{V} rty1.(rty_linked) a1 (length Ha1)
  ={E}=∗
  rcu.(RcuPointsTo) γd a1 (Ha1 ++ [Some a3]) ∗
  @{V} rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]}) ∗
  @{V} rcu.(RcuPointedBy) γd a3 (B3 ∪ {[ (a1, length Ha1) ]}).
Proof.
  iIntros (SubN LASTHa1) "BI pts ptb1 ptb2 linked".

  iAssert (|={E}=> @{V} (rcu.(RcuPointsTo) γd a1 (Ha1 ++ [Some a3]) ∗
    rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]}) ∗
    rcu.(RcuPointedBy) γd a3 (B3 ⊎ {[ (a1, length Ha1) ]})))%I with "[-]" as ">(pts & ptb1 & ptb2)".
  { iCombine "BI pts" as "RES".
    iDestruct (view_at_objective_iff _ V with "RES") as "RES".
    iCombine "RES ptb1 ptb2 linked" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "([BI pts] & ptb1 & ptb2 & linked)".
    iApply (rcu.(RcuPointsTo_update) with "BI pts ptb1 ptb2 linked"); done. }

  iEval (rewrite view_at_objective_iff) in "pts". iModIntro. iFrame.
Qed.

Lemma RcuPointsTo_mark_obj V V' (E : coPset) γd l1 a1 rty1 Ha1 a2 B2 :
  ↑rcuN ⊆ E →
  last Ha1 = Some (Some a2) →
  @{V'} rcu.(RcuBlockInfo) γd l1 a1 rty1 -∗
  rcu.(RcuPointsTo) γd a1 Ha1 -∗
  @{V} rcu.(RcuPointedBy) γd a2 B2 -∗
  @{V} rty1.(rty_linked) a1 (length Ha1)
  ={E}=∗
  rcu.(RcuPointsTo) γd a1 (Ha1 ++ [Some a2]) ∗
  @{V} rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]} ∪ {[ (a1, length Ha1) ]}).
Proof.
  iIntros (SubN LASTHa1) "BI pts ptb linked".

  iAssert (|={E}=> @{V} (rcu.(RcuPointsTo) γd a1 (Ha1 ++ [Some a2]) ∗
    rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]} ∪ {[ (a1, length Ha1) ]})))%I
    with "[-]" as ">[pts ptb]".
  { iCombine "BI pts" as "RES".
    iDestruct (view_at_objective_iff _ V with "RES") as "RES".
    iCombine "RES ptb linked" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "([BI pts] & ptb & linked)".

    iApply (rcu.(RcuPointsTo_mark) with "BI pts ptb linked"); done. }

  iEval (rewrite view_at_objective_iff) in "pts". iModIntro. iFrame.
Qed.

Lemma RcuPointedBy_detach_obj V γd a :
  @{V} rcu.(RcuPointedBy) γd a ∅ ==∗ @{V} rcu.(RetirePerm) γd a.
Proof.
  iIntros "ptb". rewrite -view_at_bupd.
  iApply (view_at_mono with "ptb"); [done|].
  iIntros "ptb". iApply (rcu.(RcuPointedBy_detach) with "ptb").
Qed.

Lemma RcuPointedBy_clean_obj n V γd a1 a2 B :
  @{V} rcu.(RetirePerm) γd a1 -∗
  @{V} rcu.(RcuPointedBy) γd a2 B -∗
  @{V} (rcu.(RetirePerm) γd a1 ∗ rcu.(RcuPointedBy) γd a2 (B ∖ {[ (a1, n) ]})).
Proof.
  iIntros "Perm ptb". iCombine "Perm ptb" as "RES".
  iApply (view_at_mono with "RES"); [done|].
  iIntros "[Perm ptb]". iApply (rcu.(RcuPointedBy_clean) with "Perm ptb").
Qed.

Lemma RcuPointedBy_seen_next_obj n n' V V' (E : coPset) γd l1 a1 rty1 a2 B2 :
  ↑rcuN ⊆ E →
  n < n' →
  @{V'} rcu.(RcuBlockInfo) γd l1 a1 rty1 -∗
  @{V} rcu.(RcuPointedBy) γd a2 B2 -∗
  @{V} rty1.(rty_linked) a1 n'
  ={E}=∗
  @{V} rcu.(RcuPointedBy) γd a2 (B2 ∖ {[ (a1, n) ]}).
Proof.
  iIntros (SubN LTnn') "BI ptb linked".
  iDestruct (view_at_objective_iff _ V with "BI") as "BI'".
  iCombine "BI' ptb linked" as "RES".
  rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].
  iIntros "(BI & ptb & linked)".
  iApply (rcu.(RcuPointedBy_seen_next) with "BI ptb linked"); done.
Qed.

Lemma BasePointsTo_dup q qh qt lrdom Vi :
  @{Vi} BasePointsTo q qh qt lrdom -∗
  @{Vi} (BasePointsTo q qh qt lrdom ∗ BasePointsTo q qh qt lrdom).
Proof.
  iDestruct 1 as (?) "([H1 H1'] & [H2 H2'] & [H3 H3'])".
  iSplitL "H1 H2 H3"; iExists _; iFrame.
Qed.

Lemma gen_le_enq_deq γg γh γs γsh γcl γm γrdom aidh q Eh CL ninfo omoh moh gen1 gen2 deqid eh Mono :
  CL !! gen1 = Some ninfo →
  omo_write_op omoh !! gen2 = Some eh →
  gen1 ≤ gen2 →
  AllHeadMsg γg γh γs γcl γm γrdom aidh (omo_write_op omoh) -∗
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
  (∀ v, eV.(omo_event.type) ≠ Enq v) →
  eView_Enq_exact γg M CL -∗
  OmoEinfo γg e eV -∗
  eView_Enq_exact γg ({[e]} ∪ M) CL.
Proof using All.
  iIntros "%NEQEnq [#M_CL1 M_CL2] #e✓eV".
  destruct (decide (e ∈ M)) as [IN|NIN].
  { replace ({[e]} ∪ M) with M; [|set_solver]. iFrame "∗#". }
  iSplitL "M_CL1".
  - iApply big_sepL_intro. iIntros "!> % % %".
    iDestruct (big_sepL_lookup with "M_CL1") as "%"; [done|]. iPureIntro. set_solver.
  - rewrite big_sepS_union; [|set_solver]. iFrame.
    rewrite big_sepS_singleton. iExists eV. iFrame "#". destruct (eV.(omo_event.type)); try done.
    by specialize (NEQEnq v).
Qed.

Lemma eView_Enq_exact_union γg γcl M1 M2 CL1 CL2 :
  eView_Enq_exact γg M1 CL1 -∗
  eView_Enq_exact γg M2 CL2 -∗
  ⎡mono_list_lb_own γcl CL1⎤ -∗
  ⎡mono_list_lb_own γcl CL2⎤ -∗
  ∃ CL, eView_Enq_exact γg (M1 ∪ M2) CL ∗ ⎡mono_list_lb_own γcl CL⎤ ∗ ⌜ (length CL = (length CL1) `max` (length CL2))%nat ⌝.
Proof using All.
  iIntros "#M1_CL1 #M2_CL2 #CL1◯ #CL2◯".
  iDestruct (mono_list_lb_valid with "CL1◯ CL2◯") as %[LECL1CL2|LECL2CL1].
  - iExists CL2. iFrame "CL2◯". iSplitR; [|by apply prefix_length in LECL1CL2; iPureIntro; lia]. iSplit.
    + rewrite big_sepL_forall. iIntros "%gen %ninfo %Hninfo".
      iDestruct "M2_CL2" as "[M2_CL2 _]". iDestruct (big_sepL_lookup with "M2_CL2") as %M2INCL; [done|]. iPureIntro. set_solver.
    + iApply big_sepS_intro. iIntros "%e %eIncl !>". rewrite elem_of_union in eIncl. destruct eIncl as [eIncl|eIncl].
      * iDestruct "M1_CL1" as "[_ M1_CL1]". iDestruct (big_sepS_elem_of with "M1_CL1") as (eV) "[e✓eV CASE]"; [done|].
        iExists eV. iFrame "e✓eV". destruct (eV.(omo_event.type)); try done. iDestruct "CASE" as %eInclCL. iPureIntro.
        eapply elem_of_prefix; [done|]. apply fmap_prefix. done.
      * iDestruct "M2_CL2" as "[_ M2_CL2]". iDestruct (big_sepS_elem_of with "M2_CL2") as "H"; [done|]. iFrame "H".
  - iExists CL1. iFrame "CL1◯". iSplitR; [|by apply prefix_length in LECL2CL1; iPureIntro; lia]. iSplit.
    + rewrite big_sepL_forall. iIntros "%gen %ninfo %Hninfo".
      iDestruct "M1_CL1" as "[M1_CL1 _]". iDestruct (big_sepL_lookup with "M1_CL1") as %M2INCL; [done|]. iPureIntro. set_solver.
    + iApply big_sepS_intro. iIntros "%e %eIncl !>". rewrite elem_of_union in eIncl. destruct eIncl as [eIncl|eIncl].
      * iDestruct "M1_CL1" as "[_ M1_CL1]". iDestruct (big_sepS_elem_of with "M1_CL1") as "H"; [done|]. iFrame "H".
      * iDestruct "M2_CL2" as "[_ M2_CL2]". iDestruct (big_sepS_elem_of with "M2_CL2") as (eV) "[e✓eV CASE]"; [done|].
        iExists eV. iFrame "e✓eV". destruct (eV.(omo_event.type)); try done. iDestruct "CASE" as %eInclCL. iPureIntro.
        eapply elem_of_prefix; [done|]. apply fmap_prefix. done.
Qed.

Lemma QueueBaseInfo_agree γg γh γh' γt γt' γsh γsh' γst γst' γcl γcl' γm γm' γrdom γrdom' lrdom lrdom' qh qh' qt qt' aidh aidh' aidt aidt' Vi Vi' :
  QueueBaseInfo γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi -∗
  QueueBaseInfo γg γh' γt' γsh' γst' γcl' γm' γrdom' lrdom' qh' qt' aidh' aidt' Vi' -∗
  ⌜ γh = γh' ∧ γt = γt' ∧ γsh = γsh' ∧ γst = γst' ∧ γcl = γcl' ∧ γm = γm' ∧ γrdom = γrdom' ∧ lrdom = lrdom'
  ∧ qh = qh' ∧ qt = qt' ∧ aidh = aidh' ∧ aidt = aidt' ∧ Vi = Vi' ⌝.
Proof.
  iDestruct 1 as (γa) "[#H1 #IDX1]". iDestruct 1 as (γa') "[#H2 #IDX2]".
  iDestruct (OmoGname_agree with "H1 H2") as %<-.
  iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %H.
  inversion H. iPureIntro. done.
Qed.

Lemma CL_idx_agree γcl q CL idx1 idx2 ninfo1 ninfo2 :
  NoDup (node_aid <$> CL) →
  ninfo1.(node_aid) = ninfo2.(node_aid) →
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

Lemma head_tail_omo_len_cmp γh γt γst q Et omot mot omoh :
  OmoAuth γt γst q Et omot mot loc_interpretable -∗
  HeadSeenTail γh γt γst (omo_write_op omoh) -∗
  ⌜ length omoh ≤ length omot ⌝.
Proof.
  iIntros "Mt● #HeadSeenTail".
  destruct (le_lt_dec (length omoh) (length omot)) as [LE|LT]; [iPureIntro; done|].
  have [eh Heh] : is_Some (omo_write_op omoh !! (length omot)).
  { rewrite lookup_lt_is_Some -omo_write_op_length. done. }
  iDestruct (big_sepL_lookup with "HeadSeenTail") as "H"; [exact Heh|].
  iDestruct "H" as (eVh ? omot' eidxt' et') "(eh✓eVh & OMOt'◯ & _ & (_ & %Het' & %LTgen))".
  iDestruct (OmoAuth_OmoSnapOmo with "Mt● OMOt'◯") as %PRE.
  eapply lookup_omo_mono in Het' as Het'0; [|done].
  apply lookup_omo_lt_Some in Het'0. lia.
Qed.

Local Tactic Notation "base_agree" "with" constr(Hs) :=
  iDestruct (QueueBaseInfo_agree with Hs) as %(<- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <-).

Lemma QueueInv_Linearizable_instance :
  ∀ γg γs q E omo stlist, QueueInv γg γs q E omo stlist ⊢ ⌜ Linearizability_omo E omo stlist ⌝.
Proof. intros. iIntros "M●". by iDestruct (OmoAuth_Linearizable with "M●") as %?. Qed.

Lemma QueueInv_OmoAuth_acc_instance :
  ∀ γg γs q E omo stlist,
    QueueInv γg γs q E omo stlist
    ⊢ OmoAuth γg γs (1/2)%Qp E omo stlist _ ∗ (OmoAuth γg γs (1/2)%Qp E omo stlist _ -∗ QueueInv γg γs q E omo stlist).
Proof. intros. iIntros "M●". iFrame. iIntros "M●". iFrame. Qed.

Lemma QueueLocal_OmoEview_instance :
  ∀ γg γrdom q M, QueueLocal γg γrdom q M ⊢ OmoEview γg M.
Proof. intros. by iDestruct 1 as (???????????????) "(_ & _ & _ & M◯ & _)". Qed.

Lemma new_queue_spec :
  @new_queue_spec' _ N rcuN _ _ new_queue QueueLocal QueueInv rcu.
Proof using All.
  iIntros (γrdom lrdom tid V0 Φ) "[#⊒V0 #IRD] Post". wp_lam.
  wp_apply wp_hist_inv; [done|]. iIntros "#HInv".
  (* Allocate sentinel node *)
  wp_apply wp_new; [done..|].
  iIntros (n) "([n†|%] & n↦ & _)"; [|done].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "n↦" as "[n0↦ n1↦]".
  wp_pures. rewrite -[Z.to_nat 0]/(0%nat) shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  (* Allocate head/tail location *)
  wp_apply wp_new; [done..|].
  iIntros (q) "([q†|%] & q↦ & _)"; [|done].
  do 2 (rewrite own_loc_na_vec_cons). rewrite shift_lblock_assoc own_loc_na_vec_singleton /=.
  iDestruct "q↦" as "(q↦ & q₁↦ & q₂↦)". wp_let.
  wp_apply wp_new; [done..|].
  iIntros (qh) "([qh†|%] & qh↦ & _)"; [|done].
  rewrite own_loc_na_vec_singleton. wp_let.
  wp_apply wp_new; [done..|].
  iIntros (qt) "([qt†|%] & qt↦ & _)"; [|done].
  rewrite own_loc_na_vec_singleton. wp_let.
  wp_write. wp_pures. wp_write. wp_pures. rewrite shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_apply wp_fupd. wp_write.

  (* Create [append_only_loc] *)
  iCombine "n0↦ n1↦ q↦ q₁↦ q₂↦ qh↦ qt↦ IRD" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1)
    "(#⊒V1 & %LeV0V1 & (n0↦@V1 & n1↦@V1 & q↦@V1 & q₁↦@V1 & q₂↦@V1 & qh↦@V1 & qt↦@V1 & #IRD@V1))".

  iAssert (|={⊤}=> @{V1} (∃ Vn γln γsn eVn0, ⊒Vn ∗
    append_only_loc n γln ∅ cas_only ∗
    OmoAuth γln γsn (1/2)%Qp [eVn0] (omo_append_w [] 0 []) [(0, (#0, Vn))] _ ∗
    OmoEview γln {[0]} ∗ OmoEinfo γln 0 eVn0 ∗ OmoTokenW γln 0 ∗
    ⌜ eVn0.(omo_event.type) = WriteE (#0, Vn) ∧ eVn0.(sync) = Vn ∧ V1 ⊑ Vn ⌝))%I
    with "[n0↦@V1]" as ">(%&%&%&%& #⊒Vn@V1 & omon↦ & Mn●@V1 & #Mn◯@V1 &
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
    iModIntro. repeat iExists _. iFrame "⊒Vn omon↦ Mn● WCOMMITn Mn◯ en0✓eVn0".
    iPureIntro. done. }
  iAssert (⌜ Vn = V1 ⌝)%I with "[-]" as %->.
  { iDestruct (view_at_unfold with "⊒Vn@V1") as "LeVnV1". rewrite monPred_at_in.
    iDestruct "LeVnV1" as %LeVnV1. iPureIntro. solve_lat. }
  clear LeV1Vn. iClear "⊒Vn@V1".
  iDestruct (view_at_elim with "⊒V1 Mn●@V1") as "Mn●".
  iDestruct (view_at_elim with "⊒V1 WCOMMITn@V1") as "WCOMMITn".
  iDestruct (view_at_elim with "⊒V1 en0✓eVn0@V1") as "en0✓eVn0". iClear "en0✓eVn0@V1".

  iAssert (|={⊤}=> @{V1} (∃ γdn, (n >> data) ro↦{γdn} #1 ∗ (n >> data) ro⊒{γdn} #1))%I
    with "[n1↦@V1]" as ">(%& n_d↦ & #⊒n_d@V1)".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "n1↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[n1↦ #⊒V1]".
    iMod (ROPtsTo_from_na with "n1↦") as (γdn) "n1↦".
    iDestruct (ROPtsTo_ROSeen with "n1↦") as "#⊒n1".
    iModIntro. repeat iExists _. iFrame "n1↦ ⊒n1". }

  iAssert (|={⊤}=> @{V1} (∃ Vt γt γst eVt0, ⊒Vt ∗
    append_only_loc qt γt ∅ cas_only ∗
    OmoAuth γt γst (1/2)%Qp [eVt0] (omo_append_w [] 0 []) [(0, (#n, Vt))] _ ∗
    OmoEview γt {[0]} ∗ OmoEinfo γt 0 eVt0 ∗ OmoTokenW γt 0 ∗
    ⌜ eVt0.(omo_event.type) = WriteE (#n, Vt) ∧ eVt0.(sync) = Vt ∧ V1 ⊑ Vt ⌝))%I
    with "[qt↦@V1]" as ">(%&%&%&%& #⊒Vt@V1 & omot↦ & Mt●@V1 & #Mt◯@V1 &
      #et0✓eVt0@V1 & WCOMMITt@V1 & (%eVt0EV & %eVt0SYNC & %LeV1Vt))".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "qt↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[qt↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 qt↦") as (γt γst Vt eVt0)
      "(#⊒Vt & Mt● & [#Mt◯@Vt #⊒V1@Vt] & omot↦ & WCOMMITt & #et0✓eVt0 & [%eVt0EV %eVt0SYNC])"; [done|].
    iDestruct (view_at_unfold with "⊒V1@Vt") as "LeV1Vt". rewrite monPred_at_in.
    iDestruct "LeV1Vt" as %LeV1Vt.
    iDestruct (view_at_elim with "⊒Vt Mt◯@Vt") as "Mt◯".

    iModIntro. repeat iExists _. iFrame "⊒Vt omot↦ Mt● WCOMMITt Mt◯ et0✓eVt0".
    iPureIntro. done. }
  iAssert (⌜ Vt = V1 ⌝)%I with "[-]" as %->.
  { iDestruct (view_at_unfold with "⊒Vt@V1") as "LeVtV1". rewrite monPred_at_in.
    iDestruct "LeVtV1" as %LeVtV1. iPureIntro. solve_lat. }
  clear LeV1Vt. iClear "⊒Vt@V1".
  iDestruct (view_at_elim with "⊒V1 Mt●@V1") as "Mt●".
  iDestruct (view_at_elim with "⊒V1 WCOMMITt@V1") as "WCOMMITt".
  iDestruct (view_at_elim with "⊒V1 et0✓eVt0@V1") as "et0✓eVt0". iClear "et0✓eVt0@V1".

  iAssert (|={⊤}=> @{V1} (∃ Vh γh γsh eVh0, ⊒Vh ∗
    append_only_loc qh γh ∅ cas_only ∗
    OmoAuth γh γsh (1/2)%Qp [eVh0] (omo_append_w [] 0 []) [(0, (#n, Vh))] _ ∗
    OmoEview γh {[0]} ∗ OmoEinfo γh 0 eVh0 ∗ OmoTokenW γh 0 ∗
    ⌜ eVh0.(omo_event.type) = WriteE (#n, Vh) ∧ eVh0.(sync) = Vh ∧ V1 ⊑ Vh ⌝))%I
    with "[qh↦@V1]" as ">(%&%&%&%& #⊒Vh@V1 & omoh↦ & Mh●@V1 & #Mh◯@V1 &
      #eh0✓eVh0@V1 & WCOMMITh@V1 & (%eVh0EV & %eVh0SYNC & %LeV1Vh))".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "qh↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "[qh↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 qh↦") as (γh γsh Vh eVh0)
      "(#⊒Vh & Mh● & [#Mh◯@Vh #⊒V1@Vh] & omoh↦ & WCOMMITh & #eh0✓eVh0 & [%eVh0EV %eVh0SYNC])"; [done|].
    iDestruct (view_at_unfold with "⊒V1@Vh") as "LeV1Vh". rewrite monPred_at_in.
    iDestruct "LeV1Vh" as %LeV1Vh.
    iDestruct (view_at_elim with "⊒Vh Mh◯@Vh") as "Mh◯".

    iModIntro. repeat iExists _. iFrame "⊒Vh omoh↦ Mh● WCOMMITh Mh◯ eh0✓eVh0".
    iPureIntro. done. }
  iAssert (⌜ Vh = V1 ⌝)%I with "[-]" as %->.
  { iDestruct (view_at_unfold with "⊒Vh@V1") as "LeVhV1". rewrite monPred_at_in.
    iDestruct "LeVhV1" as %LeVhV1. iPureIntro. solve_lat. }
  clear LeV1Vh. iClear "⊒Vh@V1".
  iDestruct (view_at_elim with "⊒V1 Mh●@V1") as "Mh●".
  iDestruct (view_at_elim with "⊒V1 WCOMMITh@V1") as "WCOMMITh".
  iDestruct (view_at_elim with "⊒V1 eh0✓eVh0@V1") as "eh0✓eVh0". iClear "eh0✓eVh0@V1".

  iDestruct (OmoSnapOmo_get with "Mh●") as "#OMOh◯".
  iMod (RcuDomain_register_obj V1 (ms_base_node_rtype γh γsh) ∅ (λ _, emp)%I
    with "IRD@V1 qh† [omoh↦]") as "H"; [solve_ndisj|..].
  { iIntros (??). iModIntro. iSplitL; [|done]. iFrame "HInv omoh↦". }
  iDestruct "H" as (aidh) "(_ & #BIγh@V1 & γh↦rcu & γh←rcu & _)".

  iDestruct (OmoSnapOmo_get with "Mt●") as "#OMOt◯".
  iMod (RcuDomain_register_obj V1 (ms_base_node_rtype γt γst) {[aidh]} (λ _, emp)%I
    with "IRD@V1 qt† [omot↦]") as "H"; [solve_ndisj|..].
  { iIntros (??). iModIntro. iSplitL; [|done]. iFrame "HInv omot↦". }
  iDestruct "H" as (aidt) "(%aidtNIN & #BIγt@V1 & γt↦rcu & γt←rcu & _)".
  have NEQaidhaidt : aidh ≠ aidt by set_solver.

  set Menq := {[0%nat]}.
  set eVenq := mkOmoEvent (Enq 1) V1 Menq.

  iMod (@mono_list_own_alloc (gname * gname * gname * gname * gname * gname *
    gname * loc * loc * loc * positive * positive * view) _ _ nil) as (γa) "[Hγa● _]".

  (* Initial events are two consecutive events: Dummy Enqueue & Dummy Dequeue *)
  iMod (@OmoAuth_alloc_Gname _ _ _ _ _ eVenq ([] ++ [(0, 1%Z, eVenq.(sync), eVenq.(eview))]) _ γa _
    queue_interpretable with "WCOMMITn") as (γg γs) "(M● & #M◯1@V1 & #e0↦en0 & #e0✓eVenq & #e0↪st0 & #GNγa & WCOMMIT1)".
  { by eapply queue_step_Enq. } { done. }
  iDestruct (OmoHbToken_finish with "M●") as "M●".

  set Mdeq := {[1%nat]} ∪ Menq.
  set eVdeq := mkOmoEvent (Deq 1) V1 Mdeq.

  iMod (OmoAuth_insert_last with "M● M◯1@V1 WCOMMITh []")
    as "(M● & #M◯2@V1 & #e1↦eh0 & #e1✓eVdeq & #e1↪st1 & WCOMMIT2)".
  { have ? : omo.step 1%nat eVdeq [(0, 1%Z, eVenq.(sync), eVenq.(eview))] []; [|by iPureIntro; split_and!].
    eapply queue_step_Deq; try done. }
  iMod (OmoHb_new_1 with "M● e1✓eVdeq eh0✓eVh0") as "[M● #e1⊒eh0]"; [rewrite eVh0SYNC; solve_lat|].
  iDestruct (OmoHbToken_finish with "M●") as "M●".
  iDestruct (OmoLe_get_append_w with "M● e0✓eVenq") as "#e0≤e1".
  iMod (CWMono_new γg γh) as (γm) "MONO".
  iMod (CWMono_insert_last_last (wr_event 1) with "MONO M● Mh● e1↦eh0")
    as "(MONO & #MONO✓e1 & M● & Mh●)"; [done|done|].

  iMod (@mono_list_own_alloc node_info_type _ _ nil) as (γcl) "[CL● _]".
  iMod (RcuDomain_register_obj V1 (ms_node_rtype γcl) ∅
    (λ a1, ⎡mono_list_auth_own γcl 1 [mkNodeInfo 0 γln γsn γdn #1 n a1 V1]⎤)%I
    with "IRD@V1 n† [omon↦ n_d↦ CL●]") as "H"; [solve_ndisj|..].
  { iIntros (a1) "_".
    iMod (mono_list_auth_own_update with "CL●") as "[CL● #CL◯]".
    { have ? : [] ⊑ [mkNodeInfo 0 γln γsn γdn #1 n a1 V1] by apply prefix_nil.
      done. }
    iModIntro. iFrame "CL●".
    iDestruct (mono_list_idx_own_get 0 with "CL◯") as "IDX"; [done|].
    repeat iExists _. iFrame "IDX HInv". rewrite shift_0. iFrame "omon↦ n_d↦".
    iPureIntro. done. }
  iDestruct "H" as (a1) "(_ & #BIninfo1@V1 & n↦rcu & n←rcu & CL●)".
  iEval (rewrite view_at_objective_iff) in "CL●".
  iDestruct (mono_list_lb_own_get with "CL●") as "#CL◯".
  set ninfo1 := mkNodeInfo 0 γln γsn γdn #1 n a1 V1.
  set CL := [ninfo1].

  (* Register initial links from head/tail locations to sentinel node into RCU resources *)
  iMod (RcuPointsTo_link_obj with "γh↦rcu n←rcu") as "H".
  iDestruct "H" as "[γh↦rcu n←rcu]".
  iDestruct (rcu.(RcuPointsToSnap_get) 0 with "γh↦rcu") as "#γh@0↦rcu"; [done|].

  iMod (RcuPointsTo_link_obj with "γt↦rcu n←rcu") as "H".
  iDestruct "H" as "[γt↦rcu n←rcu]".
  iDestruct (rcu.(RcuPointsToSnap_get) 0 with "γt↦rcu") as "#γt@0↦rcu"; [done|].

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
  { have H : [] ⊑ [(γh, γt, γsh, γst, γcl, γm, γrdom, lrdom, qh, qt, aidh, aidt, V1)]; [|exact H].
    by apply prefix_nil. }

  iAssert (QueueBaseInfo γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt V1)%I with "[-]" as "#QInfo".
  { iDestruct (mono_list_idx_own_get 0 with "Hγa◯") as "IDX"; [done|].
    iExists γa. iFrame "GNγa IDX". }

  iAssert (AllNodes γg γcl γrdom CL)%I with "[Mn●]" as "AllNodes1".
  { subst CL. iApply big_sepL_singleton.
    repeat iExists _. iFrame "Mn● e0✓eVenq". iSplitL; last iSplitL.
    - iFrame "BIninfo1@V1 Mn◯@V1 ⊒n_d@V1".
    - repeat iExists _. iFrame "en0✓eVn0". iSplit; [iPureIntro; rewrite eVn0EV; done|].
      iLeft. iPureIntro. done.
    - iPureIntro. exists 1%Z. split_and!; try done. }

  iAssert (@{V1} BasePointsTo q qh qt lrdom)%I with "[q↦@V1 q₁↦@V1 q₂↦@V1]" as "B↦".
  { iExists 1%Qp. iFrame. }

  iDestruct "M●" as "[M● M●']".
  iMod (inv_alloc (msqN N) _ (InternalInv_inner γg q) with "[-M●' Post WCOMMIT1 WCOMMIT2]") as "#I".
  { iNext. repeat iExists _. iFrame "QInfo M● CL● Mh● Mt● MONO AllNodes1 B↦".
    iSplitL "γh↦rcu γh←rcu"; last iSplitL "γt↦rcu γt←rcu"; last iSplitL; last iSplitL; last iSplitL;
    last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
    - iDestruct (mono_list_idx_own_get 0 with "CL◯") as "IDX"; [done|].
      repeat iExists _. iFrame "γh←rcu γh↦rcu BIγh@V1 IDX". iPureIntro. done.
    - iDestruct (mono_list_idx_own_get 0 with "CL◯") as "IDX"; [done|].
      repeat iExists _. iFrame "γt←rcu γt↦rcu BIγt@V1 IDX". iPureIntro. done.
    - rewrite /NodePointedBy /=. iSplitL; [|done]. iExists _. iFrame "n←rcu".
      iPureIntro. clear. multiset_solver.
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
    - iPureIntro. split; [|done]. apply NoDup_singleton. }

  iDestruct ("Post" $! γg γs q V1 V1 Menq Mdeq with "[M●' WCOMMIT1 WCOMMIT2]")
    as "HΦ"; [|iModIntro; by iApply "HΦ"].
  iFrame "⊒V1 WCOMMIT1 WCOMMIT2 M●'". iSplit; [|done].
  repeat iExists _. iFrame "#". iSplitL; [done|]. iPureIntro. done.
Qed.

Lemma try_enq_spec :
  @try_enq_spec' _ N rcuN _ _ try_enq QueueLocal QueueInv rcu.
Proof using All.
  intros γrdom γrg g rlV q tid γg M V0 v VGTZ. iIntros "#⊒V0 #QueueLocal G" (Φ) "AU".
  iPoseProof "QueueLocal" as (???????????? Mh Mt CL0) "(QInfo & QInv & IRD & M◯ & Mh◯ & Mt◯ & CL◯0 & ⊒Vi & M_CL0 & %CL0NEQ)".
  iDestruct (view_at_intro_incl with "QueueLocal ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & QueueLocal@V0')".

  wp_lam. wp_apply wp_new; [done..|].
  iIntros (n) "([n†|%] & n↦ & _)"; [|done].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iDestruct "n↦" as "[n↦ n_1↦]".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 0]/(0%nat). rewrite !shift_0. wp_write.
  iLöb as "IH".

  wp_pure _ credit:"£". wp_pure _ credit:"£'". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access 1: non-atomic read to get tail location *)
  iInv "QInv" as (E1) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs1 ??????????? Eh1 Et1 omo1) "(%omoh1 & %omot1 & %stlist1 & %moh1 & %mot1 & %CL1 & %Mono1 &
    QInfo' & M●1 & Mh●1 & Mt●1 & CL●1 & B↦ & BRh1 & BRt1 & AllNodes1 & NPB1 & #AllPrevLinks1 & #AllHeadMsg1 & #HeadLastMsg1 &
    #AllTailMsg1 & MONO1 & #EnqSeen1 & #AllEvents1 & #HeadSeenTail1 & [%NDCL1 %NEQaidhaidt1])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (BasePointsTo_dup with "B↦") as "[B↦ B↦']".
  iDestruct (view_at_elim with "⊒Vi B↦'") as "B↦'".
  iDestruct "B↦'" as (qp1) "(q↦ & q₁↦ & q₂↦)". wp_read.

  (* Close the invariant *)
  iMod ("Hclose" with "[M●1 Mh●1 Mt●1 CL●1 BRh1 BRt1 AllNodes1 NPB1 MONO1 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●1 Mh●1 Mt●1 CL●1 B↦ BRh1 BRt1 AllNodes1 NPB1 MONO1".
    iFrame "AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1 EnqSeen1 AllEvents1 HeadSeenTail1". done. }

  iModIntro. wp_pures. wp_bind (!ᵃᶜ _)%E.

  (* Inv access 2: read node from tail pointer *)
  iInv "QInv" as (E2) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£' H") as "H".
  iDestruct "H" as (?? γs2 ??????????? Eh2 Et2 omo2) "(%omoh2 & %omot2 & %stlist2 & %moh2 & %mot2 & %CL2 & %Mono2 &
    QInfo' & M●2 & Mh●2 & Mt●2 & CL●2 & B↦ & BRh2 & BRt2 & AllNodes2 & NPB2 & #AllPrevLinks2 & #AllHeadMsg2 & #HeadLastMsg2 &
    #AllTailMsg2 & MONO2 & #EnqSeen2 & #AllEvents2 & #HeadSeenTail2 & [%NDCL2 %NEQaidhaidt2])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoSnapOmo_get with "Mt●2") as "#OMOt2◯".

  (* Protect the tail location first *)
  iDestruct "BRt2" as (Hγt2 ninfot2) "(γt↦rcu & γt←rcu & #BIγt@Vi & #CL@pomot2 & [%EQlenHγt2 %LASTHγt2])".
  iDestruct (view_at_elim with "⊒Vi BIγt@Vi") as "BIγt".
  iMod (rcu.(Guard_protect_RcuPointedBy) with "IRD G BIγt γt←rcu") as "H"; [solve_ndisj|].
  iDestruct "H" as "(G & γt←rcu & #GBIγt)".
  iAssert (BaseNodeRcuRes γrdom γcl γt γst qt aidt Vi (omo_write_op omot2))%I with "[γt↦rcu γt←rcu]" as "BRt2".
  { repeat iExists _. iFrame. iFrame "BIγt@Vi CL@pomot2". iPureIntro. done. }

  (* Collect information from the guard *)
  iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
    ∃ Mt2, OmoEview γt Mt2 ∗
      if decide (rlV !! aidt = None)
      then emp
      else ∃ omot et eidxt,
        OmoSnapOmo γt γst omot ∗
        ⌜ rlV !! aidt = Some (gen_of eidxt)
        ∧ lookup_omo omot eidxt = Some et ∧ et ∈ Mt2 ⌝)%I
    with "[G]" as ">[G (%& #⊒Mt2 & #COND_Mt2)]".
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; last first.
    { iModIntro. iFrame "G". iExists _. iFrame "Mt◯". }

    iMod (rcu.(Guard_seen_linked) with "G BIγt@Vi") as "[G #>H]"; [solve_ndisj|done|].
    iDestruct "H" as (omot et eidxt) "(Snap & Eview & [%Het ->])".
    iModIntro. iFrame "G". iExists _. iFrame "Eview". simpl.
    repeat iExists _. iFrame "Snap". iPureIntro. split_and!; try done. set_solver-. }

  iMod (rcu.(Guard_acc) with "GBIγt G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V1) "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0'") as (V1') "(#⊒V1' & %LeV0'V1' & RES)".
  iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[#HistInv >omot↦2]".
  iEval (rewrite view_at_objective_iff) in "HistInv".

  wp_apply (append_only_loc_acquire_read with "[$Mt●2 $⊒Mt2 $omot↦2 $⊒V1']"); [solve_ndisj|].
  iIntros (et2 gent2 vt2 Vt2 V2 eVt2 eVtn2)
    "(Pures & Mt●2 & _ & #MAXgen_et2 & #et2✓eVt2 & #etn2✓eVtn2 & #et2=etn2 & #⊒V2 & #⊒Mt2'@V2 & omot↦2)".
  iDestruct "Pures" as %(Eqgent2 & eVt2EV & LeV1'Vt2V2 & eVtn2EV & eVtn2SYNC).

  iMod ("RESreturn" with "[omot↦2]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦2] ⊒V2").
    repeat iExists _. iFrame "omot↦2 HistInv". done. }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllTailMsg2") as (eVt2' ninfo2 Vt2' eVenq2)
    "(et2✓eVt2' & ninfo2✓eVenq2 & CL@gent2 & γt@gent2↦rcu & (%eVt2'EV & %LeSYNCVt2 & %Leninfo2Vt2))"; [exact Eqgent2|].
  iDestruct (OmoEinfo_agree with "et2✓eVt2 et2✓eVt2'") as %<-.
  rewrite eVt2EV in eVt2'EV. inversion eVt2'EV. subst vt2 Vt2'. clear eVt2'EV.

  (* Protect this node *)
  iAssert (rcu.(RcuBlockInfo) γrdom ninfo2.(node_loc) ninfo2.(node_aid) (ms_node_rtype γcl))%I
    with "[-]" as "#BIninfo2".
  { iDestruct (mono_list_auth_idx_lookup with "CL●2 CL@gent2") as %CL2gent2.
    iDestruct (big_sepL_lookup with "AllNodes2") as "H"; [exact CL2gent2|].
    iDestruct "H" as (????) "(_ & _ & [BI _] & _)".
    iDestruct (view_at_mono_2 _ V2 with "BI") as "BI'"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V2 BI'") as "$". }

  iAssert (⌜ rlV !! aidt ⊑ Some gent2 ⌝)%I with "[-]" as %HrlVaidtgent2.
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
    iAssert (⌜ k ≤ gent2 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mt2". iDestruct "COND_Mt2" as (???) "[#omot2◯ (%EQ & %Het & %etIN)]".
    inversion EQ. subst k. clear EQ.
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●2 omot2◯") as %PRE.
    eapply lookup_omo_mono in Het; [|done].

    iDestruct (big_sepS_elem_of with "MAXgen_et2") as "et≤et2"; [exact etIN|].
    iDestruct (OmoLe_Le _ _ _ _ _ _ eidxt (wr_event gent2) with "Mt●2 et≤et2") as %Le; [done|..].
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. iPureIntro. done. }

  iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγt γt@gent2↦rcu BIninfo2") as "H"; [solve_ndisj|done|].
  iDestruct "H" as "[G #GBIninfo2]".

  (* Close the invariant *)
  iMod ("Hclose" with "[M●2 Mh●2 Mt●2 CL●2 BRh2 BRt2 AllNodes2 NPB2 MONO2 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●2 Mh●2 Mt●2 CL●2". rewrite omo_insert_r_write_op omo_insert_r_length.
    iFrame "B↦ BRh2 BRt2 AllNodes2 NPB2 MONO2 AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2".
    iFrame "EnqSeen2 AllEvents2 HeadSeenTail2". done. }

  iModIntro. wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

  (* Inv access 3: read next pointer *)
  iInv "QInv" as (E3) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs3 ??????????? Eh3 Et3 omo3) "(%omoh3 & %omot3 & %stlist3 & %moh3 & %mot3 & %CL3 & %Mono3 &
    QInfo' & M●3 & Mh●3 & Mt●3 & CL●3 & B↦ & BRh3 & BRt3 & AllNodes3 & NPB3 & #AllPrevLinks3 & #AllHeadMsg3 & #HeadLastMsg3 &
    #AllTailMsg3 & MONO3 & #EnqSeen3 & #AllEvents3 & #HeadSeenTail3 & [%NDCL3 %NEQaidhaidt3])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@gent2") as %HCL3gent2.
  iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[Inner Close]"; [exact HCL3gent2|].
  iDestruct "Inner" as (eVenq2' El2 omol2 mol2)
    "(Ml2● & #ninfo2✓eVenq2' & #RESninfo2 & #Fieldl2 & Hgent2)".
  iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo2✓eVenq2'") as %<-.
  iClear "ninfo2✓eVenq2'".

  iMod (rcu.(Guard_acc) with "GBIninfo2 G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V2') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V2") as (V2'') "(#⊒V2'' & %LeV2V2'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>#IDX & >%EQaid & _ & >omol2↦ & >ro↦)".
  iEval (rewrite view_at_objective_iff) in "IDX".
  iDestruct (CL_idx_agree with "CL●3 CL@gent2 IDX") as %<-; [done..|].
  iDestruct (mono_list_idx_agree with "CL@gent2 IDX") as %<-. iClear "IDX". clear EQaid.

  rewrite shift_0.
  iPoseProof "RESninfo2" as "(_ & Ml2◯@ninfo2 & _)".
  iDestruct (view_at_mono_2 _ V2 with "Ml2◯@ninfo2") as "Ml2◯@V2"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2 Ml2◯@V2") as "Ml2◯".

  wp_apply (append_only_loc_acquire_read with "[$Ml2● $Ml2◯ $omol2↦ $⊒V2'']"); [solve_ndisj|].
  iIntros (el3 genl3 vl3 Vl3 V3 eVl3 eVln3)
    "(Pures & Ml2● & _ & #MAXgen_el3 & #el3✓eVl3 & #eln3✓eVln3 & #el3=eln3 & #⊒V3 & #Ml2◯'@V3 & omol2↦)".
  iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV2''Vl3V3 & eVln3EV & eVln3SYNC).

  iMod ("RESreturn" with "[omol2↦ ro↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol2↦ ro↦] ⊒V3").
    repeat iExists _. rewrite shift_0. iFrame "omol2↦ ro↦ HistInv CL@gent2". done. }
  iModIntro.

  destruct genl3; last first.
  { (* Read pointer to next node from next field. Retry *)
    iPoseProof "Fieldl2" as (eVl0) "(#e0✓eVl0 & %eVl0EV & [%Homol2|CASE2])".
    { rewrite Homol2 in Eqgenl3. inversion Eqgenl3. }
    iDestruct "CASE2" as (?? ninfo3 eVenq3 ?) "((%Homol2 & %NZel3 & %eVl3EV' & %Leninfo3Vl3) &
      #CL@Sgent2 & #el3✓eVl3' & #ninfo3✓eVenq3 & %LeeVenq3Vl3 & _)".
    iAssert (⌜ el = el3 ⌝)%I with "[-]" as %->.
    { rewrite Homol2 /= in Eqgenl3. by destruct genl3; inversion Eqgenl3. }
    iDestruct (OmoEinfo_agree with "el3✓eVl3 el3✓eVl3'") as %<-.
    rewrite eVl3EV in eVl3EV'. inversion eVl3EV'. subst vl3 V'. clear eVl3EV'. iClear "el3✓eVl3'".

    (* Close the invariant *)
    iDestruct ("Close" with "[Ml2● Hgent2]") as "AllNodes3".
    { repeat iExists _. iFrame "ninfo2✓eVenq2 Ml2● RESninfo2". rewrite omo_insert_r_write_op.
      iFrame "Fieldl2 Hgent2". }
    iMod ("Hclose" with "[M●3 Mh●3 Mt●3 CL●3 BRh3 BRt3 AllNodes3 NPB3 MONO3 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●3 Mh●3 Mt●3 CL●3".
      iFrame "B↦ BRh3 BRt3 AllNodes3 NPB3 MONO3 AllPrevLinks3 AllHeadMsg3 HeadLastMsg3 AllTailMsg3".
      iFrame "EnqSeen3 AllEvents3 HeadSeenTail3". done. }
    iModIntro. wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
    wp_pures. wp_bind (casʳᵉˡ(_, _, _))%E.

    (* Inv access 4: advance the tail pointer *)
    iInv "QInv" as (E4) "H" "Hclose".
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (?? γs4 ??????????? Eh4 Et4 omo4) "(%omoh4 & %omot4 & %stlist4 & %moh4 & %mot4 & %CL4 & %Mono4 &
      QInfo' & M●4 & Mh●4 & Mt●4 & CL●4 & B↦ & BRh4 & BRt4 & AllNodes4 & NPB4 & #AllPrevLinks4 & #AllHeadMsg4 & #HeadLastMsg4 &
      #AllTailMsg4 & MONO4 & #EnqSeen4 & #AllEvents4 & #HeadSeenTail4 & [%NDCL4 %NEQaidhaidt4])".
    base_agree with "QInfo QInfo'". iClear "QInfo'".
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 OMOt2◯") as %[_ LEomot2wr].
    iDestruct (OmoAuth_wf with "Mt●4") as %[OMO_GOODt4 _].
    iDestruct (OmoAuth_omo_nonempty with "Mt●4") as %Nomot4.
    have NZomot4 : length omot4 ≠ 0 by destruct omot4; try done; lia.
    iDestruct (OmoAuth_omo_nonempty with "Mh●4") as %Nomoh4.
    have NZomoh4 : length omoh4 ≠ 0 by destruct omoh4; try done; lia.
    iDestruct (head_tail_omo_len_cmp with "Mt●4 HeadSeenTail4") as %Leomoh4omot4.

    iAssert (⌜ match (rlV !! aidt) with
      | Some k => k < length omot4
      | None => True
      end ⌝)%I with "[-]" as %rlVaidtINomot4.
    { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
      iSimpl in "COND_Mt2". iDestruct "COND_Mt2" as (???) "[omot◯ (%EQ & %Het & _)]".
      inversion EQ. subst k. clear EQ.
      iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 omot◯") as %PRE.
      eapply lookup_omo_mono in Het; [|done].
      iPureIntro. apply lookup_omo_lt_Some in Het. simpl in Het. done. }

    iMod (rcu.(Guard_acc) with "GBIγt G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V3') "[RES RESreturn]".
    iDestruct (view_join_elim' with "RES ⊒V3") as (V3'') "(#⊒V3'' & %LeV3V3'' & RES)".
    iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[_ >omot↦4]".

    wp_apply (append_only_loc_cas_only_cas_live_loc _ _ _ _ _ _ _ ∅ _ _ _ ninfo2.(node_loc)
      ninfo3.(node_loc) _ ∅ with "[$Mt●4 $⊒Mt2 $omot↦4 $⊒V3'']"); try done; [solve_ndisj|..].
    iIntros (b4 et4 gent4 vt4 Vt4 V4 mot4' omot4' eVt4 eVtn4)
      "(Pures & #MAXgen_et4 & #et4✓eVt4 & #etn4✓eVtn4 & Mt●4 & #⊒V4 & #Mt◯4@V4 & omot↦4 & CASE)".
    iDestruct "Pures" as %(Eqgent4 & eVt4EV & LeV3''V4).

    iMod ("RESreturn" with "[omot↦4]") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[omot↦4] ⊒V4").
      repeat iExists _. iFrame "omot↦4 HistInv". done. }
    iModIntro.

    iDestruct "CASE" as "[(Pures & _) | [Pures sVw4]]".
    { (* CAS failed *)
      iDestruct "Pures" as %(-> & NEq & -> & Homot4' & eVtn4EV & eVtn4SYNC).

      (* Close the invariant *)
      iMod ("Hclose" with "[M●4 Mh●4 Mt●4 CL●4 BRh4 BRt4 AllNodes4 NPB4 MONO4 B↦]") as "_".
      { repeat iExists _. iFrame "QInfo M●4 Mh●4 Mt●4 CL●4". rewrite Homot4' omo_insert_r_write_op omo_insert_r_length.
        iFrame "B↦ BRh4 BRt4 AllNodes4 NPB4 MONO4 AllPrevLinks4 AllHeadMsg4 HeadLastMsg4 AllTailMsg4".
        iFrame "EnqSeen4 AllEvents4 HeadSeenTail4". done. }

      iModIntro. wp_seq. wp_let. wp_op. wp_if.
      iApply ("IH" with "G AU n† n↦ n_1↦"). }

    (* CAS success *)
    iDestruct "Pures" as %(-> & -> & ->).
    iDestruct "sVw4" as (Vw4 (Eqmot4' & Homot4' & eVtn4EV & eVtn4SYNC & LeVt4Vw4 &
      NEqVt4Vw4 & NLeV4Vt4 & NEqV3''V4 & LeV4Vw4)) "_".

    (* Exploit ABA-freedom to prove `gent2 = length omot4 - 1` *)
    iAssert (⌜ rlV !! aidt ⊑ Some (length omot4 - 1) ⌝)%I with "[-]" as %HrlVaidtgent4.
    { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
      iAssert (⌜ k ≤ length omot4 - 1 ⌝)%I with "[-]" as %Le; [|done].
      iPureIntro. lia. }

    iDestruct (big_sepL_lookup with "AllTailMsg4") as (eVt4' ninfo4 Vt4' eVenq4)
      "(et4✓eVt4' & ninfo4✓eVenq4 & CL@gent4 & γt@gent4↦rcu & (%eVt4'EV & %LeSYNCVt4 & %Leninfo4Vt4))"; [exact Eqgent4|].
    iDestruct (OmoEinfo_agree with "et4✓eVt4 et4✓eVt4'") as %<-.
    rewrite eVt4EV in eVt4'EV. inversion eVt4'EV. subst Vt4'. clear eVt4'EV.
    rename H0 into EQlocninfo2ninfo4.

    iAssert (@{ninfo4.(base_view)} rcu.(RcuBlockInfo) γrdom ninfo4.(node_loc) ninfo4.(node_aid) (ms_node_rtype γcl))%I
      with "[-]" as "#BIninfo4@ninfo4".
    { iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@gent4") as %CL4gent4.
      iDestruct (big_sepL_lookup with "AllNodes4") as "H"; [exact CL4gent4|].
      iDestruct "H" as (????) "(_ & _ & [BI _] & _)". iFrame "BI". }

    iCombine "G IRD GBIγt GBIninfo2" as "RES".
    iDestruct (view_at_intro_incl with "RES ⊒V2") as (V) "(#⊒V & %LeV2V & (G & IRD@V & GBIγt@V & GBIninfo2@V))".
    iAssert (|={_}=> @{V ⊔ ninfo4.(base_view)} (rcu.(Guard) γrdom γrg g rlV ∗
      rcu.(GuardedBlockInfo) γrdom γrg ninfo4.(node_loc) ninfo4.(node_aid) (ms_node_rtype γcl)))%I
      with "[G IRD@V GBIγt@V]" as ">[G #GBIninfo4]".
    { iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "G") as "G"; [solve_lat|].
      iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "IRD@V") as "IRD'"; [solve_lat|].
      iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "GBIγt@V") as "GBIγt'"; [solve_lat|].
      iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "BIninfo4@ninfo4") as "BIninfo4"; [solve_lat|].
      iDestruct (view_at_objective_iff _ (V ⊔ ninfo4.(base_view)) with "γt@gent4↦rcu") as "γt@gent4↦rcu'".
      iCombine "G IRD' GBIγt' BIninfo4 γt@gent4↦rcu'" as "RES". rewrite -view_at_fupd.
      iApply (view_at_mono with "RES"); [done|].
      iIntros "(G & #IRD & #GBIγt & #BIninfo4 & #γt@gent4↦rcu)".
      iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγt γt@gent4↦rcu BIninfo4") as "H"; [solve_ndisj|done|].
      iModIntro. iDestruct "H" as "[$ $]". }
    rewrite -EQlocninfo2ninfo4.

    iAssert (@{V ⊔ ninfo4.(base_view)} ⌜ ninfo2.(node_aid) = ninfo4.(node_aid) ⌝)%I with "[-]" as %EQaid.
    { iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "GBIninfo2@V") as "GBIninfo2'"; [solve_lat|].
      iCombine "GBIninfo2' GBIninfo4" as "RES". iApply (view_at_mono with "RES"); [done|].
      iIntros "[#GBIninfo2 #GBIninfo4]".
      by iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIninfo2 GBIninfo4") as %EQaid. }

    iDestruct (CL_idx_agree with "CL●4 CL@gent2 CL@gent4") as %->; [done..|].
    iDestruct (mono_list_idx_agree with "CL@gent2 CL@gent4") as %<-. iClear "CL@gent4".
    iEval (rewrite Nat.sub_add; [|lia]) in "CL@Sgent2".

    rewrite (_: V ⊔ ninfo2.(base_view) = V); last first.
    { clear -Leninfo2Vt2 LeV1'Vt2V2 LeV2V. solve_lat. }
    iDestruct (view_at_elim with "⊒V G") as "G".
    iDestruct (view_at_elim with "⊒V GBIninfo4") as "GBIninfo4'".
    iClear "GBIninfo4 ⊒V GBIninfo2@V". iRename "GBIninfo4'" into "GBIninfo4". clear LeV2V V.

    (* Add this new edge to RcuPointsTo, RcuPointedBy resources *)
    iDestruct "BRt4" as (Hγt4 ?) "(γt↦rcu & γt←rcu & _ & IDX & [%EQlenHγt4 %LASTHγt4])".
    iEval (rewrite -omo_write_op_length) in "IDX".
    iDestruct (mono_list_idx_agree with "CL@gent2 IDX") as %<-. iClear "IDX".

    iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@gent2") as %CL4gent2.
    iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@Sgent2") as %CL4Sgent2.
    apply lookup_lt_Some in CL4Sgent2 as LTCL4Sgent2.
    have EQCL4ninfo3 : CL4 = take (length omot4) CL4 ++ ninfo3 :: drop (length omot4 + 1) CL4.
    { rewrite -{1}(take_drop (length omot4) CL4).
      erewrite drop_S; [|done]. rewrite (_: S (length omot4) = length omot4 + 1); [|lia]. done. }
    iEval (rewrite {1}EQCL4ninfo3 /NodePointedBy big_sepL_app) in "NPB4".
    iDestruct "NPB4" as "(NPB4l & NPB4 & NPB4r)".

    iEval (rewrite take_length Nat.min_l; [|lia]) in "NPB4".
    iEval (rewrite decide_False; [|lia]) in "NPB4".
    iDestruct "NPB4" as (B4ninfo3) "[ninfo3←rcu %EQB4ninfo3]".

    iDestruct (OmoSnapOmo_get with "Mt●4") as "#omot4'◯".
    iMod (RcuPointsTo_link_obj with "γt↦rcu ninfo3←rcu") as "[γt↦rcu ninfo3←rcu]".
    iDestruct (rcu.(RcuPointsToSnap_get) (length (omo_write_op omot4)) with "γt↦rcu") as "#γt@last4↦rcu".
    { rewrite -EQlenHγt4 lookup_app_1_eq. done. }

    iAssert (NodePointedBy γrdom aidh aidt CL4 (length omoh4 - 1) (length omot4' - 1))%I with
      "[NPB4l NPB4r ninfo3←rcu]" as "NPB4".
    { rewrite /NodePointedBy {21}EQCL4ninfo3. rewrite big_sepL_app big_sepL_cons.
      iSplitL "NPB4l"; last iSplitR "NPB4r".
      - iApply (big_sepL_impl with "NPB4l"). iModIntro.
        iIntros (i ninfo Hi) "H". destruct (decide (i < length omoh4 - 1)) as [LTi|GEi]; [done|].
        iDestruct "H" as (?) "[PB %CASE]". iExists _. iFrame "PB".
        iPureIntro. destruct (decide (i = length omoh4 - 1)) as [->|NEQi]; [done|].
        rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].
        rewrite decide_True in CASE; [|lia]. subst Bn.
        rewrite Homot4' omo_append_w_length decide_True; [|lia]. done.
      - rewrite take_length (@decide_False _ (length omot4 `min` length CL4 + 0 < length omoh4 - 1)); [|lia].
        iExists _. iFrame. iPureIntro. rewrite decide_False; [|lia].
        rewrite Homot4' omo_append_w_length decide_True; [|lia].
        rewrite !decide_False in EQB4ninfo3; [|lia..]. subst B4ninfo3.
        rewrite Nat.min_l; [|lia]. rewrite union_empty_l_L Nat.add_0_r EQlenHγt4 -omo_write_op_length. done.
      - iApply (big_sepL_impl with "NPB4r"). iModIntro.
        iIntros (i ninfo Hi) "H". rewrite take_length Nat.min_l; [|lia].
        destruct (decide (length omot4 + S i < length omoh4 - 1)) as [LTi|GEi]; [done|].
        iDestruct "H" as (?) "[PB %CASE]". iExists _. iFrame "PB".
        iPureIntro. rewrite !decide_False in CASE; [|lia..]. subst Bn.
        rewrite Homot4' omo_append_w_length !decide_False; [|lia..]. done. }

    iAssert (BaseNodeRcuRes γrdom γcl γt γst qt aidt Vi (omo_write_op omot4')) with "[γt↦rcu γt←rcu]" as "BRt4".
    { repeat iExists _. iFrame. iFrame "BIγt@Vi".
      rewrite Homot4' omo_append_w_write_op app_length /= Nat.add_sub -!omo_write_op_length.
      iFrame "CL@Sgent2". iPureIntro. rewrite last_snoc app_length /=. split; [|done].
      rewrite -omo_write_op_length in EQlenHγt4. lia. }

    iAssert (AllTailMsg γg γt γcl γrdom aidt (omo_write_op omot4'))%I with "[-]" as "#AllTailMsg4'".
    { rewrite Homot4' omo_append_w_write_op. iApply big_sepL_snoc.
      iFrame "AllTailMsg4". iExists eVtn4,ninfo3,Vw4,eVenq3. rewrite -!omo_write_op_length.
      iFrame "etn4✓eVtn4 ninfo3✓eVenq3 CL@Sgent2 γt@last4↦rcu". iPureIntro. rewrite eVtn4EV.
      split_and!; try done; solve_lat. }

    (* Close the invariant *)
    iMod ("Hclose" with "[M●4 Mh●4 Mt●4 CL●4 BRh4 BRt4 AllNodes4 NPB4 MONO4 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●4 Mh●4 Mt●4 CL●4".
      iFrame "B↦ BRh4 BRt4 AllNodes4 NPB4 MONO4 AllPrevLinks4 AllHeadMsg4 HeadLastMsg4 AllTailMsg4'".
      iFrame "EnqSeen4 AllEvents4 HeadSeenTail4". done. }

    iModIntro. wp_seq. wp_let. wp_op. wp_if.
    iApply ("IH" with "G AU n† n↦ n_1↦"). }

  (* Read [None] from next field. Proceed *)
  iPoseProof "Fieldl2" as (eVl0) "(#e0✓eVl0 & %eVl0EV & CASE)".
  iAssert (⌜ el3 = 0 ⌝)%I with "[-]" as %->.
  { iDestruct "CASE" as "[%Homol2|(%&%&%&%&%& [%Homol2 _] & _)]";
    rewrite Homol2 in Eqgenl3; by inversion Eqgenl3. }
  iDestruct (OmoEinfo_agree with "el3✓eVl3 e0✓eVl0") as %<-.
  rewrite eVl3EV in eVl0EV. simpl in eVl0EV. subst vl3.
  iClear "CASE".

  (* Close the invariant *)
  iDestruct ("Close" with "[Ml2● Hgent2]") as "AllNodes3".
  { repeat iExists _. iFrame "ninfo2✓eVenq2 Ml2● RESninfo2".
    rewrite omo_insert_r_write_op. iFrame "Fieldl2". iFrame. }
  iMod ("Hclose" with "[M●3 Mh●3 Mt●3 CL●3 BRh3 BRt3 AllNodes3 NPB3 MONO3 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●3 Mh●3 Mt●3 CL●3".
    iFrame "B↦ BRh3 BRt3 AllNodes3 NPB3 MONO3 AllPrevLinks3 AllHeadMsg3 HeadLastMsg3 AllTailMsg3".
    iFrame "EnqSeen3 AllEvents3 HeadSeenTail3". done. }
  iClear "IH". iModIntro. wp_pure _ credit:"£".
  wp_pures. rewrite shift_0. wp_bind (casʳᵉˡ(_, _, _))%E.

  (* Inv access 4: perform CAS to insert the new node *)
  iInv "QInv" as (E4) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs4 ??????????? Eh4 Et4 omo4) "(%omoh4 & %omot4 & %stlist4 & %moh4 & %mot4 & %CL4 & %Mono4 &
    QInfo' & M●4 & Mh●4 & Mt●4 & CL●4 & B↦ & BRh4 & BRt4 & AllNodes4 & NPB4 & #AllPrevLinks4 & #AllHeadMsg4 & #HeadLastMsg4 &
    #AllTailMsg4 & MONO4 & #EnqSeen4 & #AllEvents4 & #HeadSeenTail4 & [%NDCL4 %NEQaidhaidt4])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 OMOt2◯") as %[_ LEomot2wr].
  iDestruct (OmoAuth_wf with "Mt●4") as %[OMO_GOODt4 _].
  iDestruct (OmoAuth_omo_nonempty with "Mt●4") as %Nomot4.
  have NZomot4 : length omot4 ≠ 0 by destruct omot4; try done; lia.
  iDestruct (OmoAuth_omo_nonempty with "Mh●4") as %Nomoh4.
  have NZomoh4 : length omoh4 ≠ 0 by destruct omoh4; try done; lia.
  iDestruct (head_tail_omo_len_cmp with "Mt●4 HeadSeenTail4") as %Leomoh4omot4.

  iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@gent2") as %HCL4gent2.
  iDestruct (big_sepL_lookup_acc with "AllNodes4") as "[Inner Close]"; [exact HCL4gent2|].
  iDestruct "Inner" as (eVenq2' El2' omol2' mol2') "(Ml2● & #ninfo2✓eVenq2' & _ & #Fieldl2' & Hgent2)".
  iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo2✓eVenq2'") as %<-.
  iClear "ninfo2✓eVenq2'".

  iAssert (⌜ if decide (gent2 = (length CL4 - 1)%nat) then length (omo_write_op omol2') = 1
              else length (omo_write_op omol2') = 2 ⌝)%I with "[-]" as %Hgent2.
  { iDestruct "Fieldl2'" as (eVl0) "(#e0✓eVl0' & %eVl0EV & CASE)".
    destruct (decide (gent2 = (length CL4 - 1)%nat)) as [->|NEQ].
    - iDestruct "CASE" as "[%Homol2'|(%&%&%&%&%& _ & CL@next & _)]"; [by rewrite Homol2'|].
      rewrite (Nat.sub_add 1 (length CL4)); [|by destruct CL4; simpl; try lia].
      iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@next") as %HCL4Lookup%lookup_lt_Some. lia.
    - have [ninfo Hninfo] : is_Some (CL4 !! (S gent2)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HCL4gent2. lia. }
      iDestruct (big_sepL_lookup with "AllPrevLinks4") as "PrevLinkInfo"; [exact Hninfo|].
      iDestruct "PrevLinkInfo" as (??) "(CL@gent2' & _ & OMOl'◯ & %LEN)".
      iDestruct (mono_list_idx_agree with "CL@gent2 CL@gent2'") as %<-. iClear "CL@gent2'".
      iDestruct "CASE" as "[%Homol2'|(%&%&%&%&%& [%Homol2' _] & CL@next & _)]"; [|by rewrite Homol2'].
      iDestruct (OmoAuth_OmoSnapOmo with "Ml2● OMOl'◯") as %[_ LEwr%prefix_length].
      rewrite Homol2' -omo_write_op_length LEN /= in LEwr. lia. }

  iAssert (⌜ length omoh4 ≤ length CL4 ⌝)%I with "[-]" as %LEomoh4CL4.
  { destruct (le_lt_dec (length omoh4) (length CL4)) as [LE|LT]; [iPureIntro; done|].
    have [eh Heh] : is_Some (omo_write_op omoh4 !! (length omoh4 - 1)%nat).
    { rewrite lookup_lt_is_Some -omo_write_op_length. lia. }
    iDestruct (big_sepL_lookup with "AllHeadMsg4") as "H"; [exact Heh|].
    iDestruct "H" as (??????) "(_ & _ & _ & _ & _ & IDX & _)".
    iDestruct (mono_list_auth_idx_lookup with "CL●4 IDX") as %Hidx.
    apply lookup_lt_Some in Hidx. lia. }

  iMod (append_only_loc_cas_only_from_na_rel _ _ ((n >> 1) ↦ #v) with "n_1↦ n↦") as (γln γsn V3' eVn0)
    "(#⊒V3' & Mn● & [#Mn◯ n_1↦] & omon↦ & WCOMMITn & #en0✓eVn0 & [%eVn0EV _])"; [done|].
  iDestruct (view_at_intro_incl with "omon↦ ⊒V3'") as (V3'') "(#⊒V3'' & %LeV3'V3'' & omon↦)".

  (* Get `append_only_loc` protected by the RCU *)
  iMod (rcu.(Guard_acc) with "GBIninfo2 G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V3''') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V3''") as (V3'''') "(#⊒V3'''' & %LeV3''V3'''' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>#IDX & >%EQaid & _ & >omol2↦ & >ro↦)".
  iEval (rewrite view_at_objective_iff) in "IDX".
  iDestruct (CL_idx_agree with "CL●4 CL@gent2 IDX") as %<-; [done..|].
  iDestruct (mono_list_idx_agree with "CL@gent2 IDX") as %<-. iClear "IDX". clear EQaid.
  rewrite shift_0.

  set V3''''' := V3 ⊔ V3''''.
  iCombine "⊒V3 ⊒V3''''" as "⊒V3'''''".
  rewrite monPred_in_view_op. replace (V3 ⊔ V3'''') with V3''''' by done.
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ ∅ _ _ _ (LitInt 0%Z) n _ ∅
    with "[$Ml2● $Ml2◯ $omol2↦ $⊒V3''''']"); try done; [solve_ndisj|].

  iIntros (b4 el4 genl4 vl4 Vl4 V4 mol4 omol4 eVl4 eVln4)
    "(Pures & #MAXgen_el4 & #el4✓eVl4 & #eln4✓eVln4 & Ml2● & #⊒V4 & #Ml2◯4@V4 & omol2↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3'''''V4).

  iMod ("RESreturn" with "[omol2↦ ro↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol2↦ ro↦] ⊒V4").
    repeat iExists _. rewrite shift_0. iFrame "omol2↦ ro↦ HistInv CL@gent2". done. }
  iModIntro.

  have LeV0'V4 : V0' ⊑ V4 by solve_lat.
  have LeV2V4 : V2 ⊑ V4.
  { clear -LeV2V2'' LeV2''Vl3V3 LeV3'''''V4. solve_lat. }
  iDestruct (view_at_mono_2 _ V4 with "QueueLocal@V0'") as "QueueLocal@V4"; [done|].
  iDestruct (view_at_mono_2 _ V4 with "⊒Mt2'@V2") as "#Mt◯2@V4"; [done|].

  iDestruct "CASE" as "[[Pures _] | [Pures sVw4]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEq & -> & Homol4 & eVln4EV & eVln4SYNC).
    iDestruct ("Close" with "[Ml2● Hgent2]") as "AllNodes4".
    { repeat iExists _. iFrame "Ml2● ninfo2✓eVenq2 RESninfo2".
      subst omol4. rewrite omo_insert_r_write_op. iFrame "Fieldl2' Hgent2". }

    (* Close the invariant *)
    iMod ("Hclose" with "[M●4 Mh●4 Mt●4 CL●4 BRh4 BRt4 AllNodes4 NPB4 MONO4 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●4 Mh●4 Mt●4 CL●4".
      iFrame "B↦ BRh4 BRt4 AllNodes4 NPB4 MONO4 AllPrevLinks4 AllHeadMsg4 HeadLastMsg4 AllTailMsg4".
      iFrame "EnqSeen4 AllEvents4 HeadSeenTail4". done. }

    iMod "AU" as (γs4' E4' omo4' stlist4') "[>M●4 [_ Commit]]".

    iMod ("Commit" $! false V4 E4' _ _ M with "[M●4]") as "HΦ".
    { iFrame "⊒V4 M●4 QueueLocal@V4". done. }

    iModIntro. wp_if.
    iDestruct (view_at_elim with "⊒V3'' omon↦") as "omon↦".
    iMod (append_only_loc_to_na with "HistInv Mn● omon↦") as (???) "[n↦ _]"; [solve_ndisj|].
    iDestruct (view_at_elim with "⊒V3' n_1↦") as "n_1↦".
    wp_apply (wp_delete _ tid 2 _ [ v0; #v] with "[$n† n↦ n_1↦]"); [done|done|..].
    { rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }
    iIntros "_". wp_pures. iApply ("HΦ" with "G"). }

  (* CAS success, commit [Enq] *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw4" as (Vw4 (Eqmol4 & Homol4 & eVln4EV & eVln4SYNC & LeVl4Vw4 & NEqVl4Vw4 &
    NLeV4Vl4 & NEqV3'''''V4 & LeV4Vw4)) "(_ & _ & WCOMMIT)".

  iPoseProof "Fieldl2'" as (eVl0) "(#e0✓eVl0' & %eVl0EV & CASE)".
  iDestruct (OmoEinfo_agree with "e0✓eVl0 e0✓eVl0'") as %<-. iClear "e0✓eVl0'".
  iDestruct "CASE" as "[%Homol2'|(%&%&%&%&%& (%Homol2' & _ & %eVlEV & _) & _ & el✓eVl & _)]"; last first.
  { rewrite omo_write_op_length !Homol2' /= in Eqgenl4. inversion Eqgenl4. subst el.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 el✓eVl") as %<-.
    rewrite eVl4EV in eVlEV. inversion eVlEV. }

  destruct (decide (gent2 = (length CL4 - 1)%nat)) as [->|NEQ]; [|rewrite Homol2' /= in Hgent2; lia].
  iDestruct (big_sepL_lookup with "EnqSeen4") as "Info"; [exact HCL4gent2|].
  iDestruct "Info" as (CLp eVenq2' Mp) "(CLp◯ & %LENeq & ninfo2✓eVenq2' & _ & Mp◯@SYNC & Mp_CLp)".
  iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo2✓eVenq2'") as %<-. iClear "ninfo2✓eVenq2'". simpl.
  iDestruct (view_at_mono_2 _ V4 with "Mp◯@SYNC") as "#Mp◯@V4"; [solve_lat|].

  iAssert (⌜ length CL4 = length omot4 ⌝)%I with "[-]" as %EQlenCL4omot4.
  { iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 OMOt2◯") as %PRE.
    rewrite -lookup_omo_wr_event in Eqgent2.
    eapply lookup_omo_mono in Eqgent2 as Eqgent2'; [|done].
    apply lookup_omo_lt_Some in Eqgent2' as LT. simpl in LT.

    have [ef Hef] : is_Some (omo_write_op omot4 !! (length omot4 - 1)).
    { rewrite lookup_lt_is_Some -omo_write_op_length. lia. }
    iDestruct (big_sepL_lookup with "AllTailMsg4") as "H"; [exact Hef|].
    iDestruct "H" as (????) "(_ & _ & IDX & _)".
    iDestruct (mono_list_auth_idx_lookup with "CL●4 IDX") as %Hidx.
    apply lookup_lt_Some in Hidx. iPureIntro. lia. }

  iPoseProof "QueueLocal@V0'" as (???????????????) "(_ & _ & _ & M◯@V0' & _)".
  clear γh0 γt0 γsh0 γst0 γcl0 γm0 lrdom0 qh0 qt0 aidh0 aidt0 Vi0 Mh0 Mt0 CL.
  iDestruct (view_at_mono_2 _ V4 with "M◯@V0'") as "M◯@V4"; [solve_lat|].
  iDestruct (OmoEview_union_obj with "M◯@V4 Mp◯@V4") as "M◯'@V4".
  iDestruct (eView_Enq_exact_union with "M_CL0 Mp_CLp CL◯0 CLp◯") as (CLp') "(#Mp'_CLp' & #CLp◯' & %LENCLp')".
  iAssert (⌜ length CLp' = length CL4 ⌝)%I with "[-]" as %LENCLp''.
  { rewrite Nat.sub_add in LENeq; [|by destruct CL4; simpl; try lia]. rewrite LENeq in LENCLp'.
    iDestruct (mono_list_auth_lb_valid with "CL●4 CL◯0") as %[_ LECL3CL0%prefix_length].
    iPureIntro. lia. }

  iDestruct "HeadLastMsg4" as (eh deqid st' gen CLh eVh M'') "(#deqid↦eh & #deqid↪st' & #eh✓eVh &
    #CLh◯ & %LENCLh & #M''◯ & #M''_CLh & #MAXgen_deqid & (%LAST & %Hgen & %Hst'dropdrop) & BIG1)".
  iDestruct (mono_list_auth_lb_valid with "CL●4 CLh◯") as %[_ LECLhCL4%prefix_length].

  (* Register this new node into the domain of RCU *)
  iAssert (|==> @{V4} (∃ γdn, (n >> data) ro↦{γdn} #v ∗ (n >> data) ro⊒{γdn} #v))%I
    with "[n_1↦]" as ">(%γdn & n_1↦ & #⊒n_1@V4)".
  { rewrite -view_at_bupd. iApply (view_at_mono with "n_1↦").
    { clear -LeV3'V3'' LeV3''V3'''' LeV3'''''V4. solve_lat. }

    iIntros "n_1↦".
    iMod (ROPtsTo_from_na with "n_1↦") as (γdn) "n_1↦".
    iDestruct (ROPtsTo_ROSeen with "n_1↦") as "#⊒n_1".
    iModIntro. iExists _. iFrame "n_1↦ ⊒n_1". }

  iMod (RcuDomain_register_obj V4 (ms_node_rtype γcl) (list_to_set (node_aid <$> CL4))
    (λ a4, ⎡mono_list_auth_own γcl 1 (CL4 ++ [mkNodeInfo (length E4) γln γsn γdn #v n a4 V4])⎤)%I
    with "[IRD] [n†] [n_1↦ omon↦ CL●4]") as "H"; [solve_ndisj|..].
  { iDestruct "QueueLocal@V4" as (???????????????) "(QInfo' & _ & IRD@V4 & _)".
    iEval (rewrite view_at_objective_iff) in "QInfo'".
    iDestruct (QueueBaseInfo_agree with "QInfo QInfo'") as %EQ.
    destruct EQ as (<- & <- & <- & <- & <- & <- & _ & <- & <- & <- & <- & <- & <-).
    iFrame "IRD@V4". }
  { simpl. rewrite (_: Z.to_nat 2 = 2); [|lia]. iFrame "n†". }
  { iIntros (a4) "%a4NIN".

    iMod (mono_list_auth_own_update with "CL●4") as "[CL●4 #CL◯4']".
    { have H : CL4 ⊑ CL4 ++ [mkNodeInfo (length E4) γln γsn γdn #v n a4 V4] by apply prefix_app_r.
      exact H. }
    iModIntro. iFrame "CL●4".
    iDestruct (mono_list_idx_own_get (length CL4) with "CL◯4'") as "IDX".
    { rewrite lookup_app_1_eq. done. }

    repeat iExists _. iFrame "IDX HistInv". iSplitR; [iPureIntro; done|].
    iDestruct (view_at_mono_2 _ V4 with "omon↦") as "omon↦".
    { clear -LeV3''V3'''' LeV3'''''V4. solve_lat. }
    rewrite shift_0. iFrame "n_1↦ omon↦". }
  iDestruct "H" as (a4) "(%FRESHa4 & #BIninfo4@V4 & ninfo4↦rcu & ninfo4←rcu & CL●4)".
  iEval (rewrite view_at_objective_iff) in "CL●4".
  iDestruct (mono_list_lb_own_get with "CL●4") as "#CL◯4'".
  iDestruct (mono_list_idx_own_get (length CL4) with "CL◯4'") as "CL@new"; [by apply lookup_app_1_eq|].

  set enqId := length E4.
  set M' := {[enqId]} ∪ (M ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ Mp)).
  set egV' := mkOmoEvent (Enq v) V4 M'.
  set E4' := E4 ++ [egV'].
  have SubE4E4' : E4 ⊑ E4' by apply prefix_app_r.
  set ninfo4 := mkNodeInfo enqId γln γsn γdn #v n a4 V4.
  set CL4' := CL4 ++ [ninfo4].

  iMod "AU" as (????) "[>M●4' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●4 M●4'") as %(<- & <- & <- & <-).
  iCombine "M●4 M●4'" as "M●4".

  iDestruct (OmoAuth_stlist_nonempty with "M●4") as %NEQstlist4.
  have [st Hst] : is_Some (last stlist4) by rewrite last_is_Some.
  iMod (OmoAuth_insert_last with "M●4 M◯'@V4 WCOMMIT []")
    as "(M●4 & #M◯''@V4 & #enqId↦eln4 & #enqId✓egV' & #enqId↪st & WCOMMIT)".
  { have ? : omo.step enqId egV' st (st ++ [(enqId, v, egV'.(sync), egV'.(eview))]);
      [|by iPureIntro; split_and!].
    eapply queue_step_Enq; try done. subst egV' M'. set_solver-. }
  iMod (OmoHb_new_1 with "M●4 enqId✓egV' eln4✓eVln4") as "[M●4 #enqId⊒eln4]"; [rewrite eVln4SYNC;solve_lat|].
  iDestruct (OmoHbToken_finish with "M●4") as "[M●4 M●4']".
  iDestruct (OmoLe_get_append_w with "M●4 ninfo2✓eVenq2") as "#ninfo2≤enqId".

  iAssert (⌜ length El2' ≠ 0 ⌝)%I with "[-]" as %NEQlenEl2'.
  { destruct El2'; [|done]. iDestruct (OmoAuth_wf with "Ml2●") as %[OMO_GOOD _].
    have EQ1 : lookup_omo omol4 (wr_event 0) = Some 0 by rewrite lookup_omo_wr_event Homol4 omo_append_w_write_op Homol2'.
    have EQ2 : lookup_omo omol4 (wr_event 1) = Some 0 by rewrite lookup_omo_wr_event Homol4 omo_append_w_write_op Homol2'.
    eapply lookup_omo_inj in EQ2 as INJ; [|exact OMO_GOOD|exact EQ1]. inversion INJ. }
  iDestruct (OmoSnapOmo_get with "Ml2●") as "#OMOl4◯".
  iDestruct ("Close" with "[Ml2● Hgent2]") as "AllNodes4".
  { repeat iExists _. iFrame "ninfo2✓eVenq2 RESninfo2". iFrame.
    iExists eVl3. iFrame "e0✓eVl0". iSplit; [by rewrite eVl3EV|]. iRight.
    iExists (length El2'),eVln4,ninfo4,egV',Vw4. subst omol4. rewrite omo_append_w_write_op.
    rewrite (Nat.sub_add 1 (length CL4)); [|by destruct CL4; simpl; try lia].
    iDestruct (view_at_mono_2 _ V4 with "Mn◯") as "Mn◯@V4".
    { clear -LeV3'V3'' LeV3''V3'''' LeV3'''''V4. solve_lat. }
    iFrame "#". iPureIntro. rewrite eVln4EV. split_and!; try done.
    rewrite Homol2'. clear. simplify_list_eq. done. }

  iAssert (AllNodes γg γcl γrdom CL4')%I with "[Mn● AllNodes4]" as "AllNodes4".
  { subst CL4'. iApply big_sepL_snoc. iFrame "AllNodes4".
    repeat iExists _. iFrame "enqId✓egV' Mn●". iSplitL.
    { have ? : V3' ⊑ V4.
      { clear -LeV3'V3'' LeV3''V3'''' LeV3'''''V4. solve_lat. }
      iFrame "BIninfo4@V4 ⊒n_1@V4 Mn◯". }
    iSplitL; [|iPureIntro; exists v; split_and!; try done; lia].
    iExists eVn0. iFrame "en0✓eVn0". iSplit; [by rewrite eVn0EV|]. by iLeft. }

  iAssert (AllPrevLinks γg γcl CL4')%I with "[-]" as "#AllPrevLinks4'".
  { subst CL4'. iApply big_sepL_snoc. iFrame "AllPrevLinks4".
    replace (length CL4) with (S (length CL4 - 1)); last first.
    { destruct CL4; [done|]. rewrite cons_length /=. lia. }
    replace (S (length CL4 - 1) - 1) with (length CL4 - 1) by lia.
    repeat iExists _. iFrame "CL@gent2 ninfo2≤enqId OMOl4◯".
    iPureIntro. subst omol4. rewrite omo_append_w_length omo_write_op_length Hgent2. lia. }

  set omo4' := omo_append_w omo4 enqId [].
  iAssert (HeadLastMsg γg γh γs4 γcl (omo_write_op omo4') (omo_write_op omoh4) CL4')%I
    with "[BIG1 WCOMMITn]" as "HeadLastMsg4".
  { repeat iExists _. iFrame "deqid↦eh deqid↪st' eh✓eVh CLh◯ M''◯ M''_CLh MAXgen_deqid BIG1".
    iSplitR; [done|].
    have Hgen' : omo_write_op omo4' !! gen = Some deqid.
    { subst omo4'. rewrite omo_append_w_write_op. by apply lookup_app_l_Some. }
    iPureIntro. split_and!; try done. subst omo4' CL4'. rewrite omo_append_w_write_op.
    rewrite (drop_app_le (omo_write_op omo4)); [|by apply lookup_lt_Some in Hgen; lia].
    rewrite -fmap_drop. rewrite drop_app_le; [|lia].
    clear -Hst'dropdrop. simplify_list_eq. rewrite -Hst'dropdrop. simplify_list_eq. done. }

  iAssert (eView_Enq_exact γg M' CL4')%I with "[-]" as "#M'_CL4'".
  { iDestruct (mono_list_auth_lb_valid with "CL●4 CLp◯'") as %[_ SubCLp'CL4']. iSplit.
    - subst CL4'. iApply big_sepL_forall. iIntros "%i %ninfo %Hi".
      destruct (decide (i = length CL4)) as [->|NEQ].
      + rewrite lookup_app_1_eq in Hi. inversion Hi. subst M'. iPureIntro. set_solver-.
      + apply (prefix_lookup_inv CLp') in Hi; [..|done]; last first.
        { rewrite lookup_lt_is_Some LENCLp''. apply lookup_lt_Some in Hi. rewrite app_length /= in Hi. lia. }
        iDestruct "Mp'_CLp'" as "[Mp'_CLp' _]". iDestruct (big_sepL_lookup with "Mp'_CLp'") as %INCL; [exact Hi|].
        iPureIntro. subst M'. clear -INCL. set_solver.
    - iApply big_sepS_intro. iIntros "%e %eIncl". subst M'.
      destruct (decide (e = enqId)) as [->|NEQ].
      + iModIntro. iExists egV'. iFrame "enqId✓egV'".
        subst egV' CL4'. simpl. iPureIntro. rewrite !fmap_app /=. set_solver-.
      + have INCL : e ∈ (M ∪ {[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ Mp) by clear -eIncl NEQ; set_solver.
        iDestruct "Mp'_CLp'" as "[_ Mp'_CLp']".
        iDestruct (big_sepS_elem_of _ _ e with "Mp'_CLp'") as (eV) "[e✓eV HeV]"; [clear -INCL; set_solver|].
        iModIntro. iExists eV. iFrame "e✓eV". destruct (eV.(omo_event.type)); try done;
        iDestruct "HeV" as %HeV; iPureIntro; eapply elem_of_prefix; try done; apply fmap_prefix; done. }

  replace ({[length E4]} ∪ (M ∪ ({[ninfo2.(enq_eid)]} ∪ eVenq2.(eview) ∪ Mp))) with M' by set_solver-.
  iAssert (OmoUB γg M' enqId)%I with "[-]" as "#MAXgen_enqId".
  { rewrite /OmoUB (big_sepS_forall _ M'). iIntros "%e %eIncl".
    iDestruct (OmoAuth_OmoEview_obj with "M●4 M◯''@V4") as %MIncl.
    specialize (MIncl _ eIncl).
    iDestruct (OmoEinfo_get' with "M●4") as (eV) "#e✓eV"; [exact MIncl|].
    iDestruct (OmoLe_get_append_w with "M●4 e✓eV") as "#e≤enqId". done. }

  iDestruct (OmoUB_singleton with "enqId✓egV'") as "MAXenqId".
  iDestruct (big_sepS_subseteq _ _ M with "MAXenqId") as "MAXenqId'"; [set_solver-|].
  iMod ("Commit" $! true V4 E4' _ _ M' with "[M●4' WCOMMIT]") as "HΦ".
  { iFrame "⊒V4 M●4' WCOMMIT MAXenqId'". iSplit.
    - iDestruct "QueueLocal@V4" as (???????????????) "(QInfo' & _ & IRD@V4 & _ & Mh◯@V4 & Mt◯@V4 & _ & ⊒Vi@V4 & _)".
      iEval (rewrite view_at_objective_iff) in "QInfo'".
      iDestruct (QueueBaseInfo_agree with "QInfo QInfo'") as %EQ.
      destruct EQ as (<- & <- & <- & <- & <- & <- & _ & <- & <- & <- & <- & <- & <-).
      repeat iExists _. iFrame "QInfo QInv IRD@V4 M◯''@V4 Mh◯@V4 Mt◯@V4 CL◯4' M'_CL4' ⊒Vi@V4". iPureIntro.
      unfold not. intros H. apply (f_equal length) in H. subst CL4'. rewrite app_length /= in H. lia.
    - iPureIntro. split_and!; try done; [|solve_lat|set_solver-]. by eexists. }

  have NDCL4' : NoDup (node_aid <$> CL4').
  { subst CL4'. rewrite fmap_app /=. apply NoDup_app. split; [done|].
    split; [|apply NoDup_singleton].
    intros a aIN. unfold not. intros H. rewrite elem_of_list_singleton in H. subst a.
    apply FRESHa4. rewrite elem_of_list_to_set. done. }

  iAssert (NodePointedBy γrdom aidh aidt CL4' (length omoh4 - 1) (length omot4 - 1))%I
    with "[NPB4 ninfo4←rcu]" as "NPB4".
  { iApply big_sepL_snoc. iFrame "NPB4".
    rewrite (@decide_False _ (length CL4 < length omoh4 - 1)); [|lia].
    iExists _. iFrame "ninfo4←rcu". iPureIntro.
    rewrite !decide_False; [|lia..]. done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[M●4 Mh●4 Mt●4 CL●4 BRh4 BRt4 AllNodes4 NPB4 MONO4 HeadLastMsg4 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●4 Mh●4 Mt●4 CL●4".
    iFrame "B↦ BRh4 BRt4 AllNodes4 NPB4 MONO4 AllPrevLinks4 AllHeadMsg4 AllTailMsg4".
    iFrame "EnqSeen4 AllEvents4 HeadSeenTail4 HeadLastMsg4". iNext.
    iSplitL; last iSplitL; last iSplitL; [..|iPureIntro; done].
    - iApply big_sepL_singleton. rewrite /PrevLinkInfo.
      rewrite (_: length CL4 + 0 = S (length CL4 - 1)); [|lia].
      repeat iExists _. iFrame "CL@gent2 ninfo2≤enqId OMOl4◯".
      iPureIntro. rewrite Homol4 omo_append_w_length omo_write_op_length Homol2'. done.
    - iApply big_sepL_singleton. iExists CL4',_,M. iFrame "CL◯4' enqId✓egV'".
      rewrite (_: M' = {[ninfo4.(enq_eid)]} ∪ egV'.(eview) ∪ M); [|set_solver-].
      iFrame "MAXgen_enqId M'_CL4' M◯''@V4". iPureIntro. rewrite app_length /=. lia.
    - iApply big_sepL_singleton. done. }

  iModIntro. wp_pure _ credit:"£". wp_pures. wp_read. wp_bind (casʳᵉˡ(_, _, _))%E.

  (* Inv access 5: advance tail pointer after insertion *)
  iInv "QInv" as (E5) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs5 ??????????? Eh5 Et5 omo5) "(%omoh5 & %omot5 & %stlist5 & %moh5 & %mot5 & %CL5 & %Mono5 &
    QInfo' & M●5 & Mh●5 & Mt●5 & CL●5 & B↦ & BRh5 & BRt5 & AllNodes5 & NPB5 & #AllPrevLinks5 & #AllHeadMsg5 & #HeadLastMsg5 &
    #AllTailMsg5 & MONO5 & #EnqSeen5 & #AllEvents5 & #HeadSeenTail5 & [%NDCL5 %NEQaidhaidt5])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoAuth_OmoSnapOmo with "Mt●5 OMOt2◯") as %[_ LEomot2wr5].
  iDestruct (OmoAuth_wf with "Mt●5") as %[OMO_GOODt5 _].
  iDestruct (OmoAuth_omo_nonempty with "Mt●5") as %Nomot5.
  have NZomot5 : length omot5 ≠ 0 by destruct omot5; try done; lia.
  iDestruct (OmoAuth_omo_nonempty with "Mh●5") as %Nomoh5.
  have NZomoh5 : length omoh5 ≠ 0 by destruct omoh5; try done; lia.
  iDestruct (head_tail_omo_len_cmp with "Mt●5 HeadSeenTail5") as %Leomoh5omot5.

  iMod (rcu.(Guard_acc) with "GBIγt G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V4') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V4") as (V4'') "(#⊒V4'' & %LeV4V4'' & RES)".
  iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[_ >omot↦5]".

  iAssert (⌜ match (rlV !! aidt) with
    | Some k => k < length omot5
    | None => True
    end ⌝)%I with "[-]" as %rlVaidtINomot5.
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
    iSimpl in "COND_Mt2". iDestruct "COND_Mt2" as (???) "[omot◯ (%EQ & %Het & _)]".
    inversion EQ. subst k. clear EQ.
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●5 omot◯") as %PRE.
    eapply lookup_omo_mono in Het; [|done].
    iPureIntro. apply lookup_omo_lt_Some in Het. simpl in Het. done. }

  wp_apply (append_only_loc_cas_only_cas_live_loc _ _ _ _ _ _ _ ∅ _ _ _ ninfo2.(node_loc) n _ ∅
    with "[$Mt●5 $Mt◯ $omot↦5 $⊒V4'']"); try done; [solve_ndisj|..].

  iIntros (b5 et5 gent5 vt5 Vt5 V5 mot5' omot5' eVt5 eVtn5)
    "(Pures & #MAXgen_et5 & #et5✓eVt5 & #etn5✓eVtn5 & Mt●5 & #⊒V5 & #Mt◯5@V5 & omot↦5 & CASE)".
  iDestruct "Pures" as %(Eqgent5 & eVt5EV & LeV4''V5).

  iMod ("RESreturn" with "[omot↦5]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦5] ⊒V5").
    repeat iExists _. iFrame "omot↦5 HistInv". done. }
  iModIntro.

  iDestruct "CASE" as "[(Pures & _) | [Pures sVw5]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEq & -> & Homot5' & eVtn5EV & eVtn5SYNC).

    (* Close the invariant *)
    iMod ("Hclose" with "[M●5 Mh●5 Mt●5 CL●5 BRh5 BRt5 AllNodes5 NPB5 MONO5 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●5 Mh●5 Mt●5 CL●5". rewrite Homot5' omo_insert_r_write_op omo_insert_r_length.
      iFrame "B↦ BRh5 BRt5 AllNodes5 NPB5 MONO5 AllPrevLinks5 AllHeadMsg5 HeadLastMsg5 AllTailMsg5".
      iFrame "EnqSeen5 AllEvents5 HeadSeenTail5". done. }

    iModIntro. wp_pures. iApply ("HΦ" with "G"). }

  (* CAS success *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw5" as (Vw5 (Eqmot5' & Homot5' & eVtn5EV & eVtn5SYNC & LeVt5Vw5 &
    NEqVt5Vw5 & NLeV5Vt5 & NEqV4V5 & LEV5Vw5)) "_".

  (* Exploit ABA-freedom to prove `gent2 = length omot4 - 1` *)
  iAssert (⌜ rlV !! aidt ⊑ Some (length omot5 - 1) ⌝)%I with "[-]" as %HrlVaidtgent5.
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
    iAssert (⌜ k ≤ length omot5 - 1 ⌝)%I with "[-]" as %Le; [|done].
    iPureIntro. lia. }

  iDestruct (big_sepL_lookup with "AllTailMsg5") as (eVt5' ninfo5 Vt5' eVenq5)
    "(et5✓eVt5' & ninfo5✓eVenq5 & CL@gent5 & γt@gent5↦rcu & (%eVt5'EV & %LeSYNCVt5 & %Leninfo5Vt5))"; [exact Eqgent5|].
  iDestruct (OmoEinfo_agree with "et5✓eVt5 et5✓eVt5'") as %<-.
  rewrite eVt5EV in eVt5'EV. inversion eVt5'EV. subst Vt5'. clear eVt5'EV.
  rename H0 into EQlocninfo2ninfo5.

  iAssert (@{ninfo5.(base_view)} rcu.(RcuBlockInfo) γrdom ninfo5.(node_loc) ninfo5.(node_aid) (ms_node_rtype γcl))%I
    with "[-]" as "#BIninfo5@ninfo5".
  { iDestruct (mono_list_auth_idx_lookup with "CL●5 CL@gent5") as %CL5gent5.
    iDestruct (big_sepL_lookup with "AllNodes5") as "H"; [exact CL5gent5|].
    iDestruct "H" as (????) "(_ & _ & [BI _] & _)". iFrame "BI". }

  iCombine "G IRD GBIγt GBIninfo2" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V2") as (V) "(#⊒V & %LeV2V & (G & IRD@V & GBIγt@V & GBIninfo2@V))".
  iAssert (|={_}=> @{V ⊔ ninfo5.(base_view)} (rcu.(Guard) γrdom γrg g rlV ∗
    rcu.(GuardedBlockInfo) γrdom γrg ninfo5.(node_loc) ninfo5.(node_aid) (ms_node_rtype γcl)))%I
    with "[G IRD@V GBIγt@V]" as ">[G #GBIninfo5]".
  { iDestruct (view_at_mono_2 _ (V ⊔ ninfo5.(base_view)) with "G") as "G"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo5.(base_view)) with "IRD@V") as "IRD'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo5.(base_view)) with "GBIγt@V") as "GBIγt'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo5.(base_view)) with "BIninfo5@ninfo5") as "BIninfo5"; [solve_lat|].
    iDestruct (view_at_objective_iff _ (V ⊔ ninfo5.(base_view)) with "γt@gent5↦rcu") as "γt@gent5↦rcu'".
    iCombine "G IRD' GBIγt' BIninfo5 γt@gent5↦rcu'" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "(G & #IRD & #GBIγt & #BIninfo5 & #γt@gent5↦rcu)".
    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγt γt@gent5↦rcu BIninfo5") as "H"; [solve_ndisj|done|].
    iModIntro. iDestruct "H" as "[$ $]". }
  rewrite -EQlocninfo2ninfo5.

  iAssert (@{V ⊔ ninfo5.(base_view)} ⌜ ninfo2.(node_aid) = ninfo5.(node_aid) ⌝)%I with "[-]" as %EQaid.
  { iDestruct (view_at_mono_2 _ (V ⊔ ninfo5.(base_view)) with "GBIninfo2@V") as "GBIninfo2'"; [solve_lat|].
    iCombine "GBIninfo2' GBIninfo5" as "RES". iApply (view_at_mono with "RES"); [done|].
    iIntros "[#GBIninfo2 #GBIninfo5]".
    by iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIninfo2 GBIninfo5") as %EQaid. }

  iDestruct (CL_idx_agree with "CL●5 CL@gent2 CL@gent5") as %EQ; [done..|].
  have EQlenCL4omot5 : length omot5 = length CL4 by lia. clear EQ. rewrite EQlenCL4omot5.
  iDestruct (mono_list_idx_agree with "CL@gent2 CL@gent5") as %<-. iClear "CL@gent5".

  rewrite (_: V ⊔ ninfo2.(base_view) = V); last first.
  { clear -Leninfo2Vt2 LeV1'Vt2V2 LeV2V. solve_lat. }
  iDestruct (view_at_elim with "⊒V G") as "G".
  iDestruct (view_at_elim with "⊒V GBIninfo5") as "GBIninfo5'".
  iClear "GBIninfo5 ⊒V GBIninfo2@V". iRename "GBIninfo5'" into "GBIninfo5". clear LeV2V V.

  (* Add this new edge to RcuPointsTo, RcuPointedBy resources *)
  iDestruct "BRt5" as (Hγt5 ?) "(γt↦rcu & γt←rcu & _ & IDX & [%EQlenHγt5 %LASTHγt5])".
  iEval (rewrite -omo_write_op_length) in "IDX". rewrite EQlenCL4omot5.
  iDestruct (mono_list_idx_agree with "CL@gent2 IDX") as %<-. iClear "IDX".

  iDestruct (mono_list_auth_idx_lookup with "CL●5 CL@gent2") as %CL5gent2.
  iDestruct (mono_list_idx_own_get (length CL4) with "CL◯4'") as "CL@Sgent2"; [by rewrite lookup_app_1_eq|].
  iDestruct (mono_list_auth_idx_lookup with "CL●5 CL@Sgent2") as %CL5Sgent2.
  apply lookup_lt_Some in CL5Sgent2 as LTCL5Sgent2.
  have EQCL5ninfo4 : CL5 = take (length omot5) CL5 ++ ninfo4 :: drop (length omot5 + 1) CL5.
  { rewrite -{1}(take_drop (length omot5) CL5). rewrite EQlenCL4omot5.
    erewrite drop_S; [|done]. rewrite (_: S (length CL4) = length CL4 + 1); [|lia]. done. }
  iEval (rewrite {1}EQCL5ninfo4 /NodePointedBy big_sepL_app) in "NPB5".
  iDestruct "NPB5" as "(NPB5l & NPB5 & NPB5r)".

  iEval (rewrite take_length Nat.min_l; [|lia]) in "NPB5".
  iEval (rewrite decide_False; [|lia]) in "NPB5".
  iDestruct "NPB5" as (B5ninfo4) "[ninfo4←rcu %EQB5ninfo4]".

  iDestruct (OmoSnapOmo_get with "Mt●5") as "#omot5'◯".
  iMod (RcuPointsTo_link_obj with "γt↦rcu ninfo4←rcu") as "[γt↦rcu ninfo4←rcu]".
  iDestruct (rcu.(RcuPointsToSnap_get) (length (omo_write_op omot5)) with "γt↦rcu") as "#γt@last5↦rcu".
  { rewrite -EQlenHγt5 lookup_app_1_eq. done. }

  iAssert (NodePointedBy γrdom aidh aidt CL5 (length omoh5 - 1) (length omot5' - 1))%I with
    "[NPB5l NPB5r ninfo4←rcu]" as "NPB5".
  { rewrite /NodePointedBy {21}EQCL5ninfo4. rewrite big_sepL_app big_sepL_cons.
    iSplitL "NPB5l"; last iSplitR "NPB5r".
    - iApply (big_sepL_impl with "NPB5l"). iModIntro.
      iIntros (i ninfo Hi) "H". destruct (decide (i < length omoh5 - 1)) as [LTi|GEi]; [done|].
      iDestruct "H" as (?) "[PB %CASE]". iExists _. iFrame "PB".
      iPureIntro. destruct (decide (i = length omoh5 - 1)) as [->|NEQi]; [done|].
      rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].
      rewrite decide_True in CASE; [|lia]. subst Bn.
      rewrite Homot5' omo_append_w_length decide_True; [|lia]. done.
    - rewrite take_length (@decide_False _ (length omot5 `min` length CL5 + 0 < length omoh5 - 1)); [|lia].
      iExists _. iFrame. iPureIntro. rewrite decide_False; [|lia].
      rewrite Homot5' omo_append_w_length decide_True; [|lia].
      rewrite !decide_False in EQB5ninfo4; [|lia..]. subst B5ninfo4.
      rewrite Nat.min_l; [|lia]. rewrite union_empty_l_L Nat.add_0_r EQlenHγt5 -omo_write_op_length. done.
    - iApply (big_sepL_impl with "NPB5r"). iModIntro.
      iIntros (i ninfo Hi) "H". rewrite take_length Nat.min_l; [|lia].
      destruct (decide (length omot5 + S i < length omoh5 - 1)) as [LTi|GEi]; [done|].
      iDestruct "H" as (?) "[PB %CASE]". iExists _. iFrame "PB".
      iPureIntro. rewrite !decide_False in CASE; [|lia..]. subst Bn.
      rewrite Homot5' omo_append_w_length !decide_False; [|lia..]. done. }

  iAssert (BaseNodeRcuRes γrdom γcl γt γst qt aidt Vi (omo_write_op omot5')) with "[γt↦rcu γt←rcu]" as "BRt5".
  { repeat iExists _. iFrame. iFrame "BIγt@Vi".
    rewrite Homot5' omo_append_w_write_op app_length /= Nat.add_sub -!omo_write_op_length EQlenCL4omot5.
    iFrame "CL@Sgent2". iPureIntro. rewrite last_snoc app_length /=. split; [|done].
    rewrite -omo_write_op_length in EQlenHγt5. lia. }

  iAssert (AllTailMsg γg γt γcl γrdom aidt (omo_write_op omot5'))%I with "[-]" as "#AllTailMsg5'".
  { rewrite Homot5' omo_append_w_write_op. iApply big_sepL_snoc.
    iFrame "AllTailMsg5". iExists eVtn5,ninfo4,Vw5,_. rewrite -!omo_write_op_length EQlenCL4omot5.
    iFrame "etn5✓eVtn5 enqId✓egV' CL@Sgent2 γt@last5↦rcu". iPureIntro. rewrite eVtn5EV.
    split_and!; try done; solve_lat. }

  (* Close the invariant *)
  iMod ("Hclose" with "[M●5 Mh●5 Mt●5 CL●5 BRh5 BRt5 AllNodes5 NPB5 MONO5 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●5 Mh●5 Mt●5 CL●5".
    iFrame "B↦ BRh5 BRt5 AllNodes5 NPB5 MONO5 AllPrevLinks5 AllHeadMsg5 HeadLastMsg5 AllTailMsg5'".
    iFrame "EnqSeen5 AllEvents5 HeadSeenTail5". done. }

  iModIntro. wp_pures. iApply ("HΦ" with "G").
Qed.

Lemma enqueue_spec :
  @enqueue_spec' _ N rcuN _ _ (enqueue rcu) QueueLocal QueueInv rcu.
Proof using All.
  intros γrdom g q tid γg M V0 v VGTZ. iIntros "#⊒V0 #QueueLocal G" (Φ) "AU".
  iAssert (∃ lrdom, rcu.(RcuDomain) γrdom lrdom)%I with "[-]" as (?) "#IRD".
  { iDestruct "QueueLocal" as (???????????????) "(QInfo & QInv & IRD & _)".
    iExists _. iFrame "IRD". }

  wp_lam. wp_apply (rcu.(guard_activate_spec) with "IRD [$G]").
  iIntros (γrg rlV) "G". wp_seq. iLöb as "IH". wp_lam.
  awp_apply (try_enq_spec with "⊒V0 QueueLocal G"); [eauto..|].
  iApply (aacc_aupd with "AU"); [done|].
  iIntros (γs E omo stlist) "QInv".
  iAaccIntro with "QInv"; [eauto with iFrame|].
  iIntros (b V1 E' omo' stlist' M1) "(⊒V1 & QInv & ⊒M1@V1 & CASE) !>".

  destruct b.
  - iRight. iDestruct "CASE" as "((%HE' & %Homo' & [%st %Hst] & %LeV0V1 & %SubM0M1) & WCOMMIT & MAX)".
    iExists V1,st,M1. subst E' omo' stlist'. iFrame. iSplit; [done|].
    iIntros "HΦ !> G". wp_if. wp_seq.
    wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]").
    iIntros "G". wp_pures. iApply ("HΦ" with "G").
  - iLeft. iDestruct "CASE" as %(-> & -> & -> & ->). iFrame.
    iIntros "AU !> G". wp_if.
    iApply ("IH" with "AU G").
Qed.

Lemma try_deq_move_tail_spec :
  ∀ (tid : thread_id) (q g : loc) γrg rlV γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi V0 genh ninfoh ninfosh omoh eh eVh eVenqsh Mti,
    omo_write_op omoh !! genh = Some eh →
    ninfoh.(base_view) ⊑ V0 →
    ninfosh.(base_view) ⊑ V0 →
    (loc_event_msg eVh.(omo_event.type)).2 ⊑ V0 →
    eVenqsh.(sync) ⊑ V0 →
    ⊒V0 -∗
    OmoEview γt Mti -∗
    QueueBaseInfo γg γh γt γsh γst γcl γm γrdom lrdom qh qt aidh aidt Vi -∗
    InternInv γg q -∗
    rcu.(RcuDomain) γrdom lrdom -∗
    ⎡mono_list_idx_own γcl genh ninfoh⎤ -∗
    ⎡mono_list_idx_own γcl (genh + 1)%nat ninfosh⎤ -∗
    OmoSnapOmo γh γsh omoh -∗
    OmoEinfo γh eh eVh -∗
    OmoEinfo γg ninfosh.(enq_eid) eVenqsh -∗
    rcu.(RcuBlockInfo) γrdom qt aidt (ms_base_node_rtype γt γst) -∗
    rcu.(GuardedBlockInfo) γrdom γrg qt aidt (ms_base_node_rtype γt γst) -∗
    rcu.(GuardedBlockInfo) γrdom γrg ninfoh.(node_loc) ninfoh.(node_aid) (ms_node_rtype γcl) -∗
    {{{ rcu.(Guard) γrdom γrg g rlV ∗ (∃ qp, (q >> 1) ↦{qp} #qt) }}}
      try_deq_move_tail [ #q; #(ninfoh.(node_loc)); #(ninfosh.(node_loc))] @ tid; ⊤
    {{{ omot et, RET #☠; rcu.(Guard) γrdom γrg g rlV ∗
        OmoSnapOmo γt γst omot ∗ OmoEview γt {[et]} ∗
        ⌜ ∃ eidxt, lookup_omo omot eidxt = Some et ∧ genh < gen_of eidxt ⌝ }}}.
Proof using All.
  intros. rename H into Hgenh. rename H0 into LeninfohV0. rename H1 into LeninfoshV0.
  rename H2 into LeeVhV0. rename H3 into LeeVenqshV0.
  iIntros "#⊒V0 #⊒Mti #QInfo #QInv #IRD #IDXgenh #IDXSgenh #omoh◯ #eh✓eVh #ninfosh✓eVenqsh
    #BIγt #GBIγt #GBIninfoh".
  iIntros (Φ) "!> [G [% q₁↦]] HΦ".

  wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_bind (!ʳˡˣ _)%E.

  (* Inv access 1 *)
  iInv "QInv" as (E1) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs1 ??????????? Eh1 Et1 omo1) "(%omoh1 & %omot1 & %stlist1 & %moh1 & %mot1 & %CL1 & %Mono1 &
    QInfo' & M●1 & Mh●1 & Mt●1 & CL●1 & B↦ & BRh1 & BRt1 & AllNodes1 & NPB1 & #AllPrevLinks1 & #AllHeadMsg1 & #HeadLastMsg1 &
    #AllTailMsg1 & MONO1 & #EnqSeen1 & #AllEvents1 & #HeadSeenTail1 & [%NDCL1 %NEQaidhaidt1])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (head_tail_omo_len_cmp with "Mt●1 HeadSeenTail1") as %LEomoh1omot1.
  iDestruct (OmoAuth_omo_nonempty with "Mh●1") as %Nomoh1.
  have NZomoh1 : length omoh1 ≠ 0 by destruct omoh1; done; simpl; lia.

  iDestruct (mono_list_auth_idx_lookup with "CL●1 IDXgenh") as %CL1genh.

  (* Collect information from the guard *)
  iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
    ∃ Mt1, OmoEview γt Mt1 ∗
      if decide (rlV !! aidt = None)
      then emp
      else ∃ omot et eidxt,
        OmoSnapOmo γt γst omot ∗
        ⌜ rlV !! aidt = Some (gen_of eidxt)
        ∧ lookup_omo omot eidxt = Some et ∧ et ∈ Mt1 ⌝)%I
    with "[G]" as ">[G (%& #⊒Mt1 & #COND_Mt1)]".
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; last first.
    { iModIntro. iFrame "G". iExists _. iFrame "⊒Mti". }

    iDestruct (view_at_intro with "BIγt") as (Vb) "[_ BIγt']".
    iMod (rcu.(Guard_seen_linked) with "G BIγt'") as "[G #>H]"; [solve_ndisj|done|].
    iClear "BIγt'". clear Vb.
    iDestruct "H" as (omot et eidxt) "(Snap & Eview & [%Het ->])".
    iModIntro. iFrame "G". iExists _. iFrame "Eview". simpl.
    repeat iExists _. iFrame "Snap". iPureIntro. split_and!; try done. set_solver-. }

  (* Collect observation from previous acquire-read from the head *)
  iDestruct (OmoAuth_OmoSnapOmo with "Mh●1 omoh◯") as %PREomohomoh1.
  rewrite -lookup_omo_wr_event in Hgenh.
  eapply lookup_omo_mono in Hgenh as Hgenh'; [|done].
  rewrite !lookup_omo_wr_event in Hgenh Hgenh'.
  iDestruct (big_sepL_lookup with "HeadSeenTail1") as "H"; [exact Hgenh'|].
  iDestruct "H" as (? Vh omoth eidxth eth) "(eh✓eVh' & omoth◯ & ⊒eth@Vh & (%eVhEV & %Heth & %LEgenheidxth))".
  iDestruct (OmoEinfo_agree with "eh✓eVh eh✓eVh'") as %<-. iClear "eh✓eVh'".
  rewrite eVhEV in LeeVhV0.

  iDestruct (view_at_mono_2 _ V0 with "⊒eth@Vh") as "⊒eth@V0"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V0 ⊒eth@V0") as "⊒eth".
  iDestruct (OmoEview_union with "⊒Mt1 ⊒eth") as "⊒Mt1eth".

  iMod (rcu.(Guard_acc) with "GBIγt G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V0') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0") as (V0'') "(#⊒V0'' & %LeV0V0'' & RES)".
  iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[#HistInv >omot↦1]".
  iEval (rewrite view_at_objective_iff) in "HistInv".

  wp_apply (append_only_loc_relaxed_read with "[$Mt●1 $⊒Mt1eth $omot↦1 $⊒V0'']"); [solve_ndisj|].
  iIntros (et1 gent1 vt1 Vt1 V1 eVt1 eVtn1)
    "(Pures & Mt●1 & _ & #MAXgen_et1 & #et1✓eVt1 & #etn1✓eVtn1 & #et1=etn1 & #⊒V1 & _ & #⊒Mt1'@V1 & omot↦1)".
  iDestruct "Pures" as %(Eqgent1 & eVt1EV & LeV0''V1 & eVtn1EV & eVtn1SYNC).

  iMod ("RESreturn" with "[omot↦1]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦1] ⊒V1").
    repeat iExists _. iFrame "omot↦1 HistInv". done. }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllTailMsg1") as "H"; [exact Eqgent1|].
  iDestruct "H" as (? ninfo1 ? eVenq1) "(EINFO & ninfo1✓eVenq1 & IDXgent1 & γt@gent1↦rcu &
    (%EV & %LeeVenq1Vt1 & %Leninfo1Vt1))".
  iDestruct (OmoEinfo_agree with "et1✓eVt1 EINFO") as %<-. iClear "EINFO".
  rewrite eVt1EV in EV. inversion EV. subst vt1 V. clear EV.

  iAssert (⌜ rlV !! aidt ⊑ Some gent1 ⌝)%I with "[-]" as %HrlVaidtgent1.
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
    iAssert (⌜ k ≤ gent1 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mt1". iDestruct "COND_Mt1" as (???) "[#omot1◯ (%EQ & %Het & %etIN)]".
    inversion EQ. subst k. clear EQ.
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●1 omot1◯") as %PRE.
    eapply lookup_omo_mono in Het; [|done].

    iDestruct (big_sepS_elem_of _ _ et with "MAXgen_et1") as "et≤et1"; [set_solver +etIN|].
    iDestruct (OmoLe_Le _ _ _ _ _ _ eidxt (wr_event gent1) with "Mt●1 et≤et1") as %Le; [done|..].
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. iPureIntro. done. }

  iDestruct (OmoSnapOmo_get with "Mt●1") as "#omot1'◯".
  iAssert (⌜ genh ≤ gent1 ⌝)%I with "[-]" as %LEgenhgent1.
  { iDestruct (big_sepS_elem_of _ _ (eth) with "MAXgen_et1") as "eth≤et1"; [set_solver-|].
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●1 omoth◯") as %PREomothomot1'.
    eapply lookup_omo_mono in Heth as Heth'; [|done].

    iDestruct (OmoLe_Le _ _ _ _ _ _ eidxth (wr_event gent1) with "Mt●1 eth≤et1") as %Le; [done|..].
    { rewrite lookup_omo_wr_event omo_insert_r_write_op Eqgent1. done. }
    simpl in Le. iPureIntro. lia. }

  destruct (decide (gent1 = genh)) as [->|NEQgent1genh]; last first.
  { (* We read sufficiently new value from the tail. No need to perform CAS *)
    (* Prove that we read different location *)
    destruct (decide (ninfo1.(node_loc) = ninfoh.(node_loc))) as [EQlocninfo1ninfoh|NEQlocninfo1ninfoh].
    { (* Derive contradiction for this case *)

      (* Protect the node that we've just read. This is to exploit ABA freedom *)
      iAssert (@{ninfo1.(base_view)} rcu.(RcuBlockInfo) γrdom ninfo1.(node_loc) ninfo1.(node_aid) (ms_node_rtype γcl))%I
        with "[-]" as "#BIninfo1@ninfo1".
      { iDestruct (mono_list_auth_idx_lookup with "CL●1 IDXgent1") as %CL1gent1.
        iDestruct (big_sepL_lookup with "AllNodes1") as "H"; [exact CL1gent1|].
        iDestruct "H" as (????) "(_ & _ & [BI _] & _)". iFrame "BI". }

      iCombine "IRD G GBIγt GBIninfoh" as "RES".
      iDestruct (view_at_intro with "RES") as (V) "[_ (IRD@V & G@V & GBIγt@V & GBIninfoh@V)]".
      iAssert (|={_}=> @{V ⊔ ninfo1.(base_view)} rcu.(GuardedBlockInfo) γrdom γrg
        ninfo1.(node_loc) ninfo1.(node_aid) (ms_node_rtype γcl))%I with "[IRD@V G@V GBIγt@V]" as ">GBIninfo1".
      { iCombine "IRD@V G@V GBIγt@V" as "RES".
        iDestruct (view_at_mono_2 _ (V ⊔ ninfo1.(base_view)) with "RES") as "RES"; [solve_lat|].
        iDestruct (view_at_mono_2 _ (V ⊔ ninfo1.(base_view)) with "BIninfo1@ninfo1") as "BIninfo1"; [solve_lat|].
        iDestruct (view_at_objective_iff _ (V ⊔ ninfo1.(base_view)) with "γt@gent1↦rcu") as "RES'".
        iCombine "RES BIninfo1 RES'" as "RES". rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].
        iIntros "((#IRD & G & #GBIγt) & #BIninfo1 & #γt@gent1↦rcu)".

        iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγt γt@gent1↦rcu BIninfo1") as "H"; [solve_ndisj|done|].
        iDestruct "H" as "[G #GBIninfo1]". iModIntro. iFrame "GBIninfo1". }

      rewrite EQlocninfo1ninfoh.
      iAssert (@{V ⊔ ninfo1.(base_view)} ⌜ ninfoh.(node_aid) = ninfo1.(node_aid) ⌝)%I with "[-]" as %EQ.
      { iDestruct (view_at_mono_2 _ (V ⊔ ninfo1.(base_view)) with "GBIninfoh@V") as "GBIninfoh'"; [solve_lat|].
        iCombine "GBIninfoh' GBIninfo1" as "RES". iApply (view_at_mono with "RES"); [done|].
        iIntros "[GBIninfoh GBIninfo1]".
        by iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIninfoh GBIninfo1") as %EQ. }

      iDestruct (CL_idx_agree with "CL●1 IDXgenh IDXgent1") as %<-; [done..|]. clear EQ.
      iDestruct (mono_list_idx_agree with "IDXgenh IDXgent1") as %<-. done. }

    (* Close the invariant *)
    iMod ("Hclose" with "[M●1 Mh●1 Mt●1 CL●1 BRh1 BRt1 AllNodes1 NPB1 MONO1 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●1 Mh●1 Mt●1 CL●1". rewrite omo_insert_r_write_op omo_insert_r_length.
      iFrame "B↦ BRh1 BRt1 AllNodes1 NPB1 MONO1 AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1".
      iFrame "EnqSeen1 AllEvents1 HeadSeenTail1". done. }

    iModIntro. wp_pures. rewrite bool_decide_false; last first.
    { unfold not. intros H. inversion H. done. }

    wp_pures. iApply ("HΦ" $! (omo_insert_r omot1 gent1 (length Et1)) (length Et1)).
    iFrame "omot1'◯ G". iSplit.
    - iDestruct (view_at_elim with "⊒V1 ⊒Mt1'@V1") as "⊒Mt1'".
      iApply (OmoEview_mono with "⊒Mt1'"); set_solver-.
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
  iMod ("Hclose" with "[M●1 Mh●1 Mt●1 CL●1 BRh1 BRt1 AllNodes1 NPB1 MONO1 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●1 Mh●1 Mt●1 CL●1". rewrite omo_insert_r_write_op omo_insert_r_length.
    iFrame "B↦ BRh1 BRt1 AllNodes1 NPB1 MONO1 AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1".
    iFrame "EnqSeen1 AllEvents1 HeadSeenTail1". done. }

  iModIntro. wp_pure _ credit:"£". wp_pures. rewrite bool_decide_true; [|done].
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_bind (casʳᵉˡ(_,_,_))%E.

  (* Inv access 2 *)
  iInv "QInv" as (E2) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs2 ??????????? Eh2 Et2 omo2) "(%omoh2 & %omot2 & %stlist2 & %moh2 & %mot2 & %CL2 & %Mono2 &
    QInfo' & M●2 & Mh●2 & Mt●2 & CL●2 & B↦ & BRh2 & BRt2 & AllNodes2 & NPB2 & #AllPrevLinks2 & #AllHeadMsg2 & #HeadLastMsg2 &
    #AllTailMsg2 & MONO2 & #EnqSeen2 & #AllEvents2 & #HeadSeenTail2 & [%NDCL2 %NEQaidhaidt2])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoAuth_wf with "Mt●2") as %[OMO_GOODt2 _].
  iDestruct (OmoSnapOmo_get with "Mt●2") as "#OMOt2◯".
  iDestruct (OmoAuth_omo_nonempty with "Mt●2") as %Nomot2.
  have NZomot2 : length omot2 ≠ 0 by destruct omot2; try done; simpl; lia.
  iDestruct (OmoAuth_omo_nonempty with "Mh●2") as %Nomoh2.
  have NZomoh2 : length omoh2 ≠ 0 by destruct omoh2; try done; lia.
  iDestruct (head_tail_omo_len_cmp with "Mt●2 HeadSeenTail2") as %Leomoh2omot2.

  iMod (rcu.(Guard_acc) with "GBIγt G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V1') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0") as (V1'') "(#⊒V1'' & %LeV1V1'' & RES)".
  iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[_ >omot↦2]".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Mt●2 $⊒Mt1eth $omot↦2 $⊒V1'']"); try done; [solve_ndisj|].
  iIntros (b2 et2 gent2 vt2 Vt2 V2 mot2' omot2' eVt2 eVtn2)
    "(Pures & #MAXgen_et2 & #et2✓eVt2 & #etn2✓eVtn2 & Mt●2 & #⊒V2 & #⊒Mt2@V2 & omot↦2 & CASE)".
  iDestruct "Pures" as %(Eqgent2 & eVt2EV & LeV1''V2).

  iMod ("RESreturn" with "[omot↦2]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omot↦2] ⊒V2").
    repeat iExists _. iFrame "omot↦2 HistInv". done. }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllTailMsg2") as "H"; [exact Eqgent2|].
  iDestruct "H" as (? ninfo2 ? eVenq2) "(EINFO & ninfo2✓eVenq2 & IDXgent2 & γt@gent2↦rcu &
    (%EV & %LeeVenq2Vt2 & %Leninfo2Vt2))".
  iDestruct (OmoEinfo_agree with "et2✓eVt2 EINFO") as %<-. iClear "EINFO".
  rewrite eVt2EV in EV. inversion EV. subst vt2 V. clear EV.

  iDestruct "CASE" as "[[Pures _] | [Pures sVw2]]".
  { (* CAS failed. Then we've already read later value *)
    iDestruct "Pures" as %(-> & NEq2 & -> & Homot2' & eVhn2EV & eVhn2SYNC).

    iDestruct (OmoSnapOmo_get with "Mt●2") as "#omot2◯'".
    iAssert (⌜ genh ≤ gent2 ⌝)%I with "[-]" as %LEgenhgent2.
    { iDestruct (big_sepS_elem_of _ _ (eth) with "MAXgen_et2") as "eth≤et2"; [set_solver-|].
      iDestruct (OmoAuth_OmoSnapOmo with "Mt●2 omoth◯") as %PREomothomot2'.
      eapply lookup_omo_mono in Heth as Heth'; [|done].

      iDestruct (OmoLe_Le _ _ _ _ _ _ eidxth (wr_event gent2) with "Mt●2 eth≤et2") as %Le; [done|..].
      { rewrite Homot2' lookup_omo_wr_event omo_insert_r_write_op Eqgent2. done. }
      simpl in Le. iPureIntro. lia. }

    (* Close the invariant *)
    iMod ("Hclose" with "[M●2 Mh●2 Mt●2 CL●2 BRh2 BRt2 AllNodes2 NPB2 MONO2 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●2 Mh●2 Mt●2 CL●2". rewrite Homot2' omo_insert_r_write_op omo_insert_r_length.
      iFrame "B↦ BRh2 BRt2 AllNodes2 NPB2 MONO2 AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2".
      iFrame "EnqSeen2 AllEvents2 HeadSeenTail2". done. }

    iModIntro. wp_pures. iApply ("HΦ" $! omot2' (length Et2)).

    iAssert (⌜ genh ≠ gent2 ⌝)%I with "[-]" as %NEQgenhgent2.
    { iIntros (EQ). subst gent2.
      iDestruct (mono_list_idx_agree with "IDXgenh IDXgent2") as %<-.
      inversion NEq2. done. }

    iFrame "G omot2◯'". iSplit.
    + iDestruct (view_at_elim with "⊒V2 ⊒Mt2@V2") as "⊒Mt2".
      iApply (OmoEview_mono with "⊒Mt2"); set_solver-.
    + iPureIntro.
      have [es Hes] : is_Some (omo_read_op omot2 !! gent2).
      { rewrite lookup_lt_is_Some -omo_read_op_length.
        apply lookup_lt_Some in Eqgent2 as LT.
        rewrite -omo_write_op_length in LT. done. }

      exists (ro_event gent2 (length es)).
      rewrite Homot2' lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter.
      rewrite Hes /= lookup_app_1_eq. split; [done|]. lia. }

  (* CAS success *)
  iDestruct "Pures" as %(-> & EQlocninfo2ninfoh' & ->).
  iDestruct "sVw2" as (Vw2 (Eqmoh2' & Homot2' & eVtn2EV & eVtn2SYNC & LeVt2Vw2 & NEqVt2Vw2 &
    NLeV2Vt2 & NEqV1'V2 & LeV2Vw2)) "(_ & _ & WCOMMIT)".
  inversion EQlocninfo2ninfoh'. rename H0 into EQlocninfo2ninfoh. clear EQlocninfo2ninfoh'.

  iDestruct (OmoSnapOmo_get with "Mt●2") as "#omot2◯'".
  iAssert (⌜ genh ≤ length omot2 - 1 ⌝)%I with "[-]" as %LEgenhgent2.
  { iDestruct (big_sepS_elem_of _ _ (eth) with "MAXgen_et2") as "eth≤et2"; [set_solver-|].
    iDestruct (OmoAuth_OmoSnapOmo with "Mt●2 omoth◯") as %PREomothomot2'.
    eapply lookup_omo_mono in Heth as Heth'; [|done].

    iDestruct (OmoLe_Le _ _ _ _ _ _ eidxth (wr_event (length omot2 - 1)) with "Mt●2 eth≤et2") as %Le; [done|..].
    { rewrite Homot2' lookup_omo_wr_event omo_append_w_write_op lookup_app_l; [done|].
      apply lookup_lt_Some in Eqgent2. done. }
    simpl in Le. iPureIntro. lia. }

  (* Protect the node that we've just read.
     This is to exploit ABA freedom in later case analysis *)
  iAssert (@{ninfo2.(base_view)} rcu.(RcuBlockInfo) γrdom ninfo2.(node_loc) ninfo2.(node_aid) (ms_node_rtype γcl))%I
    with "[-]" as "#BIninfo2@ninfo2".
  { iDestruct (mono_list_auth_idx_lookup with "CL●2 IDXgent2") as %CL2gent2.
    iDestruct (big_sepL_lookup with "AllNodes2") as "H"; [exact CL2gent2|].
    iDestruct "H" as (????) "(_ & _ & [BI _] & _)". iFrame "BI". }

  iAssert (⌜ rlV !! aidt ⊑ Some (length omot2 - 1) ⌝)%I with "[-]" as %HrlVaidtgent2.
  { destruct (rlV !! aidt) as [k|] eqn:HrlV; [|iPureIntro; done].
    iAssert (⌜ k ≤ length omot2 - 1 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iPureIntro. inversion HrlVaidtgent1; try lia. }

  iCombine "IRD G GBIγt GBIninfoh" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V) "(#⊒V & %LeV0V & (IRD@V & G@V & GBIγt@V & GBIninfoh@V))".
  iAssert (|={_}=> @{V ⊔ ninfo2.(base_view)} (rcu.(Guard) γrdom γrg g rlV ∗
    rcu.(GuardedBlockInfo) γrdom γrg ninfo2.(node_loc) ninfo2.(node_aid) (ms_node_rtype γcl)))%I
    with "[IRD@V G@V GBIγt@V]" as ">[G #GBIninfo2]".
  { iCombine "IRD@V G@V GBIγt@V" as "RES".
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo2.(base_view)) with "RES") as "RES"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo2.(base_view)) with "BIninfo2@ninfo2") as "BIninfo2"; [solve_lat|].
    iDestruct (view_at_objective_iff _ (V ⊔ ninfo2.(base_view)) with "γt@gent2↦rcu") as "RES'".
    iCombine "RES BIninfo2 RES'" as "RES". rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "((#IRD & G & #GBIγt) & #BIninfo2 & #γt@gent2↦rcu)".

    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγt γt@gent2↦rcu BIninfo2") as "H"; [solve_ndisj|done|].
    iModIntro. iDestruct "H" as "[$ $]". }

  iAssert (@{V ⊔ ninfo2.(base_view)} ⌜ ninfoh.(node_aid) = ninfo2.(node_aid) ⌝)%I with "[-]" as %EQaid.
  { iDestruct (view_at_mono_2 _ (V ⊔ ninfo2.(base_view)) with "GBIninfoh@V") as "GBIninfoh'"; [solve_lat|].
    iCombine "GBIninfoh' GBIninfo2" as "RES". iApply (view_at_mono with "RES"); [done|].
    iIntros "[GBIninfoh GBIninfo2]".
    by iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIninfoh GBIninfo2") as %EQaid. }

  iDestruct (CL_idx_agree with "CL●2 IDXgenh IDXgent2") as %->; [done..|].
  iDestruct (mono_list_idx_agree with "IDXgenh IDXgent2") as %<-. clear EQaid. iClear "IDXgent2".

  rewrite (_: V ⊔ ninfoh.(base_view) = V); [|solve_lat].
  iDestruct (view_at_elim with "⊒V G") as "G".
  iDestruct (view_at_elim with "⊒V GBIninfo2") as "GBIninfo2'".
  iClear "⊒V GBIninfo2 GBIninfoh@V". clear LeV0V V. iRename "GBIninfo2'" into "GBIninfo2".

  (* Add this new edge to RcuPointsTo, RcuPointedBy resources *)
  iDestruct "BRt2" as (Hγt2 ?) "(γt↦rcu & γt←rcu & #BIγt@Vi & IDX & [%EQlenHγt2 %LASTHγt2])".
  iEval (rewrite -omo_write_op_length) in "IDX".
  iDestruct (mono_list_idx_agree with "IDXgenh IDX") as %<-. iClear "IDX".

  iDestruct (mono_list_auth_idx_lookup with "CL●2 IDXgenh") as %CL2genh.
  iEval (rewrite Nat.sub_add; [|lia]) in "IDXSgenh".
  iDestruct (mono_list_auth_idx_lookup with "CL●2 IDXSgenh") as %CL2Sgenh.
  apply lookup_lt_Some in CL2Sgenh as LTCL2Sgenh.
  have EQCL2ninfosh : CL2 = take (length omot2) CL2 ++ ninfosh :: drop (length omot2 + 1) CL2.
  { rewrite -{1}(take_drop (length omot2) CL2).
    erewrite drop_S; [|done]. rewrite (_: S (length omot2) = length omot2 + 1); [|lia]. done. }
  iEval (rewrite {1}EQCL2ninfosh /NodePointedBy big_sepL_app) in "NPB2".
  iDestruct "NPB2" as "(NPB2l & NPB2 & NPB2r)".

  iEval (rewrite take_length Nat.min_l; [|lia]) in "NPB2".
  iEval (rewrite decide_False; [|lia]) in "NPB2".
  iDestruct "NPB2" as (B2ninfosh) "[ninfosh←rcu %EQB2ninfosh]".

  iDestruct (OmoSnapOmo_get with "Mt●2") as "#omot2'◯".
  iMod (RcuPointsTo_link_obj with "γt↦rcu ninfosh←rcu") as "[γt↦rcu ninfosh←rcu]".
  iDestruct (rcu.(RcuPointsToSnap_get) (length (omo_write_op omot2)) with "γt↦rcu") as "#γt@last2↦rcu".
  { rewrite -EQlenHγt2 lookup_app_1_eq. done. }

  iAssert (NodePointedBy γrdom aidh aidt CL2 (length omoh2 - 1) (length omot2' - 1))%I with
    "[NPB2l NPB2r ninfosh←rcu]" as "NPB2".
  { rewrite /NodePointedBy {21}EQCL2ninfosh. rewrite big_sepL_app big_sepL_cons.
    iSplitL "NPB2l"; last iSplitR "NPB2r".
    - iApply (big_sepL_impl with "NPB2l"). iModIntro.
      iIntros (i ninfo Hi) "H". destruct (decide (i < length omoh2 - 1)) as [LTi|GEi]; [done|].
      iDestruct "H" as (?) "[PB %CASE]". iExists _. iFrame "PB".
      iPureIntro. destruct (decide (i = length omoh2 - 1)) as [->|NEQi]; [done|].
      rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].
      rewrite decide_True in CASE; [|lia]. subst Bn.
      rewrite Homot2' omo_append_w_length decide_True; [|lia]. done.
    - rewrite take_length (@decide_False _ (length omot2 `min` length CL2 + 0 < length omoh2 - 1)); [|lia].
      iExists _. iFrame. iPureIntro. rewrite decide_False; [|lia].
      rewrite Homot2' omo_append_w_length decide_True; [|lia].
      rewrite !decide_False in EQB2ninfosh; [|lia..]. subst B2ninfosh.
      rewrite Nat.min_l; [|lia]. rewrite union_empty_l_L Nat.add_0_r EQlenHγt2 -omo_write_op_length. done.
    - iApply (big_sepL_impl with "NPB2r"). iModIntro.
      iIntros (i ninfo Hi) "H". rewrite take_length Nat.min_l; [|lia].
      destruct (decide (length omot2 + S i < length omoh2 - 1)) as [LTi|GEi]; [done|].
      iDestruct "H" as (?) "[PB %CASE]". iExists _. iFrame "PB".
      iPureIntro. rewrite !decide_False in CASE; [|lia..]. subst Bn.
      rewrite Homot2' omo_append_w_length !decide_False; [|lia..]. done. }

  iAssert (BaseNodeRcuRes γrdom γcl γt γst qt aidt Vi (omo_write_op omot2')) with "[γt↦rcu γt←rcu]" as "BRt2".
  { repeat iExists _. iFrame. iFrame "BIγt@Vi".
    rewrite Homot2' omo_append_w_write_op app_length /= Nat.add_sub -!omo_write_op_length.
    iFrame "IDXSgenh". iPureIntro. rewrite last_snoc app_length /=. split; [|done].
    rewrite -omo_write_op_length in EQlenHγt2. lia. }

  iAssert (AllTailMsg γg γt γcl γrdom aidt (omo_write_op omot2'))%I with "[-]" as "#AllTailMsg2'".
  { rewrite Homot2' omo_append_w_write_op. iApply big_sepL_snoc.
    iFrame "AllTailMsg2". iExists eVtn2,ninfosh,Vw2,_. rewrite -!omo_write_op_length.
    iFrame "etn2✓eVtn2 ninfosh✓eVenqsh IDXSgenh γt@last2↦rcu". iPureIntro. rewrite eVtn2EV.
    split_and!; try done; solve_lat. }

  (* Close the invariant *)
  iMod ("Hclose" with "[M●2 Mh●2 Mt●2 CL●2 BRh2 BRt2 AllNodes2 NPB2 MONO2 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●2 Mh●2 Mt●2 CL●2".
    iFrame "B↦ BRh2 BRt2 AllNodes2 NPB2 MONO2 AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2'".
    iFrame "EnqSeen2 AllEvents2 HeadSeenTail2". done. }

  iModIntro. wp_pures.
  iApply ("HΦ" $! omot2' (length Et2)). iFrame "G omot2◯'". iSplit.
  - iDestruct (view_at_elim with "⊒V2 ⊒Mt2@V2") as "⊒Mt2".
    iApply (OmoEview_mono with "⊒Mt2"); set_solver-.
  - iPureIntro. exists (wr_event (length omot2)). split; [|simpl;lia].
    rewrite Homot2' lookup_omo_wr_event omo_append_w_write_op.
    rewrite omo_write_op_length lookup_app_1_eq. done.
Qed.

Lemma try_deq_spec :
  @try_deq_spec' _ N rcuN _ _ (try_deq rcu) QueueLocal QueueInv rcu.
Proof using All.
  intros γrdom γrg g rlV q tid γg M V0. iIntros "#⊒V0 #QueueLocal G" (Φ) "AU".
  iPoseProof "QueueLocal" as (???????????? Mh Mt CL0) "(QInfo & QInv & IRD & M◯ & Mh◯ & Mt◯ & CL◯0 & ⊒Vi & M_CL0 & %CL0NEQ)".
  iDestruct (view_at_intro_incl with "QueueLocal ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & QueueLocal@V0')".

  iLöb as "IH". wp_pure _ credit:"£". wp_pure _ credit:"£'". rewrite shift_0. wp_bind (! _)%E.

  (* Inv access 1: non-atomic read to get head location *)
  iInv "QInv" as (E1) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs1 ??????????? Eh1 Et1 omo1) "(%omoh1 & %omot1 & %stlist1 & %moh1 & %mot1 & %CL1 & %Mono1 &
    QInfo' & M●1 & Mh●1 & Mt●1 & CL●1 & B↦ & BRh1 & BRt1 & AllNodes1 & NPB1 & #AllPrevLinks1 & #AllHeadMsg1 & #HeadLastMsg1 &
    #AllTailMsg1 & MONO1 & #EnqSeen1 & #AllEvents1 & #HeadSeenTail1 & [%NDCL1 %NEQaidhaidt1])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (BasePointsTo_dup with "B↦") as "[B↦ B↦']".
  iDestruct (view_at_elim with "⊒Vi B↦'") as "B↦'".
  iDestruct "B↦'" as (qp1) "(q↦ & q₁↦ & q₂↦)". wp_read.

  (* Close the invariant *)
  iMod ("Hclose" with "[M●1 Mh●1 Mt●1 CL●1 BRh1 BRt1 AllNodes1 NPB1 MONO1 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●1 Mh●1 Mt●1 CL●1 B↦ BRh1 BRt1 AllNodes1 NPB1 MONO1".
    iFrame "AllPrevLinks1 AllHeadMsg1 HeadLastMsg1 AllTailMsg1 EnqSeen1 AllEvents1 HeadSeenTail1". done. }

  iModIntro. wp_pures. wp_bind (!ᵃᶜ _)%E.

  (* Inv access 2: read node from head pointer *)
  iInv "QInv" as (E2) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£' H") as "H".
  iDestruct "H" as (?? γs2 ??????????? Eh2 Et2 omo2) "(%omoh2 & %omot2 & %stlist2 & %moh2 & %mot2 & %CL2 & %Mono2 &
    QInfo' & M●2 & Mh●2 & Mt●2 & CL●2 & B↦ & BRh2 & BRt2 & AllNodes2 & NPB2 & #AllPrevLinks2 & #AllHeadMsg2 & #HeadLastMsg2 &
    #AllTailMsg2 & MONO2 & #EnqSeen2 & #AllEvents2 & #HeadSeenTail2 & [%NDCL2 %NEQaidhaidt2])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoSnapOmo_get with "Mt●2") as "#OMOt2◯".
  iDestruct (OmoSnapOmo_get with "Mh●2") as "#OMOh2◯".
  iDestruct (OmoEview_update with "M●2 M◯ Mh◯") as (Mh') "(M●2 & #Mh◯' & M⊢Mh' & %SubMhMh')".

  (* Protect the head location first *)
  iDestruct "BRh2" as (Hγh2 ninfoh2) "(γh↦rcu & γh←rcu & #BIγh@Vi & #CL@pomoh2 & [%EQlenHγh2 %LASTHγh2])".
  iDestruct (view_at_elim with "⊒Vi BIγh@Vi") as "BIγh".
  iMod (rcu.(Guard_protect_RcuPointedBy) with "IRD G BIγh γh←rcu") as "H"; [solve_ndisj|].
  iDestruct "H" as "(G & γh←rcu & #GBIγh)".
  iAssert (BaseNodeRcuRes γrdom γcl γh γsh qh aidh Vi (omo_write_op omoh2))%I with "[γh↦rcu γh←rcu]" as "BRh2".
  { repeat iExists _. iFrame. iFrame "BIγh@Vi CL@pomoh2". iPureIntro. done. }

  (* Collect information from the guard *)
  iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
    ∃ Mh2, OmoEview γh Mh2 ∗ ⌜ Mh' ⊆ Mh2 ⌝ ∗
      if decide (rlV !! aidh = None)
      then emp
      else ∃ omoh eh eidxh,
        OmoSnapOmo γh γsh omoh ∗
        ⌜ rlV !! aidh = Some (gen_of eidxh)
        ∧ lookup_omo omoh eidxh = Some eh ∧ eh ∈ Mh2 ⌝)%I
    with "[G]" as ">[G (%& #⊒Mh2 & %SubMh'Mh2 & #COND_Mh2)]".
  { destruct (rlV !! aidh) as [k|] eqn:HrlV; last first.
    { iModIntro. iFrame "G". iExists _. iFrame "Mh◯'". done. }

    iMod (rcu.(Guard_seen_linked) with "G BIγh@Vi") as "[G #>H]"; [solve_ndisj|done|].
    iDestruct "H" as (omoh eh eidxh) "(Snap & Eview & [%Heh ->])".
    iDestruct (OmoEview_union with "Mh◯' Eview") as "Eview'".
    iModIntro. iFrame "G". iExists _. iFrame "Eview'". simpl. iSplitR; [iPureIntro; set_solver-|].
    repeat iExists _. iFrame "Snap". iPureIntro. split_and!; try done. set_solver-. }

  iMod (rcu.(Guard_acc) with "GBIγh G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V1) "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0'") as (V1') "(#⊒V1' & %LeV0'V1' & RES)".
  iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[#HistInv >omoh↦2]".
  iEval (rewrite view_at_objective_iff) in "HistInv".

  wp_apply (append_only_loc_acquire_read with "[$Mh●2 $⊒Mh2 $omoh↦2 $⊒V1']"); [solve_ndisj|].
  iIntros (eh2 genh2 vh2 Vh2 V2 eVh2 eVhn2)
    "(Pures & Mh●2 & _ & #MAXgen_eh2 & #eh2✓eVh2 & #ehn2✓eVhn2 & #eh2=ehn2 & #⊒V2 & #⊒Mh2'@V2 & omoh↦2)".
  iDestruct "Pures" as %(Eqgenh2 & eVh2EV & LeV1'Vh2V2 & eVhn2EV & eVhn2SYNC).

  iMod ("RESreturn" with "[omoh↦2]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omoh↦2] ⊒V2").
    repeat iExists _. iFrame "omoh↦2 HistInv". done. }
  iModIntro.

  iDestruct (big_sepL_lookup with "AllHeadMsg2") as "#HMsg_eh2"; [exact Eqgenh2|].
  iDestruct "HMsg_eh2" as (deqid2 eVh2' ninfo2 Vh2' st2 ?)
    "(eh2✓eVh2' & _ & _ & _ & _ & CL@genh2 & γh@genh2↦rcu & [%eVh2'EV %Leninfo2Vh2] & _)".
  iDestruct (OmoEinfo_agree with "eh2✓eVh2 eh2✓eVh2'") as %<-.
  rewrite eVh2EV in eVh2'EV. inversion eVh2'EV. subst vh2 Vh2'.
  clear eVh2'EV st2 deqid2 Ml. iClear "eh2✓eVh2'".

  (* Protect the node we've just read *)
  iAssert (rcu.(RcuBlockInfo) γrdom ninfo2.(node_loc) ninfo2.(node_aid) (ms_node_rtype γcl))%I
    with "[-]" as "#BIninfo2".
  { iDestruct (mono_list_auth_idx_lookup with "CL●2 CL@genh2") as %CL2genh2.
    iDestruct (big_sepL_lookup with "AllNodes2") as "H"; [exact CL2genh2|].
    iDestruct "H" as (????) "(_ & _ & [BI _] & _)".
    iDestruct (view_at_mono_2 _ V2 with "BI") as "BI'"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V2 BI'") as "$". }

  iAssert (⌜ rlV !! aidh ⊑ Some genh2 ⌝)%I with "[-]" as %HrlVaidhgenh2.
  { destruct (rlV !! aidh) as [k|] eqn:HrlV; [|iPureIntro; done].
    iAssert (⌜ k ≤ genh2 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mh2". iDestruct "COND_Mh2" as (???) "[#omoh2◯ (%EQ & %Heh & %ehIN)]".
    inversion EQ. subst k. clear EQ.
    iDestruct (OmoAuth_OmoSnapOmo with "Mh●2 omoh2◯") as %PRE.
    eapply lookup_omo_mono in Heh; [|done].

    iDestruct (big_sepS_elem_of with "MAXgen_eh2") as "eh≤eh2"; [exact ehIN|].
    iDestruct (OmoLe_Le _ _ _ _ _ _ eidxh (wr_event genh2) with "Mh●2 eh≤eh2") as %Le; [done|..].
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. iPureIntro. done. }

  iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγh γh@genh2↦rcu BIninfo2") as "H"; [solve_ndisj|done|].
  iDestruct "H" as "[G #GBIninfo2]".

  (* Close the invariant *)
  iMod ("Hclose" with "[M●2 Mh●2 Mt●2 CL●2 BRh2 BRt2 AllNodes2 NPB2 MONO2 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●2 Mh●2 Mt●2 CL●2". rewrite omo_insert_r_write_op omo_insert_r_length.
    iFrame "B↦ BRh2 BRt2 AllNodes2 NPB2 MONO2 AllPrevLinks2 AllHeadMsg2 HeadLastMsg2 AllTailMsg2".
    iFrame "EnqSeen2 AllEvents2 HeadSeenTail2". done. }

  iModIntro. wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

  (* Inv access 3: read next field of the node *)
  iInv "QInv" as (E3) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs3 ??????????? Eh3 Et3 omo3) "(%omoh3 & %omot3 & %stlist3 & %moh3 & %mot3 & %CL3 & %Mono3 &
    QInfo' & M●3 & Mh●3 & Mt●3 & CL●3 & B↦ & BRh3 & BRt3 & AllNodes3 & NPB3 & #AllPrevLinks3 & #AllHeadMsg3 & #HeadLastMsg3 &
    #AllTailMsg3 & MONO3 & #EnqSeen3 & #AllEvents3 & #HeadSeenTail3 & [%NDCL3 %NEQaidhaidt3])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iDestruct (OmoAuth_OmoSnapOmo with "Mh●3 OMOh2◯") as %[_ LEomoh3wr].
  iDestruct (big_sepL_lookup with "AllHeadMsg3") as "#HMsg_eh3"; [by eapply prefix_lookup_Some in Eqgenh2|].
  iDestruct "HMsg_eh3" as (deqid2 eVh2' ninfo2' Vh2' st2 Ml2)
    "(eh2✓eVh2' & deqid2↦eh2 & MONO✓deqid2 & _ & deqid2↪st2 & CL@genh2' & _ & [%eVh2'EV _] & Ml2◯A & Hst2)".
  iDestruct (mono_list_idx_agree with "CL@genh2 CL@genh2'") as %<-. iClear "CL@genh2'".
  iDestruct (OmoEinfo_agree with "eh2✓eVh2 eh2✓eVh2'") as %<-. iClear "eh2✓eVh2'".
  rewrite eVh2EV in eVh2'EV. inversion eVh2'EV. subst Vh2'. clear eVh2'EV.

  iDestruct (view_at_mono_2 _ V2 with "Ml2◯A") as "#Ml2◯A'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2 Ml2◯A'") as "#Ml2◯".

  iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@genh2") as %HCL3genh2.
  iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[AllNodesInner AllNodesClose]"; [exact HCL3genh2|].
  iDestruct "AllNodesInner" as (eVenq2 El2 omol2 mol2)
    "(Ml2● & #ninfo2✓eVenq2 & #RESninfo2 & #Fieldl2 & Hgenh2)".
  iDestruct (OmoEview_update with "M●3 M◯ Ml2◯") as (Ml2') "(M●3 & #Ml2◯' & M⊢Ml2' & %SubMl2Ml2')".
  iDestruct (OmoSnapOmo_get with "Ml2●") as "#OMOl2◯".

  (* Get `append_only_loc` protected by RCU *)
  iMod (rcu.(Guard_acc) with "GBIninfo2 G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V2') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V2") as (V2'') "(#⊒V2'' & %LeV2V2'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>#IDX & >%EQaid & _ & >omol2↦ & >ro↦)".
  iEval (rewrite view_at_objective_iff) in "IDX".
  iDestruct (CL_idx_agree with "CL●3 CL@genh2 IDX") as %<-; [done..|].
  iDestruct (mono_list_idx_agree with "CL@genh2 IDX") as %<-. iClear "IDX". clear EQaid.
  rewrite shift_0.

  wp_apply (append_only_loc_acquire_read with "[$Ml2● $Ml2◯' $omol2↦ $⊒V2'']"); [solve_ndisj|].
  iIntros (el2 genl2 vl2' Vl2 V3 eVl2 eVl2n)
    "(Pures & Ml2● & RCOMMIT & #MAXgen_el2 & #el2✓eVl2 & #el2n✓eVl2n & #el2=el2n & #⊒V3 & #Ml2◯'' & omol2↦)".
  iDestruct "Pures" as %(Hgenl2 & eVl2EV & LeV2''Vl2V3 & eVl2nEV & eVl2nSYNC).

  iMod ("RESreturn" with "[omol2↦ ro↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol2↦ ro↦] ⊒V3").
    repeat iExists _. rewrite shift_0. iFrame "omol2↦ ro↦ HistInv CL@genh2". done. }
  iModIntro.

  iAssert (@{V0'} OmoEview γg M)%I with "[-]" as "#M◯@V0'".
  { iDestruct "QueueLocal@V0'" as (???????????????) "(_ & _ & _ & M◯@V0' & _)". iFrame "M◯@V0'". }

  destruct genl2.
  { (* Read None value from next field. [EmpDeq] case *)
    iAssert (⌜ st2 = [] ∧ vl2' = #0 ∧ el2 = 0 ⌝)%I with "[Ml2● Fieldl2]" as %(-> & -> & ->).
    { iDestruct "Fieldl2" as (eVl0) "(#e0✓eVl0 & %eVl0EV & CASE)".
      destruct st2.
      - iAssert (⌜ el2 = 0 ⌝)%I with "[CASE]" as %->.
        { by iDestruct "CASE" as "[%Homol2|(%&%&%&%&%& [%Homol2 _] & _)]";
          rewrite Homol2 in Hgenl2; inversion Hgenl2. }
        iDestruct (OmoEinfo_agree with "e0✓eVl0 el2✓eVl2") as %<-.
        rewrite eVl2EV /= in eVl0EV. by subst vl2'.
      - iDestruct "Hst2" as (???) "(OMOl2◯' & _ & [-> %Homol2'])".
        iDestruct (OmoAuth_OmoSnapOmo with "Ml2● OMOl2◯'") as %[_ LEomol2wr].
        iDestruct "CASE" as "[%Homol2|CASE2]".
        + rewrite omo_insert_r_write_op Homol2 Homol2' in LEomol2wr.
          apply prefix_length in LEomol2wr. simpl in *. lia.
        + iDestruct "CASE2" as (?????) "[(%Homol2 & %NEQ & _) _]".
          rewrite omo_insert_r_write_op Homol2 Homol2' in LEomol2wr.
          rewrite Homol2 /= in Hgenl2. inversion Hgenl2. subst el2. clear Hgenl2.
          have EQ : el = el0; [|subst el0].
          { have Lookup : [0; el] !! 1 = Some el by done.
            eapply prefix_lookup_Some in Lookup; [|exact LEomol2wr]. by inversion Lookup. }
          iDestruct (big_sepS_elem_of _ _ el with "MAXgen_el2") as "#el≤e0"; [set_solver|].
          set omol2n := omo_insert_r omol2 0 (length El2).
          have Lookup1 : lookup_omo omol2n (wr_event 0) = Some 0.
          { rewrite lookup_omo_wr_event omo_insert_r_write_op Homol2. done. }
          have Lookup2 : lookup_omo omol2n (wr_event 1) = Some el.
          { rewrite lookup_omo_wr_event omo_insert_r_write_op Homol2. done. }
          iDestruct (OmoLe_Le with "Ml2● el≤e0") as %LE; [done|done|simpl in *; lia]. }

    iAssert (OmoUB γg M deqid2)%I with "[-]" as "#MAXgen_deqid2".
    { iApply big_sepS_forall. iIntros "%e %eM".
      iDestruct (OmoAuth_OmoEview with "M●3 M◯") as %MIncl.
      specialize (MIncl _ eM) as [eV He].
      iDestruct (big_sepL_lookup with "AllEvents3") as "eInfo"; [exact He|].
      destruct (eV.(omo_event.type)) eqn:HeVev.
      - iAssert (∃ gen ninfo, ⌜ CL0 !! gen = Some ninfo ∧ ninfo.(enq_eid) = e ⌝)%I
          with "[-]" as (gen ninfo) "[%HCL0gen %EQe]".
        { iDestruct "M_CL0" as "[M_CL0 M_CL0']".
          iDestruct (big_sepS_elem_of with "M_CL0'") as (eV0) "[e✓eV0 HeV0]"; [exact eM|].
          iDestruct (OmoAuth_OmoEinfo with "M●3 e✓eV0") as %He'.
          rewrite He in He'. inversion He'. subst eV0. clear He'. rewrite HeVev.
          iDestruct "HeV0" as %eIn. rewrite elem_of_list_lookup in eIn.
          destruct eIn as [gen Hgen]. rewrite !list_lookup_fmap in Hgen.
          destruct (CL0 !! gen) eqn:Heq; [|done]. rename n into ninfo.
          inversion Hgen. subst e. clear Hgen. iExists gen,ninfo. iPureIntro. done. }
        iDestruct (mono_list_auth_lb_valid with "CL●3 CL◯0") as %[_ LECL0CL2].
        apply (prefix_lookup_Some _ CL3) in HCL0gen as HCL2gen; [|done].
        destruct (le_lt_dec gen genh2) as [LE|LT].
        { iDestruct (gen_le_enq_deq with "AllHeadMsg3 deqid2↦eh2 MONO✓deqid2
            Mh●3 MONO3 CL●3") as "H".
          { done. } { by eapply prefix_lookup_Some in Eqgenh2. } { done. }
          rewrite EQe. iFrame "H". }

        have [ninfo' Hlookup] : is_Some (CL0 !! (genh2 + 1)).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HCL0gen. lia. }
        iAssert (∃ omol', OmoSnapOmo ninfo2.(γ_link) ninfo2.(γs_link) omol' ∗ ⌜ length omol' = 2 ⌝)%I
          with "[-]" as (?) "[#OMOl2◯n %LEN]".
        { iDestruct (big_sepL_lookup with "AllPrevLinks3") as "Info"; [by eapply prefix_lookup_Some in Hlookup|].
          replace (genh2 + 1) with (S genh2) by lia.
          iDestruct "Info" as (? omol') "(CL@genh2' & _ & Ml2◯n & %LEN)".
          iDestruct (mono_list_idx_agree with "CL@genh2 CL@genh2'") as %<-.
          iExists omol'. by iFrame "Ml2◯n". }

        iDestruct "Fieldl2" as (eVl0) "(_ & _ & [%Homol2|CASE2])".
        { iDestruct (OmoAuth_OmoSnapOmo with "Ml2● OMOl2◯n") as %[_ LE].
          rewrite omo_insert_r_write_op Homol2 in LE. apply prefix_length in LE.
          rewrite -omo_write_op_length LEN /= in LE. lia. }

        iDestruct "CASE2" as (?????) "((%Homol2 & %NEQ & _) & CL@Sgenh2 & el✓eVl & _ & _ &
          ninfo'↦el & ninfo'⊒el & _)".
        iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@Sgenh2") as %Hlookup'.
        apply (prefix_lookup_Some _ CL3) in Hlookup as HCL3lookup; [|done].
        rewrite HCL3lookup in Hlookup'. inversion Hlookup'. subst ninfo'0. clear Hlookup'.

        iAssert (⌜ el ∈ Ml2' ⌝)%I with "[-]" as %elMl2'.
        { iDestruct "M_CL0" as "[M_CL0 _]".
          iDestruct (big_sepL_lookup with "M_CL0") as %?; [exact Hlookup|].
          by iDestruct (OmoHb_HbIncluded with "ninfo'⊒el M⊢Ml2'") as %?. }
        iDestruct (big_sepS_elem_of with "MAXgen_el2") as "#el≤e0"; [exact elMl2'|].
        iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event 1) (wr_event 0) with "Ml2● el≤e0") as %LE;
          try by rewrite lookup_omo_wr_event omo_insert_r_write_op Homol2. simpl in LE. lia.
      - iDestruct "eInfo" as (???) "(e⊒eh & e=e' & eh=eh' & e'↦eh' & MONO✓e')".
        iDestruct (OmoHb_HbIncluded with "e⊒eh M⊢Mh'") as %ehMh'; [done|].
        iDestruct (big_sepS_elem_of _ _ eh with "MAXgen_eh2") as "#eh≤eh2".
        { clear -SubMh'Mh2 ehMh'. set_solver. }
        iDestruct (OmoEq_Le_trans with "[] eh≤eh2") as "eh'≤eh2"; [by iApply OmoEq_sym|].
        iApply OmoEq_Le_trans; [done|].
        iApply (CWMono_acc with "MONO3 MONO✓e' MONO✓deqid2 e'↦eh' deqid2↦eh2 eh'≤eh2").
      - iDestruct "eInfo" as (???) "(e⊒eh & e=e' & eh=eh' & e'↦eh' & MONO✓e')".
        iDestruct (OmoHb_HbIncluded with "e⊒eh M⊢Mh'") as %ehMh'; [done|].
        iDestruct (big_sepS_elem_of _ _ eh with "MAXgen_eh2") as "#eh≤eh2".
        { clear -SubMh'Mh2 ehMh'. set_solver. }
        iDestruct (OmoEq_Le_trans with "[] eh≤eh2") as "eh'≤eh2"; [by iApply OmoEq_sym|].
        iApply OmoEq_Le_trans; [done|].
        iApply (CWMono_acc with "MONO3 MONO✓e' MONO✓deqid2 e'↦eh' deqid2↦eh2 eh'≤eh2"). }

    iMod "AU" as (????) "[>M●3' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●3 M●3'") as %(<- & <- & <- & <-).
    iCombine "M●3 M●3'" as "M●3".

    set deqId := length E3.
    set M' := {[deqId]} ∪ M.
    set egV' := mkOmoEvent EmpDeq V3 M'.
    set E3' := E3 ++ [egV'].
    have SubE3E3' : E3 ⊑ E3' by apply prefix_app_r.

    iDestruct (view_at_mono_2 _ V3 with "M◯@V0'") as "#M◯@V3"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V3 with "QueueLocal@V0'") as "QueueLocal@V3"; [solve_lat|].

    iMod (OmoAuth_insert_ro with "M●3 M◯@V3 RCOMMIT deqid2↪st2 MAXgen_deqid2 []")
      as (gen) "(M●3 & #M◯n & #deqId↦el2n & #deqid2=deqId & #deqId✓egV' & RCOMMIT & _)".
    { have ? : omo.step deqId egV' [] [] by subst; apply queue_step_EmpDeq; [done|set_solver-].
      iPureIntro. by split_and!. }
    iMod (OmoHb_new_1 with "M●3 deqId✓egV' ehn2✓eVhn2") as "[M●3 #deqId⊒ehn2]".
    { subst egV'. rewrite eVhn2SYNC. simpl. solve_lat. }
    iDestruct (OmoHbToken_finish with "M●3") as "[M●3 M●3']".
    iDestruct (OmoLe_get_from_Eq with "deqid2=deqId") as "deqid2≤deqId".
    iDestruct (OmoUB_mono with "MAXgen_deqid2 deqid2≤deqId") as "MAXdeqId".

    iMod ("Commit" $! 0%Z V3 EmpDeq γs3 E3' _ _ M' with "[M●3' RCOMMIT]") as "HΦ".
    { iFrame "⊒V3 M●3' RCOMMIT MAXdeqId". iSplit.
      - iDestruct "QueueLocal@V3" as (???????????????) "(QInfo' & _ & IRD@V3 & _ & Mh◯@V3 & Mt◯@V3 & _ & ⊒Vi@V3 & _)".
        iEval (rewrite view_at_objective_iff) in "QInfo'".
        iDestruct (QueueBaseInfo_agree with "QInfo QInfo'") as %EQ.
        destruct EQ as (<- & <- & <- & <- & <- & <- & _ & <- & <- & <- & <- & <- & <-).
        iDestruct (eView_Enq_exact_insert_nonenq with "M_CL0 deqId✓egV'") as "#M_CL0'"; [by subst egV'|].
        repeat iExists _. iFrame "QInfo QInv IRD@V3 M◯n M_CL0' CL◯0 Mh◯@V3 Mt◯@V3 ⊒Vi@V3". iPureIntro. done.
      - iPureIntro. split_and!; try done; [solve_lat|set_solver-|]. by eexists. }

    iMod ("Hclose" with "[-HΦ G]") as "_".
    { iDestruct ("AllNodesClose" with "[Ml2● Hgenh2]") as "AllNodes3".
      { repeat iExists _. iFrame "Ml2● RESninfo2 Hgenh2 ninfo2✓eVenq2".
        rewrite omo_insert_r_write_op. iFrame "Fieldl2". }

      repeat iExists _. iFrame "QInfo". iFrame. rewrite omo_insert_r_write_op.
      iFrame "AllPrevLinks3 AllHeadMsg3 HeadLastMsg3 AllTailMsg3 EnqSeen3 HeadSeenTail3".
      iSplitL; [|iPureIntro; done]. iNext.
      iApply big_sepL_snoc. iFrame "AllEvents3". simpl. repeat iExists _.
      iFrame "deqId⊒ehn2 MONO✓deqid2 deqid2↦eh2". by iSplit; iApply OmoEq_sym. }

    iModIntro. wp_pures. iApply ("HΦ" with "G"). }

  (* Successfully read nonnull value from next field. Prepare for CAS and close the invariant *)
  iPoseProof "Fieldl2" as (eVl0) "(_ & _ & [%Homol2|CASE2])"; [by rewrite Homol2 /= in Hgenl2|clear eVl0].
  iDestruct "CASE2" as (el2' eVl2' ninfo3 eVenq3 Vl2')
    "((%Homol2' & %NEQel2 & %eVl2EV' & %Leninfo3Vl2) & CL@Sgenh2 & el2'✓eVl2' & ninfo3✓eVenq3 &
      %Leeinfo3SYNCVl2 & #ninfo3↦el3 & #ninfo3⊒el3 & _)".
  rewrite Homol2' /= in Hgenl2. destruct genl2; [|done]. inversion Hgenl2. subst el2'. clear Hgenl2.
  iDestruct (OmoEinfo_agree with "el2✓eVl2 el2'✓eVl2'") as %<-. iClear "el2'✓eVl2'".
  rewrite eVl2EV in eVl2EV'. inversion eVl2EV'. subst vl2' Vl2'. clear eVl2EV'.

  iDestruct ("AllNodesClose" with "[Hgenh2 Ml2●]") as "AllNodes3".
  { repeat iExists _. iFrame "RESninfo2 Ml2● Hgenh2 ninfo2✓eVenq2".
    rewrite omo_insert_r_write_op. iFrame "Fieldl2". }

  iDestruct (mono_list_auth_idx_lookup with "CL●3 CL@Sgenh2") as %HCL3Sgenh2.
  iDestruct (big_sepL_lookup_acc with "AllNodes3") as "[AllNodesInner AllNodesClose]"; [exact HCL3Sgenh2|].
  rewrite /AllNodesInner.
  iDestruct "AllNodesInner" as (????) "(H1 & H2 & H3 & H4 & (%zl3 & -> & %eVenq3EV & %GTzl3))".
  iDestruct (OmoEinfo_agree with "ninfo3✓eVenq3 H2") as %<-.
  iDestruct ("AllNodesClose" with "[H1 H2 H3 H4]") as "AllNodes3".
  { repeat iExists _. iFrame "H1 H2 H3 H4". iPureIntro. exists zl3. done. }

  (* Before calling `try_deq_move_tail`, protect the tail location first *)
  iDestruct "BRt3" as (Hγt3 ninfot3) "(γt↦rcu & γt←rcu & #BIγt@Vi & #CL@pomot3 & [%EQlenHγt3 %LASTHγt3])".
  iDestruct (view_at_elim with "⊒Vi BIγt@Vi") as "BIγt".
  iMod (rcu.(Guard_protect_RcuPointedBy) with "IRD G BIγt γt←rcu") as "H"; [solve_ndisj|].
  iDestruct "H" as "(G & γt←rcu & #GBIγt)".
  iAssert (BaseNodeRcuRes γrdom γcl γt γst qt aidt Vi (omo_write_op omot3))%I with "[γt↦rcu γt←rcu]" as "BRt3".
  { repeat iExists _. iFrame. iFrame "BIγt@Vi CL@pomot3". iPureIntro. done. }

  (* Close the invariant *)
  iMod ("Hclose" with "[M●3 Mh●3 Mt●3 CL●3 BRh3 BRt3 AllNodes3 NPB3 MONO3 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●3 Mh●3 Mt●3 CL●3".
    iFrame "B↦ BRh3 BRt3 AllNodes3 NPB3 MONO3 AllPrevLinks3 AllHeadMsg3 HeadLastMsg3 AllTailMsg3".
    iFrame "EnqSeen3 AllEvents3 HeadSeenTail3". done. }

  iModIntro. wp_pure _ credit:"£". wp_pure _. wp_if.

  (* Call `try_deq_move_tail` to prevent tail pointer lagging behind the head pointer *)
  wp_apply (try_deq_move_tail_spec with "⊒V3 Mt◯ QInfo QInv IRD CL@genh2
    CL@Sgenh2 OMOh2◯ eh2✓eVh2 ninfo3✓eVenq3 BIγt GBIγt GBIninfo2 [$G q₁↦]").
  { done. } { solve_lat. } { solve_lat. } { rewrite eVh2EV /=. solve_lat. } { solve_lat. } { iExists _. iFrame. }

  iIntros (omot3' et3) "(G & #omot3'◯ & #⊒et3 & (%eidxt3 & %Het3 & %LTgenh2eidxt3))".
  iDestruct (view_at_intro_incl with "⊒et3 ⊒V3") as (V3') "(⊒V3' & %LeV3V3' & ⊒et3@V3')".

  wp_pures. rewrite shift_0. wp_read. wp_bind (casʳᵉˡ(_, _, _))%E.

  (* Inv access 4: CAS on head location *)
  iInv "QInv" as (E4) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs4 ??????????? Eh4 Et4 omo4) "(%omoh4 & %omot4 & %stlist4 & %moh4 & %mot4 & %CL4 & %Mono4 &
    QInfo' & M●4 & Mh●4 & Mt●4 & CL●4 & B↦ & BRh4 & BRt4 & AllNodes4 & NPB4 & #AllPrevLinks4 & #AllHeadMsg4 & #HeadLastMsg4 &
    #AllTailMsg4 & MONO4 & #EnqSeen4 & #AllEvents4 & #HeadSeenTail4 & [%NDCL4 %NEQaidhaidt4])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".
  iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 OMOt2◯") as %[_ LEomot2wr].
  iDestruct (OmoAuth_wf with "Mt●4") as %[OMO_GOODt4 _].
  iDestruct (OmoAuth_omo_nonempty with "Mt●4") as %Nomot4.
  have NZomot4 : length omot4 ≠ 0 by destruct omot4; try done; lia.
  iDestruct (OmoAuth_omo_nonempty with "Mh●4") as %Nomoh4.
  have NZomoh4 : length omoh4 ≠ 0 by destruct omoh4; try done; lia.
  iDestruct (head_tail_omo_len_cmp with "Mt●4 HeadSeenTail4") as %Leomoh4omot4.
  iDestruct (OmoAuth_OmoSnapOmo with "Mh●4 OMOh2◯") as %[_ LEh2h4wr].

  iMod (rcu.(Guard_acc) with "GBIγh G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V3'') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V3'") as (V3''') "(#⊒V3''' & %LeV3'V3''' & RES)".
  iEval (rewrite view_at_later) in "RES". iDestruct "RES" as "[_ >omoh↦4]".

  wp_apply (append_only_loc_cas_only_cas_live_loc _ _ _ _ _ _ _ ∅ _ _ _ ninfo2.(node_loc)
    ninfo3.(node_loc) _ ∅ with "[$Mh●4 $⊒Mh2 $omoh↦4 $⊒V3''']"); try done; [solve_ndisj|..].

  iIntros (b4 eh4 genh4 vh4 Vh4 V4 moh4' omoh4' eVh4 eVhn4)
    "(Pures & #MAXgen_eh4 & #eh4✓eVh4 & #ehn4✓eVhn4 & Mh●4 & #⊒V4 & #⊒Mh4@V4 & omoh↦4 & CASE)".
  iDestruct "Pures" as %(Eqgenh4 & eVh4EV & LeV3'''V4).

  iMod ("RESreturn" with "[omoh↦4]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omoh↦4] ⊒V4").
    repeat iExists _. iFrame "omoh↦4 HistInv". done. }
  iModIntro.

  iDestruct "CASE" as "[[Pures _] | [Pures sVw4]]".
  { (* CAS failed, FAIL_RACE case *)
    iDestruct "Pures" as %(-> & NEq & -> & Homoh4' & eVhn4EV & eVhn4SYNC).

    (* Close the invariant *)
    iMod ("Hclose" with "[M●4 Mh●4 Mt●4 CL●4 BRh4 BRt4 AllNodes4 NPB4 MONO4 B↦]") as "_".
    { repeat iExists _. iFrame "QInfo M●4 Mh●4 Mt●4 CL●4". rewrite Homoh4' omo_insert_r_write_op omo_insert_r_length.
      iFrame "B↦ BRh4 BRt4 AllNodes4 NPB4 MONO4 AllPrevLinks4 AllHeadMsg4 HeadLastMsg4 AllTailMsg4".
      iFrame "EnqSeen4 AllEvents4 HeadSeenTail4". done. }

    iMod "AU" as (γs E omo stlist) "[>M●4 [_ Commit]]".
    iMod ("Commit" $! FAIL_RACE V4 dummy_qevt γs E _ _ M with "[M●4]") as "HΦ".
    { iFrame "⊒V4 M●4". iSplit; [|done]. iFrame "QueueLocal@V0'". }

    iModIntro. wp_pures. iApply ("HΦ" with "G"). }

  (* CAS success *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw4" as (Vw4 (Eqmoh4' & Homoh4' & eVhn4EV & eVhn4SYNC &
    LeVh4Vw4 & NEqVh4Vw4 & NLeV4Vh4 & NEqV3'''V4 & LeV4Vw4)) "(_ & _ & WCOMMIT)".

  iDestruct (big_sepL_lookup with "AllHeadMsg4") as "HMsg_eh4"; [exact Eqgenh4|].
  iDestruct "HMsg_eh4" as (deqid4 eVh4' ninfo4 Vh4' st4 Ml4) "(eh4✓eVh4' & deqid4↦eh4 &
    MONO✓deqid4 & _ & deqid4↪st4 & CL@genh4 & γh@genh4↦rcu & [%eVh4'EV %Leninfo2Vh4] & Ml4◯A & Hst4)".
  iDestruct (OmoEinfo_agree with "eh4✓eVh4 eh4✓eVh4'") as %<-. iClear "eh4✓eVh4'".
  rewrite eVh4EV in eVh4'EV. inversion eVh4'EV. subst Vh4'. clear eVh4'EV. rename H0 into EQlocninfo2ninfo4.

  (* Exploit ABA freedom to agree aid of the node we've previously read from head to the latest node *)
  iAssert (@{ninfo4.(base_view)} rcu.(RcuBlockInfo) γrdom ninfo4.(node_loc) ninfo4.(node_aid) (ms_node_rtype γcl))%I
    with "[-]" as "#BIninfo4@ninfo4".
  { iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@genh4") as %CL4genh4.
    iDestruct (big_sepL_lookup with "AllNodes4") as "H"; [exact CL4genh4|].
    iDestruct "H" as (????) "(_ & _ & [BI _] & _)". iFrame "BI". }

  iAssert (⌜ rlV !! aidh ⊑ Some (length omoh4 - 1) ⌝)%I with "[-]" as %HrlVaidhgenh4.
  { destruct (rlV !! aidh) as [k|] eqn:HrlV; [|iPureIntro; done].
    iAssert (⌜ k ≤ length omoh4 - 1 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mh2". iDestruct "COND_Mh2" as (???) "[#omoh2◯ (%EQ & %Heh & %ehIN)]".
    inversion EQ. subst k. clear EQ.
    iDestruct (OmoAuth_OmoSnapOmo with "Mh●4 omoh2◯") as %PRE.
    eapply lookup_omo_mono in Heh; [|done].

    iDestruct (big_sepS_elem_of with "MAXgen_eh4") as "eh≤eh4"; [exact ehIN|].
    iDestruct (OmoLe_Le _ _ _ _ _ _ eidxh (wr_event (length omoh4 - 1)) with "Mh●4 eh≤eh4") as %Le; [done|..].
    { rewrite Homoh4' lookup_omo_wr_event omo_append_w_write_op lookup_app_l; [done|].
      apply lookup_lt_Some in Eqgenh4. done. }
    simpl in Le. iPureIntro. done. }

  iCombine "IRD G GBIγh GBIninfo2" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V2") as (V) "(#⊒V & %LeV2V & (IRD@V & G@V & GBIγh@V & GBIninfo2@V))".
  iAssert (|={_}=> @{V ⊔ ninfo4.(base_view)} (rcu.(Guard) γrdom γrg g rlV ∗
    rcu.(GuardedBlockInfo) γrdom γrg ninfo4.(node_loc) ninfo4.(node_aid) (ms_node_rtype γcl)))%I
    with "[IRD@V G@V GBIγh@V]" as ">[G GBIninfo4]".
  { iCombine "IRD@V G@V GBIγh@V" as "RES".
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "RES") as "RES"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "BIninfo4@ninfo4") as "BIninfo4"; [solve_lat|].
    iDestruct (view_at_objective_iff _ (V ⊔ ninfo4.(base_view)) with "γh@genh4↦rcu") as "RES'".
    iCombine "RES BIninfo4 RES'" as "RES". rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "((#IRD & G & #GBIγh) & #BIninfo4 & #γh@genh4↦rcu)".

    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγh γh@genh4↦rcu BIninfo4") as "H"; [solve_ndisj|done|].
    iModIntro. iDestruct "H" as "[$ $]". }
  rewrite -EQlocninfo2ninfo4.

  iAssert (@{V ⊔ ninfo4.(base_view)} ⌜ ninfo2.(node_aid) = ninfo4.(node_aid) ⌝)%I with "[-]" as %EQaid.
  { iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "GBIninfo2@V") as "GBIninfo2'"; [solve_lat|].
    iCombine "GBIninfo2' GBIninfo4" as "RES". iApply (view_at_mono with "RES"); [done|].
    iIntros "[GBIninfo2 GBIninfo4]".
    by iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIninfo2 GBIninfo4") as %EQaid. }

  iDestruct (CL_idx_agree with "CL●4 CL@genh2 CL@genh4") as %->; [done..|].
  iDestruct (mono_list_idx_agree with "CL@genh2 CL@genh4") as %<-. clear EQaid. iClear "CL@genh4".
  iEval (rewrite Nat.sub_add; [|lia]) in "CL@Sgenh2".

  rewrite (_: V ⊔ ninfo2.(base_view) = V); [|solve_lat].
  iDestruct (view_at_elim with "⊒V G") as "G".
  iDestruct (view_at_elim with "⊒V GBIninfo4") as "GBIninfo4".
  iDestruct "GBIninfo4" as "#GBIninfo4".
  iClear "GBIninfo2@V ⊒V". clear LeV2V V.

  (* Add the new edge into RcuPointsTo/RcuPointedBy resources *)
  iDestruct "BRh4" as (Hγh4 ninfoh4) "(γh↦rcu & γh←rcu & _ & IDX & [%EQlenHγh4 %LASTHγh4])".
  iEval (rewrite -omo_write_op_length) in "IDX".
  iDestruct (mono_list_idx_agree with "CL@genh2 IDX") as %<-. iClear "IDX".

  iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@genh2") as %HCL4genh2.
  iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@Sgenh2") as %HCL4Sgenh2.
  apply lookup_lt_Some in HCL4Sgenh2 as LTSgenh2.
  have EQCL4ninfo2ninfo3 : CL4 = take (length omoh4 - 1) CL4 ++ ninfo2 :: ninfo3 :: drop (length omoh4 + 1) CL4.
  { rewrite -{1}(take_drop (length omoh4 - 1) CL4).
    erewrite drop_S; [|done]. rewrite (_: S (length omoh4 - 1) = length omoh4); [|lia].
    erewrite drop_S; [|done]. rewrite (_: S (length omoh4) = length omoh4 + 1); [|lia]. done. }
  iEval (rewrite /NodePointedBy {1}EQCL4ninfo2ninfo3 big_sepL_app) in "NPB4".
  iDestruct "NPB4" as "(NPB4l & H1 & H2 & NPB4r)".

  iEval (rewrite take_length Nat.min_l; [|lia]) in "H1".
  iEval (rewrite Nat.add_0_r decide_False; [|lia]) in "H1".
  iDestruct "H1" as (B4ninfo2) "[ninfo2←rcu %EQB4ninfo2]".
  rewrite decide_True in EQB4ninfo2; [|lia]. subst B4ninfo2.

  iEval (rewrite take_length Nat.min_l; [|lia]) in "H2".
  iEval (rewrite decide_False; [|lia]) in "H2".
  iDestruct "H2" as (B4ninfo3) "[ninfo3←rcu %EQB4ninfo3]".

  iDestruct (OmoSnapOmo_get with "Mh●4") as "#omoh4'◯".
  iMod (RcuPointsTo_link_obj with "γh↦rcu ninfo3←rcu") as "[γh↦rcu ninfo3←rcu]".
  iDestruct (rcu.(RcuPointsToSnap_get) (length (omo_write_op omoh4)) with "γh↦rcu") as "#γh@last4↦rcu".
  { rewrite -EQlenHγh4 lookup_app_1_eq. done. }

  (* Prove `length omoh4 ≠ length omot4` *)
  destruct (decide (length omoh4 = length omot4)) as [EQlenomoh4omot4|NEQlenomoh4omot4].
  { iDestruct (OmoAuth_OmoSnapOmo with "Mt●4 omot3'◯") as %[_ PRE].
    apply prefix_length in PRE as Le. rewrite -!omo_write_op_length in Le.
    apply lookup_omo_lt_Some in Het3 as LT. lia. }

  iAssert (NodePointedBy γrdom aidh aidt CL4 (length omoh4' - 1) (length omot4 - 1))%I
    with "[NPB4l NPB4r ninfo3←rcu]" as "NPB4".
  { rewrite /NodePointedBy {21}EQCL4ninfo2ninfo3. rewrite big_sepL_app !big_sepL_cons.
    iSplitL "NPB4l"; last iSplitR; last iSplitR "NPB4r".
    - iApply (big_sepL_impl with "NPB4l"). iModIntro. iIntros (i ninfo Hi) "H".
      rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi]. iClear "∗#".
      rewrite Homoh4' omo_append_w_length decide_True; [|lia]. done.
    - iClear "∗#". rewrite take_length Homoh4' omo_append_w_length decide_True; [|lia]. done.
    - rewrite take_length Homoh4' omo_append_w_length Nat.min_l; [|lia].
      rewrite (@decide_False _ (length omoh4 - 1 + 1 < length omoh4 + 1 - 1)); [|lia].
      iExists _. iFrame. iPureIntro. rewrite decide_True; [|lia].
      rewrite decide_False in EQB4ninfo3; [|lia].
      rewrite decide_True in EQB4ninfo3; [|lia]. subst B4ninfo3.
      rewrite Nat.sub_add; [|lia]. rewrite EQlenHγh4 -omo_write_op_length. set_solver-.
    - iApply (big_sepL_impl with "NPB4r"). iModIntro.
      iIntros (i ninfo Hi) "H". rewrite take_length Nat.min_l; [|lia].
      iEval (rewrite decide_False; [|lia]) in "H". iDestruct "H" as (?) "[PB %CASE]".
      rewrite Homoh4' omo_append_w_length.
      rewrite (@decide_False _ (length omoh4 - 1 + S (S i) < length omoh4 + 1 - 1)); [|lia].
      iExists _. iFrame. iPureIntro. rewrite decide_False; [|lia].
      rewrite decide_False in CASE; [|lia]. done. }

  iAssert (BaseNodeRcuRes γrdom γcl γh γsh qh aidh Vi (omo_write_op omoh4'))%I
    with "[γh↦rcu γh←rcu]" as "BRh4".
  { repeat iExists _. iFrame. iFrame "BIγh@Vi".
    rewrite Homoh4' omo_append_w_write_op app_length /= Nat.add_sub -!omo_write_op_length.
    iFrame "CL@Sgenh2". iPureIntro. rewrite last_snoc. split; [|done].
    rewrite app_length /= EQlenHγh4 -omo_write_op_length. lia. }

  (* Detach the node *)
  iDestruct (view_at_mono_2 _ V2 with "ninfo2←rcu") as "ninfo2←rcu"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2 ninfo2←rcu") as "ninfo2←rcu".
  iMod (rcu.(RcuPointedBy_seen_next) (length omoh4 - 1) (length omoh4) with "BIγh@Vi ninfo2←rcu []")
    as "ninfo2←rcu"; [solve_ndisj|lia|..].
  { iDestruct (view_at_elim with "⊒V4 ⊒Mh4@V4") as "Seen".
    iExists _,(length Eh4),(wr_event (length omoh4)). iFrame "omoh4'◯".
    iSplit. { iApply (OmoEview_mono with "Seen"); set_solver-. }
    iPureIntro. split; [|done]. rewrite Homoh4' lookup_omo_wr_event omo_append_w_write_op.
    rewrite omo_write_op_length lookup_app_1_eq. done. }
  iMod (rcu.(RcuPointedBy_seen_next) (length omoh4 - 1) (gen_of eidxt3) with "BIγt@Vi ninfo2←rcu []")
    as "ninfo2←rcu"; [solve_ndisj|lia|..].
  { iDestruct (view_at_elim with "⊒V3' ⊒et3@V3'") as "Seen".
    iExists _,et3,_. iFrame "omot3'◯ Seen". done. }

  rewrite (_: {[(aidh, length omoh4 - 1); (aidt, length omoh4 - 1)]}
    ∖ {[(aidh, length omoh4 - 1)]} ∖ {[(aidt, length omoh4 - 1)]} = ∅); [|set_solver-].

  iDestruct (big_sepL_lookup_acc with "AllNodes4") as "[AllNodesInner AllNodesClose]"; [exact HCL4genh2|].
  iDestruct "AllNodesInner" as (eVenq4 El4 omol4 mol4) "(Ml2● & #ninfo4✓eVenq4 & #RESninfo4 & #Fieldl4 & Hgenh4)".
  iDestruct (OmoEinfo_agree with "ninfo2✓eVenq2 ninfo4✓eVenq4") as %<-. iClear "ninfo4✓eVenq4".

  iPoseProof "Fieldl4" as (eVl0) "(_ & _ & [%Homol4|CASE2])".
  { iDestruct (OmoAuth_OmoSnapOmo with "Ml2● OMOl2◯") as %[_ LEwr].
    apply prefix_length in LEwr. rewrite Homol2' Homol4 /= in LEwr. lia. }
  iDestruct "CASE2" as (el4 eVl4 ninfo4n eVenq4n Vl4n) "((%Homol4 & %NEQel4 & %eVl4EV' & %Leninfo3Vl4n) &
    CL@Sgenh4 & el4✓eVl4 & ninfo4n✓eVenq4n & %LeeVenq3Vl4n & ninfo4n↦el4 & ninfo4n⊒el4 & _)".

  rewrite Nat.sub_add; [|lia].
  iDestruct (mono_list_idx_agree with "CL@Sgenh2 CL@Sgenh4") as %<-. iClear "CL@Sgenh4".
  iDestruct (OmoEinfo_agree with "ninfo3✓eVenq3 ninfo4n✓eVenq4n") as %<-. iClear "ninfo4n✓eVenq4n".

  iAssert (⌜ eh2 = eh4 ⌝)%I with "[-]" as %<-.
  { eapply prefix_lookup_Some in Eqgenh2 as Eqgenh2'; [|exact LEh2h4wr].
    rewrite Eqgenh4 in Eqgenh2'. inversion Eqgenh2'. iPureIntro. done. }
  iDestruct (OmoEinfo_agree with "eh2✓eVh2 eh4✓eVh4") as %<-. iClear "eh4✓eVh4".
  rewrite eVh2EV in eVh4EV. inversion eVh4EV. subst Vh4. clear eVh4EV.

  (** 3 possible positions to insert a [Deq] event
      1. right after last [Deq] event
      2. right after matching [Enq] event
      3. right after latest [Enq] event that the thread has observed
      Among them, we should choose the latest event *)

  (* Candidate #1 *)
  iDestruct (OmoAuth_OmoCW_l' with "M●4 deqid4↦eh4") as %[eidx4 Heidx4].
  iDestruct (OmoAuth_OmoSnap with "M●4 deqid4↪st4") as %Hst4; [exact Heidx4|].
  set gen1 := gen_of eidx4.

  (* Candidate #2 *)
  iDestruct (OmoAuth_OmoEinfo' with "M●4 ninfo3✓eVenq3") as %[eidx3 Heidx3].
  set gen2 := gen_of eidx3.

  (* Candidate #3 *)
  have [ninfoL HninfoL] : is_Some (last CL0) by rewrite last_is_Some.
  iAssert (∃ eVL, OmoEinfo γg ninfoL.(enq_eid) eVL)%I with "[-]" as (eVL) "#ninfoL✓eVL".
  { iDestruct "M_CL0" as "[M_CL0 M_CL0']".
    iDestruct (big_sepL_lookup with "M_CL0") as %INCL; [by rewrite last_lookup in HninfoL|].
    iDestruct (big_sepS_elem_of with "M_CL0'") as (eVL) "[#ninfoL✓eVL _]"; [done|]. by iExists eVL. }
  iDestruct (OmoAuth_OmoEinfo' with "M●4 ninfoL✓eVL") as %[eidxL HeidxL].
  set gen3 := gen_of eidxL.

  set gen := gen1 `max` gen2 `max` gen3.
  have LEgen1gen : gen1 ≤ gen by lia.
  have LEgen2gen : gen2 ≤ gen by lia.
  have LEgen3gen : gen3 ≤ gen by lia.

  iDestruct "HeadLastMsg4" as (eh4' deqid4' st4' gen1' CLh eVh4' M') "(deqid4'↦eh4' & deqid4'↪st4' &
    eh4'✓eVh4' & CLh◯ & %LENCLh & M◯hlast & M'_CLh & MAXgen_deqid4' & (%Hgenh4' & %Hgen1' & %HstCL) & Hst4')".
  have EQ : eh4' = eh2.
  { rewrite last_lookup' -omo_write_op_length Eqgenh4 in Hgenh4'.
    by inversion Hgenh4'. } subst eh4'.
  iDestruct (OmoCW_agree_2 with "deqid4↦eh4 deqid4'↦eh4'") as %[_ <-].
  iDestruct (OmoSnap_agree with "deqid4↪st4 deqid4'↪st4'") as %<-.
  iDestruct (OmoEinfo_agree with "eh2✓eVh2 eh4'✓eVh4'") as %<-.
  iClear "deqid4'↦eh4' deqid4'↪st4' eh4'✓eVh4'".
  rewrite eVh2EV /=. iDestruct (OmoAuth_wf with "M●4") as %[OMO_GOOD4 _].
  rewrite -lookup_omo_wr_event in Hgen1'.
  specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD4 Heidx4 Hgen1') as H%(f_equal gen_of).
  simpl in H. subst gen1'.

  (* Every newer event is Enq v *)
  iAssert ([∗ list] e ∈ drop (gen1 + 1) (omo_write_op omo4),
    ∃ eV z, OmoEinfo γg e eV ∗ ⌜ eV.(omo_event.type) = Enq z ⌝)%I with "[-]" as "#AllEnqs".
  { iClear "Hst4'". iApply big_sepL_forall. iIntros "%k %e %Lookup".
    apply (f_equal ((!!) (length st4 + k)%nat)) in HstCL as HstCL'.
    rewrite lookup_app_r in HstCL'; [|by rewrite !fmap_length; lia].
    rewrite !fmap_length in HstCL'. replace (length st4 + k - length st4) with k in HstCL' by lia.
    rewrite !lookup_drop in HstCL', Lookup. rewrite Lookup in HstCL'. symmetry in HstCL'.
    set nk := length omoh4 + (length st4 + k). clear HninfoL.
    have [ninfo Hninfo] : is_Some (CL4 !! nk).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HstCL'. rewrite !fmap_length in HstCL'. done. }
    rewrite !list_lookup_fmap Hninfo in HstCL'. inversion HstCL'. subst e.
    iDestruct ("AllNodesClose" with "[Ml2● Hgenh4]") as "AllNodes4".
    { repeat iExists _. iFrame "Ml2● RESninfo4 ninfo2✓eVenq2 Fieldl4 Hgenh4". }

    iDestruct (big_sepL_lookup with "AllNodes4") as "Inner"; [exact Hninfo|].
    iDestruct "Inner" as (????) "(_ & #enqid✓eVenq & _ & _ & [%z (_ & %EV & _)])".
    repeat iExists _. iFrame "enqid✓eVenq". iPureIntro. done. }

  (* Since all later events are [Enq], abstract state is monotone increasing *)
  iAssert (∀ g1 g2 st1 st2, ⌜ stlist4 !! g1 = Some st1 → stlist4 !! g2 = Some st2 →
      gen1 ≤ g1 → g1 ≤ g2 → st1 ⊑ st2 ∧ (length st2 = length st1 + (g2 - g1))%nat ⌝)%I
    with "[M●4]" as %LEst.
  { iIntros "%g1 %g2 %qu1 %qu2 %Lookup1 %Lookup2 %LE1 %LE2".
    iInduction LE2 as [|] "IH'" forall (qu2 Lookup2 LE1).
    - rewrite Lookup1 in Lookup2. inversion Lookup2. iPureIntro. split; [done|lia].
    - replace (S m) with (m + 1) in Lookup2; [|lia].
      have [qu2p Hqu2p] : is_Some (stlist4 !! m).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Lookup2. lia. }
      have [e He] : is_Some (omo_write_op omo4 !! (m + 1)).
      { rewrite lookup_lt_is_Some -omo_write_op_length (omo_stlist_length E4 _ stlist4); [|done].
        apply lookup_lt_Some in Lookup2. lia. }
      have [eV HeV] : is_Some (E4 !! e).
      { eapply (lookup_omo_event_valid _ _ _ (wr_event (m + 1))); [done|]. by rewrite lookup_omo_wr_event. }
      have STEP : omo.step e eV qu2p qu2 by eapply omo_write_op_step.
      iAssert (∃ z, ⌜ eV.(omo_event.type) = Enq z ⌝)%I with "[-]" as %[z EV].
      { iDestruct (big_sepL_lookup _ _ (m - gen1) with "AllEnqs") as (eV0 z) "[#e✓eV0 %NEQ]".
        { rewrite lookup_drop. replace (gen1 + 1 + (m - gen1)) with (m + 1); [done|lia]. }
        iDestruct (OmoAuth_OmoEinfo with "M●4 e✓eV0") as %HeV0.
        rewrite HeV in HeV0. inversion HeV0. subst eV0. by iExists z. }
      iDestruct ("IH'" with "[] [] M●4") as %[LEqu1qu2p LENqu2pqu1]; try done.
      inversion STEP; [|by rewrite EV in DEQ|by rewrite EV in EMPDEQ].
      have ? : qu2p ⊑ qu2p ++ [(e, v, eV.(sync), eV.(eview))] by apply prefix_app_r.
      iPureIntro. split; [solve_lat|]. rewrite app_length LENqu2pqu1 /=. lia. }

  iAssert (∀ gen st', ⌜ gen1 ≤ gen → stlist4 !! gen = Some st' →
    st'.*1.*1.*1 ++ drop (gen + 1) (omo_write_op omo4) = drop (length omoh4) (enq_eid <$> CL4) ⌝)%I
    with "[M●4]" as %Hstdropdrop.
  { subst gen. iIntros "%gen %st' %LE %Hgen".
    iInduction LE as [|gen'] "IH'" forall (st' Hgen).
    - subst gen1. rewrite Hst4 in Hgen. inversion Hgen. subst st'. rewrite omo_write_op_length. done.
    - have [st'' Hgen'] : is_Some (stlist4 !! gen').
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgen. lia. }
      iDestruct ("IH'" with "[] M●4") as %IH; [done|].
      replace (S gen') with (gen' + 1) in Hgen by lia.
      have [e He] : is_Some (lookup_omo omo4 (wr_event (gen' + 1))).
      { rewrite lookup_omo_wr_event lookup_lt_is_Some. apply lookup_lt_Some in Hgen.
        rewrite -(omo_stlist_length _ _ _ OMO_GOOD4) in Hgen. rewrite -omo_write_op_length. done. }
      eapply lookup_omo_event_valid in He as HeV; [|done]. destruct HeV as [eV HeV].
      rewrite lookup_omo_wr_event in He.
      eapply omo_write_op_step in Hgen as STEP; try done.
      iDestruct (big_sepL_lookup _ _ (gen' - gen1) with "AllEnqs") as (eV' z) "[e✓eV' %EV]".
      { rewrite lookup_drop. replace (gen1 + 1 + (gen' - gen1)) with (gen' + 1) by lia. done. }
      iDestruct (OmoAuth_OmoEinfo with "M●4 e✓eV'") as %HeV'. rewrite HeV in HeV'. inversion HeV'. subst eV'.
      inversion STEP; [|by rewrite EV in DEQ|by rewrite EV in EMPDEQ].
      iPureIntro. rewrite (drop_S _ e) in IH; [|done]. rewrite -IH. clear. by simplify_list_eq. }

  set tst := (ninfo3.(enq_eid), zl3, eVenq3.(sync), eVenq3.(eview)).
  iAssert (∃ st', ⌜ stlist4 !! gen = Some (tst :: st') ⌝)%I with "[-]" as %[st' Hstgen].
  { have [st Hgen] : is_Some (stlist4 !! gen).
    { rewrite lookup_lt_is_Some. apply lookup_omo_lt_Some in Heidx4, Heidx3, HeidxL.
      rewrite -(omo_stlist_length _ _ _ OMO_GOOD4). lia. }
    have ? : length omoh4 ≠ 0 by destruct omoh4.

    destruct st4.
    - simpl in HstCL.
      have Lookup : (drop (gen1 + 1) (omo_write_op omo4)) !! 0
        = (drop (length (omo_write_op omoh4)) (enq_eid <$> CL4)) !! 0 by rewrite HstCL.
      rewrite !lookup_drop !Nat.add_0_r -omo_write_op_length in Lookup.
      rewrite list_lookup_fmap in Lookup. rewrite HCL4Sgenh2 /= in Lookup.

      have [st' Hst'] : is_Some (stlist4 !! (gen1 + 1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Lookup.
        rewrite -omo_write_op_length in Lookup.
        rewrite -(omo_stlist_length _ _ _ OMO_GOOD4). lia. }

      iDestruct (OmoAuth_OmoEinfo with "M●4 ninfo3✓eVenq3") as %Hninfo3.
      eapply omo_write_op_step in Hst' as STEP; try done.
      inversion STEP; [|by rewrite eVenq3EV in EMPDEQ].
      rewrite app_nil_l in H2. subst st' u uV qu.
      rewrite eVenq3EV in ENQ. inversion ENQ. subst v.
      rewrite -lookup_omo_wr_event in Lookup.
      eapply lookup_omo_inj in OMO_GOOD4 as INJ; [|exact Heidx3|exact Lookup]. subst eidx3.
      have LE1 : gen1 ≤ gen1 + 1 by lia.
      have LE2 : gen1 + 1 ≤ gen by simpl in *; lia.
      specialize (LEst _ _ _ _ Hst' Hgen LE1 LE2) as [LEst' _].
      destruct st. { apply prefix_length in LEst'. simpl in *. lia. }
      have EQ : p = tst.
      { have Lookup' : [tst] !! 0 = Some tst by done.
        eapply prefix_lookup_Some in Lookup'; [|done]. by inversion Lookup'. }
      subst p. by iExists st.
    - iDestruct (big_sepL_lookup _ _ 0 with "Hst4'") as (?? eVenq3')
        "(ninfo3✓eVenq3' & CL@Sgenh4 & (%EQ & _ & %eVenq4nEV & %GT0))"; [done|].
      rewrite Nat.add_0_r -!omo_write_op_length.
      iDestruct (mono_list_idx_agree with "CL@Sgenh2 CL@Sgenh4") as %<-. iClear "CL@Sgenh4".
      iDestruct (OmoEinfo_agree with "ninfo3✓eVenq3 ninfo3✓eVenq3'") as %<-. iClear "ninfo3✓eVenq3'".

      rewrite eVenq3EV in eVenq4nEV. inversion eVenq4nEV. subst z'. clear eVenq4nEV. subst p.

      have LE1 : gen1 ≤ gen1 by lia.
      specialize (LEst _ _ _ _ Hst4 Hgen LE1 LEgen1gen) as [LEst' _].
      destruct st. { apply prefix_length in LEst'. simpl in *. lia. }

      have EQ : p = tst.
      { have Lookup : (tst :: st4) !! 0 = Some tst by done.
        eapply prefix_lookup_Some in Lookup; [|done]. by inversion Lookup. }
      subst p. by iExists st. }

  iAssert (∀ k st, ⌜ stlist4 !! k = Some st ⌝ -∗ ⌜ gen1 ≤ k ⌝ -∗
              [∗ list] gen'↦state ∈ st,
                ∃ ninfo' (z' : Z) (eV' : omo_event qevent),
                OmoEinfo γg ninfo'.(enq_eid) eV' ∗
                ⎡mono_list_idx_own γcl (length (omo_write_op omoh4) + gen') ninfo'⎤ ∗
                ⌜ state = (ninfo'.(enq_eid), z', eV'.(sync), eV'.(eview))
                ∧ ninfo'.(data_val) = #z'
                ∧ eV'.(omo_event.type) = Enq z' ∧ (z' > 0)%Z ⌝)%I with "[-]" as "#Hst4n".
  { iIntros "%k %st %Hst %LE".
    iDestruct ("AllNodesClose" with "[-M●4 CL●4]") as "AllNodes4".
      { repeat iExists _. iFrame "Ml2● RESninfo4 Hgenh4 ninfo2✓eVenq2 Fieldl4". }
    iInduction LE as [|k'] "IH'" forall (st Hst).
    - rewrite Hst4 in Hst. inversion Hst. done.
    - clear st' Hstgen.
      have [st' Hst'] : is_Some (stlist4 !! k').
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. lia. }
      iDestruct ("IH'" $! st' with "[] M●4 CL●4 AllNodes4") as "#IH''"; [done|].
      replace (S k') with (k' + 1) in Hst by lia.
      have [e He] : is_Some (lookup_omo omo4 (wr_event (k' + 1))).
      { rewrite lookup_omo_wr_event lookup_lt_is_Some. apply lookup_lt_Some in Hst.
        rewrite -(omo_stlist_length _ _ _ OMO_GOOD4) in Hst. rewrite -omo_write_op_length. done. }
      eapply lookup_omo_event_valid in He as HeV; [|done]. destruct HeV as [eV HeV].
      eapply omo_write_op_step in Hst as STEP; try done.
      iDestruct (big_sepL_lookup _ _ (k' - gen1) with "AllEnqs") as (eV' z) "[e✓eV' %EV]".
      { rewrite lookup_drop. replace (gen1 + 1 + (k' - gen1)) with (k' + 1) by lia. done. }
      iDestruct (OmoAuth_OmoEinfo with "M●4 e✓eV'") as %HeV'.
      rewrite HeV in HeV'. inversion HeV'. subst eV'.
      inversion STEP; [|by rewrite EV in DEQ|by rewrite EV in EMPDEQ].
      rewrite EV in ENQ. inversion ENQ. subst v.
      rewrite big_sepL_snoc. iFrame "IH''".

      have LE' : gen1 ≤ k' + 1 by lia.
      specialize (Hstdropdrop _ _ LE' Hst).
      apply (f_equal ((!!) (length st'))) in Hstdropdrop.
      rewrite lookup_app_l in Hstdropdrop; last first.
      { subst st. rewrite !fmap_length app_length /=. lia. }
      rewrite -H2 !list_lookup_fmap lookup_app_1_eq lookup_drop /= in Hstdropdrop. symmetry in Hstdropdrop.
      have [ninfo Hlookup] : is_Some (CL4 !! (length omoh4 + length st')).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstdropdrop. by rewrite !fmap_length in Hstdropdrop. }
      rewrite !list_lookup_fmap Hlookup in Hstdropdrop. inversion Hstdropdrop. subst e.

      iDestruct (big_sepL_lookup with "AllNodes4") as "Inner"; [exact Hlookup|].
      iDestruct "Inner" as (????) "(_ & #e✓eVenq & _ & _ & CASE)".
      iDestruct (OmoEinfo_agree with "e✓eV' e✓eVenq") as %<-.
      destruct (length omoh4 + length st') eqn:Heq.
      { destruct omoh4; [done|]. rewrite cons_length in Heq. lia. }
      rewrite -Heq in Hlookup.
      iDestruct "CASE" as "(%z' & %DV & %EV' & _)".
      rewrite EV in EV'. inversion EV'. subst z'.

      iExists ninfo,z,eV.
      rewrite -!omo_write_op_length.
      iDestruct (mono_list_lb_own_get with "CL●4") as "#CL◯4".
      iDestruct (@mono_list_idx_own_get _ _ _ γcl CL4 (length omoh4 + length st')
        with "CL◯4") as "{CL◯4}CL◯4"; [done|].
      iFrame "#". iPureIntro. split_and!; try done. lia. }

  have LeV0'V4 : V0' ⊑ V4 by solve_lat.
  iDestruct (view_at_mono_2 _ V4 with "M◯@V0'") as "#M◯4"; [done|].
  iDestruct (view_at_mono_2 _ V4 with "M◯hlast") as "#M◯hlast'".
  { clear -LeV1'Vh2V2 LeV2V2'' LeV2''Vl2V3 LeV3V3' LeV3'V3''' LeV3'''V4. solve_lat. }
  iDestruct (OmoEview_union_obj with "M◯4 M◯hlast'") as "#M◯4'".

  iDestruct (big_sepL_lookup with "EnqSeen4") as (CLe eVenq3' M'') "(#CLe◯ & %LENCL' & #ninfo3✓eVenq3' &
    #MAXgen_ninfo3 & #M''◯ & #M''_CLe)"; [exact HCL4Sgenh2|].
  simpl. iDestruct (OmoEinfo_agree with "ninfo3✓eVenq3 ninfo3✓eVenq3'") as %<-. iClear "ninfo3✓eVenq3'".
  iDestruct (view_at_mono_2 _ V4 with "M''◯") as "#M'◯V4".
  { clear -Leeinfo3SYNCVl2 LeV2''Vl2V3 LeV3V3' LeV3'V3''' LeV3'''V4. solve_lat. }
  iDestruct (OmoEview_union_obj with "M◯4' M'◯V4") as "#M◯4''".

  iDestruct (eView_Enq_exact_union with "M_CL0 M'_CLh CL◯0 CLh◯")
    as (CL0h) "(#MM'_CL0h & #CL0h◯ & %LENCL0h)".
  iDestruct (eView_Enq_exact_union with "MM'_CL0h M''_CLe CL0h◯ CLe◯")
    as (CL4') "(#M'''_CL4' & #CL4'◯ & %LENCL4')".
  rewrite LENCL0h in LENCL4'.

  iAssert (⌜ (length CL0 - length CLh = gen3 - gen1)%nat ⌝)%I with "[-]" as %Hgen3gen1.
  { destruct (le_lt_dec (length CL0) (length CLh)) as [LE|LT].
    - iDestruct (mono_list_auth_lb_valid with "CL●4 CL◯0") as %[_ SubCL0CL4].
      iDestruct (mono_list_auth_lb_valid with "CL●4 CLh◯") as %[_ SubCLhCL4].
      rewrite last_lookup' in HninfoL.
      eapply prefix_lookup_Some in HninfoL as Hlookup; [|exact SubCL0CL4].
      eapply (prefix_lookup_inv CLh) in Hlookup; try done; last first.
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HninfoL. lia. }
      iDestruct "M'_CLh" as "[M'_CLh _]".
      iDestruct (big_sepL_lookup with "M'_CLh") as "%ninfoLM'"; [exact Hlookup|].
      iDestruct (big_sepS_elem_of _ _ ninfoL.(enq_eid) with "MAXgen_deqid4'")
        as "ninfoL≤deqid4"; [done|].
      iDestruct (OmoLe_Le with "M●4 ninfoL≤deqid4") as %LE'; try done.
      subst gen1 gen3. iPureIntro. simpl in LE'. lia.
    - rewrite LENCLh in LT.
      set idx := length CL0 - 1 - length (omo_write_op omoh4).
      apply (f_equal ((!!) idx)) in HstCL.
      rewrite lookup_drop in HstCL. subst idx.
      replace (length (omo_write_op omoh4) + (length CL0 - 1 - length (omo_write_op omoh4)))
        with (length CL0 - 1) in HstCL by lia.
      iDestruct (mono_list_auth_lb_valid with "CL●4 CL◯0") as %[_ SubCL0CL4].
      have Lookup : CL4 !! (length CL0 - 1) = Some ninfoL.
      { rewrite last_lookup' in HninfoL.
        by eapply prefix_lookup_Some in HninfoL. }
      rewrite !list_lookup_fmap Lookup /= lookup_app_r in HstCL;
        [|by rewrite !fmap_length omo_write_op_length; lia].
      rewrite !fmap_length lookup_drop -lookup_omo_wr_event in HstCL.
      eapply lookup_omo_inj in HstCL as INJ; [|exact OMO_GOOD4|exact HeidxL].
      subst eidxL gen3 gen1. simpl. iPureIntro. rewrite LENCLh omo_write_op_length. lia. }

  iAssert (⌜ (length CLe - length CLh = gen2 - gen1)%nat ⌝)%I with "[-]" as %Hgen2gen1.
  { destruct (le_lt_dec (length CLe) (length CLh)) as [LE|LT].
    - iDestruct "M''_CLe" as "[M''_CLe _]".
      iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@Sgenh2") as %Hlookup.
      iDestruct (mono_list_auth_lb_valid with "CL●4 CLh◯") as %[_ SubCLhCL4].

      iDestruct "M'_CLh" as "[M'_CLh _]".
      iDestruct (big_sepL_lookup with "M'_CLh") as "%enqid3M'".
      { apply (prefix_lookup_inv CLh) in Hlookup; try done.
        rewrite lookup_lt_is_Some. rewrite LENCL' in LE. lia. }
      iDestruct (big_sepS_elem_of _ _ ninfo3.(enq_eid) with "MAXgen_deqid4'")
        as "ninfo3≤deqid4"; [done|].
      iDestruct (OmoLe_Le with "M●4 ninfo3≤deqid4") as %LE'; try done.
      subst gen1 gen2. iPureIntro. simpl in LE'. lia.
    - rewrite LENCLh LENCL' omo_write_op_length in LT.
      destruct st4; [|simpl in LT; lia].

      simpl in HstCL.
      iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@Sgenh2") as %Hlookup.
      apply (f_equal ((!!) 0)) in HstCL.
      rewrite !lookup_drop !Nat.add_0_r -omo_write_op_length in HstCL.
      rewrite list_lookup_fmap in HstCL.
      rewrite Hlookup -lookup_omo_wr_event in HstCL.
      eapply lookup_omo_inj in Heidx3; try done.
      subst eidx3 gen1 gen2.
      rewrite LENCL' LENCLh. iPureIntro. rewrite omo_write_op_length /=. lia. }

  iAssert (⌜ (length CL4' = length omoh4 + length (tst :: st'))%nat ⌝)%I with "[-]" as %HCL4'LEN.
  { rewrite -omo_write_op_length in LENCLh. rewrite LENCLh in LENCL4'. rewrite LENCL4'.
    have LE1 : gen1 ≤ gen_of eidx4 by done.
    have LE2 : gen_of eidx4 ≤ gen by done.
    specialize (LEst _ _ _ _ Hst4 Hstgen LE1 LE2) as [_ EQlenst]. rewrite EQlenst LENCL'.
    replace ((length CL0 `max` (length omoh4 + length st4)) `max` (length omoh4 + 1))
      with ((length omoh4 + length st4) `max` ((length CL0) `max` (length omoh4 + 1))) by lia.
    have MAXeq : ∀ (a b : nat), a `max` b = a + (b - a) by clear; intros; lia.
    rewrite (MAXeq (length omoh4 + length st4)). iPureIntro. lia. }

  set deqId := length E4.
  set Mdeq := {[deqId; ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M'' ∪ M' ∪ M.
  set egV' := mkOmoEvent (Deq zl3) V4 Mdeq.
  set E4' := E4 ++ [egV'].
  set omo4' := omo_insert_w omo4 (gen + 1) deqId [].
  have SubE4E4' : E4 ⊑ E4' by apply prefix_app_r.

  iAssert (⌜ OmoUBgen omo4 ({[ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M'') gen ⌝)%I
    with "[-]" as %MAXgenp1.
  { iDestruct (OmoUB_into_gen with "M●4 MAXgen_ninfo3") as %MAXgen; [done|].
    apply (OmoUBgen_mono _ _ (gen_of eidx3) gen) in MAXgen; [|lia]. done. }

  iAssert (⌜ OmoUBgen omo4 M' gen ⌝)%I with "[-]" as %MAXgenp2.
  { iDestruct (OmoUB_into_gen with "M●4 MAXgen_deqid4'") as %MAXgen; [done|].
    apply (OmoUBgen_mono _ _ (gen_of (wr_event (gen_of eidx4))) gen)
      in MAXgen; [|simpl;lia]. done. }

  iAssert (⌜ OmoUBgen omo4 M gen ⌝)%I with "[-]" as %MAXgenp3.
  { have [e He] : is_Some (omo_write_op omo4 !! gen).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstgen as LT.
      by rewrite -omo_write_op_length (omo_stlist_length _ _ _ OMO_GOOD4). }
    rewrite -lookup_omo_wr_event in He.
    eapply lookup_omo_event_valid in He as HeV; [|done]. destruct HeV as [eV HeV].

    iIntros "%e' %e'M". iDestruct (OmoAuth_wf with "M●4") as %[OMO_GOOD _].
    iDestruct (OmoAuth_OmoEview with "M●4 M◯") as %MIncl.
    apply MIncl in e'M as HeV'. eapply lookup_omo_surjective in HeV' as Heidx'; [|done]. destruct Heidx' as [eidx' Heidx'].
    destruct HeV' as [eV' HeV']. iDestruct (big_sepL_lookup with "AllEvents4") as "e'Info"; [exact HeV'|].

    iAssert (⌜ (∀ z, eV'.(omo_event.type) ≠ Enq z) → gen_of eidx' ≤ gen ⌝)%I with "[-]" as %condLE.
    { iIntros "%NEnq".
      iAssert (∃ e'' eh' eh'', OmoHb γg γh e' eh' ∗ OmoEq γg e' e'' ∗ OmoEq γh eh' eh'' ∗
        OmoCW γg γh e'' eh'' ∗ CWMonoValid γm e'')%I
        with "[-]" as (???) "(#e'⊒eh' & #e'=e'' & #eh'=eh'' & #e''↦eh'' & #MONO✓e'')".
      { destruct (eV'.(omo_event.type)); try done. by specialize (NEnq v). }
      iDestruct (OmoHb_HbIncluded with "e'⊒eh' M⊢Mh'") as %eh'Mh'; [done|].
      iDestruct (big_sepS_elem_of _ _ eh' with "MAXgen_eh4") as "#eh'≤eh4"; [clear -SubMh'Mh2 eh'Mh';set_solver|].
      rewrite -lookup_omo_wr_event in Eqgenh4.
      iDestruct (CWMono_acc with "MONO4 MONO✓e'' MONO✓deqid4 e''↦eh'' deqid4↦eh4 []") as "#e''≤deqid4".
      { by iApply OmoEq_Le_trans; first iApply OmoEq_sym. }
      iDestruct (OmoEq_Le_trans with "e'=e'' e''≤deqid4") as "e'≤deqid4".
      iDestruct (OmoLe_Le with "M●4 e'≤deqid4") as %LE; try done. iPureIntro. simpl in LE. lia. }

    iExists eidx'. iSplit; [done|].
    destruct (eV'.(omo_event.type)) eqn:HeV'EV; try (iPureIntro; by apply condLE).
    iDestruct "M_CL0" as "[M_CL0 M_CL0']".
    iDestruct (big_sepS_elem_of with "M_CL0'") as (eV'') "[e'✓eV'' HeV'']"; [exact e'M|].
    iDestruct (OmoAuth_OmoEinfo with "M●4 e'✓eV''") as %HeV''.
    rewrite HeV' in HeV''. inversion HeV''. subst eV''. clear HeV''.
    rewrite HeV'EV. iDestruct "HeV''" as %e'CL0.
    rewrite elem_of_list_lookup in e'CL0. destruct e'CL0 as [idx He'].
    rewrite !list_lookup_fmap in He'.
    destruct (CL0 !! idx) eqn:Hidx; [|done]. rename n into ninfo.
    inversion He'. subst e'.
    iDestruct (mono_list_auth_lb_valid with "CL●4 CL◯0") as %[_ SubCL0CL4].
    rewrite last_lookup' in HninfoL.
    eapply prefix_lookup_Some in Hidx as Hidx', HninfoL; try exact SubCL0CL4.
    iDestruct (gen_le_enq_enq _ _ _ _ _ _ _ _ eidx' eidxL idx (length CL0 - 1)%nat
      with "AllPrevLinks4 M●4 CL●4") as %?; try done;
      [apply lookup_lt_Some in Hidx; lia|iPureIntro; lia]. }

  eapply OmoUBgen_union in MAXgenp2 as MAXgenp2'; [|exact MAXgenp1].
  eapply OmoUBgen_union in MAXgenp2' as MAXgen; [|exact MAXgenp3].

  iAssert (∀ len, ∃ stlist4', ⌜ interp_omo E4' ((deqId, []) :: take len (drop (gen + 1) omo4)) (tst :: st') stlist4'
    ∧ stlist4' !! 0 = Some st' ⌝)%I with "[M●4]" as %Hgengood.
  { iIntros "%len". iInduction len as [|] "IH'".
    - iPureIntro. exists ([] ++ [st']). split; [|done]. rewrite -(app_nil_l [(deqId, [])]).
      apply (interp_omo_snoc E4' _ _ egV' _ _
        ((ninfo3.(enq_eid), zl3, eVenq3.(sync), eVenq3.(eview)) :: st')).
      split_and!; try done.
      + subst E4' deqId. by rewrite lookup_app_1_eq.
      + constructor.
      + subst deqId egV' Mdeq. constructor; try done; simpl; [lia| |set_solver-].
        clear -Leeinfo3SYNCVl2 LeV2''Vl2V3 LeV3V3' LeV3'V3''' LeV3'''V4. solve_lat.
    - iDestruct ("IH'" with "M●4") as %[stlist4' [IH IHst']].
      destruct (le_lt_dec (length (drop (gen + 1) omo4)) len) as [LE|LT].
      { rewrite take_ge in IH; [|done]. iExists stlist4'. iPureIntro. rewrite take_ge; [|lia]. done. }
      have [ees Hlast] : is_Some ((drop (gen + 1) omo4) !! len) by rewrite lookup_lt_is_Some.
      destruct ees as [e es]. rewrite (take_S_r _ _ (e, es)); [|done]. rewrite lookup_drop in Hlast.
      specialize (omo_gen_info _ _ _ _ _ _ OMO_GOOD4 Hlast) as
        (eV & eeVs & st & EID_MATCH & EEVS_VALID & E4e & Lookup_stlist4 & Interp & ES).

      have [stp Hstp] : is_Some (stlist4 !! (gen + len)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Lookup_stlist4. lia. }
      have STEP : omo.step e eV stp st.
      { eapply omo_write_op_step; try done; replace (gen + len + 1) with (gen + 1 + len) by lia; try done.
        rewrite list_lookup_omo_destruct in Hlast. by destruct Hlast as [? _]. }

      inversion STEP.
      + apply interp_omo_length in IH as IHlen.
        have [stl Hstl] : is_Some (last stlist4') by rewrite last_is_Some; destruct stlist4'.
        destruct es as [|e' es']; last first.
        { (* es ≠ []: contradiction *)
          have LE2 : gen ≤ gen + 1 + len by lia.
          rewrite Forall_lookup in ES.
          have Lookup : (e' :: es') !! 0 = Some e' by done.
          specialize (ES _ _ Lookup) as [eV' (E5e' & STEP' & _)].
          inversion STEP'.
          - exfalso. apply (f_equal length) in H6. rewrite app_length /= in H6. lia.
          - exfalso. apply (f_equal length) in H6. rewrite cons_length /= in H6. lia.
          - exfalso. subst. apply (f_equal length) in H5. rewrite app_length /= in H5. lia. }

        iPureIntro. exists (stlist4' ++ [stl ++ [(e, v, eV.(sync), eV.(eview))]]).
        replace ((deqId, []) :: take len (drop (gen + 1) omo4) ++ [(e, [])])
          with (((deqId, []) :: take len (drop (gen + 1) omo4)) ++ [(e, [])]); last first.
        { clear. by simplify_list_eq. }
        split; last first. { rewrite lookup_app_l; [done|]. destruct stlist4'; try done. simpl. lia. }

        eapply (interp_omo_snoc _ _ _ eV _ _ stl). split_and!; try done.
        * subst E4'. rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in E4e.
        * by rewrite last_cons Hstl.
        * by apply queue_step_Enq.
      + iDestruct (big_sepL_lookup _ _ (gen + len - gen1) with "AllEnqs") as (eV' z) "[#e✓eV' %EV]".
        { rewrite lookup_drop. replace (gen1 + 1 + (gen + len - gen1)) with (gen + 1 + len) by lia.
          rewrite list_lookup_omo_destruct in Hlast. by destruct Hlast as [? _]. }
        iDestruct (OmoAuth_OmoEinfo with "M●4 e✓eV'") as %HeV'.
        rewrite /= E4e in HeV'. inversion HeV'. subst eV'. by rewrite DEQ in EV.
      + subst. have LE2 : gen ≤ gen + len by lia.
        specialize (LEst _ _ _ _ Hstgen Hstp LEgen1gen LE2) as [LEst' _].
        apply prefix_length in LEst'. simpl in LEst'. lia. }

  specialize (Hgengood (length (drop (gen + 1) omo4))) as [stlist4' [Hstlist4' Hhdstlist4']].
  rewrite take_ge in Hstlist4'; [|done].

  iMod "AU" as (????) "[>M●4' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●4 M●4'") as %(<- & <- & <- & <-).
  iCombine "M●4 M●4'" as "M●4".
  iDestruct (OmoSnapStates_get with "M●4") as "#STLIST4◯".
  iMod (OmoAuth_insert with "M●4 M◯4'' WCOMMIT []") as (γs4') "(M●4 & #M◯4''' & #deqId↦ehn4 & #deqId✓egV' & WCOMMIT)".
  { iPureIntro. split_and!; try done; subst egV' Mdeq deqId; simpl; try done; [set_solver-|].
    replace (M ∪ M' ∪ ({[ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M''))
      with (M ∪ ({[ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M'' ∪ M')) by set_solver-. done. }
  iMod (OmoHb_new_1 with "M●4 deqId✓egV' ehn4✓eVhn4") as "[M●4 #deqId⊒ehn4]";
    [rewrite eVhn4SYNC;solve_lat|].
  iDestruct (OmoHbToken_finish with "M●4") as "[M●4 M●4']".

  iDestruct (OmoLt_get _ _ _ _ _ _ eidx4 (wr_event (gen + 1)) with "M●4") as "#deqid4<deqId".
  { have Lookup : lookup_omo (take (gen1 + 1) omo4) eidx4 = Some deqid4 by rewrite lookup_omo_take; [done|lia].
    apply (omo_prefix_lookup_Some _ omo4') in Lookup; [done|].
    apply omo_insert_w_prefix; [apply omo_prefix_take|].
    rewrite take_length Nat.min_l; [lia|].
    apply lookup_omo_lt_Some in Heidx4. subst gen1. lia. }
  { have EQ : length (take (gen + 1) (omo_write_op omo4)) = gen + 1.
    { rewrite take_length -omo_write_op_length.
      apply lookup_lt_Some in Hstgen. rewrite -(omo_stlist_length _ _ _ OMO_GOOD4) in Hstgen. lia. }
    rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r; [|lia].
    rewrite EQ. replace (gen + 1 - (gen + 1)) with 0 by lia. done. } { simpl. lia. }
  iDestruct (OmoLe_get_from_Lt with "deqid4<deqId") as "deqid4≤deqId".
  iMod (@CWMono_insert_last loc_event _ _ _ _ (wr_event (length omoh4 - 1)%nat) _ _ _ _ _ _ omoh4
    with "MONO4 [Mh●4] MONO✓deqid4 deqid4↦eh4 deqId↦ehn4 deqid4≤deqId")
    as "(MONO4 & #MONO✓deqId & Mh●4)"; [|done|subst omoh4';iFrame|..].
  { rewrite lookup_omo_wr_event -Hgenh4' last_lookup -omo_write_op_length.
    replace (Init.Nat.pred (length omoh4)) with (length omoh4 - 1)%nat by lia. done. }

  iDestruct ("AllNodesClose" with "[Ml2● Hgenh4]") as "AllNodes4".
  { repeat iExists _. iFrame "Ml2● Hgenh4 RESninfo4 ninfo2✓eVenq2 Fieldl4". }

  have HdeqId : lookup_omo (omo_insert_w omo4 (gen + 1) (length E4) []) (wr_event (gen + 1))
                = Some (length E4).
  { rewrite lookup_omo_wr_event omo_insert_w_write_op.
    have EQ : length (take (gen + 1) (omo_write_op omo4)) = gen + 1.
    { rewrite take_length.
      have ? : gen + 1 ≤ length (omo_write_op omo4); [|lia].
      rewrite -omo_write_op_length. apply lookup_lt_Some in Hstgen.
      rewrite -(omo_stlist_length _ _ _ OMO_GOOD4) in Hstgen. lia. }
    rewrite lookup_app_r; [|lia].
    rewrite EQ. replace (gen + 1 - (gen + 1)) with 0 by lia. done. }

  iDestruct (OmoSnap_get _ _ _ _ _ _ _ (wr_event (gen + 1)) (gen + 1)
    with "M●4") as "#deqId↪st'"; try done.
  { have EQ : length (take (gen + 1) stlist4) = gen + 1.
    { rewrite take_length. apply lookup_lt_Some in Hstgen as LT.
      clear -LT. apply PeanoNat.Nat.min_l.
      have COMP : ∀ (a b : nat), a < b → a + 1 ≤ b by lia. by apply COMP. }
    rewrite lookup_app_r; [|lia]. rewrite EQ.
    replace (gen + 1 - (gen + 1)) with 0 by lia. done. }

  iAssert (@{V4} OmoEview ninfo3.(γ_link) {[0]})%I with "[-]" as "#Ml4n◯".
  { iDestruct (big_sepL_lookup with "AllNodes4") as "H"; [exact HCL4Sgenh2|].
    iDestruct "H" as (????) "(_ & _ & RES & _)".
    iDestruct "RES" as "[_ [H _]]".
    have ? : ninfo3.(base_view) ⊑ V4; [|iFrame "H"].
    clear -Leninfo3Vl2 LeV2''Vl2V3 LeV3V3' LeV3'V3''' LeV3'''V4. solve_lat. }

  iAssert (AllHeadMsg γg γh γs4' γcl γm γrdom aidh (omo_write_op omoh4'))%I with "[-]" as "#AllHeadMsg4'".
  { subst omoh4'. rewrite omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
    - iApply big_sepL_forall. iIntros "%genh %eh %Lookup".
      iDestruct (big_sepL_lookup with "AllHeadMsg4") as "ehInfo"; [exact Lookup|].
      iDestruct "ehInfo" as (??????) "(eh✓eVh & deqid↦eh & MONO✓deqid & ninfo≤deqid & deqid↪st & RES)".
      iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event genh) (wr_event (length omoh4 - 1))
        with "Mh●4") as "#eh≤eh4".
      { rewrite lookup_omo_wr_event omo_append_w_write_op lookup_app_l; [done|].
        by apply lookup_lt_Some in Lookup. }
      { rewrite lookup_omo_wr_event omo_append_w_write_op lookup_app_l; [done|].
        by apply lookup_lt_Some in Eqgenh4. }
      { simpl. apply lookup_lt_Some in Lookup. rewrite -omo_write_op_length in Lookup. lia. }

      iDestruct (CWMono_acc with "MONO4 MONO✓deqid MONO✓deqid4 deqid↦eh deqid4↦eh4
        eh≤eh4") as "#deqid≤deqid4".
      iDestruct (OmoLe_Lt_trans with "deqid≤deqid4 deqid4<deqId") as "deqid<deqId".
      iDestruct (OmoAuth_OmoCW_l' with "M●4 deqid↦eh") as %[eidx Heidx].
      iDestruct (OmoLt_Lt with "M●4 deqid<deqId") as %LT; try done.
      have Heidx' : lookup_omo omo4 eidx = Some deqid.
      { have NEQ : eidx ≠ wr_event (gen + 1) by unfold not; intros; subst; simpl in *; lia.
        have LEgen : gen + 1 ≤ length omo4.
        { apply lookup_lt_Some in Hstgen. rewrite -(omo_stlist_length _ _ _ OMO_GOOD4) in Hstgen. lia. }
        specialize (lookup_omo_before_insert_w _ _ _ _ _ Heidx NEQ LEgen) as [eidx' [Heidx' CASE]].
        rewrite decide_True in CASE; [|done]. by subst eidx'. }
      iDestruct (OmoSnapStates_OmoSnap with "STLIST4◯ deqid↪st") as %Hstlist4; [exact Heidx'|].
      iDestruct (OmoSnap_get _ _ _ _ _ _ _ eidx (gen_of eidx) with "M●4") as "#deqid↪st'"; try done.
      { rewrite lookup_app_l; [by rewrite lookup_take|].
        rewrite take_length. apply lookup_lt_Some in Hstlist4. simpl in *. lia. }
      repeat iExists _. iFrame "eh✓eVh deqid↦eh RES MONO✓deqid ninfo≤deqid deqid↪st'".
    - iAssert (∃ Ml3, OmoAuth γg γs4' (1/2)%Qp (E4 ++ [egV']) omo4' (take (gen + 1) stlist4 ++ stlist4') _ ∗
                      ⎡mono_list_auth_own γcl 1 CL4⎤ ∗ AllNodes γg γcl γrdom CL4 ∗
                      @{V4} OmoEview ninfo3.(γ_link) Ml3 ∗
                      match st' with
                      | [] => emp
                      | _ => ∃ el omol3, OmoSnapOmo ninfo3.(γ_link) ninfo3.(γs_link) omol3 ∗
                          ⌜ omo_write_op omol3 = [0; el] ∧ Ml3 = {[0; el]}
                          ∧ is_Some (CL4 !! (length (omo_write_op omoh4) + 1)%nat) ⌝
                      end)%I with "[M●4 CL●4 AllNodes4]" as (Ml3) "(M●4 & CL●4 & AllNodes4 & #Ml3◯' & Hst')".
      { destruct st'.
        { iExists {[0]}. iFrame "M●4 CL●4 AllNodes4 Ml4n◯". }
        specialize (Hstdropdrop _ _ LEgen1gen Hstgen).
        apply (f_equal ((!!) 1)) in Hstdropdrop.
        rewrite lookup_drop /= in Hstdropdrop. symmetry in Hstdropdrop. clear HninfoL.
        have [ninfo Hninfo] : is_Some (CL4 !! (length omoh4 + 1)).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstdropdrop.
          rewrite !fmap_length in Hstdropdrop. done. }
        iDestruct (big_sepL_lookup with "AllPrevLinks4") as "Info"; [exact Hninfo|].
        replace (length omoh4 + 1) with (S (length omoh4)) by lia.
        iDestruct "Info" as (??) "(CL@Sgenh4' & _ & OMOl'◯ & %LEN)".

        iDestruct (mono_list_idx_agree with "CL@Sgenh2 CL@Sgenh4'") as %<-. iClear "CL@Sgenh4'".
        iDestruct (big_sepL_lookup_acc with "AllNodes4") as "[Inner Close]"; [exact HCL4Sgenh2|].
        iDestruct "Inner" as (????) "(Ml3● & H1 & H2 & #Field & H3)".
        iDestruct (OmoAuth_OmoSnapOmo with "Ml3● OMOl'◯") as %[_ LEwr].
        iPoseProof "Field" as (?) "(_ & _ & [%EQ|CASE2])".
        { apply prefix_length in LEwr. rewrite EQ -omo_write_op_length LEN /= in LEwr. lia. }
        iDestruct "CASE2" as (?????) "((%Hwr & _ & _) & CL@SSgenh4 & _ &
          enqid'✓eVenq' & %LeeVenq'V' & _ & _ & Ml3◯')".

        iDestruct (mono_list_auth_lb_valid with "CL●4 CL4'◯") as %[_ SubCL4'CL4].
        iDestruct (mono_list_auth_idx_lookup with "CL●4 CL@SSgenh4") as %Hlookup'.
        iDestruct "M'''_CL4'" as "[M'''_CL4' _]".
        iDestruct (big_sepL_lookup _ _ (length omoh4 + 1) with "M'''_CL4'") as %INCL.
        { eapply (prefix_lookup_inv CL4') in Hlookup'; try done.
          rewrite lookup_lt_is_Some HCL4'LEN /=. apply lookup_lt_Some in Hlookup'. lia. }
        iDestruct (OmoEinfo_OmoEview_obj with "enqid'✓eVenq' M◯4'''") as %LE; [clear -INCL; set_solver|].
        iDestruct (view_at_mono_2 _ V4 with "Ml3◯'") as "#Ml3◯''"; [solve_lat|].
        iDestruct (OmoSnapOmo_get with "Ml3●") as "#OMOl3◯".
        iDestruct ("Close" with "[-M●4 CL●4]") as "AllNodes4". { repeat iExists _. by iFrame. }
        iExists {[el;0]}. iFrame "M●4 CL●4 AllNodes4 Ml3◯''". iExists el,omol0. iFrame "OMOl3◯".
        iPureIntro. split_and!; try done.
        - set_solver-.
        - rewrite lookup_lt_is_Some -omo_write_op_length. apply lookup_lt_Some in Hlookup'. done. }

      iDestruct (OmoLe_get _ _ _ _ _ _ eidx3 _ ninfo3.(enq_eid) deqId with "M●4") as "#ninfo3≤deqId".
      { have Lookup : lookup_omo (take (gen2 + 1) omo4) eidx3 = Some ninfo3.(enq_eid)
          by subst; rewrite lookup_omo_take; [|lia].
        apply (omo_prefix_lookup_Some _ (omo_insert_w omo4 (gen + 1) (length E4) [])) in Lookup; [done|].
        apply omo_insert_w_prefix; [apply omo_prefix_take|].
        rewrite take_length Nat.min_l; [lia|].
        apply lookup_omo_lt_Some in Heidx3. subst gen2. lia. }
      { done. } { subst gen2. simpl. lia. }
      iExists deqId,eVhn4,ninfo3,Vw4,st',Ml3.
      rewrite -!omo_write_op_length. iFrame "#". iSplit.
      { iPureIntro. rewrite eVhn4EV. split; [done|].
        clear -Leninfo3Vl2 LeV2''Vl2V3 LeV3V3' LeV3'V3''' LeV3'''V4 LeV4Vw4. solve_lat. }
      destruct st'; [done|].
      iDestruct "Hst'" as (el omol3) "[#OMOl3◯ (%Homol3 & %HMl3 & [%ninfo' %Hninfo'])]".
      iDestruct (mono_list_lb_own_get with "CL●4") as "#CL◯4".
      iDestruct (@mono_list_idx_own_get _ _ _ γcl CL4 (length omoh4 + 1) with "CL◯4")
        as "{CL◯4}CL◯4"; [done|].
      repeat iExists _. iFrame "OMOl3◯ CL◯4". iPureIntro. split_and!; [|done]. subst Ml3. set_solver-. }

  iDestruct (OmoUB_from_gen with "M●4") as "#MAXgen_deqId".
  { done. } { eapply (OmoUBgen_insert_w _ _ gen (gen + 1)) in MAXgen; [done|lia]. } { simpl. lia. }
  iAssert (HeadLastMsg γg γh γs4' γcl (omo_write_op omo4') (omo_write_op omoh4') CL4)%I
    with "[]" as "HeadLastMsg4".
  { iExists (length Eh4),deqId,st',(gen + 1),CL4',eVhn4,_. rewrite eVhn4EV /=.
    replace (M ∪ ({[ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M'' ∪ M'))
      with (M ∪ M' ∪ ({[ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M'')) by set_solver-.
    iFrame "M◯4'' MAXgen_deqId M'''_CL4' deqId↦ehn4 ehn4✓eVhn4 CL4'◯ deqId↪st'".
    iSplitR; last iSplitR.
    - iPureIntro. subst omoh4'.
      rewrite HCL4'LEN omo_append_w_write_op app_length cons_length omo_write_op_length /=. lia.
    - iPureIntro. split_and!; try done; subst omoh4'.
      + by rewrite omo_append_w_write_op last_app.
      + specialize (Hstdropdrop _ _ LEgen1gen Hstgen). subst omo4'.
        rewrite omo_append_w_write_op omo_insert_w_write_op app_length -omo_write_op_length /=.
        have EQ : take (gen + 1) (omo_write_op omo4) ++ deqId :: drop (gen + 1) (omo_write_op omo4) =
                  (take (gen + 1) (omo_write_op omo4) ++ [deqId]) ++ drop (gen + 1) (omo_write_op omo4)
        by clear; simplify_list_eq.
        rewrite EQ. clear EQ.
        have EQ : gen + 1 + 1 = length (take (gen + 1) (omo_write_op omo4) ++ [deqId]).
        { rewrite app_length take_length /= Nat.min_l; [done|].
          rewrite -omo_write_op_length. apply lookup_lt_Some in Hstgen.
          rewrite -(omo_stlist_length _ _ _ OMO_GOOD4) in Hstgen. lia. }
        rewrite EQ drop_app_length. clear EQ.
        have EQ : (enq_eid <$> CL4) !! (length omoh4) = Some ninfo3.(enq_eid).
        { apply (f_equal ((!!) 0)) in Hstdropdrop. by rewrite lookup_drop Nat.add_0_r /= in Hstdropdrop. }
        rewrite (drop_S (enq_eid <$> CL4) tst.1.1.1) in Hstdropdrop; [|done].
        clear -Hstdropdrop. simplify_list_eq.
        replace (S (length omoh4)) with (length omoh4 + 1) in Hstdropdrop by lia. done.
    - iDestruct ("Hst4n" $! gen (tst :: st') with "[] []") as "Hst4n'"; try done.
      rewrite (big_sepL_forall _ st'). iIntros "%gen' %state %Hstate".
      iDestruct (big_sepL_lookup _ _ (gen' + 1) with "Hst4n'") as (???) "(H1 & H2 & H3)".
      { replace (gen' + 1) with (S gen') by lia. by rewrite lookup_cons. }
      replace (length (omo_write_op omoh4) + (gen' + 1))
        with (length (omo_write_op omoh4') + gen'); last first.
      { subst omoh4'. rewrite omo_append_w_write_op app_length /=. lia. }
      repeat iExists _. iFrame "#". }

  iAssert (HeadSeenTail γh γt γst (omo_write_op omoh4'))%I with "[-]" as "#HeadSeenTail4'".
  { rewrite Homoh4' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "HeadSeenTail4".
    repeat iExists _. iFrame "ehn4✓eVhn4 omot3'◯". iSplitL; last first.
    { iPureIntro. rewrite eVhn4EV. split_and!; try done. rewrite -omo_write_op_length. lia. }
    simpl. iFrame "⊒et3@V3'". }

  iDestruct (big_sepS_subseteq _ _ M with "MAXgen_deqId") as "MAXdeqId"; [set_solver-|].
  iMod ("Commit" $! zl3 V4 (Deq zl3) γs4' (E4 ++ [egV']) _ _ Mdeq with "[M●4' WCOMMIT]") as "HΦ".
  { rewrite (@decide_False _ (zl3 = (-1)%Z)); [|lia]. rewrite (@decide_False _ (zl3 = 0%Z)); [|lia].
    iFrame "⊒V4 M●4' WCOMMIT MAXdeqId". iSplit.
    - iDestruct (view_at_mono_2 _ V4 with "QueueLocal@V0'") as "QueueLocal@V4"; [solve_lat|].
      iDestruct "QueueLocal@V4" as (???????????????) "(QInfo' & _ & IRD@V4 & _ & Mh◯@V4 & Mt◯@V4 & _ & ⊒Vi@V4 & _)".
      iEval (rewrite view_at_objective_iff) in "QInfo'".
      iDestruct (QueueBaseInfo_agree with "QInfo QInfo'") as %EQ.
      destruct EQ as (<- & <- & <- & <- & <- & <- & _ & <- & <- & <- & <- & <- & <-).

      repeat iExists _.
      iDestruct (eView_Enq_exact_insert_nonenq with "M'''_CL4' deqId✓egV'")
        as "#M'''_CL4''"; try by subst egV'.
      have EQ : Mdeq = {[length E4]} ∪ (M ∪ M' ∪ ({[ninfo3.(enq_eid)]} ∪ eVenq3.(eview) ∪ M'')) by set_solver-.
      rewrite -!EQ. iFrame "QInfo QInv M◯4''' M'''_CL4'' IRD@V4 ⊒Vi@V4 CL4'◯ Mh◯@V4 Mt◯@V4". iPureIntro.
      destruct CL4'; [|done]. rewrite cons_length /= in HCL4'LEN. lia.
    - iPureIntro. split_and!; try done; [solve_lat|set_solver-|lia|]. by eexists. }

  (* Get information to access data field of `ninfo3` *)
  iAssert (⌜ ninfo3.(data_val) = #zl3 ⌝)%I with "[-]" as "%DVninfo3".
  { iDestruct (big_sepL_lookup_acc with "AllNodes4") as "[H AllNodes4]"; [exact HCL4Sgenh2|].
    iDestruct "H" as (????) "(H1 & H2 & #RES & H3 & %H)".
    iDestruct (OmoEinfo_agree with "ninfo3✓eVenq3 H2") as %<-. iClear "H2".
    destruct H as (? & DV & eVenq3EV' & _).
    rewrite eVenq3EV in eVenq3EV'. inversion eVenq3EV'. subst x. clear eVenq3EV'.
    iPureIntro. done. }

  iDestruct (OmoSnapOmo_get with "Mh●4") as "#OMOh4'◯".
  iMod ("Hclose" with "[-HΦ G ninfo2←rcu q₂↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●4 Mh●4 Mt●4 CL●4 AllNodes4 MONO4 B↦". subst omoh4'.
    iFrame "AllPrevLinks4 AllHeadMsg4' HeadLastMsg4 AllTailMsg4 EnqSeen4 HeadSeenTail4' NPB4 BRh4 BRt4".
    iSplitL; [|iPureIntro; done].
    iNext. iApply big_sepL_snoc. iFrame "AllEvents4". repeat iExists _.
    iFrame "deqId⊒ehn4 deqId↦ehn4 MONO✓deqId".
    by iSplit; [iApply OmoEq_get_from_Einfo|iApply (@OmoEq_get_from_Einfo loc_event)]. }

  (* Retire the node originally pointed by the head *)
  iMod (rcu.(RcuPointedBy_detach) with "ninfo2←rcu") as "Perm".
  iModIntro. wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read. wp_let.
  rewrite (_: LitInt 2 = LitInt (Z.of_nat 2)); [|done].
  wp_apply (rcu.(rcu_domain_retire_spec) with "IRD BIninfo2 [$Perm]"); [done|].
  iIntros "_". wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat).

  (* Inv access 5: protect the node and non-atomically read the data *)
  iInv "QInv" as (E5) "H" "Hclose".
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?? γs5 ??????????? Eh5 Et5 omo5) "(%omoh5 & %omot5 & %stlist5 & %moh5 & %mot5 & %CL5 & %Mono5 &
    QInfo' & M●5 & Mh●5 & Mt●5 & CL●5 & B↦ & BRh5 & BRt5 & AllNodes5 & NPB5 & #AllPrevLinks5 & #AllHeadMsg5 & #HeadLastMsg5 &
    #AllTailMsg5 & MONO5 & #EnqSeen5 & #AllEvents5 & #HeadSeenTail5 & [%NDCL5 %NEQaidhaidt5])".
  base_agree with "QInfo QInfo'". iClear "QInfo'".

  iAssert (@{ninfo3.(base_view)} NodeResource γcl γrdom ninfo3)%I with "[-]" as "#RESninfo3".
  { iDestruct (mono_list_auth_idx_lookup with "CL●5 CL@Sgenh2") as %HCL5Sgenh2.
    iDestruct (big_sepL_lookup with "AllNodes5") as "H"; [exact HCL5Sgenh2|].
    iDestruct "H" as (????) "(_ & _ & RES & _)". iFrame "RES". }

  iEval (rewrite -omo_write_op_length) in "γh@last4↦rcu".
  iDestruct "RESninfo3" as "[BIninfo3@ninfo3 [_ ⊒ro@ninfo3]]".
  iDestruct (view_at_mono_2 _ V3 with "BIninfo3@ninfo3") as "BIninfo3@V3"; [solve_lat|].
  iDestruct (view_at_mono_2 _ V3 with "⊒ro@ninfo3") as "⊒ro@V3"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V3 BIninfo3@V3") as "BIninfo3".
  iDestruct (view_at_elim with "⊒V3 ⊒ro@V3") as "⊒ro".
  iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγh γh@last4↦rcu BIninfo3") as "H"; [solve_ndisj|..].
  { destruct (rlV !! aidh) as [k|] eqn:HrlV; [|done].
    have ? : k ≤ length omoh4; [|done]. inversion HrlVaidhgenh2; lia. }
  iDestruct "H" as "[G #GBIninfo3]".

  iMod (rcu.(Guard_acc) with "GBIninfo3 G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V4') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V4") as (V4'') "(#⊒V4'' & %LeV4V4'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>#IDX & >%EQaid & _ & >omo↦ & >ro↦)".
  iEval (rewrite view_at_objective_iff) in "IDX".
  iDestruct (CL_idx_agree with "CL●5 CL@Sgenh2 IDX") as %<-; [done..|].
  iDestruct (mono_list_idx_agree with "CL@Sgenh2 IDX") as %<-. iClear "IDX". clear EQaid.

  wp_apply (ROSeen_read_non_atomic with "[$ro↦ $⊒ro $⊒V4'']"); [solve_ndisj|].
  iIntros (V5) "([_ %LeV4''V5] & #⊒V5 & ro↦)".

  iMod ("RESreturn" with "[omo↦ ro↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omo↦ ro↦] ⊒V5").
    repeat iExists _. iFrame "omo↦ ro↦ HistInv CL@Sgenh2". done. }
  iModIntro.

  (* Close the invariant *)
  iMod ("Hclose" with "[M●5 Mh●5 Mt●5 CL●5 BRh5 BRt5 AllNodes5 NPB5 MONO5 B↦]") as "_".
  { repeat iExists _. iFrame "QInfo M●5 Mh●5 Mt●5 CL●5".
    iFrame "B↦ BRh5 BRt5 AllNodes5 NPB5 MONO5 AllPrevLinks5 AllHeadMsg5 HeadLastMsg5 AllTailMsg5".
    iFrame "EnqSeen5 AllEvents5 HeadSeenTail5". done. }

  iModIntro. rewrite DVninfo3. iApply ("HΦ" with "G").
Qed.

Lemma dequeue_spec :
  @dequeue_spec' _ N rcuN _ _ (dequeue rcu) QueueLocal QueueInv rcu.
Proof using All.
  intros γrdom g q tid γg M V0. iIntros "#⊒V0 #QueueLocal G" (Φ) "AU".
  iAssert (∃ lrdom, rcu.(RcuDomain) γrdom lrdom)%I with "[-]" as (?) "#IRD".
  { iDestruct "QueueLocal" as (???????????????) "(QInfo & QInv & IRD & _)".
    iExists _. iFrame "IRD". }
  wp_lam. wp_apply (rcu.(guard_activate_spec) with "IRD [$G]").
  iIntros (γrg rlV) "G". wp_seq. iLöb as "IH". wp_lam.

  awp_apply (try_deq_spec with "⊒V0 QueueLocal G"); [eauto..|].
  iApply (aacc_aupd with "AU"); [done|].
  iIntros (γs E omo stlist) "QInv".
  iAaccIntro with "QInv"; [eauto with iFrame|].
  iIntros (z V1 deq γs' E' omo' stlist' M1) "(⊒V1 & QInv & ⊒M1@V1 & CASE) !>".

  destruct (decide (z = (-1)%Z)) as [->|NEQ].
  - iLeft. iDestruct "CASE" as %(-> & -> & -> & -> & ->). iFrame. iIntros "AU !> G". wp_pures.
    rewrite bool_decide_false; [|lia]. iApply ("IH" with "AU G").
  - iRight. iDestruct "CASE" as "((%HE' & %LeV0V1 & %SubM0M1) & MAX & CASE)".
    iExists z,V1,deq,γs',omo',stlist',M1. subst E'.
    iAssert (⌜ (0 ≤ z)%Z ⌝)%I with "[-]" as %LE.
    { destruct (decide (z = 0%Z)) as [->|NEz0]; [iPureIntro; lia|].
      iDestruct "CASE" as "[[%GZ _] _]". iPureIntro. lia. }
    iFrame. iSplit; [done|]. iIntros "HΦ !> G". wp_pures. rewrite bool_decide_true; [|lia].
    wp_let. wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]"). iIntros "G".
    wp_pures. iApply ("HΦ" with "G").
Qed.

End msqueue.

Definition msqueue_impl_rcu {N rcuN} `{!noprolG Σ, !atomicG Σ, !msqueueG Σ}
  {rcu : rcu_traversal_spec Σ rcuN} (DISJ1 : N ## rcuN) (DISJ2 : N ## histN) (DISJ3 : rcuN ## histN)
  : queue_spec Σ N rcuN rcu := {|
    spec_rcu.QueueInv_Linearizable := QueueInv_Linearizable_instance;
    spec_rcu.QueueInv_OmoAuth_acc := QueueInv_OmoAuth_acc_instance;
    spec_rcu.QueueLocal_OmoEview := QueueLocal_OmoEview_instance N rcuN rcu;
    spec_rcu.QueueLocal_Persistent := QueueLocal_persistent N rcuN rcu;
    spec_rcu.new_queue_spec := new_queue_spec N rcuN DISJ1 DISJ2 DISJ3 rcu;
    spec_rcu.try_enq_spec := try_enq_spec N rcuN DISJ1 DISJ2 DISJ3 rcu;
    spec_rcu.enqueue_spec := enqueue_spec N rcuN DISJ1 DISJ2 DISJ3 rcu;
    spec_rcu.try_deq_spec := try_deq_spec N rcuN DISJ1 DISJ2 DISJ3 rcu;
    spec_rcu.dequeue_spec := dequeue_spec N rcuN DISJ1 DISJ2 DISJ3 rcu;
  |}.
