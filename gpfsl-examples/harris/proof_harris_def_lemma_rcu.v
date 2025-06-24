From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.logic Require Import logatom atomics invariants readonly_ptsto.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.harris Require Import code_harris_operations_rcu spec_harris_rcu.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.
From gpfsl.examples.smr Require Import rcu.traversal_spec.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Record node_info_type :=
  mkNodeInfo {
    node_aid : aid;
    node_γw  : gname; (* γw  : ghost name for mono_list that tracks list of write events *)
    node_γwm : gname; (* γwm : ghost name for gmap for write event's id → gname that identifies pointed node *)
    node_γs  : gname; (* γs  : `γs` of OmoAuth of append_only_loc for this node *)
    node_γp  : gname; (* γp  : ghost name for read-only points-to for `.key` field *)
    node_γrd : gname; (* γrd : ghost name for read-only points-to for `.rcu_dom` field *)
    node_key : Z;
    node_loc : loc;
    base_view : view;
    gen_no : nat
  }.
Global Instance node_info_type_inhabited : Inhabited node_info_type :=
  populate (mkNodeInfo inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant inhabitant).
Global Instance node_info_type_dec_eq : EqDecision node_info_type.
Proof. solve_decision. Qed.
Global Instance node_info_type_countable : Countable node_info_type.
Proof.
  apply (inj_countable'
    (λ o, encode (o.(node_aid), o.(node_γw), o.(node_γwm), o.(node_γs), o.(node_γp), o.(node_γrd),
                  o.(node_key), o.(node_loc), o.(base_view), o.(gen_no)))
    (λ x,
        match decode x with
        | Some x =>
          mkNodeInfo x.1.1.1.1.1.1.1.1.1 x.1.1.1.1.1.1.1.1.2 x.1.1.1.1.1.1.1.2 x.1.1.1.1.1.1.2
            x.1.1.1.1.1.2 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2
        | None => inhabitant
        end)).
  intros x. rewrite decode_encode. simpl. destruct x. done.
Qed.

Class harrisG Σ := HarrisG {
  (* Should be global since proofs are in other files. Default (export) was not enough. *)
  #[global] harris_omoGeneralG :: omoGeneralG Σ;
  #[global] harris_omoG :: omoSpecificG Σ harris_event per_key_state;
  #[global] harris_aolG :: appendOnlyLocG Σ;
  #[global] harris_reachability_baseG :: reachability_baseG Σ;
  #[global] harris_reachabilityG :: reachabilityG Σ;
  #[global] harris_gnameG :: ghost_mapG Σ Z (gname * gname * gname * gname);
  #[global] harris_GLG :: mono_listG (gname * per_key_state) Σ;
  #[global] harris_linksG :: mono_listG linkT Σ;
  #[global] harris_latest_pathG :: ghost_mapG Σ gname nat;
  #[global] harris_writesG :: mono_listG event_id Σ;
  #[global] harris_agreeG :: mono_listG (gname * gname * gname * gname * gname * Z * Z * gname * loc) Σ;
  #[global] harris_roptsG :: ro_ptstoG Σ;
  #[global] harris_γag :: ghost_mapG Σ aid gname;
  #[global] harris_γni :: ghost_mapG Σ gname node_info_type;
  #[global] harris_γwm :: ghost_mapG Σ event_id gname
}.

Definition harrisΣ : gFunctors := #[
  omoGeneralΣ;
  omoSpecificΣ harris_event per_key_state;
  appendOnlyLocΣ;
  reachability_baseΣ;
  reachabilityΣ;
  ghost_mapΣ Z (gname * gname * gname * gname);
  mono_listΣ (gname * per_key_state);
  mono_listΣ linkT;
  ghost_mapΣ gname nat;
  mono_listΣ event_id;
  mono_listΣ (gname * gname * gname * gname * gname * Z * Z * gname * loc);
  ro_ptstoΣ;
  ghost_mapΣ aid gname;
  ghost_mapΣ gname node_info_type;
  ghost_mapΣ event_id gname
].

Global Instance subG_harrisΣ {Σ} : subG harrisΣ Σ → harrisG Σ.
Proof. solve_inG. Qed.

Section Harris_def_lemma.
Context `{!noprolG Σ, !atomicG Σ, !harrisG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γko γag γni γrdom : gname) (lb ub keyv : Z) (l node : loc)
  (nodes : gset gname) (NI : gmap gname node_info_type) (ninfo : node_info_type) (lrdom : loc)
  (Mag : gmap aid gname) (Mwr : gmap event_id gname) (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname * gname * gname)) (LP : list gname) (LPN : gset gname)
  (E : history harris_event) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state))
  (OL : list ((Z * (gname * gname * (history harris_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname).

Hypothesis (N rcuN : namespace).
Hypothesis (DISJ_N_rcuN : N ## rcuN).
Hypothesis (DISJ_N_histN : N ## histN).
Hypothesis (DISJ_rcuN_histN : rcuN ## histN).
Hypothesis (rcu : rcu_traversal_spec Σ rcuN).

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Definition harrisN (N : namespace) := N .@ "harris".

Definition NodeInfo γr γni γag γn ninfo : vProp :=
  ⎡γn ↪[γni]□ ninfo⎤ ∗ ⎡ninfo.(node_aid) ↪[γag]□ γn⎤ ∗ NodeTracked γr γn ninfo.(node_loc).

(* Unlink condition: this node is not the head node *)
Definition unlinked_cond γr γni γag (l : loc) (a : aid) : vProp :=
  ∃ γh γn ninfo,
    InitNode γr γh ∗ NodeInfo γr γni γag γn ninfo ∗
    ⌜ ninfo.(node_aid) = a ∧ γn ≠ γh ⌝.

(* Protected resource by RCU *)
Definition protected_res γr γni γag lrdom (l : loc) (a : aid) : vProp :=
  ∃ γn ninfo,
    NodeInfo γr γni γag γn ninfo ∗ ⌜ ninfo.(node_aid) = a ⌝ ∗
    (* Needed to transform append_only_loc into na points-to resource *)
    ⎡ hist_inv ⎤ ∗

    (* `.next` field *)
    append_only_loc l γn ∅ cas_only ∗

    (* `.key` field *)
    (l >> 1) ro↦{ninfo.(node_γp)} #ninfo.(node_key) ∗

    (* `.rcu_dom` field that stores rcu location *)
    (l >> 2) ro↦{ninfo.(node_γrd)} #lrdom.

Definition linked_obs γr γni γag (a : aid) (n : nat) : vProp :=
  ∃ γn ninfo e,
    NodeInfo γr γni γag γn ninfo ∗ ⌜ ninfo.(node_aid) = a ⌝ ∗
    ⎡mono_list_idx_own ninfo.(node_γw) n e⎤ ∗
    SeenEdges γn {[e]}.

Program Definition harris_node_type γr γni γag lrdom : smr.common.type Σ := {|
  ty_res := protected_res γr γni γag lrdom;
  ty_unlinked := (λ _ _, emp)%I;
  ty_size := 3;
|}.
Next Obligation.
  intros. iIntros "RES".

  iDestruct "RES" as (??) "(_ & _ & #HInv & l↦ & l₁↦ & l₂↦)".
  iMod (append_only_loc_to_na_without_OmoAuth with "HInv l↦") as "H"; [done|].
  iDestruct "H" as (???????) "[l↦ _]".
  iDestruct (ROPtsTo_to_na with "l₁↦") as "l₁↦".
  iDestruct (ROPtsTo_to_na with "l₂↦") as "l₂↦".

  iModIntro. iExists [v; #ninfo.(node_key); #lrdom]. iSplitR; [iPureIntro; done|].
  rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame.
Qed.

Program Definition harris_node_rtype γr γni γag lrdom : rcutype Σ := {|
  rty_ty := harris_node_type γr γni γag lrdom;
  rty_linked := linked_obs γr γni γag;
|}.

(* Containing edges are ordered by shadowed-by relation *)
Definition CE_ShadowedBy γr γkg GL : vProp :=
  [∗ list] i↦x ∈ GL,
    ∃ γgl st links GL',
      ⌜ x = (γgl, st) ∧ i ≤ length GL' ⌝ ∗
      ⎡mono_list_lb_own γkg GL'⎤ ∗
      ⎡mono_list_auth_own γgl (1/2)%Qp links⎤ ∗

      (* 1. containing edges in `i`th generation are sorted *)
      (∀ i j li lj, ⌜ links !! i = Some li ∧ links !! j = Some lj ∧ i < j ⌝
        -∗ ShadowedBy γr li lj) ∗

      (* 2. containing edges in `i`th generation shadow all edges in previous generation *)
      [∗ list] li ∈ links,
        [∗ list] x' ∈ take i GL',
          ∃ γgl' st' links',
            ⌜ x' = (γgl', st') ⌝ ∗
            ⎡mono_list_auth_pown γgl' links'⎤ ∗
            [∗ list] li' ∈ links',
              ShadowedBy γr li' li.

(* Every per-key event is connected to a containing edge in the same generation by `OpEdge` *)
Definition OpEdge_connected γr γk γko γkg omo : vProp :=
  ∀ e eidx,
    ⌜ lookup_omo omo eidx = Some e ⌝ -∗
    ∃ γgl st links li,
      (* Pick the same generation as `e` *)
      ⎡mono_list_idx_own γkg (gen_of eidx) (γgl, st)⎤ ∗
      (* Pick one edge `li` in the generation *)
      ⎡mono_list_lb_own γgl links⎤ ∗ ⌜ li ∈ links ⌝ ∗
      (* `e` and `li` are connected by `OpEdge` *)
      OpEdge γr γk γko e li.

(* Per-key invariant *)
Definition PerKeyOmoInv γkn γr kN : vProp :=
  [∗ map] k↦s∈kN,
    ∃ γk γks γko γkg E omo ES GL,
      ⌜ s = (γk, γks, γko, γkg) ⌝ ∗ ⎡k ↪[γkn]□ s⎤ ∗

      (* Ghost resources *)
      (* 1. Per-key OmoAuth that stores per-key OMO *)
      OmoAuth γk γks (1/2)%Qp E omo GL.*2 harris_interpretable ∗
      (* 2. Per-key OpEdgeInv resource *)
      OpEdgeInv γk γko ES ∗ ⌜ ∀ e, e ∈ ES ↔ is_Some (E !! e) ⌝ ∗
      (* 3. Half ownership of `GL` *)
      (* GL: Collection of per-generation knowledge. Remembers (γgl, st) where
             `γgl` is a ghost name for a mono list that stores containing edges in the generation
             `st` is an intermediate abstract state for that generation *)
      ⎡mono_list_auth_own γkg (1/2)%Qp GL⎤ ∗

      (* Invariants *)
      (* 1. containing edges are ordered by shadowed-by relation *)
      CE_ShadowedBy γr γkg GL ∗
      (* 2. each per-key event is connected to a containing edge in the same generation by `OpEdge` *)
      OpEdge_connected γr γk γko γkg omo.

(* Persistent knowledge that an edge `Link γl el` is an containing edge for key `keyv`
  at `gen`th generation which has abstract state `st` *)
Definition IsCE γkn γl el keyv gen st : vProp :=
  ∃ γk γks γko γkg γgl links,
    ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    ⎡mono_list_idx_own γkg gen (γgl, st)⎤ ∗
    ⎡mono_list_lb_own γgl links⎤ ∗ ⌜ Link γl el ∈ links ⌝.

(* Per-edge invariant (for all edges `Link γl el` from a node identified by `γl`) *)
Definition NodeLinkInv γr γkn γni γag γrdom γl ninfo lb (esl : list event_id) : vProp :=
  [∗ list] genl↦el ∈ esl,
    ∃ eVl node' tval Vm γl' ninfo',
      OmoEinfo γl el eVl ∗ @{Vm} OmoEview γl {[el]} ∗
      ⌜ loc_event_msg eVl.(omo_event.type) = (#((Some node') &ₜ tval), Vm) ∧ (tval = 0%Z ∨ tval = 1%Z) ⌝ ∗

      (* Each node can have at most one marked outgoing edge.
         And such edge should be the latest.
         This condition is asserted by the following:
           Edge in the previous timestamp should be unmarked. *)
      match genl with
      | 0 => ⌜ tval = 0%Z ∧ Vm = ninfo.(base_view) ⌝ (* initial message should be unmarked *)
      | S genl' => ∃ e' eVl' node'',
              ⎡mono_list_idx_own ninfo.(node_γw) genl' e'⎤ ∗
              OmoEinfo γl e' eVl' ∗
              ⌜ (* Previous message should be unmarked ("_ &ₜ 0") *)
                (loc_event_msg eVl'.(omo_event.type)).1 = #((Some node'') &ₜ 0) ⌝
      end ∗

      ⎡el ↪[ninfo.(node_γwm)]□ γl'⎤ ∗
      NodeInfo γr γni γag γl' ninfo' ∗ ⌜ ninfo'.(node_loc) = node' ⌝ ∗

      (* RCU resource *)
      rcu.(RcuPointsToSnap) γrdom ninfo.(node_aid) genl (Some ninfo'.(node_aid)) ∗

      (* We have `LinkPointsTo` resource for each edge
         (i.e. each edge is tracked by "pointed-by-edges" assertion) *)
      LinkPointsTo γr (Link γl el) γl' ∗

      ⌜ (* Reading this edge with acquire ordering allows us to get
           `NodeInit` and `SeenEdges` for next node.
           This is represented by `ninfo'.(base_view) ⊑ Vm`
           By acquiring the base view of next node, we can get these resources from
           `NodeResource` *)
        ninfo'.(base_view) ⊑ Vm
        (* Key values increase *)
      ∧ (ninfo.(node_key) < ninfo'.(node_key))%Z ⌝ ∗

      (* Decides whether current edge is on the odd/even-numbered generation.
         Note that since write events in the per-key OMO should be
           Init -> Insert -> Delete -> Insert -> Delete -> ...
         intermediate abstract state should be
           (false, ..) -> (true, ..) -> (false, ..) -> ...
         This means that
         - "true" in the abstract state means this edge is in the odd-numbered generation
         - "false" in the abstract state means this edge is in the even-numbered generation. *)
      ( if decide (ninfo.(node_key) = lb) then emp
        else if decide (tval = 0%Z)
        then ∃ V, IsCE γkn γl el ninfo.(node_key) ninfo.(gen_no) (true, V) ∗ ⌜ V ⊑ Vm ⌝
        else ∃ V, IsCE γkn γl el ninfo.(node_key) (ninfo.(gen_no) + 1) (false, V) ∗ ⌜ V ⊑ Vm ⌝) ∗
      [∗ list] keyv'' ∈ Zseq (ninfo.(node_key) + 1)%Z (ninfo'.(node_key) - 1)%Z,
        ∃ gen V, IsCE γkn γl el keyv'' gen (false, V) ∗ ⌜ V ⊑ Vm ⌝
      .

(* Invariant of links from sentinel node with upper bound: only null message exist *)
Definition LastNodeLinkInv γl (esl : list event_id) Vk : vProp :=
  ∃ eVl, OmoEinfo γl 0 eVl ∗ ⌜ esl = [0] ∧ loc_event_msg eVl.(omo_event.type) = (#null, Vk) ⌝.

(* View-dependent resource related to each node *)
Definition NodeResource γr γni γag γrdom lrdom γl ninfo : vProp :=
  (* Observations *)
  NodeInit γr γl ∗ SeenEdges γl {[0]} ∗
  (ninfo.(node_loc) >> 1) ro⊒{ninfo.(node_γp)} #ninfo.(node_key) ∗
  (ninfo.(node_loc) >> 2) ro⊒{ninfo.(node_γrd)} #lrdom ∗
  rcu.(RcuBlockInfo) γrdom ninfo.(node_loc) ninfo.(node_aid) (harris_node_rtype γr γni γag lrdom).

Definition NodeLastLink γr γp γl (esl : list event_id) : vProp :=
  ∃ elf eVlf oloc tval,
    OmoEinfo γl elf eVlf ∗ ⌜ last esl = Some elf ∧ (loc_event_msg eVlf.(omo_event.type)).1 = #(oloc &ₜ tval) ⌝ ∗
    if decide (tval = 0%Z)
    then
      (* If last edge has tag = 0, then this node should be in the latest path `LP` from head *)
      (* Note: `γp` is a name for ghost map whose domain consists of nodes in the latest path *)
      ⎡γl ↪[γp] 0⎤
    else
      (* Sentinel node nevet gets marked *)
      ∃ γh, InitNode γr γh ∗ ⌜ γl ≠ γh ⌝.

Definition NodesInv γr γkn γp γni γag γrdom lrdom nodes lb ub : vProp :=
  [∗ set] γl ∈ nodes,
    ∃ node γls El omol mol ninfo Mwr,
      OmoAuth γl γls (1/2)%Qp El omol mol _ ∗
      ⎡ghost_map_auth ninfo.(node_γwm) 1 Mwr⎤ ∗ ⌜ ∀ e, e ∈ dom Mwr ↔ e ∈ omo_write_op omol ⌝ ∗

      NodeInfo γr γni γag γl ninfo ∗ ⌜ ninfo.(node_loc) = node ∧ (lb ≤ ninfo.(node_key))%Z ⌝ ∗

      (* Another half ownership is found in `LastPath` if this node is not detached. *)
      ⎡mono_list_auth_own ninfo.(node_γw) (1/2)%Qp (omo_write_op omol)⎤ ∗
      @{ninfo.(base_view)} NodeResource γr γni γag γrdom lrdom γl ninfo ∗

      (* Invariant for each edge *)
      (if decide (ninfo.(node_key) ≠ ub)
      then NodeLinkInv γr γkn γni γag γrdom γl ninfo lb (omo_write_op omol)
      else LastNodeLinkInv γl (omo_write_op omol) ninfo.(base_view)) ∗

      (* `node` is on the latest path from the root (i.e. not detached from the list)
         if its last outgoing edge is not marked. *)
      NodeLastLink γr γp γl (omo_write_op omol).

Definition IsLastCE γkn γr γl elf keyv GL : vProp :=
  ∃ γk γks γko γkg γgl st links,
    ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    ⎡mono_list_auth_own γkg (1/2)%Qp GL⎤ ∗ ⌜ last GL = Some (γgl, st) ⌝ ∗
    (* `elf` is the last link in the last generation of containing edges *)
    ⎡mono_list_auth_own γgl (1/2)%Qp links⎤ ∗ ⌜ last links = Some (Link γl elf) ⌝.

Definition LatestPathInternal γkn γr γp γni γag γrdom γl γl' : vProp :=
  ∃ ninfo ninfo' node' esl links elf eVlf tval Vm Hγl,
    NodeInfo γr γni γag γl ninfo ∗ NodeInfo γr γni γag γl' ninfo' ∗
    ⌜ ninfo'.(node_loc) = node' ∧ (ninfo.(node_key) < ninfo'.(node_key))%Z ⌝ ∗

    (* γl ↦ γl' is a valid connection *)
    OmoEinfo γl elf eVlf ∗ ⌜ loc_event_msg eVlf.(omo_event.type) = (#((Some node') &ₜ tval), Vm) ⌝ ∗
    ⎡elf ↪[ninfo.(node_γwm)]□ γl'⎤ ∗

    (* `γl` is on the latest path (i.e. not detached from the root)
       if current node is not detached from the root and this edge is marked.
       This corresponds to the situation where `γl` is on the logically detached chain. *)
    (if decide (tval = 0%Z) then emp else ⎡γl ↪[γp] 0⎤) ∗

    (* `elf` is the last written message *)
    ⎡mono_list_auth_own ninfo.(node_γw) (1/2)%Qp esl⎤ ∗ ⌜ last esl = Some elf ⌝ ∗

    (* This edge (Link γl elf) is the last edge in the pointed-by-edges assertion of next node *)
    PointedBy γr γl' links PBOwn ∗ ⌜ last links = Some (Link γl elf) ⌝ ∗

    (* RCU-related resources *)
    rcu.(RcuPointsTo) γrdom ninfo.(node_aid) Hγl ∗ ⌜ length Hγl = length esl ∧ last Hγl = Some (Some ninfo'.(node_aid)) ⌝ ∗
    @{Vm} rcu.(RcuPointedBy) γrdom ninfo'.(node_aid) {[ (ninfo.(node_aid), length Hγl - 1) ]} ∗

    [∗ list] keyv'' ∈ Zseq ninfo.(node_key) (ninfo'.(node_key) - 1)%Z,
      ∃ GL bk Vk,
        (* This edge is the last edge among the containing edges *)
        IsLastCE γkn γr γl elf keyv'' GL ∗
        ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ Vm
        ∧ if decide (keyv'' = ninfo.(node_key))
          then if decide (tval = 0%Z)
                then ninfo.(gen_no) = length GL - 1 ∧ 1 ≤ length GL
                else ninfo.(gen_no) = length GL - 2 ∧ 2 ≤ length GL ∧ bk = false
          else bk = false ⌝.

Definition LatestPath γkn γr γp γni γag γrdom LP : vProp :=
  [∗ list] i↦γl ∈ LP,
    ∀ γl', ⌜ LP !! (i + 1)%nat = Some γl' ⌝ -∗ LatestPathInternal γkn γr γp γni γag γrdom γl γl'.

(* Invariant for sentinel nodes *)
Definition SentinelInv γr γni γag LP lb ub : vProp :=
  ∃ γh γt ninfoh ninfot,
    InitNode γr γh ∗
    NodeInfo γr γni γag γh ninfoh ∗
    NodeInfo γr γni γag γt ninfot ∗
    ⌜ LP !! 0 = Some γh ∧ last LP = Some γt
    ∧ ninfoh.(node_key) = lb
    ∧ ninfot.(node_key) = ub ⌝.

(* The fact that head sentinel node is not detached is guaranteed by
   existence of `RcuPointedBy` resource for the head node *)
Definition SentinelNotDetached γr γni γag γrdom : vProp :=
  ∃ γh ninfoh Vb,
    InitNode γr γh ∗ NodeInfo γr γni γag γh ninfoh ∗
    @{Vb} rcu.(RcuPointedBy) γrdom ninfoh.(node_aid) ∅.

Definition dom_valid (d : gset Z) lb ub : Prop :=
  ∀ z, (lb < z < ub)%Z → z ∈ d.

Definition LP_valid LP LPN : Prop :=
  ∀ γn, γn ∈ LPN → γn ∈ LP.

(* Persistent knowledge that remembers variables used throughout the verification *)
Definition HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom : vProp :=
  ⎡mono_list_idx_own γg 0 (γkn, γr, γp, γni, γag, lb, ub, γrdom, lrdom)⎤.

(* Main invariant of lock-free linked lists *)
Definition HarrisInternalInv γg l : vProp :=
  ∃ γkn γr γp γni γag lb ub γrdom lrdom kN LP LPN NI Mag,
    HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom ∗

    (* For reachability analysis *)
    ReachableInv γr (dom NI) ∗

    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN)⎤ ∗ (* Remembers all nodes the LP *)
    ⎡ghost_map_auth γni 1 NI⎤ ∗
    ⎡ghost_map_auth γag 1 Mag⎤ ∗

    PerKeyOmoInv γkn γr kN ∗
    NodesInv γr γkn γp γni γag γrdom lrdom (dom NI) lb ub ∗
    LatestPath γkn γr γp γni γag γrdom LP ∗ (* LP denotes the latest path from head *)
    SentinelInv γr γni γag LP lb ub ∗
    SentinelNotDetached γr γni γag γrdom ∗

    ⌜ dom_valid (dom kN) lb ub ∧ LP_valid LP LPN ∧ LPN ⊆ dom NI ⌝.

Definition InternInv N γg l := inv (harrisN N) (HarrisInternalInv γg l).

(* Ownership of per-key history E.
   Internally implemented as half-ownership of OmoAuth for the per-key history *)
Definition Key γg l k E : vProp :=
  ∃ γkn γr γp γni γag lb ub γrdom lrdom γk γks γko γkg omo stlist,
    HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom ∗
    ⎡k ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    OmoAuth γk γks (1/2) E omo stlist harris_interpretable.

Definition SeenKey (N : namespace) γg γrdom l (k : Z) M : vProp :=
  ∃ γkn γr γp γni γag lb ub lrdom γk γks γko γkg γh ninfoh,
    HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom ∗
    rcu.(RcuDomain) γrdom lrdom ∗

    (* Observation of per-key events `M` *)
    ⎡k ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    OmoEview γk M ∗

    (* Main invariant *)
    InternInv N γg l ∗

    (* Observation of initialization of the head node *)
    InitNode γr γh ∗ NodeInfo γr γni γag γh ninfoh ∗ ⌜ ninfoh.(node_loc) = l ⌝ ∗
    SeenEdges γh {[ 0 ]} ∗ ⊒ninfoh.(base_view) ∗
    ⌜ (lb < k < ub)%Z ⌝.

Global Instance HarrisInternalInv_objective γg l : Objective (HarrisInternalInv γg l).
Proof. apply _. Qed.
Global Instance NodeLinkInv_persistent γr γkn γni γag γrdom γl ninfo lb esl :
  Persistent (NodeLinkInv γr γkn γni γag γrdom γl ninfo lb esl).
Proof. apply _. Qed.
Global Instance LinkInv_persistent ub γr γkn γni γag γrdom γl ninfo lb esl Vk keyv :
  Persistent (if decide (keyv ≠ ub)
              then NodeLinkInv γr γkn γni γag γrdom γl ninfo lb esl
              else LastNodeLinkInv γl esl Vk).
Proof. destruct (decide (keyv ≠ ub)); apply _. Qed.
Global Instance SeenKey_persistent γg γrdom l k M :
  Persistent (SeenKey N γg γrdom l k M).
Proof. apply _. Qed.
Global Instance Key_objective γg l k E : Objective (Key γg l k E).
Proof. repeat (apply exists_objective; intros). apply _. Qed.
Global Instance Key_timeless γg l k E : Timeless (Key γg l k E) := _.

Definition IsWriteEvent γr γni γag γl (el : event_id) : vProp :=
  ∃ ninfo (esl : list event_id),
    NodeInfo γr γni γag γl ninfo ∗ ⎡mono_list_lb_own ninfo.(node_γw) esl⎤ ∗ ⌜ el ∈ esl ⌝.

Definition HLoopInvInternal p (pidx : nat) γr γni γag γk γko M keyv γrg γrdom lrdom (np np_next nf : loc) : vProp :=
  PathConsistency γr p ∗ Traversable γko p M ∗

  (* Path should start from the initial node *)
  (∃ lih, ⌜ p !! 0 = Some lih ⌝ ∗ InitNode γr lih.(node)) ∗

  (* Key values strictly increase during traversal *)
  (∀ i j li lj, ⌜ p !! i = Some li ∧ p !! j = Some lj ∧ i < j ⌝ -∗
    ∃ ninfoi ninfoj,
      NodeInfo γr γni γag li.(node) ninfoi ∗
      NodeInfo γr γni γag lj.(node) ninfoj ∗
      ⌜ (ninfoi.(node_key) < ninfoj.(node_key))%Z ⌝) ∗

  (* Key at `pidx` should be smaller than `keyv` *)
  (∃ lip ninfop,
    NodeInfo γr γni γag lip.(node) ninfop ∗
    ⌜ p !! pidx = Some lip ∧ (ninfop.(node_key) < keyv)%Z ⌝) ∗

  (* Invariants on `np` (prev node), `np_next` (next of prev node), and `nf` (curr node) *)
  (∃ lip lif ninfop eVlp eVlf tvalp tvalf,
    NodeInfo γr γni γag lip.(node) ninfop ∗
    OmoEinfo lip.(node) lip.(eid) eVlp ∗ OmoEinfo lif.(node) lif.(eid) eVlf ∗
    ⌜ p !! pidx = Some lip ∧ last p = Some lif ∧ ninfop.(node_loc) = np
    ∧ (loc_event_msg eVlp.(omo_event.type)).1 = #(Some np_next &ₜ tvalp)
    ∧ (loc_event_msg eVlf.(omo_event.type)).1 = #(Some nf &ₜ tvalf) ⌝) ∗

  (* Among multiple allocation ids for next node, we chose correct one *)
  (∀ i li li', ⌜ p !! i = Some li ∧ p !! (i + 1)%nat = Some li' ⌝ -∗
    ∃ ninfo,
      NodeInfo γr γni γag li.(node) ninfo ∗
      (* Write event `li` determines correct allocation id for the next node *)
      ⎡li.(eid) ↪[ninfo.(node_γwm)]□ li'.(node)⎤ ∗

      (* Need additional guarantee that `li.(node)` is not a sentinel node with the maximal key *)
      (∃ eVl n tval, OmoEinfo li.(node) li.(eid) eVl ∗
                ⌜ (loc_event_msg eVl.(omo_event.type)).1 = #(Some n &ₜ tval) ⌝)) ∗

  (* Each edge is a write event and we read each edge by acquire ordering *)
  ([∗ list] li ∈ p,
    ∃ eVl,
      IsWriteEvent γr γni γag li.(node) li.(eid) ∗
      OmoEinfo li.(node) li.(eid) eVl ∗ SeenEdges li.(node) {[li.(eid)]} ∗

      ⊒(loc_event_msg eVl.(omo_event.type)).2) ∗

  (* Each node on this path is protected by RCU *)
  ([∗ list] li ∈ p,
    ∃ ninfo,
      NodeInfo γr γni γag li.(node) ninfo ∗
      (* `RcuBlockInfo` for this node *)
      rcu.(RcuBlockInfo) γrdom ninfo.(node_loc) ninfo.(node_aid) (harris_node_rtype γr γni γag lrdom) ∗
      (* `GuardedBlockInfo` for this node *)
      rcu.(GuardedBlockInfo) γrdom γrg ninfo.(node_loc) ninfo.(node_aid) (harris_node_rtype γr γni γag lrdom) ∗
      (* `GuardedBlockInfo` for next node *)
      (∃ γl' ninfo',
        ⎡li.(eid) ↪[ninfo.(node_γwm)]□ γl'⎤ ∗
        NodeInfo γr γni γag γl' ninfo' ∗
        rcu.(RcuBlockInfo) γrdom ninfo'.(node_loc) ninfo'.(node_aid) (harris_node_rtype γr γni γag lrdom) ∗
        rcu.(GuardedBlockInfo) γrdom γrg ninfo'.(node_loc) ninfo'.(node_aid) (harris_node_rtype γr γni γag lrdom))) ∗

  (* We've traversed through logically deleted chain from pidx *)
  ([∗ list] li ∈ drop (S pidx) p,
    ∃ eVl n,
      OmoEinfo li.(node) li.(eid) eVl ∗
      ⌜ (loc_event_msg eVl.(omo_event.type)).1 = #(Some n &ₜ 1%Z) ⌝).
Global Instance HLoopInvInternal_persistent p pidx γr γni γag γk γko M keyv γrg γrdom lrdom np np_next nf :
  Persistent (HLoopInvInternal p pidx γr γni γag γk γko M keyv γrg γrdom lrdom np np_next nf).
Proof. apply _. Qed.

Definition harris_find_spec_strong' (harris_find' : val) : Prop :=
  ∀ (l c g : loc) γrg rlV (tid : thread_id) γg γkn γr γp γni γag γrdom lrdom γk γks γko γkg M
    (V : view) (keyv lb ub : Z) li_init nl (LT1 : (lb < keyv)%Z) (LT2 : (keyv < ub)%Z),
  ⊒V -∗ SeenKey N γg γrdom l keyv M -∗
  (* Cursor *)
  HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom -∗
  ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ -∗
  HLoopInvInternal [li_init] 0 γr γni γag γk γko M keyv γrg γrdom lrdom l nl nl -∗
  {{{ c ↦ #l ∗ (c >> 1) ↦ #nl ∗ rcu.(Guard) γrdom γrg g rlV }}}
    harris_find' [ #c; #keyv; #lrdom] @ tid; ⊤
  {{{ (b : bool) V' omo (stlist : list per_key_state) gen (n n' : loc) γgl GL links li Vk (a a' : aid), RET #b;
      ⊒V' ∗ @{V'} SeenKey N γg γrdom l keyv M ∗ c ↦ #n ∗ (c >> 1) ↦ #n' ∗ OmoSnapStates γk γks omo stlist ∗
      ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
      @{V'} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]}) ∗
      rcu.(Guard) γrdom γrg g rlV ∗
      rcu.(GuardedBlockInfo) γrdom γrg n a (harris_node_rtype γr γni γag lrdom) ∗
      rcu.(GuardedBlockInfo) γrdom γrg n' a' (harris_node_rtype γr γni γag lrdom) ∗
      ⌜ stlist !! gen = Some (b, Vk) ∧ OmoUBgen omo M gen ∧ V ⊑ V' ∧ Vk ⊑ V'
      ∧ GL !! gen = Some (γgl, (b, Vk)) ∧ li ∈ links ⌝ ∗
      match b with
      | true => ∃ ninfo,
        NodeInfo γr γni γag li.(node) ninfo ∗ SeenEdges li.(node) {[0]} ∗
        ⌜ ninfo.(node_loc) = n' ∧ ninfo.(node_aid) = a'
        ∧ ninfo.(node_key) = keyv ∧ ninfo.(gen_no) = gen
        ∧ ninfo.(base_view) ⊑ V' ⌝ ∗

        (∃ γl ninfo,
          NodeInfo γr γni γag γl ninfo ∗ SeenEdges γl {[0]} ∗
          ⌜ ninfo.(node_loc) = n ∧ ninfo.(node_aid) = a ∧ (ninfo.(node_key) < keyv)%Z ⌝)
      | false =>
        ∃ γl γl' ninfo ninfo',
          NodeInfo γr γni γag γl ninfo ∗
          NodeInfo γr γni γag γl' ninfo' ∗
          SeenEdges γl {[0]} ∗
          @{V'} SeenEdges γl' {[0]} ∗
          ⌜ ninfo.(node_loc) = n ∧ ninfo'.(node_loc) = n'
          ∧ ninfo.(node_aid) = a ∧ ninfo'.(node_aid) = a'
          ∧ (ninfo.(node_key) < keyv < ninfo'.(node_key))%Z
          ∧ ninfo.(base_view) ⊑ V' ∧ ninfo'.(base_view) ⊑ V' ⌝
      end }}}.

Definition harris_find_spec_weak' (harris_find' : val) : Prop :=
  ∀ (l c g : loc) γrg rlV (tid : thread_id) γg γkn γr γp γni γag γrdom lrdom γk γks γko γkg M
    (V : view) (keyv lb ub : Z) li_init nl (LT1 : (lb < keyv)%Z) (LT2 : (keyv < ub)%Z),
  ⊒V -∗ SeenKey N γg γrdom l keyv M -∗
  (* Cursor *)
  HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom -∗
  ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ -∗
  HLoopInvInternal [li_init] 0 γr γni γag γk γko M keyv γrg γrdom lrdom l nl nl -∗
  {{{ c ↦ #l ∗ (c >> 1) ↦ #nl ∗ rcu.(Guard) γrdom γrg g rlV }}}
    harris_find' [ #c; #keyv; #lrdom] @ tid; ⊤
  {{{ (b : bool) V' omo (stlist : list per_key_state) gen (n n' : loc) γgl GL links li Vk (a a' : aid), RET #b;
      ⊒V' ∗ @{V'} SeenKey N γg γrdom l keyv M ∗ c ↦ #n ∗ (c >> 1) ↦ #n' ∗ OmoSnapStates γk γks omo stlist ∗
      ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
      @{V'} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]}) ∗
      rcu.(Guard) γrdom γrg g rlV ∗
      rcu.(GuardedBlockInfo) γrdom γrg n a (harris_node_rtype γr γni γag lrdom) ∗
      rcu.(GuardedBlockInfo) γrdom γrg n' a' (harris_node_rtype γr γni γag lrdom) ∗
      ⌜ stlist !! gen = Some (b, Vk) ∧ OmoUBgen omo M gen ∧ V ⊑ V' ∧ Vk ⊑ V'
      ∧ GL !! gen = Some (γgl, (b, Vk)) ∧ li ∈ links ⌝ ∗
      match b with
      | true => ∃ ninfo,
        NodeInfo γr γni γag li.(node) ninfo ∗ SeenEdges li.(node) {[0]} ∗
        ⌜ ninfo.(node_loc) = n' ∧ ninfo.(node_aid) = a'
        ∧ ninfo.(node_key) = keyv ∧ ninfo.(gen_no) = gen
        ∧ ninfo.(base_view) ⊑ V' ⌝ ∗

        (∃ γl ninfo,
          NodeInfo γr γni γag γl ninfo ∗ SeenEdges γl {[0]} ∗
          ⌜ ninfo.(node_loc) = n ∧ ninfo.(node_aid) = a ∧ (ninfo.(node_key) < keyv)%Z ⌝)
      | false => emp
      end }}}.

Definition harris_find_post γr γni γag γk γks γkg γrg γrdom lrdom (keyv : Z) (n n' : loc) (b : bool) (M : eView) (V : view) (bstrong : bool) : vProp :=
  ∃ omo (stlist : list per_key_state) gen γgl GL links li Vk (a a' : aid),
    OmoSnapStates γk γks omo stlist ∗
    ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
    @{V} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]}) ∗
    rcu.(GuardedBlockInfo) γrdom γrg n a (harris_node_rtype γr γni γag lrdom) ∗
    rcu.(GuardedBlockInfo) γrdom γrg n' a' (harris_node_rtype γr γni γag lrdom) ∗
    ⌜ stlist !! gen = Some (b, Vk) ∧ OmoUBgen omo M gen ∧ Vk ⊑ V
    ∧ GL !! gen = Some (γgl, (b, Vk)) ∧ li ∈ links ⌝ ∗
    match b with
    | true => ∃ ninfo,
      NodeInfo γr γni γag li.(node) ninfo ∗ SeenEdges li.(node) {[0]} ∗
      ⌜ ninfo.(node_loc) = n' ∧ ninfo.(node_aid) = a'
      ∧ ninfo.(node_key) = keyv ∧ ninfo.(gen_no) = gen
      ∧ ninfo.(base_view) ⊑ V ⌝ ∗

      (∃ γl ninfo,
        NodeInfo γr γni γag γl ninfo ∗ SeenEdges γl {[0]} ∗
        ⌜ ninfo.(node_loc) = n ∧ ninfo.(node_aid) = a ∧ (ninfo.(node_key) < keyv)%Z ⌝)
    | false =>
        match bstrong with
        | true =>
          ∃ γl γl' ninfo ninfo',
            NodeInfo γr γni γag γl ninfo ∗
            NodeInfo γr γni γag γl' ninfo' ∗
            SeenEdges γl {[0]} ∗
            @{V} SeenEdges γl' {[0]} ∗
            ⌜ ninfo.(node_loc) = n ∧ ninfo'.(node_loc) = n'
            ∧ ninfo.(node_aid) = a ∧ ninfo'.(node_aid) = a'
            ∧ (ninfo.(node_key) < keyv < ninfo'.(node_key))%Z
            ∧ ninfo.(base_view) ⊑ V ∧ ninfo'.(base_view) ⊑ V ⌝
        | false => emp
        end
    end.

Lemma Key_Linearizable γg l k E :
  Key γg l k E -∗ ⌜ Linearizability E ⌝.
Proof.
  iDestruct 1 as (???????????????) "(_ & _ & M●)".
  iDestruct (OmoAuth_Linearizable with "M●") as %OMO_GOOD.
  iPureIntro. by eapply omo_compatible.
Qed.

Lemma strong_spec_implies_weak (hfind : val) :
  harris_find_spec_strong' hfind → harris_find_spec_weak' hfind.
Proof.
  intro hfind_spec_strong. rewrite /harris_find_spec_weak'. intros.
  Local Opaque SeenKey.
  iIntros "#⊒V0 #SeenKey #Hγg #keyv↪γ #LInv".
  Local Transparent SeenKey.
  iIntros (Φ) "!> (lc↦ & lc₁↦ & G) HΦ".

  wp_apply (hfind_spec_strong with "⊒V0 SeenKey Hγg keyv↪γ LInv [$lc↦ $lc₁↦ $G]"); [done..|].
  iIntros (??????????????) "(H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13)".
  iApply "HΦ". iFrame "H3 H4". iFrame. destruct b; [iFrame|done].
Qed.

Global Instance harris_find_post_persistent γr γni γag γk γks γkg γrg γrdom lrdom keyv n n' b M V bstrong :
  Persistent (harris_find_post γr γni γag γk γks γkg γrg γrdom lrdom keyv n n' b M V bstrong).
Proof. repeat (apply bi.exist_persistent; intros). destruct b, bstrong; apply _. Qed.

Lemma HarrisBaseInfo_agree γg γkn γkn' γr γr' γp γp' γni γni' γag γag' lb lb' ub ub' γrdom γrdom' lrdom lrdom' :
  HarrisBaseInfo γg γkn γr γp γni γag lb ub γrdom lrdom -∗
  HarrisBaseInfo γg γkn' γr' γp' γni' γag' lb' ub' γrdom' lrdom' -∗
  ⌜ γkn = γkn' ∧ γr = γr' ∧ γp = γp' ∧ γni = γni' ∧ γag = γag' ∧ lb = lb' ∧ ub = ub' ∧ γrdom = γrdom' ∧ lrdom = lrdom' ⌝.
Proof.
  iIntros "IDX1 IDX2".
  iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %H.
  inversion H. iPureIntro. done.
Qed.

Lemma Zseq_split (m m' M : Z) :
  (m ≤ m')%Z → (m' ≤ M)%Z → Zseq m M = Zseq m m' ++ Zseq (m' + 1)%Z M.
Proof.
  intros LEmm' LEm'M.
  rewrite /Zseq (_: Z.to_nat (M - m + 1) = Z.to_nat (m' - m + 1) + Z.to_nat (M - (m' + 1) + 1)); [|lia].
  rewrite seq_app fmap_app.
  have H : ∀ (len : nat), (λ n, (Z.of_nat n + m)%Z) <$> seq (Z.to_nat (m' - m + 1)) len =
                          (λ n, (Z.of_nat n + (m' + 1))%Z) <$> seq 0 len.
  { intro len. induction len; [done|].
    rewrite !seq_S !fmap_app IHlen /=
      (_: ((Z.to_nat (m' - m + 1) + len)%nat + m)%Z = (len + (m' + 1))%Z); [done|lia]. }
  rewrite H. done.
Qed.

Lemma lookup_Zseq_Some m M i z :
  Zseq m M !! i = Some z → (m ≤ z)%Z ∧ (z ≤ M)%Z.
Proof.
  intro H. rewrite /Zseq list_lookup_fmap in H.
  destruct (seq 0 (Z.to_nat (M - m + 1)) !! i) eqn:Hi; [|done].
  inversion H. subst z.
  rewrite lookup_seq in Hi. destruct Hi as [-> LTi]. lia.
Qed.

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma big_sepL_lookup_obj {A : Type} (Φ : nat → A → vProp) (l : list A) (i : nat) (x : A) (V : view) :
  TCOr (∀ (j : nat) (y : A), Affine (Φ j y)) (Absorbing (Φ i x))
  → l !! i = Some x → @{V} ([∗ list] k↦y ∈ l, Φ k y) -∗ @{V} Φ i x.
Proof. iIntros (TC Hx) "BIG". iApply (view_at_mono with "BIG"); [done|]. by iApply big_sepL_lookup. Qed.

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

Definition NodeInfo_agree_1 γr γni γag γn ninfo ninfo' :
  NodeInfo γr γni γag γn ninfo -∗
  NodeInfo γr γni γag γn ninfo' -∗
  ⌜ ninfo = ninfo' ⌝.
Proof.
  iDestruct 1 as "[H1 H2]".
  iDestruct 1 as "[H1' H2']".
  iDestruct (ghost_map_elem_agree with "H1 H1'") as %<-. done.
Qed.

Definition NodeInfo_agree_2 γr γni γag γn γn' ninfo ninfo' :
  ninfo.(node_aid) = ninfo'.(node_aid) →
  NodeInfo γr γni γag γn ninfo -∗
  NodeInfo γr γni γag γn' ninfo' -∗
  ⌜ γn = γn' ∧ ninfo = ninfo' ⌝.
Proof.
  iIntros (EQaid) "(H1 & H2 & H3) (H1' & H2' & H3')".
  rewrite -EQaid.
  iDestruct (ghost_map_elem_agree with "H2 H2'") as %<-.
  iDestruct (ghost_map_elem_agree with "H1 H1'") as %<-. done.
Qed.

Definition ReachableInv_NodeInfo γr γni γag γn ninfo nodes :
  ReachableInv γr nodes -∗
  NodeInfo γr γni γag γn ninfo -∗
  ⌜ γn ∈ nodes ⌝.
Proof.
  iIntros "R (H1 & H2 & H3)".
  iDestruct (ReachableInv_NodeTracked with "R H3") as %?. done.
Qed.

Lemma IsLastCE_update γkn γr γl γl' elf elnf keyv kN GL :
  keyv ∈ dom kN →
  IsLastCE γkn γr γl elf keyv GL -∗
  PerKeyOmoInv γkn γr kN -∗
  ShadowedBy γr (Link γl elf) (Link γl' elnf)
  ==∗
  IsLastCE γkn γr γl' elnf keyv GL ∗
  PerKeyOmoInv γkn γr kN.
Proof.
  iIntros (INkeyv) "ILCE HkN #elf←elnf".
  iDestruct "ILCE" as (???????) "(#keyv↪γ & GL● & %LASTGL & links● & %LASTlinks)".
  rewrite elem_of_dom in INkeyv. destruct INkeyv as [x Hx].
  iDestruct (big_sepM_lookup_acc with "HkN") as "[H HkN]"; [exact Hx|].
  iDestruct "H" as (????????) "(-> & #keyv↪γ' & M● & OEI & %COND_ES & GL●' & CESB & OEC)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".
  iDestruct (mono_list_auth_own_agree with "GL● GL●'") as %[_ <-].

  iDestruct (big_sepL_lookup_acc with "CESB") as "[H CESB]".
  { rewrite last_lookup' in LASTGL. exact LASTGL. }
  iDestruct "H" as (????) "([%EQ %LElenGL] & #GL'◯ & links●' & #SBlinks & #BIGlinks)".
  inversion EQ. subst γgl0 st0. clear EQ.
  iDestruct (mono_list_auth_own_agree with "links● links●'") as %[_ <-].
  iCombine "links● links●'" as "links●".

  iMod (mono_list_auth_own_update (links ++ [Link γl' elnf]) with "links●")
    as "[[links● links●'] _]"; [by apply prefix_app_r|].
  iDestruct ("CESB" with "[links●']") as "CESB".
  { repeat iExists _. iFrame "GL'◯ links●'". iSplit; [done|]. iSplitL.
    - iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
      apply lookup_lt_Some in Hlj as LTj. rewrite app_length /= in LTj.
      destruct (decide (j = length links)) as [->|NEQj].
      + rewrite lookup_app_1_eq in Hlj. inversion Hlj. subst lj. clear Hlj.
        destruct (decide (i = length links - 1)) as [->|NEQi].
        * rewrite lookup_app_l in Hli; [|lia].
          rewrite -last_lookup' LASTlinks in Hli. inversion Hli. subst li. clear Hli.
          iFrame "elf←elnf".
        * rewrite lookup_app_l in Hli; [|lia].
          rewrite last_lookup' in LASTlinks.
          iDestruct ("SBlinks" $! i (length links - 1)%nat with "[]") as "SB".
          { iPureIntro. split_and!; try done. lia. }
          iApply (ShadowedBy_trans with "SB elf←elnf").
      + rewrite !lookup_app_l in Hli Hlj; [|lia..].
        iApply "SBlinks". iPureIntro. split_and!; try done.
    - iApply big_sepL_snoc. iFrame "BIGlinks".
      iDestruct (big_sepL_lookup with "BIGlinks") as "BIG'";
        [rewrite last_lookup in LASTlinks; exact LASTlinks|].
      iApply (big_sepL_impl with "BIG'"). iModIntro. iIntros (???) "H".
      iDestruct "H" as (???) "(H1 & H2 & H3)". repeat iExists _. iFrame "H1 H2".
      iApply (big_sepL_impl with "H3"). iModIntro. iIntros (???) "H".
      iApply (ShadowedBy_trans with "H"). done. }
  iDestruct ("HkN" with "[GL●' CESB OEC M● OEI]") as "HkN".
  { repeat iExists _. iFrame "keyv↪γ GL●' CESB OEC M● OEI". done. }

  iModIntro. iFrame "HkN".
  repeat iExists _. iFrame "keyv↪γ GL● links●".
  iPureIntro. rewrite last_snoc. done.
Qed.

(* A message for logical deletion should be the last written message *)
Lemma logical_deletion_last_message γr γkn γni γag γrdom γl ninfo lb ub esl el eVl n tval q :
  el ∈ esl →
  (loc_event_msg eVl.(omo_event.type)).1 = #(Some n &ₜ tval) →
  (tval ≠ 0)%Z →
  ⎡mono_list_auth_own ninfo.(node_γw) q esl⎤ -∗
  (if decide (ninfo.(node_key) ≠ ub)
  then NodeLinkInv γr γkn γni γag γrdom γl ninfo lb esl
  else LastNodeLinkInv γl esl ninfo.(base_view)) -∗
  OmoEinfo γl el eVl -∗
  ⌜ last esl = Some el ⌝.
Proof.
  iIntros (INel eVlEV NZtval) "Hγwl Link #el✓eVl".
  destruct (decide (ninfo.(node_key) = ub)) as [->|NEQkeyv].
  { rewrite decide_False; [|lia].
    iDestruct "Link" as (eVl0) "[#e0✓eVl0 [%Hwromol %eVl0EV]]". rewrite Hwromol in INel.
    rewrite elem_of_list_lookup in INel. destruct INel as [i Hel].
    destruct i; [|done]. inversion Hel. subst el. clear Hel.
    iDestruct (OmoEinfo_agree with "el✓eVl e0✓eVl0") as %<-.
    rewrite eVl0EV in eVlEV. inversion eVlEV. }

  rewrite decide_True; [|lia]. iDestruct "Link" as "#Link".
  rewrite elem_of_list_lookup in INel. destruct INel as [idx Hidx].
  destruct (decide (idx = length esl - 1)) as [->|NEQidx].
  { rewrite last_lookup'. done. }

  have [el' Hel'] : is_Some (esl !! (S idx)).
  { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hidx. lia. }

  iDestruct (big_sepL_lookup with "Link") as "H"; [done|].
  iDestruct "H" as (??????) "(_ & _ & _ & CASE & _)".
  iDestruct "CASE" as (???) "(IDX & e'✓eVl' & %eVl'EV)".
  iDestruct (mono_list_auth_idx_lookup with "Hγwl IDX") as %He'.
  rewrite Hidx in He'. inversion He'. subst e'. clear He'.
  iDestruct (OmoEinfo_agree with "el✓eVl e'✓eVl'") as %<-.
  rewrite eVlEV in eVl'EV. inversion eVl'EV. subst n tval. lia.
Qed.

Lemma IsLastCE_IsCE γkn γr γl el keyv GL st :
  last GL.*2 = Some st →
  IsLastCE γkn γr γl el keyv GL -∗
  IsCE γkn γl el keyv (length GL - 1) st.
Proof.
  iIntros (LASTGL₂) "ILCE".
  iDestruct "ILCE" as (???????) "(#keyv↪γ & GL● & %LASTGL & links● & %LASTlinks)".
  rewrite fmap_last LASTGL in LASTGL₂. inversion LASTGL₂. subst st0. clear LASTGL₂.
  rewrite last_lookup' in LASTGL.
  iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
  iDestruct (mono_list_idx_own_get with "GL◯") as "IDX"; [exact LASTGL|].
  iDestruct (mono_list_lb_own_get with "links●") as "#links◯".
  repeat iExists _. iFrame "keyv↪γ IDX links◯". iPureIntro.
  rewrite elem_of_list_lookup. rewrite last_lookup in LASTlinks. by eexists.
Qed.

Lemma IsCE_agree γkn γl γl' el el' keyv gen st st' :
  IsCE γkn γl el keyv gen st -∗
  IsCE γkn γl' el' keyv gen st' -∗
  ⌜ st = st' ⌝.
Proof.
  iDestruct 1 as (??????) "(#keyv↪γ & #IDX & _)".
  iDestruct 1 as (??????) "(#keyv↪γ' & #IDX' & _)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".
  by iDestruct (mono_list_idx_agree with "IDX IDX'") as %[<- <-]%pair_inj.
Qed.

Definition LP_basic_info γr γni γag γrdom lrdom LP : vProp :=
  (* Every node on LP is associated with RcuBlockInfo *)
  ([∗ list] γn ∈ LP,
    ∃ ninfo,
      NodeInfo γr γni γag γn ninfo ∗
      @{ninfo.(base_view)} rcu.(RcuBlockInfo) γrdom ninfo.(node_loc) ninfo.(node_aid)
        (harris_node_rtype γr γni γag lrdom)) ∗

  (* Latest path is sorted in the increasing order of key values *)
  ∀ i j γli γlj,
    ⌜ LP !! i = Some γli ∧ LP !! j = Some γlj ∧ i < j ⌝ -∗
    ∃ ninfoi ninfoj,
      NodeInfo γr γni γag γli ninfoi ∗
      NodeInfo γr γni γag γlj ninfoj ∗
      ⌜ (ninfoi.(node_key) < ninfoj.(node_key))%Z ⌝.

Lemma LP_basic_info_get γr γni γag γrdom lrdom γkn γp nodes lb ub LP :
  ReachableInv γr nodes -∗
  NodesInv γr γkn γp γni γag γrdom lrdom nodes lb ub -∗
  LatestPath γkn γr γp γni γag γrdom LP -∗
  SentinelInv γr γni γag LP lb ub -∗
  LP_basic_info γr γni γag γrdom lrdom LP.
Proof.
  iIntros "Hγr Hnodes HLP #SInv".

  iAssert (∀ i j γli γlj,
    ⌜ LP !! i = Some γli ∧ LP !! j = Some γlj ∧ i < j ⌝ -∗
    ∃ ninfoi ninfoj,
      NodeInfo γr γni γag γli ninfoi ∗
      NodeInfo γr γni γag γlj ninfoj ∗
      ⌜ (ninfoi.(node_key) < ninfoj.(node_key))%Z ⌝)%I
    with "[-]" as "#INCkey".
  { iClear "SInv". iInduction LP as [|γrn LP] "IH" using rev_ind.
    { iIntros (i j γli γlj) "(%Hi & %Hj & %LTij)". done. }
    iDestruct ("IH" with "Hγr Hnodes [HLP]") as "#INCkey".
    { iDestruct (big_sepL_snoc with "HLP") as "[HLP _]".
      iApply (big_sepL_impl with "HLP"). iModIntro.
      iIntros (i γn LPi) "H". iIntros (γn' LPSi).
      iApply "H". iPureIntro. rewrite lookup_app_l; [done|].
      apply lookup_lt_Some in LPSi. done. }
    iClear "IH".

    iIntros (i j γli γlj) "(%Hi & %Hj & %LTij)".
    apply lookup_lt_Some in Hj as LTj. rewrite app_length /= in LTj.
    destruct (decide (j = length LP)) as [->|NEQj].
    - rewrite lookup_app_1_eq in Hj. inversion Hj. subst γlj. clear Hj.
      rewrite lookup_app_l in Hi; [|lia].

      destruct (decide (i = length LP - 1)) as [->|NEQi].
      + iDestruct (big_sepL_lookup _ _ (length LP - 1) with "HLP") as "H".
        { rewrite lookup_app_l; [done|]. lia. }
        iDestruct ("H" $! γrn with "[]") as "H".
        { iPureIntro. rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq. done. }
        iDestruct "H" as (??????????) "(NIγli & NIγrn & [_ %LT] & _)".
        repeat iExists _. iFrame "NIγli NIγrn". done.
      + have [γmn LASTLP] : is_Some (LP !! (length LP - 1)).
        { rewrite lookup_lt_is_Some. lia. }
        iDestruct ("INCkey" $! i (length LP - 1) with "[]") as "H".
        { iPureIntro. split_and!; try done. lia. }
        iDestruct "H" as (ninfoi ninfom) "(NIγli & NIγmn & %LT1)".

        iDestruct (big_sepL_lookup _ _ (length LP - 1) with "HLP") as "H".
        { rewrite lookup_app_l; [done|]. lia. }
        iDestruct ("H" $! γrn with "[]") as "H".
        { iPureIntro. rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq. done. }
        iDestruct "H" as (??????????) "(NIγmn' & NIγrn & [_ %LT] & _)".
        iDestruct (NodeInfo_agree_1 with "NIγmn NIγmn'") as %<-. iClear "NIγmn'".
        repeat iExists _. iFrame "NIγli NIγrn". iPureIntro. lia.
    - rewrite !lookup_app_1_ne in Hi Hj; [|lia..].
      iApply "INCkey". iPureIntro. split_and!; try done. }

  iFrame "INCkey". iApply big_sepL_forall.
  iIntros (i γn Hi).

  iAssert (∃ ninfo, NodeInfo γr γni γag γn ninfo)%I with "[-]" as (?) "#NI".
  { apply lookup_lt_Some in Hi as LTi.
    destruct (decide (i = length LP - 1)) as [->|NEQi].
    - iDestruct "SInv" as (????) "(_ & _ & NI & (_ & %Hγt & _))".
      rewrite last_lookup' Hi in Hγt. inversion Hγt.
      iExists _. iFrame "NI".
    - have [γn' HSi] : is_Some (LP !! (i + 1)%nat).
      { rewrite lookup_lt_is_Some. lia. }
      iDestruct (big_sepL_lookup with "HLP") as "H"; [exact Hi|].
      iDestruct ("H" $! γn' with "[]") as "H"; [done|].
      iDestruct "H" as (??????????) "[NI _]".
      iExists _. iFrame "NI". }

  iDestruct (ReachableInv_NodeInfo with "Hγr NI") as %γrINnodes.
  iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact γrINnodes|].
  iDestruct "H" as (???????) "(_ & _ & _ & NI' & _ & _ & (_ & _ & _ & _ & BI) & _)".
  iDestruct (NodeInfo_agree_1 with "NI NI'") as %<-. iClear "NI'".
  iExists _. iFrame "NI BI".
Qed.

Definition LogicallyDeleted γr γni γag LP V : vProp :=
  [∗ list] γl ∈ LP,
    ∃ ninfo (esl : list event_id) el eVl (n' : loc) Vm,
      NodeInfo γr γni γag γl ninfo ∗
      ⎡mono_list_lb_own ninfo.(node_γw) esl⎤ ∗ ⌜ last esl = Some el ⌝ ∗
      OmoEinfo γl el eVl ∗ ⌜ loc_event_msg eVl.(omo_event.type) = (#(Some n' &ₜ 1), Vm) ∧ Vm ⊑ V ⌝.

Lemma physical_deletion_LP_update (V : view) γni γag γrdom lrdom γkn γr γp kN LP LPN nodes lb ub lidx ridx rn ninfol
    ninfor esl γln γrn elf eVlf elnf eVlnf (Vmlf Vmlnf : view) (Ec : coPset) :
  ↑rcuN ⊆ Ec →
  LP_valid LP LPN →
  LP !! lidx = Some γln →
  LP !! ridx = Some γrn →
  (lidx < ridx) →
  last esl = Some elf →
  (∃ (n' : loc), loc_event_msg eVlf.(omo_event.type) = (#(Some n' &ₜ 0), Vmlf)) →
  loc_event_msg eVlnf.(omo_event.type) = (#(Some rn &ₜ 0), Vmlnf) →
  Vmlf ⊑ V →
  V ⊑ Vmlnf →
  (*ninfol.(base_view) ⊑ V →*)
  ninfor.(node_loc) = rn →
  ninfol.(node_key) ≠ ub →
  ⊒V -∗
  (* Resources from invariant *)
  rcu.(RcuDomain) γrdom lrdom -∗
  PerKeyOmoInv γkn γr kN -∗
  LatestPath γkn γr γp γni γag γrdom LP -∗
  SentinelInv γr γni γag LP lb ub -∗
  NodesInv γr γkn γp γni γag γrdom lrdom (nodes ∖ {[γln]}) lb ub -∗
  ReachableInv γr nodes -∗
  ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN)⎤ -∗
  ⎡ghost_map_auth γkn 1 kN⎤ -∗
  LP_basic_info γr γni γag γrdom lrdom LP -∗
  (* Intermediate nodes (strictly between `lidx` and `ridx`) are logically deleted *)
  LogicallyDeleted γr γni γag (drop (S lidx) (take ridx LP)) V -∗
  (* Logical state of the node `γln` *)
  NodeInfo γr γni γag γln ninfol -∗
  ⎡mono_list_auth_own ninfol.(node_γw) (1/2)%Qp esl⎤ -∗
  NodeLinkInv γr γkn γni γag γrdom γln ninfol lb esl -∗
  ⎡elnf ↪[ninfol.(node_γwm)]□ γrn⎤ -∗
  (* Information about links from `γln` *)
  ShadowedBy γr (Link γln elf) (Link γln elnf) -∗
  OmoEinfo γln elf eVlf -∗
  OmoEinfo γln elnf eVlnf -∗
  OmoLt γln elf elnf -∗
  @{V} SeenEdges γln {[elnf]} -∗
  NodeInfo γr γni γag γrn ninfor
  ={Ec}=∗
  ∃ LPN',
    let LP' := (take (S lidx) LP ++ drop ridx LP) in
    PerKeyOmoInv γkn γr kN ∗
    LatestPath γkn γr γp γni γag γrdom LP' ∗
    ([∗ list] γn ∈ drop (S lidx) (take ridx LP),
      ∃ ninfo, NodeInfo γr γni γag γn ninfo ∗ rcu.(RetirePerm) γrdom ninfo.(node_aid)) ∗
    SentinelInv γr γni γag LP' lb ub ∗
    NodesInv γr γkn γp γni γag γrdom lrdom (nodes ∖ {[γln]}) lb ub ∗
    ReachableInv γr nodes ∗
    ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN')⎤ ∗
    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ⎡mono_list_auth_own ninfol.(node_γw) (1/2)%Qp (esl ++ [elnf])⎤ ∗
    rcu.(RcuPointsToSnap) γrdom ninfol.(node_aid) (length esl) (Some ninfor.(node_aid)) ∗
    LinkPointsTo γr (Link γln elnf) γrn ∗
    (∃ st, IsCE γkn γln elnf ninfol.(node_key) ninfol.(gen_no) st) ∗
    ([∗ list] keyv ∈ Zseq (ninfol.(node_key) + 1) (ninfor.(node_key) - 1),
      ∃ gen Vk, IsCE γkn γln elnf keyv gen (false, Vk) ∗ ⌜ Vk ⊑ Vmlnf ⌝) ∗
    ⌜ LP_valid LP' LPN' ∧ LPN' ⊆ LPN ⌝.
Proof.
  iIntros (CONDEc VALLP LPlidx LPridx LTlidxridx LASTesl eVlfEV eVlnfEV LeVmlfV LeVVmlnf EQlocninfor NEQninfolub)
    "#⊒V #IRD HkN HLP #SInv Hnodes Hγr Hγp Hγkn #LP_inv #LDeleted #NIγln Hγwl #Linkln #elnf↪γwm #elf←elnf #elf✓eVlf
    #elnf✓eVlnf #elf<elnf #⊒elnf@V #NIγrn".
  apply lookup_lt_Some in LPridx as LTridxLP.

  rewrite -{4}(take_drop ridx LP).
  iDestruct (big_sepL_app with "HLP") as "[HLP1 HLP2]".

  rewrite -{3}(take_drop lidx (take ridx LP)).
  iDestruct (big_sepL_app with "HLP1") as "[HLP1 HLP]".
  rewrite take_take Nat.min_l; [|lia].

  (* Update invariants for latest path *)
  iAssert (|==> ∃ links li,
    ⌜ (ninfol.(node_key) < ninfor.(node_key))%Z ⌝ ∗
    ⎡mono_list_auth_own ninfol.(node_γw) 1 (esl ++ [elnf])⎤ ∗
    NodesInv γr γkn γp γni γag γrdom lrdom (nodes ∖ {[γln]}) lb ub ∗
    PerKeyOmoInv γkn γr kN ∗
    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ReachableInv γr nodes ∗
    PointedBy γr γrn links PBOwn ∗ ShadowedBy γr li (Link γln elnf) ∗ ⌜ last links = Some li ⌝ ∗
    ([∗ list] i↦γn ∈ (drop lidx (take ridx LP)),
      ∀ γn',
      ⌜ LP !! (length (take lidx LP) + i + 1)%nat = Some γn' ⌝ -∗
        ∃ ninfo ninfo' Hγn,
          NodeInfo γr γni γag γn ninfo ∗ NodeInfo γr γni γag γn' ninfo' ∗
          rcu.(RcuPointsTo) γrdom ninfo.(node_aid) Hγn ∗
          @{V} rcu.(RcuPointedBy) γrdom ninfo'.(node_aid) {[ (ninfo.(node_aid), length Hγn - 1) ]} ∗
          ⌜ last Hγn = Some (Some ninfo'.(node_aid))
          ∧ match i with
            | 0 => length Hγn = length esl
            | S _ => True
            end ⌝) ∗
    ([∗ list] γn ∈ (drop (S lidx) (take ridx LP)), ⎡γn ↪[γp] 0⎤) ∗
    [∗ list] keyv ∈ Zseq ninfol.(node_key) (ninfor.(node_key) - 1), ∃ GL bk Vk,
      IsLastCE γkn γr γln elnf keyv GL ∗
      ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ Vmlnf
      ∧ if decide (keyv = ninfol.(node_key))
        then ninfol.(gen_no) = length GL - 1 ∧ 1 ≤ length GL
        else bk = false ⌝)%I
    with "[HLP Hnodes Hγwl HkN Hγkn Hγr]" as ">(%links & %li &
      %LTkeyvlkeyvr & [Hγwl Hγwl'] & Hnodes & HkN & Hγkn & Hγr & PBγrn & #li←elnf &
      %LASTlinks & BIG_rcu & BIGγp & BIG_ILCE)".
  { iClear "elnf↪γwm". clear eVlnfEV EQlocninfor.
    iInduction LTlidxridx as [|ridx] "IH" forall (γrn ninfor LPridx) "LDeleted NIγrn".
    - erewrite take_S_r; [|done].
      rewrite (drop_app_le (take lidx LP) [γln] lidx); [|by rewrite take_length; lia].
      rewrite (drop_ge (take lidx LP) lidx); [|by rewrite take_length; lia].
      simpl. iDestruct "HLP" as "[HLP _]".
      iDestruct ("HLP" $! γrn with "[]") as "H".
      { iPureIntro. erewrite drop_S; [|done]. rewrite lookup_app_r; [|by rewrite app_length /=; lia].
        rewrite (_: length (take lidx LP) + 0 + 1 - length (take lidx LP ++ [γln]) = 0); [done|].
        rewrite app_length /=. lia. }
      iDestruct "H" as (??? esl' links) "(%elf' & %eVlf' & %tval & %Vm & %Hγln &
        #NIγln' & #NIγrn' & [%EQlocninfor' %LTkeyvlkeyvr] & #elf'✓eVlf' & %eVlf'EV & #elf↪γwm & Htval &
        Hγwl' & %LASTesl' & PBγrn & %LASTlinks & γln↦rcu & [%EQlenHγln %LASTHγln] & γrn←rcu & BIG)".
      iDestruct (NodeInfo_agree_1 with "NIγln NIγln'") as %<-. iClear "NIγln'".
      iDestruct (NodeInfo_agree_1 with "NIγrn NIγrn'") as %<-. iClear "NIγrn'".
      iDestruct (mono_list_auth_own_agree with "Hγwl Hγwl'") as %[_ <-].
      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf'. clear LASTesl'.
      iDestruct (OmoEinfo_agree with "elf✓eVlf elf'✓eVlf'") as %<-.
      destruct eVlfEV as [x eVlfEV].
      rewrite eVlf'EV in eVlfEV. inversion eVlfEV. subst x tval Vm. clear eVlfEV.
      rename eVlf'EV into eVlfEV.

      iAssert (|==> PerKeyOmoInv γkn γr kN ∗ ⎡ghost_map_auth γkn 1 kN⎤ ∗
        [∗ list] keyv'' ∈ Zseq ninfol.(node_key) (ninfor.(node_key) - 1),
          ∃ GL bk Vk, IsLastCE γkn γr γln elnf keyv'' GL ∗
          ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ Vmlnf
          ∧ if decide (keyv'' = ninfol.(node_key))
          then ninfol.(gen_no) = length GL - 1 ∧ 1 ≤ length GL
          else bk = false ⌝)%I
        with "[HkN BIG Hγkn]" as ">(HkN & Hγkn & BIG)".
      { set x := length (Zseq ninfol.(node_key) (ninfor.(node_key) - 1)).
        rewrite (_: Zseq ninfol.(node_key) (ninfor.(node_key) - 1)
                    = take x (Zseq ninfol.(node_key) (ninfor.(node_key) - 1)));
          [|rewrite take_ge; [done|lia]].
        move: x => x. iInduction x as [|x] "IHx".
        - iModIntro. iFrame "HkN Hγkn". done.
        - destruct (le_lt_dec (length (Zseq ninfol.(node_key) (ninfor.(node_key) - 1))) x) as [LE|LT].
          { iClear "LDeleted". do 2 (rewrite take_ge; [|lia]).
            iMod ("IHx" with "HkN BIG Hγkn") as "H". iModIntro. iFrame "H". }

          have [k Hk] : is_Some (Zseq ninfol.(node_key) (ninfor.(node_key) - 1) !! x) by rewrite lookup_lt_is_Some.
          rewrite (take_S_r _ _ k); [|done].
          iDestruct (big_sepL_snoc with "BIG") as "[BIG H]".
          iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVm & %LASTGLst)]".

          iAssert (⌜ k ∈ dom kN ⌝)%I with "[-]" as %kIN.
          { iDestruct "ILCEk" as (???????) "(#k↪γ & _)".
            iDestruct (ghost_map_lookup with "Hγkn k↪γ") as %kIN.
            iPureIntro. rewrite elem_of_dom kIN. done. }

          iMod (IsLastCE_update with "ILCEk HkN elf←elnf") as "[ILCEk HkN]"; [done|].
          iMod ("IHx" with "HkN BIG Hγkn") as "(HkN & Hγkn & BIG)".
          iModIntro. iFrame "HkN Hγkn". iApply big_sepL_snoc. iFrame "BIG".
          iExists GL. iFrame "ILCEk". iPureIntro. simpl.
          do 2 eexists. split_and!; try done. solve_lat. }

      iCombine "Hγwl Hγwl'" as "Hγwl".
      iMod (mono_list_auth_own_update (esl ++ [elnf]) with "Hγwl") as "[Hγwl _]"; [by apply prefix_app_r|].

      rewrite (_: length (take lidx LP) + 0 = lidx); [|by rewrite take_length; lia].
      iDestruct (view_at_mono_2 _ V with "γrn←rcu") as "γrn←rcu"; [solve_lat|].
      iModIntro. repeat iExists _.
      iFrame "Hγwl Hnodes HkN Hγkn Hγr PBγrn elf←elnf BIG".
      iSplitR; [done|]. iSplitR; [done|]. iSplitR "Htval".
      + iSplitL; [|done]. iIntros (? H). rewrite (_: lidx + 1 = S lidx) in H; [|lia].
        rewrite LPridx in H. inversion H. subst γn'. clear H.
        repeat iExists _. iFrame "NIγln NIγrn". iFrame.
        iPureIntro. split_and!; try done.
      + iClear "#". rewrite drop_ge; [done|]. rewrite app_length take_length /=. lia.
    - have [γmn LPmidx] : is_Some (LP !! ridx) by rewrite lookup_lt_is_Some; lia.
      rewrite (take_S_r _ _ γmn); [|done]. rewrite (drop_app_le _ _ lidx); [|by rewrite take_length; lia].
      iDestruct (big_sepL_snoc with "HLP") as "[HLP H]".

      (* Access `LatestPath` for the node `rn` *)
      iDestruct ("H" $! γrn with "[]") as "H".
      { iPureIntro. erewrite (drop_S _ _ (S ridx)); [|done].
        rewrite drop_length !take_length. do 2 (rewrite Nat.min_l; [|lia]).
        rewrite (_: lidx + (ridx - lidx) + 1 = ridx + 1); [|lia].
        rewrite lookup_app_r; [|by rewrite app_length take_length /=; lia].
        rewrite app_length take_length /= Nat.min_l; [|lia].
        rewrite (_: ridx + 1 - (ridx + 1) = 0); [|lia]. done. }

      iDestruct "H" as (ninfom ?? eslm Lr) "(%elmf & %eVlmf & %tvalm & %Vm & %Hγlm & #NIγmn &
        #NIγrn' & [%EQlocninfor %LTkeyvmkeyvr] &  #elmf✓eVlmf & %eVlmfEV & #elmf↪γwm & γmn↪γp & Hγwm &
        %LASTeslm & PBγr & %LASTLr & γmn↦rcu & [%EQlenHγlm %LASTHγlm] & γrn←rcu & BIG)".
      iDestruct (NodeInfo_agree_1 with "NIγrn NIγrn'") as %<-. iClear "NIγrn'".

      iDestruct ("IH" with "[]") as "IH'"; [iPureIntro; lia|].
      iMod ("IH'" $! γmn with "[] [HLP] Hnodes Hγwl HkN Hγkn Hγr [] []")
        as (Lm lim) "(%LTkeyvlkeyvm & Hγwl & Hnodes & HkN & Hγkn & Hγr & PBγmn & #lim←elnf & %LASTLm &
        BIG_rcu & BIGγp & BIG_ILCE)".
      { done. }
      { iApply (big_sepL_impl with "HLP"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (γl' Hγl').
        iDestruct ("H" $! γl' with "[]") as "H"; [|done].
        iPureIntro. erewrite drop_S in Hγl'; [|done]. simplify_list_eq. done. }
      { iModIntro. rewrite drop_app_le; [|by rewrite take_length; lia].
        iDestruct (big_sepL_snoc with "LDeleted") as "[H _]". iFrame "H". }
      { iModIntro. iFrame "NIγmn". }
      iClear "IH IH'".

      (* Access `NodesInv` for previous node `mn` *)
      iDestruct (ReachableInv_NodeInfo with "Hγr NIγmn") as %INγmn.
      destruct (decide (γmn = γln)) as [->|NEQγmn].
      { iDestruct (NodeInfo_agree_1 with "NIγln NIγmn") as %<-. lia. }
      iDestruct (big_sepS_delete _ _ γmn with "Hnodes") as "[H Hnodes]"; [set_solver|].
      iDestruct "H" as (mn γms Em omom mom ? Mwrm) "(Mm● & Hγwmm & %VALdomMwrm & #NIγmn' &
        [%EQlocninfom %CONDkeyninfom] & Hγwm' & RESm & #Linkm & LastLinkm)".
      iDestruct (NodeInfo_agree_1 with "NIγmn NIγmn'") as %<-. iClear "NIγmn'".
      iDestruct (mono_list_auth_own_agree with "Hγwm Hγwm'") as %[_ ->].

      (* Prove that `γmn` is still logically deleted and get ⎡γmn ↪[γp] 0⎤ *)
      iDestruct (big_sepL_lookup _ _ (length (drop (S lidx) (take ridx LP))) with "LDeleted") as "H".
      { rewrite drop_app_le; [by rewrite lookup_app_1_eq|]. rewrite take_length. lia. }
      iDestruct "H" as (? eslm' elmf' eVlmf' rn' Vm') "(NIγmn' & Hγwm◯ & %LASTeslm' &
        elmf'✓eVlmf' & [%eVlmf'EV %LeVm'Vmln])".
      iDestruct (NodeInfo_agree_1 with "NIγmn NIγmn'") as %<-. iClear "NIγmn'".
      iDestruct (mono_list_auth_lb_valid with "Hγwm Hγwm◯") as %[_ PREFIX].

      iDestruct (logical_deletion_last_message with "Hγwm Linkm elmf'✓eVlmf'") as %LASTeslm''.
      { eapply elem_of_prefix; [|done]. rewrite last_lookup in LASTeslm'.
        rewrite elem_of_list_lookup. by eexists. }
      { rewrite eVlmf'EV. done. } { lia. }
      rewrite LASTeslm in LASTeslm''. inversion LASTeslm''. subst elmf'. clear LASTeslm''.
      iDestruct (OmoEinfo_agree with "elmf✓eVlmf elmf'✓eVlmf'") as %<-.
      rewrite eVlmf'EV in eVlmfEV. inversion eVlmfEV. subst rn' tvalm Vm'. clear eVlmfEV.
      rename eVlmf'EV into eVlmfEV. simpl.

      (* Mark `γmn` is physically deleted and get ShadowedBy relation *)
      iMod (PointedBy_into_PBPersist with "PBγmn") as "#PBγmn".
      iDestruct (ShadowedBy_detach _ _ (Link γmn elmf) with "lim←elnf PBγmn") as "elmf←elnf"; [done|].

      (* Update `IsLastCE` resources *)
      iAssert (|==> PerKeyOmoInv γkn γr kN ∗ ⎡ghost_map_auth γkn 1 kN⎤ ∗
        ⎡mono_list_auth_own ninfom.(node_γw) (1/2)%Qp (omo_write_op omom)⎤ ∗
        [∗ list] keyv'' ∈ Zseq ninfom.(node_key) (ninfor.(node_key) - 1), ∃ GL bk Vk,
          IsLastCE γkn γr γln elnf keyv'' GL ∗
          ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ Vmlnf
          ∧ if decide (keyv'' = ninfol.(node_key))
          then ninfol.(gen_no) = length GL - 1 ∧ 1 ≤ length GL
          else bk = false ⌝)%I
        with "[HkN BIG Hγkn Hγwm]" as ">(HkN & Hγkn & Hγwm & BIG)".
      { set x := length (Zseq ninfom.(node_key) (ninfor.(node_key) - 1)).
        rewrite (_: Zseq ninfom.(node_key) (ninfor.(node_key) - 1)
                    = take x (Zseq ninfom.(node_key) (ninfor.(node_key) - 1)));
          [|rewrite take_ge; [done|lia]].
        move: x => x. iInduction x as [|x] "IHx".
        - iModIntro. iFrame "HkN Hγkn Hγwm". done.
        - destruct (le_lt_dec (length (Zseq ninfom.(node_key) (ninfor.(node_key) - 1))) x) as [LE|LT].
          { rewrite (take_ge _ (S x)); [|lia]. rewrite (take_ge _ x); [|lia].
            iMod ("IHx" with "HkN BIG Hγkn Hγwm") as "H". iModIntro. iFrame "H". }

          have [k Hk] : is_Some (Zseq ninfom.(node_key) (ninfor.(node_key) - 1) !! x) by rewrite lookup_lt_is_Some.
          rewrite (take_S_r _ _ k); [|done].
          iDestruct (big_sepL_snoc with "BIG") as "[BIG H]".
          iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVm & %LASTGLst)]".

          iAssert (⌜ k ∈ dom kN ⌝)%I with "[-]" as %kIN.
          { iDestruct "ILCEk" as (???????) "(#k↪γ & _)".
            iDestruct (ghost_map_lookup with "Hγkn k↪γ") as %kIN.
            iPureIntro. rewrite elem_of_dom kIN. done. }

          iAssert (⌜ Vk ⊑ Vmlnf ⌝)%I with "[-]" as %LeVkVmlnf.
          { rewrite (drop_app_le (take ridx LP) [γmn] (S lidx)); [|rewrite take_length; lia].
            iDestruct (big_sepL_snoc with "LDeleted") as "[_ H]".
            iDestruct "H" as (??????) "(NIγmn' & LB & %LAST & EINFO & [%EV %LE])".
            iDestruct (NodeInfo_agree_1 with "NIγmn NIγmn'") as %<-. iClear "NIγmn'".

            iDestruct (mono_list_auth_lb_valid with "Hγwm LB") as %[_ PRE].
            rewrite last_lookup' in LAST.
            eapply prefix_lookup_Some in LAST; [|done].
            iDestruct (logical_deletion_last_message with "Hγwm Linkm EINFO") as %LAST'.
            { rewrite elem_of_list_lookup. by eexists. } { rewrite EV. done. } { lia. }

            rewrite LASTeslm in LAST'. inversion LAST'. subst el. clear LAST'.
            iDestruct (OmoEinfo_agree with "elmf✓eVlmf EINFO") as %<-. iClear "EINFO".
            rewrite eVlmfEV in EV. inversion EV. subst n' Vm0. clear EV.
            iPureIntro. solve_lat. }

          iMod (IsLastCE_update with "ILCEk HkN elmf←elnf") as "[ILCEk HkN]"; [done|].
          iMod ("IHx" with "HkN BIG Hγkn Hγwm") as "(HkN & Hγkn & Hγwm & BIG)".
          iModIntro. iFrame "HkN Hγkn Hγwm". iApply big_sepL_snoc. iFrame "BIG".
          iExists GL. iFrame "ILCEk". iPureIntro. simpl.
          do 2 eexists. split_and!; try done.
          destruct (decide (k = ninfol.(node_key))) as [->|NEQk].
          + rewrite /Zseq list_lookup_fmap in Hk.
            destruct (seq 0 (Z.to_nat (ninfor.(node_key) - 1 - ninfom.(node_key) + 1)) !! x) eqn:Heq; [|done].
            inversion Hk. lia.
          + destruct (decide (k = ninfom.(node_key))) as [->|NEQk']; [des|]; done. }

      iDestruct (big_sepS_delete_2 with "[Mm● Hγwm' RESm LastLinkm Linkm Hγwmm] Hnodes") as "Hnodes".
      { repeat iExists _. iFrame "Mm● NIγmn Hγwm' RESm Linkm LastLinkm Hγwmm". done. }

      iDestruct (view_at_mono_2 _ V with "γrn←rcu") as "γrn←rcu"; [solve_lat|].
      iModIntro. repeat iExists _.
      iFrame "Hγwl Hnodes HkN Hγkn Hγr PBγr elmf←elnf".
      iSplitR; [iPureIntro;lia|]. iSplitR; [done|].
      iSplitL "γmn↦rcu γrn←rcu BIG_rcu"; last iSplitL "BIGγp γmn↪γp".
      + iApply big_sepL_snoc. iFrame "BIG_rcu". iIntros (? H).
        rewrite drop_length !take_length !Nat.min_l in H; [|lia..].
        rewrite (_: lidx + (ridx - lidx) + 1 = S ridx) in H; [|lia].
        rewrite LPridx in H. inversion H. subst γn'. clear H.
        repeat iExists _. iFrame "NIγmn NIγrn". iFrame.
        iPureIntro. split; [done|].
        rewrite (_: length (drop lidx (take ridx LP)) = S (length (drop lidx (take ridx LP)) - 1)); [done|].
        rewrite drop_length take_length. lia.
      + rewrite drop_app_le; [|rewrite take_length; lia]. iApply big_sepL_snoc. iFrame.
      + rewrite (Zseq_split ninfol.(node_key) (ninfom.(node_key) - 1) (ninfor.(node_key) - 1)); try lia.
        rewrite (_: (ninfom.(node_key) - 1 + 1)%Z = ninfom.(node_key)); [|lia].
        iApply big_sepL_app. iFrame "BIG_ILCE BIG". }

  iAssert (∃ st, IsCE γkn γln elnf ninfol.(node_key) ninfol.(gen_no) st)%I with "[-]" as "#ICEkeyvl".
  { iDestruct (big_sepL_lookup _ _ 0 with "BIG_ILCE") as "H".
    { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
      rewrite /= (_: (0%nat + ninfol.(node_key))%Z = ninfol.(node_key)); [|lia]. done. }
    iDestruct "H" as (GL bk Vk) "[ILCEkeyvl (%LASTGL & %LeVkVmlnf & %HGL)]".
    rewrite decide_True in HGL; [|lia]. destruct HGL as [-> LE].
    have [st Hst] : is_Some (last GL.*2).
    { rewrite last_is_Some. unfold not. intros. apply (f_equal length) in H.
      rewrite fmap_length /= in H. lia. }
    iDestruct (IsLastCE_IsCE with "ILCEkeyvl") as "H"; [done|].
    iExists st. iFrame "H". }

  iAssert ([∗ list] keyv ∈ Zseq (ninfol.(node_key) + 1) (ninfor.(node_key) - 1),
    ∃ gen Vk, IsCE γkn γln elnf keyv gen (false, Vk) ∗ ⌜ Vk ⊑ Vmlnf ⌝)%I
    with "[-]" as "#BIG_ICE".
  { rewrite (Zseq_split ninfol.(node_key) ninfol.(node_key) (ninfor.(node_key) - 1)); try lia.
    iDestruct (big_sepL_app with "BIG_ILCE") as "[_ BIG_ILCE]".

    iApply (big_sepL_impl with "BIG_ILCE"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL bk Vk) "[ILCE (%LASTGL & %LeVkVmlnf & %CASE)]".
    apply lookup_Zseq_Some in Hk as [LTk _].
    rewrite decide_False in CASE; [|lia]. subst bk.
    iDestruct (IsLastCE_IsCE with "ILCE") as "H"; [done|].
    repeat iExists _. iFrame "H". iPureIntro. solve_lat. }

  (* Remove ⎡γn ↪[γp] 0⎤ forall detached nodes `γn` *)
  iAssert (|==> ∃ LPN', ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN')⎤ ∗
    ⌜ LPN' ⊆ LPN ∧ (∀ γn, γn ∈ (drop (S lidx) (take ridx LP)) → γn ∉ LPN') ⌝)%I
      with "[Hγp BIGγp]" as ">(%LPN' & Hγp & [%SubLPN'LPN %VALLPN'])".
  { iClear "#". clear eVlnfEV. iInduction LTlidxridx as [|ridx] "IH" forall (γrn LPridx).
    - rewrite drop_ge; [|by rewrite take_length; lia]. iModIntro. iExists LPN. iFrame "Hγp". iPureIntro.
      split; [done|]. intros. rewrite elem_of_nil in H. done.
    - have [γmn LPmidx] : is_Some (LP !! ridx) by rewrite lookup_lt_is_Some; lia.
      rewrite (take_S_r _ _ γmn); [|done]. rewrite (drop_app_le _ _ (S lidx)); [|by rewrite take_length; lia].
      iDestruct (big_sepL_snoc with "BIGγp") as "[BIGγp γmn↪γp]".

      iDestruct ("IH" with "[]") as "IH'"; [iPureIntro; lia|].
      iMod ("IH'" $! γmn with "[] Hγp BIGγp") as (LPN') "[Hγp [%SubLPN'LPN %LPN'VAL]]"; [done|].
      iMod (ghost_map_delete with "Hγp γmn↪γp") as "Hγp".
      rewrite -gset_to_gmap_difference_singleton.

      iModIntro. iExists _. iFrame "Hγp". iPureIntro. split; [set_solver +SubLPN'LPN|]. intros.
      have [INγn|EQγn] : γn ∈ drop (S lidx) (take ridx LP) ∨ γn = γmn by set_solver +H.
      + apply LPN'VAL in INγn. set_solver.
      + set_solver. }

  iPoseProof "NIγrn" as "(_ & _ & Tγrn)".
  iMod (new_link_to_existing_node with "PBγrn [] li←elnf elnf✓eVlnf [] Tγrn")
    as "[PBγrn #elnf↦γrn]"; [done|by rewrite eVlnfEV EQlocninfor|].

  (* create `RetirePerm` for all detached nodes *)
  iDestruct (mono_list_lb_own_get with "Hγwl") as "#Hγwl◯".
  iAssert (|={Ec}=>
    ∃ Hγln,
      rcu.(RcuPointsTo) γrdom ninfol.(node_aid) (Hγln ++ [Some ninfor.(node_aid)]) ∗
      @{V} rcu.(RcuPointedBy) γrdom ninfor.(node_aid) {[ (ninfol.(node_aid), length Hγln) ]} ∗
      ⌜ length Hγln = length esl ⌝ ∗
      [∗ list] γn ∈ drop (S lidx) (take ridx LP),
        ∃ ninfo,
          NodeInfo γr γni γag γn ninfo ∗
          @{V} rcu.(RetirePerm) γrdom ninfo.(node_aid))%I
    with "[BIG_rcu]" as ">(%Hγln & γln↦rcu & γrn←rcu & %EQlenHγln & BIGPerm)".
  { iClear "elnf↦γrn Tγrn elnf↪γwm LDeleted BIG_ICE". clear VALLPN' EQlocninfor LTkeyvlkeyvr.

    destruct (decide (ridx = lidx + 1)) as [->|NEQridxSlidx].
    { rewrite (_: drop lidx (take (lidx + 1) LP) = [γln]); last first.
      { rewrite (_: lidx + 1 = S lidx); [|lia]. erewrite take_S_r; [|done].
        rewrite drop_app_le; [|by rewrite take_length;lia].
        rewrite drop_ge; [|by rewrite take_length;lia]. clear. simplify_list_eq. done. }
      iEval (rewrite big_sepL_singleton) in "BIG_rcu".
      iDestruct ("BIG_rcu" $! γrn with "[]") as "H".
      { iPureIntro. rewrite take_length Nat.min_l; [|lia]. rewrite (_: lidx + 0 + 1 = lidx + 1); [|lia]. done. }
      iDestruct "H" as (?? Hγln) "(NIγln' & NIγrn' & γln↦rcu & γrm←rcu & [%LASTHγln %EQlenHγln])".
      iDestruct (NodeInfo_agree_1 with "NIγln NIγln'") as %<-. iClear "NIγln'".
      iDestruct (NodeInfo_agree_1 with "NIγrn NIγrn'") as %<-. iClear "NIγrn'".

      iDestruct "LP_inv" as "[BIG INCkey]".
      iDestruct (big_sepL_lookup with "BIG") as "H"; [exact LPlidx|].
      iDestruct "H" as (?) "[NIγln' BI]".
      iDestruct (NodeInfo_agree_1 with "NIγln NIγln'") as %<-. iClear "NIγln'".

      iAssert (|={_}=> @{V} (rcu.(RcuPointsTo) γrdom ninfol.(node_aid) (Hγln ++ [Some ninfor.(node_aid)]) ∗
        rcu.(RcuPointedBy) γrdom ninfor.(node_aid) {[ (ninfol.(node_aid), length Hγln) ]}))%I with "[-]" as ">H".
      { iDestruct (mono_list_idx_own_get (length Hγln) with "Hγwl◯") as "IDX".
        { rewrite EQlenHγln lookup_app_1_eq. done. }
        iCombine "NIγln IDX γln↦rcu BI" as "RES".
        iDestruct (view_at_objective_iff _ V with "RES") as "RES".
        iCombine "γrm←rcu ⊒elnf@V RES" as "RES". rewrite -view_at_fupd.
        iApply (view_at_mono with "RES"); [done|].
        iIntros "(γrm←rcu & #⊒elnf & (#NIγln & #IDX & γln↦rcu & #BI))".

        iMod (rcu.(RcuPointsTo_mark) with "BI γln↦rcu γrm←rcu []") as "H"; [solve_ndisj|done|..].
        { repeat iExists _. iFrame "NIγln IDX ⊒elnf". iPureIntro. done. }
        iDestruct "H" as "[γln↦rcu γrm←rcu]".
        rewrite (_: {[(node_aid ninfol, length Hγln - 1)]} ∖ {[(node_aid ninfol, length Hγln - 1)]} ∪ {[(node_aid ninfol, length Hγln)]}
                  = {[(node_aid ninfol, length Hγln)]}); [|set_solver-].

        iModIntro. iFrame. }

      iDestruct "H" as "[γln↦rcu γrm←rcu]".
      iEval (rewrite view_at_objective_iff) in "γln↦rcu".

      iModIntro. iExists _. iFrame. iSplitR; [done|].
      rewrite (_: drop (S lidx) (take (lidx + 1) LP) = []); [done|].
      rewrite drop_ge; [done|]. rewrite take_length. lia. }

    have [γsln LPSlidx] : is_Some (LP !! (lidx + 1)%nat) by rewrite lookup_lt_is_Some; lia.
    have [γprn LPpridx] : is_Some (LP !! (ridx - 1)%nat) by rewrite lookup_lt_is_Some; lia.
    rewrite (_: drop lidx (take ridx LP) = γln :: (drop (S lidx) (take (ridx - 1) LP) ++ [γprn])); last first.
    { erewrite drop_S; last first. { rewrite lookup_take_Some. split; [|lia]. done. }
      rewrite {1}(_: ridx = S (ridx - 1)); [|lia]. erewrite take_S_r; [|done].
      rewrite drop_app_le; [done|]. rewrite take_length. lia. }
    iEval (rewrite /= big_sepL_snoc) in "BIG_rcu".
    iDestruct "BIG_rcu" as "(H1 & BIG_rcu & H2)".

    iDestruct ("H1" $! γsln with "[]") as "H1".
    { iPureIntro. rewrite take_length Nat.min_l; [|lia]. rewrite (_: lidx + 0 + 1 = lidx + 1); [|lia]. done. }
    iDestruct "H1" as (? ninfosl Hγln) "(#NIγln' & #NIγsln & γln↦rcu & γsln←rcu & [%LASTHγln %EQlenHγln])".
    iDestruct (NodeInfo_agree_1 with "NIγln NIγln'") as %<-. iClear "NIγln'".

    iDestruct ("H2" $! γrn with "[]") as "H2".
    { iPureIntro. rewrite drop_length !take_length !Nat.min_l; [|lia..].
      rewrite (_: lidx + S (ridx - 1 - S lidx) + 1 = ridx); [|lia]. done. }
    iDestruct "H2" as (ninfopr ? Hγprn) "(#NIγprn & #NIγrn' & γprn↦rcu & γrn←rcu & [%LASTHγprn _])".
    iDestruct (NodeInfo_agree_1 with "NIγrn NIγrn'") as %<-. iClear "NIγrn'".

    iAssert (|={_}=> @{V} (rcu.(RcuPointsTo) γrdom ninfol.(node_aid) (Hγln ++ [Some ninfor.(node_aid)]) ∗
      rcu.(RcuPointedBy) γrdom ninfosl.(node_aid) ∅ ∗
      rcu.(RcuPointedBy) γrdom ninfor.(node_aid)
        {[ (ninfopr.(node_aid), length Hγprn - 1); (ninfol.(node_aid), length Hγln) ]}))%I
      with "[γln↦rcu γsln←rcu γrn←rcu]" as ">(γln↦rcu & γsln←rcu & γrn←rcu)".
    { iDestruct "LP_inv" as "[BIG _]".
      iDestruct (big_sepL_lookup with "BIG") as "H"; [exact LPlidx|].
      iDestruct "H" as (?) "[NIγln' BI]".
      iDestruct (NodeInfo_agree_1 with "NIγln NIγln'") as %<-. iClear "NIγln'".

      iDestruct (mono_list_idx_own_get (length Hγln) with "Hγwl◯") as "IDX".
      { rewrite EQlenHγln lookup_app_1_eq. done. }
      iCombine "γln↦rcu NIγln IDX BI" as "RES".
      iDestruct (view_at_objective_iff _ V with "RES") as "RES".

      iCombine "RES γsln←rcu γrn←rcu ⊒elnf@V" as "RES". rewrite -view_at_fupd.
      iApply (view_at_mono with "RES"); [done|].
      iIntros "((γln↦rcu & #NIγln & #IDX & #BI) & γsln←rcu & γrn←rcu & #⊒elnf)".
      iMod (rcu.(RcuPointsTo_update) with "BI γln↦rcu γsln←rcu γrn←rcu []") as "H"; [solve_ndisj|done|..].
      { repeat iExists _. iFrame "NIγln IDX ⊒elnf". iPureIntro. done. }
      iDestruct "H" as "(γln↦rcu & γsln←rcu & γrn←rcu)".
      rewrite (_: {[(node_aid ninfol, length Hγln - 1)]} ∖ {[(node_aid ninfol, length Hγln - 1)]} = ∅); [|set_solver-].

      iModIntro. iFrame. }
    iEval (rewrite view_at_objective_iff) in "γln↦rcu".

    iAssert (|={Ec}=>
      [∗ list] γn ∈ drop (S lidx) (take ridx LP),
        ∃ ninfo, NodeInfo γr γni γag γn ninfo ∗ @{V} rcu.(RetirePerm) γrdom ninfo.(node_aid))%I
      with "[γsln←rcu BIG_rcu]" as ">BIGPerm".
    { iClear "NIγrn". clear LASTHγprn LPpridx NEQridxSlidx.
      iInduction LTlidxridx as [|ridx] "IH" forall (γrn LPridx) "BIG_rcu".
      { iModIntro. iClear "∗#". rewrite drop_ge; [done|]. rewrite take_length. lia. }

      destruct (decide (ridx = lidx + 1)) as [->|NEQridxSlidx].
      { iClear "IH".
        iAssert (|==> @{V} rcu.(RetirePerm) γrdom ninfosl.(node_aid))%I with "[γsln←rcu]" as ">Perm".
        { rewrite -view_at_bupd. iApply (view_at_mono with "γsln←rcu"); [done|].
          iIntros "γsln←rcu".
          iMod (rcu.(RcuPointedBy_detach) with "γsln←rcu") as "Perm". iModIntro. iFrame. }
        iModIntro. rewrite (_: drop (S lidx) (take (S (lidx + 1)) LP) = [γsln]); last first.
        { erewrite take_S_r; [|done]. rewrite drop_app_le; [|by rewrite take_length; lia].
          rewrite drop_ge; [|by rewrite take_length; lia]. clear. simplify_list_eq. done. }
        iApply big_sepL_singleton. iExists _. iFrame "NIγsln Perm". }

      rename LPridx into LPSridx.
      have [γmn LPridx] : is_Some (LP !! ridx) by rewrite lookup_lt_is_Some; lia.
      have [γpmn LPpridx] : is_Some (LP !! (ridx - 1)) by rewrite lookup_lt_is_Some; lia.
      rewrite (_: drop (S lidx) (take (S ridx - 1) LP) = drop (S lidx) (take (ridx - 1) LP) ++ [γpmn]); last first.
      { rewrite (_: S ridx - 1 = S (ridx - 1)); [|lia]. erewrite take_S_r; [|done].
        rewrite drop_app_le; [done|]. rewrite take_length Nat.min_l; [|lia]. lia. }
      iDestruct (big_sepL_snoc with "BIG_rcu") as "[BIG_rcu Inner]".

      iDestruct ("IH" with "[]") as "IH'"; [iPureIntro; lia|].
      iMod ("IH'" $! γmn with "[] γsln←rcu BIG_rcu") as "BIGPerm"; [done|].
      iClear "IH IH'".

      iDestruct ("Inner" $! γmn with "[]") as "H".
      { iPureIntro. rewrite drop_length !take_length !Nat.min_l; [|lia..].
        rewrite (_: lidx + S (ridx - 1 - S lidx) + 1 = ridx); [|lia]. done. }
      iDestruct "H" as (ninfopm ninfom Hγmn) "(#NIγpmn & #NIγmn & γpmn↦rcu & γmn←rcu & [%LASTHγmn _])".
      iDestruct (big_sepL_lookup_acc _ _ (ridx - 1 - S lidx) with "BIGPerm") as "[H BIGPerm]".
      { rewrite lookup_drop (_: S lidx + (ridx - 1 - S lidx) = ridx - 1); [|lia].
        rewrite lookup_take_Some. split; [done|]. lia. }
      iDestruct "H" as (?) "[NIγpmn' Perm]".
      iDestruct (NodeInfo_agree_1 with "NIγpmn NIγpmn'") as %<-. iClear "NIγpmn'".

      iAssert (|==> @{V} (rcu.(RetirePerm) γrdom ninfopm.(node_aid) ∗
        rcu.(RetirePerm) γrdom ninfom.(node_aid)))%I with "[Perm γmn←rcu]" as ">[Perm Perm']".
      { iCombine "Perm γmn←rcu" as "RES". rewrite -view_at_bupd.
        iApply (view_at_mono with "RES"); [done|]. iIntros "[Perm γmn←rcu]".
        iDestruct (rcu.(RcuPointedBy_clean) (length Hγmn - 1) with "Perm γmn←rcu") as "[Perm γmn←rcu]".
        rewrite (_: {[(node_aid ninfopm, length Hγmn - 1)]} ∖ {[(node_aid ninfopm, length Hγmn - 1)]} = ∅); [|set_solver-].
        iMod (rcu.(RcuPointedBy_detach) with "γmn←rcu") as "Perm'". iModIntro. iFrame. }

      iDestruct ("BIGPerm" with "[Perm]") as "BIGPerm".
      { iExists _. iFrame "NIγpmn Perm". }

      iModIntro. rewrite (_: drop (S lidx) (take (S ridx) LP) = drop (S lidx) (take ridx LP) ++ [γmn]); last first.
      { erewrite take_S_r; [|done]. rewrite drop_app_le; [done|]. rewrite take_length. lia. }
      iApply big_sepL_snoc. iFrame "BIGPerm". iExists _. iFrame "NIγmn Perm'". }

    iDestruct (big_sepL_lookup_acc _ _ (ridx - 1 - S lidx) with "BIGPerm") as "[H BIGPerm]".
    { rewrite lookup_drop (_: S lidx + (ridx - 1 - S lidx) = ridx - 1); [|lia].
      rewrite lookup_take_Some. split; [done|]. lia. }
    iDestruct "H" as (?) "[NIγprn' Perm]".
    iDestruct (NodeInfo_agree_1 with "NIγprn NIγprn'") as %<-. iClear "NIγprn'".

    iAssert (@{V} (rcu.(RetirePerm) γrdom ninfopr.(node_aid) ∗
      rcu.(RcuPointedBy) γrdom ninfor.(node_aid) {[ (ninfol.(node_aid), length Hγln) ]}))%I
      with "[Perm γrn←rcu]" as "[Perm γrn←rcu]".
    { iCombine "Perm γrn←rcu" as "RES". iApply (view_at_mono with "RES"); [done|].
      iIntros "[Perm γrn←rcu]".

      destruct (decide ((ninfopr.(node_aid), length Hγprn - 1) = (ninfol.(node_aid), length Hγln))) as [EQ|NEQ].
      { rewrite EQ (_: {[(node_aid ninfol, length Hγln); (node_aid ninfol, length Hγln)]}
                  = {[ (ninfol.(node_aid), length Hγln) ]}); [|set_solver-]. iFrame. }

      iDestruct (rcu.(RcuPointedBy_clean) (length Hγprn - 1) with "Perm γrn←rcu") as "[Perm γrn←rcu]".
      rewrite (_: {[(node_aid ninfopr, length Hγprn - 1); (node_aid ninfol, length Hγln)]} ∖ {[(node_aid ninfopr, (length Hγprn - 1))]}
                = {[ (ninfol.(node_aid), length Hγln) ]}); [|set_solver +NEQ]. iFrame. }

    iDestruct ("BIGPerm" with "[Perm]") as "BIGPerm". { iExists _. iFrame "NIγprn Perm". }
    iModIntro. iExists _. iFrame. iPureIntro. done. }
  iDestruct (rcu.(RcuPointsToSnap_get) (length esl) with "γln↦rcu") as "#◯γln↦rcu".
  { rewrite -EQlenHγln lookup_app_1_eq. done. }

  iModIntro. iExists LPN'.
  iFrame "HkN Hnodes Hγkn Hγr Hγp Hγwl elnf↦γrn BIG_ICE ICEkeyvl ◯γln↦rcu".
  iSplitR "BIGPerm"; last iSplitL; last iSplit.
  - iApply big_sepL_app. iSplitR "HLP2".
    + erewrite take_S_r; [|done]. iApply big_sepL_snoc. iSplitL "HLP1".
      * iApply (big_sepL_impl with "HLP1"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (node' Hnode'). iApply "H". iPureIntro.
        apply lookup_lt_Some in Hn as LTidx.
        rewrite lookup_app_l in Hnode'; [|by rewrite app_length /=; lia].
        rewrite lookup_app_l; [|by rewrite take_length in LTidx; rewrite take_length; lia].

        rewrite (_: take lidx LP ++ [γln] = take (S lidx) LP) in Hnode'; [|by erewrite take_S_r].
        rewrite lookup_take_Some in Hnode'. destruct Hnode' as [Hnode' LTSidx].
        rewrite lookup_take; [done|]. lia.
      * iIntros (node' Hnode').
        rewrite lookup_app_r in Hnode'; [|by rewrite app_length /=].
        rewrite (_: length (take lidx LP) + 1 - length (take lidx LP ++ [γln]) = 0) in Hnode'; [|by rewrite app_length /=; lia].
        rewrite lookup_drop Nat.add_0_r LPridx in Hnode'. inversion Hnode'. subst node'. clear Hnode'.

        repeat iExists _. iFrame "NIγln NIγrn elnf✓eVlnf PBγrn Hγwl'".
        rewrite eVlnfEV. iSplit; [done|]. iSplit; [done|]. rewrite !last_snoc.
        iFrame "BIG_ILCE elnf↪γwm γln↦rcu". rewrite last_snoc !app_length /= Nat.add_sub. iFrame.
        iPureIntro. split_and!; try done. lia.
    + iApply (big_sepL_impl with "HLP2"). iModIntro. iIntros (idx γl Hγl) "H". iIntros (γl' Hγl').
      iApply "H".
      iPureIntro. rewrite lookup_app_r in Hγl'; [|by rewrite take_length; lia].
      rewrite (_: length (take (S lidx) LP) + idx + 1 - length (take (S lidx) LP) = idx + 1)
        in Hγl'; [|lia].
      rewrite lookup_app_r; [|by rewrite take_length; lia].
      rewrite (_: length (take ridx LP) + idx + 1 - length (take ridx LP) = idx + 1); [|lia]. done.
  - iApply (big_sepL_impl with "BIGPerm"). iModIntro. iIntros (idx γn Hidx) "H".
    iDestruct "H" as (?) "[NI Perm]". iDestruct (view_at_elim with "⊒V Perm") as "Perm".
    iExists _. iFrame.
  - iDestruct "SInv" as (????) "(Iγh & NIγh & NIγt & (%Hγh & %Hγt & %EQkeyninfoh & %EQkeyninfot))".
    iExists γh,γt,_,_. iFrame "Iγh NIγh NIγt". iPureIntro. split_and!; try done.
    + rewrite lookup_app_l; [|by rewrite take_length; lia].
      rewrite lookup_take_Some. split; [done|]. lia.
    + rewrite -(take_drop ridx LP) last_app in Hγt. rewrite last_app.
      destruct (last (drop ridx LP)) eqn:Heq; [done|].
      rewrite last_None in Heq. apply (f_equal length) in Heq. rewrite drop_length /= in Heq. lia.
  - iPureIntro. split; [|done]. rewrite /LP_valid. intros node nodeLPN'.
    have nodeLPN : node ∈ LPN by set_solver.
    apply VALLP in nodeLPN.

    rewrite -(take_drop ridx LP) in nodeLPN.
    have [INnode|INnode] : node ∈ take ridx LP ∨ node ∈ drop ridx LP; [set_solver| |set_solver].

    rewrite -(take_drop (S lidx) (take ridx LP)) take_take Nat.min_l in INnode; [|lia].
    have [INnode'|INnode'] : node ∈ take (S lidx) LP ∨ node ∈ drop (S lidx) (take ridx LP) by set_solver.
    + set_solver.
    + apply VALLPN' in INnode'. done.
Qed.

Lemma OmoUBgen_get p γr γk γko γkg γgl γks M q Ek omok GL links gen st lif :
  GL !! gen = Some (γgl, st) →
  lif ∈ links →
  last p = Some lif →
  PathConsistency γr p -∗
  Traversable γko p M -∗
  CE_ShadowedBy γr γkg GL -∗
  OpEdge_connected γr γk γko γkg omok -∗
  OmoAuth γk γks q Ek omok GL.*2 _ -∗
  OmoEview γk M -∗
  ⎡mono_list_auth_own γkg (1/2)%Qp GL⎤ -∗
  ⎡mono_list_lb_own γgl links⎤ -∗
  ⌜ OmoUBgen omok M gen ⌝.
Proof.
  iIntros (GLgen INlif LASTp) "#PATH✓ #T✓ CESB #OEC Mkeyv● #⊒M GL● #links◯".
  iIntros (e eIN).
  iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %MVAL.
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk.

  apply MVAL in eIN as eIN'.
  eapply lookup_omo_surjective in OMO_GOODk as Heidx; [|exact eIN']. clear eIN'.
  destruct Heidx as [eidx Heidx].
  destruct (le_lt_dec (gen_of eidx) gen) as [LEgen|LTgen].
  { iPureIntro. exists eidx. done. }

  (* Assume there is an event in the event view which has larger generation than `gen` *)
  (* Obtain Shadowed-by relation from the invariant and derive contradiction *)
  iDestruct ("OEC" $! e eidx with "[]") as "H"; [done|].
  iDestruct "H" as (????) "(IDX & Hγgl0◯ & %INli & OE)".
  iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %GLeidx.
  iDestruct (big_sepL_lookup with "CESB") as "H"; [exact GLeidx|].
  iDestruct "H" as (????) "([%EQ %LEgen] & #GL'◯ & Hγgl & #SBlinks & #BIG)".
  inversion EQ. subst γgl1 st1. clear EQ.

  rewrite elem_of_list_lookup in INli. destruct INli as [i Hi].
  iDestruct (mono_list_idx_own_get with "Hγgl0◯") as "IDXli"; [exact Hi|].
  iDestruct (mono_list_auth_idx_lookup with "Hγgl IDXli") as %Hi'.
  iDestruct (big_sepL_lookup with "BIG") as "BIG'"; [exact Hi'|].

  iDestruct (mono_list_auth_lb_valid with "GL● GL'◯") as %[_ SubGLGL'].
  have GL'gen : GL' !! gen = Some (γgl, st).
  { eapply prefix_lookup_inv; try done. rewrite lookup_lt_is_Some. lia. }
  iDestruct (big_sepL_lookup _ _ gen with "BIG'") as "H".
  { rewrite lookup_take_Some. split; [|lia]. done. }
  iDestruct "H" as (???) "(%EQ & #Hγgl' & BIG'')". inversion EQ. subst γgl' st'. clear EQ.

  rewrite elem_of_list_lookup in INlif. destruct INlif as [j Hj].
  iDestruct (mono_list_idx_own_get with "links◯") as "IDXlif"; [exact Hj|].
  iDestruct (mono_list_auth_pown_idx_lookup with "Hγgl' IDXlif") as %Hj'.
  iDestruct (big_sepL_lookup with "BIG''") as "SB"; [exact Hj'|].

  (* Derive contradiction using the rule `invalid_traversal` *)
  destruct p as [|x p'] using rev_ind; [done|]. clear IHp'.
  rewrite last_snoc in LASTp. inversion LASTp. subst x. clear LASTp.
  by iDestruct (ShadowedBy_no_reverse_hb with "SB OE ⊒M [] PATH✓ T✓") as %?.
Qed.

Lemma harris_find_post_get V1 V2 genf bstrong p pidx lif γr γni γag γrdom lrdom γk γks γko γkg γrg γh M lb ub keyv np np_next nf ninfof
    omof enf γnf eVnf Mnf ninfoh oloc tvnf Vnf ninfolif γkn kN nodes γp :
  ninfoh.(base_view) ⊑ V1 →
  loc_event_msg eVnf.(omo_event.type) = (#(oloc &ₜ tvnf), Vnf) →
  V1 ⊑ V2 →
  (if decide (ninfof.(node_key) = keyv) then Vnf ⊑ V2 else True) →
  (keyv ≤ ninfof.(node_key))%Z → (* This read should be the last read of next pointer during traversal *)
  (lb < keyv < ub)%Z →
  dom_valid (dom kN) lb ub →
  omo_write_op omof !! genf = Some enf →
  (bstrong = true → tvnf = 0%Z) →
  last p = Some lif →
  @{V1} HLoopInvInternal p pidx γr γni γag γk γko M keyv γrg γrdom lrdom np np_next nf -∗ (* Loop invariant *)
  ⊒V2 -∗
  OmoEview γk M -∗
  SeenEdges γh {[ 0 ]} -∗
  @{V2} SeenEdges γnf {[0]} -∗
  ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ -∗
  (* Resources from main invariant *)
  ReachableInv γr nodes -∗
  PerKeyOmoInv γkn γr kN -∗
  NodesInv γr γkn γp γni γag γrdom lrdom nodes lb ub -∗
  (if decide (ninfof.(node_key) ≠ ub)
  then NodeLinkInv γr γkn γni γag γrdom γnf ninfof lb (omo_write_op omof)
  else LastNodeLinkInv γnf (omo_write_op omof) ninfof.(base_view)) -∗
  ⎡mono_list_lb_own ninfof.(node_γw) (omo_write_op omof)⎤ -∗
  (* Info of cursors (prev, curr) *)
  NodeInfo γr γni γag lif.(node) ninfolif -∗
  ⎡lif.(eid) ↪[ninfolif.(node_γwm)]□ γnf⎤ -∗
  LinkPointsTo γr lif γnf -∗
  (* Info of next edge that we've just read *)
  NodeInfo γr γni γag γnf ninfof -∗
  OmoEinfo γnf enf eVnf -∗
  Matched γko γnf M Mnf -∗
  OmoUB γnf Mnf enf -∗
  @{ninfof.(base_view)} NodeResource γr γni γag γrdom lrdom γnf ninfof -∗
  @{V2} SeenEdges γnf {[ enf ]} -∗
  (* Info of initial node *)
  InitNode γr γh -∗
  NodeInfo γr γni γag γh ninfoh -∗
  (* Conclusion: get `harris_find_post` (persistent) *)
  harris_find_post γr γni γag γk γks γkg γrg γrdom lrdom keyv np nf
    (bool_decide (keyv = ninfof.(node_key)) && bool_decide (tvnf = 0%Z)) M V2 bstrong.
Proof.
  iIntros (LeninfohV1 eVnfEV LeV1V2 LeVnfV2 LEkeyvkeyvf [LTlbkeyv LTkeyvub]).
  iIntros (VALdom Eqgenf Htvnf LASTp) "#LInv@V1 #⊒V2 #⊒M #⊒Mh0 #⊒Mnf0@V2 #keyv↪γ Hγr HkN Hnodes #Linknf
    #Hγwf◯ #NIlif #lif↪γwm #lif↦ₗγnf #NIγnf #enf✓eVnf #M⊢Mnf #UBenf #RESnf #⊒enf@V2 #Iγh #NIγh".
  iDestruct "LInv@V1" as "(PATH✓ & T✓ & INITp & INCkey & LTkeyv & H & CONp & BIGp@V1 & #BIG_GBI@V1 & #BIG_marked)".
  rewrite !view_at_objective_iff.
  iDestruct (view_at_mono_2 _ V2 with "BIG_GBI@V1") as "BIG_GBI@V2"; [done|].
  iDestruct (view_at_elim with "⊒V2 BIG_GBI@V2") as "BIG_GBI". iClear "BIG_GBI@V1 BIG_GBI@V2".
  iDestruct "H" as (?? ninfolip eVlip eVlif tvalip tvalif) "(NIlip & lip✓eVlip & lif✓eVlif &
    (%Hpidx & %LASTp' & %EQlocninfolip & %eVlipEV & %eVlifEV))".
  rewrite LASTp in LASTp'. inversion LASTp'. subst lif0. clear LASTp'.
  iDestruct "LTkeyv" as (??) "[NI [%Hpidx' %LTkeyninfoplifkeyv]]".
  rewrite Hpidx in Hpidx'. inversion Hpidx'. subst lip0. clear Hpidx'.
  iDestruct (NodeInfo_agree_1 with "NIlip NI") as %<-. iClear "NI".
  apply lookup_lt_Some in Hpidx as LTpidx.

  iAssert (SeenEdges lip.(node) {[0]} ∗ ⌜ ninfolip.(base_view) ⊑ V2 ⌝)%I with "[-]" as "[#⊒Mnp %LeninfolipV2]".
  { destruct (decide (pidx = 0)) as [->|NEQpidx].
    - iDestruct "INITp" as (?) "[%Hlih Iγh']".
      rewrite Hpidx in Hlih. inversion Hlih. subst lip. clear Hlih.
      iDestruct (InitNode_agree with "Iγh Iγh'") as %->. iClear "Iγh'".
      iDestruct (NodeInfo_agree_1 with "NIγh NIlip") as %<-. iClear "NIlip".
      iFrame "⊒Mh0". iPureIntro. solve_lat.
    - iAssert (@{ninfolip.(base_view)} SeenEdges lip.(node) {[0]})%I with "[-]" as "#⊒lip@ninfolip".
      { iDestruct (ReachableInv_NodeInfo with "Hγr NIlip") as %lipINnodes.
        iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lipINnodes|].
        iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
        iDestruct (NodeInfo_agree_1 with "NIlip NI") as %<-. iClear "NI".
        rewrite EQlocninfolip in EQloc. subst node.
        iDestruct "RES" as "(_ & H & _)". iFrame "H". }

      have [plip Hppidx] : is_Some (p !! (pidx - 1)).
      { rewrite lookup_lt_is_Some. lia. }
      iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact Hppidx|].
      iDestruct "H" as (eVplip) "(WRplip & plip✓eVplip & ⊒plip@V1 & ⊒eVlip@V1)".
      iEval (rewrite view_at_objective_iff) in "WRplip plip✓eVplip".
      iDestruct "WRplip" as (ninfoplip esl) "(NIplip & Hγw◯ & %plipINesl)".

      iDestruct (ReachableInv_NodeInfo with "Hγr NIplip") as %plipINnodes.
      iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact plipINnodes|].
      iDestruct "H" as (pnp ??????) "(_ & _ & _ & NI & _ & Hγw & _ & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIplip NI") as %<-. iClear "NI".

      rewrite elem_of_list_lookup in plipINesl.
      destruct plipINesl as [gen Hgen].
      iDestruct (mono_list_idx_own_get gen with "Hγw◯") as "IDX"; [done|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

      iDestruct ("CONp" $! (pidx - 1)%nat with "[]") as "H".
      { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }
      iDestruct "H" as (?) "(NI & plip↪γwm & (%&%&%& plip✓eVplip' & %eVplipEV))".
      iDestruct (NodeInfo_agree_1 with "NIplip NI") as %<-. iClear "NI".
      iDestruct (OmoEinfo_agree with "plip✓eVplip plip✓eVplip'") as %<-. iClear "plip✓eVplip'".

      destruct (decide (ninfoplip.(node_key) ≠ ub)) as [CASEninfoplipub|CASEninfoplipub]; last first.
      { iExFalso.
        iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
        rewrite Hwr in Hgen'. destruct gen; [|done]. inversion Hgen'.
        iDestruct (OmoEinfo_agree with "plip✓eVplip EINFO") as %<-. iClear "EINFO".
        rewrite EV in eVplipEV. inversion eVplipEV. }

      iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen'|].
      iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & plip↪γwm' & NIlip' & _ & _ & _ & [%Le _] & _)".
      iDestruct (OmoEinfo_agree with "plip✓eVplip EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVplipEV. inversion eVplipEV. subst node' tval0. clear eVplipEV.
      iDestruct (ghost_map_elem_agree with "plip↪γwm plip↪γwm'") as %<-. iClear "plip↪γwm'".
      iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".

      iEval (rewrite EV /= view_at_unfold monPred_at_in) in "⊒eVlip@V1".
      iDestruct "⊒eVlip@V1" as %LeVmV1.
      iDestruct (view_at_mono_2 _ V2 with "⊒lip@ninfolip") as "⊒lip@V2"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V2 ⊒lip@V2") as "⊒lip".
      iFrame "⊒lip". iPureIntro. solve_lat. }

  iAssert (⌜ ninfof.(base_view) ⊑ V2 ⌝)%I with "[-]" as %LeninfofV2.
  { rewrite last_lookup' in LASTp.

    iEval (rewrite big_sepL_lookup; [|exact LASTp]) in "BIGp@V1".
    iDestruct "BIGp@V1" as (?) "(WR & EINFO & _ & ⊒eVlf@V1)". rewrite !view_at_objective_iff.
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    iDestruct "WR" as (??) "(NIlif' & Hγw◯ & %lifIN)".
    iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".
    iDestruct (ReachableInv_NodeInfo with "Hγr NIlif") as %lifINnodes.

    iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lifINnodes|].
    iDestruct "H" as (???????) "(_ & _ & _ & #NIlif' & [%EQlocninfolif _] & Hγw & _ & #Link & _)".
    iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".

    rewrite elem_of_list_lookup in lifIN. destruct lifIN as [i Hi].
    iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
    iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.

    iClear "Linknf".
    destruct (decide (ninfolif.(node_key) = ub)) as [EQkeyninfolifub|NEQkeyninfolifub].
    { rewrite decide_False; [|lia]. iDestruct "Link" as (?) "[EINFO [%Hwr' %EV]]".
      rewrite Hwr' in Hi'. destruct i; [|done]. inversion Hi'.
      iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlifEV. inversion eVlifEV. }
    rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hi'|].
    iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & lif↪γwm' & NIγnf' & _ & _ & _ & [%LE _] & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVlifEV. inversion eVlifEV. subst node' tval. clear eVlifEV.
    iDestruct (ghost_map_elem_agree with "lif↪γwm lif↪γwm'") as %<-. iClear "lif↪γwm'".
    iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".

    iDestruct (view_at_unfold with "⊒eVlf@V1") as "⊒eVlf@V1'".
    rewrite monPred_at_in. iDestruct "⊒eVlf@V1'" as %LeVmV1. rewrite EV /= in LeVmV1.

    iPureIntro. clear -LE LeVmV1 LeV1V2. solve_lat. }

  iAssert (rcu.(GuardedBlockInfo) γrdom γrg np ninfolip.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
    with "[-]" as "#GBIlip".
  { iDestruct (big_sepL_lookup with "BIG_GBI") as "H"; [exact Hpidx|].
    iDestruct "H" as (?) "(NI & _ & GBI & _)".
    iDestruct (NodeInfo_agree_1 with "NIlip NI") as %<-. iClear "NI".
    rewrite EQlocninfolip. iFrame "GBI". }

  iAssert (⌜ ninfof.(node_loc) = nf ⌝)%I with "[-]" as %EQlocninfof.
  { iDestruct (ReachableInv_NodeInfo with "Hγr NIlif") as %lifINnodes.
    iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lifINnodes|].
    iDestruct "H" as (n ??????) "(_ & _ & _ & NI & [%EQloc _] & Hγw & _ & #Link & _)".
    iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".

    rewrite last_lookup' in LASTp.
    iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact LASTp|].
    iDestruct "H" as (?) "[(%&%& NI & Hγw◯ & %lifIN) _]". clear eVl.
    iEval (rewrite view_at_objective_iff) in "NI Hγw◯".
    iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".
    rewrite elem_of_list_lookup in lifIN. destruct lifIN as [gen Hgen].
    iDestruct (mono_list_idx_own_get gen with "Hγw◯") as "IDX"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

    destruct (decide (ninfolif.(node_key) ≠ ub)) as [CONDninfolifub|CONDninfolifub]; last first.
    { iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Hgen'. destruct gen; [|done]. inversion Hgen'.
      iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlifEV. inversion eVlifEV. }

    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen'|].
    iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & lif↪γwm' & NIγnf' & <- & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    iDestruct (ghost_map_elem_agree with "lif↪γwm lif↪γwm'") as %<-. iClear "lif↪γwm'".
    iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".
    rewrite EV in eVlifEV. inversion eVlifEV. iPureIntro. done. }

  iAssert (rcu.(GuardedBlockInfo) γrdom γrg nf ninfof.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
    with "[-]" as "#GBIγnf".
  { rewrite last_lookup' in LASTp.
    iDestruct (big_sepL_lookup with "BIG_GBI") as "H"; [exact LASTp|].
    iDestruct "H" as (?) "(NI & _ & _ & (%&%& lif↪γwm' & NI' & _ & GBI))".
    iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".
    iDestruct (ghost_map_elem_agree with "lif↪γwm lif↪γwm'") as %<-. iClear "lif↪γwm'".
    iDestruct (NodeInfo_agree_1 with "NIγnf NI'") as %<-. iClear "NI'".
    rewrite EQlocninfof. iFrame "GBI". }

  destruct (decide (ninfof.(node_key) = keyv)) as [EQkeyvfkeyv|NEQkeyvfkeyv].
  - rewrite bool_decide_true; [|done]. rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Linknf") as "H"; [exact Eqgenf|].
    iDestruct "H" as (??????) "(EINFO & #⊒Mnf@Vnf & [%EV _] & _ & _ & _ & _ & _ & _ & _ & ICE & _)".
    iDestruct (OmoEinfo_agree with "enf✓eVnf EINFO") as %<-. iClear "EINFO".
    rewrite eVnfEV in EV. inversion EV. subst oloc tval Vm. clear EV.
    rewrite decide_False; [|lia].

    destruct (decide (tvnf = 0%Z)) as [->|NEQtvnf].
    + clear Htvnf.
      iDestruct "ICE" as (Vk) "[ICE %LeVkVnf]".
      have LeVkV2 : Vk ⊑ V2 by solve_lat.

      iDestruct "ICE" as (??????) "(keyv↪γ' & IDXγkg & links◯ & %INel)".
      rewrite EQkeyvfkeyv.
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
      inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

      have keyvkN : keyv ∈ dom kN by apply VALdom.
      rewrite elem_of_dom in keyvkN. destruct keyvkN as [x Hx].
      iDestruct (big_sepM_lookup with "HkN") as "H"; [exact Hx|].
      iDestruct "H" as (???? Ek omok ESk ?) "(%EQx & #keyv↪γ' & Mkeyv● & OEI & %COND_ES & GL● &
        CESB & OPC)". subst x.
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
      inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

      iDestruct (OmoSnapStates_get with "Mkeyv●") as "#Mkeyv◯".
      iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
      iDestruct (mono_list_auth_idx_lookup with "GL● IDXγkg") as %GLgenkf.

      iDestruct (OmoUBgen_get (p ++ [Link γnf enf]) with "[] [] CESB OPC Mkeyv● ⊒M GL● links◯") as %UBgenkf.
      { done. } { done. } { by rewrite last_snoc. }
      { iApply (PathConsistency_snoc _ _ (Link γnf enf) with "PATH✓ lif↦ₗγnf"). done. }
      { iApply big_sepL_snoc. iFrame "T✓". iExists _. iFrame "M⊢Mnf UBenf". }

      iExists _,_,ninfof.(gen_no). do 3 iExists _. iExists (Link γnf enf),_,_,_.
      iFrame "Mkeyv◯ GL◯ links◯ GBIlip GBIγnf". iSplitR; last iSplitR.
      * iDestruct "RESnf" as "[NINIT _]". iFrame "NINIT ⊒enf@V2".
      * iPureIntro. split_and!; try done. rewrite list_lookup_fmap GLgenkf. done.
      * iDestruct (view_at_elim with "⊒V2 ⊒Mnf0@V2") as "⊒Mnf0".
        repeat iExists _. iFrame "NIγnf ⊒Mnf0".
        iSplit; [done|]. repeat iExists _. iFrame "NIlip ⊒Mnp".
        iPureIntro. split_and!; try done.
    + iDestruct "ICE" as (Vk) "[ICE %LeVkVnf]".
      have LeVkV2 : Vk ⊑ V2 by solve_lat.

      iDestruct "ICE" as (??????) "(keyv↪γ' & IDXγkg & links◯ & %INel)".
      rewrite EQkeyvfkeyv.
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
      inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

      have keyvkN : keyv ∈ dom kN by apply VALdom.
      rewrite elem_of_dom in keyvkN. destruct keyvkN as [x Hx].
      iDestruct (big_sepM_lookup with "HkN") as "H"; [exact Hx|].
      iDestruct "H" as (???? Ek omok ESk ?) "(%EQx & #keyv↪γ' & Mkeyv● & OEI & %COND_ES & GL● &
        CESB & OPC)". subst x.
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
      inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

      iDestruct (OmoSnapStates_get with "Mkeyv●") as "#Mkeyv◯".
      iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
      iDestruct (mono_list_auth_idx_lookup with "GL● IDXγkg") as %GLgenkf.

      iDestruct (OmoUBgen_get (p ++ [Link γnf enf]) with "[] [] CESB OPC Mkeyv● ⊒M GL● links◯") as %UBgenkf.
      { done. } { done. } { by rewrite last_snoc. }
      { iApply (PathConsistency_snoc _ _ (Link γnf enf) with "PATH✓ lif↦ₗγnf"). done. }
      { iApply big_sepL_snoc. iFrame "T✓". iExists _. iFrame "M⊢Mnf UBenf". }

      iExists _,_,(ninfof.(gen_no) + 1). do 3 iExists _. iExists (Link γnf enf),_,_,_.
      iFrame "Mkeyv◯ GL◯ links◯ GBIlip GBIγnf". iSplitR; last iSplitR.
      * iDestruct "RESnf" as "[NINIT _]". iFrame "NINIT ⊒enf@V2".
      * iPureIntro. split_and!; try done.
        -- rewrite list_lookup_fmap GLgenkf bool_decide_false; [|lia]. done.
        -- rewrite bool_decide_false; [|lia]. done.
      * iDestruct (view_at_elim with "⊒V2 ⊒Mnf0@V2") as "⊒Mnf0".
        rewrite bool_decide_false; [|lia]. simpl. destruct bstrong; [|done].
        repeat iExists _. iFrame "⊒Mnf0@V2 ⊒Mnp NIlip NIγnf".
        iPureIntro. split_and!; try done. lia.
  - rewrite bool_decide_false; [|done].

    set p' := p ++ [Link γnf enf].
    iAssert (∃ cidx lic lisc ninfoc ninfosc,
      NodeInfo γr γni γag lic.(node) ninfoc ∗ NodeInfo γr γni γag lisc.(node) ninfosc ∗
      ⌜ pidx ≤ cidx ∧ p' !! cidx = Some lic ∧ p' !! (cidx + 1)%nat = Some lisc
      ∧ (ninfoc.(node_key) ≤ keyv < ninfosc.(node_key))%Z ⌝)%I with "[-]" as "#H".
    { iAssert (
          (∃ cidx lic lisc ninfoc ninfosc,
            NodeInfo γr γni γag lic.(node) ninfoc ∗ NodeInfo γr γni γag lisc.(node) ninfosc ∗
            ⌜ pidx ≤ cidx ∧ p !! cidx = Some lic ∧ p !! (cidx + 1)%nat = Some lisc
            ∧ (ninfoc.(node_key) ≤ keyv < ninfosc.(node_key))%Z ⌝)
        ∨ (∃ lif ninfolif,
            NodeInfo γr γni γag lif.(node) ninfolif ∗
            ⌜ last p = Some lif ∧ (ninfolif.(node_key) ≤ keyv)%Z ⌝))%I
        with "[]" as "#CASE".
      { iDestruct "INCkey" as "-#INCkey". iDestruct "NIlip" as "-#NIlip". iClear "#".
        iDestruct "INCkey" as "#INCkey". iDestruct "NIlip" as "#NIlip".
        clear LASTp lif ninfolif LTpidx.

        iInduction p as [|lin p] "IH" using rev_ind; [done|].
        apply lookup_lt_Some in Hpidx as LTpidx. rewrite app_length /= in LTpidx.
        destruct (decide (pidx = length p)) as [->|NEQpidx].
        { iClear "IH". rewrite lookup_app_1_eq in Hpidx. inversion Hpidx. subst lin. clear Hpidx.
          iRight. repeat iExists _. iFrame "NIlip". iPureIntro.
          rewrite last_snoc. split; [done|]. lia. }

        rewrite lookup_app_1_ne in Hpidx; [|done].
        iDestruct ("IH" with "[] []") as "CASE"; [done|..].
        { iModIntro. iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
          apply lookup_lt_Some in Hlj as LTj.
          iApply ("INCkey" $! i j). iPureIntro.
          rewrite !lookup_app_l; [|lia..]. split_and!; try done. }
        iClear "IH". iDestruct "CASE" as "[CASE|CASE]".
        - iDestruct "CASE" as (?????) "(NIlic & NIlisc & (%LEpidxcidx & %Hcidx & %HScidx & %CONDkeyv))".
          apply lookup_lt_Some in HScidx as LTScidx.
          iLeft. iExists cidx,lic,lisc,_,_. iFrame "NIlic NIlisc".
          iPureIntro. rewrite !lookup_app_l; [|lia..]. split_and!; try done; lia.
        - iDestruct "CASE" as (??) "[NIlif [%LASTp %LEninfolifkeyv]]".
          rewrite last_lookup' in LASTp. apply lookup_lt_Some in LASTp as LTp.
          iDestruct ("INCkey" $! (length p - 1) (length p) with "[]") as "H".
          { iPureIntro. rewrite lookup_app_1_eq lookup_app_l; [|lia]. split_and!; try done. }
          iDestruct "H" as (? ninfolin) "(NIlif' & NIlin & %LTkeyninfolifninfolin)".
          iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".

          destruct (decide (keyv < ninfolin.(node_key))%Z) as [LTkeyv|NLTkeyv].
          + iLeft. iExists (length p - 1),lif,lin,_,_. iFrame "NIlif NIlin". iPureIntro.
            rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq lookup_app_l; [|lia].
            split_and!; try done. lia.
          + iRight. repeat iExists _. iFrame "NIlin". iPureIntro.
            rewrite last_snoc. split; [done|]. lia. }

      iDestruct "CASE" as "[CASE|CASE]".
      - iDestruct "CASE" as (?????) "(NIlic & NIlisc & (%LEpidxcidx & %Hcidx & %HScidx & %CONDkeyv))".
        apply lookup_lt_Some in HScidx as LTScidx.
        iExists cidx,lic,lisc,_,_. iFrame "NIlic NIlisc". iPureIntro.
        rewrite !lookup_app_l; [|lia..]. split_and!; try done; lia.
      - iDestruct "CASE" as (??) "[NIlif' [%LASTp' %CONDkeyv]]".
        rewrite LASTp in LASTp'. inversion LASTp'. subst lif0. clear LASTp'.
        iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".

        rewrite last_lookup' in LASTp.
        iExists (length p - 1),lif,(Link γnf enf),_,_. iFrame "NIlif NIγnf".
        iPureIntro. rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq lookup_app_l; [|lia].
        split_and!; try done; lia. }
    iDestruct "H" as (?????) "(NIlic & NIlisc & (%LEpidxcidx & %Hcidx & %HScidx & %CONDkeyv))".
    apply lookup_lt_Some in HScidx as LTScidx. rewrite app_length /= in LTScidx.

    iAssert (⌜ ninfoc.(base_view) ⊑ V2 ⌝)%I with "[-]" as %LeninfocV2.
    { rewrite lookup_app_l in Hcidx; [|lia].
      destruct (decide (cidx = 0)) as [->|NEQcidx].
      - iDestruct "INITp" as (?) "[%Hlih Iγh']".
        rewrite Hcidx in Hlih. inversion Hlih. subst lic. clear Hlih.
        iDestruct (InitNode_agree with "Iγh Iγh'") as %->. iClear "Iγh'".
        iDestruct (NodeInfo_agree_1 with "NIγh NIlic") as %<-. iClear "NIlic".
        iPureIntro. solve_lat.
      - have [lipc Hlipc] : is_Some (p !! (cidx - 1)).
        { rewrite lookup_lt_is_Some. lia. }
        iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact Hlipc|].
        iDestruct "H" as (eVlipc) "(WRlipc & lipc✓eVlipc & _ & ⊒eVlipc@V1)".
        iEval (rewrite view_at_objective_iff) in "WRlipc lipc✓eVlipc".
        iDestruct ("CONp" $! (cidx - 1) with "[]") as "H".
        { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }
        iDestruct "H" as (ninfolipc) "(NIlipc & lipc↪γwm & (%&%&%& EINFO & %eVlipcEV))".
        iDestruct (OmoEinfo_agree with "lipc✓eVlipc EINFO") as %<-. iClear "EINFO".

        iDestruct (ReachableInv_NodeInfo with "Hγr NIlipc") as %lipcINnodes.
        iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lipcINnodes|].
        iDestruct "H" as (npc ??????) "(_ & _ & _ & NI & [%EQloc _] & Hγw & _ & #Link & _)".
        iDestruct (NodeInfo_agree_1 with "NIlipc NI") as %<-. iClear "NI".

        iDestruct "WRlipc" as (??) "(NI & Hγw◯ & %lipcIN)".
        iDestruct (NodeInfo_agree_1 with "NIlipc NI") as %<-. iClear "NI".
        rewrite elem_of_list_lookup in lipcIN. destruct lipcIN as [gen Hgen].
        iDestruct (mono_list_idx_own_get gen with "Hγw◯") as "IDX"; [done|].
        iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

        destruct (decide (ninfolipc.(node_key) ≠ ub)) as [CONDninfolipcub|CONDninfolipcub]; last first.
        { iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
          rewrite Hwr in Hgen'. destruct gen; [|done]. inversion Hgen'.
          iDestruct (OmoEinfo_agree with "lipc✓eVlipc EINFO") as %<-. iClear "EINFO".
          rewrite EV in eVlipcEV. inversion eVlipcEV. }

        iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen'|].
        iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & lipc↪γwm' & NIlic' & _ & _ & _ & [%Le _] & _)".
        iDestruct (OmoEinfo_agree with "lipc✓eVlipc EINFO") as %<-. iClear "EINFO".
        rewrite EV in eVlipcEV. inversion eVlipcEV. subst node' tval0. clear eVlipcEV.
        iEval (rewrite EV /= view_at_unfold monPred_at_in) in "⊒eVlipc@V1".
        iDestruct "⊒eVlipc@V1" as %LeVmV1.
        iDestruct (ghost_map_elem_agree with "lipc↪γwm lipc↪γwm'") as %<-. iClear "lipc↪γwm'".
        iDestruct (NodeInfo_agree_1 with "NIlic NIlic'") as %<-. iClear "NIlic'".
        iPureIntro. solve_lat. }

    (* Prove that `lic` is associated with a generation with abstract state `false` *)
    iAssert (∃ gen Vkgen,
      IsCE γkn lic.(node) lic.(eid) keyv gen (false, Vkgen) ∗ ⌜ Vkgen ⊑ V2 ⌝ ∗
      @{V2} (NodeInit γr lic.(node) ∗ SeenEdges lic.(node) {[lic.(eid)]}))%I
      with "[-]" as (gen Vkgen) "(#ICE & %LeVkgenV2 & #Seen@V2)".
    { iClear "Linknf".
      iDestruct (ReachableInv_NodeInfo with "Hγr NIlic") as %licINnodes.
      iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact licINnodes|].
      iDestruct "H" as (nc ??????) "(_ & _ & _ & #NI & [%EQlocninfolic _] & Hγw & #RES@ninfoc & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIlic NI") as %<-. iClear "NI".
      iDestruct (view_at_mono_2 _ V2 with "RES@ninfoc") as "RES@V2"; [solve_lat|].

      iAssert (@{V2} (NodeInit γr lic.(node) ∗ SeenEdges lic.(node) {[lic.(eid)]}))%I
        with "[-]" as "#Seen@V2".
      { iDestruct "RES@V2" as "[INITlic@V2 _]". iFrame "INITlic@V2".
        rewrite lookup_app_l in Hcidx; [|lia].
        iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact Hcidx|].
        iDestruct "H" as (?) "(_ & _ & Seen & _)". iFrame "Seen". }

      iAssert (∃ eVlic nlic tvalic gen,
        OmoEinfo lic.(node) lic.(eid) eVlic ∗ ⎡lic.(eid) ↪[ninfoc.(node_γwm)]□ lisc.(node)⎤ ∗
        ⎡mono_list_idx_own ninfoc.(node_γw) gen lic.(eid)⎤ ∗
        ⌜ (loc_event_msg eVlic.(omo_event.type)).1 = #(Some nlic &ₜ tvalic) ⌝)%I
        with "[-]" as (????)"(#lic✓eVlic & #lic↪γwm & #IDXgen & %eVlicEV)".
      { destruct (decide (cidx = length p - 1)) as [->|NEQcidx].
        - rewrite Nat.sub_add in HScidx; [|lia]. rewrite lookup_app_1_eq in HScidx.
          inversion HScidx. subst lisc. clear HScidx.
          rewrite lookup_app_l in Hcidx; [|lia]. rewrite -last_lookup' LASTp in Hcidx.
          inversion Hcidx. subst lic. clear Hcidx.
          iDestruct (NodeInfo_agree_1 with "NIlif NIlic") as %<-. iClear "NIlic".
          iDestruct (NodeInfo_agree_1 with "NIγnf NIlisc") as %<-. iClear "NIlisc".

          rewrite last_lookup' in LASTp.
          iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact LASTp|].
          iDestruct "H" as (?) "[WRlif _]". clear eVl.
          iEval (rewrite view_at_objective_iff) in "WRlif".
          iDestruct "WRlif" as (??) "(NI & Hγw◯ & %lifIN)".
          iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".
          rewrite elem_of_list_lookup in lifIN. destruct lifIN as [gen Hgen].
          iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [done|].

          repeat iExists _. iFrame "lif✓eVlif lif↪γwm IDX". iPureIntro. rewrite eVlifEV. done.
        - rewrite !lookup_app_l in Hcidx HScidx; [|lia..].
          iDestruct ("CONp" $! cidx with "[]") as "H"; [done|].
          iDestruct "H" as (?) "(NIlic' & lic↪γwm & (%&%&%& EINFO & %EV))".
          iDestruct (NodeInfo_agree_1 with "NIlic NIlic'") as %<-. iClear "NIlic'".

          iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact Hcidx|].
          iDestruct "H" as (?) "[WRlic _]". clear eVl0.
          iEval (rewrite view_at_objective_iff) in "WRlic".
          iDestruct "WRlic" as (??) "(NI & Hγw◯ & %licIN)".
          iDestruct (NodeInfo_agree_1 with "NIlic NI") as %<-. iClear "NI".
          rewrite elem_of_list_lookup in licIN. destruct licIN as [gen Hgen].
          iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [done|].

          repeat iExists _. iFrame "EINFO lic↪γwm IDX". iPureIntro. done. }

      iDestruct (mono_list_auth_idx_lookup with "Hγw IDXgen") as %Hgen.
      destruct (decide (ninfoc.(node_key) ≠ ub)) as [CONDninfocub|CONDninfocub]; last first.
      { iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
        rewrite Hwr in Hgen. destruct gen; [|done]. inversion Hgen.
        iDestruct (OmoEinfo_agree with "lic✓eVlic EINFO") as %<-. iClear "EINFO".
        rewrite EV in eVlicEV. inversion eVlicEV. }

      iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen|].
      iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & lic↪γwm' & NIlisc' & _ & _ & _ & _ & ICE & BIGICE)".
      iDestruct (OmoEinfo_agree with "lic✓eVlic EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlicEV. inversion eVlicEV. subst node' tval. clear eVlicEV.
      rename EV into eVlicEV.
      iDestruct (ghost_map_elem_agree with "lic↪γwm lic↪γwm'") as %<-. iClear "lic↪γwm'".
      iDestruct (NodeInfo_agree_1 with "NIlisc NIlisc'") as %<-. iClear "NIlisc'".

      destruct (decide (ninfoc.(node_key) = keyv)) as [EQninfockeyv|NEQninfockeyv].
      - (* Prove that `lic.(node)` is logically deleted *)
        rewrite lookup_app_l in Hcidx; [|lia].
        destruct (decide (cidx = pidx)) as [->|NEQcidxpidx].
        { (* Contradiction *)
          rewrite Hpidx in Hcidx. inversion Hcidx. subst lic. clear Hcidx.
          iDestruct (NodeInfo_agree_1 with "NIlip NIlic") as %<-. iClear "NIlic". lia. }

        iDestruct (big_sepL_lookup _ _ (cidx - S pidx) with "BIG_marked") as "H".
        { rewrite lookup_drop (_: S pidx + (cidx - S pidx) = cidx); [|lia]. done. }
        iDestruct "H" as (??) "[EINFO %EV]".
        iDestruct (OmoEinfo_agree with "lic✓eVlic EINFO") as %<-. iClear "EINFO".
        rewrite eVlicEV in EV. inversion EV. subst n tvalic. clear EV.

        iEval (rewrite decide_False; [|lia]) in "ICE".
        iDestruct "ICE" as (Vk) "[ICE %LeVkVm]".
        iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact Hcidx|].
        iDestruct "H" as (?) "(_ & EINFO & _ & ⊒eVlic@V1)".
        iEval (rewrite view_at_objective_iff) in "EINFO".
        iDestruct (OmoEinfo_agree with "lic✓eVlic EINFO") as %<-. iClear "EINFO".
        iEval (rewrite eVlicEV /= view_at_unfold monPred_at_in) in "⊒eVlic@V1".
        iDestruct "⊒eVlic@V1" as %LeVmV1.

        rewrite EQninfockeyv. repeat iExists _. iFrame "ICE Seen@V2".
        iPureIntro. solve_lat.
      - iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyv - (ninfoc.(node_key) + 1))) with "BIGICE") as "H".
        { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
          rewrite (_: Z.to_nat (keyv - (node_key ninfoc + 1)) + (node_key ninfoc + 1) = keyv)%Z; [|lia]. done. }
        iDestruct "H" as (gen' Vk) "[ICE' %LeVkVm]".

        rewrite lookup_app_l in Hcidx; [|lia].
        iDestruct (big_sepL_lookup_obj with "BIGp@V1") as "H"; [exact Hcidx|].
        iDestruct "H" as (?) "(_ & EINFO & _ & ⊒eVlic@V1)".
        iEval (rewrite view_at_objective_iff) in "EINFO".
        iDestruct (OmoEinfo_agree with "lic✓eVlic EINFO") as %<-. iClear "EINFO".
        iEval (rewrite eVlicEV /= view_at_unfold monPred_at_in) in "⊒eVlic@V1".
        iDestruct "⊒eVlic@V1" as %LeVmV1.

        repeat iExists _. iFrame "ICE' Seen@V2".
        iPureIntro. solve_lat. }

    iDestruct "ICE" as (??????) "(keyv↪γ' & IDXγkg & links◯ & %INel)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

    have keyvkN : keyv ∈ dom kN by apply VALdom.
    rewrite elem_of_dom in keyvkN. destruct keyvkN as [x Hx].
    iDestruct (big_sepM_lookup with "HkN") as "H"; [exact Hx|].
    iDestruct "H" as (???? Ek omok ESk ?) "(%EQx & #keyv↪γ' & Mkeyv● & OEI & %COND_ES & GL● &
      CESB & OPC)". subst x.
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

    iDestruct (OmoSnapStates_get with "Mkeyv●") as "#Mkeyv◯".
    iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
    iDestruct (mono_list_auth_idx_lookup with "GL● IDXγkg") as %GLgen.
    iDestruct (OmoUBgen_get (take (S cidx) p) with "[] [] CESB OPC Mkeyv● ⊒M GL● links◯") as %UBgen; [done|done|..].
    { rewrite lookup_app_l in Hcidx; [|lia]. erewrite take_S_r; [|done]. rewrite last_snoc. by destruct lic. }
    { iApply (PathConsistency_mono with "PATH✓"); [apply prefix_take|].
      unfold not. intros H. apply (f_equal length) in H. rewrite /= take_length in H. lia. }
    { iDestruct "T✓" as "-#T✓". iClear "#". rewrite -{1}(take_drop (S cidx) p).
      iDestruct (big_sepL_app with "T✓") as "[H _]". iFrame "H". }

    simpl. repeat iExists _. iFrame "Mkeyv◯ GL◯ links◯ Seen@V2 GBIlip GBIγnf". iSplit.
    { iPureIntro. split_and!; try done.
      - rewrite list_lookup_fmap GLgen. done.
      - destruct lic. done. }

    destruct bstrong; [|done]. iExists lip.(node),γnf,_,_.
    iFrame "NIlip NIγnf ⊒Mnp ⊒Mnf0@V2". iPureIntro.
    split_and!; try done. lia.
Qed.

Lemma SeenEdges_post_get γn iM el en (eV : omo_event loc_event) M V :
  (* Resources from postcondition of atomic operations *)
  OmoUB γn iM el -∗
  @{V} OmoEview γn ({[en]} ∪ iM) -∗
  OmoEinfo γn en eV -∗
  (* Internal condition in SeenEdges *)
  ([∗ set] e ∈ M, ∃ e', OmoEq γn e e' ∗ ⌜ e' ∈ iM ⌝) -∗
  (* Result: we get equivalent result for `SeenEdges` *)
  OmoUB γn M el ∗ @{V} SeenEdges γn ({[en]} ∪ M).
Proof.
  iIntros "#UB #⊒eniM@V #en✓eV #BIG". iSplit.
  - iApply big_sepS_forall. iIntros (e eIN).
    iDestruct (big_sepS_elem_of with "BIG") as "H"; [exact eIN|].
    iDestruct "H" as (e') "[e=e' %e'IN]".
    iDestruct (big_sepS_elem_of with "UB") as "e'≤el"; [exact e'IN|].
    iApply (OmoEq_Le_trans with "e=e' e'≤el").
  - iExists _. iFrame "⊒eniM@V". iApply view_at_objective_iff.
    iApply big_sepS_forall. iIntros (e eIN).
    rewrite elem_of_union elem_of_singleton in eIN.
    destruct eIN as [-> | eIN].
    + iExists en. iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "en✓eV").
    + iDestruct (big_sepS_elem_of with "BIG") as "H"; [exact eIN|].
      iDestruct "H" as (e') "[e=e' %e'IN]".
      iExists e'. iFrame "e=e'". iPureIntro. set_solver +e'IN.
Qed.

End Harris_def_lemma.
