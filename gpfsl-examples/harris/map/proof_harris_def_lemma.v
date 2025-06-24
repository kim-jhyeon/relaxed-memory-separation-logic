From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.harris.map Require Import code_harris_operations spec_harris.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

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
  #[global] harris_latest_pathG :: ghost_mapG Σ loc nat;
  #[global] harris_writesG :: mono_listG event_id Σ;
  #[global] harris_agreeG :: inG Σ (agreeR
    (prodO (prodO (prodO (prodO (prodO gnameO gnameO) gnameO) gnameO) ZO) ZO));
  #[global] harris_node_uniq :: ghost_mapG Σ loc gname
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
  ghost_mapΣ loc nat;
  mono_listΣ event_id;
  GFunctor (agreeR (prodO (prodO (prodO (prodO (prodO gnameO gnameO) gnameO) gnameO) ZO) ZO));
  ghost_mapΣ loc gname
].

Global Instance subG_harrisΣ {Σ} : subG harrisΣ Σ → harrisG Σ.
Proof. solve_inG. Qed.

Section Harris_def_lemma.
Context `{!noprolG Σ, !atomicG Σ, !harrisG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γko : gname) (lb ub keyv dval : Z) (l node : loc)
  (nodes : gset gname)
  (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname * gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history harris_event) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state))
  (OL : list ((Z * (gname * gname * (history harris_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname).

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Definition harrisN (N : namespace) := N .@ "harris".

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

Definition NodeTracked' γr γgn γn n : vProp :=
  NodeTracked γr γn n ∗ ⎡n ↪[γgn]□ γn⎤.

Lemma NodeTracked'_agree_1 γr γgn γn n n' :
  NodeTracked' γr γgn γn n -∗ NodeTracked' γr γgn γn n' -∗ ⌜ n = n' ⌝.
Proof.
  iIntros "[H1 H1'] [H2 H2']".
  by iDestruct (NodeTracked_agree with "H1 H2") as %<-.
Qed.

Lemma NodeTracked'_agree_2 γr γgn γn γn' n :
  NodeTracked' γr γgn γn n -∗ NodeTracked' γr γgn γn' n -∗ ⌜ γn = γn' ⌝.
Proof.
  iIntros "[H1 H1'] [H2 H2']".
  by iDestruct (ghost_map_elem_agree with "H1' H2'") as %<-.
Qed.

Lemma ReachableInv_NodeTracked' γr γgn γn n nodes :
  ReachableInv γr nodes -∗
  NodeTracked' γr γgn γn n -∗
  ⌜ γn ∈ nodes ⌝.
Proof.
  iIntros "H1 [H2 _]".
  by iApply (ReachableInv_NodeTracked with "H1 H2").
Qed.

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
Definition NodeLinkInv γr γkn γgn γl γw lb (esl : list event_id) keyv dval genk Vk : vProp :=
  [∗ list] genl↦el ∈ esl,
    ∃ eVl node' tval Vm γl' keyv' dval' Vk',
      OmoEinfo γl el eVl ∗ @{Vm} OmoEview γl {[el]} ∗
      ⌜ loc_event_msg eVl.(type) = (#((Some node') &ₜ tval), Vm) ∧ (tval = 0%Z ∨ tval = 1%Z) ⌝ ∗

      (* Each node can have at most one marked outgoing edge.
         And such edge should be the latest.
         This condition is asserted by the following:
           Edge in the previous timestamp should be unmarked. *)
      match genl with
      | 0 => ⌜ tval = 0%Z ∧ Vm = Vk ⌝ (* initial message should be unmarked *)
      | S genl' => ∃ e' eVl' node'',
              ⎡mono_list_idx_own γw genl' e'⎤ ∗
              OmoEinfo γl e' eVl' ∗
              ⌜ (* Previous message should be unmarked ("_ &ₜ 0") *)
                (loc_event_msg eVl'.(type)).1 = #((Some node'') &ₜ 0) ⌝
      end ∗

      meta (node' >> 1) nroot (keyv', dval', Vk') ∗
      NodeTracked' γr γgn γl' node' ∗

      (* We have `LinkPointsTo` resource for each edge
         (i.e. each edge is tracked by "pointed-by-edges" assertion) *)
      LinkPointsTo γr (Link γl el) γl' ∗

      ⌜ (* Reading this edge with acquire ordering allows us to get
           `NodeInit` and `SeenEdges` for next node.
           This is represented by `Vk' ⊑ Vm` where `Vk'` is a base view of next node.
           By acquiring the base view of next node, we can get these resources from
           `NodeResource` *)
        Vk' ⊑ Vm
        (* Key values increase *)
      ∧ (keyv < keyv')%Z ⌝ ∗

      (* Decides whether current edge is on the odd/even-numbered generation.
         Note that since write events in the per-key OMO should be
           Init -> Insert -> Delete -> Insert -> Delete -> ...
         intermediate abstract state should be
           (None, ..) -> (Some _, ..) -> (None, ..) -> ...
         This means that
         - "Some _" in the abstract state means this edge is in the odd-numbered generation
         - "None" in the abstract state means this edge is in the even-numbered generation. *)
      ( if decide (keyv = lb) then emp
        else if decide (tval = 0%Z)
        then ∃ V, IsCE γkn γl el keyv genk (Some dval, V) ∗ ⌜ V ⊑ Vm ⌝
        else ∃ V, IsCE γkn γl el keyv (genk + 1) (None, V) ∗ ⌜ V ⊑ Vm ⌝) ∗
      [∗ list] keyv'' ∈ Zseq (keyv + 1)%Z (keyv' - 1)%Z,
        ∃ gen V, IsCE γkn γl el keyv'' gen (None, V) ∗ ⌜ V ⊑ Vm ⌝
      .

(* Invariant of links from sentinel node with upper bound: only null message exist *)
Definition LastNodeLinkInv γl (esl : list event_id) Vk : vProp :=
  ∃ eVl, OmoEinfo γl 0 eVl ∗ ⌜ esl = [0] ∧ loc_event_msg eVl.(type) = (#null, Vk) ⌝.

(* View-dependent resource related to each node *)
Definition NodeResource γr γl node' keyv dval : vProp :=
  NodeInit γr γl ∗ SeenEdges γl {[0]} ∗

  (* Non atomic points-to resource for the `.key` field *)
  (∃ q, (node' >> 1) ↦{q} #keyv) ∗

  (* Non atomic points-to resource for the `.data` field *)
  (∃ q, (node' >> 2) ↦{q} #dval).

Definition NodeLastLink γp γl (esl : list event_id) node l : vProp :=
  ∃ elf eVlf oloc tval,
    OmoEinfo γl elf eVlf ∗ ⌜ last esl = Some elf ∧ (loc_event_msg eVlf.(type)).1 = #(oloc &ₜ tval) ⌝ ∗
    if decide (tval = 0%Z)
    then
      (* If last edge has tag = 0, then this node should be in the latest path `LP` from head *)
      (* Note: `γp` is a name for ghost map whose domain consists of nodes in the latest path *)
      ⎡node ↪[γp] 0⎤
    else ⌜ node ≠ l ⌝.

Definition NodesInv γr γkn γp γgn nodes lb ub l : vProp :=
  [∗ set] γl ∈ nodes,
    ∃ node γls El omol mol keyv dval Vb Vk (genk : nat) γw,
      OmoAuth γl γls (1/2)%Qp El omol mol _ ∗
      @{Vb} append_only_loc node γl ∅ cas_only ∗

      meta node nroot (genk, γw) ∗
      meta (node >> 1) nroot (keyv, dval, Vk) ∗ ⌜ (0 < dval)%Z ⌝ ∗
      (* Another half ownership is found in `LastPath` if this node is not detached. *)
      ⎡mono_list_auth_own γw (1/2)%Qp (omo_write_op omol)⎤ ∗
      NodeTracked' γr γgn γl node ∗
      @{Vk} NodeResource γr γl node keyv dval ∗

      (* Invariant for each edge *)
      (if decide (keyv ≠ ub)
      then NodeLinkInv γr γkn γgn γl γw lb (omo_write_op omol) keyv dval genk Vk
      else LastNodeLinkInv γl (omo_write_op omol) Vk) ∗

      (* `node` is on the latest path from the root (i.e. not detached from the list)
         if its last outgoing edge is not marked. *)
      NodeLastLink γp γl (omo_write_op omol) node l.

Definition IsLastCE γkn γr γl elf keyv GL : vProp :=
  ∃ γk γks γko γkg γgl st links,
    ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    ⎡mono_list_auth_own γkg (1/2)%Qp GL⎤ ∗ ⌜ last GL = Some (γgl, st) ⌝ ∗
    (* `elf` is the last link in the last generation of containing edges *)
    ⎡mono_list_auth_own γgl (1/2)%Qp links⎤ ∗ ⌜ last links = Some (Link γl elf) ⌝.

Definition LatestPathInternal γkn γr γp γgn node node' : vProp :=
  ∃ γl γl' γw (genk : nat) (keyv keyv' : Z) (dval dval' : Z) (Vk Vk' : view) esl links elf eVlf tval Vm,
    NodeTracked' γr γgn γl node ∗ NodeTracked' γr γgn γl' node' ∗
    (* node ↦ node' is a valid connection *)
    OmoEinfo γl elf eVlf ∗ ⌜ loc_event_msg eVlf.(type) = (#((Some node') &ₜ tval), Vm) ⌝ ∗

    (* `node` is on the latest path (i.e. not detached from the root)
       if current node is not detached from the root and this edge is marked.
       This corresponds to the situation where `node` is on the logically detached chain. *)
    (if decide (tval = 0%Z) then emp else ⎡node ↪[γp] 0⎤) ∗

    meta node nroot (genk, γw) ∗

    (* `elf` is the last written message *)
    ⎡mono_list_auth_own γw (1/2)%Qp esl⎤ ∗ ⌜ last esl = Some elf ⌝ ∗

    (* This edge (Link γl elf) is the last edge in the pointed-by-edges assertion of next node *)
    PointedBy γr γl' links PBOwn ∗ ⌜ last links = Some (Link γl elf) ⌝ ∗

    meta (node >> 1) nroot (keyv, dval, Vk) ∗
    meta (node' >> 1) nroot (keyv', dval', Vk') ∗ ⌜ (keyv < keyv')%Z ⌝ ∗

    [∗ list] keyv'' ∈ Zseq keyv (keyv' - 1)%Z,
      ∃ GL odk Vk,
        (* This edge is the last edge among the containing edges *)
        IsLastCE γkn γr γl elf keyv'' GL ∗
        ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ Vm
        ∧ if decide (keyv'' = keyv)
          then if decide (tval = 0%Z)
                then genk = length GL - 1 ∧ 1 ≤ length GL
                else genk = length GL - 2 ∧ 2 ≤ length GL ∧ odk = None
          else odk = None ⌝.

Definition LatestPath γkn γr γp γgn LP : vProp :=
  [∗ list] i↦node ∈ LP,
    ∀ node', ⌜ LP !! (i + 1)%nat = Some node' ⌝ -∗ LatestPathInternal γkn γr γp γgn node node'.

(* Invariant for the last node (with value `ub`) *)
Definition LnodeInv LP ub : vProp :=
  ∃ (Lnode : loc) (VLk : view),
    meta (Lnode >> 1) nroot (ub, 1%Z, VLk) ∗
    ⌜ last LP = Some Lnode ⌝.

Definition dom_valid (d : gset Z) lb ub : Prop :=
  ∀ z, (lb < z < ub)%Z → z ∈ d.

Definition LP_valid LP LPN : Prop :=
  ∀ node, node ∈ LPN → node ∈ LP.

Definition NG_NodeTracked γr γgn NG : vProp :=
  [∗ map] node↦γn ∈ NG, NodeTracked' γr γgn γn node.

(* Main invariant of lock-free lists *)
Definition HarrisInternalInv γg l : vProp :=
  ∃ γkn γr γp γgn lb ub kN nodes LP LPN NG,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub))⎤ ∗

    (* For reachability analysis *)
    ReachableInv γr nodes ∗

    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN)⎤ ∗ (* Remembers all nodes the LP *)
    ⎡ghost_map_auth γgn 1 NG⎤ ∗

    PerKeyOmoInv γkn γr kN ∗
    NodesInv γr γkn γp γgn nodes lb ub l ∗
    LatestPath γkn γr γp γgn LP ∗ (* LP denotes the latest path from head *)
    LnodeInv LP ub ∗
    NG_NodeTracked γr γgn NG ∗

    ⌜ dom_valid (dom kN) lb ub ∧ LP_valid LP LPN ∧ LPN ⊆ dom NG
    ∧ LP !! 0 = Some l ∧ (lb < ub)%Z ⌝.

Definition InternInv N γg l := inv (harrisN N) (HarrisInternalInv γg l).

(* Ownership of per-key history E.
   Internally implemented as half-ownership of OmoAuth for the per-key history *)
Definition Key γg l k E : vProp :=
  ∃ γkn γr γp γgn lb ub γk γks γko γkg omo stlist,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub))⎤ ∗
    ⎡k ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    OmoAuth γk γks (1/2) E omo stlist harris_interpretable.

Definition SeenKey (N : namespace) γg l (k : Z) M : vProp :=
  ∃ γkn γr γp γgn lb ub γk γks γko γkg γh Vk,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub))⎤ ∗

    (* Observation of per-key events `M` *)
    ⎡k ↪[γkn]□ (γk, γks, γko, γkg)⎤ ∗
    OmoEview γk M ∗

    (* Main invariant *)
    InternInv N γg l ∗

    (* Observation of initialization of the head node *)
    NodeTracked' γr γgn γh l ∗ InitNode γr γh ∗ meta (l >> 1) nroot (lb, 1%Z, Vk) ∗
    SeenEdges γh {[ 0 ]} ∗ ⊒Vk ∗
    ⌜ (lb < k < ub)%Z ⌝.

Global Instance HarrisInternalInv_objective γg l : Objective (HarrisInternalInv γg l).
Proof. apply _. Qed.
Global Instance HarrisInternalInv_timeless γg l : Timeless (HarrisInternalInv γg l).
Proof. apply _. Qed.
Global Instance NodeLinkInv_persistent γr γkn γgn γl γw lb esl keyv dval genk Vk :
  Persistent (NodeLinkInv γr γkn γgn γl γw lb esl keyv dval genk Vk).
Proof. apply _. Qed.
Global Instance LinkInv_persistent ub γr γkn γgn γl γw lb omol keyv dval genk Vk :
  Persistent (if decide (keyv ≠ ub)
              then NodeLinkInv γr γkn γgn γl γw lb (omo_write_op omol) keyv dval genk Vk
              else LastNodeLinkInv γl (omo_write_op omol) Vk).
Proof. destruct (decide (keyv ≠ ub)); apply _. Qed.
Global Instance Key_objective γg l k E : Objective (Key γg l k E) := _.
Global Instance Key_timeless γg l k E : Timeless (Key γg l k E) := _.
Global Instance SeenKey_persistent N γg l k M : Persistent (SeenKey N γg l k M) := _.

Lemma Key_Linearizable γg l k E :
  Key γg l k E -∗ ⌜ Linearizability E ⌝.
Proof.
  iDestruct 1 as (????????????) "(_ & _ & M●)".
  iDestruct (OmoAuth_Linearizable with "M●") as %OMO_GOOD.
  iPureIntro. by eapply omo_compatible.
Qed.

Lemma NodeResource_dup γr γl node keyv dval Vk :
  @{Vk} NodeResource γr γl node keyv dval -∗
  @{Vk} (NodeResource γr γl node keyv dval ∗ NodeResource γr γl node keyv dval).
Proof.
  iDestruct 1 as "(#H1 & #H2 & (%& H3 & H3') & (%& H4 & H4'))".
  iSplitL "H3 H4"; iFrame "H1 H2"; [iSplitL "H3"|iSplitL "H3'"]; iExists _; iFrame.
Qed.

Definition IsWriteEvent γr γgn  γl (el : event_id) (n : loc) : vProp :=
  ∃ (genk : nat) (γw : gname) (esl : list event_id),
    NodeTracked' γr γgn γl n ∗ meta n nroot (genk, γw) ∗
    ⎡mono_list_lb_own γw esl⎤ ∗ ⌜ el ∈ esl ⌝.

Definition PathWellTaken γr γgn γk γko (p : pathT) (Ln : list (loc * Z)) (M : eView) : vProp :=
  PathConsistency γr p ∗ Traversable γko p M ∗
  [∗ list] li;lz ∈ p;Ln,
    ∃ eVl,
      IsWriteEvent γr γgn li.(node) li.(eid) lz.1 ∗
      OmoEinfo li.(node) li.(eid) eVl ∗ SeenEdges li.(node) {[li.(eid)]} ∗

      (* We have read this edge with acquire ordering.
         This allows us to get necessary NodeInit resource
         (as outlined in the loop invariant in our paper) *)
      ⊒(loc_event_msg eVl.(type)).2. (* Acquire load the message *)

Definition HLoopInvInternal p pidx γr γgn γk γko γh M eh l lb keyv np nf np' : vProp :=
  ∃ lip lif eVlp eVlf tvalp tvalf (Ln : list (loc * Z)) zp,
    PathWellTaken γr γgn γk γko p Ln M ∗ ⌜ p !! 0 = Some (Link γh eh) ⌝ ∗
    (* Invariant about prev, curr, prev_next *)
    OmoEinfo lip.(node) lip.(eid) eVlp ∗ OmoEinfo lif.(node) lif.(eid) eVlf ∗
    NodeTracked' γr γgn lip.(node) np ∗ (∃ γnf, NodeTracked' γr γgn γnf nf ∗ LinkPointsTo γr lif γnf) ∗
    ⌜ Ln !! pidx = Some (np, zp) ∧ (zp < keyv)%Z
    ∧ p !! pidx = Some lip ∧ (loc_event_msg eVlp.(type)).1 = #((Some np') &ₜ tvalp)
    ∧ last p = Some lif ∧ (loc_event_msg eVlf.(type)).1 = #((Some nf) &ₜ tvalf) ⌝ ∗

    (* Validity of `Ln` *)
    ⌜ Ln !! 0 = Some (l, lb) ∧ length p = length Ln ⌝ ∗
    (∀ i li lz lz', ⌜ p !! i = Some li ∧ Ln !! i = Some lz ∧ Ln !! (i + 1)%nat = Some lz' ⌝ -∗
      ∃ eVl tval,
        OmoEinfo li.(node) li.(eid) eVl ∗
        ⌜ (loc_event_msg eVl.(type)).1 = #((Some lz'.1) &ₜ tval) ⌝) ∗
    (⌜ ∀ i lz lz', Ln !! i = Some lz → Ln !! (i + 1)%nat = Some lz' → (lz.2 < lz'.2)%Z ⌝) ∗
    ([∗ list] lz ∈ Ln, ∃ (dval : Z) (Vk : view), meta (lz.1 >> 1) nroot (lz.2, dval, Vk)) ∗

    (* All nodes between prev and curr (exclusive) are logically deleted *)
    [∗ list] li;lz ∈ drop (S pidx) p; drop (S pidx) Ln,
      ∃ eVl n',
        OmoEinfo li.(node) li.(eid) eVl ∗
        IsWriteEvent γr γgn li.(node) li.(eid) lz.1 ∗
        ⌜ (loc_event_msg eVl.(type)).1 = #(Some n' &ₜ 1%Z) ⌝.

Definition harris_find_spec_strong' (harris_find' : val) : Prop :=
  ∀ N (DISJ : N ## histN) (l c : loc) (tid : thread_id) γg γkn γr γp γgn γk γks γko γkg γh M
    (V : view) (keyv lb ub : Z) eh eVh (nl : loc) (LT1 : (lb < keyv)%Z) (LT2 : (keyv < ub)%Z),
  (loc_event_msg eVh.(type)).1 = #nl →
  ⊒V -∗ SeenKey N γg l keyv M -∗
  (* Cursor *)
  ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub))⎤ -∗
  ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ -∗ NodeTracked' γr γgn γh l -∗ OmoEinfo γh eh eVh -∗
  {{{ c ↦ #l ∗ (c >> 1) ↦ #nl ∗ HLoopInvInternal [Link γh eh] 0 γr γgn γk γko γh M eh l lb keyv l nl nl }}}
    harris_find' [ #c; #keyv] @ tid; ⊤
  {{{ (od : option Z) V' omo (stlist : list per_key_state) gen (n n' : loc) γgl GL links li Vk,
        RET #(match od with | Some _ => true | None => false end);
      ⊒V' ∗ @{V'} SeenKey N γg l keyv M ∗ c ↦ #n ∗ (c >> 1) ↦ #n' ∗ OmoSnapStates γk γks omo stlist ∗
      ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
      @{V'} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]}) ∗
    ⌜ stlist !! gen = Some (od, Vk) ∧ OmoUBgen omo M gen ∧ V ⊑ V' ∧ Vk ⊑ V'
      ∧ GL !! gen = Some (γgl, (od, Vk)) ∧ li ∈ links ⌝ ∗
      match od with
      | Some dval => ∃ γw (Vk' : view),
        meta n' nroot (gen, γw) ∗ meta (n' >> 1) nroot (keyv, dval, Vk') ∗ ⌜ Vk' ⊑ V' ⌝ ∗
        NodeTracked' γr γgn li.(node) n' ∗ SeenEdges li.(node) {[0]} ∗
        (∃ γl, NodeTracked' γr γgn γl n ∗ SeenEdges γl {[0]})
      | None =>
        ∃ γl γl' (keyvl keyvr : Z) (dvall dvalr : Z) (Vkl Vkr : view),
          meta (n >> 1) nroot (keyvl, dvall, Vkl) ∗ meta (n' >> 1) nroot (keyvr, dvalr, Vkr) ∗
          NodeTracked' γr γgn γl n ∗ SeenEdges γl {[0]} ∗
          NodeTracked' γr γgn γl' n' ∗ @{V'} SeenEdges γl' {[0]} ∗
          ⌜ (keyvl < keyv < keyvr)%Z ∧ Vkl ⊑ V' ∧ Vkr ⊑ V' ⌝
      end }}}.

Definition harris_find_spec_weak' (harris_find' : val) : Prop :=
  ∀ N (DISJ : N ## histN) (l c : loc) (tid : thread_id) γg γkn γr γp γgn γk γks γko γkg γh M
    (V : view) (keyv lb ub : Z) eh eVh (nl : loc) (LT1 : (lb < keyv)%Z) (LT2 : (keyv < ub)%Z),
  (loc_event_msg eVh.(type)).1 = #nl →
  ⊒V -∗ SeenKey N γg l keyv M -∗
  (* Cursor *)
  ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub))⎤ -∗
  ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ -∗ NodeTracked' γr γgn γh l -∗ OmoEinfo γh eh eVh -∗
  {{{ c ↦ #l ∗ (c >> 1) ↦ #nl ∗ HLoopInvInternal [Link γh eh] 0 γr γgn γk γko γh M eh l lb keyv l nl nl }}}
    harris_find' [ #c; #keyv] @ tid; ⊤
  {{{ (od : option Z) V' omo (stlist : list per_key_state) gen (n n' : loc) γgl GL links li Vk,
        RET #(match od with | Some _ => true | None => false end);
      ⊒V' ∗ @{V'} SeenKey N γg l keyv M ∗ c ↦ #n ∗ (c >> 1) ↦ #n' ∗ OmoSnapStates γk γks omo stlist ∗
      ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
      @{V'} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]}) ∗
      ⌜ stlist !! gen = Some (od, Vk) ∧ OmoUBgen omo M gen ∧ V ⊑ V' ∧ Vk ⊑ V'
      ∧ GL !! gen = Some (γgl, (od, Vk)) ∧ li ∈ links ⌝ ∗
      match od with
      | Some dval => ∃ γw (Vk' : view),
        meta n' nroot (gen, γw) ∗ meta (n' >> 1) nroot (keyv, dval, Vk') ∗ ⌜ Vk' ⊑ V' ⌝ ∗
        NodeTracked' γr γgn li.(node) n' ∗ SeenEdges li.(node) {[0]} ∗
        (∃ γl, NodeTracked' γr γgn γl n ∗ SeenEdges γl {[0]})
      | None => emp
      end }}}.

(* FIXME: somehow merge it into `harris_find_spec'` *)
Definition harris_find_post γr γgn γk γks γkg (keyv : Z) (n n' : loc) (od : option Z) (M : eView) (V : view)
    (bstrong : bool) : vProp :=
  ∃ omo (stlist : list per_key_state) gen γgl GL links li Vk,
    OmoSnapStates γk γks omo stlist ∗
    ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
    @{V} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]}) ∗
    ⌜ stlist !! gen = Some (od, Vk) ∧ OmoUBgen omo M gen ∧ Vk ⊑ V
    ∧ GL !! gen = Some (γgl, (od, Vk)) ∧ li ∈ links ⌝ ∗
    match od with
    | Some dval => ∃ γw (Vk' : view),
      meta n' nroot (gen, γw) ∗ meta (n' >> 1) nroot (keyv, dval, Vk') ∗ ⌜ Vk' ⊑ V ⌝ ∗
      NodeTracked' γr γgn li.(node) n' ∗ SeenEdges li.(node) {[0]} ∗
      (∃ γl, NodeTracked' γr γgn γl n ∗ SeenEdges γl {[0]})
    | None =>
      match bstrong with
      | true =>
        (∃ γl γl' (keyvl keyvr : Z) (dvall dvalr : Z) (Vkl Vkr : view),
          meta (n >> 1) nroot (keyvl, dvall, Vkl) ∗ meta (n' >> 1) nroot (keyvr, dvalr, Vkr) ∗
          NodeTracked' γr γgn γl n ∗ SeenEdges γl {[0]} ∗
          NodeTracked' γr γgn γl' n' ∗ @{V} SeenEdges γl' {[0]} ∗
          ⌜ (keyvl < keyv < keyvr)%Z ∧ Vkl ⊑ V ∧ Vkr ⊑ V ⌝)
      | false => emp
      end
    end.

Lemma strong_spec_implies_weak (hfind : val) :
  harris_find_spec_strong' hfind → harris_find_spec_weak' hfind.
Proof.
  intro hfind_spec_strong.
  iIntros (N DISJ l lc tid γg γkn γr γp). iIntros (γgn γk γks γko γkg γh M V0 keyv lb ub).
  iIntros (eh eVh nl LTlb LTub eVhEV) "#⊒V0 #SeenKey #Hγg #keyv↪γ #Tl #eh✓eVh".
  iIntros (Φ) "!> (lc↦ & lc₁↦ & LInv) HΦ".

  wp_apply (hfind_spec_strong with "⊒V0 SeenKey Hγg keyv↪γ Tl eh✓eVh [$lc↦ $lc₁↦ $LInv]"); [done..|].
  iIntros (????????????) "(H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10)".

  iApply "HΦ". iFrame. destruct od; [iFrame|done].
Qed.

Global Instance harris_find_post_persistent γr γgn γk γks γkg keyv n n' od M V bstrong :
  Persistent (harris_find_post γr γgn γk γks γkg keyv n n' od M V bstrong).
Proof. repeat (apply bi.exist_persistent; intros). destruct od, bstrong; apply _. Qed.

Definition harris_find_post_mono γr γgn γk γks γkg keyv n n' od M V V' bstrong :
  V ⊑ V' →
  harris_find_post γr γgn γk γks γkg keyv n n' od M V bstrong -∗
  harris_find_post γr γgn γk γks γkg keyv n n' od M V' bstrong.
Proof.
  iIntros (LeVV') "H".
  iDestruct "H" as (????????) "(H1 & H2 & H3 & H4 & H5 & H6)".
  repeat iExists _. iFrame "H1 H2 H3 H4". iSplitL "H5"; [|destruct od].
  - iDestruct "H5" as "(%&%&%&%&%)".
    iPureIntro. split_and!; try done. solve_lat.
  - iDestruct "H6" as (??) "(H1 & H2 & %Le & H3 & H4 & H5)".
    repeat iExists _. iFrame "H1 H2 H3 H4 H5". iPureIntro. solve_lat.
  - destruct bstrong; [|done].
    iDestruct "H6" as (????????) "(H1 & H2 & H3 & H4 & H5 & H6 & (%&%&%))".
    repeat iExists _. iFrame "H1 H2 H3 H4 H5 H6".
    iPureIntro. split; [done|]. split; solve_lat.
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
Lemma logical_deletion_last_message γr γkn γgn γl γw lb ub esl keyv genk dval el eVl n tval q Vk :
  el ∈ esl →
  (loc_event_msg eVl.(type)).1 = #(Some n &ₜ tval) →
  (tval ≠ 0)%Z →
  ⎡mono_list_auth_own γw q esl⎤ -∗
  (if decide (keyv ≠ ub)
  then NodeLinkInv γr γkn γgn γl γw lb esl keyv dval genk Vk
  else LastNodeLinkInv γl esl Vk) -∗
  OmoEinfo γl el eVl -∗
  ⌜ last esl = Some el ⌝.
Proof.
  iIntros (INel eVlEV NZtval) "Hγwl Link #el✓eVl".
  destruct (decide (keyv = ub)) as [->|NEQkeyv].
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
  iDestruct "H" as (????????) "(_ & _ & _ & CASE & _)".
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

Definition LogicallyDeleted γr γgn LP V : vProp :=
  [∗ list] n ∈ LP,
    ∃ γl (genk : nat) (γw : gname) (esl : list event_id) el eVl (n' : loc) Vm,
      NodeTracked' γr γgn γl n ∗ meta n nroot (genk, γw) ∗
      ⎡mono_list_lb_own γw esl⎤ ∗ ⌜ last esl = Some el ⌝ ∗
      OmoEinfo γl el eVl ∗ ⌜ loc_event_msg eVl.(type) = (#(Some n' &ₜ 1), Vm) ∧ Vm ⊑ V ⌝.

Lemma physical_deletion_LP_update γgn γkn γr γp kN LP LPN nodes lb ub lh lidx ridx ln rn (genkl : nat) γwl esl γln γlns elf eVlf elnf eVlnf keyvl dvall (Vkl Vmlf Vmlnf : view) :
  LP_valid LP LPN →
  LP !! lidx = Some ln →
  LP !! ridx = Some rn →
  (lidx < ridx) →
  last esl = Some elf →
  (∃ (n' : loc), loc_event_msg eVlf.(type) = (#(Some n' &ₜ 0), Vmlf)) →
  loc_event_msg eVlnf.(type) = (#(Some rn &ₜ 0), Vmlnf) →
  Vmlf ⊑ Vmlnf →
  (* Resources from `HarrisInternalInv` *)
  PerKeyOmoInv γkn γr kN -∗
  LatestPath γkn γr γp γgn LP -∗
  LnodeInv LP ub -∗
  NodesInv γr γkn γp γgn (nodes ∖ {[γln]}) lb ub lh -∗
  ReachableInv γr nodes -∗
  ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN)⎤ -∗
  ⎡ghost_map_auth γkn 1 kN⎤ -∗
  (* Intermediate nodes (strictly between `lidx` and `ridx`) are logically deleted *)
  LogicallyDeleted γr γgn (drop (S lidx) (take ridx LP)) Vmlnf -∗
  (* Logical state of the node `ln` *)
  meta ln nroot (genkl, γwl) -∗
  meta (ln >> 1) nroot (keyvl, dvall, Vkl) -∗
  ⎡mono_list_auth_own γwl (1/2)%Qp esl⎤ -∗
  NodeTracked' γr γgn γln ln -∗
  NodeLinkInv γr γkn γgn γln γlns lb esl keyvl dvall genkl Vkl -∗
  (* Information about new link from `ln` *)
  ShadowedBy γr (Link γln elf) (Link γln elnf) -∗
  OmoEinfo γln elf eVlf -∗
  OmoEinfo γln elnf eVlnf
  ==∗
  ∃ LPN' γrn keyvr (dvalr : Z) (Vkr : view),
    let LP' := (take (S lidx) LP ++ drop ridx LP) in
    PerKeyOmoInv γkn γr kN ∗
    LatestPath γkn γr γp γgn LP' ∗
    LnodeInv LP' ub ∗
    NodesInv γr γkn γp γgn (nodes ∖ {[γln]}) lb ub lh ∗
    ReachableInv γr nodes ∗
    ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN')⎤ ∗
    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ⎡mono_list_auth_own γwl (1/2)%Qp (esl ++ [elnf])⎤ ∗
    NodeTracked' γr γgn γrn rn ∗ LinkPointsTo γr (Link γln elnf) γrn ∗
    meta (rn >> 1) nroot (keyvr, dvalr, Vkr) ∗
    (∃ st, IsCE γkn γln elnf keyvl genkl st) ∗
    ([∗ list] keyv ∈ Zseq (keyvl + 1) (keyvr - 1),
      ∃ gen Vk, IsCE γkn γln elnf keyv gen (None, Vk) ∗ ⌜ Vk ⊑ Vmlnf ⌝) ∗
    ⌜ LP_valid LP' LPN' ∧ LPN' ⊆ LPN ⌝.
Proof.
  iIntros (VALLP LPlidx LPridx LTlidxridx LASTesl eVlfEV eVlnfEV LeVmlfVmlnf) "HkN HLP #HLnode
    Hnodes Hγr Hγp Hγkn #LDeleted #HMln #HMln₁ Hγwl #Tln #Linkln #elf←elnf #elf✓eVlf #elnf✓eVlnf".
  apply lookup_lt_Some in LPridx as LTridxLP.

  rewrite -{3}(take_drop ridx LP).
  iDestruct (big_sepL_app with "HLP") as "[HLP1 HLP2]".

  rewrite -{3}(take_drop lidx (take ridx LP)).
  iDestruct (big_sepL_app with "HLP1") as "[HLP1 HLP]".
  rewrite take_take Nat.min_l; [|lia].

  (* Update invariants for latest path *)
  iAssert (|==> ∃ (keyvr dvalr : Z) (Vkr : view) (γrn : gname) links li,
    meta (rn >> 1) nroot (keyvr, dvalr, Vkr) ∗ ⌜ (keyvl < keyvr)%Z ⌝ ∗
    ⎡mono_list_auth_own γwl 1 (esl ++ [elnf])⎤ ∗
    NodesInv γr γkn γp γgn (nodes ∖ {[γln]}) lb ub lh ∗
    PerKeyOmoInv γkn γr kN ∗
    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ReachableInv γr nodes ∗
    NodeTracked' γr γgn γrn rn ∗
    PointedBy γr γrn links PBOwn ∗ ShadowedBy γr li (Link γln elnf) ∗ ⌜ last links = Some li ⌝ ∗
    ([∗ list] n ∈ (drop (S lidx) (take ridx LP)), ⎡n ↪[γp] 0⎤) ∗
    [∗ list] keyv ∈ Zseq keyvl (keyvr - 1), ∃ GL odk Vk,
      IsLastCE γkn γr γln elnf keyv GL ∗
      ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ Vmlnf
      ∧ if decide (keyv = keyvl)
        then genkl = length GL - 1 ∧ 1 ≤ length GL
        else odk = None ⌝)%I
    with "[HLP Hnodes Hγwl HkN Hγkn Hγr]" as ">(%keyvr & %dvalr & %Vkr & %γrn & %links & %li & #HMrn₁ &
      %LTkeyvlkeyvr & [Hγwl Hγwl'] & Hnodes & HkN & Hγkn & Hγr & #Tγrn & PBγrn & #li←elnf &
      %LASTlinks & BIGγp & BIG_ILCE)".
  { clear eVlnfEV. iInduction LTlidxridx as [|ridx] "IH" forall (rn LPridx) "LDeleted".
    - erewrite take_S_r; [|done].
      rewrite (drop_app_le (take lidx LP) [ln] lidx); [|by rewrite take_length; lia].
      rewrite (drop_ge (take lidx LP) lidx); [|by rewrite take_length; lia].
      simpl. iDestruct "HLP" as "[HLP _]".
      iDestruct ("HLP" $! rn with "[]") as "H".
      { iPureIntro. erewrite drop_S; [|done]. rewrite lookup_app_r; [|by rewrite app_length /=; lia].
        rewrite (_: length (take lidx LP) + 0 + 1 - length (take lidx LP ++ [ln]) = 0); [done|].
        rewrite app_length /=. lia. }
      iDestruct "H" as (? γrn ??? keyvr ? dvalr ? Vkr esl' links) "(%elf' & %eVlf' & %tval & %Vm &
        #Tln' & #Trn & #elf'✓eVlf' & %eVlf'EV & Htval & #HMln' & Hγwl' & %LASTesl' & PBγrn &
        %LASTlinks & #HMln₁' & #HMrn₁ & %LTkeyvlkeyvr & BIG)".
      iDestruct (meta_agree with "HMln HMln'") as %[<- <-]%pair_inj. iClear "HMln'".
      iDestruct (meta_agree with "HMln₁ HMln₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMln₁'".
      iDestruct (mono_list_auth_own_agree with "Hγwl Hγwl'") as %[_ <-].
      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf'. clear LASTesl'.
      iDestruct (NodeTracked'_agree_2 with "Tln Tln'") as %<-. iClear "Tln'".
      iDestruct (OmoEinfo_agree with "elf✓eVlf elf'✓eVlf'") as %<-.
      destruct eVlfEV as [x eVlfEV].
      rewrite eVlf'EV in eVlfEV. inversion eVlfEV. subst x tval Vm. clear eVlfEV.
      rename eVlf'EV into eVlfEV.

      iAssert (|==> PerKeyOmoInv γkn γr kN ∗ ⎡ghost_map_auth γkn 1 kN⎤ ∗
        [∗ list] keyv'' ∈ Zseq keyvl (keyvr - 1),
          ∃ GL odk Vk, IsLastCE γkn γr γln elnf keyv'' GL ∗
          ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ Vmlnf
          ∧ if decide (keyv'' = keyvl)
          then genkl = length GL - 1 ∧ 1 ≤ length GL
          else odk = None ⌝)%I
        with "[HkN BIG Hγkn]" as ">(HkN & Hγkn & BIG)".
      { set x := length (Zseq keyvl (keyvr - 1)).
        rewrite (_: Zseq keyvl (keyvr - 1) = take x (Zseq keyvl (keyvr - 1)));
          [|rewrite take_ge; [done|lia]].
        move: x => x. iInduction x as [|x] "IHx".
        - iModIntro. iFrame "HkN Hγkn". done.
        - destruct (le_lt_dec (length (Zseq keyvl (keyvr - 1))) x) as [LE|LT].
          { iClear "LDeleted". do 2 (rewrite take_ge; [|lia]).
            iMod ("IHx" with "HkN BIG Hγkn") as "H". iModIntro. iFrame "H". }

          have [k Hk] : is_Some (Zseq keyvl (keyvr - 1) !! x) by rewrite lookup_lt_is_Some.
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

      iModIntro. repeat iExists _.
      iFrame "HMrn₁ Hγwl Hnodes HkN Hγkn Hγr Trn PBγrn elf←elnf BIG".
      do 2 (iSplit; [done|]).
      rewrite drop_ge; [done|]. rewrite app_length take_length /=. lia.
    - have [mn LPmidx] : is_Some (LP !! ridx) by rewrite lookup_lt_is_Some; lia.
      rewrite (take_S_r _ _ mn); [|done]. rewrite (drop_app_le _ _ lidx); [|by rewrite take_length; lia].
      iDestruct (big_sepL_snoc with "HLP") as "[HLP H]".

      iDestruct ("IH" with "[]") as "IH'"; [iPureIntro; lia|].
      iMod ("IH'" $! mn with "[] [HLP] Hnodes Hγwl HkN Hγkn Hγr []")
        as (keyvm dvalm Vkm γm Lm lim) "(#HMmn₁ & %LTkeyvlkeyvm & Hγwl & Hnodes & HkN &
        Hγkn & Hγr & #Tγm & PBγm & #lim←elnf & %LASTLm & BIGγp & BIG_ILCE)".
      { done. }
      { iApply (big_sepL_impl with "HLP"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (node' Hnode').
        iDestruct ("H" $! node' with "[]") as "H"; [|done].
        iPureIntro. erewrite drop_S in Hnode'; [|done]. simplify_list_eq. done. }
      { iModIntro. rewrite drop_app_le; [|by rewrite take_length; lia].
        iDestruct (big_sepL_snoc with "LDeleted") as "[H _]". iFrame "H". }
      iClear "IH IH'".

      (* Access `LatestPath` for the node `rn` *)
      iDestruct ("H" $! rn with "[]") as "H".
      { iPureIntro. erewrite (drop_S _ _ (S ridx)); [|done].
        rewrite drop_length !take_length. do 2 (rewrite Nat.min_l; [|lia]).
        rewrite (_: lidx + (ridx - lidx) + 1 = ridx + 1); [|lia].
        rewrite lookup_app_r; [|by rewrite app_length take_length /=; lia].
        rewrite app_length take_length /= Nat.min_l; [|lia].
        rewrite (_: ridx + 1 - (ridx + 1) = 0); [|lia]. done. }

      iDestruct "H" as (? γrn γwm genkm keyvm' keyvr dvalm' dvalr Vkm' Vkr eslm Lr) "(%elmf & %eVlmf &
        %tvalm & %Vm & #Tγm' & #Tγr & #elmf✓eVlmf & %eVlmfEV & mn↪γp & #HMmn & Hγwm &
        %LASTeslm & PBγr & %LASTLr & #HMmn₁' & #HMrn₁ & %LTkeyvmkeyvr & BIG)".
      iDestruct (meta_agree with "HMmn₁ HMmn₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMmn₁'".
      iDestruct (NodeTracked'_agree_2 with "Tγm Tγm'") as %<-. iClear "Tγm'".

      (* Access `NodesInv` for previous node `mn` *)
      iDestruct (ReachableInv_NodeTracked' with "Hγr Tγm") as %INγm.
      destruct (decide (γm = γln)) as [->|NEQγm].
      { iDestruct (NodeTracked'_agree_1 with "Tln Tγm") as %<-.
        iDestruct (meta_agree with "HMln₁ HMmn₁") as %[[<- <-]%pair_inj <-]%pair_inj. lia. }
      iDestruct (big_sepS_delete _ _ γm with "Hnodes") as "[H Hnodes]"; [set_solver|].
      iDestruct "H" as (? γms Em omom mom ?? Vbm ???) "(Mm● & omom↦ & #HMmn' & #HMmn₁' &
        %COND_dvalm & Hγwm' & #Tγm' & RESm & #Linkm & LastLinkm)".
      iDestruct (NodeTracked'_agree_1 with "Tγm Tγm'") as %<-. iClear "Tγm'".
      iDestruct (meta_agree with "HMmn HMmn'") as %[<- <-]%pair_inj. iClear "HMmn'".
      iDestruct (meta_agree with "HMmn₁ HMmn₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMmn₁'".
      iDestruct (mono_list_auth_own_agree with "Hγwm Hγwm'") as %[_ ->].

      (* Prove that `mn` is still logically deleted and get ⎡mn ↪[γp] 0⎤ *)
      iDestruct (big_sepL_lookup _ _ (length (drop (S lidx) (take ridx LP))) with "LDeleted") as "H".
      { rewrite drop_app_le; [by rewrite lookup_app_1_eq|]. rewrite take_length. lia. }
      iDestruct "H" as (??? eslm' elmf' eVlmf' rn' Vm') "(Tγm' & HMmn' & Hγwm◯ & %LASTeslm' &
        elmf'✓eVlmf' & [%eVlmf'EV %LeVm'Vmln])".
      iDestruct (meta_agree with "HMmn HMmn'") as %[<- <-]%pair_inj. iClear "HMmn'".
      iDestruct (NodeTracked'_agree_2 with "Tγm Tγm'") as %<-. iClear "Tγm'".
      iDestruct (mono_list_auth_lb_valid with "Hγwm Hγwm◯") as %[_ PREFIX].

      iDestruct (logical_deletion_last_message with "Hγwm Linkm elmf'✓eVlmf'") as %LASTeslm''.
      { eapply elem_of_prefix; [|done]. rewrite last_lookup in LASTeslm'.
        rewrite elem_of_list_lookup. by eexists. }
      { rewrite eVlmf'EV. done. } { lia. }
      rewrite LASTeslm in LASTeslm''. inversion LASTeslm''. subst elmf'. clear LASTeslm''.
      iDestruct (OmoEinfo_agree with "elmf✓eVlmf elmf'✓eVlmf'") as %<-.
      rewrite eVlmf'EV in eVlmfEV. inversion eVlmfEV. subst rn' tvalm Vm'. clear eVlmfEV.
      rename eVlmf'EV into eVlmfEV. simpl.

      (* Mark `mn` is physically deleted and get ShadowedBy relation *)
      iMod (PointedBy_into_PBPersist with "PBγm") as "#PBγm".
      iDestruct (ShadowedBy_detach _ _ (Link γm elmf) with "lim←elnf PBγm") as "elmf←elnf"; [done|].

      (* Update `IsLastCE` resources *)
      iAssert (|==> PerKeyOmoInv γkn γr kN ∗ ⎡ghost_map_auth γkn 1 kN⎤ ∗
        ⎡mono_list_auth_own γwm (1/2)%Qp (omo_write_op omom)⎤ ∗
        [∗ list] keyv'' ∈ Zseq keyvm (keyvr - 1), ∃ GL odk Vk,
          IsLastCE γkn γr γln elnf keyv'' GL ∗
          ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ Vmlnf
          ∧ if decide (keyv'' = keyvl)
          then genkl = length GL - 1 ∧ 1 ≤ length GL
          else odk = None ⌝)%I
        with "[HkN BIG Hγkn Hγwm]" as ">(HkN & Hγkn & Hγwm & BIG)".
      { set x := length (Zseq keyvm (keyvr - 1)).
        rewrite (_: Zseq keyvm (keyvr - 1) = take x (Zseq keyvm (keyvr - 1)));
          [|rewrite take_ge; [done|lia]].
        move: x => x. iInduction x as [|x] "IHx".
        - iModIntro. iFrame "HkN Hγkn Hγwm". done.
        - destruct (le_lt_dec (length (Zseq keyvm (keyvr - 1))) x) as [LE|LT].
          { rewrite (take_ge _ (S x)); [|lia]. rewrite (take_ge _ x); [|lia].
            iMod ("IHx" with "HkN BIG Hγkn Hγwm") as "H". iModIntro. iFrame "H". }

          have [k Hk] : is_Some (Zseq keyvm (keyvr - 1) !! x) by rewrite lookup_lt_is_Some.
          rewrite (take_S_r _ _ k); [|done].
          iDestruct (big_sepL_snoc with "BIG") as "[BIG H]".
          iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVm & %LASTGLst)]".

          iAssert (⌜ k ∈ dom kN ⌝)%I with "[-]" as %kIN.
          { iDestruct "ILCEk" as (???????) "(#k↪γ & _)".
            iDestruct (ghost_map_lookup with "Hγkn k↪γ") as %kIN.
            iPureIntro. rewrite elem_of_dom kIN. done. }

          iAssert (⌜ Vk ⊑ Vmlnf ⌝)%I with "[-]" as %LeVkVmlnf.
          { rewrite (drop_app_le (take ridx LP) [mn] (S lidx)); [|rewrite take_length; lia].
            iDestruct (big_sepL_snoc with "LDeleted") as "[_ H]".
            iDestruct "H" as (????????) "(Tγm' & HMmn' & LB & %LAST & EINFO & [%EV %LE])".
            iDestruct (NodeTracked'_agree_2 with "Tγm Tγm'") as %<-. iClear "Tγm'".
            iDestruct (meta_agree with "HMmn HMmn'") as %[<- <-]%pair_inj. iClear "HMmn'".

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
          destruct (decide (k = keyvl)) as [->|NEQk].
          + rewrite /Zseq list_lookup_fmap in Hk.
            destruct (seq 0 (Z.to_nat (keyvr - 1 - keyvm + 1)) !! x) eqn:Heq; [|done].
            inversion Hk. subst keyvl. lia.
          + destruct (decide (k = keyvm)) as [->|NEQk']; [des|]; done. }

      iDestruct (big_sepS_delete_2 with "[Mm● omom↦ Hγwm' RESm LastLinkm Linkm] Hnodes") as "Hnodes".
      { repeat iExists _. iFrame "Mm● omom↦ HMmn HMmn₁ Hγwm' Tγm RESm Linkm LastLinkm". done. }

      iModIntro. repeat iExists _. iFrame "HMrn₁ Hγwl Hnodes HkN Hγkn Hγr Tγr PBγr elmf←elnf".
      iSplitR; [iPureIntro; lia|]. iSplitR; [done|]. iSplitL "BIGγp mn↪γp".
      + rewrite drop_app_le; [|rewrite take_length; lia]. iApply big_sepL_snoc. iFrame.
      + rewrite (Zseq_split keyvl (keyvm - 1) (keyvr - 1)); try lia.
        rewrite (_: (keyvm - 1 + 1)%Z = keyvm); [|lia].
        iApply big_sepL_app. iFrame "BIG_ILCE BIG". }

  iAssert (∃ st, IsCE γkn γln elnf keyvl genkl st)%I with "[-]" as "#ICEkeyvl".
  { iDestruct (big_sepL_lookup _ _ 0 with "BIG_ILCE") as "H".
    { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
      rewrite /= (_: (0%nat + keyvl)%Z = keyvl); [|lia]. done. }
    iDestruct "H" as (GL bk Vk) "[ILCEkeyvl (%LASTGL & %LeVkVmlnf & %HGL)]".
    rewrite decide_True in HGL; [|lia]. destruct HGL as [-> LE].
    have [st Hst] : is_Some (last GL.*2).
    { rewrite last_is_Some. unfold not. intros. apply (f_equal length) in H.
      rewrite fmap_length /= in H. lia. }
    iDestruct (IsLastCE_IsCE with "ILCEkeyvl") as "H"; [done|].
    iExists st. iFrame "H". }

  iAssert ([∗ list] keyv ∈ Zseq (keyvl + 1) (keyvr - 1),
    ∃ gen Vk, IsCE γkn γln elnf keyv gen (None, Vk) ∗ ⌜ Vk ⊑ Vmlnf ⌝)%I
    with "[-]" as "#BIG_ICE".
  { rewrite (Zseq_split keyvl keyvl (keyvr - 1)); try lia.
    iDestruct (big_sepL_app with "BIG_ILCE") as "[_ BIG_ILCE]".

    iApply (big_sepL_impl with "BIG_ILCE"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL bk Vk) "[ILCE (%LASTGL & %LeVkVmlnf & %CASE)]".
    apply lookup_Zseq_Some in Hk as [LTk _].
    rewrite decide_False in CASE; [|lia]. subst bk.
    iDestruct (IsLastCE_IsCE with "ILCE") as "H"; [done|].
    repeat iExists _. iFrame "H". iPureIntro. solve_lat. }

  (* Remove ⎡n ↪[γp] 0⎤ forall detached nodes `n` *)
  iAssert (|==> ∃ LPN', ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN')⎤ ∗
    ⌜ LPN' ⊆ LPN ∧ (∀ n, n ∈ (drop (S lidx) (take ridx LP)) → n ∉ LPN') ⌝)%I with "[Hγp BIGγp]" as ">(%LPN' & Hγp & [%SubLPN'LPN %VALLPN'])".
  { iClear "LDeleted Tγrn HMrn₁". clear eVlnfEV. iInduction LTlidxridx as [|ridx] "IH" forall (rn LPridx).
    - rewrite drop_ge; [|by rewrite take_length; lia]. iModIntro. iExists LPN. iFrame "Hγp". iPureIntro.
      split; [done|]. intros. rewrite elem_of_nil in H. done.
    - have [mn LPmidx] : is_Some (LP !! ridx) by rewrite lookup_lt_is_Some; lia.
      rewrite (take_S_r _ _ mn); [|done]. rewrite (drop_app_le _ _ (S lidx)); [|by rewrite take_length; lia].
      iDestruct (big_sepL_snoc with "BIGγp") as "[BIGγp mn↪γp]".

      iDestruct ("IH" with "[]") as "IH'"; [iPureIntro; lia|].
      iMod ("IH'" $! mn with "[] Hγp BIGγp") as (LPN') "[Hγp [%SubLPN'LPN %LPN'VAL]]"; [done|].
      iMod (ghost_map_delete with "Hγp mn↪γp") as "Hγp".
      rewrite -gset_to_gmap_difference_singleton.

      iModIntro. iExists _. iFrame "Hγp". iPureIntro. split; [set_solver +SubLPN'LPN|]. intros.
      have [INn|EQn] : n ∈ drop (S lidx) (take ridx LP) ∨ n = mn by set_solver +H.
      + apply LPN'VAL in INn. set_solver.
      + set_solver. }

  iPoseProof "Tγrn" as "[Tγrn' _]".
  iMod (new_link_to_existing_node with "PBγrn [] li←elnf elnf✓eVlnf [] Tγrn'")
    as "[PBγrn #elnf↦γrn]"; [done|by rewrite eVlnfEV|].

  iModIntro. iExists LPN',γrn,_,_,_.
  iFrame "HkN Hnodes Hγkn Hγr Hγp Hγwl Tγrn elnf↦γrn HMrn₁ BIG_ICE ICEkeyvl".
  iSplitL; last iSplit.
  - iApply big_sepL_app. iSplitR "HLP2".
    + erewrite take_S_r; [|done]. iApply big_sepL_snoc. iSplitL "HLP1".
      * iApply (big_sepL_impl with "HLP1"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (node' Hnode'). iApply "H". iPureIntro.
        apply lookup_lt_Some in Hn as LTidx.
        rewrite lookup_app_l in Hnode'; [|by rewrite app_length /=; lia].
        rewrite lookup_app_l; [|by rewrite take_length in LTidx; rewrite take_length; lia].

        rewrite (_: take lidx LP ++ [ln] = take (S lidx) LP) in Hnode'; [|by erewrite take_S_r].
        rewrite lookup_take_Some in Hnode'. destruct Hnode' as [Hnode' LTSidx].
        rewrite lookup_take; [done|]. lia.
      * iIntros (node' Hnode').
        rewrite lookup_app_r in Hnode'; [|by rewrite app_length /=].
        rewrite (_: length (take lidx LP) + 1 - length (take lidx LP ++ [ln]) = 0) in Hnode'; [|by rewrite app_length /=; lia].
        rewrite lookup_drop Nat.add_0_r LPridx in Hnode'. inversion Hnode'. subst node'. clear Hnode'.

        repeat iExists _. iFrame "Tln Tγrn elnf✓eVlnf HMln HMln₁ HMrn₁ PBγrn Hγwl'".
        rewrite eVlnfEV. iSplit; [done|]. iSplit; [done|]. rewrite !last_snoc. iFrame "BIG_ILCE". done.
    + iApply (big_sepL_impl with "HLP2"). iModIntro. iIntros (idx n Hn) "H".
      iIntros (node' Hnode'). iApply "H". iPureIntro.
      rewrite lookup_app_r in Hnode'; [|by rewrite take_length; lia].
      rewrite (_: length (take (S lidx) LP) + idx + 1 - length (take (S lidx) LP) = idx + 1)
        in Hnode'; [|lia].
      rewrite lookup_app_r; [|by rewrite take_length; lia].
      rewrite (_: length (take ridx LP) + idx + 1 - length (take ridx LP) = idx + 1); [|lia]. done.
  - iDestruct "HLnode" as (??) "[HM %LASTLP]".
    repeat iExists _. iFrame "HM". iPureIntro.
    rewrite -(take_drop ridx LP) last_app in LASTLP. rewrite last_app.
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

Lemma monotone_lt (Ln : list (loc * Z)) i j lzi lzj :
  (∀ i lz lz', Ln !! i = Some lz → Ln !! (i + 1)%nat = Some lz' → (lz.2 < lz'.2)%Z) →
  Ln !! i = Some lzi →
  Ln !! j = Some lzj →
  (i < j)%nat →
  (lzi.2 < lzj.2)%Z.
Proof.
  intros. generalize dependent lzi. generalize dependent lzj. induction H2; intros.
  - rewrite (_: S i = i + 1) in H1; [|lia]. eapply H; done.
  - have [lz Hlz] : is_Some (Ln !! m) by rewrite lookup_lt_is_Some; apply lookup_lt_Some in H1; lia.
    specialize (IHle _ Hlz _ H0).
    rewrite (_: S m = m + 1) in H1; [|lia]. specialize (H _ _ _ Hlz H1). lia.
Qed.

Lemma monotone_le (Ln : list (loc * Z)) i j lzi lzj :
  (∀ i lz lz', Ln !! i = Some lz → Ln !! (i + 1)%nat = Some lz' → (lz.2 < lz'.2)%Z) →
  Ln !! i = Some lzi →
  Ln !! j = Some lzj →
  (i ≤ j)%nat →
  (lzi.2 ≤ lzj.2)%Z.
Proof.
  intros. have [LT|EQ] : i < j ∨ i = j by lia.
  - specialize (monotone_lt _ _ _ _ _ H H0 H1 LT). intros. lia.
  - subst j. rewrite H0 in H1. inversion H1. subst lzj. done.
Qed.

Lemma find_commit_edge (Ln : list (loc * Z)) keyv pidx zp :
  Ln.*2 !! pidx = Some zp →
  (zp ≤ keyv)%Z →
  (∀ i lz lz', Ln !! i = Some lz → Ln !! (i + 1)%nat = Some lz' → (lz.2 < lz'.2)%Z) →
  (∃ idx z1 z2,
    (pidx ≤ idx)%nat ∧ Ln.*2 !! idx = Some z1 ∧ Ln.*2 !! (idx + 1)%nat = Some z2 ∧ (z1 ≤ keyv < z2)%Z)
  ∨ (∃ zf, last Ln.*2 = Some zf ∧ (zf ≤ keyv)%Z).
Proof.
  intros Hzp LTzp LTLn.
  induction Ln as [|lzf Ln] using rev_ind; [done|].
  destruct (decide (pidx = length Ln.*2)) as [->|NEQpidx].
  { rewrite fmap_app lookup_app_1_eq in Hzp. inversion Hzp. subst zp.
    right. exists lzf.2. rewrite fmap_app last_snoc. done. }

  rewrite fmap_app lookup_app_1_ne in Hzp; [|done].
  apply IHLn in Hzp as H; last first.
  { intros. apply (LTLn i).
    - rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in H.
    - rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in H0. }
  destruct H as [H|H].
  - des. left. exists idx,z1,z2. split_and!; try done.
    + rewrite fmap_app lookup_app_1_ne; [done|]. apply lookup_lt_Some in H0. lia.
    + rewrite fmap_app lookup_app_1_ne; [done|]. apply lookup_lt_Some in H1. lia.
  - des. rewrite last_lookup' fmap_length list_lookup_fmap in H.
    destruct (Ln !! (length Ln - 1)) eqn:HLn; [|done]. destruct p as [lf ?]. inversion H. subst z. clear H.

    apply lookup_lt_Some in HLn as LTLn'.
    have H1 : (Ln ++ [lzf]) !! (length Ln - 1) = Some (lf, zf).
    { rewrite lookup_app_l; [done|]. done. }
    have H2 : (Ln ++ [lzf]) !! ((length Ln - 1) + 1) = Some lzf.
    { rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq. done. }
    specialize (LTLn _ _ _ H1 H2) as LT. simpl in LT. clear H1 H2.

    have [LTkeyv|GEkeyv] : (keyv < lzf.2 ∨ lzf.2 ≤ keyv)%Z by lia.
    + left. exists (length Ln - 1),zf,lzf.2. split_and!; try lia.
      * apply lookup_lt_Some in Hzp. rewrite fmap_length in Hzp. lia.
      * rewrite list_lookup_fmap lookup_app_l; [|lia]. rewrite HLn. done.
      * rewrite Nat.sub_add; [|lia]. rewrite list_lookup_fmap lookup_app_1_eq. done.
    + right. exists lzf.2. rewrite fmap_app last_snoc. split; [done|]. lia.
Qed.

Definition PathWellTakenSimple γr γko (p : pathT) (M : eView) : vProp :=
  PathConsistency γr p ∗ Traversable γko p M.

Lemma OmoUBgen_get p γr γk γko γkg γgl γks M q Ek omok GL links gen st lif :
  GL !! gen = Some (γgl, st) →
  lif ∈ links →
  last p = Some lif →
  PathWellTakenSimple γr γko p M -∗
  CE_ShadowedBy γr γkg GL -∗
  OpEdge_connected γr γk γko γkg omok -∗
  OmoAuth γk γks q Ek omok GL.*2 _ -∗
  OmoEview γk M -∗
  ⎡mono_list_auth_own γkg (1/2)%Qp GL⎤ -∗
  ⎡mono_list_lb_own γgl links⎤ -∗
  ⌜ OmoUBgen omok M gen ⌝.
Proof.
  iIntros (GLgen INlif LASTp) "[#PATH✓ #T✓] CESB #OEC Mkeyv● #⊒M GL● #links◯".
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

  (* Derive contradiction using the rule `ShadowedBy_no_reverse_hb` *)
  destruct p as [|x p'] using rev_ind; [done|]. clear IHp'.
  rewrite last_snoc in LASTp. inversion LASTp. subst x. clear LASTp.
  by iDestruct (ShadowedBy_no_reverse_hb with "SB OE ⊒M [] PATH✓ T✓") as %?.
Qed.

Lemma harris_find_post_get V1 V2 genf tvnf bstrong γr γgn γk γks γko γkg γh p pidx M eh l lb ub keyv
    np nf np' keyvf dvalf Vnf omof enf (genkf : nat) γnf eVnf Mnf Vkl oloc (γwf : gname) (Vkf : view)
    γkn kN nodes γp :
  Vkl ⊑ V1 →
  loc_event_msg eVnf.(type) = (#(oloc &ₜ tvnf), Vnf) →
  V1 ⊑ V2 →
  (if decide (keyvf = keyv) then Vnf ⊑ V2 else True) →
  (keyv ≤ keyvf)%Z → (* This read should be the last read of next pointer during traversal *)
  (lb < keyv < ub)%Z →
  dom_valid (dom kN) lb ub →
  omo_write_op omof !! genf = Some enf →
  (bstrong = true → tvnf = 0%Z) →
  @{V1} HLoopInvInternal p pidx γr γgn γk γko γh M eh l lb keyv np nf np' -∗ (* Loop invariant *)
  ⊒V2 -∗
  OmoEview γk M -∗
  SeenEdges γh {[ 0 ]} -∗
  @{V2} SeenEdges γnf {[0]} -∗
  ⎡keyv ↪[γkn]□ (γk, γks, γko, γkg)⎤ -∗
  (* Resources from `HarrisInv` *)
  ReachableInv γr nodes -∗
  PerKeyOmoInv γkn γr kN -∗
  NodesInv γr γkn γp γgn nodes lb ub l -∗
  (if decide (keyvf ≠ ub)
  then NodeLinkInv γr γkn γgn γnf γwf lb (omo_write_op omof) keyvf dvalf genkf Vkf
  else LastNodeLinkInv γnf (omo_write_op omof) Vkf) -∗
  ⎡mono_list_lb_own γwf (omo_write_op omof)⎤ -∗
  (* Info of next edge that we've just read *)
  NodeTracked' γr γgn γnf nf -∗
  OmoEinfo γnf enf eVnf -∗
  Matched γko γnf M Mnf -∗
  OmoUB γnf Mnf enf -∗
  meta nf nroot (genkf, γwf) -∗
  meta (nf >> 1) nroot (keyvf, dvalf, Vkf) -∗
  @{Vkf} NodeResource γr γnf nf keyvf dvalf -∗
  @{V2} SeenEdges γnf {[ enf ]} -∗
  (* Info of initial node *)
  meta (l >> 1) nroot (lb, 1%Z, Vkl) -∗
  (* Conclusion: get `harris_find_post` (persistent) *)
  harris_find_post γr γgn γk γks γkg keyv np nf
    (if decide (keyv = keyvf ∧ tvnf = 0%Z)
    then Some dvalf
    else None) M V2 bstrong.
Proof.
  iIntros (LeVklV1 eVnfEV LeV1VnfV2 LeVnfV2 LEkeyvkeyvf [LTlbkeyv LTkeyvub] VALdom Eqgenf Htvnf)
    "LInv@V1 #⊒V2 #⊒M #⊒Mh0 #⊒Mnf0@V2 #keyv↪γ Hγr HkN Hnodes #Linknf #Hγwf◯ #Tnf
    #enf✓eVnf M⊢Mnf #UBenf #HMnf #HMnf₁ RESnf #⊒enf@V2 #HMl₁".
  iDestruct "LInv@V1" as (????????) "(PATH✓ & %Hp & #lip✓eVlp & #lif✓eVlf & #Tnp &
    (%& #Tnf' & #lif↦ₗγnf) & (%Lnpidx & %Ltzpkeyv & %Hpidx & %eVlpEV & %LASTp & %eVlfEV) &
    [%Ln0 %EQLn] & #Ln✓ & %INCLLn & #HMLn & #LDLn)".
  apply lookup_lt_Some in Hpidx as LTpidx. rewrite !view_at_objective_iff.
  iDestruct (NodeTracked'_agree_2 with "Tnf Tnf'") as %<-. iClear "Tnf'".

  iDestruct (big_sepL_lookup with "HMLn") as (dvalp Vkp) "HMnp₁"; [exact Lnpidx|]. simpl.
  iAssert (SeenEdges lip.(node) {[0]} ∗ ⌜ Vkp ⊑ V2 ⌝)%I with "[-]" as "[#⊒Mnp %LeVkpV2]".
  { destruct (decide (pidx = 0)) as [->|NEQpidx].
    - rewrite Ln0 in Lnpidx. inversion Lnpidx. subst np zp. clear Lnpidx.
      iDestruct (meta_agree with "HMl₁ HMnp₁") as %[_ <-]%pair_inj.
      rewrite Hp in Hpidx. inversion Hpidx. subst lip. clear Hpidx. simpl.
      iFrame "⊒Mh0". iPureIntro. solve_lat.
    - iAssert (@{Vkp} SeenEdges lip.(node) {[0]})%I with "[-]" as "#⊒lip@Vkp".
      { iDestruct (ReachableInv_NodeTracked' with "Hγr Tnp") as %lipINnodes.
        iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lipINnodes|].
        iDestruct "H" as (???????????) "(_ & _ & #HMnp & #HMnp₁' & _ & _ & #Tnp' & RES & _)".
        iDestruct (NodeTracked'_agree_1 with "Tnp Tnp'") as %<-. iClear "Tnp'".
        iDestruct (meta_agree with "HMnp₁ HMnp₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnp₁'".
        iDestruct "RES" as "(_ & H & _)". iFrame "H". }

      have [pnp Hpnp] : is_Some (p !! (pidx - 1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hpidx. lia. }
      have [plz Hplz] : is_Some (Ln !! (pidx - 1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hpnp. lia. }
      iDestruct "PATH✓" as "(_ & _ & BIG)". iClear "LDLn". rewrite big_sepL2_lookup; [|done|done].
      iDestruct "BIG" as (eVlpp) "(#WR & #pnp✓eVlpp & _ & #⊒eVlpp@V1)".
      rewrite !view_at_objective_iff.
      iDestruct "WR" as (???) "(Tpnp & HMpnp & Hγw◯ & %pnpIN)".
      iDestruct (ReachableInv_NodeTracked' with "Hγr Tpnp") as %pnpINnodes.

      iDestruct (big_sepS_delete with "Hnodes") as "[H Hnodes]"; [exact pnpINnodes|].
      iDestruct "H" as (???????????) "(_ & _ & #HMpnp' & #HMpnp₁ & _ & Hγw & #Tpnp' & _ & #Link & _)".
      iDestruct (NodeTracked'_agree_1 with "Tpnp Tpnp'") as %<-. iClear "Tpnp'".
      iDestruct (meta_agree with "HMpnp HMpnp'") as %[<- <-]%pair_inj. iClear "HMpnp'".
      iDestruct ("Ln✓" $! (pidx - 1) with "[]") as "H".
      { iPureIntro. split_and!; try done. rewrite Nat.sub_add; [done|]. lia. }
      iDestruct "H" as (??) "[EINFO %eVlppEV]".
      iDestruct (OmoEinfo_agree with "pnp✓eVlpp EINFO") as %<-. iClear "EINFO".

      rewrite elem_of_list_lookup in pnpIN. destruct pnpIN as [i Hi].
      iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.

      iClear "Linknf".
      destruct (decide (keyv0 = ub)) as [->|NEQkeyv0ub].
      { rewrite decide_False; [|lia]. iDestruct "Link" as (?) "[EINFO [%Hwr' %EV]]".
        rewrite Hwr' in Hi'. destruct i; [|done]. inversion Hi'.
        iDestruct (OmoEinfo_agree with "pnp✓eVlpp EINFO") as %<-.
        rewrite EV in eVlppEV. inversion eVlppEV. }
      rewrite decide_True; [|lia].

      iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hi'|].
      iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & HMnp₁' & Tnp' & _ &
        [%LeVkVm %LTkeyv0zp] & _)".
      iDestruct (OmoEinfo_agree with "pnp✓eVlpp EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlppEV. inversion eVlppEV. subst node' tval. clear eVlppEV.
      iDestruct (meta_agree with "HMnp₁ HMnp₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnp₁'".
      iDestruct (NodeTracked'_agree_2 with "Tnp Tnp'") as %<-. iClear "Tnp'".

      iDestruct (view_at_unfold with "⊒eVlpp@V1") as "⊒eVlpp@V1'".
      rewrite monPred_at_in. iDestruct "⊒eVlpp@V1'" as %LeVmV1. rewrite EV /= in LeVmV1.
      iDestruct (view_at_mono_2 _ V2 with "⊒lip@Vkp") as "⊒lip@V2"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V2 ⊒lip@V2") as "⊒lip".
      iFrame "⊒lip". iPureIntro. solve_lat. }

  (* FIXME: duplication with previous one *)
  iAssert (⌜ Vkf ⊑ V2 ⌝)%I with "[-]" as %LeVk2Vf.
  { iClear "LDLn". rewrite last_lookup' in LASTp.

    have [lzf Hlzf] : is_Some (Ln !! (length p - 1)).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in LASTp. lia. }

    iDestruct "PATH✓" as "(_ & _ & BIG)". rewrite big_sepL2_lookup; [|done|done].
    iDestruct "BIG" as (?) "(#WR & #EINFO & _ & #⊒eVlf@V1)". rewrite !view_at_objective_iff.
    iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-. iClear "EINFO".
    iDestruct "WR" as (???) "(Tlif & HMlif & Hγw◯ & %lifIN)".
    iDestruct (ReachableInv_NodeTracked' with "Hγr Tlif") as %lifINnodes.

    iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lifINnodes|].
    iDestruct "H" as (???????????) "(_ & _ & #HMlif' & #HMlif₁ & _ & Hγw & #Tlif' & _ & #Link & _)".
    iDestruct (NodeTracked'_agree_1 with "Tlif Tlif'") as %<-. iClear "Tlif'".
    iDestruct (meta_agree with "HMlif HMlif'") as %[<- <-]%pair_inj. iClear "HMlif'".

    rewrite elem_of_list_lookup in lifIN. destruct lifIN as [i Hi].
    iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
    iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.

    iClear "Linknf".
    destruct (decide (keyv0 = ub)) as [->|NEQkeyv0ub].
    { rewrite decide_False; [|lia]. iDestruct "Link" as (?) "[EINFO [%Hwr' %EV]]".
      rewrite Hwr' in Hi'. destruct i; [|done]. inversion Hi'.
      iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlfEV. inversion eVlfEV. }
    rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hi'|].
    iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & HMnf₁' & _ & _ & [%LeVk2Vm _] & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVlfEV. inversion eVlfEV. subst node' tval. clear eVlfEV.
    iDestruct (meta_agree with "HMnf₁ HMnf₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnf₁'".

    iDestruct (view_at_unfold with "⊒eVlf@V1") as "⊒eVlf@V1'".
    rewrite monPred_at_in. iDestruct "⊒eVlf@V1'" as %LeVmV1. rewrite EV /= in LeVmV1.

    iPureIntro. clear -LeVk2Vm LeVmV1 LeV1VnfV2. solve_lat. }

  destruct (decide (keyvf = keyv)) as [->|NEQkeyvfkeyv].
  - rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Linknf") as "H"; [exact Eqgenf|].
    iDestruct "H" as (????????) "(EINFO & #⊒Mnf@Vnf &  [%EV _] & _ & _ & _ & _ & _ & ICE & _)".
    iDestruct (OmoEinfo_agree with "enf✓eVnf EINFO") as %<-. iClear "EINFO".
    rewrite eVnfEV in EV. inversion EV. subst oloc tval Vm. clear EV.
    rewrite decide_False; [|lia].

    destruct (decide (tvnf = 0%Z)) as [->|NEQtvnf].
    + clear Htvnf. iDestruct "ICE" as (Vk) "[ICE %LeVkVnf]".
      have LeVkV2 : Vk ⊑ V2 by solve_lat.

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
      iDestruct (mono_list_auth_idx_lookup with "GL● IDXγkg") as %GLgenkf.

      iDestruct (OmoUBgen_get (p ++ [Link γnf enf]) with "[PATH✓ M⊢Mnf] CESB OPC Mkeyv●
        ⊒M GL● links◯") as %UBgenkf.
      { done. } { done. } { by rewrite last_snoc. }
      { iDestruct (view_at_mono_2 _ V2 with "PATH✓") as "[H1 H2]"; [clear -LeV1VnfV2; solve_lat|].
        iSplitL "H1".
        - rewrite !view_at_objective_iff.
          iApply (PathConsistency_snoc _ _ (Link γnf enf) with "H1 lif↦ₗγnf"). done.
        - iDestruct (view_at_elim with "⊒V2 H2") as "[H _]".
          iApply big_sepL_snoc. iFrame "H".
          iExists _. iFrame "M⊢Mnf UBenf". }

      rewrite decide_True; [|lia]. iExists _,_,genkf. do 3 iExists _. iExists (Link γnf enf),_.
      iFrame "Mkeyv◯ GL◯ links◯". iSplitL "RESnf"; last iSplitR.
      * iDestruct "RESnf" as "[NINIT _]". iFrame "NINIT ⊒enf@V2".
      * iPureIntro. split_and!; try done.
        rewrite list_lookup_fmap GLgenkf. done.
      * iDestruct (view_at_elim with "⊒V2 ⊒Mnf0@V2") as "⊒Mnf0".
        repeat iExists _. iFrame "HMnf HMnf₁ Tnf ⊒Mnf0". iSplitR; [done|].
        iExists _. iFrame "Tnp ⊒Mnp".
    + iDestruct "ICE" as (Vk) "[ICE %LeVkVnf]".
      have LeVkV2 : Vk ⊑ V2 by solve_lat.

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
      iDestruct (mono_list_auth_idx_lookup with "GL● IDXγkg") as %GLgenkf.

      iDestruct (OmoUBgen_get (p ++ [Link γnf enf]) with "[PATH✓ M⊢Mnf] CESB OPC Mkeyv●
        ⊒M GL● links◯") as %UBgenkf.
      { done. } { done. } { by rewrite last_snoc. }
      { iDestruct (view_at_mono_2 _ V2 with "PATH✓") as "[H1 H2]"; [clear -LeV1VnfV2; solve_lat|].
        iSplitL "H1".
        - rewrite !view_at_objective_iff.
          iApply (PathConsistency_snoc _ _ (Link γnf enf) with "H1 lif↦ₗγnf"). done.
        - iDestruct (view_at_elim with "⊒V2 H2") as "[H _]".
          iApply big_sepL_snoc. iFrame "H".
          iExists _. iFrame "M⊢Mnf UBenf". }

      destruct bstrong; [lia|]. rewrite decide_False; [|lia].
      iExists _,_,(genkf + 1). do 3 iExists _. iExists (Link γnf enf),Vk.
      iFrame "Mkeyv◯ GL◯ links◯". iSplitL "RESnf"; last iSplitR; [..|done].
      * iDestruct "RESnf" as "[NINIT _]". iFrame "NINIT ⊒enf@V2".
      * iPureIntro. split_and!; try done.
        rewrite list_lookup_fmap GLgenkf. done.
  - rewrite (@decide_False _ (keyv = keyvf ∧ tvnf = 0%Z)); [|lia].

    have COND1 : Ln.*2 !! pidx = Some zp by rewrite list_lookup_fmap Lnpidx.
    eapply (find_commit_edge _ keyv) in COND1 as CASEedge; try done; [|lia]. clear COND1.

    set Ln' := Ln ++ [(nf, keyvf)].
    set p' := p ++ [Link γnf enf].
    have [zc [zc' [cidx Hcidx]]] : ∃ zc zc' (cidx : nat),
      pidx ≤ cidx ∧ Ln'.*2 !! cidx = Some zc ∧ Ln'.*2 !! (cidx + 1) = Some zc' ∧ (zc ≤ keyv < zc')%Z.
    { des.
      - exists z1,z2,idx. split_and!; try lia.
        + rewrite fmap_app lookup_app_l; [done|]. apply lookup_lt_Some in CASEedge0. lia.
        + rewrite fmap_app lookup_app_l; [done|]. apply lookup_lt_Some in CASEedge1. lia.
      - exists zf,keyvf,(length Ln - 1). split_and!; try lia.
        + rewrite fmap_app lookup_app_l; [|by rewrite fmap_length; lia].
          rewrite last_lookup' fmap_length in CASEedge. done.
        + rewrite Nat.sub_add; [|lia]. rewrite fmap_app (_: length Ln = length Ln.*2); [|by rewrite fmap_length].
          rewrite lookup_app_1_eq. done. }
    destruct Hcidx as (LEpidxcidx & Hzc & Hzc' & [LEzckeyv LTkeyvzc']).

    have [lipc Hlipc] : is_Some (p' !! cidx).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hzc.
      rewrite app_length /=. rewrite fmap_length app_length /= in Hzc. lia. }
    rewrite !list_lookup_fmap in Hzc Hzc'.
    destruct (Ln' !! cidx) eqn:Hzc2; [|done]. destruct p0 as [nc ?].
    inversion Hzc. subst z. clear Hzc. rename Hzc2 into Hzc.
    destruct (Ln' !! (cidx + 1)) eqn:Hzc2; [|done]. destruct p0 as [nc' ?].
    inversion Hzc'. subst z. clear Hzc'. rename Hzc2 into Hzc'.

    (* Prove that such edge is associated with a generation with abstract state `false` *)
    iAssert (∃ gen Vkgen,
      IsCE γkn lipc.(node) lipc.(eid) keyv gen (None, Vkgen) ∗ ⌜ Vkgen ⊑ V2 ⌝ ∗
      @{V2} (NodeInit γr lipc.(node) ∗ SeenEdges lipc.(node) {[lipc.(eid)]}))%I
      with "[-]" as (gen Vkgen) "(#ICE & %LeVkgenV2 & #Seen@V2)".
    { iClear "Linknf".
      iAssert (∃ eVl tval (dval dval' : Z) (Vk Vk' : view),
        IsWriteEvent γr γgn lipc.(node) lipc.(eid) nc ∗
        OmoEinfo lipc.(node) lipc.(eid) eVl ∗
        meta (nc >> 1) nroot (zc, dval, Vk) ∗ meta (nc' >> 1) nroot (zc', dval', Vk') ∗
        ⌜ (loc_event_msg eVl.(type)).1 = #(Some nc' &ₜ tval) ⌝)%I
          with "[-]" as (eVlc tvalc dvalc dvalc' Vkc Vkc') "(#WR & #lipc✓eVlc & #HMnc₁ & #HMnc'₁ & %eVlcEV)".
      { iClear "LDLn".
        destruct (decide (cidx = length Ln)) as [->|NEQcidx].
        { apply lookup_lt_Some in Hzc'. rewrite app_length /= in Hzc'. lia. }
        destruct (decide (cidx = length Ln - 1)) as [->|NEQcidx'].
        - rewrite lookup_app_1_ne in Hlipc; [|lia]. rewrite lookup_app_1_ne in Hzc; [|lia].
          rewrite Nat.sub_add in Hzc'; [|lia]. rewrite lookup_app_1_eq in Hzc'.
          inversion Hzc'. subst nc' zc'. clear Hzc'.
          rewrite last_lookup' EQLn Hlipc in LASTp. inversion LASTp. subst lipc. clear LASTp.
          iDestruct "PATH✓" as "(_ & _ & BIG)". rewrite big_sepL2_lookup; [|done|done].
          iDestruct "BIG" as (?) "[WR _]". rewrite !view_at_objective_iff.
          iDestruct (big_sepL_lookup with "HMLn") as (??) "H"; [exact Hzc|]. simpl.
          repeat iExists _. iFrame "WR lif✓eVlf H HMnf₁". rewrite eVlfEV. done.
        - rewrite lookup_app_1_ne in Hlipc; [|lia]. rewrite lookup_app_1_ne in Hzc; [|lia].
          rewrite lookup_app_1_ne in Hzc'; [|lia].
          iDestruct "PATH✓" as "(_ & _ & BIG)". rewrite big_sepL2_lookup; [|done|done].
          iDestruct "BIG" as (?) "[WR _]". rewrite !view_at_objective_iff.

          iDestruct ("Ln✓" $! cidx _ _ _ with "[]") as (??) "[H1 %]"; [done|].
          iDestruct (big_sepL_lookup with "HMLn") as (??) "H2"; [exact Hzc|].
          iDestruct (big_sepL_lookup with "HMLn") as (??)"H3"; [exact Hzc'|].
          repeat iExists _. iFrame "WR H1 H2 H3". done. }

      iDestruct "WR" as (???) "(Tnc & HMnc & Hγw◯ & %INel)".
      iDestruct (ReachableInv_NodeTracked' with "Hγr Tnc") as %INncnodes.
      iDestruct (big_sepS_delete with "Hnodes") as "[H Hnodes]"; [exact INncnodes|].
      iDestruct "H" as (????? keyvc ?????) "(Ml● & _ & #HMnca & #HMnc₁' & _ & Hγw & #Tnc' & RESnc & #Link & _)".
      iDestruct (NodeTracked'_agree_1 with "Tnc Tnc'") as %<-. iClear "Tnc'".
      iDestruct (meta_agree with "HMnc HMnca") as %[<- <-]%pair_inj. iClear "HMnca".
      iDestruct (meta_agree with "HMnc₁ HMnc₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnc₁'".
      rewrite elem_of_list_lookup in INel. destruct INel as [idxlipc Hidxlipc].
      iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDXlipc"; [exact Hidxlipc|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDXlipc") as %Hidxlipc'.

      iAssert (⌜ Vkc ⊑ V2 ⌝)%I with "[-]" as %LeVkcV2.
      { iClear "LDLn Link". rewrite lookup_app_l in Hzc; last first.
        { apply lookup_lt_Some in Hzc'. rewrite app_length /= in Hzc'. lia. }
        destruct (decide (cidx = 0)) as [->|NEQcidx].
        - rewrite Ln0 in Hzc. inversion Hzc. subst nc zc. clear Hzc.
          iDestruct (meta_agree with "HMl₁ HMnc₁") as %[_ <-]%pair_inj.
          iPureIntro. clear -LeVklV1 LeV1VnfV2. solve_lat.
        - have [[pnc pzc] Hpcidx] : is_Some (Ln !! (cidx - 1)%nat).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hzc. lia. }
          have [plipc Hplipc] : is_Some (p !! (cidx - 1)%nat).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hpcidx. lia. }
          iDestruct "PATH✓" as "(_ & _ & BIG)". rewrite big_sepL2_lookup; [|done|done].
          iDestruct "BIG" as (eVlpc) "(#WR & #plipc✓eVlpc & _ & #⊒eVlpc@V1)".
          rewrite !view_at_objective_iff.
          iDestruct "WR" as (???) "(Tpnc & HMpnc & Hγw0◯ & %INplipc)". simpl.
          iDestruct (ReachableInv_NodeTracked' with "Hγr Tpnc") as %INpnc.

          (* Prove that pnc ≠ nc *)
          destruct (decide (pnc = nc)) as [->|NEQpncnc].
          { iDestruct (big_sepL_lookup with "HMLn") as (??) "H1"; [exact Hpcidx|].
            iDestruct (big_sepL_lookup with "HMLn") as (??) "H2"; [exact Hzc|]. simpl.
            iDestruct (meta_agree with "H1 H2") as %[[-> <-]%pair_inj <-]%pair_inj.
            rewrite (_: cidx = cidx - 1 + 1) in Hzc; [|lia].
            specialize (INCLLn _ _ _ Hpcidx Hzc) as LT. simpl in LT. lia. }
          destruct (decide (plipc.(node) = lipc.(node))) as [->|NEQplipc].
          { by iDestruct (NodeTracked'_agree_1 with "Tnc Tpnc") as %<-. }

          iDestruct (big_sepS_elem_of _ _ plipc.(node) with "Hnodes") as "H"; [set_solver|].
          iDestruct "H" as (???????????) "(_ & _ & #HMpnc' & #HMpnc₁ & _ & Hγw0 & #Tpnc' & _ & Linkp & _)".
          iDestruct (NodeTracked'_agree_1 with "Tpnc Tpnc'") as %<-. iClear "Tpnc'".
          iDestruct (meta_agree with "HMpnc HMpnc'") as %[<- <-]%pair_inj. iClear "HMpnc'".
          rewrite elem_of_list_lookup in INplipc. destruct INplipc as [i Hi].
          iDestruct (mono_list_idx_own_get with "Hγw0◯") as "IDX"; [exact Hi|].
          iDestruct (mono_list_auth_idx_lookup with "Hγw0 IDX") as %Hi'.
          iDestruct ("Ln✓" $! (cidx - 1) with "[]") as (??) "[EINFO %EV]".
          { iPureIntro. split_and!; try done. rewrite Nat.sub_add; [done|]. lia. }
          iDestruct (OmoEinfo_agree with "plipc✓eVlpc EINFO") as %<-. iClear "EINFO". simpl in EV.

          destruct (decide (keyv0 = ub)) as [->|NEQkeyv0ub].
          { rewrite decide_False; [|lia].
            iDestruct "Linkp" as (?) "[#EINFO [%Hwr' %EV']]".
            rewrite Hwr' in Hi'. destruct i; [|done]. inversion Hi'.
            iDestruct (OmoEinfo_agree with "plipc✓eVlpc EINFO") as %<-. iClear "EINFO".
            rewrite EV' in EV. inversion EV. }
          rewrite decide_True; [|lia].
          iDestruct (big_sepL_lookup with "Linkp") as "H"; [exact Hi'|].
          iDestruct "H" as (????????) "(#EINFO & _ & [%EV' _] & _ & #HMnc₁' & _ & _ & [%LeVkc _] & _)".
          iDestruct (OmoEinfo_agree with "plipc✓eVlpc EINFO") as %<-. iClear "EINFO".
          rewrite EV' in EV. inversion EV. subst node' tval0. clear EV.
          iDestruct (meta_agree with "HMnc₁ HMnc₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnc₁'".

          iDestruct (view_at_unfold with "⊒eVlpc@V1") as "⊒eVlpc@V1'".
          rewrite monPred_at_in. iDestruct "⊒eVlpc@V1'" as %LeVmV1. rewrite EV' /= in LeVmV1.

          iPureIntro. clear -LeVkc LeVmV1 LeV1VnfV2. solve_lat. }

      iAssert (@{V2} (NodeInit γr lipc.(node) ∗ SeenEdges lipc.(node) {[lipc.(eid)]}))%I
        with "[-]" as "#Seen@V2".
      { iClear "LDLn". iDestruct "PATH✓" as "(_ & _ & BIG)".
        apply lookup_lt_Some in Hzc' as LTcidx. rewrite app_length /= in LTcidx.
        rewrite !lookup_app_l in Hlipc,Hzc; try lia.
        rewrite big_sepL2_lookup; [|done|done].
        iDestruct "BIG" as (?) "(WR & #EINFO & #⊒lipc@V1 & #⊒eVlc@V1)".
        rewrite !view_at_objective_iff.
        iDestruct (OmoEinfo_agree with "lipc✓eVlc EINFO") as %<-. iClear "EINFO".

        iDestruct (view_at_mono_2 _ V2 with "RESnc") as "RESnc"; [solve_lat|].
        iDestruct (view_at_mono_2 _ V2 with "⊒lipc@V1") as "⊒lipc@V2"; [clear -LeV1VnfV2; solve_lat|].
        iDestruct "RESnc" as "[Seen _]". iFrame "Seen ⊒lipc@V2". }

      (* Prove that zc ≠ ub *)
      destruct (decide (zc = ub)) as [->|NEQzcub].
      { rewrite decide_False; [|lia]. iDestruct "Link" as (?) "[EINFO [%Hwr' %EV]]".
        rewrite Hwr' in Hidxlipc'. destruct idxlipc; [|done]. inversion Hidxlipc'.
        iDestruct (OmoEinfo_agree with "lipc✓eVlc EINFO") as %<-.
        rewrite EV in eVlcEV. inversion eVlcEV. }
      rewrite decide_True; [|lia].

      destruct (decide (zc = keyv)) as [->|NEQzckeyv].
      - (* zc = keyv < zc' holds *)
        (* Prove that `nc` is already logically deleted *)
        destruct (decide (cidx = pidx)) as [->|NEQcidxpidx].
        { (* Contradiction *)
          rewrite lookup_app_l in Hzc; [|lia].
          rewrite Lnpidx in Hzc. inversion Hzc. lia. }

        rewrite lookup_app_l in Hlipc;
          [|by apply lookup_lt_Some in Hzc'; rewrite app_length /= in Hzc'; lia].
        rewrite lookup_app_l in Hzc;
          [|by apply lookup_lt_Some in Hzc'; rewrite app_length /= in Hzc'; lia].
        iDestruct (big_sepL2_lookup _ _ _ (cidx - pidx - 1) with "LDLn") as "H".
        { rewrite lookup_drop (_: S pidx + (cidx - pidx - 1) = cidx); [|lia]. done. }
        { rewrite lookup_drop (_: S pidx + (cidx - pidx - 1) = cidx); [|lia]. done. }
        iDestruct "H" as (??) "(EINFO & WR & %EV)".
        iDestruct "WR" as (???) "(Tnc' & HMnca & Hγw◯' & %INlipc)". simpl.
        iDestruct (meta_agree with "HMnc HMnca") as %[<- <-]%pair_inj. iClear "HMnca".
        iDestruct (OmoEinfo_agree with "lipc✓eVlc EINFO") as %<-. iClear "EINFO".
        rewrite elem_of_list_lookup in INlipc. destruct INlipc as [i Hi].
        iDestruct (mono_list_idx_own_get with "Hγw◯'") as "IDX"; [exact Hi|].
        iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.
        iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hi'|].
        iDestruct "H" as (????????) "(EINFO & _ & [%EV' _] & _ & _ & _ & _ & _ & ICE & _)".
        iDestruct (OmoEinfo_agree with "lipc✓eVlc EINFO") as %<-. iClear "EINFO".
        rewrite EV' in EV. inversion EV. subst node' tval. clear EV.
        rewrite decide_False; [|lia].

        iDestruct "ICE" as (Vk) "[ICE %LeVkVm]".
        iAssert (⌜ Vk ⊑ V2 ⌝)%I with "[-]" as %LeVkV2.
        { iClear "LDLn". iDestruct "PATH✓" as "(_ & _ & BIG)".
          apply lookup_lt_Some in Hzc' as LTcidx. rewrite app_length /= in LTcidx.
          rewrite big_sepL2_lookup; [|exact Hlipc|done].
          iDestruct "BIG" as (?) "(WR & #EINFO & #⊒lipc@V1 & #⊒eVlc@V1)".
          rewrite !view_at_objective_iff.
          iDestruct (OmoEinfo_agree with "lipc✓eVlc EINFO") as %<-. iClear "EINFO".
          rewrite EV' /=.
          iDestruct (view_at_unfold with "⊒eVlc@V1") as "H".
          rewrite monPred_at_in. iDestruct "H" as %LeVmV1.
          iPureIntro. solve_lat. }

        repeat iExists _. iFrame "ICE Seen@V2". done.
      - (* zc < keyv < zc' holds *)
        iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hidxlipc'|].
        iDestruct "H" as (????????) "(lipc✓eVlc' & _ & [%eVlc'EV _] & _ & HMnc'₁a & _ & _ & _ & _ & BIG)".
        iDestruct (OmoEinfo_agree with "lipc✓eVlc lipc✓eVlc'") as %<-. iClear "lipc✓eVlc'".
        rewrite eVlc'EV in eVlcEV. inversion eVlcEV. subst node' tval. clear eVlcEV.
        iDestruct (meta_agree with "HMnc'₁ HMnc'₁a") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnc'₁a".
        iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyv - zc - 1)) with "BIG") as (?) "H".
        { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. done. }
        rewrite (_: (Z.of_nat (0 + Z.to_nat (keyv - zc - 1))%nat + (zc + 1) = keyv))%Z; [|lia].

        iDestruct "H" as (Vk) "[ICE %LeVkVm]".
        iAssert (⌜ Vk ⊑ V2 ⌝)%I with "[-]" as %LeVkV2.
        { iClear "LDLn". iDestruct "PATH✓" as "(_ & _ & BIG')".
          apply lookup_lt_Some in Hzc' as LTcidx. rewrite app_length /= in LTcidx.
          rewrite !lookup_app_l in Hlipc,Hzc; try lia.
          rewrite big_sepL2_lookup; [|exact Hlipc|done].
          iDestruct "BIG'" as (?) "(WR & #EINFO & #⊒lipc@V1 & #⊒eVlc@V1)".
          rewrite !view_at_objective_iff.
          iDestruct (OmoEinfo_agree with "lipc✓eVlc EINFO") as %<-. iClear "EINFO".
          rewrite eVlc'EV /=.
          iDestruct (view_at_unfold with "⊒eVlc@V1") as "H".
          rewrite monPred_at_in. iDestruct "H" as %LeVmV1.
          iPureIntro. solve_lat. }

        repeat iExists _. iFrame "ICE Seen@V2". done. }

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
    iDestruct (OmoUBgen_get (take (S cidx) p) with "[PATH✓] CESB OPC Mkeyv● ⊒M GL● links◯") as %UBgen.
    { done. } { done. }
    { apply lookup_lt_Some in Hzc' as LTcidx. rewrite app_length /= in LTcidx.
      rewrite last_lookup' take_length Nat.min_l; [|lia]. rewrite (_: S cidx - 1 = cidx); [|lia].
      rewrite lookup_take_Some. split; [|lia].
      rewrite lookup_app_l in Hlipc; [|lia]. by destruct lipc. }
    { iDestruct (view_at_mono_2 _ V2 with "PATH✓") as "PATH✓"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V2 PATH✓") as "(#H1 & #H2 & _)". iSplitR.
      - iApply (PathConsistency_mono with "H1").
        + apply prefix_take.
        + unfold not. intros. apply (f_equal length) in H.
          rewrite take_length (_: length [] = 0) in H; [|done].
          apply lookup_lt_Some in Hpidx. lia.
      - iDestruct "H2" as "-#H2". iClear "#".
        rewrite -{1}(take_drop (S cidx) p).
        iDestruct (big_sepL_app with "H2") as "[H _]". iFrame "H". }

    simpl. repeat iExists _. iFrame "Mkeyv◯ GL◯ links◯ Seen@V2". iSplit.
    { iPureIntro. split_and!; try done.
      - rewrite list_lookup_fmap GLgen. done.
      - destruct lipc. done. }
    destruct bstrong; [|done].
    repeat iExists _. iFrame "HMnp₁ HMnf₁ Tnp ⊒Mnp Tnf ⊒Mnf0@V2".
    iPureIntro. split_and!; try done. lia.
Qed.

End Harris_def_lemma.
