From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.priority_queue Require Import code_priority_queue spec_priority_queue.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Class queueG Σ := QueueG {
  (* Should be global since proofs are in other files. Default (export) was not enough. *)
  #[global] queue_omoGeneralG :: omoGeneralG Σ;
  #[global] queue_omoG :: omoSpecificG Σ queue_event per_key_state;
  #[global] queue_aolG :: appendOnlyLocG Σ;
  #[global] queue_reachability_baseG :: reachability_baseG Σ;
  #[global] queue_reachabilityG :: reachabilityG Σ;
  #[global] queue_gnameG :: ghost_mapG Σ Z (gname * gname); (* Remembers γk, γs pair of each per-key OmoAuth *)
  #[global] queue_GLG :: mono_listG (gname * per_key_state) Σ;
  #[global] queue_linksG :: mono_listG linkT Σ;
  #[global] queue_latest_pathG :: ghost_mapG Σ loc nat;
  #[global] queue_writesG :: mono_listG event_id Σ;
  #[global] queue_agreeG :: inG Σ (agreeR (prodO (prodO (prodO (prodO (prodO (prodO gnameO gnameO) gnameO) gnameO) ZO) ZO) natO));
  #[global] queue_node_uniq :: ghost_mapG Σ loc gname
}.

Definition queueΣ : gFunctors := #[
  omoGeneralΣ;
  omoSpecificΣ queue_event per_key_state;
  appendOnlyLocΣ;
  reachability_baseΣ;
  reachabilityΣ;
  ghost_mapΣ Z (gname * gname);
  mono_listΣ (gname * per_key_state);
  mono_listΣ linkT;
  ghost_mapΣ loc nat;
  mono_listΣ event_id;
  GFunctor (agreeR (prodO (prodO (prodO (prodO (prodO (prodO gnameO gnameO) gnameO) gnameO) ZO) ZO) natO));
  ghost_varΣ (gmap Z (gname * gname * (history queue_event) * omoT * list per_key_state));
  ghost_mapΣ loc gname
].

Global Instance subG_queueΣ {Σ} : subG queueΣ Σ → queueG Σ.
Proof. solve_inG. Qed.

Section Queue_def_lemma.
Context `{!noprolG Σ, !atomicG Σ, !queueG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γm γms γmw : gname) (lb ub keyv : Z) (l node : loc) (nodes : gset gname)
  (kS : gmap Z (gname * gname * (history queue_event) * omoT * list per_key_state)) (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history queue_event) (Ed : history unit) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state)) (OL : list ((Z * (gname * gname * (history queue_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname) (Glvl : list (gname * gname * gname)) (ML TL : nat).

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Definition queueN (N : namespace) := N .@ "queue".

Definition OmoSeenEvent γ e : vProp :=
  ∃ e', OmoEq γ e e' ∗ OmoEview γ {[e']}.

Definition OmoHbSingleton γ γ' e e' : vProp :=
  ∃ e'', OmoEq γ' e' e'' ∗ OmoHb γ γ' e e''.

Definition NodeTracked' γr γgn γn n : vProp :=
  NodeTracked γr γn n ∗ ⎡n ↪[γgn]□ γn⎤.

(** Skiplist version of `OmoSeenEvent`, which includes observation of upper-level message of logical deletion
    if the `e` is the message of logical deletion on the bottom level *)
Definition OmoSeenEventS γr γgn γ e : vProp :=
  OmoSeenEvent γ e ∗
  ∃ (eV : omo_event loc_event) oloc tval,
    OmoEinfo γ e eV ∗ ⌜ (loc_event_msg eV.(type)).1 = #(oloc &ₜ tval) ⌝ ∗
    if decide (tval = 0%Z) then emp
    else
      ∃ node (genk : nat) (keyv : Z) (Vk : view) Glvl (nxt : loc),
      NodeTracked' γr γgn γ node ∗
      meta node nroot (genk, keyv, Vk, Glvl, nxt) ∗
      [∗ list] glvl ∈ drop 1 Glvl,
        ∃ esl elf oloc eVlf,
          ⎡mono_list_lb_own glvl.2 esl⎤ ∗ ⌜ last esl = Some elf ⌝ ∗
          OmoEinfo glvl.1.1 elf eVlf ∗ ⌜ (loc_event_msg eVlf.(type)).1 = #(oloc &ₜ 1%Z) ⌝ ∗
          OmoSeenEvent glvl.1.1 elf.

(** Skiplist version of `OmoHbSingleton`, which includes observation of upper-level message of logical deletion
    if the `e` is the message of logical deletion on the bottom level *)
Definition OmoHbSingletonS γr γgn γ γ' e e' : vProp :=
  OmoHbSingleton γ γ' e e' ∗
  ∃ (eV : omo_event loc_event) oloc tval,
    OmoEinfo γ' e' eV ∗ ⌜ (loc_event_msg eV.(type)).1 = #(oloc &ₜ tval) ⌝ ∗
    if decide (tval = 0%Z) then emp
    else
      ∃ node (genk : nat) (keyv : Z) (Vk : view) Glvl (nxt : loc),
      NodeTracked' γr γgn γ' node ∗
      meta node nroot (genk, keyv, Vk, Glvl, nxt) ∗
      [∗ list] glvl ∈ drop 1 Glvl,
        ∃ esl elf oloc eVlf,
          ⎡mono_list_lb_own glvl.2 esl⎤ ∗ ⌜ last esl = Some elf ⌝ ∗
          OmoEinfo glvl.1.1 elf eVlf ∗ ⌜ (loc_event_msg eVlf.(type)).1 = #(oloc &ₜ 1%Z) ⌝ ∗
          OmoHbSingleton γ glvl.1.1 e elf.

(* Relation `R li'` holds for all li' s.t. li' is GenLink-earlier than li *)
Definition GenLinkPrevInv γkg gen i li (R : linkT → vProp) : vProp :=
  ∃ GL γgl st links,
    ⎡ mono_list_lb_own γkg GL ⎤ ∗ ⌜ GL !! gen = Some (γgl, st) ⌝ ∗
    ⎡ mono_list_lb_own γgl links ⎤ ∗ ⌜ links !! i = Some li ⌝ ∗
    ([∗ list] li' ∈ take i links, R li') ∗
    [∗ list] x' ∈ take gen GL,
      ∃ γgl' st' links',
        ⌜ x' = (γgl', st') ⌝ ∗
        ⎡ mono_list_auth_pown γgl' links' ⎤ ∗
        [∗ list] li' ∈ links', R li'.

(* `R keyv''` holds for all `keyv''` in edge set of `li` *)
Definition EdgeSetInv γr γgn li (R : Z → vProp) : vProp :=
  ∃ eVl node' node'' tval (keyv keyv' : Z),
    OmoEinfo li.(node) li.(eid) eVl ∗ ⌜ (loc_event_msg eVl.(type)).1 = #(Some node'' &ₜ tval) ⌝ ∗
    NodeTracked' γr γgn li.(node) node' ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta node' nroot (genk, keyv, Vk, Glvl, nxt)) ∗
    (∃ (genk' : nat) (Vk' : view) Glvl' (nxt' : loc), meta node'' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
    [∗ list] keyv'' ∈ Zseq keyv (keyv' - 1)%Z, R keyv''.

Definition EdgeSetInvSeen γkn γr γgn li : Z → vProp :=
  (λ keyv, ∃ γk γks γkg gen i,
    ⎡ keyv ↪[γkn]□ (γk, γks) ⎤ ∗ OmoGname γk γkg ∗
    GenLinkPrevInv γkg gen i li (λ li', OmoSeenEventS γr γgn li'.(node) li'.(eid)))%I.

Definition EdgeSetInvHb γkn γr γgn γk li e : Z → vProp :=
  (λ keyv, ∃ γk' γks γkg gen i,
    ⎡ keyv ↪[γkn]□ (γk', γks) ⎤ ∗ OmoGname γk' γkg ∗
    GenLinkPrevInv γkg gen i li (λ li', OmoHbSingletonS γr γgn γk li'.(node) e li'.(eid)))%I.

(* Each link associated to `gen`th generation should shadow all GenLink-earlier links. *)
Definition GenLink_ShadowedBy γr γgn γkg GL (k : Z) : vProp :=
  [∗ list] gen↦x ∈ GL,
    ∃ γgl st,
      ⌜ x = (γgl, st) ⌝ ∗
      if decide (st.1 = false ∧ gen ≠ 0)
      then
        (* Special case: Just assert the information of prior generation *)
        ∃ V, ⎡ mono_list_idx_own γkg (gen - 1) (γgl, (true, V)) ⎤
      else
        (* Normal case *)
        ∃ links,
          ⎡ mono_list_auth_own γgl (1/2)%Qp links ⎤ ∗
          [∗ list] i↦li ∈ links,
            GenLinkPrevInv γkg gen i li (λ li', ShadowedBy γr li' li) ∗

            (* Invariant: `links` is sorted in the order that
               edges of a node with key value `k` (in fact, this node is unique) comes before the other edges. *)
            ∃ ni (keyvi : Z),
              NodeTracked' γr γgn li.(node) ni ∗
              (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta ni nroot (genk, keyvi, Vk, Glvl, nxt)) ∗
              if decide (keyvi = k)
              then ∀ j, ⌜ j < i ⌝ -∗ ∃ (lj : linkT),
                ⎡ mono_list_idx_own γgl j lj ⎤ ∗ ⌜ lj.(node) = li.(node) ⌝
              else emp.

Definition InEdgeSet γr γgn (li : linkT) (k : Z) : vProp :=
  ∃ node1 node2 tval (keyv1 keyv2 : Z) eVl,
    NodeTracked' γr γgn li.(node) node1 ∗
    OmoEinfo li.(node) li.(eid) eVl ∗

    (∃ (genk1 : nat) (Vk1 : view) Glvl1 (nxt1 : loc), meta node1 nroot (genk1, keyv1, Vk1, Glvl1, nxt1)) ∗
    (∃ (genk2 : nat) (Vk2 : view) Glvl2 (nxt2 : loc), meta node2 nroot (genk2, keyv2, Vk2, Glvl2, nxt2)) ∗
    ⌜ (loc_event_msg eVl.(type)).1 = #(Some node2 &ₜ tval) ∧ (keyv1 ≤ k < keyv2)%Z ⌝.

(* Condition for happens-before condition with marking on the edge:
    If current state is `false` (i.e. key does not exist)
      but this edge `li` is from a node with the same key,
    then the algorithm must have checked and seen the marking. *)
Definition HbMarkCond γr γgn γk (k : Z) e li (st : per_key_state) lb : vProp :=
  ∃ n (keyvn : Z),
    NodeTracked' γr γgn li.(node) n ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n nroot (genk, keyvn, Vk, Glvl, nxt)) ∗
    if decide (st.1 = false ∧ keyvn = k ∧ k ≠ lb)
    then
      ∃ γm γms γmw (em : event_id),
        meta (n >> 3) nroot (γm, γms, γmw) ∗
        ⎡ mono_list_idx_own γmw 1 em ⎤ ∗
        OmoHbSingleton γk γm e em
    else emp.

(* Each event in each per-key OMO happens-after all links (1) in the OldestPath (2) GenLink-earlier than `li` *)
Definition HbLinksInner γkn γr γgn γk γkg k e gen lb : vProp :=
  ∃ γgl st li i p,
    ⎡ mono_list_idx_own γkg gen (γgl, st) ⎤ ∗
    ⎡ mono_list_idx_own γgl i li ⎤ ∗
    InEdgeSet γr γgn li k ∗
    HbMarkCond γr γgn γk k e li st lb ∗

    OldestPath γr li.(node) p ∗
    [∗ list] li' ∈ li :: p,
      (* Observation of each link in OldestPath *)
      OmoHbSingletonS γr γgn γk li'.(node) e li'.(eid) ∗
      (* Observation of all GenLink-earlier links of the link `li'` *)
      EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γk li' e).

Definition HbLinks γkn γr γgn γk γkg k omo lb : vProp :=
  ∀ e eidx, ⌜ lookup_omo omo eidx = Some e ⌝ -∗ HbLinksInner γkn γr γgn γk γkg k e (gen_of eidx) lb.

Definition PerKeyOmoInv γkn γr γgn kN lb : vProp :=
  [∗ map] k↦s∈kN,
    ∃ γk γks E omo γkg GL,
      ⌜ s = (γk, γks) ∧ length omo = length GL ⌝ ∗
      OmoGname γk γkg ∗ ⎡ k ↪[γkn]□ (γk, γks) ⎤ ∗
      OmoAuth γk γks (1/2)%Qp E omo GL.*2 queue_interpretable ∗
      (* GL (GenLink): collection of links for each generation of `omo` *)
      (* Note: the other half ownership exists at `LatestPath` *)
      ⎡ mono_list_auth_own γkg (1/2)%Qp GL ⎤ ∗
      GenLink_ShadowedBy γr γgn γkg GL k ∗
      HbLinks γkn γr γgn γk γkg k omo lb.

Definition LinkTrackedByOMO γkn γl el keyv gen st : vProp :=
  ∃ γk γks γkg γgl links i,
    ⎡ keyv ↪[γkn]□ (γk, γks) ⎤ ∗ OmoGname γk γkg ∗
    ⎡ mono_list_idx_own γkg gen (γgl, st) ⎤ ∗
    ⎡ mono_list_lb_own γgl links ⎤ ∗ ⌜ links !! i = Some (Link γl el) ⌝.

(* View-dependent resource related to each node *)
Definition NodeResource γkn γr γgn γl node' keyv (nxt : loc) Glvl : vProp :=
  (* Observation of every link in the oldest path *)
  (∃ p, OldestPath γr γl p ∗
    [∗ list] (li : linkT) ∈ p,
      (* Observation of each link in OldestPath *)
      OmoSeenEventS γr γgn li.(node) li.(eid) ∗
      (* Observation of all GenLink-earlier links of the link `li` *)
      EdgeSetInv γr γgn li (EdgeSetInvSeen γkn γr γgn li)) ∗

  (* Observation of initialization of mark field *)
  (∃ γm γms γmw, meta (node' >> 3) nroot (γm, γms, γmw) ∗ OmoEview γm {[0]}) ∗

  (* Observation of initialization of each `next` pointers *)
  ([∗ list] glvl ∈ Glvl, OmoEview glvl.1.1 {[ 0 ]}) ∗

  (* non-atomic points to resources *)
  ∃ q,
    node' ↦{q} #keyv ∗ (* `key` field *)
    (node' >> 1) ↦{q} #nxt ∗ (* `next` field *)
    (node' >> 2) ↦{q} #(length Glvl - 1)%nat. (* `topLevel` field *)

Definition NodeLastLink γp γl (esl : list event_id) node l : vProp :=
  ∃ elf eVlf oloc tval,
    OmoEinfo γl elf eVlf ∗ ⌜ last esl = Some elf ∧ (loc_event_msg eVlf.(type)).1 = #(oloc &ₜ tval) ⌝ ∗
    if decide (tval = 0%Z)
    then ⎡node ↪[γp] 0⎤ (* If last edge has tag = 0, then this node should be in the latest path of the skiplist from head *)
    else ⌜ node ≠ l ⌝.

(* Invariant of links from sentinel node with upper bound: only null message exist *)
Definition LastNodeLinkInv γl (esl : list event_id) Vk : vProp :=
  ∃ eVl, OmoEinfo γl 0 eVl ∗ ⌜ esl = [0] ∧ loc_event_msg eVl.(type) = (#null, Vk) ⌝.

Definition NodeLevelLinkInv γr γkn γgn γl γls lb (esl : list event_id) keyv genk Vk (nlvl : nat) (l node : loc) : vProp :=
  [∗ list] genl↦el ∈ esl,
    ∃ eVl node' tval Vm keyv' Vk' Glvl',
      (** Invariant for message:
          1. No null value for non-last link.
          2. tag = 1 is possible only at the latest timestamp.
          3. tag = 1 is impossible for the very first node in the list. *)
      OmoEinfo γl el eVl ∗
      ⌜ loc_event_msg eVl.(type) = (#((Some node') &ₜ tval), Vm)
      ∧ (tval = 0%Z ∨ (tval = 1%Z ∧ node ≠ l)) ⌝ ∗
      match genl with
      | 0 => ⌜ tval = 0%Z ∧ Vm = Vk ⌝
      | _ => ∃ omo' e' eVl' node'',
              OmoSnapOmo γl γls omo' ∗ OmoEinfo γl e' eVl' ∗
              ⌜ omo_write_op omo' !! (genl - 1)%nat = Some e'
              ∧ (loc_event_msg eVl'.(type)).1 = #((Some node'') &ₜ 0) ⌝
      end ∗

    (* If there is a marked outgoing edge, then this node is marked
        and the message view of the edge includes the message view of the marking *)
    (if decide (nlvl = 0 ∧ tval = 1%Z)
    then
      ∃ γm γms γmw (e : event_id) eV,
        meta (node >> 3) nroot (γm, γms, γmw) ∗
        ⎡ mono_list_idx_own γmw 1 e ⎤ ∗ OmoEinfo γm e eV ∗
        ⌜ (loc_event_msg eV.(type)).2 ⊑ Vm ⌝
    else emp) ∗

    (** Invariant with next node:
        1.  The current message happens-after (1) write of next node's key and (2) all links in the OldestPath of the next node.
            This is represented by `Vk' ⊑ Vm`.
        2.  Key value increases (may not be strict; strict increasing is only guaranteed on the bottom level)

        (Below is only relevant if current link is on the bottom level)
        3.  Current link is tracked as a valid predecessor of next node.
        4.  Current link is mapped to some generation of each related per-key OMO. *)
    (∃ (genk' : nat) (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
    (∃ γl', NodeTracked' γr γgn γl' node') ∗
    ⌜ nlvl < length Glvl' ∧ Vk' ⊑ Vm ∧ (keyv ≤ keyv')%Z ⌝ ∗ (* 1, 2 *)
    match nlvl with
    | 0 => ⌜ (keyv < keyv')%Z ⌝ ∗ @{Vm} OmoSeenEventS γr γgn γl el ∗
      @{Vm} EdgeSetInv γr γgn (Link γl el) (EdgeSetInvSeen γkn γr γgn (Link γl el)) ∗
      (* 3 *)
      (∃ γl', NodeTracked' γr γgn γl' node' ∗ LinkPointsTo γr (Link γl el) γl') ∗
      (* 4 *)
      (∃ V, LinkTrackedByOMO γkn γl el keyv genk (bool_decide (keyv ≠ lb), V) ∗ ⌜ V ⊑ Vm ⌝) ∗
      [∗ list] keyv'' ∈ Zseq (keyv + 1)%Z (keyv' - 1)%Z, ∃ gen V, LinkTrackedByOMO γkn γl el keyv'' gen (false, V) ∗ ⌜ V ⊑ Vm ⌝
    | S _ => emp
    end.

Definition NodeLevelInv γr γkn γp γgn γl γls γw (nlvl : nat) lb ub l node' genk keyv Vk nxt : vProp :=
  ∃ El omol mol Vb,
    OmoAuth γl γls (1/2)%Qp El omol mol loc_interpretable ∗
    @{Vb} append_only_loc (nxt >> nlvl) γl ∅ cas_only ∗
    ⎡ mono_list_auth_own γw (1/2)%Qp (omo_write_op omol) ⎤ ∗

    ( if decide (keyv ≠ ub)
      then NodeLevelLinkInv γr γkn γgn γl γls lb (omo_write_op omol) keyv genk Vk nlvl l node'
      else LastNodeLinkInv γl (omo_write_op omol) Vk) ∗

    match nlvl with
    | 0 => NodeLastLink γp γl (omo_write_op omol) node' l
    | S _ => ⎡ mono_list_auth_own γw (1/2)%Qp (omo_write_op omol) ⎤
    end.

Definition NodeMarkInv γkn n γl keyv genk lb ub Vk : vProp :=
  ∃ γm γms γmw Em omom mom Vb,
    meta (n >> 3) nroot (γm, γms, γmw) ∗
    OmoAuth γm γms (1/2)%Qp Em omom mom loc_interpretable ∗
    @{Vb} append_only_loc (n >> 3) γm ∅ cas_only ∗
    ⎡ mono_list_auth_own γmw 1 (omo_write_op omom) ⎤ ∗
    ⌜ 1 ≤ length omom ≤ 2 ⌝ ∗

    (* First message is `false` *)
    (∃ eV, OmoEinfo γm 0 eV ∗ ⌜ omo_write_op omom !! 0 = Some 0 ∧ loc_event_msg eV.(type) = (#false, Vk) ⌝ ∗
        if decide (keyv ≠ ub)
        then (∃ el V, LinkTrackedByOMO γkn γl el keyv genk (bool_decide (keyv ≠ lb), V) ∗ ⌜ V ⊑ Vk ⌝)
        else emp) ∗

    (* If second message exists, then it is `true` *)
    match omo_write_op omom !! 1 with
    | Some e =>
        ∃ eV Vm,
          OmoEinfo γm e eV ∗ ⌜ loc_event_msg eV.(type) = (#true, Vm) ⌝ ∗
          (∃ el V, LinkTrackedByOMO γkn γl el keyv (genk + 1) (false, V) ∗ ⌜ V ⊑ Vm ⌝)
    | None => emp
    end.

Definition NodesInv γkn γr γp γgn nodes lb ub l (ML : nat) : vProp :=
  [∗ set] γl ∈ nodes,
    ∃ node (genk : nat) (keyv : Z) (Vk : view) (Glvl : list (gname * gname * gname)) (nxt : loc),
      NodeTracked' γr γgn γl node ∗

      meta node nroot (genk, keyv, Vk, Glvl, nxt) ∗
      ⌜ Glvl.*1.*1 !! 0 = Some γl ∧ (length Glvl ≤ ML + 1)%nat
      ∧ (if decide (keyv = lb ∨ keyv = ub) then (length Glvl = ML + 1)%nat else True)
      ∧ (lb ≤ keyv ≤ ub)%Z ∧ (keyv = lb ↔ node = l) ⌝ ∗
      @{Vk} NodeResource γkn γr γgn γl node keyv nxt Glvl ∗
      NodeMarkInv γkn node γl keyv genk lb ub Vk ∗
      [∗ list] nlvl↦glvl ∈ Glvl,
        NodeLevelInv γr γkn γp γgn glvl.1.1 glvl.1.2 glvl.2 nlvl lb ub l node genk keyv Vk nxt.

Definition LastLinkInLastGen γkn γr γgn γl elf keyv GL (linksCond : bool) : vProp :=
  ∃ γk γks γkg γgl st links,
    ⎡ keyv ↪[γkn]□ (γk, γks) ⎤ ∗ OmoGname γk γkg ∗
    ⎡ mono_list_auth_own γkg (1/2)%Qp GL ⎤ ∗ ⌜ last GL = Some (γgl, st) ⌝ ∗
    (* `elf` is the last link in the last generation of matching per-key OMO *)
    ⎡ mono_list_auth_own γgl (1/2)%Qp links ⎤ ∗ ⌜ last links = Some (Link γl elf) ⌝ ∗
    (* If `linksCond = true`, then every link `li` in `links` should be from the node `γl` *)
    ⌜ if linksCond
    then Forall (λ li, li.(node) = γl) links
    else True ⌝.

Definition LatestPathInternal γkn γr γp γgn node node' : vProp :=
  ∃ γl γl' γw (genk : nat) (keyv keyv' : Z) esl links elf eVlf tval Vmf,
    NodeTracked' γr γgn γl node ∗ NodeTracked' γr γgn γl' node' ∗
    (* node ↦ node' is a valid connection *)
    OmoEinfo γl elf eVlf ∗ ⌜ loc_event_msg eVlf.(type) = (#((Some node') &ₜ tval), Vmf) ⌝ ∗
    (if decide (tval = 0%Z) then emp else ⎡ node ↪[γp] 0 ⎤) ∗
    (* `elf` is the last written message *)
    ⎡ mono_list_auth_own γw (1/2)%Qp esl ⎤ ∗ ⌜ last esl = Some elf ⌝ ∗
    (* `elf` is the last incoming edge to the next node *)
    PointedBy γr γl' links PBOwn ∗ ⌜ last links = Some (Link γl elf) ⌝ ∗
    (∃ (Vk : view) Glvl (nxt : loc), meta node nroot (genk, keyv, Vk, Glvl, nxt) ∗ ⌜ Glvl.*2 !! 0 = Some γw ⌝) ∗
    (* Key increases *)
    (∃ (genk' : nat) (Vk' : view) Glvl' (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
    ⌜ (keyv < keyv')%Z ⌝ ∗
    (* `LastLinkInLastGen` resources *)
    [∗ list] keyv'' ∈ Zseq keyv (keyv' - 1)%Z,
      ∃ GL, LastLinkInLastGen γkn γr γgn γl elf keyv'' GL (bool_decide (keyv'' = keyv)) ∗
        ⌜ if decide (keyv'' = keyv)
          then if decide (tval = 0%Z)
                then genk + 1 ≤ length GL ≤ genk + 2 ∧ (length GL = (genk + 2)%nat → ∃ V, last GL.*2 = Some (false, V))
                else genk = length GL - 2 ∧ 2 ≤ length GL ∧ (∃ V, last GL.*2 = Some (false, V) ∧ V ⊑ Vmf)
          else ∃ V, last GL.*2 = Some (false, V) ∧ V ⊑ Vmf ⌝.

Definition LatestPath γkn γr γp γgn LP : vProp :=
  [∗ list] i↦node ∈ LP,
    ∀ node', ⌜ LP !! (i + 1)%nat = Some node' ⌝ -∗ LatestPathInternal γkn γr γp γgn node node'.

(* Invariant for the last node (with value `ub`) *)
Definition LnodeInv LP ub : vProp :=
  ∃ (Lnode : loc) (VLk : view) Glvl (nxt : loc),
    meta Lnode nroot (0, ub, VLk, Glvl, nxt) ∗
    ⌜ last LP = Some Lnode ⌝.

Definition dom_valid (d : gset Z) lb ub : Prop :=
  ∀ z, (lb ≤ z)%Z → (z < ub)%Z → z ∈ d.

Definition LP_valid LP LPN : Prop :=
  ∀ node, node ∈ LPN → node ∈ LP.

Definition NG_NodeTracked γr γgn NG : vProp :=
  [∗ map] node↦γn ∈ NG, NodeTracked' γr γgn γn node.

Definition QueueInternalInv γg l : vProp :=
  ∃ γkn γr γp γgn lb ub ML kN nodes LP LPN NG,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤ ∗

    (* For reachability analysis *)
    ReachableInv γr nodes ∗

    ⎡ghost_map_auth γkn 1 kN⎤ ∗
    ⎡ghost_map_auth γp 1 (gset_to_gmap 0 LPN)⎤ ∗ (* Remembers all nodes the LP *)
    ⎡ghost_map_auth γgn 1 NG⎤ ∗

    PerKeyOmoInv γkn γr γgn kN lb ∗
    NodesInv γkn γr γp γgn nodes lb ub l ML ∗
    LatestPath γkn γr γp γgn LP ∗ (* LP denotes the latest path from head *)
    LnodeInv LP ub ∗
    NG_NodeTracked γr γgn NG ∗

    ⌜ dom_valid (dom kN) lb ub ∧ LP_valid LP LPN ∧ LPN ⊆ dom NG
    ∧ LP !! 0 = Some l ∧ (lb < ub)%Z ⌝.

Definition InternInv N γg l := inv (queueN N) (QueueInternalInv γg l).

(* Ownership of per-key history E.
   Internally implemented as half-ownership of OmoAuth for the per-key history *)
Definition Key γg l k E : vProp :=
  ∃ γkn γr γp γgn lb ub ML γk γks omo stlist,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤ ∗
    ⎡k ↪[γkn]□ (γk, γks)⎤ ∗
    OmoAuth γk γks (1/2) E omo stlist queue_interpretable.

Definition SeenKey (N : namespace) γg l (k : Z) M : vProp :=
  ∃ γkn γr γp γgn lb ub ML γk γks γh Vk,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤ ∗

    (* Observation of per-key events `M` *)
    ⎡k ↪[γkn]□ (γk, γks)⎤ ∗
    OmoEview γk M ∗

    (* Main invariant *)
    InternInv N γg l ∗

    (* Observation of initialization of the head node *)
    NodeTracked' γr γgn γh l ∗ InitNode γr γh ∗
    (∃ Glvl (nxt : loc), meta l nroot (0, lb, Vk, Glvl, nxt)) ∗
    OmoEview γh {[ 0 ]} ∗ ⊒Vk ∗
    ⌜ (lb < k < ub)%Z ⌝.

Definition MaxLevel γg (ML : nat) : vProp :=
  ∃ γkn γr γp γgn lb ub,
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤.

Definition KeyDomain γg (lb ub : Z) : vProp :=
  ∃ γkn γr γp γgn ML,
    ⎡ own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML)) ⎤ ∗
    ⌜ (lb + 1 ≤ ub - 1)%Z ⌝.

Global Instance OmoHbSingletonS_objective γr γgn γ γ' e e' : Objective (OmoHbSingletonS γr γgn γ γ' e e').
Proof. apply _. Qed.
Global Instance OmoHbSingletonS_timeless γr γgn γ γ' e e' : Timeless (OmoHbSingletonS γr γgn γ γ' e e').
Proof. apply _. Qed.
Global Instance OmoHbSingletonS_persistent γr γgn γ γ' e e' : Persistent (OmoHbSingletonS γr γgn γ γ' e e').
Proof. apply _. Qed.
Global Instance OmoSeenEventS_timeless γr γgn γ e : Timeless (OmoSeenEventS γr γgn γ e).
Proof. apply _. Qed.
Global Instance OmoSeenEventS_persistent γr γgn γ e : Persistent (OmoSeenEventS γr γgn γ e).
Proof. apply _. Qed.
Global Instance NodeLastLink_objective γp γl esl node l : Objective (NodeLastLink γp γl esl node l).
Proof. repeat (apply exists_objective; intros). destruct (decide (x2 = 0%Z)); apply _. Qed.
Global Instance NodeLastLink_timeless γp γl esl node l : Timeless (NodeLastLink γp γl esl node l).
Proof. repeat (apply bi.exist_timeless; intros). destruct (decide (x2 = 0%Z)); apply _. Qed.
Global Instance SkipInternalInv_objective γg l : Objective (QueueInternalInv γg l).
Proof. apply _. Qed.
Global Instance SkipInternalInv_timeless γg l : Timeless (QueueInternalInv γg l).
Proof. apply _. Qed.
Global Instance NodeLevelLinkInv_persistent γr γkn γgn γl γls lb esl keyv genk Vk nlvl l node :
  Persistent (NodeLevelLinkInv γr γkn γgn γl γls lb esl keyv genk Vk nlvl l node).
Proof. apply _. Qed.
Global Instance NodeLevelLinkInvLastNodeLinkInv_persistent keyv ub γr γkn γgn γl γls lb omol genk Vk nlvl l node :
  Persistent (if decide (keyv ≠ ub)
            then NodeLevelLinkInv γr γkn γgn γl γls lb (omo_write_op omol) keyv genk Vk nlvl l node
            else LastNodeLinkInv γl (omo_write_op omol) Vk).
Proof. destruct (decide (keyv ≠ ub)); apply _. Qed.

(******** Loop invariants for traversal ********)

(* Observation of message of tag = 0 for a given node somewhere in the upper level *)
Definition ObserveAlive γkeyv (pn : loc) (pvl : list val) lvl M : vProp :=
  ∃ lvl' Glvl' γl' γw' M' e' eV',
    ⌜ ((pvl !! lvl' = Some #pn ∧ lvl < lvl') ∨ (lvl' = lvl)) (* Either upper level or current level *)
    ∧ Glvl'.*1.*1 !! lvl' = Some γl' ∧ Glvl'.*2 !! lvl' = Some γw'
    ∧ (∃ oloc, (loc_event_msg eV'.(type)).1 = #(oloc &ₜ 0%Z)) ⌝ ∗
    (∃ (genk' : nat) (keyv' : Z) (Vk' : view) (nxt' : loc),
      meta pn nroot (genk', keyv', Vk', Glvl', nxt')) ∗
    HbIncluded γkeyv γl' M M' Persist ∗
    OmoUB γl' M' e' ∗
    OmoEinfo γl' e' eV' ∗
    (∃ idx, ⎡mono_list_idx_own γw' idx e'⎤).

Definition FindLoopInv1InnerCase γkeyv l pn (pvl : list val) lvl M ML : vProp :=
  (if decide (lvl = ML) then ⌜ pn = l ⌝
  else ObserveAlive γkeyv pn pvl (lvl + 1) M ∗ ⌜ pvl !! (lvl + 1)%nat = Some #pn ⌝)%I.

Global Instance FindLoopInv1InnerCase_persistent γkeyv l pn pvl lvl M ML :
  Persistent (FindLoopInv1InnerCase γkeyv l pn pvl lvl M ML).
Proof. rewrite /FindLoopInv1InnerCase. destruct (decide (lvl = ML)); apply _. Qed.

Definition FindLoopInv1Inner γr γgn keyv γkeyv (l pn : loc) M pvl svl lvl ML V : vProp :=
  ⌜ (length pvl = ML + 1 ∧ length svl = ML + 1)%nat ⌝ ∗

  ([∗ list] gen↦pv ∈ take (ML - lvl) (reverse pvl),
    ∃ (node' : loc) (keyv' : Z) (Vk' : view) Glvl' γl',
      ⌜ pv = #node' ∧ (keyv' < keyv)%Z ∧ Glvl'.*1.*1 !! (ML - gen)%nat = Some γl' ∧ Vk' ⊑ V ⌝ ∗
      (∃ (genk' : nat) (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
      (∃ γl, NodeTracked' γr γgn γl node') ∗ @{V} OmoEview γl' {[ 0 ]}) ∗

  ([∗ list] gen↦sv ∈ take (ML - lvl) (reverse svl),
    ∃ (node' : loc) (keyv' : Z) Glvl' γl' (Vk' : view),
      ⌜ sv = #node' ∧ (keyv ≤ keyv')%Z ∧ Glvl'.*1.*1 !! (ML - gen)%nat = Some γl' ∧ Vk' ⊑ V ⌝ ∗
      (∃ (genk' : nat) (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
      (∃ γl, NodeTracked' γr γgn γl node') ∗ @{V} OmoEview γl' {[ 0 ]}) ∗

  FindLoopInv1InnerCase γkeyv l pn pvl lvl M ML.

(* Loop invariant for `queue_find_inner_level` *)
Definition FindLoopInv1 γr γgn keyv γkeyv (l PL SL lc : loc) M lvl ML V0 : vProp :=
  ∃ pvl svl (pn : loc) V,
    PL ↦∗ pvl ∗ SL ↦∗ svl ∗
    lc ↦ #pn ∗ (lc >> 1) ↦ - ∗ (lc >> 2) ↦ - ∗ ⊒V ∗ ⌜ V0 ⊑ V ⌝ ∗
    FindLoopInv1Inner γr γgn keyv γkeyv l pn M pvl svl lvl ML V.

Definition IsWriteEvent γr γgn γl (el : event_id) (lvl : nat) : vProp :=
  ∃ (n : loc) (γw : gname) gen,
    NodeTracked' γr γgn γl n ∗
    (∃ (genk : nat) (keyv : Z) (Vk : view) Glvl (nxt : loc),
      meta n nroot (genk, keyv, Vk, Glvl, nxt) ∗
      ⌜ Glvl.*1.*1 !! lvl = Some γl ∧ Glvl.*2 !! lvl = Some γw ⌝) ∗
    ⎡mono_list_idx_own γw gen el⎤.

Definition FindLoopInv2Bottom (p : list linkT) (pidx : nat) γr γgn γh γkeyv (pvl : list val) keyv ML V pn cn M keyvc : vProp :=
  ∃ (Lz : list Z) lih lip lif zp zf eVlf hn tvalf ph,
    ⌜ p !! 0 = Some lih ∧ length p = length Lz
    ∧ p !! pidx = Some lip ∧ last p = Some lif
    ∧ Lz !! pidx = Some zp ∧ last Lz = Some zf
    ∧ (zp < keyv)%Z ∧ (zf < keyvc)%Z
    ∧ (loc_event_msg eVlf.(type)).1 = #(Some cn &ₜ tvalf) ⌝ ∗

    NodeTracked' γr γgn lip.(node) pn ∗
    OmoEinfo lif.(node) lif.(eid) eVlf ∗
    OldestPath γr lih.(node) ph ∗ PathConsistency γr (ph ++ p) ∗
    (∃ γl, NodeTracked' γr γgn γl cn ∗ LinkPointsTo γr lif γl) ∗

    (* Invariant on the first node during traversal *)
    NodeTracked' γr γgn lih.(node) hn ∗
    ObserveAlive γkeyv hn pvl 0 M ∗

    (* Condition on the first edge *)
    ( if decide (ML = 0) then ⌜ lih.(node) = γh ⌝
    else ∃ (n : loc), ⌜ pvl !! 1 = Some #n ⌝ ∗ NodeTracked' γr γgn lih.(node) n) ∗

    (* Every link in `p` is write event *)
    ([∗ list] li ∈ p, IsWriteEvent γr γgn li.(node) li.(eid) 0) ∗

    (* We acquired every message view *)
    ([∗ list] li ∈ p,
      ∃ eVl vm Vm,
        OmoEinfo li.(node) li.(eid) eVl ∗ ⌜ loc_event_msg eVl.(type) = (vm, Vm) ∧ Vm ⊑ V ⌝) ∗

    (* It is possible to read each link in the `p` *)
    ([∗ list] li ∈ p,
      ∃ M', HbIncluded γkeyv li.(node) M M' Persist ∗ OmoUB li.(node) M' li.(eid)) ∗

    (* Monotone increase of key values *)
    (⌜ ∀ i i' z z', Lz !! i = Some z → Lz !! i' = Some z' → i < i' → (z < z')%Z ⌝) ∗

    (* `Lz` is a list of key values for each node recorded in `p` *)
    ([∗ list] li;z ∈ p;Lz,
      ∃ n, NodeTracked' γr γgn li.(node) n ∗
        (∃ (genk : nat) (Vk : view) Glvl (nxt : loc),
          meta n nroot (genk, z, Vk, Glvl, nxt))) ∗

    (* `p` is well-defined. *)
    (∀ i li li', ⌜ p !! i = Some li ⌝ -∗ ⌜ p !! (i + 1)%nat = Some li' ⌝ -∗
      ∃ eVl n tval,
        OmoEinfo li.(node) li.(eid) eVl ∗ ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ tval) ⌝ ∗
        NodeTracked' γr γgn li'.(node) n) ∗

    (* Nodes between prev and curr are logically deleted *)
    [∗ list] li ∈ drop (S pidx) p,
      ∃ eVl n,
        OmoEinfo li.(node) li.(eid) eVl ∗ ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ 1%Z) ⌝.

Global Instance FindLoopInv2Bottom_persistent p pidx γr γgn γh γkeyv pvl keyv ML V pn cn M keyvc :
  Persistent (FindLoopInv2Bottom p pidx γr γgn γh γkeyv pvl keyv ML V pn cn M keyvc).
Proof. rewrite /FindLoopInv2Bottom. destruct (decide (ML = 0)); apply _. Qed.

Definition FindLoopInv2Inner γr γgn γh γkeyv pvl keyv ML lvl V pn cn M : vProp :=
  ∃ (keyvp keyvc : Z) (Vkp Vkc : view) (Glvlp Glvlc : list (gname * gname * gname)),
    (* meta resource for each node *)
    (∃ (genk : nat) (nxt : loc), meta pn nroot (genk, keyvp, Vkp, Glvlp, nxt)) ∗
    (∃ (genk : nat) (nxt : loc), meta cn nroot (genk, keyvc, Vkc, Glvlc, nxt)) ∗
    (* NodeTracked' resource for each node *)
    (∃ γl, NodeTracked' γr γgn γl pn) ∗ (∃ γl, NodeTracked' γr γgn γl cn) ∗
    (* Some pure conditions *)
    ⌜ (keyvp < keyv)%Z ∧ (keyvp ≤ keyvc)%Z
    ∧ Vkp ⊑ V ∧ Vkc ⊑ V ∧ is_Some (Glvlp !! lvl) ∧ is_Some (Glvlc !! lvl) ⌝ ∗

  (* Precise invariants that differ by levels *)
  (if decide (lvl = 0)
  then ∃ p, FindLoopInv2Bottom p (length p - 1) γr γgn γh γkeyv pvl keyv ML V pn cn M keyvc
  else ObserveAlive γkeyv pn pvl lvl M)%I.

Global Instance FindLoopInv2Inner_persistent γr γgn γh γkeyv pvl keyv ML lvl V pn cn M :
  Persistent (FindLoopInv2Inner γr γgn γh γkeyv pvl keyv ML lvl V pn cn M).
Proof. rewrite /FindLoopInv2Inner. destruct (decide (lvl = 0)); apply _. Qed.

Definition FindLoopInv2 γr γgn γh γkeyv pvl keyv ML lc lvl V0 M : vProp :=
  ∃ (pn cn : loc) V,
    lc ↦ #pn ∗ (lc >> 1) ↦ #cn ∗ (lc >> 2) ↦ - ∗ ⊒V ∗
    FindLoopInv2Inner γr γgn γh γkeyv pvl keyv ML lvl V pn cn M ∗
    ⌜ V0 ⊑ V ⌝.

Definition FindLoopInvBase PL SL lc ML : vProp :=
  ∃ (pvl svl : list val),
    PL ↦∗ pvl ∗ SL ↦∗ svl ∗
    lc ↦ - ∗ (lc >> 1) ↦ - ∗ (lc >> 2) ↦ - ∗
    ⌜ (length pvl = ML + 1 ∧ length svl = ML + 1)%nat ⌝.

(******** Helper lemmas ********)

Lemma Key_Linearizable γg l k E :
  Key γg l k E -∗ ⌜ Linearizability E ⌝.
Proof.
  iDestruct 1 as (???????????) "(_ & _ & M●)".
  iDestruct (OmoAuth_Linearizable with "M●") as %OMO_GOOD.
  iPureIntro. by eapply omo_compatible.
Qed.

Lemma Zseq_split (m m' M : Z) :
  (m ≤ m')%Z → (m' ≤ M)%Z → Zseq m M = Zseq m m' ++ Zseq (m' + 1)%Z M.
Proof.
  intros LEmm' LEm'M. rewrite /Zseq (_: Z.to_nat (M - m + 1) = Z.to_nat (m' - m + 1) + Z.to_nat (M - (m' + 1) + 1)); [|lia].
  rewrite seq_app fmap_app.
  have H : ∀ (len : nat), (λ n, (Z.of_nat n + m)%Z) <$> seq (Z.to_nat (m' - m + 1)) len = (λ n, (Z.of_nat n + (m' + 1))%Z) <$> seq 0 len.
  { intro len. induction len; [done|].
    rewrite !seq_S !fmap_app IHlen /= (_: ((Z.to_nat (m' - m + 1) + len)%nat + m)%Z = (len + (m' + 1))%Z); [done|lia]. }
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

Lemma NodeTracked'_agree_1 γr γgn γn n n' :
  NodeTracked' γr γgn γn n -∗ NodeTracked' γr γgn γn n' -∗ ⌜ n = n' ⌝.
Proof.
  iIntros "[H1 H1'] [H2 H2']".
  by iDestruct (NodeTracked_agree with "H1 H2") as %<-.
Qed.

Lemma big_sepL_snoc_obj {A : Type} (Φ : nat → A → vProp) (l : list A) (x : A) (V : view) :
  (@{V} ([∗ list] k↦y ∈ (l ++ [x]), Φ k y)) ⊣⊢ (@{V} (([∗ list] k↦y ∈ l, Φ k y) ∗ Φ (length l) x)).
Proof. iSplit; iIntros "H"; (iApply (view_at_mono with "H"); [done|]); by rewrite big_sepL_snoc. Qed.

Lemma big_sepL_app_obj {A : Type} (Φ : nat → A → vProp) (l1 l2 : list A) (V : view) :
  (@{V} ([∗ list] k↦y ∈ (l1 ++ l2), Φ k y)) ⊣⊢ (@{V} (([∗ list] k↦y ∈ l1, Φ k y) ∗ [∗ list] k↦y ∈ l2, Φ (length l1 + k) y)).
Proof. iSplit; iIntros "H"; (iApply (view_at_mono with "H"); [done|]); by rewrite big_sepL_app. Qed.

Lemma big_sepL_lookup_obj {A : Type} (Φ : nat → A → vProp) (l : list A) (i : nat) (x : A) (V : view) :
  TCOr (∀ (j : nat) (y : A), Affine (Φ j y)) (Absorbing (Φ i x))
  → l !! i = Some x → @{V} ([∗ list] k↦y ∈ l, Φ k y) -∗ @{V} Φ i x.
Proof. iIntros (TC Hx) "BIG". iApply (view_at_mono with "BIG"); [done|]. by iApply big_sepL_lookup. Qed.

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

Lemma OmoHbSingleton_new V γe γe' γs E omo stlist opId eVop e :
  V = eVop.(sync) →
  OmoHbToken γe γs E omo stlist opId queue_interpretable -∗
  OmoEinfo γe opId eVop -∗
  @{V} OmoSeenEvent γe' e ==∗
  OmoHbToken γe γs E omo stlist opId queue_interpretable ∗
  OmoHbSingleton γe γe' opId e.
Proof.
  iIntros (EQV) "M● #opId✓eVop ⊒e@V". subst V.
  iDestruct "⊒e@V" as (?) "[EQ #Seen]". rewrite view_at_objective_iff.
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ e' {[e']} with "M● Seen opId✓eVop") as "[M● HB]"; [set_solver-|].
  iModIntro. iFrame "M●". iExists e'. iFrame "EQ HB".
Qed.

Lemma OmoHbSingletonS_new V γr γgn γe γe' γs E omo stlist opId eVop e :
  V = eVop.(sync) →
  OmoHbToken γe γs E omo stlist opId queue_interpretable -∗
  OmoEinfo γe opId eVop -∗
  @{V} OmoSeenEventS γr γgn γe' e ==∗
  OmoHbToken γe γs E omo stlist opId queue_interpretable ∗
  OmoHbSingletonS γr γgn γe γe' opId e.
Proof.
  iIntros (EQV) "M● #opId✓eVop #⊒e@V". subst V.
  iDestruct "⊒e@V" as "[⊒e@V H]".
  iMod (OmoHbSingleton_new with "M● opId✓eVop ⊒e@V") as "[M● #opId⊒e]"; [done|].
  iDestruct "H" as (???) "(e✓eV & %eVEV & CASE)". rewrite !view_at_objective_iff.
  destruct (decide (tval = 0%Z)) as [->|NEQtval].
  - iModIntro. iFrame "M● opId⊒e".
    repeat iExists _. iFrame "e✓eV". iSplit; [done|]. done.
  - iDestruct "CASE" as (??????) "(T & HM & BIG)".
    rewrite !view_at_objective_iff.

    iAssert (|==> OmoHbToken γe γs E omo stlist opId _ ∗
      [∗ list] glvl ∈ drop 1 Glvl,
        ∃ esl elf oloc eVlf,
          ⎡mono_list_lb_own glvl.2 esl⎤ ∗ ⌜ last esl = Some elf ⌝ ∗
          OmoEinfo glvl.1.1 elf eVlf ∗ ⌜ (loc_event_msg eVlf.(type)).1 = #(oloc &ₜ 1%Z) ⌝ ∗
          OmoHbSingleton γe glvl.1.1 opId elf)%I with "[M●]" as ">[M● BIG']".
    { move: (drop 1 Glvl) => G. iInduction G as [|g G] "IH".
      - iModIntro. iFrame. done.
      - iSimpl in "BIG". iDestruct "BIG" as "[H BIG]".
        iMod ("IH" with "BIG M●") as "[M● BIG']". iClear "IH".
        iDestruct "H" as (????) "(H1 & H2 & H3 & H4 & Seen)".
        iMod (OmoHbSingleton_new with "M● opId✓eVop Seen") as "[M● #HB]"; [done|].

        rewrite !view_at_objective_iff.
        iModIntro. simpl. iFrame "M● BIG'".
        repeat iExists _. iFrame "#". }

    iModIntro. iFrame "M● opId⊒e". repeat iExists _. iFrame "e✓eV". iSplit; [done|].
    rewrite decide_False; [|lia]. repeat iExists _. iFrame "∗#".
Qed.

Lemma EdgeSetInv_update R1 R2 Res γr γgn li :
  EdgeSetInv γr γgn li R1 -∗
  Res -∗
  □(∀ keyv, (R1 keyv ∗ Res) ==∗ (R2 keyv ∗ Res))
  ==∗
  EdgeSetInv γr γgn li R2 ∗ Res.
Proof.
  iIntros "EInv Res #Upd".
  iDestruct "EInv" as (??????) "(#li✓eVl & %eVlEV & #Tnode' & #HM1 & #HM2 & BIG)".

  iAssert (|==> Res ∗ [∗ list] keyv'' ∈ Zseq keyv (keyv' - 1), R2 keyv'')%I with "[-]" as ">[Res BIG']".
  { move: (Zseq keyv (keyv' - 1)) => KL.
    iInduction KL as [|keyv'' KL] "IH" using rev_ind.
    { iModIntro. iFrame "Res". done. }

    iDestruct (big_sepL_snoc with "BIG") as "[H1 H2]".
    iMod ("IH" with "H1 Res") as "[Res BIG']".
    iMod ("Upd" $! keyv'' with "[$Res $H2]") as "[H3 Res]".
    iModIntro. iFrame "Res". iApply big_sepL_snoc. iFrame "BIG' H3". }

  iModIntro. iFrame "Res".
  repeat iExists _. iFrame "li✓eVl Tnode'".
  rewrite eVlEV. iSplit; [done|]. iFrame "HM1 HM2 BIG'".
Qed.

Lemma EdgeSetInv_update_obj R1 R2 Res γr γgn li V :
  @{V} EdgeSetInv γr γgn li R1 -∗
  Res -∗
  □(∀ keyv, (@{V} (R1 keyv) ∗ Res) ==∗ (@{V} (R2 keyv) ∗ Res))
  ==∗
  @{V} (EdgeSetInv γr γgn li R2) ∗ Res.
Proof.
  iIntros "EInv Res #Upd".
  iDestruct "EInv" as (??????) "(#li✓eVl & %eVlEV & #Tnode' & #HM1 & #HM2 & BIG)".
  rewrite !view_at_objective_iff.

  iAssert (|==> Res ∗ @{V} [∗ list] keyv'' ∈ Zseq keyv (keyv' - 1), R2 keyv'')%I with "[-]" as ">[Res BIG']".
  { move: (Zseq keyv (keyv' - 1)) => KL.
    iInduction KL as [|keyv'' KL] "IH". { iModIntro. iFrame "Res". done. }

    iSimpl in "BIG". iDestruct "BIG" as "[H BIG]".
    iMod ("IH" with "BIG Res") as "[Res BIG]". iClear "IH".
    iMod ("Upd" $! keyv'' with "[$Res $H]") as "[H Res]".

    iModIntro. simpl. iFrame "Res BIG H". }

  iModIntro. iFrame "Res".
  repeat iExists _. iFrame "li✓eVl Tnode'".
  rewrite eVlEV. iSplit; [done|]. iFrame "HM1 HM2 BIG'".
Qed.

Lemma GenLinkPrevInv_update R1 R2 Res γkg gen i li :
  GenLinkPrevInv γkg gen i li R1 -∗
  Res -∗
  □(∀ li, (R1 li ∗ Res) ==∗ (R2 li ∗ Res))
  ==∗
  GenLinkPrevInv γkg gen i li R2 ∗ Res.
Proof.
  iIntros "GInv Res #Upd".
  iDestruct "GInv" as (????) "(#GL◯ & %GLgen & #links◯ & %linksi & BIG1 & BIG2)".

  iAssert (|==> Res ∗ [∗ list] li' ∈ take i links, R2 li')%I with "[Res BIG1]" as ">[Res BIG1]".
  { move: (take i links) => L.
    iInduction L as [|li' L] "IH" using rev_ind.
    { iModIntro. iFrame "Res". done. }

    iDestruct (big_sepL_snoc with "BIG1") as "[H1 H2]".
    iMod ("IH" with "Res H1") as "[Res H1]".
    iMod ("Upd" $! li' with "[$Res $H2]") as "[H2 Res]".
    iModIntro. iFrame "Res". iApply big_sepL_snoc. iFrame "H1 H2". }

  iAssert (|==> Res ∗ [∗ list] x' ∈ take gen GL,  ∃ γgl' st' links',
    ⌜ x' = (γgl', st') ⌝ ∗ ⎡mono_list_auth_pown γgl' links'⎤ ∗
    [∗ list] li' ∈ links', R2 li')%I with "[Res BIG2]" as ">[Res BIG2]".
  { rename GL into GL'. move: (take gen GL') => GL. clear GLgen.
    iInduction GL as [|x' GL] "IH" using rev_ind.
    { iModIntro. iFrame "Res". done. }

    iDestruct (big_sepL_snoc with "BIG2") as "[H1 H2]".
    iMod ("IH" with "Res H1") as "[Res H1]".
    iDestruct "H2" as (???) "(-> & Pown & BIG)".

    iAssert (|==> Res ∗ [∗ list] li' ∈ links', R2 li')%I with "[Res BIG]" as ">[Res BIG]".
    { iInduction links' as [|li' links'] "IH'" using rev_ind.
      { iModIntro. iFrame "Res". done. }

      iDestruct (big_sepL_snoc with "BIG") as "[H1 H2]".
      iMod ("IH'" with "Res H1") as "[Res H1]".
      iMod ("Upd" $! li' with "[$H2 $Res]") as "[H2 Res]".
      iModIntro. iFrame "Res". iApply big_sepL_snoc. iFrame "H1 H2". }

    iModIntro. iFrame "Res". iApply big_sepL_snoc. iFrame "H1".
    repeat iExists _. iFrame "BIG Pown". done. }

  iModIntro. iFrame "Res".
  repeat iExists _. iFrame "GL◯ links◯ BIG1 BIG2". done.
Qed.

Lemma GenLinkPrevInv_update_obj R1 R2 Res γkg gen i li V :
  @{V} GenLinkPrevInv γkg gen i li R1 -∗
  Res -∗
  □(∀ li, (@{V} (R1 li) ∗ Res) ==∗ (@{V} (R2 li) ∗ Res))
  ==∗
  @{V} (GenLinkPrevInv γkg gen i li R2) ∗ Res.
Proof.
  iIntros "GInv Res #Upd".
  iDestruct "GInv" as (????) "(#GL◯ & %GLgen & #links◯ & %linksi & BIG1 & BIG2)".
  rewrite !view_at_objective_iff.

  iAssert (|==> Res ∗ @{V} [∗ list] li' ∈ take i links, R2 li')%I with "[Res BIG1]" as ">[Res BIG1]".
  { move: (take i links) => L.
    iInduction L as [|li' L] "IH". { iModIntro. iFrame "Res". done. }

    iSimpl in "BIG1". iDestruct "BIG1" as "[H BIG]".
    iMod ("IH" with "Res BIG") as "[Res BIG]".
    iMod ("Upd" $! li' with "[$Res $H]") as "[H Res]".
    iModIntro. simpl. iFrame. }

  iAssert (|==> Res ∗ @{V} [∗ list] x' ∈ take gen GL,  ∃ γgl' st' links',
    ⌜ x' = (γgl', st') ⌝ ∗ ⎡mono_list_auth_pown γgl' links'⎤ ∗
    [∗ list] li' ∈ links', R2 li')%I with "[Res BIG2]" as ">[Res BIG2]".
  { rename GL into GL'. move: (take gen GL') => GL. clear GLgen.
    iInduction GL as [|x' GL] "IH". { iModIntro. iFrame "Res". done. }

    iSimpl in "BIG2". iDestruct "BIG2" as "[H1 H2]".
    iMod ("IH" with "Res H2") as "[Res H2]".
    iDestruct "H1" as (???) "(-> & Pown & BIG)".

    iAssert (|==> Res ∗ @{V} [∗ list] li' ∈ links', R2 li')%I with "[Res BIG]" as ">[Res BIG]".
    { iInduction links' as [|li' links'] "IH'". { iModIntro. iFrame "Res". done. }

      iSimpl in "BIG". iDestruct "BIG" as "[H2 H1]".
      iMod ("IH'" with "Res H1") as "[Res H1]".
      iMod ("Upd" $! li' with "[$H2 $Res]") as "[H2 Res]".
      iModIntro. simpl. iFrame. }

    iModIntro. simpl. iFrame "Res H2".
    repeat iExists _. iFrame "BIG Pown". done. }

  iModIntro. iFrame "Res".
  repeat iExists _. iFrame "GL◯ links◯ BIG1 BIG2". done.
Qed.

Lemma GenLinkPrevInv_agree γr γkg gen1 gen2 i1 i2 li :
  GenLinkPrevInv γkg gen1 i1 li (λ li', ShadowedBy γr li' li) -∗
  GenLinkPrevInv γkg gen2 i2 li (λ li', ShadowedBy γr li' li) -∗
  ⌜ gen1 = gen2 ∧ i1 = i2 ⌝.
Proof.
  destruct (decide (gen1 = gen2)) as [<-|NEQgen]; last first.
  { wlog: gen1 gen2 i1 i2 NEQgen / gen1 < gen2.
    - intros. have [LT | LT] : gen1 < gen2 ∨ gen2 < gen1 by lia.
      + iApply H; try done.
      + iIntros "H1 H2". iDestruct (H with "H2 H1") as %[-> ->]; [done|done|]. done.
    - iIntros (LT) "#GInv1 #GInv2".
      iDestruct "GInv1" as (GL1 γgl1 st1 links1) "(GL1◯ & %GL1gen1 & links1◯ & %links1i1 & _)".
      iDestruct "GInv2" as (GL2 γgl2 st2 links2) "(GL2◯ & %GL2gen2 & links2◯ & %links2i2 & _ & BIG)".
      iDestruct (mono_list_lb_valid with "GL1◯ GL2◯") as %PRE.
      have GL2gen1 : GL2 !! gen1 = Some (γgl1, st1).
      { des. { by eapply prefix_lookup_Some. }
        eapply prefix_lookup_inv; try done.
        rewrite lookup_lt_is_Some. apply lookup_lt_Some in GL2gen2. lia. }
      iDestruct (big_sepL_lookup _ _ gen1 with "BIG") as "H".
      { rewrite lookup_take_Some. done. }
      iDestruct "H" as (???) "(%EQ & links & BIGSB)". inversion EQ. subst γgl' st'. clear EQ.
      iDestruct (mono_list_auth_pown_lb_valid with "links links1◯") as %PRE'.
      iDestruct (big_sepL_lookup _ _ i1 with "BIGSB") as "SB"; [by eapply prefix_lookup_Some|].
      by iDestruct (ShadowedBy_irrefl with "SB") as %?. }

  destruct (decide (i1 = i2)) as [<-|NEQi]. { iIntros "_ _". done. }
  wlog: i1 i2 NEQi / i1 < i2.
  - intros. have [LT | LT] : i1 < i2 ∨ i2 < i1 by lia.
    + by iApply H.
    + iIntros "H1 H2". iDestruct (H with "H2 H1") as %[_ ->]; [done|done|]. done.
  - iIntros (LT) "#GInv1 #GInv2".
    iDestruct "GInv1" as (GL1 γgl1 st1 links1) "(GL1◯ & %GL1gen1 & links1◯ & %links1i1 & _)".
    iDestruct "GInv2" as (GL2 γgl2 st2 links2) "(GL2◯ & %GL2gen2 & links2◯ & %links2i2 & BIG & _)".
    iDestruct (mono_list_idx_own_get with "GL1◯") as "IDX1"; [done|].
    iDestruct (mono_list_idx_own_get with "GL2◯") as "IDX2"; [done|].
    iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %[<- <-]%pair_inj.

    iDestruct (mono_list_lb_valid with "links1◯ links2◯") as %PRE.
    have links2i1 : links2 !! i1 = Some li.
    { des. { by eapply prefix_lookup_Some. }
      eapply prefix_lookup_inv; try done.
      rewrite lookup_lt_is_Some. apply lookup_lt_Some in links2i2. lia. }
    iDestruct (big_sepL_lookup _ _ i1 with "BIG") as "SB".
    { rewrite lookup_take_Some. done. }
    by iDestruct (ShadowedBy_irrefl with "SB") as %?.
Qed.

Lemma GenLinkPrevInvHb_new γr γgn γkg gen i li γkeyv γskeyv Ek omok stlistk e eV V :
  V ⊑ eV.(sync) →
  OmoHbToken γkeyv γskeyv Ek omok stlistk e queue_interpretable -∗
  OmoEinfo γkeyv e eV -∗
  @{V} GenLinkPrevInv γkg gen i li (λ li', OmoSeenEventS γr γgn li'.(node) li'.(eid))
  ==∗
  OmoHbToken γkeyv γskeyv Ek omok stlistk e queue_interpretable ∗
  GenLinkPrevInv γkg gen i li (λ li', OmoHbSingletonS γr γgn γkeyv li'.(node) e li'.(eid)).
Proof.
  iIntros (LeV) "M● #e✓eV #GInv".
  iMod (GenLinkPrevInv_update_obj _ (λ li', OmoHbSingletonS γr γgn γkeyv li'.(node) e li'.(eid))
    with "GInv M● []") as "[#GInvHB M●]".
  { iModIntro. iIntros (li') "[Seen M●]".
    iDestruct (view_at_mono_2 _ eV.(sync) with "Seen") as "Seen'"; [done|].
    iMod (OmoHbSingletonS_new with "M● e✓eV Seen'") as "[M● #HB]"; [done|].
    iModIntro. iFrame "M●". iApply view_at_objective_iff. iFrame "HB". }
  iClear "GInv". rewrite view_at_objective_iff. iModIntro. iFrame "M● GInvHB".
Qed.

Lemma EdgeSetInvHb_new γkn γr γgn li γkeyv γskeyv Ek omok stlistk e eV V :
  V ⊑ eV.(sync) →
  OmoHbToken γkeyv γskeyv Ek omok stlistk e queue_interpretable -∗
  OmoEinfo γkeyv e eV -∗
  @{V} EdgeSetInv γr γgn li (EdgeSetInvSeen γkn γr γgn li)
  ==∗
  OmoHbToken γkeyv γskeyv Ek omok stlistk e queue_interpretable ∗
  EdgeSetInv γr γgn li (EdgeSetInvHb γkn γr γgn γkeyv li e).
Proof.
  iIntros (LeV) "M● #e✓eV #EInv".
  iMod (EdgeSetInv_update_obj _ (EdgeSetInvHb γkn γr γgn γkeyv li e) with "EInv M● []") as "[#EInvHB M●]".
  { iModIntro. iIntros (keyv) "[Seen M●]".
    iDestruct "Seen" as (?????) "(H1 & H2 & H3)". rewrite !view_at_objective_iff.
    iMod (GenLinkPrevInvHb_new with "M● e✓eV H3") as "[M● #HB]"; [done|].
    iModIntro. iFrame "M●". repeat iExists _. iFrame "∗#". }

  iClear "EInv". rewrite view_at_objective_iff.
  iModIntro. iFrame "M● EInvHB".
Qed.

Lemma OldestPathHb_new γkn γr γgn p γkeyv γskeyv Ek omok stlistk e eV V :
  V ⊑ eV.(sync) →
  OmoHbToken γkeyv γskeyv Ek omok stlistk e queue_interpretable -∗
  OmoEinfo γkeyv e eV -∗
  @{V} ([∗ list] (li : linkT) ∈ p,
    (* Observation of each link in OldestPath *)
    OmoSeenEventS γr γgn li.(node) li.(eid) ∗
    (* Observation of all GenLink-earlier links of the link `li'` *)
    EdgeSetInv γr γgn li (EdgeSetInvSeen γkn γr γgn li))
  ==∗
  OmoHbToken γkeyv γskeyv Ek omok stlistk e queue_interpretable ∗
  [∗ list] li' ∈ p,
    (* Observation of each link in OldestPath *)
    OmoHbSingletonS γr γgn γkeyv li'.(node) e li'.(eid) ∗
    (* Observation of all GenLink-earlier links of the link `li'` *)
    EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γkeyv li' e).
Proof.
  iIntros (LeV) "M● #e✓eV Seen@V".
  iInduction p as [|li p] "IH" using rev_ind.
  { iModIntro. iFrame "M●". done. }

  iDestruct (big_sepL_snoc_obj with "Seen@V") as "[H1 [H2 H2']]".
  iMod ("IH" with "M● H1") as "[M● H1']".
  iDestruct (view_at_mono_2 _ eV.(sync) with "H2") as "H2@sync"; [done|].
  iMod (OmoHbSingletonS_new with "M● e✓eV H2@sync") as "[M● e⊒H2]"; [done|].
  iMod (EdgeSetInvHb_new with "M● e✓eV H2'") as "[M● H2'']"; [done|].

  iModIntro. iFrame "M●". iApply big_sepL_snoc. iFrame "H1' e⊒H2 H2''".
Qed.

Lemma EdgeSetInvSeen_get_insert linf keyv keyvl keyvr lif γk γks γkn γr γgn γkg γgl γgln q qn GL links eVlf nl nr tval Vstl stln V :
  last GL = Some (γgl, (false, Vstl)) →
  last links = Some lif →
  (loc_event_msg eVlf.(type)).1 = #(Some nr &ₜ tval) →
  (keyvl ≤ keyv < keyvr)%Z →
  lif ≠ linf →
  ⎡ keyv ↪[γkn]□ (γk, γks) ⎤ -∗
  OmoGname γk γkg -∗
  ⎡ mono_list_auth_own γkg q (GL ++ [(γgln, stln)]) ⎤ -∗
  GenLink_ShadowedBy γr γgn γkg GL keyv -∗
  ⎡ mono_list_auth_pown γgl links ⎤ -∗
  ⎡ mono_list_auth_own γgln qn [linf] ⎤ -∗
  @{V} EdgeSetInv γr γgn lif (EdgeSetInvSeen γkn γr γgn lif) -∗
  OmoEinfo lif.(node) lif.(eid) eVlf -∗
  NodeTracked' γr γgn lif.(node) nl -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nl nroot (genk, keyvl, Vk, Glvl, nxt)) -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nr nroot (genk, keyvr, Vk, Glvl, nxt)) -∗
  @{V} OmoSeenEventS γr γgn lif.(node) lif.(eid) -∗
  @{V} EdgeSetInvSeen γkn γr γgn linf keyv.
Proof.
  iIntros (LASTGL LASTlinks eVlfEV INkeyv NEQliflinf) "#keyv↪γ GNγkeyv GL● GLSB #Hγgl Hγgln #EInv⊒lif@V
    #lif✓eVlf #Tnl #HMnl #HMnr #⊒lif@V".
  iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
  iDestruct (mono_list_lb_own_get with "Hγgln") as "#Hγgln◯".
  iDestruct "EInv⊒lif@V" as (??????) "(EINFO & %EV & T & HM1 & HM2 & BIGSeen)".
  rewrite !view_at_objective_iff /=.
  iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-. iClear "EINFO".
  rewrite eVlfEV in EV. inversion EV. subst node'' tval0. clear EV.
  iDestruct (NodeTracked'_agree_1 with "Tnl T") as %<-. iClear "T".
  iAssert (⌜ keyv0 = keyvl ∧ keyv' = keyvr ⌝)%I with "[]" as %[-> ->]; [|iClear "HM1 HM2"].
  { iDestruct "HM1" as (????) "HM1'". iDestruct "HM2" as (????) "HM2'".
    iDestruct "HMnl" as (????) "HMnl'". iDestruct "HMnr" as (????) "HMnr'".
    iDestruct (meta_agree with "HMnl' HM1'") as %EQmeta. iDestruct (meta_agree with "HMnr' HM2'") as %EQmeta'.
    inversion EQmeta. inversion EQmeta'. done. }

  iDestruct (big_sepL_lookup_obj _ _ (Z.to_nat (keyv - keyvl)) with "BIGSeen") as "Seen".
  { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
    rewrite (_: (Z.to_nat (keyv - keyvl) + keyvl = keyv)%Z); [|lia]. done. }

  iDestruct "Seen" as (?????) "(keyv↪γ' & GNγkeyv' & GInv)".
  rewrite !view_at_objective_iff.
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".

  iAssert (∃ γgl' st', ⎡ mono_list_idx_own γgl' i lif ⎤ ∗ ⌜ GL !! gen = Some (γgl', st') ⌝)%I
    with "[-]" as (??) "[#IDXi %GLgen]".
  { iDestruct "GInv" as (????) "(GL◯' & %GLgen & links◯' & %Hi & _)".
    rewrite !view_at_objective_iff.
    iDestruct (mono_list_idx_own_get with "GL◯'") as "IDXGL"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "GL● IDXGL") as %GLgen'.
    iDestruct (mono_list_idx_own_get with "links◯'") as "IDXlinks"; [done|].

    destruct (decide (gen = length GL)) as [->|NEQgen].
    { rewrite lookup_app_1_eq in GLgen'. inversion GLgen'. subst γgl0 st. clear GLgen'.
      iDestruct (mono_list_auth_idx_lookup with "Hγgln IDXlinks") as %Hi'.
      destruct i; [|done]. inversion Hi'. done. }

    iExists _,_. iFrame "IDXlinks". iPureIntro.
    apply lookup_lt_Some in GLgen' as LT. rewrite app_length /= in LT.
    rewrite lookup_app_l in GLgen'; [done|]. lia. }

  iAssert (GenLinkPrevInv γkg (if decide (st'.1 = false ∧ gen ≠ 0) then gen - 1 else gen)
    i lif (λ li', ShadowedBy γr li' lif))%I with "[-]" as "#SB".
  { destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [Cond|Cond].
    - iAssert (⌜ ∃ Vst, GL !! (gen - 1)%nat = Some (γgl', (true, Vst)) ⌝)%I with "[-]" as %[Vst GLpgen].
      { iDestruct (big_sepL_lookup _ _ gen with "GLSB") as "H"; [done|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
        iEval (rewrite decide_True; [|done]) in "Cond". iDestruct "Cond" as (?) "#IDX".

        iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
        iPureIntro. eexists. rewrite lookup_app_l in Hlookup; [done|].
        apply lookup_lt_Some in GLgen as LT. lia. }

      iDestruct (big_sepL_lookup _ _ (gen - 1) with "GLSB") as "H"; [done|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iDestruct "Cond" as (?) "[links●' BIG]".
      iDestruct (mono_list_auth_idx_lookup with "links●' IDXi") as %Hi.
      iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done.
    - iDestruct (big_sepL_lookup _ _ gen with "GLSB") as "H"; [done|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iEval (rewrite decide_False; [|done]) in "Cond".
      iDestruct "Cond" as (?) "[links●' BIG]".
      iDestruct (mono_list_auth_idx_lookup with "links●' IDXi") as %Hi.
      iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done. }

  iAssert (⌜ i = length links - 1 ∧ if decide (st'.1 = false ∧ gen ≠ 0)
    then gen = length GL - 1 else gen = length GL - 2 ⌝)%I with "[-]" as %[-> CONDgenGL].
  { apply lookup_lt_Some in GLgen as LTgen.
    destruct (decide (length GL = 1)) as [EQlenGL|NEQlenGL].
    { have EQgen : gen = 0 by lia. subst gen.

      rewrite last_lookup' EQlenGL /= in LASTGL.
      rewrite LASTGL in GLgen. inversion GLgen. subst γgl' st'. clear GLgen.

      iSimpl in "SB".
      iAssert (GenLinkPrevInv γkg 0 (length links - 1) lif (λ li', ShadowedBy γr li' lif))%I
        with "[-]" as "#SB'".
      { iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
        iDestruct "H" as (??) "[%EQ Cond]".
        inversion EQ. subst γgl0 st. clear EQ. iSimpl in "Cond".

        iDestruct "Cond" as (?) "[Hγgl● BIG]".
        iDestruct (mono_list_auth_own_pown_agree with "Hγgl● Hγgl") as %[_ ->].
        rewrite last_lookup' in LASTlinks.
        iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done. }

      iDestruct (GenLinkPrevInv_agree with "SB SB'") as %[_ ->].
      iPureIntro. split; [done|]. simpl. lia. }

    iAssert (GenLinkPrevInv γkg (length GL - 2) (length links - 1) lif (λ li', ShadowedBy γr li' lif))%I
      with "[-]" as "#SB'".
    { iAssert (⌜ ∃ Vst, GL !! (length GL - 2) = Some (γgl, (true, Vst)) ⌝)%I with "[-]" as %[Vst pLASTGL].
      { rewrite last_lookup' in LASTGL.
        iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
        iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
        iDestruct "Cond" as (Vst) "#IDX".

        iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
        rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].
        iPureIntro. eexists. rewrite lookup_app_l in Hlookup; [done|]. lia. }

      iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact pLASTGL|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iDestruct "Cond" as (?) "[Hγgl● BIG]".
      iDestruct (mono_list_auth_own_pown_agree with "Hγgl● Hγgl") as %[_ ->].
      iDestruct (big_sepL_lookup with "BIG") as "[$ _]".
      rewrite last_lookup' in LASTlinks. done. }

    destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [[EQst' NZgen]|Cond].
    - iDestruct (GenLinkPrevInv_agree with "SB SB'") as %[EQgen ->]. iClear "SB SB'".
      iPureIntro. lia.
    - iDestruct (GenLinkPrevInv_agree with "SB SB'") as %[EQgen ->]. iClear "SB SB'".
      iPureIntro. lia. }
  iClear "SB".

  iAssert (⌜ GL.*1 !! (length GL - 2) = Some γgl ⌝)%I with "[-]" as %pLASTGL₁.
  { destruct (decide (length GL = 1)) as [EQlenGL|NEQlenGL].
    { iPureIntro. rewrite EQlenGL /= list_lookup_fmap.
      rewrite last_lookup' EQlenGL /= in LASTGL.
      rewrite LASTGL. done. }

    rewrite last_lookup' in LASTGL.
    iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
    iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
    apply lookup_lt_Some in GLgen as LTgen.
    iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
    iDestruct "Cond" as (?) "#IDX".
    iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
    rewrite lookup_app_l in Hlookup; [|lia].
    rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].

    iPureIntro. rewrite list_lookup_fmap Hlookup. done. }

  do 3 iExists _. iExists (length GL),0. iFrame "keyv↪γ GNγkeyv".
  repeat iExists _. iFrame "GL◯ Hγgln◯". iSplit; last iSplit; last iSplit.
  { iPureIntro. rewrite lookup_app_1_eq. done. } { done. } { rewrite take_0. simpl. done. }

  iCombine "Hγgl GL●" as "Res'".
  iDestruct (view_at_objective_iff _ V with "Res'") as "Res'".
  iCombine "Res' GInv ⊒lif@V" as "Res'". iApply (view_at_mono with "Res'"); [done|].
  iIntros "[[#Hγgl GL4●] [#GInv #⊒lif]]".
  iDestruct "GInv" as (????) "(GL◯ & %HGL & links◯ & %Hlinks & BIG1 & BIG2)".
  iDestruct (mono_list_auth_lb_valid with "GL4● GL◯") as %[_ PRE].
  eapply prefix_lookup_Some in HGL as HGL'; [|exact PRE].
  have NZGL : length GL ≠ 0 by destruct GL.
  rewrite lookup_app_1_ne in HGL'; [|apply lookup_lt_Some in GLgen; lia].
  rewrite GLgen in HGL'. inversion HGL'. subst γgl0 st. clear HGL'.

  rewrite take_app_length. iApply big_sepL_forall. iIntros (i x Hx).
  apply lookup_lt_Some in Hx as LTi.
  destruct (decide (i = length GL - 1)) as [->|NEQi].
  - rewrite -last_lookup' LASTGL in Hx. inversion Hx. subst x. clear Hx.

    iAssert (⌜ γgl' = γgl ⌝)%I with "[-]" as %->.
    { destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [CONDst'gen|CONDst'gen]; subst gen.
      - rewrite -last_lookup' LASTGL in GLgen. inversion GLgen. subst γgl' st'. done.
      - rewrite list_lookup_fmap GLgen in pLASTGL₁.
        inversion pLASTGL₁. subst γgl'. done. }

    repeat iExists _. iFrame "Hγgl". iSplitR; [done|].
    iApply big_sepL_forall. iIntros (j y Hy).
    apply lookup_lt_Some in Hy as LTj.
    destruct (decide (j = length links - 1)) as [->|NEQj].
    + rewrite -last_lookup' LASTlinks in Hy. inversion Hy. subst y. clear Hy. iFrame "⊒lif".
    + iDestruct (mono_list_auth_pown_lb_valid with "Hγgl links◯") as %PRE'.
      iDestruct (big_sepL_lookup _ _ j with "BIG1") as "H"; [|iFrame "H"].
      rewrite lookup_take_Some. split; [|lia].
      eapply prefix_lookup_inv; try done.
      rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlinks. lia.
  - destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [[EQst' NZgen]|Cond]; subst gen.
    + iDestruct (big_sepL_lookup _ _ i with "BIG2") as "H"; [|iFrame "H"].
      rewrite lookup_take_Some. split; [|lia].
      have Hx' : (GL ++ [(γgln, stln)]) !! i = Some x by rewrite lookup_app_1_ne; [|lia].
      eapply prefix_lookup_inv; try done.
      rewrite lookup_lt_is_Some. apply lookup_lt_Some in HGL. lia.
    + destruct (decide (i = length GL - 2)) as [->|NEQi'].
      * rewrite GLgen in Hx. inversion Hx. subst x. clear Hx.
        rewrite list_lookup_fmap GLgen in pLASTGL₁.
        inversion pLASTGL₁. subst γgl'. clear pLASTGL₁.

        repeat iExists _. iFrame "Hγgl". iSplitR; [done|].
        iApply big_sepL_forall. iIntros (j y Hy).
        apply lookup_lt_Some in Hy as LTj.
        destruct (decide (j = length links - 1)) as [->|NEQj].
        -- rewrite -last_lookup' LASTlinks in Hy. inversion Hy. subst y. clear Hy. iFrame "⊒lif".
        -- iDestruct (mono_list_auth_pown_lb_valid with "Hγgl links◯") as %PRE'.
           iDestruct (big_sepL_lookup _ _ j with "BIG1") as "H"; [|iFrame "H"].
           rewrite lookup_take_Some. split; [|lia].
           eapply prefix_lookup_inv; try done.
           rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlinks. lia.
      * iDestruct (big_sepL_lookup _ _ i with "BIG2") as "H"; [|iFrame "H"].
        rewrite lookup_take_Some. split; [|lia].
        have Hx' : (GL ++ [(γgln, stln)]) !! i = Some x by rewrite lookup_app_1_ne; [|lia].
        eapply prefix_lookup_inv; try done.
        rewrite lookup_lt_is_Some. apply lookup_lt_Some in HGL. lia.
Qed.

Lemma HbLinks_insert_r γkn γr γgn γk γkg k omo gen e lb :
  gen < length omo →
  HbLinks γkn γr γgn γk γkg k omo lb -∗
  HbLinksInner γkn γr γgn γk γkg k e gen lb -∗
  HbLinks γkn γr γgn γk γkg k (omo_insert_r omo gen e) lb.
Proof.
  iIntros (LTgen) "H1 H2".
  iIntros (e' eidx' Heidx').

  have [es Hes] : is_Some (omo_read_op omo !! gen) by rewrite lookup_lt_is_Some -omo_read_op_length.
  erewrite lookup_omo_before_insert_r in Heidx'; [|done].
  destruct (decide (eidx' = ro_event gen (length es))) as [->|NEQeidx'].
  - simpl. rewrite lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter Hes /= in Heidx'.
    rewrite lookup_app_1_eq in Heidx'. inversion Heidx'. subst e'. iFrame "H2".
  - iDestruct ("H1" $! e' eidx' Heidx') as "H". iFrame "H".
Qed.

Lemma HbLinks_append_w γkn γr γgn γk γkg k omo e lb :
  HbLinks γkn γr γgn γk γkg k omo lb -∗
  HbLinksInner γkn γr γgn γk γkg k e (length omo) lb -∗
  HbLinks γkn γr γgn γk γkg k (omo_append_w omo e []) lb.
Proof.
  iIntros "H1 H2".
  iIntros (e' eidx' Heidx').

  rewrite lookup_omo_before_append_w in Heidx'.
  destruct (decide (eidx' = wr_event (length omo))) as [->|NEQeidx'].
  - rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq in Heidx'.
    inversion Heidx'. subst e'. clear Heidx'. simpl. done.
  - iDestruct ("H1" $! e' eidx' Heidx') as "H1'". done.
Qed.

Lemma NodeResource_dup γkn γr γgn γl node keyv Vk nxt Glvl :
  @{Vk} NodeResource γkn γr γgn γl node keyv nxt Glvl -∗
  @{Vk} (NodeResource γkn γr γgn γl node keyv nxt Glvl ∗ NodeResource γkn γr γgn γl node keyv nxt Glvl).
Proof.
  iDestruct 1 as "(#H1 & #H2 & #H3 & (%& [H4 H4'] & [H5 H5'] & [H6 H6']))".
  iSplitL "H4 H5 H6"; iFrame "H1 H2 H3"; iExists _; iFrame.
Qed.

Lemma LastLinkInLastGen_update_singleton γkn γr γgn γl γl' γk γks γkg elf elnf keyv kN GL R gen i V (keyvn keyvn' : Z) linksCond lb :
  keyv ∈ dom kN →
  (keyvn' = keyv → linksCond = true ∧ γl' = γl) →
  (∀ li, Persistent (R li)) →
  LastLinkInLastGen γkn γr γgn γl elf keyv GL linksCond -∗
  PerKeyOmoInv γkn γr γgn kN lb -∗
  ShadowedBy γr (Link γl elf) (Link γl' elnf) -∗
  ⎡ keyv ↪[γkn]□ (γk, γks) ⎤ -∗
  OmoGname γk γkg -∗
  (∃ n, NodeTracked' γr γgn γl n ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n nroot (genk, keyvn, Vk, Glvl, nxt))) -∗
  (∃ n', NodeTracked' γr γgn γl' n' ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n' nroot (genk, keyvn', Vk, Glvl, nxt))) -∗
  @{V} GenLinkPrevInv γkg gen i (Link γl elf) R -∗
  @{V} R (Link γl elf)
  ==∗
  LastLinkInLastGen γkn γr γgn γl' elnf keyv GL (bool_decide (keyv = keyvn')) ∗
  PerKeyOmoInv γkn γr γgn kN lb ∗
  (∃ gen' i', @{V} GenLinkPrevInv γkg gen' i' (Link γl' elnf) R).
Proof.
  iIntros (INkeyv CONDlinksCondγl' RPersist) "LLILG HkN #elf←elnf #keyv↪γ #GNγk #Hkeyvn #Hkeyvn' GInv #R".
  iDestruct "LLILG" as (??????) "(#keyv↪γ' & #GNγk' & GL● & %LASTGL & links● & %LASTlinks & %CASElinksCond)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
  rewrite elem_of_dom in INkeyv. destruct INkeyv as [x HkNkeyv].
  iDestruct (big_sepM_lookup_acc with "HkN") as "[H HkN]"; [exact HkNkeyv|].
  iDestruct "H" as (??????) "([-> %EQlen] & #GNγk' & #keyv↪γ' & Mkeyv● & GL●' & GLSB & HBL)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
  iDestruct (mono_list_auth_own_agree with "GL● GL●'") as %[_ <-].

  iAssert (∃ γgl' st', ⎡ mono_list_idx_own γgl' i (Link γl elf) ⎤ ∗ ⌜ GL !! gen = Some (γgl', st') ⌝)%I
    with "[-]" as (??) "[#IDXi %GLgen]".
  { iDestruct "GInv" as (????) "(#GL◯ & %GLgen & #links◯ & %Hi & _)". rewrite !view_at_objective_iff.
    iDestruct (mono_list_idx_own_get with "GL◯") as "IDXGL"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "GL● IDXGL") as %GLgen'.
    iDestruct (mono_list_idx_own_get with "links◯") as "IDXlinks"; [done|].
    repeat iExists _. iFrame "IDXlinks". iPureIntro. done. }

  iAssert (GenLinkPrevInv γkg (if decide (st'.1 = false ∧ gen ≠ 0) then gen - 1 else gen)
    i (Link γl elf) (λ li', ShadowedBy γr li' (Link γl elf)))%I
    with "[-]" as "#GInvSBelf".
  { destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [[EQst' NZgen]|Cond].
    - iAssert (⌜ ∃ Vst, GL !! (gen - 1) = Some (γgl', (true, Vst)) ⌝)%I with "[-]" as %[Vst GLpgen].
      { iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact GLgen|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
        iEval (rewrite decide_True; [|done]) in "Cond".
        iDestruct "Cond" as (?) "#IDX".
        iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
        iPureIntro. eexists. done. }

      iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact GLpgen|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iDestruct "Cond" as (links') "[links'● BIGlinks']".
      iDestruct (mono_list_auth_idx_lookup with "links'● IDXi") as %Hi.
      iDestruct (big_sepL_lookup with "BIGlinks'") as "[$ _]". done.
    - iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact GLgen|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iEval (rewrite decide_False; [|done]) in "Cond".
      iDestruct "Cond" as (links') "[links'● BIGlinks']".
      iDestruct (mono_list_auth_idx_lookup with "links'● IDXi") as %Hi.
      iDestruct (big_sepL_lookup with "BIGlinks'") as "[$ _]". done. }

  iAssert (GenLinkPrevInv γkg
    (if decide (st.1 = false ∧ length GL - 1 ≠ 0) then length GL - 2 else length GL - 1)
    (length links - 1) (Link γl elf) (λ li', ShadowedBy γr li' (Link γl elf)))%I
    with "[-]" as "#GInvSBelf'".
  { rewrite !last_lookup' in LASTGL LASTlinks.
    destruct (decide (st.1 = false ∧ length GL - 1 ≠ 0)) as [[EQst NEQlenGL]|CONDstGL].
    - iAssert (⌜ ∃ Vst, GL !! (length GL - 2) = Some (γgl, (true, Vst)) ⌝)%I
        with "[-]" as %[Vst pLASTGL].
      { iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
        iEval (rewrite decide_True; [|done]) in "Cond".
        iDestruct "Cond" as (?) "#IDX".
        iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
        rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].
        iPureIntro. eexists. done. }

      iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact pLASTGL|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iDestruct "Cond" as (?) "[links●' BIG]".
      iDestruct (mono_list_auth_own_agree with "links● links●'") as %[_ <-].
      iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done.
    - iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iEval (rewrite decide_False; [|done]) in "Cond".
      iDestruct "Cond" as (?) "[links●' BIG]".
      iDestruct (mono_list_auth_own_agree with "links● links●'") as %[_ <-].
      iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done. }

  iDestruct (GenLinkPrevInv_agree with "GInvSBelf GInvSBelf'") as %[EQgen ->]. iClear "GInvSBelf GInvSBelf'".
  iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".

  iAssert (⌜ γgl' = γgl ⌝)%I with "[-]" as %->.
  { apply lookup_lt_Some in GLgen as LTgen.
    destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [[EQst' NZgen]|CONDst'gen];
      destruct (decide (st.1 = false ∧ length GL - 1 ≠ 0)) as [[EQst NEQlenGL]|CONDstGL].
    - have EQ : gen = length GL - 1 by lia. subst gen.
      rewrite -last_lookup' LASTGL in GLgen. inversion GLgen. subst γgl' st'. done.
    - lia.
    - subst gen. rewrite last_lookup' in LASTGL.
      iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iEval (rewrite decide_True; [|done]) in "Cond".
      iDestruct "Cond" as (?) "#IDX".
      iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
      rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].
      rewrite GLgen in Hlookup. inversion Hlookup. subst γgl' st'. done.
    - subst gen. rewrite -last_lookup' LASTGL in GLgen.
      inversion GLgen. subst γgl' st'. done. }

  destruct (decide (st.1 = false ∧ length GL - 1 ≠ 0)) as [[EQst NEQlenGL]|CONDstGL].
  - have LElenGL : 2 ≤ length GL by apply lookup_lt_Some in GLgen; lia.
    iAssert (⌜ ∃ Vst, GL !! (length GL - 2) = Some (γgl, (true, Vst)) ⌝)%I with "[-]" as %[Vst pLASTGL].
    { rewrite last_lookup' in LASTGL.
      iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iEval (rewrite decide_True; [|done]) in "Cond".
      iDestruct "Cond" as (?) "#IDX".
      iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
      rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].
      iPureIntro. eexists. done. }

    iDestruct (big_sepL_lookup_acc with "GLSB") as "[H GLSB]"; [exact pLASTGL|].
    iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
    iDestruct "Cond" as (?) "[links●' #BIGGInv]".
    iDestruct (mono_list_auth_own_agree with "links● links●'") as %[_ <-].
    iCombine "links● links●'" as "links●".
    iDestruct (mono_list_lb_own_get with "links●") as "#links◯".

    iDestruct (big_sepL_lookup with "BIGGInv") as "[GInvSBelf' _]"; [by rewrite last_lookup' in LASTlinks|].
    iMod (mono_list_auth_own_update (links ++ [Link γl' elnf]) with "links●")
      as "[[links● links●'] #links◯']"; [by apply prefix_app_r|].
    iDestruct ("GLSB" with "[links●']") as "GLSB".
    { repeat iExists _. iSplitR; [done|]. iSimpl. iFrame "links●'".
      iApply big_sepL_snoc. iFrame "BIGGInv". iSplit.
      - rewrite last_lookup' in LASTlinks.
        iDestruct (big_sepL_lookup with "BIGGInv") as "[GInv _]"; [exact LASTlinks|].
        iDestruct "GInv" as (GL' ?? links') "(GL'◯ & %HGL' & links'◯ & %LASTlinks' & BIG1 & BIG2)".
        iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXGL'"; [done|].
        iDestruct (mono_list_idx_own_get with "links'◯") as "IDXlinks'"; [done|].
        iDestruct (mono_list_idx_own_get with "GL◯") as "IDXGL"; [exact pLASTGL|].
        iDestruct (mono_list_idx_agree with "IDXGL IDXGL'") as %[<- <-]%pair_inj. iClear "IDXGL'".
        iDestruct (mono_list_lb_valid with "GL◯ GL'◯") as %PREGL.
        iDestruct (mono_list_lb_valid with "links◯ links'◯") as %PRElinks.

        repeat iExists _. iFrame "GL◯ links◯'". iSplit; last iSplit; last iSplit.
        + by rewrite last_lookup' in LASTGL.
        + by rewrite lookup_app_1_eq.
        + rewrite take_app_length. iApply big_sepL_forall.
          iIntros (idx li Hli). destruct (decide (idx = length links - 1)) as [->|NEQidx].
          * rewrite LASTlinks in Hli. inversion Hli. subst li. clear Hli. done.
          * have Hli' : links' !! idx = Some li.
            { destruct PRElinks as [PRE | PRE]; [by eapply prefix_lookup_Some|].
              eapply prefix_lookup_inv; try done. rewrite lookup_lt_is_Some.
              apply lookup_lt_Some in LASTlinks', Hli. lia. }
            iDestruct (big_sepL_lookup _ _ idx with "BIG1") as "H".
            { rewrite lookup_take_Some. split; [done|]. apply lookup_lt_Some in Hli. lia. }
            iApply (ShadowedBy_trans with "H elf←elnf").
        + iApply big_sepL_forall. iIntros (idx x Hx).
          rewrite lookup_take_Some in Hx. destruct Hx as [GLidx LTidx].
          have GL'idx : GL' !! idx = Some x.
          { destruct PREGL as [PRE | PRE]; [by eapply prefix_lookup_Some|].
            eapply prefix_lookup_inv; try done. rewrite lookup_lt_is_Some.
            apply lookup_lt_Some in HGL'. lia. }
          iDestruct (big_sepL_lookup _ _ idx with "BIG2") as "H".
          { rewrite lookup_take_Some. split; [done|]. lia. }
          iDestruct "H" as (???) "(-> & H1 & BIG)".
          repeat iExists _. iFrame "H1". iSplit; [done|].
          iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "SB".
          iApply (ShadowedBy_trans with "SB elf←elnf").
      - iDestruct "Hkeyvn'" as (n') "[$ $]".
        destruct (decide (keyvn' = keyv)) as [->|NEQ]; [|done].
        have [EQ1 EQ2] : linksCond = true ∧ γl' = γl by apply CONDlinksCondγl'.
        subst linksCond γl'.

        iIntros (j LTj).
        have [lj Hj] : is_Some (links !! j) by rewrite lookup_lt_is_Some.
        rewrite Forall_lookup in CASElinksCond.
        apply CASElinksCond in Hj as Hlj.
        iDestruct (mono_list_idx_own_get with "links◯") as "$"; [done|].
        iPureIntro. done. }

    iDestruct ("HkN" with "[Mkeyv● GL●' GLSB HBL]") as "HkN".
    { repeat iExists _. iFrame "∗#". done. }

    iModIntro. iFrame "HkN". iSplitR "GInv R".
    + repeat iExists _. iFrame "keyv↪γ GNγk GL● links●".
      iSplitR; [done|]. iSplitR; [iPureIntro; rewrite last_snoc; done|].
      destruct (decide (keyvn' = keyv)) as [->|NEQ]; last first.
      { iEval (rewrite bool_decide_false; [|done]). done. }

      iEval (rewrite bool_decide_true; [|done]).
      have [EQ1 EQ2] : linksCond = true ∧ γl' = γl by apply CONDlinksCondγl'.
      subst linksCond γl'.
      iPureIntro. rewrite Forall_app Forall_singleton. done.
    + iExists gen, (length links).
      iDestruct "GInv" as (????) "(#GL◯' & %GLgen' & #links◯'' & %Hi & BIG1 & BIG2)".
      rewrite !view_at_objective_iff.
      iDestruct (mono_list_idx_own_get with "GL◯'") as "IDXGL'"; [done|].
      iDestruct (mono_list_idx_own_get with "GL◯") as "IDXGL"; [exact GLgen|].
      iDestruct (mono_list_idx_agree with "IDXGL IDXGL'") as %[<- <-]%pair_inj. iClear "IDXGL'".
      iDestruct (mono_list_lb_valid with "links◯ links◯''") as %PRE.

      repeat iExists _. iFrame "GL◯' links◯' BIG2". rewrite !last_lookup' in LASTGL LASTlinks.
      iSplitR; [done|]. iSplitR; [iPureIntro; rewrite lookup_app_1_eq; done|].
      iEval (rewrite take_app_length big_sepL_forall).
      iIntros (j lj Hj). apply lookup_lt_Some in Hj as LTj.
      destruct (decide (j = length links - 1)) as [->|NEQj].
      -- rewrite LASTlinks in Hj. inversion Hj. subst lj. clear Hj. iFrame "R".
      -- have [lj' Hj'] : is_Some (links0 !! j).
         { apply lookup_lt_Some in Hi as LTi. rewrite lookup_lt_is_Some. lia. }
         iDestruct (mono_list_idx_own_get with "links◯") as "IDX1"; [exact Hj|].
         iDestruct (mono_list_idx_own_get with "links◯''") as "IDX2"; [exact Hj'|].
         iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %<-. iClear "IDX1 IDX2".

         iDestruct (big_sepL_lookup_obj _ _ j with "BIG1") as "$".
         rewrite lookup_take_Some. split; [|lia]. done.
  - destruct (decide (st'.1 = false ∧ gen ≠ 0)) as [[EQst' NZgen]|CONDst'gen].
    { apply lookup_lt_Some in GLgen as LTgen. lia. }

    subst gen.
    rewrite -last_lookup' LASTGL in GLgen. inversion GLgen. subst st'. clear GLgen.
    rewrite !last_lookup' in LASTGL LASTlinks.

    iDestruct (big_sepL_lookup_acc with "GLSB") as "[H GLSB]"; [exact LASTGL|].
    iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
    iEval (rewrite decide_False; [|done]) in "Cond".
    iDestruct "Cond" as (?) "[links●' #BIGGInv]".
    iDestruct (mono_list_auth_own_agree with "links● links●'") as %[_ <-].
    iCombine "links● links●'" as "links●".
    iDestruct (mono_list_lb_own_get with "links●") as "#links◯".

    iDestruct (big_sepL_lookup with "BIGGInv") as "[GInvSBelf' _]"; [exact LASTlinks|].
    iMod (mono_list_auth_own_update (links ++ [Link γl' elnf]) with "links●")
      as "[[links● links●'] #links◯']"; [by apply prefix_app_r|].
    iDestruct ("GLSB" with "[links●']") as "GLSB".
    { repeat iExists _. iSplitR; [done|].
      iEval (rewrite decide_False; [|done]). iFrame "links●'".
      iApply big_sepL_snoc. iFrame "BIGGInv". iSplit.
      - iDestruct (big_sepL_lookup with "BIGGInv") as "[GInv _]"; [exact LASTlinks|].
        iDestruct "GInv" as (GL' ?? links') "(GL'◯ & %HGL' & links'◯ & %LASTlinks' & BIG1 & BIG2)".
        iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXGL'"; [done|].
        iDestruct (mono_list_idx_own_get with "links'◯") as "IDXlinks'"; [done|].
        iDestruct (mono_list_idx_own_get with "GL◯") as "IDXGL"; [exact LASTGL|].
        iDestruct (mono_list_idx_agree with "IDXGL IDXGL'") as %[<- <-]%pair_inj. iClear "IDXGL'".
        iDestruct (mono_list_lb_valid with "GL◯ GL'◯") as %PREGL.
        iDestruct (mono_list_lb_valid with "links◯ links'◯") as %PRElinks.

        repeat iExists _. iFrame "GL◯ links◯'". iSplit; last iSplit; last iSplit.
        + done.
        + by rewrite lookup_app_1_eq.
        + rewrite take_app_length. iApply big_sepL_forall.
          iIntros (idx li Hli). destruct (decide (idx = length links - 1)) as [->|NEQidx].
          * rewrite LASTlinks in Hli. inversion Hli. subst li. clear Hli. done.
          * have Hli' : links' !! idx = Some li.
            { destruct PRElinks as [PRE | PRE]; [by eapply prefix_lookup_Some|].
              eapply prefix_lookup_inv; try done. rewrite lookup_lt_is_Some.
              apply lookup_lt_Some in LASTlinks', Hli. lia. }
            iDestruct (big_sepL_lookup _ _ idx with "BIG1") as "H".
            { rewrite lookup_take_Some. split; [done|]. apply lookup_lt_Some in Hli. lia. }
            iApply (ShadowedBy_trans with "H elf←elnf").
        + iApply big_sepL_forall. iIntros (idx x Hx).
          rewrite lookup_take_Some in Hx. destruct Hx as [GLidx LTidx].
          have GL'idx : GL' !! idx = Some x.
          { destruct PREGL as [PRE | PRE]; [by eapply prefix_lookup_Some|].
            eapply prefix_lookup_inv; try done. rewrite lookup_lt_is_Some.
            apply lookup_lt_Some in HGL'. lia. }
          iDestruct (big_sepL_lookup _ _ idx with "BIG2") as "H".
          { rewrite lookup_take_Some. split; [done|]. lia. }
          iDestruct "H" as (???) "(-> & H1 & BIG)".
          repeat iExists _. iFrame "H1". iSplit; [done|].
          iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "SB".
          iApply (ShadowedBy_trans with "SB elf←elnf").
      - iDestruct "Hkeyvn'" as (n') "[$ $]".
        destruct (decide (keyvn' = keyv)) as [->|NEQ]; [|done].
        have [EQ1 EQ2] : linksCond = true ∧ γl' = γl by apply CONDlinksCondγl'.
        subst linksCond γl'.

        iIntros (j LTj).
        have [lj Hj] : is_Some (links !! j) by rewrite lookup_lt_is_Some.
        iDestruct (mono_list_idx_own_get with "links◯") as "$"; [done|].
        iPureIntro. eapply Forall_lookup_1 in CASElinksCond as Hlj; [|exact Hj]. done. }

    iDestruct ("HkN" with "[Mkeyv● GL●' GLSB HBL]") as "HkN".
    { repeat iExists _. iFrame "∗#". done. }

    iModIntro. iFrame "HkN". iSplitR "GInv R".
    + repeat iExists _. iFrame "keyv↪γ GNγk GL● links●".
      iSplitR; [iPureIntro; rewrite last_lookup'; done|].
      iSplitR; [iPureIntro; rewrite last_snoc; done|].
      destruct (decide (keyvn' = keyv)) as [->|NEQ]; last first.
      { iEval (rewrite bool_decide_false; [|done]). done. }

      iEval (rewrite bool_decide_true; [|done]).
      have [EQ1 EQ2] : linksCond = true ∧ γl' = γl by apply CONDlinksCondγl'.
      subst linksCond γl'.
      iPureIntro. rewrite Forall_app Forall_singleton. done.
    + iExists (length GL - 1), (length links).
      iDestruct "GInv" as (????) "(#GL◯' & %GLgen' & #links◯'' & %Hi & BIG1 & BIG2)".
      rewrite !view_at_objective_iff.
      iDestruct (mono_list_idx_own_get with "GL◯'") as "IDXGL'"; [done|].
      iDestruct (mono_list_idx_own_get with "GL◯") as "IDXGL"; [exact LASTGL|].
      iDestruct (mono_list_idx_agree with "IDXGL IDXGL'") as %[<- <-]%pair_inj. iClear "IDXGL'".
      iDestruct (mono_list_lb_valid with "links◯ links◯''") as %PRE.

      repeat iExists _. iFrame "GL◯' links◯' BIG2".
      iSplitR; [done|]. iSplitR; [iPureIntro; rewrite lookup_app_1_eq; done|].
      iEval (rewrite take_app_length big_sepL_forall).
      iIntros (j lj Hj). apply lookup_lt_Some in Hj as LTj.
      destruct (decide (j = length links - 1)) as [->|NEQj].
      -- rewrite LASTlinks in Hj. inversion Hj. subst lj. clear Hj. iFrame "R".
      -- have [lj' Hj'] : is_Some (links0 !! j).
         { apply lookup_lt_Some in Hi as LTi. rewrite lookup_lt_is_Some. lia. }
         iDestruct (mono_list_idx_own_get with "links◯") as "IDX1"; [exact Hj|].
         iDestruct (mono_list_idx_own_get with "links◯''") as "IDX2"; [exact Hj'|].
         iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %<-. iClear "IDX1 IDX2".

         iDestruct (big_sepL_lookup_obj _ _ j with "BIG1") as "$".
         rewrite lookup_take_Some. split; [|lia]. done.
Qed.

Lemma LastLInkInLastGen_LinkTrackedByOMO γkn γr γgn γl el keyv GL linksCond st :
  last GL.*2 = Some st →
  LastLinkInLastGen γkn γr γgn γl el keyv GL linksCond -∗
  LinkTrackedByOMO γkn γl el keyv (length GL - 1) st.
Proof.
  iIntros (LASTGL₂) "LLILG".
  iDestruct "LLILG" as (??????) "(#keyv↪γ & #GNγk & GL● & %LASTGL & links● & %LASTlinks & _)".
  rewrite fmap_last LASTGL in LASTGL₂. inversion LASTGL₂. subst st0. clear LASTGL₂.
  rewrite last_lookup (_: Init.Nat.pred (length GL) = length GL - 1) in LASTGL; [|lia].
  iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
  iDestruct (mono_list_idx_own_get with "GL◯") as "IDX"; [exact LASTGL|].
  iDestruct (mono_list_lb_own_get with "links●") as "#links◯".
  repeat iExists _. iFrame "keyv↪γ GNγk IDX links◯". iPureIntro.
  rewrite last_lookup' in LASTlinks. done.
Qed.

Lemma LinkTrackedByOMO_agree γkn γl γl' el el' keyv gen st st' :
  LinkTrackedByOMO γkn γl el keyv gen st -∗
  LinkTrackedByOMO γkn γl' el' keyv gen st' -∗
  ⌜ st = st' ⌝.
Proof.
  iDestruct 1 as (??????) "(#keyv↪γ & #GNγk & #IDX & _)".
  iDestruct 1 as (??????) "(#keyv↪γ' & #GNγk' & #IDX' & _)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj.
  iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-.
  by iDestruct (mono_list_idx_agree with "IDX IDX'") as %[<- <-]%pair_inj.
Qed.

Lemma LastLinkInLastGen_update keyvl keyvl' keyvr keyvr' γkn γr γgn γl γln kN kN' elf elnf eVlf P (nl nr : loc) tval V (nkeyvl : Z) lb :
  dom kN' ⊆ dom kN →
  (keyvl' ≤ keyvl)%Z →
  (keyvr < keyvr')%Z →
  (keyvl ≤ nkeyvl ≤ keyvr → nkeyvl = keyvl' ∧ γln = γl)%Z →
  (∀ keyv, (keyvl ≤ keyv ≤ keyvr)%Z → keyv ∈ dom kN → keyv ∈ dom kN') →
  (loc_event_msg eVlf.(type)).1 = #(Some nr &ₜ tval) →
  PerKeyOmoInv γkn γr γgn kN' lb -∗
  ⎡ ghost_map_auth γkn 1 kN ⎤ -∗
  OmoEinfo γl elf eVlf -∗
  NodeTracked' γr γgn γl nl -∗
  (∃ n', NodeTracked' γr γgn γln n' ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n' nroot (genk, nkeyvl, Vk, Glvl, nxt))) -∗
  ShadowedBy γr (Link γl elf) (Link γln elnf) -∗
  @{V} OmoSeenEventS γr γgn γl elf -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nl nroot (genk, keyvl', Vk, Glvl, nxt)) -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nr nroot (genk, keyvr', Vk, Glvl, nxt)) -∗
  ([∗ list] keyv'' ∈ Zseq keyvl keyvr,
    ∃ GL, LastLinkInLastGen γkn γr γgn γl elf keyv'' GL (bool_decide (keyv'' = keyvl')) ∗ ⌜ P keyv'' GL ⌝) -∗
  @{V} EdgeSetInv γr γgn (Link γl elf) (EdgeSetInvSeen γkn γr γgn (Link γl elf))
  ==∗
  PerKeyOmoInv γkn γr γgn kN' lb ∗
  ⎡ ghost_map_auth γkn 1 kN ⎤ ∗
  ([∗ list] keyv'' ∈ Zseq keyvl keyvr,
    ∃ GL, LastLinkInLastGen γkn γr γgn γln elnf keyv'' GL (bool_decide (keyv'' = nkeyvl)) ∗ ⌜ P keyv'' GL ⌝) ∗
  @{V} ([∗ list] keyv'' ∈ Zseq keyvl keyvr, EdgeSetInvSeen γkn γr γgn (Link γln elnf) keyv'').
Proof.
  iIntros (SUBdom LEkeyvl'keyvl LTkeyvrkeyvr' CONDnkeyvlγln VALdom eVlfEV) "HkN Hγkn #elf✓eVlf #Tnl #Hnkeyvl
    #elf←elnf #⊒elf@V #HMnl #HMnr BIG_LLILG #EInv⊒elf@V".
  have [LTkeyvrkeyvl|LEkeyvlkeyvr] : (keyvr < keyvl ∨ keyvl ≤ keyvr)%Z by lia.
  { iModIntro. iFrame "HkN Hγkn". iClear "∗#".
    rewrite /Zseq (_: Z.to_nat (keyvr - keyvl + 1) = 0); [|lia]. simpl. done. }

  iDestruct "EInv⊒elf@V" as (??????) "(EINFO & %EV & T & HM1 & HM2 & BIGSeen)".
  rewrite !view_at_objective_iff /=.
  iDestruct (OmoEinfo_agree with "elf✓eVlf EINFO") as %<-. iClear "EINFO".
  rewrite eVlfEV in EV. inversion EV. subst node'' tval0. clear EV.
  iDestruct (NodeTracked'_agree_1 with "Tnl T") as %<-. iClear "T".
  iAssert (⌜ keyv = keyvl' ∧ keyv' = keyvr' ⌝)%I with "[]" as %[-> ->]; [|iClear "HM1 HM2"].
  { iDestruct "HM1" as (????) "HM1'". iDestruct "HM2" as (????) "HM2'".
    iDestruct "HMnl" as (????) "HMnl'". iDestruct "HMnr" as (????) "HMnr'".
    iDestruct (meta_agree with "HMnl' HM1'") as %EQmeta. iDestruct (meta_agree with "HMnr' HM2'") as %EQmeta'.
    inversion EQmeta. inversion EQmeta'. done. }

  iAssert (@{V} ([∗ list] keyv'' ∈ Zseq keyvl (keyvr' - 1), EdgeSetInvSeen γkn γr γgn (Link γl elf) keyv''))%I with "[]" as "BIGSeen'".
  { destruct (decide (keyvl = keyvl')) as [<-|NEQkeyvl]; [done|].
    rewrite (Zseq_split keyvl' (keyvl - 1) (keyvr' - 1)); try lia.
    iDestruct (big_sepL_app_obj with "BIGSeen") as "[_ H]".
    rewrite (_: (keyvl - 1 + 1 = keyvl)%Z); [|lia]. done. }
  iAssert (@{V} ([∗ list] keyv'' ∈ Zseq keyvl keyvr, EdgeSetInvSeen γkn γr γgn (Link γl elf) keyv''))%I with "[]" as "BIGSeen''".
  { rewrite (Zseq_split keyvl keyvr (keyvr' - 1)); try lia.
    iDestruct (big_sepL_app_obj with "BIGSeen'") as "[H _]". done. }
  iClear "BIGSeen BIGSeen'". iRename "BIGSeen''" into "BIGSeen".

  (* Prepare for induction *)
  set x := length (Zseq keyvl keyvr).
  rewrite (_: Zseq keyvl keyvr = take x (Zseq keyvl keyvr)); last first.
  { rewrite take_ge; [done|lia]. }
  move: x => x. iInduction x as [|x] "IHx".
  { rewrite take_0. iModIntro. iFrame "HkN Hγkn". simpl. done. }

  destruct (le_lt_dec (length (Zseq keyvl keyvr)) x) as [LE|LT].
  { do 2 (rewrite take_ge; [|lia]).
    iMod ("IHx" with "BIGSeen HkN Hγkn BIG_LLILG") as "H". iModIntro. iFrame "H". }

  have [k Hk] : is_Some (Zseq keyvl keyvr !! x) by rewrite lookup_lt_is_Some.
  rewrite (take_S_r _ _ k); [|done].
  iDestruct (big_sepL_snoc with "BIG_LLILG") as "[BIG_LLILG H]".
  iDestruct (big_sepL_snoc_obj with "BIGSeen") as "[BIGSeen' Seen]".
  iMod ("IHx" with "BIGSeen' HkN Hγkn BIG_LLILG") as "(HkN & Hγkn & BIG_LLILG & BIG_EInvSeen)". iClear "IHx".
  iDestruct "H" as (GL) "[LLILGk R]".

  iAssert (⌜ k ∈ dom kN' ⌝)%I with "[-]" as %INCLk.
  { iDestruct "LLILGk" as (??????) "(#k↪γ & #GNγk & GL● & %LASTGL & Hγgl & %LASTlinks & CASE)".
    iDestruct (ghost_map_lookup with "Hγkn k↪γ") as %kNk.
    iPureIntro. eapply VALdom; [|by rewrite elem_of_dom kNk].
    apply lookup_Zseq_Some in Hk as [? ?]. lia. }

  iDestruct "Seen" as (?????) "(k↪γ & GNγk & G)".
  rewrite !view_at_objective_iff.
  iMod (LastLinkInLastGen_update_singleton with "LLILGk HkN elf←elnf k↪γ GNγk
    [$Tnl $HMnl] Hnkeyvl G []") as "(LLILGk & HkN & (%&%& G'))"; [done|..].
  { intros EQ. subst nkeyvl.
    have [EQ1 EQ2] : k = keyvl' ∧ γln = γl.
    { apply CONDnkeyvlγln. apply lookup_Zseq_Some in Hk. lia. }
    subst keyvl' γln. rewrite bool_decide_true; [|done]. done. }
  { iFrame "⊒elf@V". }

  iModIntro. iFrame "HkN Hγkn BIG_LLILG". iSplitL "LLILGk R".
  - iApply big_sepL_singleton. iExists GL. iFrame "LLILGk R".
  - iCombine "k↪γ GNγk" as "Res". iDestruct (view_at_objective_iff _ V with "Res") as "Res'".
    iCombine "BIG_EInvSeen G' Res'" as "Res''". iApply (view_at_mono with "Res''"); [done|].
    iIntros "(H1 & H2 & H3 & H4)". iApply big_sepL_snoc. iFrame "H1".
    repeat iExists _. iFrame.
Qed.

Lemma LastLinkInLastGen_update' keyvl keyvl' keyvr keyvr' keyv γkn γr γgn γl γln kN elf elnf eVlf P (nl nr : loc) tval V (nkeyvl : Z) lb :
  (keyvl' ≤ keyvl)%Z →
  (keyvr < keyvr')%Z →
  (keyvl ≤ nkeyvl ≤ keyvr → nkeyvl = keyvl' ∧ γln = γl)%Z →
  ¬(keyvl ≤ keyv ≤ keyvr)%Z →
  (loc_event_msg eVlf.(type)).1 = #(Some nr &ₜ tval) →
  PerKeyOmoInv γkn γr γgn (delete keyv kN) lb -∗
  ⎡ghost_map_auth γkn 1 kN⎤ -∗
  OmoEinfo γl elf eVlf -∗
  NodeTracked' γr γgn γl nl -∗
  (∃ n', NodeTracked' γr γgn γln n' ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n' nroot (genk, nkeyvl, Vk, Glvl, nxt))) -∗
  ShadowedBy γr (Link γl elf) (Link γln elnf) -∗
  @{V} OmoSeenEventS γr γgn γl elf -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nl nroot (genk, keyvl', Vk, Glvl, nxt)) -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nr nroot (genk, keyvr', Vk, Glvl, nxt)) -∗
  ([∗ list] keyv'' ∈ Zseq keyvl keyvr,
    ∃ GL, LastLinkInLastGen γkn γr γgn γl elf keyv'' GL (bool_decide (keyv'' = keyvl')) ∗ ⌜ P keyv'' GL ⌝) -∗
  @{V} EdgeSetInv γr γgn (Link γl elf) (EdgeSetInvSeen γkn γr γgn (Link γl elf))
  ==∗
  PerKeyOmoInv γkn γr γgn (delete keyv kN) lb ∗
  ⎡ghost_map_auth γkn 1 kN⎤ ∗
  ([∗ list] keyv'' ∈ Zseq keyvl keyvr,
    ∃ GL, LastLinkInLastGen γkn γr γgn γln elnf keyv'' GL (bool_decide (keyv'' = nkeyvl)) ∗ ⌜ P keyv'' GL ⌝) ∗
  @{V} ([∗ list] keyv'' ∈ Zseq keyvl keyvr, EdgeSetInvSeen γkn γr γgn (Link γln elnf) keyv'').
Proof.
  iIntros (LEkeyvl'keyvl LTkeyvrkeyvr' CONDnkeyvlγln NINkeyv eVlfEV) "HkN Hγkn #elf✓eVlf #Tnl
    #Hnkeyvl #elf←elnf #⊒elf@V #HMnl #HMnr BIG_LLILG #EInv⊒elf@V".
  iMod (LastLinkInLastGen_update with "HkN Hγkn elf✓eVlf Tnl Hnkeyvl elf←elnf ⊒elf@V HMnl HMnr
    BIG_LLILG EInv⊒elf@V") as "H"; try done.
  - rewrite dom_delete_L. set_solver-.
  - intros. rewrite dom_delete_L. set_solver.
Qed.

Lemma LastLinkInLastGen_update'' keyvl keyvl' keyvr keyvr' γkn γr γgn γl γln kN elf elnf eVlf P (nl nr : loc) tval V (nkeyvl : Z) lb :
  (keyvl' ≤ keyvl)%Z →
  (keyvr < keyvr')%Z →
  (keyvl ≤ nkeyvl ≤ keyvr → nkeyvl = keyvl' ∧ γln = γl)%Z →
  (loc_event_msg eVlf.(type)).1 = #(Some nr &ₜ tval) →
  PerKeyOmoInv γkn γr γgn kN lb -∗
  ⎡ghost_map_auth γkn 1 kN⎤ -∗
  OmoEinfo γl elf eVlf -∗
  NodeTracked' γr γgn γl nl -∗
  (∃ n', NodeTracked' γr γgn γln n' ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n' nroot (genk, nkeyvl, Vk, Glvl, nxt))) -∗
  ShadowedBy γr (Link γl elf) (Link γln elnf) -∗
  @{V} OmoSeenEventS γr γgn γl elf -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nl nroot (genk, keyvl', Vk, Glvl, nxt)) -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nr nroot (genk, keyvr', Vk, Glvl, nxt)) -∗
  ([∗ list] keyv'' ∈ Zseq keyvl keyvr,
    ∃ GL, LastLinkInLastGen γkn γr γgn γl elf keyv'' GL (bool_decide (keyv'' = keyvl')) ∗ ⌜ P keyv'' GL ⌝) -∗
  @{V} EdgeSetInv γr γgn (Link γl elf) (EdgeSetInvSeen γkn γr γgn (Link γl elf))
  ==∗
  PerKeyOmoInv γkn γr γgn kN lb ∗
  ⎡ghost_map_auth γkn 1 kN⎤ ∗
  ([∗ list] keyv'' ∈ Zseq keyvl keyvr,
    ∃ GL, LastLinkInLastGen γkn γr γgn γln elnf keyv'' GL (bool_decide (keyv'' = nkeyvl)) ∗ ⌜ P keyv'' GL ⌝) ∗
  @{V} ([∗ list] keyv'' ∈ Zseq keyvl keyvr, EdgeSetInvSeen γkn γr γgn (Link γln elnf) keyv'').
Proof.
  iIntros (LEkeyvl'keyvl LTkeyvrkeyvr' CONDnkeyvlγln eVlfEV) "HkN Hγkn #elf✓eVlf #Tnl
    #Hnkeyvl #elf←elnf #⊒elf@V #HMnl #HMnr BIG_LLILG #EInv⊒elf@V".
  iMod (LastLinkInLastGen_update with "HkN Hγkn elf✓eVlf Tnl Hnkeyvl elf←elnf ⊒elf@V HMnl HMnr
    BIG_LLILG EInv⊒elf@V") as "H"; try done.
Qed.

(* A message for logical deletion should be the last written message *)
Lemma logical_deletion_last_message γr γkn γgn γl γls lb ub keyv genk omol el eVl oloc tval El mol q Vk lvl l node :
  el ∈ omo_write_op omol →
  (loc_event_msg eVl.(type)).1 = #(oloc &ₜ tval) →
  (tval ≠ 0)%Z →
  OmoAuth γl γls q El omol mol _ -∗
  ( if decide (keyv ≠ ub)
  then NodeLevelLinkInv γr γkn γgn γl γls lb (omo_write_op omol) keyv genk Vk lvl l node
  else LastNodeLinkInv γl (omo_write_op omol) Vk) -∗
  OmoEinfo γl el eVl -∗
  ⌜ last (omo_write_op omol) = Some el ⌝.
Proof.
  iIntros (elIN eVlEV NZtval) "Ml● #Link #el✓eVl".

  destruct (decide (keyv = ub)) as [->|NEQkeyvub].
  { rewrite decide_False; [|lia].
    iDestruct "Link" as (eVl0) "[e0✓eVl0 [%Hwr %eVl0EV]]".
    rewrite elem_of_list_lookup in elIN. des.
    rewrite Hwr in elIN. destruct i; [|done]. inversion elIN. subst el. clear elIN.
    iPureIntro. rewrite Hwr. done. }

  rewrite decide_True; [|lia]. rewrite elem_of_list_lookup in elIN. des.
  apply lookup_lt_Some in elIN as LTi.
  destruct (decide (i = length (omo_write_op omol) - 1)) as [->|NEQi].
  { iPureIntro. rewrite last_lookup'. done. }

  have [el' Hel'] : is_Some (omo_write_op omol !! (S i)).
  { rewrite lookup_lt_is_Some. lia. }

  iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hel'|].
  iDestruct "H" as (???????) "(_ & _ & Hi & _)". clear eVl0 node' tval0 Vm keyv' Vk' Glvl'.
  iDestruct "Hi" as (????) "(Ml◯ & el✓eVl' & [%Hel %eVlEV'])".
  rewrite (_: S i - 1 = i) in Hel; [|lia].

  iDestruct (OmoAuth_OmoSnapOmo with "Ml● Ml◯") as %PREFIX.
  rewrite -lookup_omo_wr_event in Hel.
  eapply lookup_omo_mono in Hel; [|done].
  rewrite lookup_omo_wr_event elIN in Hel.
  inversion Hel. subst e'. clear Hel.

  iDestruct (OmoEinfo_agree with "el✓eVl el✓eVl'") as %<-. iClear "el✓eVl'".
  rewrite eVlEV in eVlEV'. inversion eVlEV'. done.
Qed.

Lemma loc_get_wr_event γl γsl q El omol mol el eVl :
  OmoAuth γl γsl q El omol mol loc_interpretable -∗
  OmoEinfo γl el eVl -∗
  ∃ el' eVl',
    OmoEinfo γl el' eVl' ∗
    ⌜ loc_event_msg eVl'.(type) = loc_event_msg eVl.(type)
    ∧ el' ∈ omo_write_op omol ⌝.
Proof.
  iIntros "Ml● #el✓eVl".
  iDestruct (OmoAuth_Linearizable with "Ml●") as %OMO_GOODl.
  iDestruct (OmoAuth_OmoEinfo with "Ml● el✓eVl") as %HeVl.
  iDestruct (OmoAuth_OmoEinfo' with "Ml● el✓eVl") as %[eidx Heidx].
  destruct eidx; last first.
  { repeat iExists _. iFrame "el✓eVl". iPureIntro. split; [done|].
    rewrite lookup_omo_wr_event in Heidx.
    rewrite elem_of_list_lookup. by eexists. }

  have [e' He'] : is_Some (lookup_omo omol (wr_event gen)).
  { rewrite lookup_omo_wr_event lookup_lt_is_Some -omo_write_op_length.
    apply lookup_omo_lt_Some in Heidx. done. }

  eapply lookup_omo_event_valid in He' as HeV'; [|done].
  destruct HeV' as [eV' HeV'].
  iDestruct (OmoEinfo_get with "Ml●") as "#e'✓eV'"; [exact HeV'|].
  repeat iExists _. iFrame "e'✓eV'". iPureIntro. split; last first.
  { rewrite lookup_omo_wr_event in He'.
    rewrite elem_of_list_lookup. by eexists. }

  eapply omo_stlist_length in OMO_GOODl as EQlenST.
  have [st Hst] : is_Some (mol !! gen).
  { rewrite lookup_lt_is_Some -EQlenST. rewrite lookup_omo_wr_event in He'.
    apply lookup_lt_Some in He'. rewrite -omo_write_op_length in He'. lia. }
  eapply omo_read_op_step in Hst as STEP; try done.

  have [e EQst] : ∃ e, st = (e, loc_event_msg eVl.(type)).
  { inversion STEP; subst; try done.
    - rewrite WRITE /=. by eexists.
    - destruct st. rewrite READ /=. by eexists.
    - rewrite UPDATE /=. by eexists. }

  subst st. destruct gen.
  - eapply omo_write_op_init_step in Hst as STEP'; try done.
    inversion STEP'; subst; try done.
    + rewrite WRITE. done.
    + rewrite READ. done.
    + rewrite UPDATE. done.
  - have [st' Hst'] : is_Some (mol !! gen).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. lia. }
    rewrite (_: S gen = gen + 1) in Hst, He'; [|lia].
    rewrite lookup_omo_wr_event in He'.
    eapply omo_write_op_step in Hst as STEP'; try done.
    inversion STEP'; subst; try done;
    [rewrite WRITE|rewrite READ|rewrite UPDATE]; done.
Qed.

(* If we arrived at the node with the same key during traversal, then we checked the mark field *)
Definition CheckedMark γr γgn γkeyv M γl (exist : bool) (keyv : Z) : vProp :=
  ∃ n (keyvn : Z),
    NodeTracked' γr γgn γl n ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n nroot (genk, keyvn, Vk, Glvl, nxt)) ∗
    ⌜ if exist then keyvn = keyv else True ⌝ ∗

    if decide (keyvn = keyv)
    then
      ∃ γm γms γmw e gen,
        meta (n >> 3) nroot (γm, γms, γmw) ∗
        (∃ M', HbIncluded γkeyv γm M M' Persist ∗ OmoUB γm M' e) ∗
        ⎡ mono_list_idx_own γmw gen e ⎤ ∗
        ⌜ if exist then gen = 0 else gen = 1 ⌝
    else emp.

Lemma OmoUBgen_get γkn γr γgn γp γkeyv γskeyv γkg γgl l q E omo GL p ph st lih lif links M gen keyv lb ub ML kN nodes keyvh hn γh LP LPN pvl :
  GL !! gen = Some (γgl, st) →
  p !! 0 = Some lih →
  last p = Some lif →
  lif ∈ links →
  dom_valid (dom kN) lb ub →
  LP_valid LP LPN →
  (lb ≤ keyvh)%Z →
  (keyvh < keyv)%Z →
  (keyv < ub)%Z →

  PathConsistency γr (ph ++ p) -∗
  OldestPath γr lih.(node) ph -∗
  ([∗ list] li ∈ p, ∃ M', HbIncluded γkeyv li.(node) M M' Persist ∗ OmoUB li.(node) M' li.(eid)) -∗
  NodeTracked' γr γgn lih.(node) hn -∗
  (∃ (genk : nat) (Vk : view) (Glvl : list (gname * gname * gname)) (nxt : loc), meta hn nroot (genk, keyvh, Vk, Glvl, nxt)) -∗
  IsWriteEvent γr γgn lih.(node) lih.(eid) 0 -∗
  ObserveAlive γkeyv hn pvl 0 M -∗
  CheckedMark γr γgn γkeyv M lif.(node) st.1 keyv -∗

  (* Resources for initial node *)
  InitNode γr γh -∗
  NodeTracked' γr γgn γh l -∗
  (∃ (Vk : view) (Glvl : list (gname * gname * gname)) (nxt : loc), meta l nroot (0, lb, Vk, Glvl, nxt)) -∗

  (* Resources from invariant *)
  GenLink_ShadowedBy γr γgn γkg GL keyv -∗
  OmoAuth γkeyv γskeyv q E omo GL.*2 _ -∗
  HbLinks γkn γr γgn γkeyv γkg keyv omo lb -∗
  OmoEview γkeyv M -∗
  ⎡ mono_list_auth_own γkg (1/2)%Qp GL ⎤ -∗
  ⎡ mono_list_lb_own γgl links ⎤ -∗
  ReachableInv γr nodes -∗
  NodesInv γkn γr γp γgn nodes lb ub l ML -∗
  PerKeyOmoInv γkn γr γgn (delete keyv kN) lb -∗
  LatestPath γkn γr γp γgn LP -∗
  LnodeInv LP ub -∗
  ⎡ ghost_map_auth γp 1 (gset_to_gmap 0 LPN) ⎤ -∗
  ⌜ OmoUBgen omo M gen ⌝.
Proof.
  intros GLgen Hlih LASTp lifIN VALdom VALLP LElbkeyvh LTkeyvhub LTkeyvub.
  iIntros "#PATH✓ #OPph #BIGUB #Thn #HMhn #WRlih #Alive #CMark #Iγh #Tγh #HMl GLSB M● #HBL".
  iIntros "#⊒M GL● #links◯ Hγr Hnodes HkN HLP #HLnode Hγp".
  iDestruct (OmoAuth_OmoEview with "M● ⊒M") as %MVAL.
  iDestruct (OmoAuth_Linearizable with "M●") as %OMO_GOOD.

  iIntros (e eIN). apply MVAL in eIN as eIN'.
  eapply lookup_omo_surjective in OMO_GOOD as Heidx; [|exact eIN']. clear eIN'.
  destruct Heidx as [eidx Heidx]. destruct (le_lt_dec (gen_of eidx) gen) as [LEgen|LTgen].
  { iPureIntro. exists eidx. done. }

  iDestruct ("HBL" $! e eidx with "[]") as "H"; [done|].
  iDestruct "H" as (γgl' st' li lidx pli) "(IDXeidx & IDXlidx & InESet & HbMark & OPpli & BIGHB)".

  iAssert (ShadowedBy γr lif li)%I with "[-]" as "#lif←li".
  { iDestruct (mono_list_auth_idx_lookup with "GL● IDXeidx") as %GLeidx.
    apply lookup_lt_Some in GLeidx as LTeidx.

    destruct (decide (st'.1 = false ∧ gen_of eidx ≠ 0)) as [[EQst' NZeidx]|CONDst'eidx].
    - iAssert (⌜ ∃ Vst, GL !! (gen_of eidx - 1) = Some (γgl', (true, Vst)) ⌝)%I
        with "[-]" as %[Vst GLpeidx].
      { iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact GLeidx|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
        iEval (rewrite decide_True; [|done]) in "Cond".
        iDestruct "Cond" as (?) "#IDX".
        iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
        iPureIntro. eexists. done. }

      iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact GLpeidx|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iDestruct "Cond" as (links') "[links'● BIGlinks']".

      destruct (decide (gen = gen_of eidx - 1)) as [->|NEQgeneidx].
      + rewrite GLpeidx in GLgen. inversion GLgen. subst γgl' st. clear GLgen.
        rewrite elem_of_list_lookup in lifIN. destruct lifIN as [lifidx Hlifidx].

        iAssert (⌜ lifidx < lidx ⌝)%I with "[-]" as %LTlifidxlidx.
        { destruct (decide (lifidx < lidx)) as [LTlifidxlidx|LElidxlifidx]; [done|].

          (* Derive contradiction using `CheckedMark` *)
          iDestruct "CMark" as (nlif keyvlif) "(Tlif & HMnlif & %EQ & CMark)".
          simpl in EQ. subst keyvlif.
          iEval (rewrite decide_True; [|done]) in "CMark".

          iDestruct (mono_list_idx_own_get with "links◯") as "IDXlifidx"; [exact Hlifidx|].
          iDestruct (mono_list_auth_idx_lookup with "links'● IDXlifidx") as %Hlifidx'.
          iDestruct (big_sepL_lookup with "BIGlinks'") as "[_ #SameNode]"; [exact Hlifidx'|].
          iDestruct "SameNode" as (nlif' keyvlif) "(Tlif' & HMnlif' & SameNode)".
          iDestruct (NodeTracked'_agree_1 with "Tlif Tlif'") as %<-. iClear "Tlif'".
          iAssert (⌜ keyvlif = keyv ⌝)%I with "[-]" as %->; [|iClear "HMnlif'"].
          { iDestruct "HMnlif" as (????) "HM1".
            iDestruct "HMnlif'" as (????) "HM2".
            iDestruct (meta_agree with "HM1 HM2") as %EQ.
            inversion EQ. done. }
          iEval (rewrite decide_True; [|done]) in "SameNode".

          iAssert (⌜ li.(node) = lif.(node) ⌝)%I with "[-]" as %EQlilif.
          { destruct (decide (lifidx = lidx)) as [->|NEQidx].
            - iDestruct (mono_list_idx_agree with "IDXlifidx IDXlidx") as %<-. done.
            - iDestruct ("SameNode" $! lidx with "[]") as "H"; [iPureIntro; lia|].
              iDestruct "H" as (?) "[IDX %EQ]".
              iDestruct (mono_list_idx_agree with "IDXlidx IDX") as %<-. done. }

          iDestruct "HbMark" as (nli keyvli) "(Tli & HMnli & HbMark)".
          iEval (rewrite EQlilif) in "Tli".
          iDestruct (NodeTracked'_agree_1 with "Tlif Tli") as %<-. iClear "Tli".
          iAssert (⌜ keyvli = keyv ⌝)%I with "[-]" as %->; [|iClear "HMnli"].
          { iDestruct "HMnlif" as (????) "HM1".
            iDestruct "HMnli" as (????) "HM2".
            iDestruct (meta_agree with "HM1 HM2") as %EQ.
            inversion EQ. done. }

          iEval (rewrite EQst' decide_True; [|split_and!; try done; lia]) in "HbMark".
          iDestruct "CMark" as (γm γms γmw em gen) "(HMnlif₃ & (%M' & M⊢M' & UB) & IDXgen & %EQgen)".
          simpl in EQgen. subst gen.
          iDestruct "HbMark" as (??? em') "(HMnlif₃' & IDXgen' & e⊒em')".
          iDestruct (meta_agree with "HMnlif₃ HMnlif₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnlif₃'".

          iAssert (OmoLe γm em' em)%I with "[-]" as "#em'≤em".
          { iDestruct "e⊒em'" as (em'') "[em'=em'' e⊒em'']".
            iDestruct (OmoHb_HbIncluded with "e⊒em'' M⊢M'") as %em''M'; [done|].
            iDestruct (big_sepS_elem_of with "UB") as "em''≤em"; [exact em''M'|].
            iApply (OmoEq_Le_trans with "em'=em'' em''≤em"). }

          iAssert (OmoLt γm em em')%I with "[-]" as "#em<em'".
          { iDestruct (ReachableInv_NodeTracked' with "Hγr Tlif") as %lifnodes.
            iDestruct (big_sepS_elem_of_acc with "Hnodes") as "[H Hnodes]"; [exact lifnodes|].
            iDestruct "H" as (??????) "(#T & #HM & (%Glvlflif & %LElenGlvlf & %EQlenGlvlf & %CONDkeyvlb)
              & RESnlif & NMI & _)".
            iDestruct (NodeTracked'_agree_1 with "Tlif T") as %<-. iClear "T".

            iDestruct "NMI" as (???????) "(HMnlif₃' & Mm● & omom↦ & Hγmw● & _)".
            iDestruct (meta_agree with "HMnlif₃ HMnlif₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnlif₃'".
            iDestruct (mono_list_auth_idx_lookup with "Hγmw● IDXgen") as %Hem.
            iDestruct (mono_list_auth_idx_lookup with "Hγmw● IDXgen'") as %Hem'.

            iApply (OmoLt_get _ _ _ _ _ _ (wr_event 0) (wr_event 1) with "Mm●").
            - rewrite lookup_omo_wr_event. done.
            - rewrite lookup_omo_wr_event. done.
            - simpl. lia. }

          by iDestruct (OmoLe_Lt_contra with "em'≤em em<em'") as %?. }

        iDestruct (mono_list_auth_idx_lookup with "links'● IDXlidx") as %Hlidx.
        iDestruct (big_sepL_lookup with "BIGlinks'") as "[#GInv _]"; [exact Hlidx|].

        iDestruct "GInv" as (GL' γgl' st'' links'') "(GL'◯ & %GL'peidx & links''◯ & %links''lidx & BIG & _)".
        iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXpeidx"; [exact GL'peidx|].
        iDestruct (mono_list_auth_idx_lookup with "GL● IDXpeidx") as %GLpeidx'.
        rewrite GLpeidx in GLpeidx'. inversion GLpeidx'. subst γgl' st''. clear GLpeidx'.

        apply lookup_lt_Some in links''lidx as LTlidx.
        have [lif' Hlifidx'] : is_Some (links'' !! lifidx) by rewrite lookup_lt_is_Some; lia.
        iDestruct (mono_list_idx_own_get with "links◯") as "IDX1"; [exact Hlifidx|].
        iDestruct (mono_list_idx_own_get with "links''◯") as "IDX2"; [exact Hlifidx'|].
        iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %<-. iClear "IDX1 IDX2".

        iDestruct (big_sepL_lookup _ _ lifidx with "BIG") as "$".
        rewrite lookup_take_Some. split; [done|]. lia.
      + iDestruct (mono_list_auth_idx_lookup with "links'● IDXlidx") as %Hlidx.
        iDestruct (big_sepL_lookup with "BIGlinks'") as "[#GInv _]"; [exact Hlidx|].

        iDestruct "GInv" as (GL' γgl'' st'' links'') "(GL'◯ & %GL'peidx & links''◯ & %links''lidx & _ & BIG)".
        iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXpeidx"; [exact GL'peidx|].
        iDestruct (mono_list_auth_idx_lookup with "GL● IDXpeidx") as %GLpeidx'.
        rewrite GLpeidx in GLpeidx'. inversion GLpeidx'. subst γgl'' st''. clear GLpeidx'.

        apply lookup_lt_Some in GL'peidx as LTpeidx.
        have [x GL'gen] : is_Some (GL' !! gen) by rewrite lookup_lt_is_Some; lia.
        iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXgen"; [exact GL'gen|].
        iDestruct (mono_list_auth_idx_lookup with "GL● IDXgen") as %GLgen'.
        rewrite GLgen in GLgen'. inversion GLgen'. subst x. clear GLgen'.

        iDestruct (big_sepL_lookup _ _ gen with "BIG") as "H".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        iDestruct "H" as (?? links''') "(%EQ & Hγgl● & BIG')".
        inversion EQ. subst γgl'0 st'0. clear EQ.

        iDestruct (mono_list_auth_pown_lb_valid with "Hγgl● links◯") as %PRE.
        iDestruct (big_sepL_elem_of with "BIG'") as "$".
        eapply elem_of_prefix; try done.
    - iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact GLeidx|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iEval (rewrite decide_False; [|done]) in "Cond".
      iDestruct "Cond" as (links') "[links'● BIGlinks']".

      iDestruct (mono_list_auth_idx_lookup with "links'● IDXlidx") as %Hlidx.
      iDestruct (big_sepL_lookup with "BIGlinks'") as "[#GInv _]"; [exact Hlidx|].

      iDestruct "GInv" as (GL' γgl'' st'' links'') "(GL'◯ & %GL'eidx & links''◯ & %links''lidx & _ & BIG)".
      iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXeidx'"; [exact GL'eidx|].
      iDestruct (mono_list_idx_agree with "IDXeidx IDXeidx'") as %[<- <-]%pair_inj. iClear "IDXeidx'".

      apply lookup_lt_Some in GL'eidx as LTeidx'.
      have [x GL'gen] : is_Some (GL' !! gen) by rewrite lookup_lt_is_Some; lia.
      iDestruct (mono_list_idx_own_get with "GL'◯") as "IDXgen"; [exact GL'gen|].
      iDestruct (mono_list_auth_idx_lookup with "GL● IDXgen") as %GLgen'.
      rewrite GLgen in GLgen'. inversion GLgen'. subst x. clear GLgen'.

      iDestruct (big_sepL_lookup _ _ gen with "BIG") as "H".
      { rewrite lookup_take_Some. split; [done|]. lia. }
      iDestruct "H" as (?? links''') "(%EQ & Hγgl● & BIG')".
      inversion EQ. subst γgl'0 st'0. clear EQ.

      iDestruct (mono_list_auth_pown_lb_valid with "Hγgl● links◯") as %PRE.
      iDestruct (big_sepL_elem_of with "BIG'") as "$".
      eapply elem_of_prefix; try done. }

  iDestruct "lif←li" as (?) "[OP #LT]".
  iDestruct (OldestPath_agree with "OPpli OP") as %<-. iClear "OP".
  iDestruct ("LT" $! (ph ++ p) with "[] PATH✓") as "H". { iPureIntro. rewrite last_app LASTp. done. }
  iDestruct "H" as (????) "[(%Hi & %Hj & %EQli1'li2') LT']".

  (* Case analysis *)
  destruct (le_lt_dec (length ph) i) as [LE|LT].
  { (* length ph ≤ i: intersection with OldestPath `pli` occurs at `p` *)
    rewrite lookup_app_r in Hi; [|lia].
    iDestruct (big_sepL_lookup with "BIGUB") as (M') "[M⊢M' UBli1']"; [exact Hi|].

    have [j' Hj'] : ∃ j', (li :: pli) !! j' = Some li2'.
    { destruct (decide (j = length pli)) as [->|NEQj].
      - rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. exists 0. done.
      - rewrite lookup_app_1_ne in Hj; [|done]. exists (S j). done. }

    iDestruct (big_sepL_lookup with "BIGHB") as "[HB _]"; [done|].
    iDestruct "HB" as "[HB _]". iDestruct "HB" as (li2'e) "[EQ HB]".

    rewrite -EQli1'li2'.
    iDestruct (OmoHb_HbIncluded with "HB M⊢M'") as %li2'eIN; [done|].
    iDestruct (big_sepS_elem_of with "UBli1'") as "LE"; [done|].
    iDestruct (OmoEq_Le_trans with "EQ LE") as "LE'".
    by iDestruct (OmoLe_Lt_contra with "LE' LT'") as %?. }

  (* i < length ph: intersection with OldestPath `pli` occurs at another OldestPath `ph` *)
  rewrite lookup_app_l in Hi; [|done].

  iAssert (∃ li', InEdgeSet γr γgn li' keyvh ∗ ⌜ li' ∈ pli ++ [li] ⌝)%I
    with "[-]" as (plih) "[#InESetkeyvh %plihIN]".
  { iAssert (∀ i,
        (∃ j lij, InEdgeSet γr γgn lij keyvh ∗ ⌜ (pli ++ [li]) !! j = Some lij ∧ j ≤ i ⌝)
      ∨ (∃ lii n keyvn, ⌜ (pli ++ [li]) !! (S i) = Some lii ∧ (keyvn ≤ keyvh)%Z ⌝ ∗
          NodeTracked' γr γgn lii.(node) n ∗
          (∃ (genk : nat) (Vk : view) (Glvl : list (gname * gname * gname)) (nxt : loc),
            meta n nroot (genk, keyvn, Vk, Glvl, nxt))))%I with "[-]" as "#H".
    { iDestruct (OldestPath_wf with "OPpli") as "pli✓".
      destruct (decide (pli = [])) as [->|Npli].
      { iDestruct (OldestPath_nil with "OPpli Iγh") as %<-.
        iIntros (k). iLeft. iExists 0,li. iSplit; last first.
        { iPureIntro. split; [done|]. lia. }

        iDestruct "InESet" as (??????) "(T & EINFO & HMn1 & HMn2 & [%EV %Kcmp])".
        iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
        iAssert (⌜ keyv1 = lb ⌝)%I with "[-]" as %->.
        { iDestruct "HMl" as (???) "HMl". iDestruct "HMn1" as (????) "HMn1".
          iDestruct (meta_agree with "HMl HMn1") as %EQmeta. inversion EQmeta. done. }
        repeat iExists _. iFrame "Tγh EINFO HMn2 HMn1".
        iPureIntro. split; [done|]. lia. }

      have [plif Hplif] : is_Some (last pli) by rewrite last_is_Some.
      rewrite Hplif. iDestruct "pli✓" as "[pli✓ plif↦ₗli]".

      iIntros (k). iInduction k as [|k] "IH".
      - iDestruct "pli✓" as "[(%pli0 & %Hpli0 & Init) pli✓]".
        iDestruct (InitNode_agree with "Iγh Init") as %->. iClear "Init".

        iAssert (∃ li', LinkPointsTo γr pli0 li'.(node) ∗ ⌜ (pli ++ [li]) !! 1 = Some li' ⌝)%I
          with "[-]" as (li') "[#pli0↦ₗli' %Hli']".
        { destruct (decide (length pli = 1)) as [EQlen|NEQlen].
          - rewrite last_lookup' EQlen /= Hpli0 in Hplif. inversion Hplif. subst plif. clear Hplif.
            iExists li. iFrame "plif↦ₗli". iPureIntro. rewrite -EQlen lookup_app_1_eq. done.
          - have NZpli : length pli ≠ 0 by destruct pli.
            have [pli1 Hpli1] : is_Some (pli !! 1) by rewrite lookup_lt_is_Some; lia.

            iDestruct ("pli✓" $! 0 pli0 pli1 with "[]") as "pli0↦ₗpli1"; [done|].
            iExists pli1. iFrame "pli0↦ₗpli1". iPureIntro. rewrite lookup_app_l; [done|]. lia. }

        iDestruct (LinkPointsTo_wf with "pli0↦ₗli'") as (eVl' ??) "(li'✓eVl' & Tli'inner & %eVlEV)".
        iAssert (NodeTracked' γr γgn li'.(node) n)%I with "[-]" as "#Tli'".
        { iDestruct (ReachableInv_NodeTracked with "Hγr Tli'inner") as %li'nodes.
          iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact li'nodes|].
          iDestruct "H" as (??????) "[#T _]". iPoseProof "T" as "[Tinner _]".
          iDestruct (NodeTracked_agree with "Tli'inner Tinner") as %<-.
          iFrame "T". }

        iDestruct (ReachableInv_NodeTracked' with "Hγr Tγh") as %lnodes.
        iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lnodes|].
        iDestruct "HMl" as (Vkl Glvll nxtl) "HMl".
        iDestruct "H" as (??????) "(T & HM & (%H0Glvll & %LElenGlvll & %EQlenGlvll & _) & Res & _ & BIGGlvll)".
        iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
        iDestruct (meta_agree with "HMl HM") as %EQmeta. inversion EQmeta.
        subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

        have [[[γl γsl] γw] H0Glvll'] : is_Some (Glvll !! 0) by destruct Glvll.
        rewrite !list_lookup_fmap H0Glvll' in H0Glvll. inversion H0Glvll. subst γl. clear H0Glvll.
        iDestruct (big_sepL_lookup with "BIGGlvll") as "H"; [exact H0Glvll'|]. simpl.
        iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Lastl)".

        iDestruct (loc_get_wr_event with "Ml● li'✓eVl'") as (el eVl) "[#el✓eVl [%EV %elIN]]".
        rewrite elem_of_list_lookup in elIN. destruct elIN as [elidx Hel].

        rewrite decide_True; [|lia].
        iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Hel|].
        iDestruct "H" as (???? keyvn Vkn Glvln) "(el✓eVl' & [%EV' _] & _ & _ & HMn & Tn & _ & %LTlbkeyvn & _)".
        iDestruct (OmoEinfo_agree with "el✓eVl el✓eVl'") as %<-. iClear "el✓eVl'".
        rewrite -EV EV' in eVlEV. inversion eVlEV. subst node' tval. clear eVlEV.
        iDestruct "Tn" as (?) "Tn". iDestruct (NodeTracked'_agree_2 with "Tli' Tn") as %<-. iClear "Tn".
        iDestruct "HMn" as (??) "HMn".

        have [LTkeyvhkeyvn|LEkeyvnkeyvh] : (keyvh < keyvn ∨ keyvn ≤ keyvh)%Z by lia.
        + iLeft. iExists 0,pli0. iSplit; last first.
          { iPureIntro. split; [|done]. rewrite lookup_app_l; [done|].
            apply lookup_lt_Some in Hpli0. lia. }

          repeat iExists _. iFrame "Tγh li'✓eVl'". iSplit; last iSplit.
          * repeat iExists _. iFrame "HMl".
          * repeat iExists _. iFrame "HMn".
          * iPureIntro. rewrite -EV EV'. split; [done|]. lia.
        + iRight. iExists li',n,keyvn. iFrame "Tli'". iSplit.
          * iPureIntro. split; [done|]. lia.
          * repeat iExists _. iFrame "HMn".
      - iDestruct ("IH" with "GLSB M● GL● Hγr Hnodes HkN HLP Hγp") as "#CASE". iClear "IH".
        iDestruct "CASE" as "[H|H]".
        { iDestruct "H" as (??) "[H1 [%H1 %H2]]".
          iLeft. repeat iExists _. iFrame "H1". iPureIntro. split; [done|]. lia. }

        iDestruct "H" as (li' np keyvnp) "([%Hli' %LEkeyvnpkeyvh] & Tnp & HMnp)".
        apply lookup_lt_Some in Hli' as LTSk. rewrite app_length /= in LTSk.
        destruct (decide (k = length pli - 1)) as [->|NEQk].
        + (* We arrived at the last node in the `pli ++ [li]` *)
          rewrite (_: S (length pli - 1) = length pli) in Hli'; [|lia].
          rewrite lookup_app_1_eq in Hli'. inversion Hli'. subst li'. clear Hli'.

          iDestruct "InESet" as (??????) "(T & EINFO & HMn1 & HMn2 & [%EV %Hcmp])".
          iDestruct (NodeTracked'_agree_1 with "Tnp T") as %<-. iClear "T".
          iAssert (⌜ keyv1 = keyvnp ⌝)%I with "[]" as %->.
          { iDestruct "HMnp" as (????) "HMnp". iDestruct "HMn1" as (????) "HMn1".
            iDestruct (meta_agree with "HMnp HMn1") as %EQmeta. inversion EQmeta. done. }

          iLeft. iExists (length pli),li. iSplit.
          * repeat iExists _. iFrame "Tnp EINFO HMn2 HMn1". iPureIntro.
            split; [done|]. lia.
          * iPureIntro. rewrite lookup_app_1_eq. split; [done|]. lia.
        + (* Next node in `pli ++ [li]` exists *)
          have [li'' Hli''] : is_Some ((pli ++ [li]) !! (S (S k))).
          { rewrite lookup_lt_is_Some app_length /=. lia. }

          iAssert (LinkPointsTo γr li' li''.(node))%I with "[]" as "li'↦ₗli''".
          { destruct (decide (k = length pli - 2)) as [->|NEQk'].
            - rewrite (_: S (length pli - 2) = length pli - 1) in Hli'; [|lia].
              rewrite lookup_app_l in Hli'; [|lia].
              rewrite last_lookup' Hli' in Hplif. inversion Hplif. subst plif. clear Hplif.
              rewrite (_: S (S (length pli - 2)) = length pli) in Hli''; [|lia].
              rewrite lookup_app_1_eq in Hli''. inversion Hli''. subst li''. clear Hli''.
              iFrame "plif↦ₗli".
            - rewrite lookup_app_l in Hli'; [|lia].
              rewrite lookup_app_l in Hli''; [|lia].

              iDestruct "pli✓" as "[_ pli✓]".
              iDestruct ("pli✓" $! (S k) li' li'' with "[]") as "li'↦ₗli''".
              { iPureIntro. rewrite (_: S k + 1 = S (S k)); [|lia]. done. }
              iFrame "li'↦ₗli''". }

          iDestruct (LinkPointsTo_wf with "li'↦ₗli''")
            as (eVl' ??) "(li'✓eVl' & Tli''inner & %eVlEV)".
          iAssert (NodeTracked' γr γgn li''.(node) n)%I with "[-]" as "#Tli''".
          { iDestruct (ReachableInv_NodeTracked with "Hγr Tli''inner") as %li'nodes.
            iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact li'nodes|].
            iDestruct "H" as (??????) "[#T _]". iPoseProof "T" as "[Tinner _]".
            iDestruct (NodeTracked_agree with "Tli''inner Tinner") as %<-.
            iFrame "T". }

          iDestruct (ReachableInv_NodeTracked' with "Hγr Tnp") as %li'nodes.
          iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact li'nodes|].
          iDestruct "HMnp" as (genknp Vknp Glvlnp nxtnp) "HMnp".
          iDestruct "H" as (??????) "(T & HM & (%H0Glvlnp & %LElenGlvlnp & %EQlenGlvlnp) &
            Res & _ & BIGGlvlnp)".
          iDestruct (NodeTracked'_agree_1 with "Tnp T") as %<-. iClear "T".
          iDestruct (meta_agree with "HMnp HM") as %EQmeta. inversion EQmeta.
          subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

          have [[[γl γsl] γw] H0Glvlnp'] : is_Some (Glvlnp !! 0) by destruct Glvlnp.
          rewrite !list_lookup_fmap H0Glvlnp' in H0Glvlnp. inversion H0Glvlnp.
          subst γl. clear H0Glvlnp.
          iDestruct (big_sepL_lookup with "BIGGlvlnp") as "H"; [exact H0Glvlnp'|]. simpl.
          iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Lastl)".

          iDestruct (loc_get_wr_event with "Ml● li'✓eVl'")
            as (el eVl) "[#el✓eVl [%EV %elIN]]".
          rewrite elem_of_list_lookup in elIN. destruct elIN as [elidx Hel].

          rewrite decide_True; [|lia].
          iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Hel|].
          iDestruct "H" as (???? keyvn Vkn Glvln) "(el✓eVl' & [%EV' _] & _ &
            _ & HMn & Tn & _ & %LTlbkeyvn & _)".
          iDestruct (OmoEinfo_agree with "el✓eVl el✓eVl'") as %<-. iClear "el✓eVl'".
          rewrite -EV EV' in eVlEV. inversion eVlEV. subst node' tval. clear eVlEV.
          iDestruct "Tn" as (?) "Tn".
          iDestruct (NodeTracked'_agree_2 with "Tli'' Tn") as %<-. iClear "Tn".
          iDestruct "HMn" as (??) "HMn".

          have [LTkeyvhkeyvn|LEkeyvnkeyvh] : (keyvh < keyvn ∨ keyvn ≤ keyvh)%Z by lia.
          * iLeft. iExists (S k),li'. iSplit.
            -- repeat iExists _. iFrame "Tnp li'✓eVl'". iSplit; last iSplit.
                ++ repeat iExists _. iFrame "HMnp".
                ++ repeat iExists _. iFrame "HMn".
                ++ iPureIntro. rewrite -EV EV'. split; [done|]. lia.
            -- iPureIntro. split; [done|]. lia.
          * iRight. iExists li'',n,keyvn. iFrame "Tli''". iSplit; [done|].
            repeat iExists _. iFrame "HMn". }

    iDestruct ("H" $! (length pli + 1)%nat) as "[CASE|CASE]".
    - iDestruct "CASE" as (??) "[InESet' [%Hlij _]]".
      iExists _. iFrame "InESet'".
      iPureIntro. rewrite elem_of_list_lookup. by eexists.
    - iDestruct "CASE" as (???) "[[%H _] _]".
      apply lookup_lt_Some in H. rewrite app_length /= in H. lia. }

  have plihIN' : plih ∈ li :: pli.
  { rewrite elem_of_list_lookup in plihIN. destruct plihIN as [plihidx plihIN].
    rewrite elem_of_list_lookup. destruct (decide (plihidx = length pli)) as [->|NEQplihidx].
    - rewrite lookup_app_1_eq in plihIN. inversion plihIN. subst plih. clear plihIN.
      exists 0. done.
    - rewrite lookup_app_1_ne in plihIN; [|done].
      exists (S plihidx). done. }

  (* Find `plih` from the GenLink of `keyvh` *)
  iAssert (∃ genplih stplih, LinkTrackedByOMO γkn plih.(node) plih.(eid) keyvh genplih stplih ∗
    ⌜ ¬(stplih.1 = false ∧ genplih ≠ 0) ⌝)%I
    with "[-]" as (genplih stplih) "[#LTBOplih %CONDstplihgenplih]".
  { iAssert (∃ genplih stplih, LinkTrackedByOMO γkn plih.(node) plih.(eid) keyvh genplih stplih)%I
      with "[-]" as (??) "#LTBOplih".
    { iDestruct (big_sepL_elem_of with "BIGHB") as "[_ EInv]"; [exact plihIN'|].
      iDestruct "InESetkeyvh" as (n1 n2 ? keyvn1 keyvn2 eVl) "(Tplih & plih✓eVl & HMn1 & HMn2 & [%eVlEV %Hcmp])".
      iDestruct "EInv" as (??????) "(plih✓eVl' & %eVlEV' & Tplih' & HMn1' & HMn2' & BIGEInvHB)".
      iDestruct (NodeTracked'_agree_1 with "Tplih Tplih'") as %<-. iClear "Tplih'".
      iDestruct (OmoEinfo_agree with "plih✓eVl plih✓eVl'") as %<-. iClear "plih✓eVl'".
      rewrite eVlEV in eVlEV'. inversion eVlEV'. subst node'' tval0. clear eVlEV'.
      iAssert (⌜ keyv0 = keyvn1 ∧ keyv' = keyvn2 ⌝)%I with "[]" as %[-> ->]; [|iClear "HMn1' HMn2'"].
      { iDestruct "HMn1" as (????) "HMn1". iDestruct "HMn1'" as (????) "HMn1'".
        iDestruct "HMn2" as (????) "HMn2". iDestruct "HMn2'" as (????) "HMn2'".
        iDestruct (meta_agree with "HMn1 HMn1'") as %EQmeta.
        iDestruct (meta_agree with "HMn2 HMn2'") as %EQmeta'.
        inversion EQmeta. inversion EQmeta'. done. }

      iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyvh - keyvn1)) keyvh with "BIGEInvHB") as "EInvHB".
      { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
        simpl. rewrite (_: (Z.to_nat (keyvh - keyvn1) + keyvn1 = keyvh)%Z); [|lia]. done. }
      iDestruct "EInvHB" as (γkh γksh γkgh genh ih) "(keyvh↪γ & GNγkh & GInv)".
      iDestruct "GInv" as (GLh ? sth linksh) "(GLh◯ & %GLhgenh & linksh◯ & %linkshih & _)".
      iDestruct (mono_list_idx_own_get with "GLh◯") as "IDXgenh"; [done|].
      iExists genh,sth. repeat iExists _. iFrame "keyvh↪γ GNγkh IDXgenh linksh◯".
      iPureIntro. destruct plih. done. }

    destruct (decide (stplih.1 = false ∧ genplih ≠ 0)) as [[EQstplih NZgenplih]|Cond]; last first.
    { iFrame "LTBOplih". iPureIntro. done. }

    (* Get latest information about GenLink of `keyvh` *)
    have keyvhkN : keyvh ∈ dom kN by apply VALdom; lia.
    rewrite elem_of_dom in keyvhkN. destruct keyvhkN as [x HkNkeyh].
    iDestruct (big_sepM_lookup _ _ keyvh with "HkN") as "H". { rewrite lookup_delete_ne; [done|lia]. }
    iDestruct "H" as (γkh γksh Eh omoh γkgh GLh) "([%EQx %EQlenh] & #GNγkh &
      #keyvh↪γ & Mkeyvh● & GLh● & GLSBh & #HBLh)".
    subst x.

    iDestruct "LTBOplih" as (??? γglh linksh ih) "(keyvh↪γ' & GNγkh' & IDXgenplih & linksh◯ & %Hih)".
    iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
    iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".
    iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih") as %GLhgenplih.

    iAssert (⌜ ∃ Vst, GLh !! (genplih - 1) = Some (γglh, (true, Vst)) ⌝)%I
      with "[-]" as %[Vst GLhpgenplih].
    { iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
      iEval (rewrite decide_True; [|done]) in "Cond".
      iDestruct "Cond" as (?) "#IDX".
      iDestruct (mono_list_auth_idx_lookup with "GLh● IDX") as %Hlookup.
      iPureIntro. eexists. done. }

    iExists (genplih - 1),(true, Vst). iSplitL; last first.
    { iPureIntro. simpl. unfold not. intros [H _]. done. }

    repeat iExists _. iFrame "keyvh↪γ GNγkh linksh◯".
    iDestruct (mono_list_lb_own_get with "GLh●") as "#GLh◯".
    iDestruct (mono_list_idx_own_get with "GLh◯") as "$"; [done|].
    iPureIntro. done. }

  (* Find `lih` from the GenLink of `keyvh` *)
  iDestruct (ReachableInv_NodeTracked' with "Hγr Thn") as %lihnodes.
  iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact lihnodes|].
  iDestruct "HMhn" as (genkhn Vkhn Glvlhn nxthn) "HMhn".
  iDestruct "H" as (??????) "(T & HM & (%H0Glvlhn & %LElenGlvlhn & %EQlenGlvlhn &
    %VALkeyvnh & %CONDkeyvhlb) & Res & NMIhn & BIGGlvlhn)".
  iDestruct (NodeTracked'_agree_1 with "Thn T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMhn HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  have [[[γl γls] γw] H0Glvlhn'] : is_Some (Glvlhn !! 0) by destruct Glvlhn.
  rewrite !list_lookup_fmap H0Glvlhn' in H0Glvlhn. inversion H0Glvlhn. subst γl. clear H0Glvlhn.
  iDestruct (big_sepL_lookup_acc with "BIGGlvlhn") as "[H BIGGlvlhn]"; [exact H0Glvlhn'|]. iSimpl in "H".
  iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Lastl)".
  rewrite (@decide_True _ (keyvh ≠ ub)); [|lia].

  iAssert (⌜ lih.(eid) ∈ omo_write_op omol ⌝)%I with "[-]" as %lihIN.
  { iDestruct "WRlih" as (???) "(T & HM & IDX)".
    iDestruct (NodeTracked'_agree_1 with "Thn T") as %<-. iClear "T".
    iDestruct "HM" as (?????) "[HM [%H1 %H2]]".
    iDestruct (meta_agree with "HMhn HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
    rewrite !list_lookup_fmap !H0Glvlhn' in H1,H2.
    inversion H2. subst γw0. clear H1 H2.

    iDestruct (mono_list_auth_idx_lookup with "Hγw● IDX") as %Hgen.
    iPureIntro. rewrite elem_of_list_lookup. by eexists. }
  rewrite elem_of_list_lookup in lihIN. destruct lihIN as [lihidx Hlihidx].

  iAssert (∃ stlih eVlih oloclih tlih, LinkTrackedByOMO γkn lih.(node) lih.(eid) keyvh genkhn stlih ∗
    OmoEinfo lih.(node) lih.(eid) eVlih ∗
    ⌜ (loc_event_msg eVlih.(type)).1 = #(oloclih &ₜ tlih) ∧ if stlih.1 then True else genkhn = 0 ⌝)%I
      with "[-]" as (stlih eVlih oloclih) "(%tlih & #LTBOlih & #lih✓eVlih & [%eVlihEV %EQstlihgenkhn])".
  { iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Hlihidx|].
    iDestruct "H" as (???????) "($ & [%EV _] & _ & _ & _ & _ & _ & _ & _ & _ & _ & (%V & LTBO & _) & _)".
    move: (bool_decide (keyvh ≠ lb), V) => stlih.

    iAssert (⌜ if stlih.1 then True else genkhn = 0 ⌝)%I with "[-]" as %EQstlihgenkhn.
    { iDestruct "NMIhn" as (???????) "(_ & _ & _ & _ & _ & H & _)".
      iDestruct "H" as (?) "(_ & _ & LTBO')".
      iEval (rewrite decide_True; [|lia]) in "LTBO'".
      iDestruct "LTBO'" as (??) "[LTBO' _]".
      iDestruct (LinkTrackedByOMO_agree with "LTBO LTBO'") as %->. iSimpl.

      destruct (decide (keyvh = lb)) as [->|NEQkeyvh].
      - have EQ : hn = l by rewrite -CONDkeyvhlb. subst hn.
        iDestruct "HMl" as (???) "HMl".
        iDestruct (meta_agree with "HMl HMhn") as %EQ.
        inversion EQ. subst genkhn Vkhn Glvlhn nxthn. clear EQ.
        iPureIntro. rewrite bool_decide_false; [|lia]. done.
      - iPureIntro. rewrite bool_decide_true; [|lia]. done. }

    repeat iExists _. iFrame "LTBO". iPureIntro. rewrite EV. done. }

  (* Get latest information about GenLink of `keyvh` *)
  have keyvhkN : keyvh ∈ dom kN by apply VALdom; lia.
  rewrite elem_of_dom in keyvhkN. destruct keyvhkN as [x HkNkeyh].
  iDestruct (big_sepM_lookup _ _ keyvh with "HkN") as "H". { rewrite lookup_delete_ne; [done|lia]. }
  iDestruct "H" as (γkh γksh Eh omoh γkgh GLh) "([%EQx %EQlenh] & #GNγkh &
    #keyvh↪γ & Mkeyvh● & GLh● & GLSBh & #HBLh)".
  subst x.

  (* Prove that `lih` should be positioned strictly earlier than `plih` in the GenLink *)
  iDestruct "LTBOplih" as (??? γglplih linksplih iplih) "(keyvh↪γ' & GNγkh' & IDXgenplih & linksplih◯ & %Hiplih)".
  iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
  iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".
  iDestruct (mono_list_idx_own_get with "linksplih◯") as "IDXiplih"; [done|].
  iClear "linksplih◯". clear Hiplih linksplih.
  iPoseProof "LTBOlih" as (??? γgllih linkslih ilih) "(keyvh↪γ' & GNγkh' & IDXgenlih & linkslih◯ & %Hilih)".
  iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
  iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".
  iDestruct (mono_list_idx_own_get with "linkslih◯") as "IDXilih"; [done|].
  iClear "linkslih◯". clear Hilih linkslih.

  iAssert (⌜ genkhn < genplih ∨ (genkhn = genplih ∧ ilih < iplih) ⌝)%I with "[-]" as %CMPlihplih.
  { iAssert (□ (ShadowedBy γr plih lih -∗ False))%I with "[]" as "#SBcontra".
    { iModIntro. iIntros "#SB".
      iDestruct "SB" as (?) "[OPph' #LT2]".
      iDestruct (OldestPath_agree with "OPph OPph'") as %<-. iClear "OPph'".

      rewrite elem_of_list_lookup in plihIN. destruct plihIN as [idxpli Hidxpli].
      iAssert (PathConsistency γr (take idxpli pli ++ [plih]))%I with "[]" as "#PATH✓'".
      { destruct (decide (idxpli = length pli)) as [->|NEQidxpli].
        - rewrite lookup_app_1_eq in Hidxpli. inversion Hidxpli. subst plih. clear Hidxpli.
          rewrite take_ge; [|lia].
          by iApply (PathConsistency_get_from_OldestPath with "OPpli").
        - rewrite lookup_app_1_ne in Hidxpli; [|done].
          iDestruct (PathConsistency_get_from_OldestPath' with "OPpli") as "PATH✓'"; [by destruct pli|].
          iApply (PathConsistency_mono with "PATH✓'").
          + rewrite -take_S_r; [|done]. by apply prefix_take.
          + unfold not. intros H. apply (f_equal length) in H. rewrite app_length /= in H. lia. }
      iDestruct ("LT2" with "[] PATH✓'") as "H"; [by rewrite last_snoc|].
      iDestruct "H" as (i' j' li1'' li2'') "[(%Hi' & %Hj' & %EQli1''li2'') LT2']".

      rewrite (_: take idxpli pli ++ [plih] = take (S idxpli) (pli ++ [li])) in Hi'; last first.
      { erewrite take_S_r; [|done].
        apply lookup_lt_Some in Hidxpli. rewrite app_length /= in Hidxpli.
        rewrite take_app_le; [done|lia]. }
      rewrite lookup_take_Some in Hi'. destruct Hi' as [Hi' LTi'].

      iAssert (OldestPath γr li1''.(node) (take i' pli))%I with "[]" as "OPli1''".
      { destruct (decide (i' = length pli)) as [->|NEQi'].
        - rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst li1''. clear Hi'.
          rewrite (take_ge pli (length pli)); [|lia]. iFrame "OPpli".
        - rewrite lookup_app_1_ne in Hi'; [|done].
          iApply (OldestPath_partial with "OPpli"). done. }

      iAssert (OldestPath γr li2''.(node) (take j' ph))%I with "[]" as "OPli2''".
      { destruct (decide (j' = length ph)) as [->|NEQj'].
        - rewrite lookup_app_1_eq in Hj'. inversion Hj'. subst li2''. clear Hj'.
          rewrite (take_ge ph (length ph)); [|lia]. iFrame "OPph".
        - rewrite lookup_app_1_ne in Hj'; [|done].
          iApply (OldestPath_partial with "OPph"). done. }

      rewrite -EQli1''li2''. iDestruct (OldestPath_agree with "OPli1'' OPli2''") as %EQpliphi'j'.

      iAssert (OldestPath γr li1'.(node) (take i ph))%I with "[]" as "OPli1'".
      { iApply (OldestPath_partial with "OPph"). done. }

      iAssert (OldestPath γr li2'.(node) (take j pli))%I with "[]" as "OPli2'".
      { destruct (decide (j = length pli)) as [->|NEQj'].
        - rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          rewrite (take_ge pli (length pli)); [|lia]. iFrame "OPpli".
        - rewrite lookup_app_1_ne in Hj; [|done].
          iApply (OldestPath_partial with "OPpli"). done. }

      rewrite -EQli1'li2'. iDestruct (OldestPath_agree with "OPli1' OPli2'") as %EQphplihij.

      (* Derive contradictions by using the two points obtained by two `ShadowedBy`s *)
      have [LTj'i|[EQj'i|LTij']] : j' < i ∨ j' = i ∨ i < j' by lia.
      - apply lookup_lt_Some in Hi as LTi. rewrite lookup_app_l in Hj'; [|lia].
        apply (f_equal ((!!) j')) in EQphplihij as Hj''.
        rewrite lookup_take in Hj''; [|done]. rewrite Hj' in Hj''. symmetry in Hj''.
        rewrite lookup_take_Some in Hj''. destruct Hj'' as [Hj'' LTj'j].

        destruct (decide (i' = length pli)) as [->|NEQi'].
        + rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst li1''. clear Hi'.
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists j'. done. } { done. } done.
        + rewrite lookup_app_1_ne in Hi'; [|done].
          destruct (decide (i' = j')) as [<-|NEQi'j'].
          * rewrite Hi' in Hj''. inversion Hj''. subst li2''. clear Hj''.
            by iDestruct (OmoLt_irrefl with "LT2'") as %?.
          * iDestruct (OldestPath_no_cycle with "OPpli") as %?.
            { exact Hi'. } { exact Hj''. } { done. } { done. } done.
      - subst j'. apply lookup_lt_Some in Hi as LTi.
        rewrite lookup_app_l in Hj'; [|lia].
        rewrite Hi in Hj'. inversion Hj'. subst li2''. clear Hj'.
        rewrite EQli1''li2''.
        iDestruct (OmoLt_trans with "LT2' LT'") as "LT3".

        destruct (decide (i' = length pli)) as [->|NEQi'], (decide (j = length pli)) as [->|NEQj].
        + rewrite !lookup_app_1_eq in Hi',Hj. inversion Hi'. subst li1''. clear Hi'.
          inversion Hj. subst li2'. clear Hj.
          by iDestruct (OmoLt_irrefl with "LT3") as %?.
        + rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst li1''. clear Hi'.
          rewrite lookup_app_1_ne in Hj; [|done].
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists j. done. } { rewrite -EQli1'li2'. done. } done.
        + rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          rewrite lookup_app_1_ne in Hi'; [|done].
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists i'. done. } { rewrite EQli1''li2''. done. } done.
        + rewrite !lookup_app_1_ne in Hi',Hj; [|done..].
          destruct (decide (i' = j)) as [->|NEQi'j].
          * rewrite Hj in Hi'. inversion Hi'. subst li1''. clear Hi'.
            by iDestruct (OmoLt_irrefl with "LT3") as %?.
          * iDestruct (OldestPath_no_cycle with "OPpli") as %?.
            { exact Hi'. } { exact Hj. } { done. } { rewrite EQli1''li2''. done. } done.
      - apply (f_equal ((!!) i)) in EQpliphi'j' as Hi''.
        symmetry in Hi''. rewrite lookup_take in Hi''; [|done].
        rewrite Hi in Hi''. symmetry in Hi''.
        rewrite lookup_take_Some in Hi''. destruct Hi'' as [Hi'' LTii'].

        destruct (decide (j = length pli)) as [->|NEQj].
        + rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists i. done. } { done. } done.
        + rewrite lookup_app_1_ne in Hj; [|done].
          destruct (decide (i = j)) as [<-|NEQij].
          * rewrite Hj in Hi''. inversion Hi''. subst li2'. clear Hi''.
            by iDestruct (OmoLt_irrefl with "LT'") as %?.
          * iDestruct (OldestPath_no_cycle with "OPpli") as %?.
            { exact Hi''. } { exact Hj. } { done. } { done. } done. }

    have [LTgenlihgenplih|[EQgenlihgenplih|LTgenplihgenlih]] : genkhn < genplih ∨ genkhn = genplih ∨ genplih < genkhn by lia.
    - (* genkhn = genplih: done *)
      iPureIntro. by left.
    - (* genkhn = genplih *)
      subst genplih. iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenplih") as %[<- <-]%pair_inj. iClear "IDXgenplih".
      have [LTilihiplih|[EQilihpiplih|LTiplihilih]] : ilih < iplih ∨ ilih = iplih ∨ iplih < ilih by lia.
      + (* ilih < iplih: done *)
        iPureIntro. by right.
      + (* ilih = iplih: we get `lih = plih` in this case *)
        subst iplih. iDestruct (mono_list_idx_agree with "IDXilih IDXiplih") as %EQ.
        have EQ' : lih = plih by destruct lih,plih. subst plih. clear EQ.

        iAssert (∃ pli', OldestPath γr lih.(node) pli' ∗ ⌜ pli' ⊑ pli ⌝)%I with "[]" as (pli') "[#OPpli' %PREpli]".
        { rewrite elem_of_list_lookup in plihIN. destruct plihIN as [lihi Hlihi].
          destruct (decide (lihi = length pli)) as [->|NEQlihi].
          - rewrite lookup_app_1_eq in Hlihi. inversion Hlihi. subst li. clear Hlihi.
            iExists _. iFrame "OPpli". iPureIntro. done.
          - rewrite lookup_app_1_ne in Hlihi; [|done].
            iDestruct (OldestPath_partial with "OPpli") as "OPpli'"; [exact Hlihi|].
            iExists _. iFrame "OPpli'". iPureIntro. apply prefix_take. }
        iDestruct (OldestPath_agree with "OPph OPpli'") as %<-. iClear "OPpli'".

        destruct (decide (j = length pli)) as [->|NEQj].
        * rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          have Hi' : pli !! i = Some li1' by eapply prefix_lookup_Some.
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists i. done. } { done. } done.
        * rewrite lookup_app_1_ne in Hj; [|done].
          have Hi' : pli !! i = Some li1' by eapply prefix_lookup_Some.
          destruct (decide (i = j)) as [<-|NEQij].
          -- rewrite Hj in Hi'. inversion Hi'. subst li2'. clear Hi'.
              by iDestruct (OmoLt_irrefl with "LT'") as %?.
          -- iDestruct (OldestPath_no_cycle with "OPpli") as %?.
              { exact Hj. } { exact Hi'. } { done. } { done. } { done. }
      + (* iplih < ilih: we can get `ShadowedBy γr plih lih` in this case. Contradiction *)
        iAssert (ShadowedBy γr plih lih)%I with "[-]" as "#SB".
        { iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenlih") as %GLhgenlih.
          apply lookup_lt_Some in GLhgenlih as LTgenlih.

          destruct (decide (stlih.1 = false ∧ genkhn ≠ 0)) as [[EQstlih NZgenkhn]|CONDstlihgenkhn].
          - iAssert (⌜ ∃ Vst, GLh !! (genkhn - 1) = Some (γgllih, (true, Vst)) ⌝)%I
              with "[-]" as %[Vst GLhpgenlih].
            { iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenlih|].
              iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
              iEval (rewrite decide_True; [|done]) in "Cond".
              iDestruct "Cond" as (?) "#IDX".
              iDestruct (mono_list_auth_idx_lookup with "GLh● IDX") as %Hlookup.
              iPureIntro. eexists. done. }

            iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhpgenlih|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iDestruct "Cond" as (linksh) "[linksh● BIGGInv]".

            iDestruct (mono_list_auth_idx_lookup with "linksh● IDXilih") as %linkshilih.
            iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [done|].
            iDestruct "H" as (GLh' ?? linksh') "(#GLh◯ & %GLh'genlih & #linksh◯ & %Hlinksh'ilih & #BIG & _)".
            iDestruct (mono_list_idx_own_get with "GLh◯") as "IDXpgenlih"; [done|].
            iDestruct (mono_list_auth_idx_lookup with "GLh● IDXpgenlih") as %Hlookup.
            rewrite GLhpgenlih in Hlookup. inversion Hlookup. subst γgl0 st0. clear Hlookup.
            iClear "GLh◯ IDXgenlih". clear GLh'genlih GLh'.

            have [x Hiplih] : is_Some (linksh' !! iplih).
            { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlinksh'ilih. lia. }
            iDestruct (mono_list_idx_own_get with "linksh◯") as "IDXiplih'"; [exact Hiplih|].
            iDestruct (mono_list_idx_agree with "IDXiplih IDXiplih'") as %<-. iClear "IDXiplih'".

            iDestruct (big_sepL_lookup _ _ iplih with "BIG") as "H"; [by rewrite lookup_take_Some|].
            destruct plih, lih. iFrame "H".
          - iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenlih|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_False; [|done]) in "Cond".
            iDestruct "Cond" as (linksh) "[linksh● BIGGInv]".

            iDestruct (mono_list_auth_idx_lookup with "linksh● IDXilih") as %linkshilih.
            iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [done|].
            iDestruct "H" as (GLh' ?? linksh') "(#GLh◯ & %GLh'genlih & #linksh◯ & %Hlinksh'ilih & #BIG & _)".
            iDestruct (mono_list_idx_own_get with "GLh◯") as "IDXpgenlih"; [done|].
            iDestruct (mono_list_auth_idx_lookup with "GLh● IDXpgenlih") as %Hlookup.
            rewrite GLhgenlih in Hlookup. inversion Hlookup. subst γgl0 st0. clear Hlookup.
            iClear "GLh◯ IDXgenlih". clear GLh'genlih GLh'.

            have [x Hiplih] : is_Some (linksh' !! iplih).
            { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlinksh'ilih. lia. }
            iDestruct (mono_list_idx_own_get with "linksh◯") as "IDXiplih'"; [exact Hiplih|].
            iDestruct (mono_list_idx_agree with "IDXiplih IDXiplih'") as %<-. iClear "IDXiplih'".

            iDestruct (big_sepL_lookup _ _ iplih with "BIG") as "H"; [by rewrite lookup_take_Some|].
            destruct plih, lih. iFrame "H". }

        by iDestruct ("SBcontra" with "SB") as %?.
    - (* genplih < genkhn: we can get `ShadowedBy γr plih lih` similarly. Contradiction *)
      iAssert (ShadowedBy γr plih lih)%I with "[-]" as "#SB".
      { iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenlih") as %GLhgenlih.
        apply lookup_lt_Some in GLhgenlih as LTgenlih.

        destruct (decide (stlih.1 = false ∧ genkhn ≠ 0)) as [[EQstlih NZgenkhn]|CONDstlihgenkhn].
        { (* Impossible case. Derive contradiction *)
          rewrite EQstlih in EQstlihgenkhn. subst genkhn. lia. }

        iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenlih|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
        iEval (rewrite decide_False; [|done]) in "Cond".
        iDestruct "Cond" as (linksh) "[linksh● BIGGInv]".

        iDestruct (mono_list_auth_idx_lookup with "linksh● IDXilih") as %linkshilih.
        iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [done|].
        iDestruct "H" as (GLh' ?? linksh') "(#GLh◯ & %GLh'genlih & #linksh◯ & %Hlinksh'ilih & _ & #BIG)".
        iDestruct (mono_list_idx_own_get with "GLh◯") as "IDXgenlih'"; [done|].
        iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenlih'") as %[<- <-]%pair_inj.

        have [x Hx] : is_Some (GLh' !! genplih).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in GLh'genlih. lia. }
        iDestruct (mono_list_idx_own_get with "GLh◯") as "IDXgenplih'"; [done|].
        iDestruct (mono_list_idx_agree with "IDXgenplih IDXgenplih'") as %<-. iClear "IDXgenplih'".

        iDestruct (big_sepL_lookup _ _ genplih with "BIG") as "H".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        iDestruct "H" as (???) "(%EQ & Hγglplih● & BIG')".
        inversion EQ. subst γgl'0 st'0. clear EQ.
        iDestruct (mono_list_auth_pown_idx_lookup with "Hγglplih● IDXiplih") as %links'iplih.
        iDestruct (big_sepL_lookup with "BIG'") as "SB"; [done|].
        destruct plih,lih. iFrame "SB". }

      by iDestruct ("SBcontra" with "SB") as %?. }

  (* Now, do case analysis: whether `lih` is currently the last message or not *)
  apply lookup_lt_Some in Hlihidx as LTlihidx. rewrite -omo_write_op_length in LTlihidx.
  destruct (decide (lihidx = length omol - 1)) as [->|NEQlihidx].
  - (* `lih` is the last message -> do case analysis on tag *)
    iDestruct "Lastl" as (????) "(#elf✓eVlf & [%LASTelf %eVlfEV] & hn↪γp)".
    rewrite last_lookup' -omo_write_op_length Hlihidx in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
    iDestruct (OmoEinfo_agree with "lih✓eVlih elf✓eVlf") as %<-. iClear "elf✓eVlf".
    rewrite eVlihEV in eVlfEV. inversion eVlfEV. subst oloc tval. clear eVlfEV.
    destruct (decide (tlih = 0%Z)) as [->|NEQtval].
    + (* `lih` is untagged -> `lih` should be the last edge on the GenLink. Contradiction *)
      iDestruct (ghost_map_lookup with "Hγp hn↪γp") as %hnLPN.
      apply lookup_gset_to_gmap_Some in hnLPN as [hnLPN%VALLP _].
      apply elem_of_list_lookup in hnLPN as [idxhn Hidxhn].
      have NZLP : length LP ≠ 0 by destruct LP.

      (* Prove that `hn` is not the last node on the latest path `LP` *)
      iAssert (⌜ is_Some (LP !! (idxhn + 1)%nat) ⌝)%I with "[-]" as %[hnn HSidxhn].
      { apply lookup_lt_Some in Hidxhn as LTidxhn.
        destruct (decide (idxhn = length LP - 1)) as [->|NEQidxhn]; last first.
        { iPureIntro. rewrite lookup_lt_is_Some. lia. }

        iDestruct "HLnode" as (????) "[HMLnode %HLnode]".
        rewrite last_lookup' Hidxhn in HLnode. inversion HLnode. subst Lnode. clear HLnode.
        iDestruct (meta_agree with "HMhn HMLnode") as %EQmeta. inversion EQmeta. lia. }

      (* Access the invariant for latest path `LP` *)
      iDestruct (big_sepL_lookup with "HLP") as "H"; [exact Hidxhn|].
      iDestruct ("H" $! hnn with "[]") as "H"; [done|].
      iDestruct "H" as (??????????) "(%&%& Thn' & _ & elf✓eVlf & %eVlfEV & _ & Hγw●' & %LASTesl & _ & _ &
        HMhn' & _ & %LTkeyvhkeyv' & LLILG)".
      iDestruct (NodeTracked'_agree_2 with "Thn Thn'") as %<-. iClear "Thn'".
      iAssert (⌜ genk = genkhn ∧ keyv0 = keyvh ∧ γw0 = γw ⌝)%I with "[-]" as %(-> & -> & ->); [|iClear "HMhn'"].
      { iDestruct "HMhn'" as (???) "[HMhn' %Hγw]".
        iDestruct (meta_agree with "HMhn HMhn'") as %EQmeta. inversion EQmeta. subst.
        rewrite !list_lookup_fmap H0Glvlhn' in Hγw. inversion Hγw. subst. done. }
      iDestruct (mono_list_auth_own_agree with "Hγw● Hγw●'") as %[_ <-].
      rewrite last_lookup' -omo_write_op_length Hlihidx in LASTesl. inversion LASTesl. subst elf. clear LASTesl.
      iDestruct (OmoEinfo_agree with "lih✓eVlih elf✓eVlf") as %<-. iClear "elf✓eVlf".
      rewrite eVlfEV in eVlihEV. inversion eVlihEV. subst oloclih tval. clear eVlihEV.

      iDestruct (big_sepL_lookup _ _ 0 keyvh with "LLILG") as (GLh') "[LLILG %CONDgenkGLh]".
      { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
        rewrite (_: (0%nat + keyvh = keyvh)%Z); [|lia]. done. }
      rewrite decide_True in CONDgenkGLh; [|lia].
      destruct CONDgenkGLh as [CONDlenGLh CONDlastGLh].

      iDestruct "LLILG" as (??? γglhf sthf linkshf) "(keyvh↪γ' & GNγkh' & GLh●' & %LASTGLh & linkshf● & %LASTlinkshf & _)".
      iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
      iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".
      iDestruct (mono_list_auth_own_agree with "GLh● GLh●'") as %[_ <-].

      (* Prove that `lih` is indeed the last edge on GenLink *)
      iAssert (⌜ ilih = length linkshf - 1 ⌝)%I with "[-]" as %->.
      { destruct (decide (ilih = length linkshf - 1)) as [->|NEQilih]; [done|].
        iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenlih") as %GLhgenlih.

        iAssert (⌜ γglhf = γgllih ⌝)%I with "[-]" as %->.
        { destruct (decide (genkhn = length GLh - 1)) as [->|NEQgenkhnGLh].
          - rewrite -last_lookup' LASTGLh in GLhgenlih. inversion GLhgenlih. done.
          - have EQ : genkhn = length GLh - 2 by lia. subst genkhn.

            have [V LASTGLh'] : ∃ V, last GLh.*2 = Some (false, V) by apply CONDlastGLh; lia.
            rewrite fmap_last LASTGLh in LASTGLh'. inversion LASTGLh'. subst sthf. clear LASTGLh'.

            rewrite last_lookup' in LASTGLh.
            iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact LASTGLh|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_True; [|split; [done|]; lia]) in "Cond".
            iDestruct "Cond" as (?) "#IDX".
            iEval (rewrite (_: length GLh - 1 - 1 = length GLh - 2); [|lia]) in "IDX".
            iDestruct (mono_list_idx_agree with "IDXgenlih IDX") as %[<- _]%pair_inj. done. }

        destruct (decide (stlih.1 = false ∧ genkhn ≠ 0)) as [[EQstlih NZgenkhn]|CONDstlihGLh].
        { (* Derive contradiction *)
          rewrite EQstlih in EQstlihgenkhn. lia. }

        iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenlih|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
        iEval (rewrite decide_False; [|done]) in "Cond".
        iDestruct "Cond" as (?) "[linkshf●' BIGGInv]".
        iDestruct (mono_list_auth_own_agree with "linkshf● linkshf●'") as %[_ <-].

        rewrite last_lookup' in LASTlinkshf.
        iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [exact LASTlinkshf|].
        iDestruct "H" as (GLh' ?? linkshf') "(#GLh'◯ & %HGLh' & #linkshf'◯ & %Hlinkshf' & #BIG & _)".
        iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXGLh'"; [done|].
        iDestruct (mono_list_lb_own_get with "GLh●") as "#GLh◯".
        iDestruct (mono_list_idx_own_get with "GLh◯") as "IDXGLh"; [done|].
        iDestruct (mono_list_idx_agree with "IDXGLh IDXGLh'") as %[<- <-]%pair_inj. iClear "IDXGLh'".

        iDestruct (mono_list_auth_idx_lookup with "linkshf● IDXilih") as %linkshfilih.
        apply lookup_lt_Some in linkshfilih as LTilih.

        have [x linkshf'ilih] : is_Some (linkshf' !! ilih).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlinkshf'. lia. }
        iDestruct (mono_list_idx_own_get with "linkshf'◯") as "IDXilih'"; [done|].
        iDestruct (mono_list_idx_agree with "IDXilih IDXilih'") as %<-. iClear "IDXilih'".

        iDestruct (big_sepL_lookup _ _ ilih with "BIG") as "SB".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        by iDestruct (ShadowedBy_irrefl with "SB") as %?. }

      (* Now we reach at contradiction since `plih` cannot be placed later than `lih` *)
      destruct CMPlihplih as [LTgenplih|[<- LTiplih]].
      * iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih") as %Hgenplih.
        apply lookup_lt_Some in Hgenplih as LTgenplih'.

        have [EQ EQ'] : genkhn = length GLh - 2 ∧ genplih = length GLh - 1 by lia.
        subst genkhn genplih.
        rewrite -last_lookup' LASTGLh in Hgenplih. inversion Hgenplih. subst γglhf sthf. clear Hgenplih.

        exfalso. apply CONDstplihgenplih. split; [|lia].
        have [V LASTGLh'] : ∃ V, last GLh.*2 = Some (false, V) by apply CONDlastGLh; lia.
        rewrite fmap_last LASTGLh in LASTGLh'. inversion LASTGLh'. subst stplih. done.
      * iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenplih") as %[<- <-]%pair_inj.
        iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenlih") as %GLhgenlih.

        iAssert (⌜ γglhf = γgllih ⌝)%I with "[-]" as %->.
        { destruct (decide (genkhn = length GLh - 1)) as [->|NEQgenkhnGLh].
          - rewrite -last_lookup' LASTGLh in GLhgenlih. inversion GLhgenlih. done.
          - have EQ : genkhn = length GLh - 2 by lia. subst genkhn.

            have [V LASTGLh'] : ∃ V, last GLh.*2 = Some (false, V) by apply CONDlastGLh; lia.
            rewrite fmap_last LASTGLh in LASTGLh'. inversion LASTGLh'. subst sthf. clear LASTGLh'.

            rewrite last_lookup' in LASTGLh.
            iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact LASTGLh|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_True; [|split; [done|]; lia]) in "Cond".
            iDestruct "Cond" as (?) "#IDX".
            iEval (rewrite (_: length GLh - 1 - 1 = length GLh - 2); [|lia]) in "IDX".
            iDestruct (mono_list_idx_agree with "IDXgenlih IDX") as %[<- _]%pair_inj. done. }

        iDestruct (mono_list_auth_idx_lookup with "linkshf● IDXiplih") as %Hiplih.
        apply lookup_lt_Some in Hiplih. lia.
    + (* `lih` is tagged -> look at traversals on upper level and derive contradiction *)
      iAssert (OmoHbSingletonS γr γgn γkeyv lih.(node) e lih.(eid))%I with "[-]" as "#HB".
      { iDestruct (big_sepL_elem_of with "BIGHB") as "[_ H]"; [exact plihIN'|].
        iDestruct "InESetkeyvh" as (n1 n2 ? keyvn1 keyvn2 eVplih) "(Tplih & plih✓eVplih & HMn1 & HMn2 & [%eVplihEV %Hcmp])".
        iDestruct "H" as (??????) "(plih✓eVplih' & %eVplihEV' & Tplih' & HMn1' & HMn2' & BIGEInvHB)".
        iDestruct (NodeTracked'_agree_1 with "Tplih Tplih'") as %<-. iClear "Tplih'".
        iDestruct (OmoEinfo_agree with "plih✓eVplih plih✓eVplih'") as %<-. iClear "plih✓eVplih'".
        rewrite eVplihEV in eVplihEV'. inversion eVplihEV'. subst node'' tval0. clear eVplihEV'.
        iAssert (⌜ keyv0 = keyvn1 ∧ keyv' = keyvn2 ⌝)%I with "[]" as %[-> ->]; [|iClear "HMn1' HMn2'"].
        { iDestruct "HMn1" as (????) "HMn1". iDestruct "HMn1'" as (????) "HMn1'".
          iDestruct "HMn2" as (????) "HMn2". iDestruct "HMn2'" as (????) "HMn2'".
          iDestruct (meta_agree with "HMn1 HMn1'") as %EQmeta.
          iDestruct (meta_agree with "HMn2 HMn2'") as %EQmeta'.
          inversion EQmeta. inversion EQmeta'. done. }

        iAssert (GenLinkPrevInv γkgh genplih iplih plih (λ li', OmoHbSingletonS γr γgn γkeyv (node li') e (eid li')))%I
          with "[-]" as "#GInv".
        { iAssert (∃ genplih' iplih' γglph stph,
            GenLinkPrevInv γkgh genplih' iplih' plih (λ li', OmoHbSingletonS γr γgn γkeyv (node li') e (eid li')) ∗
            ⎡ mono_list_idx_own γglph iplih' plih ⎤ ∗
            ⌜ GLh !! genplih' = Some (γglph, stph) ∧ ¬(stph.1 = false ∧ genplih' ≠ 0) ⌝)%I
            with "[-]" as (????) "(#GInv & #IDXiplih' & [%GLhgenplih' %CONDstphgenplih'])".
          { iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyvh - keyvn1)) keyvh with "BIGEInvHB") as "H".
            { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
              simpl. rewrite (_: (Z.to_nat (keyvh - keyvn1) + keyvn1 = keyvh)%Z); [|lia]. done. }

            iDestruct "H" as (??? genplih' iplih') "(keyvh↪γ' & GNγkh' & GInv)".
            iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
            iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".

            iPoseProof "GInv" as (GLh' γglph stph linksph) "(GLh'◯ & %GLh'genplih' & linksph◯ & %Hiplih' & BIG1 & BIG2)".
            apply lookup_lt_Some in GLh'genplih' as LTgenplih'.
            iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXgenplih'"; [exact GLh'genplih'|].
            iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih'") as %GLhgenplih'.
            iDestruct (mono_list_idx_own_get with "linksph◯") as "IDXiplih'"; [exact Hiplih'|].

            destruct (decide (stph.1 = false ∧ genplih' ≠ 0)) as [[EQstph NZgenplih']|CONDstphgenplih']; last first.
            { repeat iExists _. iFrame "GInv IDXiplih'". iPureIntro. done. }

            iAssert (⌜ ∃ Vst, GLh !! (genplih' - 1) = Some (γglph, (true, Vst)) ⌝)%I
              with "[-]" as %[Vst GLhpgenplih'].
            { iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih'|].
              iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
              iEval (rewrite decide_True; [|done]) in "Cond".
              iDestruct "Cond" as (?) "#IDX".
              iDestruct (mono_list_auth_idx_lookup with "GLh● IDX") as %Hlookup.
              iPureIntro. eexists. done. }

            have [x GLh'pgenplih'] : is_Some (GLh' !! (genplih' - 1)).
            { rewrite lookup_lt_is_Some. lia. }
            iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXpgenplih'"; [exact GLh'pgenplih'|].
            iDestruct (mono_list_auth_idx_lookup with "GLh● IDXpgenplih'") as %Hlookup.
            rewrite GLhpgenplih' in Hlookup. inversion Hlookup. subst x. clear Hlookup.

            iExists (genplih' - 1),iplih',γglph,(true, Vst). iSplitL; last first.
            { iFrame "IDXiplih'". iPureIntro. split; [done|]. simpl. unfold not. intros [? _]. done. }

            repeat iExists _. iFrame "GLh'◯ linksph◯ BIG1".
            iSplitR; [done|]. iSplitR; [done|].

            iApply big_sepL_forall. iIntros (k x Hk).
            iDestruct (big_sepL_lookup _ _ k with "BIG2") as "$".
            rewrite lookup_take_Some in Hk. destruct Hk as [Hk LTk].
            rewrite lookup_take_Some. split; [done|]. lia. }

          iAssert (⌜ genplih' = genplih ∧ iplih' = iplih ⌝)%I with "[-]" as %[-> ->].
          { iAssert (GenLinkPrevInv γkgh genplih iplih plih (λ li', ShadowedBy γr li' plih))%I with "[-]" as "#GInv1".
            { iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih") as %GLhgenplih.
              iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih|].
              iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
              iEval (rewrite decide_False; [|done]) in "Cond".
              iDestruct "Cond" as (linksph) "[linksph● BIGGInv]".
              iDestruct (mono_list_auth_idx_lookup with "linksph● IDXiplih") as %linksphiplih.
              iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [exact linksphiplih|].
              destruct plih. iFrame "H". }

            iAssert (GenLinkPrevInv γkgh genplih' iplih' plih (λ li', ShadowedBy γr li' plih))%I with "[-]" as "#GInv2".
            { iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih'|].
              iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
              iEval (rewrite decide_False; [|done]) in "Cond".
              iDestruct "Cond" as (links') "[links'● BIGGInv]".
              iDestruct (mono_list_auth_idx_lookup with "links'● IDXiplih'") as %Hiplih'.
              iDestruct (big_sepL_lookup with "BIGGInv") as "[$ _]". done. }

            iDestruct (GenLinkPrevInv_agree with "GInv1 GInv2") as %[<- <-]. done. }

          iFrame "GInv". }

        iDestruct "GInv" as (GLh' γglh' sth' linksh') "(GLh'◯ & %GLh'genplih & linksh'◯ & %linksh'iplih & BIG1 & BIG2)".
        destruct CMPlihplih as [LTgenlihgenplih|[<- LTilihiplih]].
        + have [x Hx] : is_Some (GLh' !! genkhn).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in GLh'genplih. lia. }
          iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXgenlih'"; [done|].
          iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenlih'") as %<-. iClear "IDXgenlih'".

          iDestruct (big_sepL_lookup _ _ genkhn with "BIG2") as "H".
          { rewrite lookup_take_Some. split; [done|]. lia. }
          iDestruct "H" as (?? linksh'') "(%EQ & linksh''● & BIG3)".
          inversion EQ. subst γgl'0 st'0. clear EQ.
          iDestruct (mono_list_auth_pown_idx_lookup with "linksh''● IDXilih") as %Hplih.
          iDestruct (big_sepL_lookup with "BIG3") as "H"; [exact Hplih|]. simpl. iFrame "H".
        + iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXgenlih'"; [done|].
          iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenlih'") as %[<- <-]%pair_inj. iClear "IDXgenlih'".
          iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenplih") as %[<- <-]%pair_inj. iClear "IDXgenplih".
          have [x Hx] : is_Some (linksh' !! ilih).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in linksh'iplih. lia. }
          iDestruct (mono_list_idx_own_get with "linksh'◯") as "IDXilih'"; [done|].
          iDestruct (mono_list_idx_agree with "IDXilih IDXilih'") as %<-. iClear "IDXilih'".

          iDestruct (big_sepL_lookup _ _ ilih with "BIG1") as "H".
          { rewrite lookup_take_Some. split; [done|]. lia. }
          iFrame "H". }

      (* `ObserveAlive` guarantees we've read an untagged link from `hn` at some level `lvl'` *)
      iDestruct "Alive" as (???????) "((%CASElvl' & %Hγl' & %Hγw' & %EV) & HMhn' & M⊢M' & UBe' & e'✓eV' & IDXe')".
      iAssert (⌜ Glvl' = Glvlhn ⌝)%I with "[]" as %->; [|iClear "HMhn'"].
      { iDestruct "HMhn'" as (????) "HMhn'". iDestruct (meta_agree with "HMhn HMhn'") as %EQmeta.
        inversion EQmeta. done. }

      iDestruct "HB" as "[HBlih (%&%&%& lih✓eV & %EV' & CASE)]".
      iDestruct (OmoEinfo_agree with "lih✓eVlih lih✓eV") as %<-. iClear "lih✓eV".
      rewrite eVlihEV in EV'. inversion EV'. subst oloc tval. clear EV'.
      rewrite (@decide_False _ (tlih = 0%Z)); [|lia].
      iDestruct "CASE" as (??????) "(T & HM & BIGHB')".
      iDestruct (NodeTracked'_agree_1 with "Thn T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMhn HM") as %EQmeta. inversion EQmeta.
      subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

      (* Prove that we've already observed tagged link from `hn` at the level `lvl'` *)
      iAssert (∃ elf oloc eVlf tvalf, OmoEinfo γl' elf eVlf ∗ OmoHbSingleton γkeyv γl' e elf ∗
          (∃ idx, ⎡mono_list_idx_own γw' idx elf⎤) ∗
        ⌜ (loc_event_msg eVlf.(type)).1 = #(oloc &ₜ tvalf) ∧ tvalf ≠ 0%Z ⌝)%I with "[-]"
          as (elf oloc eVlf tvalf) "(#elf✓eVlf & #e⊒elf & #IDXelf & [%eVlfEV %NZtvalf])".
      { destruct (decide (lvl' = 0)) as [->|NEQlvl'].
        - rewrite !list_lookup_fmap !H0Glvlhn' in Hγl',Hγw'.
          inversion Hγl'. subst γl'. inversion Hγw'. subst γw'. clear Hγl' Hγw'.
          repeat iExists _. iFrame "lih✓eVlih HBlih". rewrite eVlihEV. iSplit.
          + iDestruct (mono_list_lb_own_get with "Hγw●") as "#Hγw◯".
            iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDXlih"; [exact Hlihidx|].
            iExists _. iFrame "IDXlih".
          + iPureIntro. split; [done|]. lia.
        - have [[[γl'' γls'] γw''] HGlvlhnlvl'] : is_Some (Glvlhn !! lvl').
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hγw'. rewrite fmap_length in Hγw'. done. }
          rewrite !list_lookup_fmap !HGlvlhnlvl' in Hγw',Hγl'.
          inversion Hγw'. inversion Hγl'. subst γw'' γl''. clear Hγw' Hγl'.

          iDestruct (big_sepL_lookup _ _ (lvl' - 1) with "BIGHB'") as "H".
          { rewrite lookup_drop (_: 1 + (lvl' - 1) = lvl'); [|lia]. done. }
          iDestruct "H" as (????) "(Hγw'◯ & %LASTesl & elf✓eVlf & %eVlfEV & e⊒elf)". simpl.
          rewrite last_lookup' in LASTesl.
          iDestruct (mono_list_idx_own_get with "Hγw'◯") as "IDXelf"; [exact LASTesl|].
          repeat iExists _. iFrame "elf✓eVlf e⊒elf". iSplit. { iExists _. iFrame "IDXelf". }
          iPureIntro. rewrite eVlfEV. split; [done|]. lia. }

      iDestruct "hn↪γp" as %NEQhnl.
      iDestruct ("BIGGlvlhn" with "[Ml● omol↦ Hγw●]") as "BIGGlvlhn".
      { repeat iExists _. iFrame "Ml● omol↦ Hγw●". rewrite decide_True; [|lia]. iFrame "Linkl".
        repeat iExists _. iFrame "lih✓eVlih".
        rewrite last_lookup' -omo_write_op_length Hlihidx eVlihEV. iSplit; [done|].
        rewrite decide_False; [|lia]. done. }

      have [[[γl'' γls'] γw''] HGlvlhnlvl'] : is_Some (Glvlhn !! lvl').
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hγw'. rewrite fmap_length in Hγw'. done. }
      rewrite !list_lookup_fmap !HGlvlhnlvl' in Hγw',Hγl'.
      inversion Hγw'. inversion Hγl'. subst γw'' γl''. clear Hγw' Hγl'.

      iDestruct (big_sepL_lookup with "BIGGlvlhn") as "H"; [exact HGlvlhnlvl'|].
      iDestruct "H" as (El' omol' mol' Vb') "(Ml'● & omol'↦ & Hγw'● & #Linkl' & Hlvl')". simpl.

      (* Obtain the fact that `elf` is indeed the last message, as it is logically deleted *)
      iDestruct "IDXelf" as (elfidx) "IDXelf".
      iDestruct (mono_list_auth_idx_lookup with "Hγw'● IDXelf") as %Helfidx.
      iDestruct (logical_deletion_last_message with "Ml'● Linkl' elf✓eVlf") as %LASTelf.
      { rewrite elem_of_list_lookup. by eexists. } { rewrite eVlfEV. done. } { done. }

      (* Obtain the fact that `e'` has stritly smaller generation than `elf` *)
      iDestruct "IDXe'" as (e'idx) "IDXe'".
      iDestruct (mono_list_auth_idx_lookup with "Hγw'● IDXe'") as %He'idx.
      apply lookup_lt_Some in He'idx as LTe'idx. rewrite -omo_write_op_length in LTe'idx.
      destruct (decide (e'idx = length omol' - 1)) as [->|NEQe'idx].
      { rewrite last_lookup' -omo_write_op_length He'idx in LASTelf. inversion LASTelf. subst e'. clear LASTelf.
        iDestruct (OmoEinfo_agree with "elf✓eVlf e'✓eV'") as %<-. iClear "e'✓eV'".
        destruct EV as [? EV]. rewrite eVlfEV in EV. inversion EV. subst tvalf. lia. }

      iDestruct (OmoLt_get _ _ _ _ _ _ (wr_event e'idx) (wr_event (length omol' - 1)) with "Ml'●") as "#e'<elf".
      { rewrite lookup_omo_wr_event. done. }
      { rewrite lookup_omo_wr_event omo_write_op_length -last_lookup'. done. } { simpl. lia. }

      iDestruct "e⊒elf" as (e'') "[elf=e'' e⊒e'']".
      iDestruct (OmoHb_HbIncluded with "e⊒e'' M⊢M'") as %e''IN; [done|].
      iDestruct (big_sepS_elem_of with "UBe'") as "e''≤e'"; [exact e''IN|].
      iDestruct (OmoEq_Le_trans with "elf=e'' e''≤e'") as "elf≤e'".
      by iDestruct (OmoLe_Lt_contra with "elf≤e' e'<elf") as %?.
  - (** `lih` is not the last message -> derive contradiction by showing that
        the current thread has already observed the next message of `lih` *)
    have [nlih Hnlih] : is_Some (omo_write_op omol !! (S lihidx)).
    { rewrite lookup_lt_is_Some -omo_write_op_length. lia. }

    iAssert (LinkTrackedByOMO γkn lih.(node) nlih keyvh genkhn stlih)%I with "[-]" as "#LTBOnlih".
    { iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Hnlih|]. simpl.
      iDestruct "H" as (???????) "(_ & _ & PREV & _ & _ & _ & _ & _ & _ & _ & _ & (%& LTBO & _) & _)".
      iDestruct (LinkTrackedByOMO_agree with "LTBOlih LTBO") as %<-. iFrame "LTBO". }

    iDestruct "LTBOnlih" as (??? γglnlih linksnlih inlih) "(keyvh↪γ' & GNγkh' & IDXngenlih & linksnlih◯ & %Hinlih)".
    iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
    iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".
    iDestruct (mono_list_idx_own_get with "linksnlih◯") as "IDXinlih"; [done|].
    iClear "linksnlih◯". clear Hinlih linksnlih.
    iDestruct (mono_list_idx_agree with "IDXgenlih IDXngenlih") as %[<- _]%pair_inj. iClear "IDXngenlih".

    (* Prove that `plih` cannot be placed between `lih` and `nlih` in the GenLink *)
    iAssert (⌜ genkhn < genplih ∨ (genkhn = genplih ∧ inlih ≤ iplih) ⌝)%I with "[-]" as %CMPnlihplih.
    { (* Prove that we can either (1) get the desired result, or (2) get wrong ShadowedBy relation. *)
      (* ShadowedBy case will be shown to be invalid case *)
      iAssert (⌜ genkhn < genplih ∨ (genkhn = genplih ∧ inlih ≤ iplih) ⌝
      ∨ ShadowedBy γr plih (Link lih.(node) nlih))%I with "[-]" as "#CASE".
      { destruct CMPlihplih as [LTgenlihgenplih|[<- LTilihiplih]].
        - (* genkhn < genplih: done *)
          iLeft. iPureIntro. by left.
        - (* genkhn = genplih *)
          have [LEinlihiplih|LTiplihinlih] : inlih ≤ iplih ∨ iplih < inlih by lia.
          + (* genkhn = genplih ∧ inlih ≤ iplih: done *)
            iLeft. iPureIntro. by right.
          + (* genkhn = genplih ∧ inlih > iplih: we can derive `ShadowedBy γr plih (Link lih.(node) nlih))` *)
            iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenplih") as %[<- <-]%pair_inj. iClear "IDXgenlih".
            iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih") as %GLhgenplih.
            iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_False; [|done]) in "Cond".
            iDestruct "Cond" as (linksh) "[linksh● BIGGInv]".
            iDestruct (mono_list_auth_idx_lookup with "linksh● IDXinlih") as %linkshinlih.
            iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [exact linkshinlih|].

            iDestruct "H" as (GLh' ?? linksh') "(#GLh'◯ & %GLh'genplih & #linksh'◯ & %linksh'inlih & #BIG & _)".
            iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXgenplih'"; [done|].
            iDestruct (mono_list_idx_agree with "IDXgenplih IDXgenplih'") as %[<- <-]%pair_inj. iClear "IDXgenplih'".

            have [x Hx] : is_Some (linksh' !! iplih).
            { rewrite lookup_lt_is_Some. apply lookup_lt_Some in linksh'inlih. lia. }
            iDestruct (mono_list_idx_own_get with "linksh'◯") as "IDXiplih'"; [done|].
            iDestruct (mono_list_idx_agree with "IDXiplih IDXiplih'") as %<-. iClear "IDXiplih'".
            iDestruct (big_sepL_lookup _ _ iplih with "BIG") as "SB".
            { rewrite lookup_take_Some. split; [done|]. lia. }

            iRight. destruct plih. iFrame "SB". }

      iDestruct "CASE" as "[H|SB]". { iFrame "H". }
      (* Now derive contradiction for the wrong case of having ShadowedBy relation *)
      (* FIXME: duplicated reasoning as before *)
      iDestruct "SB" as (?) "[OPph' #LT2]".
      iDestruct (OldestPath_agree with "OPph OPph'") as %<-. iClear "OPph'".

      rewrite elem_of_list_lookup in plihIN. destruct plihIN as [idxpli Hidxpli].
      iAssert (PathConsistency γr (take idxpli pli ++ [plih]))%I with "[]" as "#PATH✓'".
      { destruct (decide (idxpli = length pli)) as [->|NEQidxpli].
        - rewrite lookup_app_1_eq in Hidxpli. inversion Hidxpli. subst plih. clear Hidxpli.
          rewrite take_ge; [|lia].
          by iApply (PathConsistency_get_from_OldestPath with "OPpli").
        - rewrite lookup_app_1_ne in Hidxpli; [|done].
          iDestruct (PathConsistency_get_from_OldestPath' with "OPpli") as "PATH✓'"; [by destruct pli|].
          iApply (PathConsistency_mono with "PATH✓'").
          + rewrite -take_S_r; [|done]. by apply prefix_take.
          + unfold not. intros H. apply (f_equal length) in H. rewrite app_length /= in H. lia. }
      iDestruct ("LT2" with "[] PATH✓'") as "H"; [by rewrite last_snoc|].
      iDestruct "H" as (i' j' li1'' li2'') "[(%Hi' & %Hj' & %EQli1''li2'') LT2']".

      rewrite (_: take idxpli pli ++ [plih] = take (S idxpli) (pli ++ [li])) in Hi'; last first.
      { erewrite take_S_r; [|done].
        apply lookup_lt_Some in Hidxpli. rewrite app_length /= in Hidxpli.
        rewrite take_app_le; [done|lia]. }
      rewrite lookup_take_Some in Hi'. destruct Hi' as [Hi' LTi'].

      iAssert (OldestPath γr li1''.(node) (take i' pli))%I with "[]" as "OPli1''".
      { destruct (decide (i' = length pli)) as [->|NEQi'].
        - rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst li1''. clear Hi'.
          rewrite (take_ge pli (length pli)); [|lia]. iFrame "OPpli".
        - rewrite lookup_app_1_ne in Hi'; [|done].
          iApply (OldestPath_partial with "OPpli"). done. }

      iAssert (OldestPath γr li2''.(node) (take j' ph))%I with "[]" as "OPli2''".
      { destruct (decide (j' = length ph)) as [->|NEQj'].
        - rewrite lookup_app_1_eq in Hj'. inversion Hj'. subst li2''. clear Hj'.
          rewrite (take_ge ph (length ph)); [|lia]. iFrame "OPph".
        - rewrite lookup_app_1_ne in Hj'; [|done].
          iApply (OldestPath_partial with "OPph"). done. }

      rewrite -EQli1''li2''. iDestruct (OldestPath_agree with "OPli1'' OPli2''") as %EQpliphi'j'.

      iAssert (OldestPath γr li1'.(node) (take i ph))%I with "[]" as "OPli1'".
      { iApply (OldestPath_partial with "OPph"). done. }

      iAssert (OldestPath γr li2'.(node) (take j pli))%I with "[]" as "OPli2'".
      { destruct (decide (j = length pli)) as [->|NEQj'].
        - rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          rewrite (take_ge pli (length pli)); [|lia]. iFrame "OPpli".
        - rewrite lookup_app_1_ne in Hj; [|done].
          iApply (OldestPath_partial with "OPpli"). done. }

      rewrite -EQli1'li2'. iDestruct (OldestPath_agree with "OPli1' OPli2'") as %EQphplihij.

      have [LTj'i|[EQj'i|LTij']] : j' < i ∨ j' = i ∨ i < j' by lia.
      - apply lookup_lt_Some in Hi as LTi. rewrite lookup_app_l in Hj'; [|lia].
        apply (f_equal ((!!) j')) in EQphplihij as Hj''.
        rewrite lookup_take in Hj''; [|done]. rewrite Hj' in Hj''. symmetry in Hj''.
        rewrite lookup_take_Some in Hj''. destruct Hj'' as [Hj'' LTj'j].

        destruct (decide (i' = length pli)) as [->|NEQi'].
        + rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst li1''. clear Hi'.
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists j'. done. } { done. } done.
        + rewrite lookup_app_1_ne in Hi'; [|done].
          destruct (decide (i' = j')) as [<-|NEQi'j'].
          * rewrite Hi' in Hj''. inversion Hj''. subst li2''. clear Hj''.
            by iDestruct (OmoLt_irrefl with "LT2'") as %?.
          * iDestruct (OldestPath_no_cycle with "OPpli") as %?.
            { exact Hi'. } { exact Hj''. } { done. } { done. } done.
      - subst j'. apply lookup_lt_Some in Hi as LTi.
        rewrite lookup_app_l in Hj'; [|lia].
        rewrite Hi in Hj'. inversion Hj'. subst li2''. clear Hj'.
        rewrite EQli1''li2''.
        iDestruct (OmoLt_trans with "LT2' LT'") as "LT3".

        destruct (decide (i' = length pli)) as [->|NEQi'], (decide (j = length pli)) as [->|NEQj].
        + rewrite !lookup_app_1_eq in Hi',Hj. inversion Hi'. subst li1''. clear Hi'.
          inversion Hj. subst li2'. clear Hj.
          by iDestruct (OmoLt_irrefl with "LT3") as %?.
        + rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst li1''. clear Hi'.
          rewrite lookup_app_1_ne in Hj; [|done].
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists j. done. } { rewrite -EQli1'li2'. done. } done.
        + rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          rewrite lookup_app_1_ne in Hi'; [|done].
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists i'. done. } { rewrite EQli1''li2''. done. } done.
        + rewrite !lookup_app_1_ne in Hi',Hj; [|done..].
          destruct (decide (i' = j)) as [->|NEQi'j].
          * rewrite Hj in Hi'. inversion Hi'. subst li1''. clear Hi'.
            by iDestruct (OmoLt_irrefl with "LT3") as %?.
          * iDestruct (OldestPath_no_cycle with "OPpli") as %?.
            { exact Hi'. } { exact Hj. } { done. } { rewrite EQli1''li2''. done. } done.
      - apply (f_equal ((!!) i)) in EQpliphi'j' as Hi''.
        symmetry in Hi''. rewrite lookup_take in Hi''; [|done].
        rewrite Hi in Hi''. symmetry in Hi''.
        rewrite lookup_take_Some in Hi''. destruct Hi'' as [Hi'' LTii'].

        destruct (decide (j = length pli)) as [->|NEQj].
        + rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2'. clear Hj.
          iDestruct (OldestPath_no_cycle' with "OPpli") as %?.
          { rewrite elem_of_list_lookup. exists i. done. } { done. } done.
        + rewrite lookup_app_1_ne in Hj; [|done].
          destruct (decide (i = j)) as [<-|NEQij].
          * rewrite Hj in Hi''. inversion Hi''. subst li2'. clear Hi''.
            by iDestruct (OmoLt_irrefl with "LT'") as %?.
          * iDestruct (OldestPath_no_cycle with "OPpli") as %?.
            { exact Hi''. } { exact Hj. } { done. } { done. } done. }

    (* Obtain the fact that the thread has already observed the next message `nlih` *)
    iAssert (OmoHbSingletonS γr γgn γkeyv lih.(node) e nlih)%I with "[-]" as "#e⊒nlih".
    { iDestruct (big_sepL_elem_of with "BIGHB") as "[e⊒plih EInvHb]"; [exact plihIN'|].
      iDestruct "InESetkeyvh" as (n1 n2 ? keyvn1 keyvn2 eVplih) "(Tplih & plih✓eVplih & HMn1 & HMn2 & [%eVplihEV %Hcmp])".
      iDestruct "EInvHb" as (??????) "(plih✓eVplih' & %eVplihEV' & Tplih' & HMn1' & HMn2' & BIGEInv)".
      iDestruct (NodeTracked'_agree_1 with "Tplih Tplih'") as %<-. iClear "Tplih'".
      iDestruct (OmoEinfo_agree with "plih✓eVplih plih✓eVplih'") as %<-. iClear "plih✓eVplih'".
      rewrite eVplihEV in eVplihEV'. inversion eVplihEV'. subst node'' tval0. clear eVplihEV'.
      iAssert (⌜ keyv0 = keyvn1 ∧ keyv' = keyvn2 ⌝)%I with "[]" as %[-> ->]; [|iClear "HMn1' HMn2'"].
      { iDestruct "HMn1" as (????) "HMn1". iDestruct "HMn1'" as (????) "HMn1'".
        iDestruct "HMn2" as (????) "HMn2". iDestruct "HMn2'" as (????) "HMn2'".
        iDestruct (meta_agree with "HMn1 HMn1'") as %EQmeta.
        iDestruct (meta_agree with "HMn2 HMn2'") as %EQmeta'.
        inversion EQmeta. inversion EQmeta'. done. }

      iAssert (GenLinkPrevInv γkgh genplih iplih plih (λ li', OmoHbSingletonS γr γgn γkeyv (node li') e (eid li')))%I
        with "[-]" as "#GInv".
      { iAssert (∃ genplih' iplih' γglph stph,
          GenLinkPrevInv γkgh genplih' iplih' plih (λ li', OmoHbSingletonS γr γgn γkeyv (node li') e (eid li')) ∗
          ⎡ mono_list_idx_own γglph iplih' plih ⎤ ∗
          ⌜ GLh !! genplih' = Some (γglph, stph) ∧ ¬(stph.1 = false ∧ genplih' ≠ 0) ⌝)%I
          with "[-]" as (????) "(#GInv & #IDXiplih' & [%GLhgenplih' %CONDstphgenplih'])".
        { iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyvh - keyvn1)) keyvh with "BIGEInv") as "EInv".
          { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
            rewrite (_: (Z.to_nat (keyvh - keyvn1) + keyvn1 = keyvh)%Z); [|lia]. done. }

          iDestruct "EInv" as (??? genplih' iplih') "(keyvh↪γ' & GNγkh' & GInv)".
          iDestruct (ghost_map_elem_agree with "keyvh↪γ keyvh↪γ'") as %[<- <-]%pair_inj. iClear "keyvh↪γ'".
          iDestruct (OmoGname_agree with "GNγkh GNγkh'") as %<-. iClear "GNγkh'".

          iPoseProof "GInv" as (GLh' γglph stph linksph) "(GLh'◯ & %GLh'genplih' & linksph◯ & %Hiplih' & BIG1 & BIG2)".
          apply lookup_lt_Some in GLh'genplih' as LTgenplih'.
          iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXgenplih'"; [exact GLh'genplih'|].
          iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih'") as %GLhgenplih'.
          iDestruct (mono_list_idx_own_get with "linksph◯") as "IDXiplih'"; [exact Hiplih'|].

          destruct (decide (stph.1 = false ∧ genplih' ≠ 0)) as [[EQstph NZgenplih']|CONDstphgenplih']; last first.
          { repeat iExists _. iFrame "GInv IDXiplih'". iPureIntro. done. }

          iAssert (⌜ ∃ Vst, GLh !! (genplih' - 1) = Some (γglph, (true, Vst)) ⌝)%I
            with "[-]" as %[Vst GLhpgenplih'].
          { iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih'|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_True; [|done]) in "Cond".
            iDestruct "Cond" as (?) "#IDX".
            iDestruct (mono_list_auth_idx_lookup with "GLh● IDX") as %Hlookup.
            iPureIntro. eexists. done. }

          have [x GLh'pgenplih'] : is_Some (GLh' !! (genplih' - 1)).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXpgenplih'"; [exact GLh'pgenplih'|].
          iDestruct (mono_list_auth_idx_lookup with "GLh● IDXpgenplih'") as %Hlookup.
          rewrite GLhpgenplih' in Hlookup. inversion Hlookup. subst x. clear Hlookup.

          iExists (genplih' - 1),iplih',γglph,(true, Vst). iSplitL; last first.
          { iFrame "IDXiplih'". iPureIntro. split; [done|]. simpl. unfold not. intros [? _]. done. }

          repeat iExists _. iFrame "GLh'◯ linksph◯ BIG1".
          iSplitR; [done|]. iSplitR; [done|].

          iApply big_sepL_forall. iIntros (k x Hk).
          iDestruct (big_sepL_lookup _ _ k with "BIG2") as "$".
          rewrite lookup_take_Some in Hk. destruct Hk as [Hk LTk].
          rewrite lookup_take_Some. split; [done|]. lia. }

        iAssert (⌜ genplih' = genplih ∧ iplih' = iplih ⌝)%I with "[-]" as %[-> ->].
        { iAssert (GenLinkPrevInv γkgh genplih iplih plih (λ li', ShadowedBy γr li' plih))%I with "[-]" as "#GInv1".
          { iDestruct (mono_list_auth_idx_lookup with "GLh● IDXgenplih") as %GLhgenplih.
            iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_False; [|done]) in "Cond".
            iDestruct "Cond" as (linksph) "[linksph● BIGGInv]".
            iDestruct (mono_list_auth_idx_lookup with "linksph● IDXiplih") as %linksphiplih.
            iDestruct (big_sepL_lookup with "BIGGInv") as "[H _]"; [exact linksphiplih|].
            destruct plih. iFrame "H". }

          iAssert (GenLinkPrevInv γkgh genplih' iplih' plih (λ li', ShadowedBy γr li' plih))%I with "[-]" as "#GInv2".
          { iDestruct (big_sepL_lookup with "GLSBh") as "H"; [exact GLhgenplih'|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_False; [|done]) in "Cond".
            iDestruct "Cond" as (links') "[links'● BIGGInv]".
            iDestruct (mono_list_auth_idx_lookup with "links'● IDXiplih'") as %Hiplih'.
            iDestruct (big_sepL_lookup with "BIGGInv") as "[$ _]". done. }

          iDestruct (GenLinkPrevInv_agree with "GInv1 GInv2") as %[<- <-]. done. }

        iFrame "GInv". }

      iDestruct "GInv" as (GLh' γglh' sth' linksh') "(GLh'◯ & %GLh'genplih & linksh'◯ & %linksh'iplih & BIG1 & BIG2)".
      destruct CMPnlihplih as [LTngenlihgenplih|[-> LEinlihiplih]];
      last destruct (decide (inlih = iplih)) as [->|NEQinlihiplih].
      - (* Case1: genkhn < genplih *)
        have [x Hx] : is_Some (GLh' !! genkhn).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in GLh'genplih. lia. }
        iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXngenlih'"; [done|].
        iDestruct (mono_list_idx_agree with "IDXgenlih IDXngenlih'") as %<-. iClear "IDXngenlih'".

        iDestruct (big_sepL_lookup _ _ genkhn with "BIG2") as "H".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        iDestruct "H" as (???) "(%EQ & links'● & BIG3)".
        inversion EQ. subst γgl'0 st'0. clear EQ.

        iDestruct (mono_list_auth_pown_idx_lookup with "links'● IDXinlih") as %links'inlih.
        iDestruct (big_sepL_lookup with "BIG3") as "HB"; [exact links'inlih|].
        iFrame "HB".
      - (* Case2: genkhn = genplih ∧ inlih = iplih *)
        iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenplih") as %[-> ->]%pair_inj.
        iDestruct (mono_list_idx_agree with "IDXinlih IDXiplih") as %EQ.
        inversion EQ. iFrame "e⊒plih".
      - (* Case3: genkhn = genplih ∧ inlih < iplih *)
        iDestruct (mono_list_idx_own_get with "GLh'◯") as "IDXngenlih'"; [done|].
        iDestruct (mono_list_idx_agree with "IDXgenlih IDXngenlih'") as %[<- <-]%pair_inj. iClear "IDXngenlih'".
        iDestruct (mono_list_idx_agree with "IDXgenlih IDXgenplih") as %[-> ->]%pair_inj. iClear "IDXgenlih".
        have [x Hx] : is_Some (linksh' !! inlih).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in linksh'iplih. lia. }
        iDestruct (mono_list_idx_own_get with "linksh'◯") as "IDXinlih'"; [done|].
        iDestruct (mono_list_idx_agree with "IDXinlih IDXinlih'") as %<-. iClear "IDXinlih'".

        iDestruct (big_sepL_lookup _ _ inlih with "BIG1") as "HB".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        iFrame "HB". }

    (* Using the observation, derive contradiction *)
    iDestruct (big_sepL_lookup _ _ 0 with "BIGUB") as (M') "[M⊢M' UBlih]"; [done|].
    iDestruct "e⊒nlih" as "[(%e'' & nlih=e'' & e⊒e'') _]".
    iDestruct (OmoHb_HbIncluded with "e⊒e'' M⊢M'") as %e''IN; [done|].
    iDestruct (big_sepS_elem_of with "UBlih") as "e''≤lih"; [exact e''IN|].
    iDestruct (OmoEq_Le_trans with "nlih=e'' e''≤lih") as "nlih≤lih".

    iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (S lihidx)) (wr_event lihidx) with "Ml● nlih≤lih") as %LE.
    { rewrite lookup_omo_wr_event. done. } { rewrite lookup_omo_wr_event. done. }
    simpl in LE. lia.
Qed.

Lemma get_traversal_postcondition (V1 Vlc V Vkc Vkp : view) γkn γr γp γgn (lb ub : Z) ML γkeyv (l : loc) pn
    pvl p γh cn keyvc (genkp genkc : nat) (Glvlp Glvlc : list (gname * gname * gname)) (nxtp nxtc : loc)
    keyvp ec eVc Mc γlp γlsp γwp γlc γlsc γwc keyv oloc M γg γskeyv N :
  Glvlp !! 0 = Some (γlp, γlsp, γwp) →
  Glvlc !! 0 = Some (γlc, γlsc, γwc) →
  (keyvp < keyv)%Z →
  (keyv ≤ keyvc)%Z →
  (lb < keyv)%Z →
  (keyv < ub)%Z →
  V1 ⊔ Vlc ⊑ V →
  Vkc ⊑ V →
  Vkp ⊑ V →
  loc_event_msg eVc.(type) = (#(oloc &ₜ 0%Z), Vlc) →

  (* Loop invariants *)
  FindLoopInv2Bottom p (length p - 1) γr γgn γh γkeyv pvl keyv ML V1 pn cn M keyvc -∗

  (* Persistent resources related to traversal *)
  meta pn nroot (genkp, keyvp, Vkp, Glvlp, nxtp) -∗
  NodeTracked' γr γgn γlp pn -∗
  meta cn nroot (genkc, keyvc, Vkc, Glvlc, nxtc) -∗
  NodeTracked' γr γgn γlc cn -∗
  OmoEview γkeyv M -∗

  (* Information of tag check of next node of `cn` *)
  OmoEinfo γlc ec eVc -∗
  HbIncluded γkeyv γlc M Mc Persist -∗
  OmoUB γlc Mc ec -∗
  (∃ gen, ⎡ mono_list_idx_own γwc gen ec ⎤) -∗

  (* Persistent resources in the queue invariant *)
  ⎡ own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML)) ⎤ -∗
  InternInv N γg l -∗
  ⎡ keyv ↪[γkn]□ (γkeyv, γskeyv) ⎤ -∗
  InitNode γr γh -∗
  NodeTracked' γr γgn γh l -∗
  (∃ (Vk : view) (Glvl : list (gname * gname * gname)) (nxt : loc), meta l nroot (0, lb, Vk, Glvl, nxt))

  ={⊤}=∗

  (if decide (keyvc = keyv)
  then
    CheckedMark γr γgn γkeyv M γlc (bool_decide (keyvc = keyv)) keyv ={⊤}=∗
    ∃ omo, OmoSnapOmo γkeyv γskeyv omo ∗
      ⌜ OmoUBgen omo M genkc ∧ genkc < length omo ⌝
  else emp) ∗

  ∃ γkg γgl GL links li lidx op Vk gen,
    OmoGname γkeyv γkg ∗
    ⎡ mono_list_lb_own γkg GL ⎤ ∗
    ⎡ mono_list_lb_own γgl links ⎤ ∗
    OldestPath γr li.(node) op ∗ InEdgeSet γr γgn li keyv ∗
    @{V} ([∗ list] li' ∈ (li :: op),
      OmoSeenEventS γr γgn li'.(node) li'.(eid) ∗ EdgeSetInv γr γgn li' (EdgeSetInvSeen γkn γr γgn li')) ∗

    ⌜ Vk ⊑ V
    ∧ GL !! gen = Some (γgl, (bool_decide (keyvc = keyv), Vk))
    ∧ links !! lidx = Some li
    ∧ if decide (keyvc = keyv) then gen = genkc else True ⌝.
Proof.
  intros HGlvlp0 HGlvlc0 LTkeyvpkeyv LEkeyvkeyvc LTlbkeyv LTkeyvub LeV1VlcV LeVkcV LeVkpV eVcEV.
  iIntros "#LInv2 #HMpn #Tpn #HMcn #Tcn #⊒M #ec✓eVc #M⊢Mc #UBec #WRec #Hγg #SInv #keyv↪γ #Iγh #Tγh #HMl".

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 ML1 kN1) "(%nodes1 & %LP1 & %LPN1 & %NG1 & Hγg' & Hγr1 & Hγkn1 & Hγp1 & Hγgn1 &
    HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1 ML1. clear EQgname. iClear "Hγg'".

  (* Access per-key omo invariant *)
  have keyvkN1 : keyv ∈ dom kN1 by apply VALdom1; lia.
  rewrite elem_of_dom in keyvkN1. destruct keyvkN1 as [x HkN1keyv].

  iDestruct (big_sepM_delete with "HkN1") as "[H HkN1]"; [exact HkN1keyv|].
  iDestruct "H" as (????? GL) "([-> %EQlenGL] & #GNγkeyv & keyv↪γ' & Mkeyv● & GL● & GLSB & #HBL)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".

  (* Lookup loop invariants *)
  iDestruct "LInv2" as (??????????) "((%Hlih & %EQLenPLz & %Hlip & %Hlif & %Hzp & %Hzf & %LTzfkeyv & %LTzfkeyvc & %eVlfEV) &
    Tpn' & lif✓eVlf & OPph & PATH✓ & lif↦ₗcn & Thn & Alive & CASEML & BIG1 & BIG2 & BIG3 & %INCR & BIG4 & CON & BIG5)".
  rewrite -last_lookup' Hlif in Hlip. inversion Hlip. subst lip. clear Hlip.
  rewrite EQLenPLz -last_lookup' Hzf in Hzp. inversion Hzp. subst zp. clear Hzp.

  iAssert (⌜ keyvp = zf ⌝)%I with "[-]" as %->.
  { rewrite !last_lookup' in Hlif Hzf. rewrite -EQLenPLz in Hzf.
    iDestruct (big_sepL2_lookup with "BIG4") as "H"; [done..|].
    iDestruct "H" as (?) "[T (%&%&%&%& HM)]".
    iDestruct (NodeTracked'_agree_1 with "Tpn' T") as %<-.
    iDestruct (meta_agree with "HMpn HM") as %EQ.
    inversion EQ. done. }

  have [zh Hzh] : is_Some (Lz !! 0).
  { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlih. lia. }
  iDestruct (big_sepL2_lookup with "BIG4") as (?) "[T HMhn]"; [exact Hlih|done|].
  iDestruct (NodeTracked'_agree_1 with "Thn T") as %<-. iClear "T".
  have LTzhub : (zh < keyv)%Z.
  { destruct (decide (length p - 1 = 0)) as [EQ|NEQ].
    - rewrite last_lookup' -EQLenPLz EQ Hzh in Hzf. inversion Hzf. lia.
    - have ? : (zh < zf)%Z. { rewrite last_lookup' in Hzf. eapply INCR; try done. lia. } lia. }
  iAssert (⌜ (lb ≤ zh)%Z ⌝)%I with "[-]" as %LElbzh.
  { destruct (decide (ph = [])) as [->|NEQphni].
    { iDestruct (OldestPath_nil with "OPph Iγh") as %<-.
      iDestruct (NodeTracked'_agree_1 with "Thn Tγh") as %->.
      iDestruct "HMhn" as (????) "HMhn". iDestruct "HMl" as (???) "HMl".
      iDestruct (meta_agree with "HMhn HMl") as %EQmeta. inversion EQmeta. iPureIntro. lia. }

    iAssert (∀ i liph,
      ⌜ (ph ++ p) !! i = Some liph ⌝ -∗
      ∃ n keyvn, NodeTracked' γr γgn liph.(node) n ∗ ⌜ (lb ≤ keyvn)%Z ⌝ ∗
        (∃ (genk : nat) (Vk : view) (Glvl : list (gname * gname * gname)) (nxt : loc),
          meta n nroot (genk, keyvn, Vk, Glvl, nxt)))%I
            with "[Hγr1 Hnodes1]" as "#LBlb".
    { iIntros (i). iInduction i as [|i] "IH".
      - iIntros (liph Hliph).
        iDestruct "PATH✓" as "[(%&%& Init) _]".
        rewrite Hliph in H. inversion H. subst li. clear H.
        iDestruct (InitNode_agree with "Iγh Init") as %->.
        iDestruct "HMl" as (???) "HMl".
        repeat iExists _. iFrame "Tγh". iSplit; last first.
        + repeat iExists _. iFrame "HMl".
        + iPureIntro. lia.
      - iIntros (liph Hliph).
        iDestruct ("IH" with "Hγr1 Hnodes1") as "#IH'".

        have [liphp Hliphp] : is_Some ((ph ++ p) !! i).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hliph. lia. }
        iDestruct ("IH'" $! liphp with "[]") as "H"; [done|].
        iDestruct "H" as (np keyvnp) "(Tnp & %LElbkeyvnp & HMnp)".

        iDestruct "PATH✓" as "[_ H]".
        iDestruct ("H"  $! i liphp liph with "[]") as "liphp↦ₗliph".
        { iPureIntro. rewrite (_: i + 1 = S i); [|lia]. done. }
        iDestruct (LinkPointsTo_wf with "liphp↦ₗliph") as (???) "(liphp✓eVl & Tninner & %eVlEV)".
        iAssert (NodeTracked' γr γgn liph.(node) n)%I with "[-]" as "#Tn".
        { iDestruct (ReachableInv_NodeTracked with "Hγr1 Tninner") as %nnodes1.
          iDestruct (big_sepS_elem_of with "Hnodes1") as "H'"; [exact nnodes1|].
          iDestruct "H'" as (??????) "[#T _]". iPoseProof "T" as "[Tinner _]".
          iDestruct (NodeTracked_agree with "Tninner Tinner") as %<-.
          iFrame "T". }

        iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tnp") as %npnodes1.
        iDestruct (big_sepS_elem_of with "Hnodes1") as "H'"; [exact npnodes1|].
        iDestruct "HMnp" as (genknp Vknp Glvlnp nxtnp) "HMnp".
        iDestruct "H'" as (??????) "(T & HM & (%H0Glvlnp & %LElenGlvlnp & %EQlenGlvlnp) & Res & _ & BIGGlvlnp)".
        iDestruct (NodeTracked'_agree_1 with "Tnp T") as %<-. iClear "T".
        iDestruct (meta_agree with "HMnp HM") as %EQmeta. inversion EQmeta.
        subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

        have [[[γl γls] γw] H0Glvlnp'] : is_Some (Glvlnp !! 0) by destruct Glvlnp.
        rewrite !list_lookup_fmap H0Glvlnp' in H0Glvlnp. inversion H0Glvlnp. subst γl. clear H0Glvlnp.
        iDestruct (big_sepL_lookup with "BIGGlvlnp") as "H'"; [done|]. simpl.
        iDestruct "H'" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Lastl)".

        iDestruct (loc_get_wr_event with "Ml● liphp✓eVl") as (e' eVl') "[#e'✓eVl' [%eVl'EV %He']]".
        rewrite elem_of_list_lookup in He'. destruct He' as [gen He'].

        (* rewrite lookup_omo_wr_event in He'. *)
        destruct (decide (keyvnp ≠ ub)); last first.
        { iDestruct "Linkl" as (?) "[EINFO [%Hwr %EV]]". rewrite Hwr in He'.
          destruct gen; [|done]. inversion He'. subst e'. clear He'.
          iDestruct (OmoEinfo_agree with "e'✓eVl' EINFO") as %<-. iClear "EINFO".
          rewrite -eVl'EV EV in eVlEV. inversion eVlEV. }

        iDestruct (big_sepL_lookup with "Linkl") as "H'"; [exact He'|].
        iDestruct "H'" as (???????) "(EINFO & [%EV _] & _ & _ & HM & T & (_ & _ & %LE) & _)".
        iDestruct (OmoEinfo_agree with "e'✓eVl' EINFO") as %<-. iClear "EINFO".
        rewrite -eVl'EV EV in eVlEV. inversion eVlEV. subst node' tval. clear eVlEV.
        iDestruct "T" as (?) "T". iDestruct (NodeTracked'_agree_2 with "Tn T") as %<-. iClear "T".
        iDestruct "HM" as (??) "HM".
        repeat iExists _. iFrame "Tn". iSplit; last first.
        + repeat iExists _. iFrame "HM".
        + iPureIntro. lia. }

    iDestruct ("LBlb" $! (length ph) lih with "[]") as "H".
    { iPureIntro. rewrite lookup_app_r; [|lia].
      rewrite (_: length ph - length ph = 0); [|lia]. done. }
    iDestruct "H" as (??) "(T & %LE & HM)".
    iDestruct (NodeTracked'_agree_1 with "Thn T") as %<-. iClear "T".
    iDestruct "HMhn" as (????) "HMhn". iDestruct "HM" as (????) "HM".
    iDestruct (meta_agree with "HMhn HM") as %EQmeta. inversion EQmeta.
    iPureIntro. lia. }

  destruct (decide (keyvc = keyv)) as [->|NEQkeyvckeyv].
  - (* keyvc = keyv: we successfully found the key *)
    iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tcn") as %γlcnodes1.
    iDestruct (big_sepS_elem_of_acc with "Hnodes1") as "[H Hnodes1]"; [exact γlcnodes1|].
    iDestruct "H" as (??????) "(T & HM & (%Hγlc & %LElenGlvlc & %EQlenGlvlc & %CONDkeyvlb) & Res & NMI & BIGGlvlc)".
    iDestruct (NodeTracked'_agree_1 with "Tcn T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMcn HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
    iDestruct (NodeResource_dup with "Res") as "[Res Res']".

    iDestruct (big_sepL_lookup_acc with "BIGGlvlc") as "[H BIGGlvlc]"; [exact HGlvlc0|]. simpl.
    iDestruct "H" as (El omol mol Vb) "(Ml● & omol↦ & Hγwc● & #Linkl & Lastl)".
    rewrite (@decide_True _ (keyv ≠ ub)); [|lia].
    iDestruct "WRec" as (genlc) "IDXec".
    iDestruct (mono_list_auth_idx_lookup with "Hγwc● IDXec") as %Eqgenlc.

    iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Eqgenlc|].
    iDestruct "H" as (? node1 ?? keyvn1 Vkn1 Glvln1) "(ec✓eVc' & [%eVcEV' _] & _ & _ & HMn1 & Tn1 &
      (%NZGlvln1 & %LeVkn1Vlc & _) & %LTkeyvkeyvn1 & ⊒ec@Vc & EInv⊒ec@Vc & ec↦ₗnode1 & LTBOec & _)".
    iDestruct (OmoEinfo_agree with "ec✓eVc ec✓eVc'") as %<-. iClear "ec✓eVc'".
    rewrite eVcEV in eVcEV'. inversion eVcEV'. subst oloc tval Vm. clear eVcEV'.
    iDestruct "LTBOec" as (Vk) "[LTBOec %LeVkVlc]".
    iEval (rewrite bool_decide_true; [|lia]) in "LTBOec".

    iDestruct ("BIGGlvlc" with "[Ml● omol↦ Hγwc● Lastl]") as "BIGGlvlc".
    { repeat iExists _. iFrame. rewrite (@decide_True _ (keyv ≠ ub)); [|lia]. iFrame "Linkl". }
    iDestruct ("Hnodes1" with "[Res BIGGlvlc NMI]") as "Hnodes1".
    { repeat iExists _. iFrame "Tcn HMcn Res BIGGlvlc NMI". done. }

    (* Get `genkc`th information of per-key omo *)
    iDestruct "LTBOec" as (??? γgl links lidx) "(keyv↪γ' & GNγkeyv' & IDXgenkc & links◯ & %Hlidx)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
    iDestruct (mono_list_auth_idx_lookup with "GL● IDXgenkc") as %GLgenkc.

    (* Close the invariant *)
    iAssert (PerKeyOmoInv γkn γr γgn kN1 lb)%I with "[HkN1 Mkeyv● GL● GLSB]" as "HkN1".
    { iApply big_sepM_delete; [done|]. iFrame "HkN1".
      repeat iExists _. iFrame "keyv↪γ Mkeyv● GL● GLSB HBL GNγkeyv". done. }
    iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HLP1 HLnode1 Hnodes1 HkN1]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. iSplitR.
    { (* Assuming `CheckedMark`, get `OmoUBgen` by reachability analysis *)
      iIntros "#CMark".

      (* Inv access *)
      iInv "SInv" as ">H" "Hclose".
      iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
        HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
      iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
      subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

      (* Access per-key omo invariant *)
      have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2; lia.
      rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x HkN2keyv].

      iDestruct (big_sepM_delete with "HkN2") as "[H HkN2]"; [exact HkN2keyv|].
      iDestruct "H" as (?? E2 omo2 ? GL2) "([-> %EQlenGL2] & #GNγkeyv' & keyv↪γ' & Mkeyv● & GL2● & GLSB & #HBL2)".
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
      iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
      iDestruct (mono_list_lb_own_get with "GL2●") as "#GL2◯".
      iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#Mkeyv◯".

      (* Prove causal consistency for inserting a new event at `genkc`th generation *)
      iAssert (PathConsistency γr (ph ++ (p ++ [Link γlc ec])))%I with "[]" as "PATH✓'".
      { iDestruct "lif↦ₗcn" as (?) "[Tcn' lif↦ₗcn]".
        iDestruct (NodeTracked'_agree_2 with "Tcn Tcn'") as %<-. iClear "Tcn'".
        iDestruct (PathConsistency_snoc _ _ (Link γlc ec) with "PATH✓ lif↦ₗcn") as "PATH✓'"; [by rewrite last_app Hlif|].
        rewrite (_: (ph ++ p) ++ [Link γlc ec] = ph ++ p ++ [Link γlc ec]); [|by simplify_list_eq]. iFrame "PATH✓'". }

      iDestruct (mono_list_auth_idx_lookup with "GL2● IDXgenkc") as %GL2genkc.
      iDestruct (OmoUBgen_get with "PATH✓' OPph [] Thn [] [] Alive [] Iγh Tγh HMl GLSB Mkeyv● HBL2 ⊒M GL2● links◯
        Hγr2 Hnodes2 HkN2 HLP2 HLnode2 Hγp2") as %UBgen; try done.
      { rewrite lookup_app_l; [done|]. destruct p; try done. simpl. lia. }
      { rewrite last_snoc. done. } { rewrite elem_of_list_lookup. by eexists. }
      { iApply big_sepL_snoc. iFrame "BIG3". repeat iExists _. iFrame "M⊢Mc UBec". }
      { iDestruct (big_sepL_lookup _ _ 0 with "BIG1") as "H"; [done|]. iFrame "H". }
      { iEval (rewrite bool_decide_true; [|lia]) in "CMark". iFrame "CMark". }

      (* Close the invariant *)
      iAssert (PerKeyOmoInv γkn γr γgn kN2 lb)%I with "[HkN2 Mkeyv● GL2● GLSB]" as "HkN2".
      { iApply big_sepM_delete; [done|]. iFrame "HkN2".
        repeat iExists _. iFrame "keyv↪γ Mkeyv● GL2● GLSB HBL2 GNγkeyv". done. }
      iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HLP2 HLnode2 Hnodes2 HkN2]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. iFrame "Mkeyv◯". iPureIntro. split; [done|].
      apply lookup_lt_Some in GL2genkc as LT. lia. }

    iDestruct "Res'" as "[#Res _]". iDestruct "Res" as (opc) "[OPpc BIG⊒opc]".
    rewrite !view_at_objective_iff.

    have LeVlcV : Vlc ⊑ V by clear -LeV1VlcV; solve_lat.
    do 4 iExists _. iExists (Link γlc ec),lidx,_,Vk,genkc.
    iFrame "GL◯ links◯ GNγkeyv OPpc BIG⊒opc ⊒ec@Vc EInv⊒ec@Vc". iSplit.
    + repeat iExists _. iFrame "Tcn ec✓eVc". rewrite eVcEV. iSplit; last iSplit.
      * repeat iExists _. iFrame "HMcn".
      * iDestruct "HMn1" as (??) "HMn1". repeat iExists _. iFrame "HMn1".
      * iPureIntro. split; [done|]. lia.
    + iPureIntro. rewrite bool_decide_true; [|lia].
      split_and!; try done. solve_lat.
  - (* keyvc ≠ keyv: we failed to find the key *)
    set lipc := lif.

    (* Get information about the edge *)
    iAssert (∃ genc Vk opc,
      LinkTrackedByOMO γkn lipc.(node) lipc.(eid) keyv genc (false, Vk) ∗ ⌜ Vk ⊑ V ⌝ ∗
      OldestPath γr lipc.(node) opc ∗
      @{V} ([∗ list] li ∈ (lipc :: opc), OmoSeenEventS γr γgn li.(node) li.(eid) ∗
        EdgeSetInv γr γgn li (EdgeSetInvSeen γkn γr γgn li)))%I
          with "[-]" as (genc Vk opc) "(#LTBOlipc & %LeVkV & #OPpc & #⊒lipcopc@V)".
    { rewrite !last_lookup' in Hlif Hzf. rewrite -EQLenPLz in Hzf.
      iDestruct (big_sepL2_lookup with "BIG4") as (npc) "[Tnpc HMnpc]"; [done..|].
      iDestruct "HMnpc" as (genknpc Vknpc Glvlnpc nxtnpc) "HMnpc".

      (* We first prove that we've already seen initialization of the node *)
      iAssert (⌜ Vknpc ⊑ V ⌝)%I with "[-]" as %LeVknpcV.
      { destruct (decide (length p = 1)) as [EQlenp|NEQlenp].
        { rewrite EQlenp /= Hlih in Hlif. inversion Hlif. subst lif. clear Hlif.
          iDestruct (NodeTracked'_agree_1 with "Tpn' Tnpc") as %<-.
          iDestruct (meta_agree with "HMpn HMnpc") as %EQmeta. inversion EQmeta.
          subst genknpc Vknpc Glvlnpc nxtnpc. clear EQmeta.
          iPureIntro. solve_lat. }

        apply lookup_lt_Some in Hlif as LTp.
        have [lipp Hlipp] : is_Some (p !! (length p - 2)) by rewrite lookup_lt_is_Some; lia.
        have [zcp Hzcp] : is_Some (Lz !! (length p - 2)) by rewrite lookup_lt_is_Some; lia.
        iDestruct (big_sepL_lookup with "BIG2") as "H"; [exact Hlipp|].
        iDestruct "H" as (eVlipp ??) "[lipp✓eVlipp [%eVlippEV %LeVmV2]]".
        iDestruct (big_sepL2_lookup with "BIG4") as (npp) "[Tnpp _]"; [exact Hlipp|done|].
        iDestruct ("CON" $! (length p - 2) lipp lipc with "[] []") as "H".
        { done. } { iEval (rewrite (_: length p - 2 + 1 = length p - 1); [|lia]). done. }
        iDestruct "H" as (???) "(EINFO & %EV & T)".
        iDestruct (NodeTracked'_agree_1 with "Tnpc T") as %<-. iClear "T".
        iDestruct (OmoEinfo_agree with "lipp✓eVlipp EINFO") as %<-. iClear "EINFO".
        rewrite eVlippEV /= in EV. subst vm.

        (* Get data from invariant *)
        iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tnpp") as %nppnodes1.
        iDestruct (big_sepS_elem_of with "Hnodes1") as "H"; [exact nppnodes1|].
        iDestruct "H" as (? genknpp keyvnpp Vknpp Glvlnpp nxtnpp)
          "(T & #HMnpp & (%H0Glvlnpp & %LElenGlvlnpp & %EQlenGlvlnpp) & Res & _ & BIGGlvlnpp)".
        iDestruct (NodeTracked'_agree_1 with "Tnpp T") as %<-. iClear "T".

        have [[[γl γsl] γw] H0Glvlnpp'] : is_Some (Glvlnpp !! 0) by destruct Glvlnpp.
        rewrite !list_lookup_fmap H0Glvlnpp' in H0Glvlnpp. inversion H0Glvlnpp. subst γl. clear H0Glvlnpp.
        iDestruct (big_sepL_lookup with "BIGGlvlnpp") as "H"; [exact H0Glvlnpp'|]. simpl.
        iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Lastl)".

        (* Obtain the fact that `lipp` is a write event *)
        iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hlipp|].
        iDestruct "H" as (???) "(T & HM & IDXlipp)".
        iDestruct (NodeTracked'_agree_1 with "Tnpp T") as %<-. iClear "T".
        iAssert (⌜ γw0 = γw ⌝)%I with "[]" as %->; [|iClear "HM"].
        { iDestruct "HM" as (?????) "[HM [_ %Hγw0]]".
          iDestruct (meta_agree with "HMnpp HM") as %EQmeta. inversion EQmeta.
          subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
          rewrite list_lookup_fmap H0Glvlnpp' in Hγw0. inversion Hγw0. done. }
        iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXlipp") as %Hgen.

        (* Access link invariant and get the result *)
        destruct (decide (keyvnpp ≠ ub)); last first.
        { iDestruct "Linkl" as (?) "[EINFO [%Hwr %EV]]".
          rewrite Hwr in Hgen. destruct gen; [|done]. inversion Hgen.
          iDestruct (OmoEinfo_agree with "lipp✓eVlipp EINFO") as %<-.
          rewrite EV in eVlippEV. inversion eVlippEV. }

        iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Hgen|].
        iDestruct "H" as (???????) "(lipp✓eVlipp' & [%EV _] & _ & _ & HMnpc' & _ & (_ & %Le & _) & _)".
        iDestruct (OmoEinfo_agree with "lipp✓eVlipp lipp✓eVlipp'") as %<-. iClear "lipp✓eVlipp'".
        rewrite eVlippEV in EV. inversion EV. subst node' tval0 Vm0. clear EV.
        iDestruct "HMnpc'" as (??) "HMnpc'". iDestruct (meta_agree with "HMnpc HMnpc'") as %EQmeta.
        inversion EQmeta. subst genk' keyv' Vk' Glvl' nxt'. clear EQmeta.
        iPureIntro. clear -Le LeVmV2 LeV1VlcV. solve_lat. }

      (* Now access invariant and get data *)
      iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tnpc") as %npcnodes1.
      iDestruct (big_sepS_elem_of with "Hnodes1") as "H"; [exact npcnodes1|].
      iDestruct "H" as (??????) "(T & HM & (%H0Glvlnpc & %LElenGlvlnpc & %EQlenGlvlnpc) & Res & _ & BIGGlvlnpc)".
      iDestruct (NodeTracked'_agree_1 with "Tnpc T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMnpc HM") as %EQmeta. inversion EQmeta.
      subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

      have [[[γl γls] γw] H0Glvlnpc'] : is_Some (Glvlnpc !! 0) by destruct Glvlnpc.
      rewrite !list_lookup_fmap H0Glvlnpc' in H0Glvlnpc.
      inversion H0Glvlnpc. subst γl. clear H0Glvlnpc.

      iDestruct (big_sepL_lookup with "BIGGlvlnpc") as "H"; [exact H0Glvlnpc'|]. simpl.
      iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Lastl)".
      rewrite (@decide_True _ (zf ≠ ub)); [|lia].

      (* Obtain the fact that `lipc` is indeed a write event *)
      iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hlif|].
      iDestruct "H" as (???) "(T & HM & IDXlipc)".
      iDestruct (NodeTracked'_agree_1 with "Tnpc T") as %<-. iClear "T".
      iAssert (⌜ γw0 = γw ⌝)%I with "[]" as %->; [|iClear "HM"].
      { iDestruct "HM" as (?????) "[HM [_ %Hγw0]]".
        iDestruct (meta_agree with "HMnpc HM") as %EQmeta. inversion EQmeta.
        subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
        rewrite list_lookup_fmap H0Glvlnpc' in Hγw0. inversion Hγw0. done. }
      iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXlipc") as %Hgen.

      (* Access link invariant for `lipc` *)
      iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Hgen|].
      iDestruct "H" as (eVlipc nd ? Vmc keyvnd Vknd Glvlnd) "(lipc✓eVlipc & [%eVlipcEV _] & _ & _ &
        HMnd & Tnd & _ & _ & ⊒lipc@Vmc & EInv⊒lipc@Vmc & _ & LTBO1 & LTBO2)".
      iDestruct (OmoEinfo_agree with "lif✓eVlf lipc✓eVlipc") as %<-. iClear "lipc✓eVlipc".
      rewrite eVlipcEV in eVlfEV. inversion eVlfEV. subst nd tval. clear eVlfEV.
      rename eVlipcEV into eVlfEV.

      iAssert (⌜ Vmc ⊑ V ⌝)%I with "[-]" as %LeVmcV.
      { iDestruct (big_sepL_lookup with "BIG2") as "H"; [exact Hlif|].
        iDestruct "H" as (???) "[lipc✓eVlipc' [%EV %Le]]".
        iDestruct (OmoEinfo_agree with "lif✓eVlf lipc✓eVlipc'") as %<-. iClear "lipc✓eVlipc'".
        rewrite eVlfEV in EV. inversion EV. subst Vm vm. clear EV.
        iPureIntro. clear -Le LeV1VlcV. solve_lat. }

      iAssert (⌜ keyvc = keyvnd ⌝)%I with "[-]" as %<-.
      { iDestruct "HMnd" as (??) "HM".
        iDestruct (meta_agree with "HMcn HM") as %EQ.
        inversion EQ. done. }

      iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyv - zf - 1)) keyv with "LTBO2") as "H".
      { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
        rewrite (_: (Z.to_nat (keyv - zf - 1) + (zf + 1) = keyv)%Z); [|lia]. done. }
      iDestruct "H" as (genc Vk) "[LTBO %Le]".

      iDestruct "Res" as "[#Res _]". iDestruct "Res" as (opc) "[OPpc BIG]". rewrite view_at_objective_iff.
      repeat iExists _. iFrame "LTBO OPpc BIG ⊒lipc@Vmc".
      iSplit; [iPureIntro; solve_lat|]. subst lipc.
      destruct lif. iFrame "EInv⊒lipc@Vmc". }

    iAssert (InEdgeSet γr γgn lipc keyv)%I with "[-]" as "#InESet".
    { repeat iExists _. iFrame "Tpn' HMcn HMpn lif✓eVlf".
      iPureIntro. rewrite eVlfEV. split; [done|]. lia. }

    (* Get `genkc`th information of per-key omo *)
    iDestruct "LTBOlipc" as (??? γgl links lidx) "(keyv↪γ' & GNγkeyv' & IDXgenc & links◯ & %Hlidx)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
    iDestruct (mono_list_auth_idx_lookup with "GL● IDXgenc") as %GLgenc.

    (* Close the invariant *)
    iAssert (PerKeyOmoInv γkn γr γgn kN1 lb)%I with "[HkN1 Mkeyv● GL● GLSB]" as "HkN1".
    { iApply big_sepM_delete; [done|]. iFrame "HkN1".
      repeat iExists _. iFrame "keyv↪γ Mkeyv● GL● GLSB HBL GNγkeyv". done. }
    iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HLP1 HLnode1 Hnodes1 HkN1]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    have LeVlcV : Vlc ⊑ V by clear -LeV1VlcV; solve_lat.
    iModIntro. iSplitR; [done|]. do 4 iExists _. iExists lipc,lidx,_,Vk,genc.
    iFrame "GL◯ links◯ GNγkeyv OPpc ⊒lipcopc@V InESet".
    iPureIntro. rewrite bool_decide_false; [|lia].
    split_and!; try done. subst lipc. by destruct lif.
Qed.

(******** Intermediate specs ********)

Definition queue_find_spec' : Prop :=
  ∀ N (DISJ : N ## histN) (l PL SL : loc) (pvl svl : list val) (tid : thread_id) γg γkn γr γp γgn γk γks M (V : view) (keyv lb ub : Z)
      (ML : nat) (LT1 : (lb < keyv)%Z) (LT2 : (keyv < ub)%Z),
    ⊒V -∗ SeenKey N γg l keyv M -∗ ⎡keyv ↪[γkn]□ (γk, γks)⎤ -∗
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤ -∗
    {{{ PL ↦∗ pvl ∗ SL ↦∗ svl ∗ ⌜ (length pvl = ML + 1 ∧ length svl = ML + 1)%nat ⌝ }}}
      queue_find [ #l; #ML; #keyv; #PL; #SL] @ tid; ⊤
    {{{ (b : bool) V' (pvl' svl' : list val)
          (gen lidx : nat) (γkg γgl : gname) GL (links p : list linkT) (li : linkT) (Vk : view), RET #b;
        (* Basic resources *)
        ⊒V' ∗ @{V'} SeenKey N γg l keyv M ∗ PL ↦∗ pvl' ∗ SL ↦∗ svl' ∗

        (* Persistent snapshot of the states *)
        OmoGname γk γkg ∗
        ⎡mono_list_lb_own γkg GL⎤ ∗ ⎡mono_list_lb_own γgl links⎤ ∗
        OldestPath γr li.(node) p ∗ InEdgeSet γr γgn li keyv ∗

        (* Observation of links *)
        @{V'} ([∗ list] (li' : linkT) ∈ (li :: p),
          (* Observation of each link in OldestPath *)
          OmoSeenEventS γr γgn li'.(node) li'.(eid) ∗
          (* Observation of all GenLink-earlier links of the link `li'` *)
          EdgeSetInv γr γgn li' (EdgeSetInvSeen γkn γr γgn li')) ∗

        (* `OmoUBgen` can be obtained only after checking the mark field if necessary.
           Also, this spec gives `OmoUBgen` only when it returns `true` for simplicity,
           since we don't need it when returning `false` *)
        (if b
        then
          ∀ n' γl',
            NodeTracked' γr γgn γl' n' ∗ ⌜ svl' !! 0 = Some #n' ⌝ ∗
            CheckedMark γr γgn γk M γl' true keyv ={⊤}=∗
            ∃ omo, OmoSnapOmo γk γks omo ∗
              ⌜ OmoUBgen omo M gen ∧ gen < length omo ⌝
        else emp) ∗

        (* Invariant on the `pvl'` and `svl'` *)
        ([∗ list] gen↦pv' ∈ pvl',
          ∃ (node' : loc) (keyv' : Z) (Vk' : view) Glvl' γl',
            ⌜ pv' = #node' ∧ (keyv' < keyv)%Z ∧ Glvl'.*1.*1 !! gen = Some γl' ∧ Vk' ⊑ V' ⌝ ∗
            (∃ (genk' : nat) (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
            (∃ γl, NodeTracked' γr γgn γl node') ∗
            @{V'} OmoEview γl' {[ 0 ]}) ∗
        ([∗ list] sgen↦sv' ∈ svl',
          ∃ (node' : loc) (keyv' : Z) Glvl' γl' (genk' : nat) (Vk' : view),
            ⌜ sv' = #node' ∧ (keyv ≤ keyv')%Z ∧ Glvl'.*1.*1 !! sgen = Some γl' ∧ Vk' ⊑ V'
            ∧ match sgen with
              | 0 => if b then keyv = keyv' ∧ genk' = gen else (keyv < keyv')%Z
              | S _ => True
              end ⌝ ∗
            (∃ (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
            (∃ γl, NodeTracked' γr γgn γl node') ∗
            @{V'} OmoEview γl' {[ 0 ]}) ∗

        (* Pure conditions *)
        ⌜ (length pvl' = ML + 1)%nat ∧ (length svl' = ML + 1)%nat ∧ V ⊔ Vk ⊑ V'
        ∧ GL !! gen = Some (γgl, (b, Vk)) ∧ links !! lidx = Some li ⌝ }}}.

Definition queue_delete_upper_level_spec' : Prop :=
  ∀ N (DISJ : N ## histN) (tid : thread_id) γg γkn γr γp γgn γl (l n : loc) (lb ub : Z) (ML : nat) (V : view) (genk : nat) keyv (Vk1 : view) Glvl (nxt : loc),
    (keyv < ub)%Z →
    n ≠ l →
    ⊒V -∗ ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤ -∗ InternInv N γg l -∗
    NodeTracked' γr γgn γl n -∗ meta n nroot (genk, keyv, Vk1, Glvl, nxt) -∗
    {{{ NodeResource γkn γr γgn γl n keyv nxt Glvl }}}
      queue_delete_upper_level [ #(length Glvl - 1)%nat; #n] @ tid; ⊤
    {{{ V', RET #☠;
        ⊒V' ∗ ⌜ V ⊑ V' ⌝ ∗
        (* Result: observation of logical deletion of all upper layers *)
        [∗ list] glvl ∈ drop 1 Glvl,
          ∃ el eVl oloc esl,
            ⎡mono_list_lb_own glvl.2 esl⎤ ∗ ⌜ last esl = Some el ⌝ ∗
            OmoEinfo glvl.1.1 el eVl ∗ ⌜ (loc_event_msg eVl.(type)).1 = #(oloc &ₜ 1%Z) ⌝ ∗
            @{V'} OmoSeenEvent glvl.1.1 el }}}.

Definition node_alloc_spec' : Prop :=
  ∀ (tid : thread_id) (keyv : Z) (TL : nat),
    {{{ True }}}
      node_alloc [ #keyv; #TL] @ tid; ⊤
    {{{ (n nxt : loc), RET #n;
        n ↦ #keyv ∗ (n >> 1) ↦ #nxt ∗ (n >> 2) ↦ #TL ∗ (n >> 3) ↦ #false ∗ nxt ↦∗ repeat #null (TL + 1) ∗
        ⎡ † n … Z.to_nat 4 ⎤ ∗ ⎡ † nxt … Z.to_nat (TL + 1) ⎤ ∗ meta_token n ⊤ ∗ meta_token (n >> 3) ⊤ }}}.

Definition queue_insert_next_set_spec' : Prop :=
  ∀ (tid : thread_id) (n nxt SL : loc) (TL : nat) (nvl svl : list val),
    length nvl = TL + 1 →
    TL + 1 ≤ length svl →
    {{{ (n >> 1) ↦ #nxt ∗ nxt ↦∗ nvl ∗ SL ↦∗ svl }}}
      queue_insert_next_set [ #n; #0; #TL; #SL] @ tid; ⊤
    {{{ RET #☠; (n >> 1) ↦ #nxt ∗ nxt ↦∗ take (TL + 1) svl ∗ SL ↦∗ svl }}}.

Definition queue_delete_spec' : Prop :=
  ∀ N (DISJ : N ## histN) (tid : thread_id) γg γkn γr γp γgn (l n : loc) (lb ub : Z) (ML : nat) (keyv : Z) M,
    {{{ ⎡ own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML)) ⎤ ∗
        SeenKey N γg l keyv M ∗

        (∃ γl, NodeTracked' γr γgn γl n) ∗

        (* Observation of `n` *)
        (∃ (genk : nat) (Vk : view) Glvl (nxt : loc),
          meta n nroot (genk, keyv, Vk, Glvl, nxt) ∗ ⊒Vk) ∗

        (* Observation of marking of `n` *)
        (∃ γm γms γmw e eV,
          meta (n >> 3) nroot (γm, γms, γmw) ∗
          ⎡ mono_list_idx_own γmw 1 e ⎤ ∗
          OmoEinfo γm e eV ∗
          ⊒(loc_event_msg eV.(type)).2) }}}
      queue_delete [ #l; #ML; #n] @ tid; ⊤
    {{{ (b : bool), RET #b; True }}}.

End Queue_def_lemma.
