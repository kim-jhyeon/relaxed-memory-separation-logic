From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.algebra Require Import lib.mono_list.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi Require Import fractional.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import map_seq loc_helper.

From stdpp Require Import namespaces.
From gpfsl.logic Require Import logatom.
From gpfsl.examples.omo Require Import omo omo_event omo_history omo_preds append_only_loc.

Require Import iris.prelude.options.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

(** A link can be uniquely represented as a pair of
    1. `gname` of `append_only_loc` predicate for each location,
    2. `event_id` of write message representing the link that we take. *)
Record linkT := Link {
  node : gname;
  eid : event_id;
}.
Notation pathT := (list linkT)%type.

Inductive PointedByType := PBOwn | PBPersist | PBSnap.
Global Instance PointedByType_inhabited : Inhabited PointedByType := populate PBOwn.

Global Instance linkT_eq : EqDecision linkT.
Proof. solve_decision. Qed.

Global Instance linkT_countable : Countable linkT.
Proof.
  refine (inj_countable'
    (λ li, (li.(node), li.(eid)))
    (λ '(node, eid), Link node eid) _); by intros [].
Qed.

Class reachability_baseG Σ := ReachabilityBaseG {
  #[local] agree_initG :: inG Σ (agreeR gnameO);
  #[local] all_nodesG :: ghost_mapG Σ gname (loc * pathT * gname);
  #[local] pointedby_listG :: mono_listG linkT Σ
}.

Definition reachability_baseΣ : gFunctors := #[
  GFunctor (agreeR gnameO);
  ghost_mapΣ gname (loc * pathT * gname);
  mono_listΣ linkT
].

Global Instance subG_reachability_baseΣ {Σ} : subG reachability_baseΣ Σ → reachability_baseG Σ.
Proof. solve_inG. Qed.

Section reachability_base.
Context {Σ : gFunctors} `{!noprolG Σ, !atomicG Σ, !omoGeneralG Σ, !appendOnlyLocG Σ, !reachability_baseG Σ}.

Implicit Types
  (γr γn γi γni γm γp : gname) (G : gset gname) (tl : tagged_loc)
  (n ni : loc) (p links : pathT) (li : linkT) (pbt : PointedByType)
  (NM : gmap gname (loc * pathT * gname))
  (E : history loc_event) (eV : omo_event loc_event)
  (mo : list loc_state).

Local Open Scope nat_scope.

Notation iProp := (iProp Σ).
Notation vProp := (vProp Σ).

(* Each location can be registered at most once. *)
Definition ReachableInv_def γr G : vProp :=
  ∃ γi γm γni NM,
    ⌜ γr = encode (γi, γm) ∧ G = dom NM ∧ γni ∈ G ⌝ ∗
    ⎡own γi (to_agree γni)⎤ ∗
    ⎡ghost_map_auth γm 1 NM⎤.
Definition ReachableInv_aux : seal (@ReachableInv_def). Proof. by eexists. Qed.
Definition ReachableInv := unseal (@ReachableInv_aux).
Definition ReachableInv_eq : @ReachableInv = _ := seal_eq _.

(** Persistent knowledge of initial node.
    Every valid path should start from this node identified as `γn`. *)
Definition InitNode_def γr γn : vProp :=
  ∃ γi γm γp n,
    ⌜ γr = encode (γi, γm) ⌝ ∗
    ⎡own γi (to_agree γn)⎤ ∗
    ⎡γn ↪[γm]□ (n, [], γp)⎤.
Definition InitNode_aux : seal (@InitNode_def). Proof. by eexists. Qed.
Definition InitNode := unseal (@InitNode_aux).
Definition InitNode_eq : @InitNode = _ := seal_eq _.

Definition PointedBySnapSimple γr γn links : vProp :=
  ∃ γi γm γp n p,
    ⌜ γr = encode (γi, γm) ⌝ ∗
    ⎡γn ↪[γm]□ (n, p, γp)⎤ ∗
    ⎡mono_list_lb_own γp links⎤.

(* OldestPath `p` is nil ↔ `γn` is initial node tracked by ReachableInv *)
Definition InitNodeInv γi γn p : vProp :=
  ∃ γni, ⎡own γi (to_agree γni)⎤ ∗ ⌜ p = [] ↔ γn = γni ⌝.

Definition LinkInOldestPath γi γm p i li: vProp :=
  ∃ n γp,
    ⎡li.(node) ↪[γm]□ (n, take i p, γp)⎤ ∗
    InitNodeInv γi li.(node) (take i p).

Definition LinkMessageConnected γr li γn : vProp :=
  ∃ γi γm γp n p eV tval,
    ⌜ γr = encode (γi, γm) ⌝ ∗
    ⎡γn ↪[γm]□ (n, p, γp)⎤ ∗
    OmoEinfo li.(node) li.(eid) eV ∗
    ⌜ (loc_event_msg eV.(type)).1 = #(Some n &ₜ tval) ⌝.

Definition ReachableNodeInfo γr γn n p : vProp :=
  ∃ γi γm γp,
    ⌜ γr = encode (γi, γm) ⌝ ∗
    ⎡γn ↪[γm]□ (n, p, γp)⎤ ∗

  (* OldestPath `p` is nil ↔ `γn` is initial node tracked by ReachableInv *)
  InitNodeInv γi γn p ∗

  (* Invariant on the OldestPath `p` *)
  ([∗ list] i↦li ∈ p, LinkInOldestPath γi γm p i li) ∗

  (* Well connectedness of the OldestPath *)
  (∀ i li li',
    ⌜ p !! i = Some li ∧ p !! (i + 1)%nat = Some li' ⌝ -∗
    ∃ links, PointedBySnapSimple γr li'.(node) links ∗ ⌜ links !! 0 = Some li ⌝ ∗ LinkMessageConnected γr li li'.(node)) ∗
  match last p with
  | Some lif =>
    ∃ links, PointedBySnapSimple γr γn links ∗ ⌜ links !! 0 = Some lif ⌝ ∗ LinkMessageConnected γr lif γn
  | None => emp
  end ∗

  (* No cycle in the OldestPath *)
  ⌜ NoDup ((node <$> p) ++ [γn]) ⌝.

(** Persistent connection between loc `n` and gname `γn`.
    Maintains the invariant that `γn` uniquely determines `n`. *)
Definition NodeTracked_def γr γn n : vProp :=
  ∃ p, ReachableNodeInfo γr γn n p.
Definition NodeTracked_aux : seal (@NodeTracked_def). Proof. by eexists. Qed.
Definition NodeTracked := unseal (@NodeTracked_aux).
Definition NodeTracked_eq : @NodeTracked = _ := seal_eq _.

(* Oldest path to a node `γn` *)
Definition OldestPath_def γr γn p : vProp :=
  ∃ n, ReachableNodeInfo γr γn n p.
Definition OldestPath_aux : seal (@OldestPath_def). Proof. by eexists. Qed.
Definition OldestPath := unseal (@OldestPath_aux).
Definition OldestPath_eq : @OldestPath = _ := seal_eq _.

(* A link `li` points to a node `γn` *)
Definition LinkPointsTo_def γr li γn : vProp :=
  ∃ n links eV tval,
    NodeTracked γr γn n ∗
    PointedBySnapSimple γr γn links ∗ ⌜ li ∈ links ⌝ ∗
    OmoEinfo li.(node) li.(eid) eV ∗ ⌜ (loc_event_msg eV.(type)).1 = #(Some n &ₜ tval) ⌝.
Definition LinkPointsTo_aux : seal (@LinkPointsTo_def). Proof. by eexists. Qed.
Definition LinkPointsTo := unseal (@LinkPointsTo_aux).
Definition LinkPointsTo_eq : @LinkPointsTo = _ := seal_eq _.

Definition PathConsistency γr p : vProp :=
  (* Valid path `p` should start at the initial node *)
  (∃ li, ⌜ p !! 0 = Some li ⌝ ∗ InitNode γr li.(node)) ∗
  ∀ i li1 li2,
    ⌜ p !! i = Some li1 ∧ p !! (i + 1)%nat = Some li2 ⌝ -∗
    LinkPointsTo γr li1 li2.(node).

Definition ShadowedBy γr li1 li2 : vProp :=
  ∃ p2,
    OldestPath γr li2.(node) p2 ∗ (* `p2` is the oldest path to the predecessor node of `li2` *)
    □(∀ p1,
        ⌜ last p1 = Some li1 ⌝ -∗ PathConsistency γr p1 -∗ (* `p1` is an arbitrary (valid) path to `li1` *)
        ∃ i j li1' li2',
          ⌜ p1 !! i = Some li1' ∧ (p2 ++ [li2]) !! j = Some li2' ∧ li1'.(node) = li2'.(node) ⌝ ∗
          (* at `li1'.(node)`, `p1` takes strictly older timestamp than `p2` *)
          OmoLt li1'.(node) li1'.(eid) li2'.(eid)).

(** All incoming edges to a node `γn`.
    1. pbt = PBOwn      : Authoritative ownership of PointedBy. Can insert new link to `links`.
    2. pbt = PBPersist  : Persistent knowledge of the latest `links` pointing to `γn`.
                          This can be obtained by giving up the PointedBy resource with PBOwn.
    3. pbt = PBSnap     : Persistent snapshot of `links`.
                          This `links` is always a sublist of that of PBOwn or PBPersist. *)
Definition PointedBy_def γr γn (links : list linkT) pbt : vProp :=
  ∃ γi γm γp n p,
    ⌜ γr = encode (γi, γm) ⌝ ∗
    ⎡γn ↪[γm]□ (n, p, γp)⎤ ∗

    ReachableNodeInfo γr γn n p ∗
    ⌜ links !! 0 = last p ⌝ ∗

    match pbt with
    | PBOwn => ⎡mono_list_auth_own γp 1%Qp links⎤
    | PBPersist => ⎡mono_list_auth_pown γp links⎤
    | PBSnap => ⎡mono_list_lb_own γp links⎤
    end ∗

    (* Invariant on `links`: each link is well connected to this node *)
    ([∗ list] li ∈ links,
      ∃ eV tval,
        OmoEinfo li.(node) li.(eid) eV ∗
        ⌜ (loc_event_msg eV.(type)).1 = #(Some n &ₜ tval) ⌝) ∗

    (* Invariant on `links`: links are sorted by shadowed-by relation *)
    ∀ i i' li li',
      ⌜ links !! i = Some li ∧ links !! i' = Some li' ∧ i < i' ⌝ -∗
      ShadowedBy γr li li'.
Definition PointedBy_aux : seal (@PointedBy_def). Proof. by eexists. Qed.
Definition PointedBy := unseal (@PointedBy_aux).
Definition PointedBy_eq : @PointedBy = _ := seal_eq _.

Global Instance ReachableInv_timeless γr G : Timeless (ReachableInv γr G).
Proof. rewrite ReachableInv_eq. apply _. Qed.
Global Instance ReachableInv_objective γr G : Objective (ReachableInv γr G).
Proof. rewrite ReachableInv_eq. apply _. Qed.
Global Instance InitNode_timeless γr γn : Timeless (InitNode γr γn).
Proof. rewrite InitNode_eq. apply _. Qed.
Global Instance InitNode_persistent γr γn : Persistent (InitNode γr γn).
Proof. rewrite InitNode_eq. apply _. Qed.
Global Instance InitNode_objective γr γn : Objective (InitNode γr γn).
Proof. rewrite InitNode_eq. apply _. Qed.
Global Instance ReachableNodeInfo_timeless γr γn n p : Timeless (ReachableNodeInfo γr γn n p) := _.
Global Instance ReachableNodeInfo_persistent γr γn n p : Persistent (ReachableNodeInfo γr γn n p) := _.
Global Instance ReachableNodeInfo_objective γr γn n p : Objective (ReachableNodeInfo γr γn n p).
Proof.
  repeat (apply exists_objective; intros).
  do 5 (apply sep_objective; [apply _|]).
  destruct (last p); apply _.
Qed.
Global Instance NodeTracked_timeless γr γn n : Timeless (NodeTracked γr γn n).
Proof. rewrite NodeTracked_eq. apply _. Qed.
Global Instance NodeTracked_persistent γr γn n : Persistent (NodeTracked γr γn n).
Proof. rewrite NodeTracked_eq. apply _. Qed.
Global Instance NodeTracked_objective γr γn n : Objective (NodeTracked γr γn n).
Proof. rewrite NodeTracked_eq. apply _. Qed.
Global Instance LinkPointsTo_timeless γr li γn : Timeless (LinkPointsTo γr li γn).
Proof. rewrite LinkPointsTo_eq. apply _. Qed.
Global Instance LinkPointsTo_persistent γr li γn : Persistent (LinkPointsTo γr li γn).
Proof. rewrite LinkPointsTo_eq. apply _. Qed.
Global Instance LinkPointsTo_objective γr li γn : Objective (LinkPointsTo γr li γn).
Proof. rewrite LinkPointsTo_eq. apply _. Qed.
Global Instance OldestPath_timeless γr γn p : Timeless (OldestPath γr γn p).
Proof. rewrite OldestPath_eq. apply _. Qed.
Global Instance OldestPath_persistent γr γn p : Persistent (OldestPath γr γn p).
Proof. rewrite OldestPath_eq. apply _. Qed.
Global Instance OldestPath_objective γr γn p : Objective (OldestPath γr γn p).
Proof. rewrite OldestPath_eq. apply _. Qed.
Global Instance PointedBy_timeless γr γn links pbt : Timeless (PointedBy γr γn links pbt).
Proof. rewrite PointedBy_eq. destruct pbt; apply _. Qed.
Global Instance PointedBy_objective γr γn links pbt : Objective (PointedBy γr γn links pbt).
Proof. rewrite PointedBy_eq. destruct pbt; apply _. Qed.
Global Instance PointedBy_PBPersist_persistent γr γn links : Persistent (PointedBy γr γn links PBPersist).
Proof. rewrite PointedBy_eq. apply _. Qed.
Global Instance PointedBy_PBSnap_persistent γr γn links : Persistent (PointedBy γr γn links PBSnap).
Proof. rewrite PointedBy_eq. apply _. Qed.
Global Instance PathConsistency_timeless γr p : Timeless (PathConsistency γr p) := _.
Global Instance PathConsistency_persistent γr p : Persistent (PathConsistency γr p) := _.
Global Instance PathConsistency_objective γr p : Objective (PathConsistency γr p) := _.
Global Instance ShadowedBy_timeless γr li1 li2 : Timeless (ShadowedBy γr li1 li2) := _.
Global Instance ShadowedBy_persistent γr li1 li2 : Persistent (ShadowedBy γr li1 li2) := _.
Global Instance ShadowedBy_objective γr li1 li2 : Objective (ShadowedBy γr li1 li2) := _.

(******** Helper lemmas ********)

Lemma ReachableNodeInfo_agree γr γn n n' p p' :
  ReachableNodeInfo γr γn n p -∗ ReachableNodeInfo γr γn n' p' -∗ ⌜ n = n' ∧ p = p' ⌝.
Proof.
  iDestruct 1 as (???) "(%Hγr & γn↪ & _)". iDestruct 1 as (???) "(%Hγr' & γn↪' & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj. done.
Qed.

(******** Useful lemmas ********)

(* If a node is detached, then no new edge can point to this node. *)
Lemma PointedBy_into_PBPersist γr γn links :
  PointedBy γr γn links PBOwn ==∗ PointedBy γr γn links PBPersist.
Proof.
  iIntros "PB". rewrite PointedBy_eq.
  iDestruct "PB" as (?????) "(%Hγr & #γn↪ & #NInfo & %LASTp & Hγp● & #BIG & #SBlinks)".
  iMod (mono_list_auth_own_into_pown with "Hγp●") as "#Hγp●".
  iModIntro. repeat iExists _. iFrame "∗#%".
Qed.

Lemma PointedBy_PBSnap_get γr γn links pbt :
  PointedBy γr γn links pbt -∗ PointedBy γr γn links PBSnap.
Proof.
  iIntros "PB". rewrite PointedBy_eq.
  iDestruct "PB" as (?????) "(%Hγr & #γn↪ & #NInfo & %LASTp & Hγp● & #BIG & SBlinks)".

  iAssert (⎡mono_list_lb_own γp links⎤)%I with "[-]" as "#Hγp◯".
  { destruct pbt.
    - iDestruct (mono_list_lb_own_get with "Hγp●") as "#Hγp◯". iFrame "#".
    - iDestruct (mono_list_lb_own_get_from_pown with "Hγp●") as "#Hγp◯". iFrame "#".
    - done. }

  repeat iExists _. iFrame "∗#%".
Qed.

Lemma PointedBy_PBPersist_agree γr γn links links' :
  PointedBy γr γn links PBPersist -∗ PointedBy γr γn links' PBPersist -∗ ⌜ links = links' ⌝.
Proof.
  iIntros "#PB1 #PB2". rewrite PointedBy_eq.
  iDestruct "PB1" as (?????) "(%Hγr & γn↪ & NInfo & %LASTp & Hγp● & _)".
  iDestruct "PB2" as (?????) "(%Hγr' & γn↪' & NInfo' & %LASTp' & Hγp●' & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iDestruct (mono_list_auth_pown_agree with "Hγp● Hγp●'") as %<-. done.
Qed.

Lemma PointedBy_PBOwn_PBSnap_valid γr γn links links' :
  PointedBy γr γn links PBOwn -∗ PointedBy γr γn links' PBSnap -∗ ⌜ links' ⊑ links ⌝.
Proof.
  iIntros "PB1 PB2". rewrite PointedBy_eq.
  iDestruct "PB1" as (?????) "(%Hγr & γn↪ & NInfo & %LASTp & Hγp & _)".
  iDestruct "PB2" as (?????) "(%Hγr' & γn↪' & NInfo' & %LASTp' & Hγp' & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iDestruct (mono_list_auth_lb_valid with "Hγp Hγp'") as %[_ ?]. done.
Qed.

Lemma PointedBy_PBPersist_PBSnap_valid γr γn links links' :
  PointedBy γr γn links PBPersist -∗ PointedBy γr γn links' PBSnap -∗ ⌜ links' ⊑ links ⌝.
Proof.
  iIntros "PB1 PB2". rewrite PointedBy_eq.
  iDestruct "PB1" as (?????) "(%Hγr & γn↪ & NInfo & %LASTp & Hγp & _)".
  iDestruct "PB2" as (?????) "(%Hγr' & γn↪' & NInfo' & %LASTp' & Hγp' & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iDestruct (mono_list_auth_pown_lb_valid with "Hγp Hγp'") as %?. done.
Qed.

Lemma PointedBy_PBSnap_valid γr γn links links' :
  PointedBy γr γn links PBSnap -∗ PointedBy γr γn links' PBSnap -∗ ⌜ links ⊑ links' ∨ links' ⊑ links ⌝.
Proof.
  iIntros "PB1 PB2". rewrite PointedBy_eq.
  iDestruct "PB1" as (?????) "(%Hγr & γn↪ & NInfo & %LASTp & Hγp & _)".
  iDestruct "PB2" as (?????) "(%Hγr' & γn↪' & NInfo' & %LASTp' & Hγp' & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iDestruct (mono_list_lb_valid with "Hγp Hγp'") as %?. done.
Qed.

Lemma PBSnap_valid γr γn links links' :
  (PointedBy γr γn links PBOwn ∨ PointedBy γr γn links PBPersist) -∗
  PointedBy γr γn links' PBSnap -∗
  ⌜ links' ⊑ links ⌝.
Proof.
  iIntros "[PB|PB] PBS".
  - iDestruct (PointedBy_PBOwn_PBSnap_valid with "PB PBS") as %?. iPureIntro. done.
  - iDestruct (PointedBy_PBPersist_PBSnap_valid with "PB PBS") as %?. iPureIntro. done.
Qed.

Lemma PointedBy_PBOwn_PBPersist_contra γr γn links links' :
  PointedBy γr γn links PBOwn -∗ PointedBy γr γn links' PBPersist -∗ False.
Proof.
  iIntros "PB1 PB2". rewrite PointedBy_eq.
  iDestruct "PB1" as (?????) "(%Hγr & γn↪ & NInfo & %LASTp & Hγp & _)".
  iDestruct "PB2" as (?????) "(%Hγr' & γn↪' & NInfo' & %LASTp' & Hγp' & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iDestruct (mono_list_auth_own_pown_agree with "Hγp Hγp'") as %[? _]. done.
Qed.

Lemma LinkPointsTo_get γr γn links pbt li :
  li ∈ links →
  PointedBy γr γn links pbt -∗ LinkPointsTo γr li γn.
Proof.
  iIntros (liIN) "PB".
  iDestruct (PointedBy_PBSnap_get with "PB") as "#PB'".
  rewrite PointedBy_eq LinkPointsTo_eq.
  iDestruct "PB'" as (?????) "(%Hγr & γn↪ & NInfo & _ & links◯ & BIG & _)".
  iDestruct (big_sepL_elem_of with "BIG") as "H"; [done|].
  iDestruct "H" as (??) "[li✓eV %EV]".

  repeat iExists _. iFrame "li✓eV". iSplit; last iSplit; last iSplit.
  - rewrite NodeTracked_eq. iExists _. iFrame "NInfo".
  - repeat iExists _. iFrame "γn↪ links◯". done.
  - done.
  - done.
Qed.

Lemma PointedBy_LinkPointsTo γr γn links pbt li :
  pbt ≠ PBSnap →
  PointedBy γr γn links pbt -∗ LinkPointsTo γr li γn -∗ ⌜ li ∈ links ⌝.
Proof.
  iIntros (Hpbt) "PB pts". rewrite PointedBy_eq LinkPointsTo_eq.
  iDestruct "PB" as (?????) "(%Hγr & γn↪ & NInfo & _ & Hγp & _)".
  iDestruct "pts" as (????) "(NT & Snap & %liIN & _)".
  rewrite NodeTracked_eq.
  iDestruct "NT" as (?) "NInfo'".
  iDestruct (ReachableNodeInfo_agree with "NInfo NInfo'") as %[<- <-].
  iDestruct "Snap" as (?????) "(%Hγr' & γn↪' & LB)".
  encode_agree Hγr.
  iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.

  rewrite elem_of_list_lookup in liIN. destruct liIN as [i Hi].
  iDestruct (mono_list_idx_own_get with "LB") as "IDX"; [exact Hi|].

  destruct pbt; try done.
  - iDestruct (mono_list_auth_idx_lookup with "Hγp IDX") as %Hi'.
    iPureIntro. rewrite elem_of_list_lookup. by eexists.
  - iDestruct (mono_list_auth_pown_idx_lookup with "Hγp IDX") as %Hi'.
    iPureIntro. rewrite elem_of_list_lookup. by eexists.
Qed.

Lemma PointedBy_sorted γr γn links :
  PointedBy γr γn links PBSnap -∗
  □ (∀ i j li lj,
    ⌜ links !! i = Some li ∧ links !! j = Some lj ∧ i < j ⌝ -∗
    ShadowedBy γr li lj).
Proof.
  iIntros "PB". rewrite PointedBy_eq.
  iDestruct "PB" as (?????) "(_ & _ & _ & _ & _ & _ & #H)";
  iFrame "H".
Qed.

Lemma ReachableInv_NodeTracked γr γn G n :
  ReachableInv γr G -∗
  NodeTracked γr γn n -∗
  ⌜ γn ∈ G ⌝.
Proof.
  iIntros "RInv #Tn".
  rewrite ReachableInv_eq NodeTracked_eq.
  iDestruct "RInv" as (????) "((%Hγr & %EQG & _) & _ & Hγr●)".
  iDestruct "Tn" as (p) "Tn".
  iDestruct "Tn" as (???) "(%Hγr' & γn↪ & _)".
  encode_agree Hγr.
  iDestruct (ghost_map_lookup with "Hγr● γn↪") as %H.
  iPureIntro. rewrite EQG elem_of_dom H. done.
Qed.

Lemma NodeTracked_agree γr γn n n' :
  NodeTracked γr γn n -∗
  NodeTracked γr γn n' -∗
  ⌜ n = n' ⌝.
Proof.
  rewrite NodeTracked_eq.
  iDestruct 1 as (?) "Tn1".
  iDestruct 1 as (?) "Tn2".
  by iDestruct (ReachableNodeInfo_agree with "Tn1 Tn2") as %[<- <-].
Qed.

Lemma NodeTracked_get_from_OldestPath γr γn p :
  OldestPath γr γn p -∗
  ∃ n, NodeTracked γr γn n.
Proof.
  rewrite OldestPath_eq NodeTracked_eq.
  iDestruct 1 as (?) "N".
  iExists _,_. iFrame "N".
Qed.

Lemma NodeTracked_get_from_PointedBy γr γn links pbt :
  PointedBy γr γn links pbt -∗
  ∃ n, NodeTracked γr γn n.
Proof.
  iIntros "PB".
  rewrite PointedBy_eq NodeTracked_eq.
  iDestruct "PB" as (?????) "(%Hγr & γn↪ & NInfo & _)".
  iExists _,_. iFrame "NInfo".
Qed.

Lemma InitNode_agree γr γn γn' :
  InitNode γr γn -∗
  InitNode γr γn' -∗
  ⌜ γn = γn' ⌝.
Proof.
  iIntros "#Iγr1 #Iγr2". rewrite InitNode_eq.
  iDestruct "Iγr1" as (????) "(%Hγr & Hγi & _)".
  iDestruct "Iγr2" as (????) "(%Hγr' & Hγi' & _)".
  encode_agree Hγr.
  by iCombine "Hγi Hγi'" gives %<-%to_agree_op_inv_L.
Qed.

Lemma OldestPath_get_from_NodeTracked γr γn n :
  NodeTracked γr γn n -∗
  ∃ p, OldestPath γr γn p.
Proof.
  rewrite OldestPath_eq NodeTracked_eq.
  iDestruct 1 as (?) "N".
  iExists _,_. iFrame "N".
Qed.

Lemma OldestPath_get_from_PointedBy γr γn links pbt :
  PointedBy γr γn links pbt -∗
  ∃ p, OldestPath γr γn p.
Proof.
  iIntros "H".
  iDestruct (NodeTracked_get_from_PointedBy with "H") as (?) "H".
  iDestruct (OldestPath_get_from_NodeTracked with "H") as (?) "H".
  iExists _. iFrame "H".
Qed.

Lemma OldestPath_get_from_InitNode γr γn :
  InitNode γr γn -∗
  OldestPath γr γn [].
Proof.
  rewrite InitNode_eq OldestPath_eq.
  iIntros "#Iγr".
  iDestruct "Iγr" as (????) "(%Hγr & Hγi & γn↪)".
  repeat iExists _. iFrame "γn↪". iSplit; [done|]. simpl.
  iSplit; last iSplit; last iSplit. 2: done.
  - iExists _. iFrame "Hγi". done.
  - iIntros (????). des. done.
  - iPureIntro. split_and!; try done. apply NoDup_singleton.
Qed.

Lemma OldestPath_agree γr γn p1 p2 :
  OldestPath γr γn p1 -∗
  OldestPath γr γn p2 -∗
  ⌜ p1 = p2 ⌝.
Proof.
  rewrite OldestPath_eq.
  iDestruct 1 as (?) "OP1".
  iDestruct 1 as (?) "OP2".
  by iDestruct (ReachableNodeInfo_agree with "OP1 OP2") as %[<- <-].
Qed.

Lemma OldestPath_nil_iff γr γn γn' p :
  InitNode γr γn -∗
  OldestPath γr γn' p -∗
  ⌜ p = [] ↔ γn = γn' ⌝.
Proof.
  iIntros "#Iγr #OP". rewrite InitNode_eq OldestPath_eq.
  iDestruct "Iγr" as (????) "(%Hγr & Hγi & γn↪)".
  iDestruct "OP" as (n') "OP".
  iDestruct "OP" as (?? γp') "(%Hγr' & γn'↪ & IInv & _)".
  encode_agree Hγr.
  iDestruct "IInv" as (?) "[Hγi' %EQUIV]".
  iCombine "Hγi Hγi'" gives %<-%to_agree_op_inv_L.
  rewrite EQUIV. done.
Qed.

Lemma OldestPath_nil γr γn γn' :
  OldestPath γr γn [] -∗
  InitNode γr γn' -∗
  ⌜ γn = γn' ⌝.
Proof.
  iIntros "OP Iγr".
  iDestruct (OldestPath_nil_iff with "Iγr OP") as %H.
  iPureIntro. symmetry. by apply H.
Qed.

Lemma OldestPath_partial γr γn p i li :
  p !! i = Some li →
  OldestPath γr γn p -∗
  OldestPath γr li.(node) (take i p).
Proof.
  iIntros (Hli) "#OP". rewrite OldestPath_eq.
  iDestruct "OP" as (n) "H".
  iDestruct "H" as (???) "(%Hγr & γn↪ & IInv & BIG & H1 & H2 & %HNoDup)".

  iDestruct (big_sepL_lookup with "BIG") as "H"; [exact Hli|].
  iDestruct "H" as (n' γp') "[li↪ IInv']".

  iExists n'. repeat iExists _. iFrame "li↪ IInv'". iSplit; [done|].
  iSplitL; last iSplitL; last iSplitL.
  - iApply big_sepL_forall. iIntros (j x Hx).
    rewrite /LinkInOldestPath.
    rewrite lookup_take_Some in Hx. destruct Hx as [Hx LTji].
    rewrite take_take Nat.min_l; [|lia].
    iDestruct (big_sepL_lookup with "BIG") as "H"; [exact Hx|]. iFrame "H".
  - iIntros (j lj lj') "[%Hlj %Hlj']".
    rewrite !lookup_take_Some in Hlj,Hlj'. des. iApply "H1". done.
  - destruct (decide (i = 0)) as [->|NEQi]; [by rewrite take_0|].
    apply lookup_lt_Some in Hli as LTi.
    have [lip Hlip] : is_Some (p !! (i - 1)%nat) by rewrite lookup_lt_is_Some; lia.

    iClear "H2".
    rewrite last_lookup take_length Nat.min_l; [|lia].
    rewrite (_: Init.Nat.pred i = i - 1); [|lia].
    rewrite lookup_take; [|lia]. rewrite Hlip.

    iApply "H1". iPureIntro. split; [exact Hlip|]. rewrite Nat.sub_add; [|lia]. done.
  - iPureIntro. apply NoDup_app. split_and!.
    + apply NoDup_app in HNoDup as [H _].
      rewrite -(take_drop i p) fmap_app in H.
      apply NoDup_app in H as [H _]. done.
    + intros. unfold not. intros. have EQx : x = li.(node) by set_solver. subst x.
      rewrite elem_of_list_lookup in H. destruct H as [j Hj].
      apply NoDup_app in HNoDup as [HNoDup _].

      have Hli' : (node <$> p) !! i = Some li.(node).
      { rewrite list_lookup_fmap Hli. done. }
      have Hj' : (node <$> p) !! j = Some li.(node).
      { rewrite -(take_drop i p) list_lookup_fmap.
        apply lookup_lt_Some in Hj as LTj. rewrite fmap_length in LTj.
        rewrite list_lookup_fmap in Hj.
        rewrite lookup_app_l; [done|]. done. }

      eapply NoDup_lookup in HNoDup as EQ; [|exact Hli'|exact Hj'].
      subst j. apply lookup_lt_Some in Hj.
      rewrite fmap_length take_length in Hj. lia.
    + apply NoDup_singleton.
Qed.

Lemma NodeTracked_get_from_OldestPath' γr γn p i li :
  p !! i = Some li →
  OldestPath γr γn p -∗
  ∃ n, NodeTracked γr li.(node) n.
Proof.
  iIntros (Hli) "#OP".
  iDestruct (OldestPath_partial with "OP") as "OP'"; [done|].
  iApply NodeTracked_get_from_OldestPath. iFrame "OP'".
Qed.

Lemma OldestPath_chained γr γn γn' p links pbt li :
  links !! 0 = Some li →
  li.(node) = γn →
  OldestPath γr γn p -∗
  PointedBy γr γn' links pbt -∗
  OldestPath γr γn' (p ++ [li]).
Proof.
  iIntros (Hli EQγn) "#OP γn'←". subst γn.

  rewrite PointedBy_eq.
  iDestruct "γn'←" as (???? p') "(%Hγr & #γn'↪ & #OP' & %LASTp' & _)".
  rewrite Hli in LASTp'. symmetry in LASTp'.
  rewrite last_lookup (_: Init.Nat.pred (length p') = length p' - 1) in LASTp'; [|lia].
  iDestruct (OldestPath_partial _ _ p' with "[]") as "OP''".
  { done. } { rewrite OldestPath_eq. iExists _. iFrame "OP'". }

  iDestruct (OldestPath_agree with "OP OP''") as %->.
  rewrite -take_S_r; [|done].
  apply lookup_lt_Some in LASTp' as LT.
  rewrite (take_ge _ (S (length p' - 1))); [|lia].
  rewrite OldestPath_eq. iExists _. iFrame "OP'".
Qed.

Lemma OldestPath_no_cycle γr γn p i i' li li' :
  p !! i = Some li →
  p !! i' = Some li' →
  i ≠ i' →
  li.(node) = li'.(node) →
  OldestPath γr γn p -∗ False.
Proof.
  iIntros (Hli Hli' NEQii' EQlili') "#OP". rewrite OldestPath_eq.
  iDestruct "OP" as (n) "OP".
  iDestruct "OP" as (???) "(%Hγr & γn↪ & _ & _ & _ & _ & %HNoDup)".

  apply NoDup_app in HNoDup as [HNoDup _].
  have Hli'' : (node <$> p) !! i = Some li.(node) by rewrite list_lookup_fmap Hli.
  have Hli''' : (node <$> p) !! i' = Some li'.(node) by rewrite list_lookup_fmap Hli'.
  rewrite -EQlili' in Hli'''.

  by eapply NoDup_lookup in HNoDup as EQ; [|exact Hli''|exact Hli'''].
Qed.

Lemma OldestPath_no_cycle' γr γn p li :
  li ∈ p →
  li.(node) = γn →
  OldestPath γr γn p -∗ False.
Proof.
  iIntros (liIN EQγn) "#OP". rewrite OldestPath_eq.
  iDestruct "OP" as (n) "OP".
  iDestruct "OP" as (???) "(%Hγr & γn↪ & _ & _ & _ & _ & %HNoDup)".

  apply NoDup_app in HNoDup as (_ & HNoDup & _).
  have liIN' : li.(node) ∈ node <$> p.
  { rewrite elem_of_list_lookup in liIN. des.
    rewrite elem_of_list_lookup. exists i. rewrite list_lookup_fmap liIN. done. }
  apply HNoDup in liIN'. rewrite -EQγn in liIN'. set_solver.
Qed.

Lemma OldestPath_wf γr γn p :
  OldestPath γr γn p -∗
  match last p with
  | None => emp
  | Some li => PathConsistency γr p ∗ LinkPointsTo γr li γn
  end.
Proof.
  iIntros "#OP". rewrite OldestPath_eq.
  iPoseProof "OP" as (n) "H".
  iDestruct "H" as (???) "(%Hγr & γn↪ & IInv & BIG & Hp & LAST & %HNoDup)".
  destruct (last p) as [lif|] eqn:Heq; [|done].
  iDestruct "LAST" as (?) "(H1 & %Hlif & H2)".
  (* iDestruct "LAST" as "[IDX (%& H1 & H2)]". *)
  iSplit; first iSplit.
  - have [lih Hlih] : is_Some (p !! 0) by destruct p.
    iExists _. iSplit; [done|].
    iDestruct (big_sepL_lookup with "BIG") as "H"; [exact Hlih|].
    iDestruct "H" as (n' γp') "[lih↪ IInv']".

    rewrite InitNode_eq take_0.
    iDestruct "IInv'" as (?) "[Hγi %EQγni]".
    have EQγni' : γni = lih.(node) by symmetry;apply EQγni. subst γni. clear EQγni.
    repeat iExists _. iFrame "Hγi lih↪". done.
  - iIntros (i li1 li2) "[%Hli1 %Hli2]".
    iDestruct ("Hp" $! i li1 li2 with "[]") as (links') "(H3 & %Hli1' & H4)"; [done|].
    rewrite LinkPointsTo_eq.
    iDestruct "H4" as (?? γp' n' p' eV tval) "(%Hγr' & li2↪ & lif✓eV & %EV)".
    encode_agree Hγr.

    rewrite -OldestPath_eq.
    iDestruct (OldestPath_partial with "OP") as "OP'"; [exact Hli2|].
    rewrite OldestPath_eq. iDestruct "OP'" as (?) "OP'".

    iAssert (⌜ n0 = n' ∧ p' = take (i + 1) p ⌝)%I with "[]" as %[-> ->].
    { iDestruct "OP'" as (???) "(%Hγr' & li2↪' & _)". encode_agree Hγr.
      iDestruct (ghost_map_elem_agree with "li2↪ li2↪'") as %[[<- ->]%pair_inj <-]%pair_inj. done. }

    repeat iExists _. iFrame "lif✓eV H3". iSplit; last iSplit.
    + rewrite NodeTracked_eq. iExists _. iFrame "OP'".
    + iPureIntro. rewrite elem_of_list_lookup. by eexists.
    + done.
  - rewrite LinkPointsTo_eq.
    iDestruct "H2" as (?? γp' n' p' eV tval) "(%Hγr' & γn↪' & lif✓eV & %EV)".
    encode_agree Hγr.
    iDestruct (ghost_map_elem_agree with "γn↪ γn↪'") as %[[<- <-]%pair_inj <-]%pair_inj.

    iDestruct "OP" as (?) "Tn".
    iAssert (⌜ n0 = n ⌝)%I with "[]" as %->.
    { iDestruct "Tn" as (???) "(%Hγr' & γn↪'' & _)". encode_agree Hγr.
      iDestruct (ghost_map_elem_agree with "γn↪ γn↪''") as %[[<- _]%pair_inj <-]%pair_inj. done. }

    repeat iExists _. iFrame "lif✓eV H1". iSplit.
    + rewrite NodeTracked_eq. iExists _. iFrame "Tn".
    + iPureIntro. split; [|done]. rewrite elem_of_list_lookup. by eexists.
Qed.

Lemma LinkPointsTo_wf γr li1 γn :
  LinkPointsTo γr li1 γn -∗
  ∃ eVl n t,
    OmoEinfo li1.(node) li1.(eid) eVl ∗
    NodeTracked γr γn n ∗
    ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ t) ⌝.
Proof.
  rewrite LinkPointsTo_eq.
  iDestruct 1 as (????) "(#Tn & #links◯ & %li1IN & #li1✓eV & %EV)".
  repeat iExists _. iFrame "#". done.
Qed.

Lemma PathConsistency_mono γr p p' :
  p' ⊑ p →
  p' ≠ [] →
  PathConsistency γr p -∗
  PathConsistency γr p'.
Proof.
  iIntros (LEp'p Np') "[#H1 #H2]". iSplit.
  -  iDestruct "H1" as (?) "[%Hli Iγr]".
    iExists li. iFrame "Iγr". iPureIntro. eapply prefix_lookup_inv; try done.
    by destruct p'.
  - iIntros (i li1 li2) "[%Hli1 %Hli2]".
    eapply prefix_lookup_Some in Hli1; [|done].
    eapply prefix_lookup_Some in Hli2; [|done].
    iApply "H2". done.
Qed.

Lemma PathConsistency_snoc γr p li lif :
  last p = Some lif →
  PathConsistency γr p -∗
  LinkPointsTo γr lif li.(node) -∗
  PathConsistency γr (p ++ [li]).
Proof.
  iIntros (Hlif) "[#H1 #H2] #lif↦ₗli". iSplit.
  - iDestruct "H1" as (li') "[%Hli' #Iγr]". apply lookup_lt_Some in Hli' as LT.
    iExists li'. iFrame "Iγr". iPureIntro. rewrite lookup_app_l; [done|lia].
  - iIntros (i li1 li2) "[%Hli1 %Hli2]".
    apply lookup_lt_Some in Hli2 as LTSi. rewrite app_length /= in LTSi.
    destruct (decide (i = length p - 1)) as [->|NEQi].
    + rewrite lookup_app_l in Hli1; [|lia].
      rewrite Nat.sub_add in Hli2; [|lia].
      rewrite lookup_app_1_eq in Hli2. inversion Hli2. subst li2. clear Hli2.
      rewrite last_lookup (_: Init.Nat.pred (length p) = length p - 1) in Hlif; [|lia].
      rewrite Hlif in Hli1. inversion Hli1. subst li1. clear Hli1. iFrame "lif↦ₗli".
    + rewrite !lookup_app_l in Hli1,Hli2; [|lia..].
      iApply "H2". done.
Qed.

Lemma PathConsistency_get_from_OldestPath γr γn p li :
  li.(node) = γn →
  OldestPath γr γn p -∗
  PathConsistency γr (p ++ [li]).
Proof.
  iIntros (EQγn) "#OP".
  destruct (decide (p = [])) as [->|NEQp].
  - simplify_list_eq. iSplitL.
    + iExists li. iSplit; [done|].
      rewrite OldestPath_eq InitNode_eq.
      iDestruct "OP" as (n) "H".
      iDestruct "H" as (???) "(%Hγr & li↪ & IInv & _)".
      iDestruct "IInv" as (?) "[Hγi %EQγni]".
      have EQγni' : γni = li.(node) by symmetry;apply EQγni.
      subst γni. clear EQγni.
      repeat iExists _. iFrame "li↪ Hγi". done.
    + iIntros (???) "[%H1 %H2]". destruct i; [|done]. done.
  - iDestruct (OldestPath_wf with "OP") as "H".
    have [lif Hlif] : is_Some (last p) by rewrite last_is_Some.
    rewrite Hlif. iDestruct "H" as "[H1 H2]".
    iApply (PathConsistency_snoc with "H1 []"); [done|].
    rewrite -EQγn. iFrame "H2".
Qed.

Lemma PathConsistency_get_from_OldestPath' γr γn p :
  p ≠ [] →
  OldestPath γr γn p -∗
  PathConsistency γr p.
Proof.
  iIntros (Np) "#OP".
  have [lif Hlif] : is_Some (last p) by rewrite last_is_Some.
  iDestruct (OldestPath_wf with "OP") as "H".
  rewrite Hlif. iDestruct "H" as "[H _]". done.
Qed.

(******** Properties of ShadowedBy ********)

Lemma ShadowedBy_irrefl γr li :
  ShadowedBy γr li li -∗ False.
Proof.
  iDestruct 1 as (op) "[#OP #LTcond]".
  iDestruct (PathConsistency_get_from_OldestPath _ _ _ li with "OP") as "PATH✓"; [done|].
  iDestruct ("LTcond" with "[] PATH✓") as "LTcond'"; [by rewrite last_snoc|].
  iDestruct "LTcond'" as (?? li1 li2) "[(%Hi & %Hj & %EQli1li2) LT]".
  apply lookup_lt_Some in Hi as LTi. apply lookup_lt_Some in Hj as LTj.
  rewrite !app_length /= in LTi,LTj.

  have [LTij|[EQij|LTji]] : i < j ∨ i = j ∨ j < i by lia.
  - rewrite lookup_app_l in Hi; [|lia].
    destruct (decide (j = length op)) as [->|NEQj].
    + rewrite lookup_app_1_eq in Hj. inversion Hj. subst li2. clear Hj.
      iDestruct (OldestPath_no_cycle' with "OP") as %?.
      { rewrite elem_of_list_lookup. exists i. done. } { done. } done.
    + rewrite lookup_app_1_ne in Hj; [|done].
      iDestruct (OldestPath_no_cycle with "OP") as %?.
      { exact Hi. } { exact Hj. } { lia. } { done. } done.
  - subst j. rewrite Hi in Hj. inversion Hj. subst li2. clear Hj.
    by iDestruct (OmoLt_irrefl with "LT") as %?.
  - rewrite lookup_app_l in Hj; [|lia].
    destruct (decide (i = length op)) as [->|NEQj].
    + rewrite lookup_app_1_eq in Hi. inversion Hi. subst li1. clear Hi.
      iDestruct (OldestPath_no_cycle' with "OP") as %?.
      { rewrite elem_of_list_lookup. exists j. done. } { done. } done.
    + rewrite lookup_app_1_ne in Hi; [|done].
      iDestruct (OldestPath_no_cycle with "OP") as %?.
      { exact Hi. } { exact Hj. } { lia. } { done. } done.
Qed.

Lemma ShadowedBy_trans γr li1 li2 li3 :
  ShadowedBy γr li1 li2 -∗
  ShadowedBy γr li2 li3 -∗
  ShadowedBy γr li1 li3.
Proof.
  iIntros "#SB1 #SB2".

  iDestruct "SB1" as (op1) "[OP1 #LTcond1]".
  iDestruct "SB2" as (op2) "[OP2 #LTcond2]".
  iExists _. iFrame "OP2". iModIntro.
  iIntros (p1) "%LASTp1 #p1✓".
  iDestruct ("LTcond1" with "[] p1✓") as "LTcond1'"; [done|].
  iDestruct "LTcond1'" as (i j li lj) "[(%Hi & %Hj & %EQlilj) LTlilj]".

  iDestruct (PathConsistency_get_from_OldestPath _ _ _ li2 with "OP1") as "PATH✓"; [done|].
  iDestruct ("LTcond2" with "[] PATH✓") as "LTcond2'"; [by rewrite last_snoc|].
  iDestruct "LTcond2'" as (j' k lj' lk) "[(%Hj' & %Hk & %EQlj'lk) LTlj'lk]".

  apply lookup_lt_Some in Hi as LTi.
  apply lookup_lt_Some in Hj as LTj.
  apply lookup_lt_Some in Hj' as LTj'.
  apply lookup_lt_Some in Hk as LTk.
  rewrite !app_length /= in LTj,LTj',LTk.

  iAssert (OldestPath γr lj'.(node) (take j' op1))%I with "[]" as "OPlj'".
  { destruct (decide (j' = length op1)) as [->|NEQj'].
    - rewrite lookup_app_1_eq in Hj'. inversion Hj'. subst lj'. clear Hj'.
      rewrite take_ge; [|lia]. iFrame "OP1".
    - rewrite lookup_app_1_ne in Hj'; [|done].
      iApply (OldestPath_partial with "OP1"). done. }

  iAssert (OldestPath γr lk.(node) (take k op2))%I with "[]" as "OPlk".
  { destruct (decide (k = length op2)) as [->|NEQk].
    - rewrite lookup_app_1_eq in Hk. inversion Hk. subst lk. clear Hk.
      rewrite (take_ge op2); [|lia]. iFrame "OP2".
    - rewrite lookup_app_1_ne in Hk; [|done].
      iApply (OldestPath_partial with "OP2"). done. }

  rewrite EQlj'lk. iDestruct (OldestPath_agree with "OPlj' OPlk") as %EQop.
  apply (f_equal length) in EQop as EQlenOP.
  rewrite !take_length Nat.min_l in EQlenOP; [|lia]. rewrite Nat.min_l in EQlenOP; [|lia]. subst j'.

  (* Case analysis1 : whether `lj` is placed before `lj'` or not *)
  destruct (le_lt_dec j k) as [LEjk|LTkj].
  - (* Case1: j ≤ k -> in this case, `k` is the intersection point between p1 and op2 *)
    destruct (decide (j = k)) as [<-|NEQjk].
    + rewrite Hj in Hj'. inversion Hj'. subst lj'. clear Hj'.
      iExists i,j,li,lk. rewrite -EQlj'lk -EQlilj.
      iDestruct (OmoLt_trans with "LTlilj LTlj'lk") as "LTlilk".
      iFrame "LTlilk". done.
    + apply (f_equal ((!!) j)) in EQop as Hj''.
      rewrite lookup_take in Hj''; [|lia].
      rewrite lookup_app_l in Hj; [|lia].
      rewrite Hj in Hj''. symmetry in Hj''.
      rewrite lookup_take_Some in Hj''. destruct Hj'' as [Hj'' LTjk].

      iExists i,j,li,lj. iFrame "LTlilj".
      iPureIntro. split_and!; try done. rewrite lookup_app_l; [done|]. lia.
  - (* Case2: k < j -> find another intersection point between p2 and op2 *)
    (*                 and we'll show that such point lies on p1 *)
    set p2 := take i p1 ++ drop j (op1 ++ [li2]).
    iAssert (PathConsistency γr p2)%I with "[]" as "p2✓".
    { destruct (decide (i = 0)) as [->|NEQi].
      - iDestruct "p1✓" as "[H _]".
        iDestruct "H" as (?) "[%Hi' Iγr]".
        rewrite Hi in Hi'. inversion Hi'. subst li0. clear Hi'.

        destruct (decide (j = 0)) as [->|NEQj].
        { subst p2. rewrite take_0 drop_0. simplify_list_eq. iFrame "#". }

        iDestruct "PATH✓" as "[H _]".
        iDestruct "H" as (?) "[%Hj'' Iγr']".
        iDestruct (InitNode_agree with "Iγr Iγr'") as %EQinit.
        rewrite lookup_app_l in Hj''; [|lia].

        destruct (decide (j = length op1)) as [->|NEQj'].
        + rewrite lookup_app_1_eq in Hj. inversion Hj. subst lj. clear Hj.
          iDestruct (OldestPath_no_cycle' with "OP1") as %?.
          { rewrite elem_of_list_lookup. exists 0. done. } { rewrite -EQinit. done. } done.
        + rewrite lookup_app_1_ne in Hj; [|done].
          iDestruct (OldestPath_no_cycle with "OP1") as %?.
          { exact Hj. } { exact Hj''. } { done. } { rewrite -EQinit. done. } done.
      - iSplit.
        + iDestruct "p1✓" as "[H _]". iDestruct "H" as (lii) "[%Hlii Hγi]".
          iExists lii. iFrame "Hγi". iPureIntro. subst p2.
          rewrite lookup_app_l; [|rewrite take_length;lia].
          rewrite lookup_take_Some. split; [done|lia].
        + iIntros (x lix lix') "[%Hx %Hx']".
          apply lookup_lt_Some in Hx' as LTSx. subst p2.
          rewrite app_length in LTSx.
          rewrite take_length Nat.min_l in LTSx; [|lia].
          rewrite drop_length app_length /= in LTSx.
          have [LTx|[EQx|LEx]] : x < i - 1 ∨ x = i - 1 ∨ i ≤ x by lia.
          * rewrite lookup_app_l in Hx; [|rewrite take_length;lia].
            rewrite lookup_app_l in Hx'; [|rewrite take_length;lia].
            rewrite !lookup_take_Some in Hx,Hx'. destruct Hx as [Hx _]. destruct Hx' as [Hx' _].

            iDestruct "p1✓" as "[_ CON]". iApply "CON". done.
          * subst x. rewrite Nat.sub_add in Hx'; [|lia].
            rewrite lookup_app_l in Hx; [|rewrite take_length;lia].
            rewrite lookup_take_Some in Hx. destruct Hx as [Hx _].
            rewrite lookup_app_r in Hx'; [|rewrite take_length;lia].
            rewrite take_length Nat.min_l in Hx'; [|lia]. rewrite (_: i - i = 0) in Hx'; [|lia].
            rewrite lookup_drop Nat.add_0_r Hj in Hx'. inversion Hx'. subst lix'. clear Hx'.

            iDestruct "p1✓" as "[_ CON1]".
            iDestruct ("CON1" $! (i - 1) lix li with "[]") as "PTS".
            { iPureIntro. split; [done|]. rewrite Nat.sub_add; [|lia]. done. }
            rewrite -EQlilj. iFrame "PTS".
          * rewrite lookup_app_r in Hx; [|rewrite take_length;lia].
            rewrite lookup_app_r in Hx'; [|rewrite take_length;lia].
            rewrite !lookup_drop in Hx,Hx'.
            rewrite !take_length !Nat.min_l in Hx,Hx'; [|lia].
            rewrite (_: j + (x + 1 - i) = (j + (x - i)) + 1) in Hx'; [|lia].

            iDestruct "PATH✓" as "[_ CON]".
            iApply "CON". done. }

    iDestruct ("LTcond2" with "[] p2✓") as "LTcond".
    { iPureIntro. rewrite last_app last_lookup.
      rewrite (_: Init.Nat.pred (length (drop j (op1 ++ [li2]))) = length (drop j (op1 ++ [li2])) - 1); [|lia].
      rewrite drop_length app_length /= (_: length op1 + 1 - j - 1 = length op1 - j); [|lia].
      rewrite lookup_drop (_: j + (length op1 - j) = length op1); [|lia].
      rewrite lookup_app_1_eq. done. }
    iDestruct "LTcond" as (x y lx ly) "[(%Hx & %Hy & %EQlxly) LTlxly]".

    (* Now prove that intersection point between `p2` and `op2` should also exist on `p1` *)
    apply lookup_lt_Some in Hx as LTx. apply lookup_lt_Some in Hy as LTy.
    rewrite app_length /= in LTy. subst p2.
    rewrite app_length take_length Nat.min_l in LTx; [|lia].
    rewrite drop_length app_length /= in LTx.

    destruct (le_lt_dec i x) as [LEix|LTxi].
    { (** If the intersection between `p2` and `op2` does not happen on `p1`,
          then it's contradiction *)
      rewrite lookup_app_r in Hx; [|rewrite take_length;lia].
      rewrite lookup_drop take_length Nat.min_l in Hx; [|lia].

      iAssert (OldestPath γr lx.(node) (take (j + (x - i)) op1))%I with "[]" as "OPlx".
      { destruct (decide (j + (x - i) = length op1)) as [EQ|NEQ].
        - rewrite EQ lookup_app_1_eq in Hx. inversion Hx. subst lx. clear Hx.
          rewrite (take_ge op1 (j + (x - i))); [|lia]. iFrame "OP1".
        - rewrite lookup_app_1_ne in Hx; [|done].
          iApply (OldestPath_partial with "OP1"). done. }

      iAssert (OldestPath γr ly.(node) (take y op2))%I with "[]" as "OPly".
      { destruct (decide (y = length op2)) as [->|NEQk].
        - rewrite lookup_app_1_eq in Hy. inversion Hy. subst ly. clear Hy.
          rewrite (take_ge op2 (length op2)); [|lia]. iFrame "OP2".
        - rewrite lookup_app_1_ne in Hy; [|done].
          iApply (OldestPath_partial with "OP2"). done. }

      rewrite -EQlxly.
      iDestruct (OldestPath_agree with "OPlx OPly") as %EQop'.
      rewrite lookup_app_l in Hj'; [|lia].
      apply (f_equal ((!!) k)) in EQop' as Hj''.
      rewrite lookup_take in Hj''; [|lia].
      rewrite Hj' in Hj''. symmetry in Hj''.
      rewrite lookup_take_Some in Hj''. destruct Hj'' as [Hj'' LTky].
      rewrite lookup_app_l in Hk; [|lia].
      rewrite Hk in Hj''. inversion Hj''. subst lj'. clear Hj''.

      by iDestruct (OmoLt_irrefl with "LTlj'lk") as %?. }

    rewrite lookup_app_l in Hx; [|rewrite take_length;lia].
    rewrite lookup_take_Some in Hx. destruct Hx as [Hx _].
    iExists x,y,lx,ly. iFrame "LTlxly". done.
Qed.

(******** Shadowing rules ********)

(** When inserting a new node `n_3`,
  ┌─────┐   e1    ┌─────┐
  │ n_1 ├────────►│ n_2 │
  └──┬──┘         └─────┘
     │    ┌─────┐    ▲
     └───►│ n_3 ├────┘
    e2    └─────┘    e3

  1. `e1 shadowed-by e2` can be obtained by `ShadowedBy_overwrite`.
  2. `e1 shadowed-by e3` can be obtained by `ShadowedBy_insert`.

    When detaching a chain of nodes,
  ┌─────┐   e1    ┌─────┐   e2    ┌─────┐
  │ n_1 ├────────►│ n_2 ├────────►│ n_3 │
  └──┬──┘         └─────┘         └─────┘
     │                               ▲
     └───────────────────────────────┘
                     e3

  1. `e1 shadowed-by e3` can be obtained by `ShadowedBy_overwrite`.
  2. `e2 shadowed-by e3` can be obtained by `ShadowedBy_detach`.
*)
Lemma ShadowedBy_overwrite γr γn e1 e2 n :
  NodeTracked γr γn n -∗
  OmoLt γn e1 e2 -∗
  ShadowedBy γr (Link γn e1) (Link γn e2).
Proof.
  iIntros "#Tn #e1<e2".
  iDestruct (OldestPath_get_from_NodeTracked with "Tn") as (pn) "OPn".
  iExists _. iFrame "OPn". iModIntro.

  iIntros (p1) "%LASTp1 #p1✓".
  rewrite last_lookup in LASTp1.
  iExists _,(length pn),_,_. iSplit.
  { iPureIntro. rewrite lookup_app_1_eq. split_and!; try done. }
  iFrame "e1<e2".
Qed.

Lemma ShadowedBy_insert γr li1 li2 li3 links pbt :
  links !! 0 = Some li2 →
  ShadowedBy γr li1 li2 -∗
  PointedBy γr li3.(node) links pbt -∗
  ShadowedBy γr li1 li3.
Proof.
  iIntros (linksli2) "#SB li3←".
  iDestruct (PointedBy_PBSnap_get with "li3←") as "#li3←◯".
  iDestruct "SB" as (opl2) "[OPl2 #LTcond]".
  iDestruct (OldestPath_get_from_PointedBy with "li3←") as (opl3) "#OPl3".
  iExists _. iFrame "OPl3". iModIntro.

  iIntros (p1) "%LASTp1 #p1✓".
  iDestruct (OldestPath_chained with "OPl2 li3←◯") as "OPl3'"; [done|done|].
  iDestruct (OldestPath_agree with "OPl3 OPl3'") as %->.

  iDestruct ("LTcond" with "[] p1✓") as "H"; [done|].
  iDestruct "H" as (?? li lj) "[(%Hi & %Hj & %EQlilj) LT]".
  iExists i,j,li,lj. iFrame "LT". iPureIntro. split_and!; try done.
  apply lookup_lt_Some in Hj as LTj.
  rewrite lookup_app_l; [|lia]. done.
Qed.

Lemma ShadowedBy_detach γr li1 li2 li3 links :
  last links = Some li1 →
  ShadowedBy γr li1 li3 -∗
  PointedBy γr li2.(node) links PBPersist -∗ (* `li2.(node)` should be already detached *)
  ShadowedBy γr li2 li3.
Proof.
  iIntros (LASTlinks) "#SB #PB".
  iDestruct "SB" as (opl3) "[OPl3 #LTcond]".
  iExists _. iFrame "OPl3". iModIntro.
  iIntros (p1) "%LASTp1 #p1✓".

  rewrite last_lookup (_: Init.Nat.pred (length p1) = length p1 - 1) in LASTp1; [|lia].
  apply lookup_lt_Some in LASTp1 as LT1.

  (* Prove the existence of prior edge of `li2` *)
  destruct (decide (length p1 = 1)) as [EQlenp1|NEQlenp1].
  { rewrite EQlenp1 /= in LASTp1.
    iDestruct "p1✓" as "[(%& %Hp1li & Iγl) _]".
    rewrite LASTp1 in Hp1li. inversion Hp1li. subst li. clear Hp1li.

    rewrite PointedBy_eq.
    iDestruct "PB" as (?????) "(%Hγr & li2↪ & NInfo & %LASTp & links● & _)".
    iDestruct "NInfo" as (???) "(%Hγr' & li2↪' & IInv & _)".
    encode_agree Hγr.
    iDestruct (ghost_map_elem_agree with "li2↪ li2↪'") as %[_ <-]%pair_inj.
    iDestruct "IInv" as (?) "[Hγi %EQγni]".
    rewrite InitNode_eq.
    iDestruct "Iγl" as (????) "(%Hγr' & Hγi' & li2↪'')".
    encode_agree Hγr.
    iDestruct (ghost_map_elem_agree with "li2↪ li2↪''") as %[[<- ->]%pair_inj <-]%pair_inj.

    simpl in LASTp. destruct links; [|done]. done. }

  have [li2p Hli2p] : is_Some (p1 !! (length p1 - 2)) by rewrite lookup_lt_is_Some; lia.

  (* Prove that `li2p` is one of the edge tracked by `PointedBy` resource *)
  iAssert (⌜ li2p ∈ links ⌝)%I with "[]" as %li2pIN.
  { iDestruct "p1✓" as "[_ CON]".
    iDestruct ("CON" $! (length p1 - 2) li2p li2 with "[]") as "li2p↦ₗli2".
    { iPureIntro. split; [done|]. rewrite (_: length p1 - 2 + 1 = length p1 - 1); [done|lia]. }

    rewrite LinkPointsTo_eq PointedBy_eq.
    iDestruct "li2p↦ₗli2" as (? links' ??) "(Tli2 & #links'◯ & %li2pIN & li2p✓eV & %EV)".
    iDestruct "PB" as (?????) "(%Hγr & li2↪ & _ & _ & links● & _)".
    iDestruct "links'◯" as (?????) "(%Hγr' & li2↪' & links'◯)".
    encode_agree Hγr.
    iDestruct (ghost_map_elem_agree with "li2↪ li2↪'") as %[[<- <-]%pair_inj <-]%pair_inj.
    iDestruct (mono_list_auth_pown_lb_valid with "links● links'◯") as %PRE.

    rewrite elem_of_list_lookup in li2pIN. des.
    eapply prefix_lookup_Some in li2pIN; [|done].
    iPureIntro. rewrite elem_of_list_lookup. by eexists. }

  rewrite elem_of_list_lookup in li2pIN. destruct li2pIN as [idx2p Hidx2p].
  apply lookup_lt_Some in Hidx2p as LTidx2p.
  rewrite last_lookup (_: Init.Nat.pred (length links) = length links - 1) in LASTlinks; [|lia].
  apply lookup_lt_Some in LASTlinks as LTlinks.

  iDestruct (PathConsistency_mono _ _ (take (length p1 - 1) p1) with "p1✓") as "p1✓'".
  { apply prefix_take. }
  { unfold not. intros H. apply (f_equal length) in H.
    rewrite take_length /= in H. lia. }

  (* Case analysis: whether `li2p` is the last edge in `links` or not *)
  destruct (decide (idx2p = length links - 1)) as [->|NEQidx2p].
  - (** Case1: `li2p` is the last edge in the `links`
        -> use `ShadowedBy γr li1 li3` to immediately get the conclusion *)
    rewrite LASTlinks in Hidx2p. inversion Hidx2p. subst li2p. clear Hidx2p.
    iDestruct ("LTcond" with "[] p1✓'") as "H".
    { iPureIntro. rewrite last_lookup take_length Nat.min_l; [|lia].
      rewrite (_: Init.Nat.pred (length p1 - 1) = length p1 - 2); [|lia].
      rewrite lookup_take_Some. split; [done|]. lia. }
    iDestruct "H" as (?? li lj) "[(%Hi & %Hj & %EQlilj) LT]".

    iExists i,j,li,lj. iFrame "LT". iPureIntro. split_and!; try done.
    rewrite lookup_take_Some in Hi. destruct Hi as [Hi _]. done.
  - (* Case2: `li2p` is not the last edge in the `links` -> get `ShadowedBy γr li2p li1` and use it *)
    iAssert (ShadowedBy γr li2p li1)%I with "[]" as "SB".
    { rewrite PointedBy_eq.
      iDestruct "PB" as (?????) "(%Hγr & li2↪ & _ & _ & _ & _ & LInv)".
      iDestruct ("LInv" $! idx2p (length links - 1) li2p li1 with "[]") as "SB".
      { iPureIntro. split_and!; try done. lia. }
      iFrame "SB". }

    iDestruct "SB" as (opl1) "[OPl1 #LTcond2]".

    (* First, find intersection point between `p1` and `opl1` *)
    iDestruct ("LTcond2" with "[] p1✓'") as "H".
    { iPureIntro. rewrite last_lookup take_length Nat.min_l; [|lia].
      rewrite lookup_take_Some.
      rewrite (_: Init.Nat.pred (length p1 - 1) = length p1 - 2); [|lia].
      split; [done|]. lia. }
    iDestruct "H" as (i j li lj) "[(%Hi & %Hj & %EQlilj) LTlilj]".

    rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].
    apply lookup_lt_Some in Hj as LTj. rewrite app_length /= in LTj.

    (* Now, find intersection point between `opl1` and `opl3` *)
    iDestruct (PathConsistency_get_from_OldestPath _ _ _ li1 with "OPl1") as "opl1✓"; [done|].
    iDestruct ("LTcond" with "[] opl1✓") as "H"; [by rewrite last_snoc|].
    iDestruct "H" as (j' k lj' lk) "[(%Hj' & %Hk & %EQlj'lk) LTlj'lk]".

    apply lookup_lt_Some in Hj' as LTj'. apply lookup_lt_Some in Hk as LTk.
    rewrite !app_length /= in LTj',LTk.

    iAssert (OldestPath γr lj'.(node) (take j' opl1))%I with "[]" as "OPlj'".
    { destruct (decide (j' = length opl1)) as [->|NEQj'].
      - rewrite lookup_app_1_eq in Hj'. inversion Hj'. subst lj'. clear Hj'.
        rewrite (take_ge opl1 (length opl1)); [|lia]. iFrame "OPl1".
      - rewrite lookup_app_1_ne in Hj'; [|done].
        iApply (OldestPath_partial with "OPl1"). done. }

    iAssert (OldestPath γr lk.(node) (take k opl3))%I with "[]" as "OPlk".
    { destruct (decide (k = length opl3)) as [->|NEQk].
      - rewrite lookup_app_1_eq in Hk. inversion Hk. subst lk. clear Hk.
        rewrite (take_ge opl3 (length opl3)); [|lia]. iFrame "OPl3".
      - rewrite lookup_app_1_ne in Hk; [|done].
        iApply (OldestPath_partial with "OPl3"). done. }

    rewrite EQlj'lk. iDestruct (OldestPath_agree with "OPlj' OPlk") as %EQop.
    apply (f_equal length) in EQop as EQlenOP.
    rewrite !take_length Nat.min_l in EQlenOP; [|lia]. rewrite Nat.min_l in EQlenOP; [|lia]. subst j'.

    (** Then we have two points on `opl1 ++ [li1]`.
        Now perform case analysis on relative ordering between two intersection points on `opl1 ++ [li1]` *)
    destruct (le_lt_dec j k) as [LEjk|LTkj].
    + (* Case1: j ≤ k -> we choose intersection point between `p1` and `opl1` *)
      destruct (decide (j = k)) as [<-|NEQjk].
      * rewrite Hj in Hj'. inversion Hj'. subst lj'. clear Hj'.
        rewrite -EQlj'lk -EQlilj. iDestruct (OmoLt_trans with "LTlilj LTlj'lk") as "LTlilk".
        iExists i,j,li,lk. iFrame "LTlilk".
        iPureIntro. split_and!; try done. rewrite -EQlj'lk. done.
      * apply (f_equal ((!!) j)) in EQop as Hj''.
        rewrite lookup_app_l in Hj; [|lia].
        rewrite lookup_take in Hj''; [|lia]. rewrite Hj in Hj''. symmetry in Hj''.
        rewrite lookup_take_Some in Hj''. destruct Hj'' as [Hj'' LTjk].
        iExists i,j,li,lj. iFrame "LTlilj". iPureIntro. split_and!; try done.
        rewrite lookup_app_l; [done|lia].
    + (* Case2: k < j → find another intersection point between `p1` and `opl3` *)
      set p2 := take i p1 ++ drop j (opl1 ++ [li1]).
      iAssert (PathConsistency γr p2)%I with "[]" as "p2✓".
      { destruct (decide (i = 0)) as [->|NEQi].
        - iDestruct "p1✓" as "[H _]".
          iDestruct "H" as (?) "[%Hi' Iγr]".
          rewrite Hi in Hi'. inversion Hi'. subst li0. clear Hi'.

          destruct (decide (j = 0)) as [->|NEQj].
          { subst p2. rewrite take_0 drop_0. simplify_list_eq. iFrame "#". }

          iDestruct "opl1✓" as "[H _]".
          iDestruct "H" as (?) "[%Hj'' Iγr']".
          iDestruct (InitNode_agree with "Iγr Iγr'") as %EQinit.
          rewrite lookup_app_l in Hj''; [|lia].

          destruct (decide (j = length opl1)) as [->|NEQj'].
          + rewrite lookup_app_1_eq in Hj. inversion Hj. subst lj. clear Hj.
            iDestruct (OldestPath_no_cycle' with "OPl1") as %?.
            { rewrite elem_of_list_lookup. exists 0. done. } { rewrite -EQinit. done. } done.
          + rewrite lookup_app_1_ne in Hj; [|done].
            iDestruct (OldestPath_no_cycle with "OPl1") as %?.
            { exact Hj. } { exact Hj''. } { done. } { rewrite -EQinit. done. } done.
        - iSplit.
          + iDestruct "p1✓" as "[H _]". iDestruct "H" as (lii) "[%Hlii Hγi]".
            iExists lii. iFrame "Hγi". iPureIntro. subst p2.
            rewrite lookup_app_l; [|rewrite take_length;lia].
            rewrite lookup_take_Some. split; [done|lia].
          + iIntros (x lix lix') "[%Hx %Hx']".
            apply lookup_lt_Some in Hx' as LTSx. subst p2.
            rewrite app_length in LTSx.
            rewrite take_length Nat.min_l in LTSx; [|lia].
            rewrite drop_length app_length /= in LTSx.
            have [LTx|[EQx|LEx]] : x < i - 1 ∨ x = i - 1 ∨ i ≤ x by lia.
            * rewrite lookup_app_l in Hx; [|rewrite take_length;lia].
              rewrite lookup_app_l in Hx'; [|rewrite take_length;lia].
              rewrite !lookup_take_Some in Hx,Hx'. destruct Hx as [Hx _]. destruct Hx' as [Hx' _].

              iDestruct "p1✓" as "[_ CON]". iApply "CON". done.
            * subst x. rewrite Nat.sub_add in Hx'; [|lia].
              rewrite lookup_app_l in Hx; [|rewrite take_length;lia].
              rewrite lookup_take_Some in Hx. destruct Hx as [Hx _].
              rewrite lookup_app_r in Hx'; [|rewrite take_length;lia].
              rewrite take_length Nat.min_l in Hx'; [|lia]. rewrite (_: i - i = 0) in Hx'; [|lia].
              rewrite lookup_drop Nat.add_0_r Hj in Hx'. inversion Hx'. subst lix'. clear Hx'.

              iDestruct "p1✓" as "[_ CON1]".
              iDestruct ("CON1" $! (i - 1) lix li with "[]") as "PTS".
              { iPureIntro. split; [done|]. rewrite Nat.sub_add; [|lia]. done. }
              rewrite -EQlilj. iFrame "PTS".
            * rewrite lookup_app_r in Hx; [|rewrite take_length;lia].
              rewrite lookup_app_r in Hx'; [|rewrite take_length;lia].
              rewrite !lookup_drop in Hx,Hx'.
              rewrite !take_length !Nat.min_l in Hx,Hx'; [|lia].
              rewrite (_: j + (x + 1 - i) = (j + (x - i)) + 1) in Hx'; [|lia].

              iDestruct "opl1✓" as "[_ CON]".
              iApply "CON". done. }

      iDestruct ("LTcond" with "[] p2✓") as "H".
      { iPureIntro. rewrite last_app last_lookup.
        rewrite (_: Init.Nat.pred (length (drop j (opl1 ++ [li1]))) = length (drop j (opl1 ++ [li1])) - 1); [|lia].
        rewrite drop_length app_length /= (_: length opl1 + 1 - j - 1 = length opl1 - j); [|lia].
        rewrite lookup_drop (_: j + (length opl1 - j) = length opl1); [|lia].
        rewrite lookup_app_1_eq. done. }
      iDestruct "H" as (x y lx ly) "[(%Hx & %Hy & %EQlxly) LTlxly]".

      (* Now prove that this new intersection point should also exist on `p1` *)
      apply lookup_lt_Some in Hx as LTx. apply lookup_lt_Some in Hy as LTy.
      rewrite app_length /= in LTy. subst p2.
      rewrite app_length take_length Nat.min_l in LTx; [|lia].
      rewrite drop_length app_length /= in LTx.

      destruct (le_lt_dec i x) as [LEix|LTxi].
      { (** If the new intersection does not happen on `p1`, then it's contradiction *)
        rewrite lookup_app_r in Hx; [|rewrite take_length;lia].
        rewrite lookup_drop take_length Nat.min_l in Hx; [|lia].

        iAssert (OldestPath γr lx.(node) (take (j + (x - i)) opl1))%I with "[]" as "OPlx".
        { destruct (decide (j + (x - i) = length opl1)) as [EQ|NEQ].
          - rewrite EQ lookup_app_1_eq in Hx. inversion Hx. subst lx. clear Hx.
            rewrite (take_ge opl1 (j + (x - i))); [|lia]. iFrame "OPl1".
          - rewrite lookup_app_1_ne in Hx; [|done].
            iApply (OldestPath_partial with "OPl1"). done. }

        iAssert (OldestPath γr ly.(node) (take y opl3))%I with "[]" as "OPly".
        { destruct (decide (y = length opl3)) as [->|NEQk].
          - rewrite lookup_app_1_eq in Hy. inversion Hy. subst ly. clear Hy.
            rewrite (take_ge opl3 (length opl3)); [|lia]. iFrame "OPl3".
          - rewrite lookup_app_1_ne in Hy; [|done].
            iApply (OldestPath_partial with "OPl3"). done. }

        rewrite -EQlxly.
        iDestruct (OldestPath_agree with "OPlx OPly") as %EQop'.
        rewrite lookup_app_l in Hj'; [|lia].
        apply (f_equal ((!!) k)) in EQop' as Hj''.
        rewrite lookup_take in Hj''; [|lia].
        rewrite Hj' in Hj''. symmetry in Hj''.
        rewrite lookup_take_Some in Hj''. destruct Hj'' as [Hj'' LTky].
        rewrite lookup_app_l in Hk; [|lia].
        rewrite Hk in Hj''. inversion Hj''. subst lj'. clear Hj''.

        by iDestruct (OmoLt_irrefl with "LTlj'lk") as %?. }

      rewrite lookup_app_l in Hx; [|rewrite take_length;lia].
      rewrite lookup_take_Some in Hx. destruct Hx as [Hx _].
      iExists x,y,lx,ly. iFrame "LTlxly". done.
Qed.

(******** Main lemmas for a new link ********)

Lemma ReachableInv_alloc n γn :
  ⊢ |==> ∃ γr,
    ReachableInv γr {[ γn ]} ∗ InitNode γr γn ∗ NodeTracked γr γn n ∗ OldestPath γr γn [].
Proof.
  iMod (ghost_map_alloc ∅) as (γm) "[Hγm _]".
  iMod (own_alloc (to_agree γn)) as (γi) "#Hγi"; [done|].
  iMod (mono_list_own_alloc []) as (γp) "[Hγp● #Hγp◯]".

  iMod (ghost_map_insert_persist γn (n, [], γp) with "Hγm") as "[Hγm #γn↪]"; [done|].
  remember (encode (γi, γm)) as γr eqn:Hγr.

  iAssert (ReachableNodeInfo γr γn n [])%I with "[]" as "#NInfo".
  { repeat iExists _.
    iFrame "γn↪". iSplit; [done|]. simpl. iSplitL; last iSplitL; last iSplitL.
    - iExists _. iFrame "Hγi". done.
    - done.
    - iIntros (i li li') "[%Hli %Hli']". by destruct i.
    - iPureIntro. split; [done|]. apply NoDup_singleton. }

  iModIntro. iExists γr. iSplitL; last iSplitL; last iSplitL.
  - rewrite ReachableInv_eq. repeat iExists _. iFrame "Hγm Hγi".
    iPureIntro. split_and!; try done; set_solver.
  - rewrite InitNode_eq. repeat iExists _. iFrame "Hγi γn↪". done.
  - rewrite NodeTracked_eq. iExists _. iFrame "NInfo".
  - rewrite OldestPath_eq. iExists _. iFrame "NInfo".
Qed.

Lemma new_link_to_new_node γn' n' γr γn G e eV p t :
  (* 1. New node `γn'` is fresh in the domain of reachability *)
  ReachableInv γr G -∗ ⌜ γn' ∉ G ⌝ -∗
  (* 2. The new node is connected from existing node `γn` by the edge `Link γn e` *)
  OldestPath γr γn p -∗ OmoEinfo γn e eV -∗ ⌜ (loc_event_msg eV.(type)).1 = #((Some n') &ₜ t) ⌝
  ==∗
  (* New node is inserted in the reachability domain *)
  ReachableInv γr ({[ γn' ]} ∪ G) ∗ NodeTracked γr γn' n' ∗ OldestPath γr γn' (p ++ [Link γn e]) ∗
  (* We get pointed-by-edges assertion for the new node *)
  PointedBy γr γn' [Link γn e] PBOwn ∗ LinkPointsTo γr (Link γn e) γn'.
Proof.
  iIntros "RInv %NINγn' #OP #e✓eV %eVEV".
  rewrite ReachableInv_eq OldestPath_eq.
  iDestruct "RInv" as (????) "((%Hγr & %EQG & %γniIN) & #Hγi & Hγm●)".
  iDestruct "OP" as (n) "NInfo".

  iDestruct "NInfo" as (?? γp) "(%Hγr' & γn↪ & IInv & BIGp & Hp & LASTp & %HNoDup)".
  encode_agree Hγr. subst G.
  iDestruct (ghost_map_lookup with "Hγm● γn↪") as %NMγn.

  iAssert (⌜ ∀ x, x ∈ ((node <$> p) ++ [γn]) → x ∈ dom NM ⌝)%I with "[-]" as %INCL.
  { iIntros (x xIN).
    have [xIN'|xEQ] : x ∈ node <$> p ∨ x = γn by set_solver.
    - rewrite elem_of_list_lookup in xIN'. des.
      apply lookup_lt_Some in xIN' as LTi. rewrite fmap_length in LTi.
      rewrite -lookup_lt_is_Some in LTi. destruct LTi as [[x' y] Hi].
      rewrite list_lookup_fmap Hi in xIN'. inversion xIN'. subst x'. clear xIN'.
      iDestruct (big_sepL_lookup with "BIGp") as "H"; [exact Hi|].
      iDestruct "H" as (nx γpx) "[x↪ _]".
      iDestruct (ghost_map_lookup with "Hγm● x↪") as %NMx.
      iPureIntro. rewrite elem_of_dom NMx. done.
    - subst x. iPureIntro. rewrite elem_of_dom NMγn. done. }

  (* Allocate new ghost resources for the new node *)
  set p' := p ++ [Link γn e].
  iMod (mono_list_own_alloc [Link γn e]) as (γp') "[Hγp'● #Hγp'◯]".
  iMod (ghost_map_insert_persist γn' (n', p', γp') with "Hγm●") as "[Hγm● #γn'↪]".
  { rewrite -not_elem_of_dom. done. }

  iAssert (ReachableNodeInfo γr γn' n' p')%I with "[]" as "NInfo".
  { repeat iExists _. iFrame "γn'↪". iSplit; [done|].
    iSplitL; last iSplitL; last iSplitL; last iSplitL.
    - repeat iExists _. iFrame "Hγi".
      iPureIntro. split; intros H.
      + apply (f_equal length) in H. rewrite app_length /= in H. lia.
      + subst γni. set_solver.
    - iApply big_sepL_snoc. iSplit.
      + iApply (big_sepL_impl with "BIGp"). iModIntro.
        iIntros (i x Hx) "H".

        iDestruct "H" as (nx γpx) "[#x↪ #IInvx]".
        repeat iExists _.
        rewrite (_: take i p' = take i p); last first.
        { rewrite take_app_le; [done|]. apply lookup_lt_Some in Hx. lia. }
        iFrame "x↪ IInvx".
      + repeat iExists _. rewrite take_app_length. iFrame "γn↪ IInv".
    - iIntros (i li li') "[%Hli %Hli']".
      apply lookup_lt_Some in Hli' as LTSi. rewrite app_length /= in LTSi.
      destruct (decide (i = length p - 1)) as [->|NEQi].
      + rewrite lookup_app_l in Hli; [|lia].
        rewrite Nat.sub_add in Hli'; [|lia]. rewrite lookup_app_1_eq in Hli'.
        inversion Hli'. subst li'. clear Hli'.

        rewrite last_lookup (_: Init.Nat.pred (length p) = length p - 1); [|lia].
        rewrite Hli. iFrame "LASTp".
      + rewrite !lookup_app_l in Hli,Hli'; [|lia..].
        iApply "Hp". done.
    - rewrite last_snoc. iExists [Link γn e]. iSplitL; last iSplitL; try done.
      + repeat iExists _. iFrame "γn'↪ Hγp'◯". done.
      + repeat iExists _. iFrame "γn'↪ e✓eV". iPureIntro. done.
    - iPureIntro. rewrite fmap_app /=. apply NoDup_app. split_and!; try done.
      + intros. apply INCL in H.
        unfold not. intros EQx. have EQx' : x = γn' by set_solver. subst x. done.
      + apply NoDup_singleton. }

  iModIntro. iSplitL "Hγm●"; last iSplitR; last iSplitR; last iSplitL.
  - repeat iExists _. iFrame "Hγm● Hγi". iPureIntro. split; [done|]. set_solver.
  - rewrite NodeTracked_eq. iExists p'. iFrame "NInfo".
  - iExists n'. iFrame "NInfo".
  - rewrite PointedBy_eq.
    repeat iExists _. iFrame "γn'↪ NInfo Hγp'●". iSplit; [done|].
    rewrite last_snoc. iSplit; [done|]. iSplit.
    + iApply big_sepL_singleton. repeat iExists _. iFrame "e✓eV". done.
    + iIntros (i i' li li') "(%Hi & %Hi' & %LTii')".
      destruct i,i'; try done. lia.
  - rewrite LinkPointsTo_eq. repeat iExists _. iFrame "e✓eV". iSplit; last iSplit.
    + rewrite NodeTracked_eq. iExists p'. iFrame "NInfo".
    + repeat iExists _. iFrame "γn'↪ Hγp'◯". done.
    + iPureIntro. split; [|done]. set_solver.
Qed.

Lemma new_link_to_existing_node γr γn li li' links n eV tval :
  (* 1: `li'` is the last edge pointing to `γn` *)
  PointedBy γr γn links PBOwn -∗ ⌜ last links = Some li' ⌝ -∗
  (* 2: `li'` is shadowed-by `li` *)
  ShadowedBy γr li' li -∗
  (* 3: `li` is pointing to `γn` *)
  OmoEinfo li.(node) li.(eid) eV -∗ ⌜ (loc_event_msg eV.(type)).1 = #((Some n) &ₜ tval) ⌝ -∗
  NodeTracked γr γn n
  ==∗
  PointedBy γr γn (links ++ [li]) PBOwn ∗ LinkPointsTo γr li γn.
Proof.
  iIntros "PB %LASTli' #SB #e✓eV %eVEV #Tn".
  rewrite NodeTracked_eq PointedBy_eq.
  iDestruct "PB" as (?????) "(%Hγr & #γn↪ & #NInfo & %LASTp & Hγp● & #BIG & #SBlinks)".
  iDestruct "Tn" as (?) "NInfo'".
  iDestruct (ReachableNodeInfo_agree with "NInfo NInfo'") as %[-> <-]. iClear "NInfo'".

  (* Make a ghost update *)
  iMod (mono_list_auth_own_update (links ++ [li]) with "Hγp●") as "[Hγp● #Hγp◯]".
  { by apply prefix_app_r. }

  iModIntro. iSplitL.
  - repeat iExists _. iFrame "γn↪ NInfo Hγp●". iSplit; [done|]. iSplit; last iSplit.
    + iPureIntro. rewrite lookup_app_l; [done|]. destruct links; try done. simpl. lia.
    + iApply big_sepL_snoc. iFrame "BIG".
      repeat iExists _. iFrame "e✓eV". done.
    + iIntros (j j' lj lj') "(%Hj & %Hj' & %LTjj')".
      apply lookup_lt_Some in Hj' as LTj'. rewrite app_length /= in LTj'.
      destruct (decide (j' = length links)) as [->|NEQj'].
      * rewrite lookup_app_1_eq in Hj'. inversion Hj'. subst lj'. clear Hj'.
        rewrite lookup_app_l in Hj; [|lia].
        rewrite last_lookup (_: Init.Nat.pred (length links) = length links - 1) in LASTli'; [|lia].

        destruct (decide (j = length links - 1)) as [->|NEQj].
        -- rewrite Hj in LASTli'. inversion LASTli'. subst lj. clear LASTli'. iFrame "SB".
        -- iDestruct ("SBlinks" $! j (length links - 1) lj li' with "[]") as "SB'".
           { iPureIntro. split_and!; try done. lia. }
           iApply (ShadowedBy_trans with "SB' SB").
      * rewrite !lookup_app_l in Hj,Hj'; [|lia..].
        iApply "SBlinks". done.
  - rewrite LinkPointsTo_eq.
    repeat iExists _. iFrame "e✓eV". iSplitL; last iSplitL.
    + rewrite NodeTracked_eq. iExists _. iFrame "NInfo".
    + repeat iExists _. iFrame "γn↪ Hγp◯". done.
    + iPureIntro. split; [|done]. set_solver.
Qed.

End reachability_base.
