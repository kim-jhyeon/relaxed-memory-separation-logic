From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.algebra Require Import lib.mono_list.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import tactics.
From iris.bi Require Import fractional.

From gpfsl.examples.logic Require Import mono_list.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import map_seq loc_helper.

From stdpp Require Import namespaces.
From gpfsl.logic Require Import logatom.
From gpfsl.examples.omo Require Import omo omo_event omo_history omo_preds append_only_loc.
From gpfsl.examples.omo Require Export reachability_base.

Require Import iris.prelude.options.

Class reachabilityG Σ := ReachabilityG {
  #[local] gmap_seen_link :: ghost_mapG Σ event_id (gset linkT)
}.

Definition reachabilityΣ : gFunctors := #[
  ghost_mapΣ event_id (gset linkT)
].

Global Instance subG_reachabilityΣ {Σ} : subG reachabilityΣ Σ → reachabilityG Σ.
Proof. solve_inG. Qed.

Section reachability.
Context {Σ : gFunctors} `{!noprolG Σ, !atomicG Σ, !omoGeneralG Σ, !appendOnlyLocG Σ}.
Context `{!reachability_baseG Σ, !reachabilityG Σ}.

Local Open Scope nat_scope.

Notation iProp := (iProp Σ).
Notation vProp := (vProp Σ).

(* Observation of a collection of edges `M` *)
(* Note: eView := gset event_id *)
Definition SeenEdges γe (M : eView) : vProp :=
  ∃ M',
    OmoEview γe M' ∗
    [∗ set] e ∈ M,
      (* Allows observation of another event on the same generation (i.e. timestamp) *)
      ∃ e', OmoEq γe e e' ∗ ⌜ e' ∈ M' ⌝.

(* Observation of reference path (oldest path) to a node `γn` *)
Definition SeenRefPath γr γn : vProp :=
  ∃ p,
    OldestPath γr γn p ∗
    [∗ list] li ∈ p, SeenEdges li.(node) {[ li.(eid) ]}.

(* View-dependent persistent resource that gives the meaning of initialization of a node *)
(* Note: `γn` is a unique identifier of a node *)
Definition NodeInit_def (γr γn : gname) : vProp := SeenRefPath γr γn.
Definition NodeInit_aux : seal (@NodeInit_def). Proof. by eexists. Qed.
Definition NodeInit := unseal (@NodeInit_aux).
Definition NodeInit_eq : @NodeInit = _ := seal_eq _.

(* Invariant that controls `OpEdge` relation *)
(* γk: per-key ghost name *)
(* γo: ghost name for each `OpEdgeInv` resource *)
Definition OpEdgeInv_def (γk γo : gname) (ES : gset event_id) : vProp :=
  ∃ (EM : gmap event_id (gset linkT)),
    ⎡ghost_map_auth γo 1 EM⎤ ∗ ⌜ dom EM = ES ⌝ ∗
    [∗ map] e↦LS ∈ EM,
      ⎡e ↪[γo]□ LS⎤ ∗
      [∗ set] li ∈ LS,
        (* For every view `V` which inludes observation of `e`,
            we also observe `li` at the same view `V`. *)
        □ (∀ V, @{V} OmoEview γk {[ e ]} -∗
            @{V} SeenEdges li.(node) {[ li.(eid) ]}).
Definition OpEdgeInv_aux : seal (@OpEdgeInv_def). Proof. by eexists. Qed.
Definition OpEdgeInv := unseal (@OpEdgeInv_aux).
Definition OpEdgeInv_eq : @OpEdgeInv = _ := seal_eq _.

(* Connection of per-key event `e` and edge `li` *)
(* γk: per-key ghost name *)
(* γo: ghost name for each `OpEdgeInv` resource *)
Definition OpEdge_def (γr γk γo : gname) (e : event_id) (li : linkT) : vProp :=
  ∃ p LS,
    OldestPath γr li.(node) p ∗
    ⎡e ↪[γo]□ LS⎤ ∗
    ⌜ list_to_set (li :: p) ⊆ LS ⌝.
Definition OpEdge_aux : seal (@OpEdge_def). Proof. by eexists. Qed.
Definition OpEdge := unseal (@OpEdge_aux).
Definition OpEdge_eq : @OpEdge = _ := seal_eq _.

(** Assertion that `Mn` is large enough to include
    all observations recorded in `OpEdgeInv` by observing per-key events `M` *)
Definition Matched_def (γo γn : gname) (M Mn : eView) : vProp :=
  [∗ set] e ∈ M,
    ∃ LS,
      ⎡e ↪[γo]□ LS⎤ ∗
      ⌜ ∀ li, li ∈ LS → li.(node) = γn → li.(eid) ∈ Mn ⌝.
Definition Matched_aux : seal (@Matched_def). Proof. by eexists. Qed.
Definition Matched := unseal (@Matched_aux).
Definition Matched_eq : @Matched = _ := seal_eq _.

Definition Traversable γo p M : vProp :=
  [∗ list] li ∈ p, ∃ Mn, Matched γo li.(node) M Mn ∗  OmoUB li.(node) Mn li.(eid).

Global Instance NodeInit_timeless γr γn : Timeless (NodeInit γr γn).
Proof. rewrite NodeInit_eq. apply _. Qed.
Global Instance NodeInit_persistent γr γn : Persistent (NodeInit γr γn).
Proof. rewrite NodeInit_eq. apply _. Qed.
Global Instance OpEdgeInv_timeless γk γo ES : Timeless (OpEdgeInv γk γo ES).
Proof. rewrite OpEdgeInv_eq. apply _. Qed.
Global Instance OpEdgeInv_objective γk γo ES : Objective (OpEdgeInv γk γo ES).
Proof. rewrite OpEdgeInv_eq. apply _. Qed.
Global Instance OpEdge_timeless γr γk γo e li : Timeless (OpEdge γr γk γo e li).
Proof. rewrite OpEdge_eq. apply _. Qed.
Global Instance OpEdge_persistent γr γk γo e li : Persistent (OpEdge γr γk γo e li).
Proof. rewrite OpEdge_eq. apply _. Qed.
Global Instance OpEdge_objective γr γk γo e li : Objective (OpEdge γr γk γo e li).
Proof. rewrite OpEdge_eq. apply _. Qed.
Global Instance Matched_timeless γo γn M Mn : Timeless (Matched γo γn M Mn).
Proof. rewrite Matched_eq. apply _. Qed.
Global Instance Matched_persistent γo γn M Mn : Persistent (Matched γo γn M Mn).
Proof. rewrite Matched_eq. apply _. Qed.
Global Instance Matched_objective γo γn M Mn : Objective (Matched γo γn M Mn).
Proof. rewrite Matched_eq. apply _. Qed.

(* Some helper lemmas *)

Lemma SeenEdges_union γn Mn Mn' :
  SeenEdges γn Mn -∗
  SeenEdges γn Mn' -∗
  SeenEdges γn (Mn ∪ Mn').
Proof.
  iIntros "#⊒Mn #⊒Mn'".
  iDestruct "⊒Mn" as (iMn) "[⊒iMn BIGMn]".
  iDestruct "⊒Mn'" as (iMn') "[⊒iMn' BIGMn']".

  iExists (iMn ∪ iMn'). iSplitL.
  { iApply (OmoEview_union with "⊒iMn ⊒iMn'"). }

  iApply big_sepS_forall.
  iIntros (e eMnMn').
  rewrite elem_of_union in eMnMn'.
  destruct eMnMn' as [eMn|eMn'].
  - iDestruct (big_sepS_elem_of with "BIGMn") as "H"; [exact eMn|].
    iDestruct "H" as (?) "[EQ %IN]".
    iExists _. iFrame "EQ". iPureIntro. set_solver.
  - iDestruct (big_sepS_elem_of with "BIGMn'") as "H"; [exact eMn'|].
    iDestruct "H" as (?) "[EQ %IN]".
    iExists _. iFrame "EQ". iPureIntro. set_solver.
Qed.

Lemma SeenRefPath_insert γr γn li eV n t :
  (* 1. Original `SeenRefPath` to `li.(node)` *)
  SeenRefPath γr li.(node) -∗
  (* 2. Observation of the edge `li` *)
  SeenEdges li.(node) {[li.(eid)]} -∗
  (* 3. `li` is pointing to a node `γn` *)
  OmoEinfo li.(node) li.(eid) eV -∗ ⌜ (loc_event_msg eV.(type)).1 = #(Some n &ₜ t) ⌝ -∗ NodeTracked γr γn n -∗
  (* 4. `li` is the first edge in the pointed-by-edges assertion of `γn` *)
  PointedBy γr γn [li] PBSnap -∗
  (* Conclusion: we get `SeenRefPath` of the next node `γn` *)
  SeenRefPath γr γn.
Proof.
  iIntros "#Seen #⊒li #li✓eV %eVEV #T #PB".
  iDestruct "Seen" as (?) "[OP BIGp]".

  iDestruct (OldestPath_chained with "OP PB") as "OP'"; [done|done|].
  iExists _. iFrame "OP'". iApply big_sepL_snoc. iFrame "BIGp ⊒li".
Qed.

(******** Rules built on top of reachability_base.v ********)
(* Main shadowing rules (in reachability_base.v): same as before, omitted *)

Lemma OpEdgeInv_alloc γk :
  ⊢ |==> ∃ γo, OpEdgeInv γk γo ∅.
Proof.
  iMod ghost_map_alloc as (γo) "[Hγo _]".
  iModIntro. iExists _. rewrite OpEdgeInv_eq.
  iExists _. iFrame "Hγo". iSplitL; [iPureIntro; rewrite dom_empty_L; done|].
  iApply big_sepM_empty. done.
Qed.

Lemma InitNode_NodeInit γr γn :
  InitNode γr γn -∗
  NodeInit γr γn.
Proof.
  iIntros "H". iDestruct (OldestPath_get_from_InitNode with "H") as "H".
  rewrite NodeInit_eq. iExists _. iFrame "H". iApply big_sepL_nil. done.
Qed.

Lemma new_link_to_new_node' γn' n' V γr γn G e eV t :
  γn' ∉ G →
  (loc_event_msg eV.(type)).1 = #((Some n') &ₜ t) →
  (* Invariant for reachability domain *)
  ReachableInv γr G -∗
  (* Persistent information on the link `Link γn e` *)
  (* which asserts that this link points to the next node `n'` *)
  OmoEinfo γn e eV -∗
  (* Observation of previous node + link to the new node *)
  @{V} (NodeInit γr γn ∗ SeenEdges γn {[ e ]})
  ==∗
  ReachableInv γr ({[ γn' ]} ∪ G) ∗ NodeTracked γr γn' n' ∗
  @{V} NodeInit γr γn' ∗ (* Observation to the new node *)
  PointedBy γr γn' [Link γn e] PBOwn ∗ LinkPointsTo γr (Link γn e) γn'.
Proof.
  iIntros (NINγn' eVEV) "RInv #e✓eV [#NInit #⊒e]". rewrite NodeInit_eq.
  iDestruct "NInit" as (op) "[OP BIG]". rewrite !view_at_objective_iff.
  iMod (new_link_to_new_node with "RInv [] OP e✓eV []") as "(RInv & #Tn' & #OPn' & PB & #e↦ₗγn')".
  { iPureIntro. exact NINγn'. } { iPureIntro. done. }

  iModIntro. iFrame "RInv PB Tn' e↦ₗγn'".
  iExists _. iFrame "OPn'". rewrite big_sepL_snoc. iFrame "BIG ⊒e".
Qed.

(* When applying rules for atomic operations, we should pass observation of memory operations
   as precise as possible, since if we give too little information on what we've previously observed, then
   the iRC11 semantics allows too many weak behaviors. This rule allows us to easily get
   observation of memory observations precise enough to use shadowed-by relation. *)
Lemma traverse_step_pre γk γo γn ES M Mn :
  M ⊆ ES →
  OpEdgeInv γk γo ES -∗
  (* Observation of per-key events `M` *)
  OmoEview γk M -∗
  (* Initial observation of edges `Mn` *)
  SeenEdges γn Mn -∗
  ∃ Mn',
    (* Then we get updated observation `Mn'` *)
    ⌜ Mn ⊆ Mn' ⌝ ∗
    SeenEdges γn Mn' ∗
    (* that satisfies an invariant in `OpEdgeInv` *)
    Matched γo γn M Mn'.
Proof.
  iIntros (SubMES) "OEI #⊒M #⊒Mn".

  iInduction M as [|e M eNIN] "IH" using set_ind_L.
  { iDestruct (OmoEview_nonempty with "⊒M") as %H.
    exfalso. set_solver. }

  rewrite OpEdgeInv_eq.
  iDestruct "OEI" as (EM) "(Hγo & %EQdom & #BIG_EM)".
  have [LS EMe] : is_Some (EM !! e) by rewrite -elem_of_dom; set_solver.
  iDestruct (big_sepM_lookup with "BIG_EM") as "[e↪γo BIG_LS]"; [exact EMe|].

  iAssert (∃ Mn', SeenEdges γn Mn' ∗
    ⌜ Mn ⊆ Mn'
    ∧ (∀ li, li ∈ LS → li.(node) = γn → li.(eid) ∈ Mn') ⌝)%I
    with "[-]" as (Mn') "[#⊒Mn' [%SubMnMn' %INMn']]".
  { clear EMe. iClear "e↪γo IH". iInduction LS as [|li LS liNIN] "IH" using set_ind_L.
    { iExists Mn. iFrame "⊒Mn". iPureIntro. split; [done|]. intros. set_solver. }

    iDestruct ("IH" with "[] Hγo") as (Mn') "[#⊒Mn' [%SubMnMn' %INMn']]".
    { iModIntro. iDestruct (big_sepS_union with "BIG_LS") as "[_ H]"; [set_solver|].
      iFrame "H". } iClear "IH".

    destruct (decide (li.(node) = γn)) as [EQliγn|NEQliγn].
    - iDestruct (big_sepS_elem_of _ _ li with "BIG_LS") as "#COND_⊒li"; [set_solver-|].

      iDestruct (view_at_intro with "⊒M") as (V) "[⊒V ⊒M@V]".
      iDestruct ("COND_⊒li" $! V with "[]") as "⊒li@V".
      { iApply (OmoEview_mono_obj with "⊒M@V"); set_solver-. }
      iDestruct (view_at_elim with "⊒V ⊒li@V") as "⊒li".
      rewrite EQliγn.
      iDestruct (SeenEdges_union with "⊒Mn' ⊒li") as "⊒Mn''".

      iExists _. iFrame "⊒Mn''". iPureIntro. split; [set_solver|].
      intros li' li'IN EQli'γn.
      rewrite elem_of_union elem_of_singleton in li'IN.
      destruct li'IN as [->|li'IN]; [set_solver-|].

      specialize (INMn' _ li'IN EQli'γn) as IN.
      set_solver.
    - iExists Mn'. iFrame "⊒Mn'". iPureIntro. split; [done|].
      intros li' li'IN EQli'γn.
      rewrite elem_of_union elem_of_singleton in li'IN.
      destruct li'IN as [->|li'IN].
      + rewrite EQli'γn in NEQliγn. done.
      + eapply INMn'; try done. }

  destruct (decide (M = ∅)) as [->|NEQM].
  { iClear "IH". iExists _. iFrame "⊒Mn'". iSplitR; [iPureIntro; done|].
    rewrite Matched_eq. rewrite (_: {[e]} ∪ ∅ = {[e]}); [|set_solver-].
    iApply big_sepS_singleton. iExists _. iFrame "e↪γo".
    iPureIntro. done. }

  iDestruct ("IH" with "[] [] [Hγo]") as (Mn'') "(%SubMnMn'' & #⊒Mn'' & #M⊢Mn'')".
  { iPureIntro. set_solver. }
  { iModIntro. iApply (OmoEview_mono with "⊒M"); set_solver. }
  { iFrame "Hγo". iSplitR; [iPureIntro; done|]. iFrame "BIG_EM". }
  iClear "IH".

  iDestruct (SeenEdges_union with "⊒Mn' ⊒Mn''") as "⊒Mn'''".
  iFrame "⊒Mn'''". iSplitR; [iPureIntro; set_solver|].
  rewrite Matched_eq. iApply big_sepS_forall.
  iIntros (e' e'IN).
  rewrite elem_of_union elem_of_singleton in e'IN.
  destruct e'IN as [->|e'IN].
  - iFrame "e↪γo". iPureIntro.
    intros li liIN EQliγn.
    specialize (INMn' _ liIN EQliγn) as IN.
    set_solver.
  - iDestruct (big_sepS_elem_of with "M⊢Mn''") as "H"; [exact e'IN|].
    iDestruct "H" as (LS') "[e'↪γo %INMn'']".
    iFrame "e'↪γo". iPureIntro.
    intros li liIN EQliγn.
    specialize (INMn'' _ liIN EQliγn) as IN.
    set_solver.
Qed.

(* `shb-no-reverse-hb` rule described in perspective of data structure events *)
Lemma ShadowedBy_no_reverse_hb γr γo li1 li2 γk M e p :
  (* 1. An edge `li1` is shadowed-by another edge `li2` *)
  ShadowedBy γr li1 li2 -∗
  (* 2. An event `e` has traversed to `li2` (view-traversed) *)
  OpEdge γr γk γo e li2 -∗
  (* 3. Current thread view includes observation of the event `e` *)
  OmoEview γk M -∗ ⌜ e ∈ M ⌝ -∗
  (* 4. `li1` is reachable on current thread's view (view-reachable) *)
  PathConsistency γr (p ++ [li1]) -∗ Traversable γo (p ++ [li1]) M -∗
  (* Then this is contradiction *)
  False.
Proof.
  iIntros "#SB #e⊒li2 #⊒M %eM #p✓ #BIGp".
  iDestruct "SB" as (opl2) "[OPl2 #LTcond]".
  iDestruct ("LTcond" with "[] p✓") as "H".
  { iPureIntro. rewrite last_snoc. done. }
  iDestruct "H" as (?? li lj) "[(%Hi & %Hj & %EQlilj) li<lj]".

  iDestruct (big_sepL_lookup with "BIGp") as (M') "[M⊢M' UBli]"; [done|].
  have INlj : lj ∈ li2 :: opl2.
  { destruct (decide (j = length opl2)) as [->|NEQj].
    - rewrite lookup_app_1_eq in Hj. inversion Hj. subst lj. clear Hj.
      rewrite elem_of_list_lookup. exists 0. done.
    - rewrite lookup_app_1_ne in Hj; [|done].
      rewrite elem_of_list_lookup. exists (S j). done. }

  rewrite OpEdge_eq.
  iDestruct "e⊒li2" as (opl2' LS) "(OPl2' & e↪γo & %INCL)".
  iDestruct (OldestPath_agree with "OPl2 OPl2'") as %<-. iClear "OPl2'".

  rewrite Matched_eq.
  iDestruct (big_sepS_elem_of with "M⊢M'") as "H"; [exact eM|].
  iDestruct "H" as (?) "[e↪γo' %INM']".
  iDestruct (ghost_map_elem_agree with "e↪γo e↪γo'") as %<-. iClear "e↪γo'".

  have ljLS : lj ∈ LS.
  { have IN : lj ∈ li2 :: opl2; [|set_solver].
    destruct (decide (j = length opl2)) as [->|NEQj].
    - rewrite lookup_app_1_eq in Hj. inversion Hj. subst lj. clear Hj.
      rewrite elem_of_list_lookup. exists 0. done.
    - rewrite lookup_app_1_ne in Hj; [|done].
      rewrite elem_of_list_lookup. exists (S j). done. }
  symmetry in EQlilj.
  specialize (INM' _ ljLS EQlilj) as ljM'.

  iDestruct (big_sepS_elem_of with "UBli") as "lj≤li"; [exact ljM'|].
  by iDestruct (OmoLe_Lt_contra with "lj≤li li<lj") as %?.
Qed.

End reachability.

Section reachability_event_dependent.

Context {eventT absStateT : Type}.
Context {Σ : gFunctors} `{!noprolG Σ, !atomicG Σ, !omoGeneralG Σ}.
Context `{!omoSpecificG Σ eventT absStateT, !appendOnlyLocG Σ}.
Context `{!reachability_baseG Σ, !reachabilityG Σ}.

Local Open Scope nat_scope.

Notation iProp := (iProp Σ).
Notation vProp := (vProp Σ).

Lemma key_op_observed_link γr γk γo ES e (eV : omo_event eventT) li :
  e ∉ ES →
  OpEdgeInv γk γo ES -∗
  OmoEinfo γk e eV -∗
  (* Observation of current node `γn` and one edge `e'` from the node *)
  @{eV.(sync)} (NodeInit γr li.(node) ∗ SeenEdges li.(node) {[ li.(eid) ]})
  ==∗
  OpEdgeInv γk γo (ES ∪ {[e]}) ∗
  OpEdge γr γk γo e li.
Proof.
  iIntros (eNINES) "OEI #e✓eV [#NInit #⊒li]". rewrite NodeInit_eq.
  iDestruct "NInit" as (op) "[OP BIG]". rewrite !view_at_objective_iff.

  rewrite OpEdgeInv_eq.
  iDestruct "OEI" as (EM) "(Hγo & %EQdom & #BIG_EM)".

  iMod (ghost_map_insert_persist e (list_to_set (li :: op)) with "Hγo") as "[Hγo #e↪γo]".
  { rewrite -not_elem_of_dom. set_solver. }
  iModIntro. iSplitL.
  - iExists _. iFrame "Hγo". iSplitR.
    { iPureIntro. rewrite dom_insert_L. set_solver. }
    iApply big_sepM_insert; [rewrite -not_elem_of_dom; set_solver|].
    iFrame "BIG_EM e↪γo".
    iApply big_sepS_forall. iIntros (li' li'IN). iModIntro.

    rewrite elem_of_list_to_set elem_of_cons in li'IN.
    destruct li'IN as [->|li'IN].
    + iIntros (V) "Seen@V".
      iDestruct (OmoEinfo_OmoEview_obj with "e✓eV Seen@V") as %LeeVV; [set_solver-|].
      iFrame "⊒li".
    + iIntros (V) "Seen@V".
      iDestruct (OmoEinfo_OmoEview_obj with "e✓eV Seen@V") as %LeeVV; [set_solver-|].

      iAssert (@{eV.(sync)} SeenEdges li'.(node) {[ li'.(eid) ]})%I with "[-]" as "#⊒li'@eV".
      { iApply (view_at_mono with "BIG"); [done|].
        iIntros "#BIG". iDestruct (big_sepL_elem_of with "BIG") as "H"; [exact li'IN|].
        iFrame "H". }

      iFrame "⊒li'@eV".
  - rewrite OpEdge_eq.
    repeat iExists _. iFrame "OP e↪γo".
    iPureIntro. done.
Qed.

End reachability_event_dependent.
