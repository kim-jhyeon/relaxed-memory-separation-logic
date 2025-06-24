From iris.base_logic Require Import ghost_map.
From iris.proofmode Require Export tactics.
From iris.prelude Require Import prelude options.
From stdpp Require Export list gmultiset gmap fin_map_dom.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.smr.helpers Require Import encode list.
From gpfsl Require Import proofmode notation.
From gpfsl.logic Require Import logatom atomics invariants.
From gpfsl.examples Require Import uniq_token list_helper.

Class node_link_historyG Σ := NodeLinkHistoryG {
  #[local] node_link_history_gmap_gnameG :: ghost_mapG Σ positive (gname * gname * gname);
  #[local] node_link_history_utokG :: uniqTokG Σ;
  #[local] node_link_history_mono_inG :: mono_listG (positive * nat) Σ;
  #[local] node_link_history_mono_outG :: mono_listG (option positive * gname) Σ;
  #[local] node_link_history_gmap_view :: ghost_mapG Σ nat (nat * view);
}.

Definition node_link_historyΣ : gFunctors := #[
  ghost_mapΣ positive (gname * gname * gname);
  uniqTokΣ;
  mono_listΣ (positive * nat);
  mono_listΣ (option positive * gname);
  ghost_mapΣ nat (nat * view)
].

Global Instance subG_node_link_historyΣ {Σ} :
  subG node_link_historyΣ Σ → node_link_historyG Σ.
Proof. solve_inG. Qed.

(* `hist_type`: *link observation predicate* (LO) in the paper (§3.2).
   - `hty_linked`: vProp resource for the link observation predicate
   - `hty_persistent`: requires that `hty_linked` should be persistent *)
Record hist_type {Σ} : Type := {
  hty_linked : ∀ (n : nat), vProp Σ;
  hty_persistent : ∀ (n : nat), Persistent (hty_linked n);
}.
Global Arguments hist_type : clear implicits.
Global Arguments hist_type _ : assert.
Global Existing Instances hty_persistent.

Section node_link_history.
Context `{!invGS Σ, !node_link_historyG Σ}.
Notation vProp := (vProp Σ).
Local Open Scope nat_scope.
Context (N : namespace).

Implicit Types
  (* γi: incoming, γo: outgoing, γl: for link observation *)
  (γh γi γo γl γu : gname)
  (GM : gmap positive (gname * gname * gname))
  (Nodes D : gset positive)
  (lV : gmap positive nat)
  (a : positive) (n : nat)
  (Ha : list (option positive))
  (hty : hist_type Σ)
  (L : gset (positive * nat))
  (oa : option positive)
  (ML : gmap nat (nat * view))
  (IL : list (positive * nat))
  (* outgoing edge list: (node, gname for uniq token) *)
  (OL : list (option positive * gname))
.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* Tracks `Nodes` -- a set of all allocation IDs of all nodes *)
Definition HistAuth_def γh Nodes : vProp :=
  ∃ GM,
    ⎡ ghost_map_auth γh 1 GM ⎤ ∗
    ⌜ Nodes = dom GM ⌝.
Definition HistAuth_aux : seal (@HistAuth_def). Proof. by eexists. Qed.
Definition HistAuth := unseal (@HistAuth_aux).
Definition HistAuth_eq : @HistAuth = _ := seal_eq _.

Definition NodeLinkRes γh a hty : vProp :=
  ∃ γi γo γl ML,
    ⎡ a ↪[γh]□ (γi, γo, γl) ⎤ ∗
    (* Authoritative ownership of a map `ML` for a node with allocation ID `a`.
       Note that each mapping `n ↦ (n', V')` in `ML` means that
       `n`th edge from the node `a` is overwritten by the `n'`th edge from the same node,
       and `V'` is the thread-view of the thread who observed this `n'`th edge. *)
    ⎡ ghost_map_auth γl 1 ML ⎤ ∗
    [∗ map] n↦nV ∈ ML,
      (* An outgoing edge `n` is overwritten by another edge `nV.1` with view `nv.2`. *)
      ∃ oa γu,
        (* The view `nV.2` includes observation of the overwriting edge *)
        @{nV.2} hty.(hty_linked) nV.1 ∗
        (* The token (`UTok`) below is used to ensure that each edge can be
           overwritten only once. This token is originally stored in
           `DetachPerm`, and later moved into here when overwriting edge is
           registered *)
        ⎡ mono_list_idx_own γo n (oa, γu) ⎤ ∗ UTok γu.

(* Persistent invariant that stores link observation predicates `hty.(hty_linked)`
   for the node with allocation ID `a` *)
Definition HistNodeType_def γh a hty : vProp :=
  inv N (NodeLinkRes γh a hty).
Definition HistNodeType_aux : seal (@HistNodeType_def). Proof. by eexists. Qed.
Definition HistNodeType := unseal (@HistNodeType_aux).
Definition HistNodeType_eq : @HistNodeType = _ := seal_eq _.

(* Tracks the outgoing edges from a node with allocation ID `a`. `Ha` is of
   type `list (option positive)`, where each element at index `n` represents
   the allocation ID of the node pointed to by the `n`th outgoing edge. A value
   of `None` indicates that the `n`th edge does not point to any node (i.e., it
   stores `Null`). *)
Definition HistPointsTo_def γh a Ha : vProp :=
  ∃ γi γo γl OL,
    ⎡ a ↪[γh]□ (γi, γo, γl) ⎤ ∗
    (* Instead of `Ha`, we maintain `OL` within the invariant, where each
       element in `OL` additionally contains the ghost name (unique identifier
       to the ghost resource) of the token (`UTok`) to ensure that each edge
       can be overwritten only once *)
    ⎡ mono_list_auth_own γo 1 OL ⎤ ∗
    ⌜ Ha = OL.*1 ⌝ ∗

    (* Connection between outgoing edges and incoming edges:
        If `n`th outgoing edge from a node `a` is pointing to another node `a'`,
        then this edge is included in the collection of incoming edges to `a'`. *)
    [∗ list] n↦oa ∈ Ha,
      match oa with
      | Some a' =>
          ∃ γi' γo' γl' idx,
            (* `γl'` is the unique identifier of the ghost resource maintaining
               the set of incoming edges to `a'` *)
            ⎡ a' ↪[γh]□ (γi', γo', γl') ⎤ ∗
            (* This `n`th edge is included as `idx`th member of the set of
               incoming edges to `a'` *)
            ⎡ mono_list_idx_own γi' idx (a, n) ⎤
      | None => emp
      end.
Definition HistPointsTo_aux : seal (@HistPointsTo_def). Proof. by eexists. Qed.
Definition HistPointsTo := unseal (@HistPointsTo_aux).
Definition HistPointsTo_eq : @HistPointsTo = _ := seal_eq _.

(* Persistent snapshot of `HistPointsTo` that only asserts a knowledge about `n`th
   outgoing edge from the node `a` *)
Definition HistPointsToSnap_def γh a n oa : vProp :=
  match oa with
  | Some a' =>
    ∃ γi' γo' γl' idx,
      ⎡ a' ↪[γh]□ (γi', γo', γl') ⎤ ∗
      ⎡ mono_list_idx_own γi' idx (a, n) ⎤
  | None => emp
  end.
Definition HistPointsToSnap_aux : seal (@HistPointsToSnap_def). Proof. by eexists. Qed.
Definition HistPointsToSnap := unseal (@HistPointsToSnap_aux).
Definition HistPointsToSnap_eq : @HistPointsToSnap = _ := seal_eq _.

(* The `dead_in` predicate in Fig. 10 in the paper *)
Definition dead_in e D lV : Prop :=
    e.1 ∈ D (* The source node of the edge `e` has been detached *)
  ∨ Some e.2 ⊏ lV !! e.1. (* Overwriting edge of the edge `e` is included in the link view `lV` *)

(* The `SeenRemoved` predicate in Fig. 10 in the paper *)
Definition SeenDetached_def γh D lV : vProp :=
  (* Physical observation of the link view `lV`.
     This means, for each `a ↦ n` in `lV`, we observed a view `V` containing
     the `n`th edge of a node `a`. *)
  ([∗ map] a↦n ∈ lV,
    ∃ γi γo γl ni V,
      ⎡ a ↪[γh]□ (γi, γo, γl) ⎤ ∗
      ⎡ ni ↪[γl]□ (n, V) ⎤ ∗ ⊒V) ∗

  (* For each allocation ID `a` in `D`,
      (1) the set of incoming edges to `a` is frozen (i.e., no new incoming edge), and
      (2) each incoming edge to `a` satisfies `dead_in` condition *)
  [∗ set] a ∈ D,
    ∃ γi γo γl IL,
      ⎡ a ↪[γh]□ (γi, γo, γl) ⎤ ∗
      (* `IL`: all incoming edges to `a`.
         Note that `mono_list_auth_pown` (defined in `gpfsl-eamples/logic/mono_list.v`)
         is a persistent assertion that says `IL` is never going to be updated anymore. *)
      ⎡ mono_list_auth_pown γi IL ⎤ ∗
      ⌜ Forall (λ e, dead_in e D lV) IL ⌝.
Definition SeenDetached_aux : seal (@SeenDetached_def). Proof. by eexists. Qed.
Definition SeenDetached := unseal (@SeenDetached_aux).
Definition SeenDetached_eq : @SeenDetached = _ := seal_eq _.

(* `DetachPerm` is a main component of `RcuPointedBy` resource of the RCU
   traversal specification. This maintains
   (1) the set `L` of current incoming edges to a node `a`, and
   (2) observation of some edges (`SeenDetached`) for each old incoming edges to the node `a`. *)
Definition DetachPerm_def γh a L : vProp :=
  ∃ γi γo γl IL D lV,
    ⎡ a ↪[γh]□ (γi, γo, γl) ⎤ ∗
    (* `IL`: all incoming edges to the node `a` *)
    ⎡ mono_list_auth_own γi 1 IL ⎤ ∗
    (* Observation *)
    SeenDetached γh D lV ∗
    (* Set `L` of current incoming edges should be a subset of `IL` *)
    ⌜ L ⊆ list_to_set IL ⌝ ∗

    [∗ list] e ∈ IL,
      ∃ γi' γo' γl' γu',
        (* Each incoming edge `e` to `a` should be an outgoing edge of `e`'s source node *)
        ⎡ e.1 ↪[γh]□ (γi', γo', γl') ⎤ ∗
        ⎡ mono_list_idx_own γo' e.2 (Some a, γu') ⎤ ∗

        (* Is `e` currently pointing to `a` (e ∈ L)?
           If yes, then nobody else has not registered an overwriting edge.
           Otherwise, we have observed either detachment of `e`'s source node or overwriting edge of `e` *)
        if decide (e ∈ L)
        then UTok γu'
        else ⌜ dead_in e D lV ⌝.
Definition DetachPerm_aux : seal (@DetachPerm_def). Proof. by eexists. Qed.
Definition DetachPerm := unseal (@DetachPerm_aux).
Definition DetachPerm_eq : @DetachPerm = _ := seal_eq _.

(* Proofs of basic properties of Iris resources (Persistency, Objectiveness, Timelessness) *)
Global Instance HistAuth_timeless γh Nodes : Timeless (HistAuth γh Nodes).
Proof. rewrite HistAuth_eq. apply _. Qed.
Global Instance HistAuth_objective γh Nodes : Objective (HistAuth γh Nodes).
Proof. rewrite HistAuth_eq. apply _. Qed.
Global Instance HistNodeType_persistent γh a hty : Persistent (HistNodeType γh a hty).
Proof. rewrite HistNodeType_eq. apply _. Qed.
Global Instance HistNodeType_objective γh a hty : Objective (HistNodeType γh a hty).
Proof. rewrite HistNodeType_eq. apply _. Qed.
Global Instance HistPointsTo_timeless γh a Ha : Timeless (HistPointsTo γh a Ha).
Proof. rewrite HistPointsTo_eq. apply _. Qed.
Global Instance HistPointsTo_objective γh a Ha : Objective (HistPointsTo γh a Ha).
Proof. rewrite HistPointsTo_eq. apply _. Qed.
Global Instance HistPointsToSnap_timeless γh a n oa : Timeless (HistPointsToSnap γh a n oa).
Proof. rewrite HistPointsToSnap_eq. apply _. Qed.
Global Instance HistPointsToSnap_persistent γh a n oa : Persistent (HistPointsToSnap γh a n oa).
Proof. rewrite HistPointsToSnap_eq. apply _. Qed.
Global Instance HistPointsToSnap_objective γh a n oa : Objective (HistPointsToSnap γh a n oa).
Proof. rewrite HistPointsToSnap_eq. destruct oa; apply _. Qed.
Global Instance SeenDetached_timeless γh D lV : Timeless (SeenDetached γh D lV).
Proof. rewrite SeenDetached_eq. apply _. Qed.
Global Instance SeenDetached_persistent γh D lV : Persistent (SeenDetached γh D lV).
Proof. rewrite SeenDetached_eq. apply _. Qed.
Global Instance DetachPerm_timeless γh a L : Timeless (DetachPerm γh a L).
Proof. rewrite DetachPerm_eq. apply _. Qed.

(* Lemma for creating a new `HistAuth` resource *)
Lemma HistAuth_alloc :
  ⊢ |==> ∃ γh, HistAuth γh ∅.
Proof.
  iMod (@ghost_map_alloc_empty _ positive (gname * gname * gname)) as (γh) "Hγh●".
  iModIntro. rewrite HistAuth_eq. iExists γh. iFrame.
  rewrite dom_empty_L. done.
Qed.

Lemma SeenDetached_empty γh :
  ⊢ SeenDetached γh ∅ ∅.
Proof.
  iStartProof. rewrite SeenDetached_eq /SeenDetached_def.
  rewrite big_sepM_empty big_sepS_empty. done.
Qed.

(* Register a node with allocation ID `a` and create `HistNodeType`,
   `HistPointsTo`, and `DetachPerm` for the new node *)
Lemma HistAuth_new_node γh Nodes a hty E :
  a ∉ Nodes →
  HistAuth γh Nodes ={E}=∗
  HistAuth γh ({[a]} ∪ Nodes) ∗
  HistNodeType γh a hty ∗
  HistPointsTo γh a [] ∗
  DetachPerm γh a ∅.
Proof.
  iIntros (aNIN) "Auth". rewrite HistAuth_eq.
  iDestruct "Auth" as (?) "[Hγh● ->]".

  iMod (mono_list_own_alloc (@nil (positive * nat))) as (γi) "[Hγi● _]".
  iMod (mono_list_own_alloc (@nil (option positive * gname))) as (γo) "[Hγo● _]".
  iMod (@ghost_map_alloc_empty _ nat (nat * view)) as (γl) "Hγl●".

  iMod (ghost_map_insert_persist a (γi, γo, γl) with "Hγh●") as "[Hγh● #a↪γh]".
  { by rewrite -not_elem_of_dom. }

  iMod (inv_alloc N _ (NodeLinkRes γh a hty) with "[Hγl●]") as "#Inv".
  { iNext. repeat iExists _. iFrame "a↪γh Hγl●". rewrite big_sepM_empty. done. }

  rewrite HistNodeType_eq HistPointsTo_eq DetachPerm_eq.
  iModIntro. iFrame "Inv". iSplitL "Hγh●"; last iSplitL "Hγo●".
  - repeat iExists _. iFrame. iPureIntro. rewrite dom_insert_L. done.
  - repeat iExists _. iFrame "a↪γh Hγo●". simpl. done.
  - repeat iExists _. iFrame "a↪γh Hγi●".
    iDestruct SeenDetached_empty as "$".
    rewrite list_to_set_nil /=. done.
Qed.

(* `SeenDetached` resources can be merged *)
Lemma SeenDetached_union γh D D' lV lV' :
  SeenDetached γh D lV -∗
  SeenDetached γh D' lV' -∗
  ∃ lV'',
    SeenDetached γh (D ∪ D') lV'' ∗
    ⌜ lV ⊑ lV'' ∧ lV' ⊑ lV'' ⌝.
Proof.
  iIntros "#SD #SD'". rewrite SeenDetached_eq.
  iDestruct "SD" as "[SD1 SD2]".
  iDestruct "SD'" as "[SD1' SD2']".

  iAssert (∃ lV'', ⌜ lV ⊑ lV'' ∧ lV' ⊑ lV'' ⌝ ∗
    [∗ map] a↦n ∈ lV'',
      ∃ γi γo γl ni V,
        ⎡ a ↪[γh]□ (γi, γo, γl) ⎤ ∗
        ⎡ ni ↪[γl]□ (n, V) ⎤ ∗ ⊒V)%I with "[]" as (lV'') "[[%LElVlV'' %LElV'lV''] BIGlV'']".
  { iClear "SD2 SD2'". clear.
    iInduction lV' as [|a n' lV' lV'a] "IH" using map_ind.
    { iExists lV. iFrame "SD1". iPureIntro. split_and!; try done. }

    iDestruct (big_sepM_insert with "SD1'") as "[H SD1'']"; [exact lV'a|].
    iDestruct "H" as (??? ni' V') "(a↪γh & ni'↪γl & ⊒V')".
    iDestruct ("IH" with "SD1''") as (lV'') "[[%LElVlV'' %LElV'lV''] BIG]".

    destruct (lV !! a) as [n|] eqn:lVa.
    - iExists (<[a:=n `max` n']> lV''). iSplitR.
      { iPureIntro. split.
        - intros a''. destruct (decide (a'' = a)) as [->|NEQ].
          + rewrite lookup_insert lVa.
            have Le : n ≤ n `max` n' by lia. done.
          + rewrite lookup_insert_ne; [|done]. done.
        - intros a''. destruct (decide (a'' = a)) as [->|NEQ].
          + rewrite !lookup_insert.
            have Le : n' ≤ n `max` n' by lia. done.
          + rewrite !lookup_insert_ne; [|done..]. done. }

      rewrite -(insert_delete_insert lV'' a).
      iApply big_sepM_insert; [by rewrite lookup_delete|]. iSplitR.
      * destruct (le_lt_dec n n') as [LE|LT].
        -- rewrite Nat.max_r; [|lia]. iFrame "a↪γh ni'↪γl ⊒V'".
        -- rewrite Nat.max_l; [|lia].
           iDestruct (big_sepM_lookup with "SD1") as "$". done.
      * iApply big_sepM_forall. iIntros (a'' ni'' Ha'').
        rewrite lookup_delete_Some in Ha''. destruct Ha'' as [NEQ Ha''].
        iDestruct (big_sepM_lookup with "BIG") as "$". done.
    - iExists (<[a:=n']> lV''). iSplitR.
      { iPureIntro. split.
        - intros a''. destruct (decide (a'' = a)) as [->|NEQ].
          + rewrite lookup_insert lVa. done.
          + rewrite lookup_insert_ne; [|done]. done.
        - intros a''. destruct (decide (a'' = a)) as [->|NEQ].
          + rewrite !lookup_insert. done.
          + rewrite !lookup_insert_ne; [|done..]. done. }

      rewrite -(insert_delete_insert lV'' a).
      iApply big_sepM_insert; [by rewrite lookup_delete|]. iSplitR.
      * iFrame "a↪γh ni'↪γl ⊒V'".
      * iApply big_sepM_forall. iIntros (a'' ni'' Ha'').
        rewrite lookup_delete_Some in Ha''. destruct Ha'' as [NEQ Ha''].
        iDestruct (big_sepM_lookup with "BIG") as "$". done. }

  iExists lV''. iSplitL; [|done]. iFrame "BIGlV''".
  iApply big_sepS_forall. iIntros (a aIN).
  rewrite elem_of_union in aIN. destruct aIN as [aIN|aIN].
  - iDestruct (big_sepS_elem_of with "SD2") as "H"; [exact aIN|].
    iDestruct "H" as (????) "($&$& %COND)". iPureIntro.
    eapply Forall_impl; [exact COND|]. intros e [H|H].
    + left. set_solver.
    + right. eapply strict_transitive_l; [exact H|]. done.
  - iDestruct (big_sepS_elem_of with "SD2'") as "H"; [exact aIN|].
    iDestruct "H" as (????) "($&$& %COND)". iPureIntro.
    eapply Forall_impl; [exact COND|]. intros e [H|H].
    + left. set_solver.
    + right. eapply strict_transitive_l; [exact H|]. done.
Qed.

(* Add a new outgoing edge from a node `a` to `None` *)
Lemma HistPointsTo_new_link_None γh a Ha :
  HistPointsTo γh a Ha ==∗
  HistPointsTo γh a (Ha ++ [None]).
Proof.
  iIntros "a↦". rewrite HistPointsTo_eq.
  iDestruct "a↦" as (????) "(#a↪γh & Hγo● & -> & BIG)".
  iMod UTok_alloc as (γu) "_".
  iMod (mono_list_auth_own_update (OL ++ [(None, γu)]) with "Hγo●") as "[Hγo● _]".
  { by apply prefix_app_r. }

  iModIntro. repeat iExists _. iFrame "a↪γh Hγo●".
  rewrite fmap_app /=. iSplitR; [done|].
  iApply big_sepL_snoc. iFrame.
Qed.

(* Add a new outgoing edge from `a` to another node `a' *)
Lemma HistPointsTo_new_link_Some γh a Ha a' L :
  HistPointsTo γh a Ha -∗
  DetachPerm γh a' L ==∗
  HistPointsTo γh a (Ha ++ [Some a']) ∗
  DetachPerm γh a' (L ∪ {[(a, length Ha)]}) ∗
  ⌜ (a, length Ha) ∉ L ⌝.
Proof.
  iIntros "a↦ Perm". rewrite HistPointsTo_eq DetachPerm_eq.
  iDestruct "a↦" as (????) "(#a↪γh & Hγo● & -> & BIGOL)".
  iDestruct "Perm" as (γi' γo'  γl' IL D lV) "(#a'↪γh & Hγi'● & #SD & %SubLIL & BIGIL)".

  destruct (decide ((a, length OL.*1) ∈ IL)) as [INIL|NINIL].
  { iExFalso.
    iDestruct (big_sepL_elem_of with "BIGIL") as "H"; [exact INIL|]. simpl.
    iDestruct "H" as (????) "(a↪γh' & IDX & _)".
    iDestruct (ghost_map_elem_agree with "a↪γh a↪γh'") as %[[<- <-]%pair_inj <-]%pair_inj.
    iClear "a↪γh'".

    iDestruct (mono_list_auth_idx_lookup with "Hγo● IDX") as %H.
    apply lookup_lt_Some in H. rewrite fmap_length in H. lia. }

  (* Update the ghost resource to add this new edge  *)
  iMod UTok_alloc as (γu) "Hγu".
  iMod (mono_list_auth_own_update (OL ++ [(Some a', γu)]) with "Hγo●") as "[Hγo● #Hγo◯]".
  { by apply prefix_app_r. }
  iDestruct (mono_list_idx_own_get (length OL.*1) with "Hγo◯") as "IDXγo".
  { rewrite fmap_length lookup_app_1_eq. done. }
  iMod (mono_list_auth_own_update (IL ++ [(a, (length OL.*1))]) with "Hγi'●") as "[Hγi'● #Hγi'◯]".
  { by apply prefix_app_r. }
  iDestruct (mono_list_idx_own_get (length IL) with "Hγi'◯") as "IDXγi'".
  { rewrite lookup_app_1_eq. done. }

  (* Restore resources *)
  iAssert (HistPointsTo_def γh a (OL.*1 ++ [Some a']))%I with "[Hγo● BIGOL]" as "a↦".
  { repeat iExists _. iFrame "a↪γh Hγo●". rewrite fmap_app /=. iSplitR; [done|].
    iApply big_sepL_snoc. iFrame "BIGOL".
    repeat iExists _. iFrame "a'↪γh IDXγi'". }

  iAssert (DetachPerm_def γh a' (L ∪ {[(a, length OL.*1)]}))%I with "[Hγi'● BIGIL Hγu]" as "Perm".
  { repeat iExists _. iFrame "a'↪γh Hγi'● SD". iSplitR.
    { iPureIntro. rewrite list_to_set_app. set_solver. }
    iApply big_sepL_snoc. iSplitL "BIGIL".
    - iApply (big_sepL_impl with "BIGIL"). iModIntro.
      iIntros (i e ILi) "H".
      destruct (decide (e ∈ L)) as [eIN|eNIN].
      + iDestruct "H" as (????) "($&$& H)".
        rewrite decide_True; [|set_solver]. iFrame.
      + iDestruct "H" as (????) "($&$& Pures)".
        destruct (decide (e = (a, length OL.*1))) as [->|NEQe].
        { exfalso. apply NINIL. rewrite elem_of_list_lookup. by eexists. }
        rewrite decide_False; [|set_solver]. iFrame.
    - repeat iExists _. iFrame "a↪γh IDXγo".
      rewrite decide_True; [|set_solver-]. iFrame. }

  iModIntro. iFrame. iPureIntro. set_solver.
Qed.

(* Get a persistent snapshot `HistPointsToSnap` from `HistPointsTo` *)
Lemma HistPointsToSnap_get γh a Ha n oa :
  Ha !! n = Some oa →
  HistPointsTo γh a Ha -∗
  HistPointsToSnap γh a n oa.
Proof.
  iIntros (Hn) "a↦". rewrite HistPointsTo_eq HistPointsToSnap_eq.
  iDestruct "a↦" as (????) "(#a↪γh & Hγo● & -> & BIGOL)".
  iDestruct (big_sepL_lookup with "BIGOL") as "H"; [exact Hn|].
  iFrame "H".
Qed.

(* We can remove an edge (`(a,n)`, which means `n`th edge from a node `a`)
   if we see another edge overwriting this edge *)
Lemma DetachPerm_remove_by_seen_next γh a n n' a' L hty E :
  ↑N ⊆ E →
  (* `n'`: the timestamp of an overwriting edge.
     By definition, overwriting edge should have higher timestamp *)
  n < n' →
  DetachPerm γh a' L -∗
  HistNodeType γh a hty -∗
  (* Link observation predicate for the overwriting edge *)
  hty.(hty_linked) n'
  ={E}=∗
  DetachPerm γh a' (L ∖ {[(a, n)]}).
Proof.
  intros SubN LTnn'.
  iIntros "Perm #TYa #linked".

  destruct (decide ((a, n) ∈ L)) as [IN|NIN]; last first.
  { rewrite (_: L ∖ {[(a, n)]} = L); [|set_solver]. iModIntro. iFrame. }

  rewrite DetachPerm_eq HistNodeType_eq.
  iDestruct "Perm" as (γi' γo' γl' ???) "(#a'↪γh & Hγi'● & #SD & %SubLIL & BIGIL)".

  have IN' : (a, n) ∈ IL.
  { rewrite elem_of_subseteq in SubLIL.
    specialize (SubLIL (a, n) IN).
    rewrite elem_of_list_to_set in SubLIL. done. }
  rewrite elem_of_list_lookup in IN'. destruct IN' as [idx ILidx].
  rewrite {2}(_: IL = take idx IL ++ (a, n) :: drop (S idx) IL); last first.
  { rewrite -{1}(take_drop idx IL). erewrite (drop_S IL _ idx); [|done]. done. }
  iDestruct (big_sepL_app with "BIGIL") as "[BIGILl BIGILr]". simpl.
  iDestruct "BIGILr" as "[H BIGILr]".
  iDestruct "H" as (γi γo γl γu) "(#a↪γh & #IDXn & Hγu)".
  iEval (rewrite decide_True; [|done]) in "Hγu".

  (* Inv access and put the linked observation there *)
  iInv "TYa" as "H" "Hclose".
  iDestruct "H" as (????) "(>a↪γh' & >Hγl● & BIGML)".
  iDestruct (ghost_map_elem_agree with "a↪γh a↪γh'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iClear "a↪γh'".

  destruct (decide (n ∈ dom ML)) as [nIN|nNIN].
  { rewrite elem_of_dom in nIN. destruct nIN as [V MLn].
    rewrite big_sepM_later. iDestruct (big_sepM_lookup with "BIGML") as "H"; [exact MLn|].
    iDestruct "H" as (??) "(_ & >IDXn' & >Hγu')".
    iDestruct (mono_list_idx_agree with "IDXn IDXn'") as %[<- <-]%pair_inj.
    by iDestruct (UTok_unique with "Hγu Hγu'") as %?. }

  iDestruct (view_at_intro with "linked") as (V) "[⊒V linked@V]".
  iMod (ghost_map_insert_persist n (n',V) with "Hγl●") as "[Hγl● #n↪γl]".
  { by rewrite -not_elem_of_dom. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγl● BIGML Hγu]") as "_".
  { iNext. iFrame "Hγl● a↪γh".
    iApply big_sepM_insert; [by rewrite -not_elem_of_dom|].
    iFrame "BIGML linked@V IDXn Hγu". }

  iAssert (SeenDetached γh ∅ {[a := n']})%I with "[]" as "#SD'".
  { rewrite SeenDetached_eq /SeenDetached_def big_sepS_empty. iSplitL; [|done].
    iApply big_sepM_singleton. repeat iExists _. iFrame "a↪γh n↪γl ⊒V". }
  iDestruct (SeenDetached_union with "SD SD'") as (lV') "[SD'' [%LElVlV' %LElV']]".

  (* Re-construct `DetachPerm` *)
  iModIntro. repeat iExists _. iFrame "a'↪γh Hγi'● SD''".
  iSplitR. { iPureIntro. set_solver. }
  rewrite {3}(_: IL = take idx IL ++ (a, n) :: drop (S idx) IL); last first.
  { rewrite -{1}(take_drop idx IL). erewrite (drop_S IL _ idx); [|done]. done. }

  iApply big_sepL_app. simpl. iSplitL "BIGILl"; last iSplitR.
  - iApply (big_sepL_impl with "BIGILl"). iModIntro.
    iIntros (i e Hi) "H".
    iDestruct "H" as (γi'' γo'' γl'' γu'') "($ & $ & CASE)".
    destruct (decide (e = (a, n))) as [->|NEQe].
    { iClear "CASE". rewrite decide_False; [|set_solver-].
      iPureIntro. right. simpl.
      specialize (LElV' a). rewrite lookup_singleton in LElV'.
      eapply strict_transitive_l; [|exact LElV'].
      rewrite strict_spec_alt.
      have LEnn' : n ≤ n' by lia. split; [done|].
      unfold not. intros H. inversion H. lia. }

    destruct (decide (e ∈ L)) as [eIN|eNIN].
    + rewrite decide_True; [|set_solver]. iFrame.
    + rewrite decide_False; [|set_solver].
      iDestruct "CASE" as %[CASE|CASE].
      * iPureIntro. left. set_solver.
      * iPureIntro. right.
        eapply strict_transitive_l; [exact CASE|]. done.
  - iFrame "a↪γh IDXn". rewrite decide_False; [|set_solver-].
    iPureIntro. right.
    specialize (LElV' a). rewrite lookup_singleton in LElV'.
    eapply strict_transitive_l; [|exact LElV'].
    rewrite strict_spec_alt.
    have LEnn' : n ≤ n' by lia. split; [done|].
    unfold not. intros H. inversion H. lia.
  - iApply (big_sepL_impl with "BIGILr"). iModIntro.
    iIntros (i e Hi) "H".
    iDestruct "H" as (γi'' γo'' γl'' γu'') "($ & $ & CASE)".
    destruct (decide (e = (a, n))) as [->|NEQe].
    { iClear "CASE". rewrite decide_False; [|set_solver-].
      iPureIntro. right. simpl.
      specialize (LElV' a). rewrite lookup_singleton in LElV'.
      eapply strict_transitive_l; [|exact LElV'].
      rewrite strict_spec_alt.
      have LEnn' : n ≤ n' by lia. split; [done|].
      unfold not. intros H. inversion H. lia. }

    destruct (decide (e ∈ L)) as [eIN|eNIN].
    + rewrite decide_True; [|set_solver]. iFrame.
    + rewrite decide_False; [|set_solver].
      iDestruct "CASE" as %[CASE|CASE].
      * iPureIntro. left. set_solver.
      * iPureIntro. right.
        eapply strict_transitive_l; [exact CASE|]. done.
Qed.

(* We can also remove an edge (`(a,n)`, which means `n`th edge from a node `a`)
   if we observed that the source node (`a`) has been detached *)
Lemma DetachPerm_remove_by_seen_detach γh a a' n D lV L :
  a ∈ D →
  DetachPerm γh a' L -∗
  (* Observation of detachment of a set of nodes `D`, which includes `a` *)
  SeenDetached γh D lV -∗
  DetachPerm γh a' (L ∖ {[(a, n)]}).
Proof.
  iIntros (aIND) "Perm #SD". rewrite DetachPerm_eq.
  iDestruct "Perm" as (???? D' lV') "(#a↪γh & Hγi● & #SD' & %SubLIL & BIGIL)".

  iDestruct (SeenDetached_union with "SD SD'") as (lV'') "[SD'' [%LElVlV' %LElV'lV'']]".
  repeat iExists _. iFrame "a↪γh Hγi● SD''". iSplitR; [iPureIntro; set_solver|].
  iApply (big_sepL_impl with "BIGIL"). iModIntro.
  iIntros (i e ILi) "H".
  iDestruct "H" as (????) "($&$& CASE)".

  destruct (decide (e = (a, n))) as [->|NEQe].
  { iClear "CASE". rewrite decide_False; [|set_solver-].
    iPureIntro. left. simpl. set_solver. }

  destruct (decide (e ∈ L)) as [eIN|eNIN].
  - rewrite decide_True; [|set_solver]. iFrame "CASE".
  - rewrite decide_False; [|set_solver].
    iDestruct "CASE" as %[CASE|CASE]; iPureIntro.
    + left. set_solver.
    + right. eapply strict_transitive_l; [exact CASE|]. done.
Qed.

(* `DetachPerm` and `SeenDetached` cannot exist at the same time.
   This is because we should consume the `DetachPerm` to get `SeenDetached` of the node in the `node_detach` rule. *)
Lemma DetachPerm_SeenDetached_contra γh a L D lV :
  a ∈ D →
  DetachPerm γh a L -∗
  SeenDetached γh D lV -∗
  False.
Proof.
  iIntros (aIND) "Perm #SD". rewrite DetachPerm_eq SeenDetached_eq.
  iDestruct "Perm" as (??????) "(#a↪γh & Hγi● & _)".
  iDestruct "SD" as "[SD1 SD2]".
  iDestruct (big_sepS_elem_of with "SD2") as "H"; [exact aIND|].
  iDestruct "H" as (????) "(a↪γh' & Hγi●' & _)".
  iDestruct (ghost_map_elem_agree with "a↪γh a↪γh'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iDestruct (mono_list_auth_own_pown_agree with "Hγi● Hγi●'") as %[? _]. done.
Qed.

(* Get link observation predicate from the link view `lV` in `SeenDetached` *)
Lemma SeenDetached_get_obs γh a n D lV hty E :
  ↑N ⊆ E →
  lV !! a = Some n →
  SeenDetached γh D lV -∗
  HistNodeType γh a hty ={E}=∗
  ▷ hty.(hty_linked) n.
Proof.
  intros SubN lVa. iIntros "#SD #TYa".
  rewrite SeenDetached_eq HistNodeType_eq.
  iDestruct "SD" as "[SD1 SD2]".

  (* Inv access and take out the resource *)
  iInv "TYa" as "H" "Hclose".
  iDestruct "H" as (????) "(>#a↪γh & >Hγl● & BIGML)".

  iDestruct (big_sepM_lookup with "SD1") as "H"; [exact lVa|].
  iDestruct "H" as (?????) "(a↪γh' & ni↪γl & ⊒V)".
  iDestruct (ghost_map_elem_agree with "a↪γh a↪γh'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iClear "a↪γh'".
  iDestruct (ghost_map_lookup with "Hγl● ni↪γl") as %MLni.

  rewrite big_sepM_later.
  iDestruct (big_sepM_lookup_acc with "BIGML") as "[H BIGML]"; [exact MLni|].
  iDestruct "H" as (??) "[#linked@V H]". simpl.
  iDestruct ("BIGML" with "[$linked@V $H]") as "BIGML".

  (* Close the invariant *)
  rewrite -big_sepM_later.
  iMod ("Hclose" with "[$Hγl● $a↪γh $BIGML]") as "_".

  iModIntro. iNext. iDestruct (view_at_elim with "⊒V linked@V") as "$".
Qed.

(* Detach the node `a` and get `SeenDetached` resource *)
Lemma node_detach γh a :
  DetachPerm γh a ∅ ==∗
  ∃ D lV, SeenDetached γh D lV ∗ ⌜ a ∈ D ⌝.
Proof.
  iIntros "Perm". rewrite DetachPerm_eq.
  iDestruct "Perm" as (??????) "(#a↪γh & Hγi● & #SD & _ & BIGIL)".
  iMod (mono_list_auth_own_into_pown with "Hγi●") as "#Hγi●".

  iModIntro. iExists (D ∪ {[a]}),lV. iSplitL; [|iPureIntro; set_solver-].
  rewrite SeenDetached_eq. iDestruct "SD" as "[SD1 SD2]". iFrame "SD1".
  iApply big_sepS_forall. iIntros (a' a'IN).
  rewrite elem_of_union elem_of_singleton in a'IN.
  destruct a'IN as [a'IN | ->].
  - iDestruct (big_sepS_elem_of with "SD2") as "H"; [exact a'IN|].
    iDestruct "H" as (????) "($&$& %COND)". iPureIntro.
    eapply Forall_impl; [done|]. intros e [CASE|CASE]; [|by right].
    left. set_solver.
  - repeat iExists _. iFrame "a↪γh Hγi●".
    rewrite Forall_lookup. iIntros (i e ILi).
    iDestruct (big_sepL_lookup with "BIGIL") as "H"; [exact ILi|].
    iDestruct "H" as (????) "(_ & _ & H)".
    iDestruct "H" as %[CASE|CASE]; iPureIntro; [|by right].
    left. set_solver.
Qed.

(* This is the main lemma used to prove `Guard_protect_RcuPointsTo` spec *)
Lemma hist_optimistic_traversal γh a n a' D lV :
  (* We did not observe the detachment of node `a` *)
  a ∉ D →
  (* We read the `n`th edge from the node, which does not violate causality *)
  lV !! a ⊑ Some n →
  (* Our observation *)
  SeenDetached γh D lV -∗
  (* `n`th edge is pointing to another node `a'` *)
  HistPointsToSnap γh a n (Some a') -∗
  (* Conculsion: `a'` is also not detached *)
  ⌜ a' ∉ D ⌝.
Proof.
  iIntros (aNIND LElVn) "#SD #Snap". iIntros (a'IND).
  rewrite SeenDetached_eq HistPointsToSnap_eq.

  iDestruct "SD" as "[SD1 SD2]".
  iDestruct "Snap" as (????) "[a'↪γh IDXn]".
  iDestruct (big_sepS_elem_of with "SD2") as "H"; [exact a'IND|].
  iDestruct "H" as (????) "(a'↪γh' & Hγi'● & %CONDIL)".
  iDestruct (ghost_map_elem_agree with "a'↪γh a'↪γh'") as %[[<- <-]%pair_inj <-]%pair_inj.
  iClear "a'↪γh'".
  iDestruct (mono_list_auth_pown_idx_lookup with "Hγi'● IDXn") as %ILidx.

  rewrite Forall_lookup in CONDIL.
  apply CONDIL in ILidx as H. simpl in H. destruct H as [aIND|LT].
  { exfalso. by apply aNIND. }

  rewrite strict_spec in LT. destruct LT as [_ H].
  exfalso. apply H. done.
Qed.

End node_link_history.
