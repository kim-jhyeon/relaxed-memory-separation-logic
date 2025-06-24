From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.priority_queue Require Import code_priority_queue spec_priority_queue proof_queue_def_lemma.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Section proof_removemin.
Context `{!noprolG Σ, !atomicG Σ, !queueG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γm γms γmw : gname) (lb ub keyv : Z) (l node : loc) (nodes : gset gname)
  (kS : gmap Z (gname * gname * (history queue_event) * omoT * list per_key_state)) (kM : gmap Z eView)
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

Lemma OmoEview_update_all N γg γkn γr γp γgn lb ub ML γn kN kM Mn l :
  dom_valid (dom kN) lb ub →
  dom kM = list_to_set (Zseq (lb + 1) (ub - 1)) →
  ⎡ own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML)) ⎤ -∗
  PerKeyOmoInv γkn γr γgn kN lb -∗
  ([∗ map] k↦M ∈ kM, SeenKey N γg l k M) -∗
  OmoEview γn Mn
  ==∗
  ∃ Mn',
    PerKeyOmoInv γkn γr γgn kN lb ∗
    OmoEview γn Mn' ∗ ⌜ Mn ⊆ Mn' ⌝ ∗
    [∗ map] k↦M ∈ kM,
      ∃ γk γks Mn'', ⎡ k ↪[γkn]□ (γk, γks) ⎤ ∗ HbIncluded γk γn M Mn'' Persist ∗ ⌜ Mn'' ⊆ Mn' ⌝.
Proof.
  iIntros (VALdom EQdomkM) "#Hγg HkN #BIGkM #⊒Mn".

  have VALdomkM : ∀ k, k ∈ dom kM → (lb < k < ub)%Z.
  { intros k kIN. rewrite EQdomkM elem_of_list_to_set elem_of_list_lookup in kIN.
    destruct kIN as [i Hi].
    apply lookup_Zseq_Some in Hi as CONDk. lia. }

  clear EQdomkM. iInduction kM as [|k M kM kMk] "IH" using map_ind.
  { iModIntro. iExists Mn. iFrame "HkN ⊒Mn". iSplitR; [done|].
    iApply big_sepM_empty. done. }

  iMod ("IH" with "[] [] HkN") as (Mn') "(HkN & #⊒Mn' & %SubMnMn' & #BIGHBI)".
  { iPureIntro. intros k' k'IN. apply VALdomkM.
    rewrite dom_insert_L. set_solver +k'IN. }
  { iModIntro. iApply big_sepM_forall.
    iIntros (k' M' Hk').
    iDestruct (big_sepM_lookup _ _ k' with "BIGkM") as "$".
    rewrite lookup_insert_ne; [done|].
    unfold not. intros EQ. subst k'.
    rewrite Hk' in kMk. done. }

  have CONDk : (lb < k < ub)%Z.
  { apply VALdomkM. rewrite dom_insert_L. set_solver-. }

  have kkN : k ∈ dom kN by apply VALdom; lia.
  rewrite elem_of_dom in kkN. destruct kkN as [x Hx].
  iDestruct (big_sepM_lookup_acc with "HkN") as "[H HkN]"; [exact Hx|].
  iDestruct "H" as (??????) "([-> %EQlenGL] & GN & #k↪γ & M● & H)".

  iAssert (OmoEview γk M)%I with "[-]" as "#⊒M".
  { iDestruct (big_sepM_lookup _ _ k with "BIGkM") as "Seen"; [by rewrite lookup_insert|].
    iDestruct "Seen" as (???????????) "(Hγg' & k↪γ' & ⊒M & _)".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "k↪γ k↪γ'") as %[<- <-]%pair_inj. iClear "k↪γ'".
    iFrame "⊒M". }

  iDestruct (OmoEview_update with "M● ⊒M ⊒Mn'") as (Mn'') "(M● & #⊒Mn'' & M⊢Mn'' & %SubMn'Mn'')".
  iMod (HbIncluded_into_persist with "M⊢Mn''") as "#M⊢Mn''".
  iDestruct ("HkN" with "[GN H M●]") as "HkN".
  { repeat iExists _. iFrame. iFrame "k↪γ". done. } clear Hx γkg.

  iModIntro. iExists Mn''. iFrame "HkN ⊒Mn''".
  iSplitR; [iPureIntro; set_solver +SubMnMn' SubMn'Mn''|].

  iApply big_sepM_insert; [done|]. iFrame "k↪γ M⊢Mn''". iSplitR; [done|].
  iApply big_sepM_forall. iIntros (k' M' Hk').
  iDestruct (big_sepM_lookup with "BIGHBI") as "H"; [exact Hk'|].
  iDestruct "H" as (γk' γks' Mn''') "($ & $ & %Sub)".
  iPureIntro. set_solver +Sub SubMn'Mn''.
Qed.

Definition LoopInv (p : pathT) (n : loc) γkn γr γgn γh kM : vProp :=
  PathConsistency γr p ∗

  (∃ lif eVlif γn tval,
    OmoEinfo lif.(node) lif.(eid) eVlif ∗
    NodeTracked' γr γgn γn n ∗ LinkPointsTo γr lif γn ∗
    ⌜ last p = Some lif ∧ (loc_event_msg eVlif.(type)).1 = #((Some n) &ₜ tval) ⌝) ∗

  (* Condition on the first edge *)
  (∃ lih, ⌜ p !! 0 = Some lih ∧ lih.(node) = γh ⌝) ∗

  (* Every link in `p` is write event *)
  ([∗ list] li ∈ p, IsWriteEvent γr γgn li.(node) li.(eid) 0) ∗

  (* We acquired every message view *)
  ([∗ list] li ∈ p,
    ∃ eVl, OmoEinfo li.(node) li.(eid) eVl ∗ ⊒(loc_event_msg eVl.(type)).2) ∗

  (* It is possible to read each link in the `p` *)
  ([∗ list] li ∈ p,
    [∗ map] k↦M ∈ kM,
      ∃ γk γks M', ⎡ k ↪[γkn]□ (γk, γks) ⎤ ∗ HbIncluded γk li.(node) M M' Persist ∗ OmoUB li.(node) M' li.(eid)) ∗

  (* It is possible to read `mark = true` of all internal nodes
     and we acquired the message view of that message *)
  ([∗ list] li ∈ drop 1 p,
    ∃ n γm γms γmw (e : event_id), NodeTracked' γr γgn li.(node) n ∗
      meta (n >> 3) nroot (γm, γms, γmw) ∗
      ⎡ mono_list_idx_own γmw 1 e ⎤ ∗ OmoSeenEvent γm e ∗
      (∃ eV, OmoEinfo γm e eV ∗ ⊒(loc_event_msg eV.(type)).2) ∗
      [∗ map] k↦M ∈ kM,
        ∃ γk γks M', ⎡ k ↪[γkn]□ (γk, γks) ⎤ ∗ HbIncluded γk γm M M' Persist ∗ OmoUB γm M' e) ∗

  (* `p` is well-defined. *)
  (∀ i li li', ⌜ p !! i = Some li ∧ p !! (i + 1)%nat = Some li' ⌝ -∗
    ∃ eVl n tval,
      OmoEinfo li.(node) li.(eid) eVl ∗
      ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ tval) ⌝ ∗
      NodeTracked' γr γgn li'.(node) n ∗
      LinkPointsTo γr li li'.(node)).

Lemma path_key_monotone p γkn γr γp γgn nodes lb ub l ML :
  ReachableInv γr nodes -∗
  NodesInv γkn γr γp γgn nodes lb ub l ML -∗
  ([∗ list] li ∈ p, IsWriteEvent γr γgn li.(node) li.(eid) 0) -∗
  (∀ i li li', ⌜ p !! i = Some li ∧ p !! (i + 1)%nat = Some li' ⌝ -∗
    ∃ eVl n tval,
      OmoEinfo li.(node) li.(eid) eVl ∗
      ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ tval) ⌝ ∗
      NodeTracked' γr γgn li'.(node) n ∗
      LinkPointsTo γr li li'.(node)) -∗
  ∀ i j li lj, ⌜ p !! i = Some li ∧ p !! j = Some lj ∧ i < j ⌝ -∗
    ∃ (ni nj : loc) (keyvi keyvj : Z),
      NodeTracked' γr γgn li.(node) ni ∗ NodeTracked' γr γgn lj.(node) nj ∗
      (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta ni nroot (genk, keyvi, Vk, Glvl, nxt)) ∗
      (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nj nroot (genk, keyvj, Vk, Glvl, nxt)) ∗
      ⌜ (keyvi < keyvj)%Z ⌝.
Proof.
  iIntros "Hγr Hnodes #BIGp #VALp".
  iInduction p as [|lif p] "IH" using rev_ind.
  { iIntros (i j li lj) "(%Hi & %Hj & %LTij)". done. }

  iDestruct ("IH" with "[] [] Hγr Hnodes") as "#INC".
  { iModIntro. iDestruct (big_sepL_snoc with "BIGp") as "[$ _]". }
  { iModIntro. iIntros (i li li') "[%Hi %HSi]".
    iDestruct ("VALp" $! i with "[]") as "$". iPureIntro.
    apply lookup_lt_Some in HSi as LTSi.
    do 2 (rewrite lookup_app_l; [|lia]). done. }

  destruct (decide (p = [])) as [->|Np].
  { iIntros (i j li lj) "(%Hi & %Hj & %LTij)".
    destruct i, j; try done. lia. }
  have NZp : length p ≠ 0 by destruct p; try done; lia.

  have [plif Hplif] : is_Some (last p) by rewrite last_is_Some.
  rewrite last_lookup' in Hplif.

  iAssert (∃ np nf (keyvnp keyvnf : Z),
    NodeTracked' γr γgn plif.(node) np ∗ NodeTracked' γr γgn lif.(node) nf ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta np nroot (genk, keyvnp, Vk, Glvl, nxt)) ∗
    (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta nf nroot (genk, keyvnf, Vk, Glvl, nxt)) ∗
    ⌜ (keyvnp < keyvnf)%Z ⌝)%I with "[-]" as (????) "(#Tplif & #Tlif & #HMnp & #HMnf & %LTkeyvnpkeyvnf)".
  { iDestruct (big_sepL_lookup _ _ (length p - 1) with "BIGp") as "H".
    { rewrite lookup_app_l; [done|]. lia. }

    iDestruct "H" as (np γw gen) "(Tplif & (%& %keyvnp & %&%&%& HMnp & [%HGlvl %HGlvl']) & IDXgen)".
    iDestruct (ReachableInv_NodeTracked' with "Hγr Tplif") as %plifnodes.
    iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact plifnodes|].
    iDestruct "H" as (??????) "(#T & #HM & Pures & RESl & NMI & BIG)".
    iDestruct (NodeTracked'_agree_1 with "Tplif T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMnp HM") as %EQmeta. inversion EQmeta.
    subst genk0 keyv Vk0 Glvl0 nxt0. clear EQmeta. iClear "HM".

    have [x HGlvl''] : is_Some (Glvl !! 0) by destruct Glvl.
    destruct x as [[γl γls] γw'].
    rewrite !list_lookup_fmap !HGlvl'' in HGlvl, HGlvl'.
    inversion HGlvl. subst γl. clear HGlvl.
    inversion HGlvl'. subst γw'. clear HGlvl'.
    rename HGlvl'' into HGlvl.

    iDestruct (big_sepL_lookup with "BIG") as "H"; [exact HGlvl|]. iSimpl in "H".
    iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
    iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgen") as %Hgen.

    iDestruct ("VALp" $! (length p - 1) with "[]") as "H".
    { iPureIntro. rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq. split; [|done].
      rewrite lookup_app_l; [done|]. lia. }
    iDestruct "H" as (eVplif nf tval) "(plif✓eVplif & %eVplifEV & Tlif & _)".

    destruct (decide (keyvnp = ub)) as [->|NEQkeyvnpub].
    { iEval (rewrite decide_False; [|lia]) in "Link".
      iDestruct "Link" as (?) "[EINFO [%EQwr %EV]]".
      rewrite EQwr in Hgen. destruct gen; [|done]. inversion Hgen.
      iDestruct (OmoEinfo_agree with "plif✓eVplif EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVplifEV. inversion eVplifEV. }

    iEval (rewrite decide_True; [|lia]) in "Link".
    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen|].
    iDestruct "H" as (???? keyvnf ??) "(EINFO & [%EV _] & _ & _ & (%&%& HMnf) & _ & _ & %LT & _)".
    iDestruct (OmoEinfo_agree with "plif✓eVplif EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVplifEV. inversion eVplifEV. subst node' tval0. clear eVplifEV.

    repeat iExists _. iFrame "Tplif Tlif".
    iSplitR; [repeat iExists _; iFrame "HMnp"|].
    iSplitR; [repeat iExists _; iFrame "HMnf"|].
    iPureIntro. lia. }

  iIntros (i j li lj) "(%Hi & %Hj & %LTij)".
  apply lookup_lt_Some in Hj as LTj. rewrite app_length /= in LTj.

  destruct (decide (j = length p)) as [->|NEQj].
  - rewrite lookup_app_l in Hi; [|lia].
    rewrite lookup_app_1_eq in Hj. inversion Hj. subst lj. clear Hj.

    destruct (decide (i = length p - 1)) as [->|NEQi].
    + rewrite Hplif in Hi. inversion Hi. subst li. clear Hi.
      repeat iExists _. iFrame "Tlif Tplif HMnp HMnf".
      iPureIntro. lia.
    + iDestruct ("INC" $! i (length p - 1) with "[]") as "H".
      { iPureIntro. split_and!; try done. lia. }
      iDestruct "H" as (????) "(Tli & Tplif' & HMni & HMnj & %LT)".
      iDestruct (NodeTracked'_agree_1 with "Tplif Tplif'") as %<-. iClear "Tplif'".
      iAssert (⌜ keyvj = keyvnp ⌝)%I with "[-]" as %->.
      { iDestruct "HMnp" as (????) "HM1".
        iDestruct "HMnj" as (????) "HM2".
        iDestruct (meta_agree with "HM1 HM2") as %EQ. inversion EQ. done. }

      repeat iExists _. iFrame "Tli Tlif HMni HMnf". iPureIntro. lia.
  - rewrite !lookup_app_l in Hi, Hj; [|lia..].
    iDestruct ("INC" $! i j with "[]") as "$".
    iPureIntro. done.
Qed.

Lemma find_containing_edge keyv p γkn γr γp γgn nodes lb ub l ML γh :
  (lb ≤ keyv)%Z →
  ReachableInv γr nodes -∗
  NodesInv γkn γr γp γgn nodes lb ub l ML -∗
  (∃ lih, ⌜ p !! 0 = Some lih ∧ lih.(node) = γh ⌝) -∗
  NodeTracked' γr γgn γh l -∗
  ([∗ list] li ∈ p, IsWriteEvent γr γgn li.(node) li.(eid) 0) -∗
  (∀ i li li', ⌜ p !! i = Some li ∧ p !! (i + 1)%nat = Some li' ⌝ -∗
    ∃ eVl n tval,
      OmoEinfo li.(node) li.(eid) eVl ∗
      ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ tval) ⌝ ∗
      NodeTracked' γr γgn li'.(node) n ∗
      LinkPointsTo γr li li'.(node)) -∗
  ( (∃ li, ⌜ li ∈ take (length p - 1) p ⌝ ∗ InEdgeSet γr γgn li keyv)
  ∨ (∃ li n (keyvn : Z), ⌜ last p = Some li ∧ (keyvn ≤ keyv)%Z ⌝ ∗ NodeTracked' γr γgn li.(node) n ∗
      (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta n nroot (genk, keyvn, Vk, Glvl, nxt)))).
Proof.
  iIntros (LElbkeyv) "Hγr Hnodes #INITp #Tγh #BIGp #VALp".
  iInduction p as [|lif p] "IH" using rev_ind.
  { iDestruct "INITp" as (?) "[%Hlookup _]". done. }

  destruct (decide (p = [])) as [->|Np].
  { iAssert (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta l nroot (genk, lb, Vk, Glvl, nxt))%I
      with "[-]" as "#HMl".
    { iDestruct (ReachableInv_NodeTracked' with "Hγr Tγh") as %γhnodes.
      iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact γhnodes|].
      iDestruct "H" as (??????) "(#T & #HMl & Pures & RESl & NMI & BIG)".
      iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
      iDestruct "Pures" as "(_ & _ & _ & _ & %Cond)".
      have EQ : keyv0 = lb by rewrite Cond. subst keyv0.

      repeat iExists _. iFrame "HMl". }

    iDestruct "INITp" as (?) "[%Hlookup %EQlif]".
    inversion Hlookup. subst lih. clear Hlookup.
    iEval (rewrite -EQlif) in "Tγh".
    iRight. repeat iExists _. iFrame "Tγh HMl". iPureIntro. split; [done|]. lia. }
  have NZp : length p ≠ 0 by destruct p; try done; lia.

  iDestruct ("IH" with "[] [] [] Hγr Hnodes") as "#CASE".
  { iModIntro. iDestruct "INITp" as (?) "[%Hlih %EQlih]".
    iExists lih. iPureIntro. split; [|done].
    rewrite lookup_app_l in Hlih; [done|]. lia. }
  { iModIntro. iDestruct (big_sepL_snoc with "BIGp") as "[$ _]". }
  { iModIntro. iIntros (i li li') "[%Hi %HSi]".
    apply lookup_lt_Some in HSi as LTSi.
    iDestruct ("VALp" $! i with "[]") as "$".
    iPureIntro. rewrite !lookup_app_l; [|lia..]. done. }

  iDestruct "CASE" as "[CASE|CASE]".
  { iDestruct "CASE" as (li) "[%liIN InESet]".
    iLeft. iExists li. iFrame "InESet". iPureIntro.
    rewrite elem_of_list_lookup in liIN. destruct liIN as [i Hi].
    rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].

    rewrite elem_of_list_lookup. exists i.
    rewrite app_length /= Nat.add_sub lookup_take_Some. split; [|lia].
    rewrite lookup_app_l; [done|]. lia. }

  iDestruct "CASE" as (plif np keyvnp) "([%LASTp %LEkeyvnpkeyv] & Tplif & HMnp)".
  rewrite last_lookup' in LASTp.

  iDestruct (path_key_monotone with "Hγr Hnodes BIGp VALp") as "#INC".
  iDestruct ("INC" $! (length p - 1) (length p) with "[]") as "H".
  { iPureIntro. rewrite lookup_app_1_eq lookup_app_l; [|lia]. split_and!; try done. lia. }
  iDestruct "H" as (np' nf keyvnp' keyvnf) "(Tplif' & Tlif & HMnp' & HMnf & %LTkeyvnpkeyvnf)".
  iDestruct (NodeTracked'_agree_1 with "Tplif Tplif'") as %<-. iClear "Tplif'".
  iAssert (⌜ keyvnp' = keyvnp ⌝)%I with "[-]" as %->; [|iClear "HMnp'"].
  { iDestruct "HMnp" as (????) "HM1".
    iDestruct "HMnp'" as (????) "HM2".
    iDestruct (meta_agree with "HM1 HM2") as %EQ. inversion EQ. done. }

  destruct (decide (keyv < keyvnf)%Z) as [LTkeyvkeyvnf|LEkeyvnfkeyv].
  - iLeft. iExists plif. iSplitR.
    { iPureIntro. rewrite app_length /= Nat.add_sub take_app_length.
      rewrite elem_of_list_lookup. eexists. done. }

    iDestruct ("VALp" $! (length p - 1) with "[]") as "H".
    { iPureIntro. rewrite Nat.sub_add; [|lia].
      rewrite lookup_app_1_eq lookup_app_l; [|lia]. done. }
    iDestruct "H" as (eVplif ? tval) "(plif✓eVplif & %eVplifEV & Tlif' & _)".
    iDestruct (NodeTracked'_agree_1 with "Tlif Tlif'") as %<-. iClear "Tlif'".

    repeat iExists _. iFrame "Tplif plif✓eVplif HMnf HMnp".
    iPureIntro. split; [done|]. lia.
  - iRight. repeat iExists _. iFrame "Tlif HMnf".
    iPureIntro. rewrite last_snoc. split; [done|]. lia.
Qed.

Lemma get_node_observation li p Vb γkn γr γp γgn nodes lb ub l ML γh :
  li ∈ p →
  ReachableInv γr nodes -∗
  NodesInv γkn γr γp γgn nodes lb ub l ML -∗
  (∃ lih, ⌜ p !! 0 = Some lih ∧ lih.(node) = γh ⌝) -∗
  NodeTracked' γr γgn γh l -∗
  (∃ (genk : nat) (Vk : view) Glvl (nxt : loc), meta l nroot (genk, lb, Vk, Glvl, nxt) ∗ ⌜ Vk ⊑ Vb ⌝) -∗
  ([∗ list] li ∈ p, IsWriteEvent γr γgn li.(node) li.(eid) 0) -∗
  @{Vb} ([∗ list] li ∈ p,
    ∃ eVl, OmoEinfo li.(node) li.(eid) eVl ∗ ⊒(loc_event_msg eVl.(type)).2) -∗
  (∀ i li li', ⌜ p !! i = Some li ∧ p !! (i + 1)%nat = Some li' ⌝ -∗
    ∃ eVl n tval,
      OmoEinfo li.(node) li.(eid) eVl ∗
      ⌜ (loc_event_msg eVl.(type)).1 = #(Some n &ₜ tval) ⌝ ∗
      NodeTracked' γr γgn li'.(node) n ∗
      LinkPointsTo γr li li'.(node)) -∗
  ∃ n,
    NodeTracked' γr γgn li.(node) n ∗
    (∃ (genk : nat) (keyvn : Z) (Vk : view) Glvl (nxt : loc), meta n nroot (genk, keyvn, Vk, Glvl, nxt) ∗ ⌜ Vk ⊑ Vb ⌝).
Proof.
  iIntros (liIN) "Hγr Hnodes #INITp #Tγh #HMl #BIG1p #BIG2p@Vb #VALp".
  rewrite elem_of_list_lookup in liIN. destruct liIN as [i Hi].

  destruct (decide (i = 0)) as [->|NZi].
  { iDestruct "INITp" as (?) "[%Hlih %EQlih]".
    rewrite Hlih in Hi. inversion Hi. subst li. clear Hi.
    iDestruct "HMl" as (????) "[HMl %Le]".
    iEval (rewrite -EQlih) in "Tγh".

    repeat iExists _. iFrame "Tγh".
    repeat iExists _. iFrame "HMl". iPureIntro. solve_lat. }

  apply lookup_lt_Some in Hi as LTi.
  have [pli Hpli] : is_Some (p !! (i - 1)) by rewrite lookup_lt_is_Some; lia.
  iDestruct (big_sepL_lookup with "BIG1p") as "H"; [exact Hpli|].
  iDestruct "H" as (np γw gen) "(Tpli & (%&%&%&%&%& HMnp & [%HGlvl %HGlvl']) & IDXgen)".

  iDestruct (ReachableInv_NodeTracked' with "Hγr Tpli") as %plinodes.
  iDestruct (big_sepS_elem_of with "Hnodes") as "H"; [exact plinodes|].
  iDestruct "H" as (??????) "(#T & #HM & Pures & RES & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tpli T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMnp HM") as %EQmeta. inversion EQmeta.
  subst genk0 keyv0 Vk0 Glvl0 nxt0. clear EQmeta. iClear "HM".

  have [x HGlvl''] : is_Some (Glvl !! 0) by destruct Glvl.
  destruct x as [[γl γls] γw'].
  rewrite !list_lookup_fmap !HGlvl'' in HGlvl, HGlvl'.
  inversion HGlvl. subst γl. clear HGlvl.
  inversion HGlvl'. subst γw'. clear HGlvl'.
  rename HGlvl'' into HGlvl.

  iDestruct (big_sepL_lookup with "BIG") as "H"; [exact HGlvl|]. iSimpl in "H".
  iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
  iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgen") as %Hgen.

  iDestruct ("VALp" $! (i - 1) with "[]") as "H".
  { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }
  iDestruct "H" as (eVpli ni tval) "(pli✓eVpli & %eVpliEV & Tli & _)".

  destruct (decide (keyv = ub)) as [->|NEQkeyvub].
  { iEval (rewrite decide_False; [|lia]) in "Link".
    iDestruct "Link" as (?) "[EINFO [%EQwr %EV]]".
    rewrite EQwr in Hgen. destruct gen; [|done]. inversion Hgen.
    iDestruct (OmoEinfo_agree with "pli✓eVpli EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVpliEV. inversion eVpliEV. }

  iEval (rewrite decide_True; [|lia]) in "Link".
  iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen|].
  iDestruct "H" as (???????) "(EINFO & [%EV _] & _ & _ & (%&%& HMni) & _ & (_ & %Le & _) & _)".
  iDestruct (OmoEinfo_agree with "pli✓eVpli EINFO") as %<-. iClear "EINFO".
  rewrite EV in eVpliEV. inversion eVpliEV. subst node' tval0. clear eVpliEV.

  iDestruct (big_sepL_lookup_obj with "BIG2p@Vb") as "H"; [exact Hpli|].
  iDestruct "H" as (?) "[EINFO ⊒Vm@Vb]".
  iEval (rewrite view_at_objective_iff) in "EINFO".
  iDestruct (OmoEinfo_agree with "pli✓eVpli EINFO") as %<-. iClear "EINFO".
  iEval (rewrite EV /= view_at_unfold monPred_at_in) in "⊒Vm@Vb".
  iDestruct "⊒Vm@Vb" as %LeVmVb.

  iExists _. iFrame "Tli".
  repeat iExists _. iFrame "HMni". iPureIntro. solve_lat.
Qed.

Lemma removeMin_spec :
  queue_delete_spec' →
  removeMin_spec' code_priority_queue.removeMin Key SeenKey MaxLevel KeyDomain.
Proof.
  intros queue_delete_spec.
  rewrite /removeMin_spec'. intros. rename V into V0.
  iIntros "#⊒V0 #MaxLevel #KeyDomain #BIGkM" (Φ) "AU".
  iDestruct "MaxLevel" as (??????) "Hγg".
  iDestruct "KeyDomain" as (?????) "[Hγg' %LTlbub]".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

  iAssert (∃ γh Vkh (Glvlh : list (gname * gname * gname)) (nxth : loc),
    InternInv N γg l ∗ NodeTracked' γr γgn γh l ∗ InitNode γr γh ∗
    meta l nroot (0, lb, Vkh, Glvlh, nxth) ∗ OmoEview γh {[0]} ∗ ⊒Vkh)%I
    with "[-]" as (????) "(#SInv & #Tγh & #Iγh & #HMl & #⊒Mh₀ & #⊒Vkh)".
  { have [k kIN] : ∃ k, k ∈ dom kM.
    { exists (lb + 1)%Z. rewrite EQdomkM elem_of_list_to_set elem_of_list_lookup.
      exists 0. rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
      rewrite (_: 0%nat + (lb + 1) = lb + 1)%Z; [|lia]. done. }

    rewrite elem_of_dom in kIN. destruct kIN as [M kMk].
    iDestruct (big_sepM_lookup with "BIGkM") as "H"; [exact kMk|].

    iDestruct "H" as (????????? γh Vkh)
      "(Hγg' & _ & _ & SInv & Tγh & Iγh & (%&%& HMl) & ⊒Mh & ⊒Vkh & _)".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

    repeat iExists _. iFrame "SInv Tγh Iγh HMl ⊒Mh ⊒Vkh". }

  iCombine "⊒Vkh BIGkM" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0') "(⊒V0' & %LeV0V0' & [⊒Vkh@V0' BIGkM@V0'])".
  iClear "RES".
  iEval (rewrite view_at_unfold monPred_at_in) in "⊒Vkh@V0'".
  iDestruct "⊒Vkh@V0'" as %LeVkhV0'.

  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (lo) "([†lo|%] & lo↦ & _)"; [|lia].

  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access: non-atomically read `next` field of `l` *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 ML1 kN1) "(%nodes1 & %LP1 & %LPN1 & %NG1 & Hγg' & Hγr1 & Hγkn1 & Hγp1 & Hγgn1 &
    HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1 ML1. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tγh") as %γhnodes1.
  iDestruct (big_sepS_elem_of_acc with "Hnodes1") as "[H Hnodes1]"; [exact γhnodes1|].
  iDestruct "H" as (??????) "(#T & #HM & Pures & RESl & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMl HM") as %EQmeta. inversion EQmeta.
  subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "RESl") as "[RESl RESl']".
  iDestruct (view_at_elim with "⊒Vkh RESl'") as "(_ & _ & #⊒Glvlh & (%q1 & l₀↦ & l₁↦ & l₂↦))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes1" with "[Pures BIG RESl NMI]") as "Hnodes1".
  { repeat iExists _. iFrame "Tγh HMl Pures RESl BIG NMI". }
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HkN1 HLP1 HLnode1 Hnodes1]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr1 Hγkn1 Hγp1 Hγgn1 HkN1 HLP1 HLnode1 Hnodes1 TNG1". done. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (!ᵃᶜ _)%E.

  (* Inv access: get successor of `l` on 0th level *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
    HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

  iMod (OmoEview_update_all with "Hγg HkN2 BIGkM ⊒Mh₀") as (Mh) "(HkN2 & #⊒Mh & _ & #kM⊢Mh)"; [done..|].

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tγh") as %γhnodes2.
  iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact γhnodes2|].
  iDestruct "H" as (??????) "(#T & #HM & (%Glvlhγh & %LElenGlvlh & %EQlenGlvlh &
    %VALlb & %CONDlblb) & RESl & NMI & BIGGlvlh)".
  iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMl HM") as %EQmeta. inversion EQmeta.
  subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

  have [[[γh' γsh] γwh] Glvlh0] : is_Some (Glvlh !! 0) by destruct Glvlh.
  rewrite !list_lookup_fmap Glvlh0 in Glvlhγh.
  inversion Glvlhγh. subst γh'. clear Glvlhγh.
  iDestruct (big_sepL_lookup_acc with "BIGGlvlh") as "[H BIGGlvlh]"; [exact Glvlh0|]. iSimpl in "H".
  iDestruct "H" as (El2 omol2 mo2 Vb2) "(Ml2● & omol2↦ & Hγwh● & #Linkl2 & NLL2)".
  iDestruct (mono_list_lb_own_get with "Hγwh●") as "#Hγwh◯₂".

  wp_apply (append_only_loc_acquire_read with "[$Ml2● $⊒Mh $omol2↦ $⊒V0']"); [solve_ndisj|].
  iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
    "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & _ & #el2=eln2 & #⊒V2 & #⊒Ml2@V2 & omol2↦)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV0'Vl2V2 & eVln2EV & eVln2SYNC).

  iEval (rewrite decide_True; [|lia]) in "Linkl2".
  iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
  iDestruct "H" as (? n2 tval2 ? keyvn2 Vk2 Glvl2) "(EINFO & [%EV %CONDtval2] & _ & _ &
    (%genk2 & %nxt2 & HMn2) & _ & (%NZGlvl2 & %LEVk2Vl2 & _) & %LTlbkeyvn2 & _ & _ &
    (%γn2 & Tγn2 & el2↦ₗγn2) & _)".
  iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
  rewrite eVl2EV in EV. inversion EV. subst vl2 Vm. clear EV.
  destruct CONDtval2 as [-> | [-> H]]; [|done].

  (* Close the invariant *)
  iDestruct ("BIGGlvlh" with "[$Ml2● $omol2↦ Hγwh● NLL2]") as "BIGGlvlh".
  { rewrite omo_insert_r_write_op. iFrame "Hγwh● NLL2".
    iEval (rewrite decide_True; [|lia]). iFrame "Linkl2". }
  iDestruct ("Hnodes2" with "[RESl BIGGlvlh NMI]") as "Hnodes2".
  { repeat iExists _. iFrame "Tγh HMl RESl BIGGlvlh NMI".
    iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvlh0. done. }
  iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2 TNG2". done. }

  iModIntro. wp_let.

  (* Prepare loop invariant *)
  iAssert (∃ p3 n3, ⌜ n3 = n2 ⌝ ∗ LoopInv p3 n3 γkn γr γgn γh kM)%I
    with "[-]" as (??) "[%EQ #Linv]".
  { iExists [Link γh el2],n2. iSplitR; [done|].
    iSplit; last iSplit; last iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
    - iSplitL.
      + iExists _. iSplitR; [done|]. iFrame "Iγh".
      + iIntros (i li1 li2) "[%Hi %HSi]". by destruct i.
    - iExists (Link γh el2),_,_,_. iFrame "el2✓eVl2 Tγn2 el2↦ₗγn2".
      iPureIntro. rewrite eVl2EV. done.
    - iExists _. iPureIntro. done.
    - iApply big_sepL_singleton.
      repeat iExists _. iFrame "Tγh HMl".
      iDestruct (mono_list_idx_own_get genl2 with "Hγwh◯₂") as "$"; [done|].
      iPureIntro. rewrite !list_lookup_fmap Glvlh0. done.
    - iApply big_sepL_singleton. iFrame "el2✓eVl2". iEval (rewrite eVl2EV).
      iApply (monPred_in_mono with "⊒V2"). simpl. solve_lat.
    - iApply big_sepL_singleton. iApply big_sepM_forall.
      iIntros (k M Hk).

      iDestruct (big_sepM_lookup with "kM⊢Mh") as "H"; [exact Hk|].
      iDestruct "H" as (?? Mh') "($ & $ & %SubMh'Mh)".

      iApply (big_sepS_subseteq with "UBl2"). done.
    - iSimpl. done.
    - iIntros (i li li') "[%Hi %HSi]". by destruct i. }

  iDestruct (view_at_intro_incl with "Linv ⊒V2") as (V3) "(⊒V3 & %LeV2V3 & Linv@V3)".
  iClear "Linv".

  iEval (rewrite -EQ). clear EQ.
  iLöb as "IH" forall (n3 p3 V3 LeV2V3) "Linv@V3 ⊒V3".

  iPoseProof "Linv@V3" as "(p3✓ & (%lif & %eVlif & %γn3 & %tvalif & lif✓eVlif & Tγn3 & lif↦ₗγn3 &
    [%LASTp3 %eVlifEV]) & INITp3 & BIG1p3 & BIG2p3@V3 & BIG3p3 & BIG4p3@V3 & VALp3)".
  iEval (rewrite view_at_objective_iff) in "p3✓ lif✓eVlif Tγn3 lif↦ₗγn3 INITp3 BIG1p3 BIG3p3 VALp3".

  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access: non-atomically read `next` field of `n3` *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn4 γr4 γp4 γgn4 lb4 ub4 ML4 kN4) "(%nodes4 & %LP4 & %LPN4 & %NG4 & Hγg' & Hγr4 & Hγkn4 & Hγp4 & Hγgn4 &
    HkN4 & Hnodes4 & HLP4 & HLnode4 & #TNG4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4 & %LPl4 & %LTlb4ub4))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn4 γr4 γp4 γgn4 lb4 ub4 ML4. clear EQgname. iClear "Hγg'".

  iAssert (∃ (genk3 : nat) (keyvn3 : Z) Vkn3 (Glvln3 : list (gname * gname * gname)) (nxtn3 : loc),
    meta n3 nroot (genk3, keyvn3, Vkn3, Glvln3, nxtn3) ∗ ⌜ Vkn3 ⊑ V3 ⌝)%I
    with "[-]" as (?????) "[#HMn3 %LeVkn3V3]".
  { rewrite last_lookup' in LASTp3.
    iDestruct (big_sepL_lookup with "BIG1p3") as "H"; [exact LASTp3|].
    iDestruct "H" as (nf γwf genf) "(Tlif & (%genkf & %keyvnf & %Vkf & %Glvlf & %nxtf &
      HMnf & [%Glvlf1 %Glvlf2]) & IDXlif)".

    iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tlif") as %lifnodes4.
    iDestruct (big_sepS_elem_of_acc with "Hnodes4") as "[H Hnodes4]"; [exact lifnodes4|].
    iDestruct "H" as (??????) "(#T & #HM & (%Glvlflif & %LElenGlvlf & %EQlenGlvlf &
      %VALkeyvnf & %CONDkeyvnflb) & RESnf & NMI & BIG)".
    iDestruct (NodeTracked'_agree_1 with "Tlif T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMnf HM") as %EQmeta. inversion EQmeta.
    subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

    have [[[x γsf] y] Glvlf0] : is_Some (Glvlf !! 0) by destruct Glvlf.
    rewrite !list_lookup_fmap !Glvlf0 in Glvlf1 Glvlf2.
    inversion Glvlf1. inversion Glvlf2. subst x y. clear Glvlf1 Glvlf2.

    iDestruct (big_sepL_lookup with "BIG") as "H"; [exact Glvlf0|]. iSimpl in "H".
    iDestruct "H" as (????) "(Ml● & omol↦ & Hγwf● & #Link & _)".
    iDestruct (mono_list_auth_idx_lookup with "Hγwf● IDXlif") as %Hgenf.

    destruct (decide (keyvnf = ub)) as [->|NEQkeyvnfub].
    { iEval (rewrite decide_False; [|lia]) in "Link".
      iDestruct "Link" as (eVl) "[EINFO [%EQwr %eVlEV]]".
      rewrite EQwr in Hgenf. destruct genf; [|done]. inversion Hgenf.

      iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
      rewrite eVlEV in eVlifEV. inversion eVlifEV. }

    iEval (rewrite decide_True; [|lia]) in "Link".
    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgenf|].
    iDestruct "H" as (??? Vm keyvn3 Vkn3 Glvln3) "(EINFO & [%EV _] & _ & _ &
      (%genk3 & %nxtn3 & HMn3) & _ & (_ & %Le & _) & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVlifEV. inversion eVlifEV. subst node' tval. clear eVlifEV.

    iDestruct (big_sepL_lookup_obj with "BIG2p3@V3") as "H"; [exact LASTp3|].
    iDestruct "H" as (?) "[EINFO ⊒Vm@V3]".
    iEval (rewrite view_at_objective_iff) in "EINFO".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    iEval (rewrite EV /= view_at_unfold monPred_at_in) in "⊒Vm@V3".
    iDestruct "⊒Vm@V3" as %LeVmV3.

    iFrame "HMn3". iPureIntro. solve_lat. }

  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tγn3") as %γn3nodes4.
  iDestruct (big_sepS_elem_of_acc with "Hnodes4") as "[H Hnodes4]"; [exact γn3nodes4|].
  iDestruct "H" as (??????) "(#T & #HM & (%Glvl3γn3 & %LElenGlvl3 & %EQlenGlvl3 &
    %VALkeyvn3 & %CONDkeyvn3lb) & RESn3 & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMn3 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "RESn3") as "[RESn3 RESn3']".
  iDestruct (view_at_mono_2 _ V3 with "RESn3'") as "RESn3'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V3 RESn3'") as "(_ & _ & #⊒Glvln3 & (%q4 & n3₀↦ & n3₁↦ & n3₂↦))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes4" with "[BIG RESn3 NMI]") as "Hnodes4".
  { repeat iExists _. iFrame "Tγn3 HMn3 RESn3 BIG NMI". done. }
  iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4 TNG4". done. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (!ᵃᶜ _)%E.

  (* Inv access: get successor of `n3` on 0th level *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
    HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

  have [[[x γs3] γw3] Glvln30] : is_Some (Glvln3 !! 0) by destruct Glvln3.
  rewrite !list_lookup_fmap Glvln30 in Glvl3γn3. inversion Glvl3γn3. subst x. clear Glvl3γn3.
  iDestruct (big_sepL_lookup with "⊒Glvln3") as "⊒Mn3"; [exact Glvln30|]. iSimpl in "⊒Mn3".

  iMod (OmoEview_update_all with "Hγg HkN5 BIGkM ⊒Mn3") as (Mn3) "(HkN5 & #Seen & _ & #kM⊢Mn3)"; [done..|].
  iClear "⊒Mn3". iRename "Seen" into "⊒Mn3".

  iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tγn3") as %γn3nodes5.
  iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γn3nodes5|].
  iDestruct "H" as (??????) "(#T & #HM & _ & RESn3 & NMI & BIGGlvln3)".
  iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMn3 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (big_sepL_lookup_acc with "BIGGlvln3") as "[H BIGGlvln3]"; [exact Glvln30|]. iSimpl in "H".
  iDestruct "H" as (El5 omol5 mo5 Vb5) "(Ml5● & omol5↦ & Hγw3● & #Linkl5 & NLL5)".
  iDestruct (mono_list_lb_own_get with "Hγw3●") as "#Hγw3◯₅".

  wp_apply (append_only_loc_acquire_read with "[$Ml5● $⊒Mn3 $omol5↦ $⊒V3]"); [solve_ndisj|].
  iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
    "(Pures & Ml5● & _ & #UBl5 & #el5✓eVl5 & _ & #el5=eln5 & #⊒V5 & #⊒Ml5@V5 & omol5↦)".
  iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV3Vl5V5 & eVln5EV & eVln5SYNC).

  destruct (decide (keyvn3 = ub)) as [->|NEQkeyvn3ub].
  { (* We arrived at the sentinel node with maximal key.
       We decide that the queue is empty and commit here *)
    iEval (rewrite decide_False; [|lia]) in "Linkl5".
    iDestruct "Linkl5" as (?) "[EINFO [%EQwr5 %EV]]".
    rewrite EQwr5 in Eqgenl5. destruct genl5; [|done].
    inversion Eqgenl5. subst el5. clear Eqgenl5.
    iDestruct (OmoEinfo_agree with "el5✓eVl5 EINFO") as %<-. iClear "EINFO".
    rewrite eVl5EV in EV. inversion EV. subst vl5 Vl5. clear EV.

    iDestruct ("BIGGlvln3" with "[$Ml5● $omol5↦ Hγw3● NLL5]") as "BIGGlvln3".
    { rewrite omo_insert_r_write_op. iFrame "Hγw3● NLL5".
      iEval (rewrite decide_False; [|lia]). iFrame "el5✓eVl5".
      iPureIntro. done. }
    iDestruct ("Hnodes5" with "[$Tγn3 $HMn3 $RESn3 $BIGGlvln3 $NMI]") as "Hnodes5".
    { iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvln30. done. }

    iMod "AU" as (kE) "[H [_ Commit]]".
    iDestruct "H" as "[%EQdomkE BIGkE]".

    (* Insert `Lookup false` to every per-key history *)
    iAssert (|==>
      ReachableInv γr nodes5 ∗
      PerKeyOmoInv γkn γr γgn kN5 lb ∗
      NodesInv γkn γr γp γgn nodes5 lb ub l ML ∗
      LatestPath γkn γr γp γgn LP5 ∗
      LnodeInv LP5 ub ∗
      ⎡ ghost_map_auth γp 1 (gset_to_gmap 0 LPN5) ⎤ ∗
      [∗ map] k↦E ∈ kE,
      if decide (k < lb + 1 + (Z.to_nat (ub - lb - 1)))%Z
        then AddEvent Key SeenKey (Lookup false) N γg l k E V0 kM
        else Key γg l k E
    )%I with "[BIGkE Hγr5 HkN5 Hnodes5 HLP5 HLnode5 Hγp5]" as ">H".
    { move: (Z.to_nat (ub - lb - 1)) => idx.
      iInduction idx as [|idx] "IH'".
      { iModIntro. iFrame "Hγr5 HkN5 Hnodes5 HLP5 HLnode5 Hγp5".
        iApply (big_sepM_impl with "BIGkE"). iModIntro.
        iIntros (i x Hi) "Key".

        have IN : i ∈ dom kE by rewrite elem_of_dom Hi.
        rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup in IN.
        destruct IN as [j Hj]. apply lookup_Zseq_Some in Hj as CONDi.
        iEval (rewrite decide_False; [|lia]). iFrame "Key". }

      iMod ("IH'" with "BIGkE Hγr5 HkN5 Hnodes5 HLP5 HLnode5 Hγp5") as "(Hγr5 & HkN5 & Hnodes5 &
        HLP5 & HLnode5 & Hγp5 & BIGkE)". iClear "IH'".
      destruct (decide (idx < Z.to_nat (ub - lb - 1))) as [CONDidx|CONDidx]; last first.
      { iModIntro. iFrame "Hγr5 HkN5 Hnodes5 HLP5 HLnode5 Hγp5".
        iApply (big_sepM_impl with "BIGkE"). iModIntro.
        iIntros (i x Hi) "H".

        have IN : i ∈ dom kE by rewrite elem_of_dom Hi.
        rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup in IN.
        destruct IN as [j Hj]. apply lookup_Zseq_Some in Hj as CONDi.

        iEval (rewrite decide_True; [|lia]) in "H".
        iEval (rewrite decide_True; [|lia]). iFrame "H". }

      set keyv := (lb + 1 + idx)%Z.
      have IN : keyv ∈ dom kE.
      { rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup.
        exists idx. rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
        rewrite (_: idx + (lb + 1) = keyv)%Z; [|lia]. done. }
      rewrite elem_of_dom in IN. destruct IN as [Ek kEkeyv].

      iDestruct (big_sepM_delete with "BIGkE") as "[Key BIGkE]"; [exact kEkeyv|].
      iEval (rewrite decide_False; [|lia]) in "Key".
      iDestruct "Key" as (????????? omok stlistk) "(Hγg' & #keyv↪γ & Mk●)".
      iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
      subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

      have keyvkN5 : keyv ∈ dom kN5 by apply VALdom5; lia.
      rewrite elem_of_dom in keyvkN5. destruct keyvkN5 as [x HkN5keyv].
      iDestruct (big_sepM_delete with "HkN5") as "[H HkN5]"; [exact HkN5keyv|].
      iDestruct "H" as (?? Ek5 omok5 γkg GL5) "([-> %EQlenGL5] & #GNγk & keyv↪γ' &
        Mk●' & GL5● & HGL5 & HBlinks5)".
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
      iDestruct (OmoAuth_agree with "Mk● Mk●'") as %(_ & -> & -> & ->).
      iCombine "Mk● Mk●'" as "Mk●".
      iDestruct (OmoAuth_Linearizable with "Mk●") as %OMO_GOODk.
      apply omo_stlist_length in OMO_GOODk as EQlenSTk.
      rewrite fmap_length in EQlenSTk.

      (* Find the containing edge for this key *)
      iDestruct (find_containing_edge keyv (p3 ++ [Link γn3 0])
        with "Hγr5 Hnodes5 [] Tγh [] []") as "#CASE"; [lia|..].
      { iDestruct "INITp3" as (?) "[%Hlih %EQlih]".
        iExists lih. iPureIntro. split; [|done].
        rewrite lookup_app_l; [done|].
        apply lookup_lt_Some in Hlih. lia. }
      { iApply big_sepL_snoc. iFrame "BIG1p3".
        repeat iExists _. iFrame "Tγn3".
        iDestruct (mono_list_idx_own_get 0 with "Hγw3◯₅") as "$"; [by rewrite EQwr5|].
        repeat iExists _. iFrame "HMn3". iPureIntro.
        rewrite !list_lookup_fmap Glvln30. done. }
      { iIntros (i li li') "[%Hi %HSi]".
        apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.

        destruct (decide (i = length p3 - 1)) as [->|NEQi].
        - rewrite last_lookup' in LASTp3. apply lookup_lt_Some in LASTp3 as LTp3.
          rewrite lookup_app_l in Hi; [|lia].
          rewrite LASTp3 in Hi. inversion Hi. subst li. clear Hi.
          rewrite Nat.sub_add in HSi; [|lia].
          rewrite lookup_app_1_eq in HSi. inversion HSi. subst li'. clear HSi.

          repeat iExists _. iFrame "lif✓eVlif Tγn3 lif↦ₗγn3". iPureIntro.
          rewrite eVlifEV. done.
        - rewrite !lookup_app_l in Hi, HSi; [|lia..].
          iDestruct ("VALp3" $! i with "[]") as "$".
          iPureIntro. done. }

      iDestruct "CASE" as "[CASE|CASE]"; last first.
      { (* Derive contradiction *)
        iDestruct "CASE" as (???) "([%LAST %LE] & T & HM)".
        rewrite last_snoc in LAST. inversion LAST. subst li. clear LAST.
        iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".

        iAssert (⌜ keyvn = ub ⌝)%I with "[-]" as %->; [|iClear "HM"].
        { iDestruct "HM" as (????) "HM".
          iDestruct (meta_agree with "HMn3 HM") as %EQ.
          inversion EQ. done. }

        lia. }

      iDestruct "CASE" as (li) "[%liIN InESetli]".
      rewrite app_length /= Nat.add_sub take_app_length in liIN.

      iAssert (∃ gen Vst opli, LinkTrackedByOMO γkn li.(node) li.(eid) keyv gen (false, Vst) ∗ ⌜ Vst ⊑ V5 ⌝ ∗
        OldestPath γr li.(node) opli ∗
        @{V5} ([∗ list] li' ∈ (li :: opli),
          OmoSeenEventS γr γgn li'.(node) li'.(eid) ∗
          EdgeSetInv γr γgn li' (EdgeSetInvSeen γkn γr γgn li')))%I
        with "[-]" as (???) "(#LTBOli & %LeVstV5 & #OPli & #⊒liopli@V5)".
      { iDestruct (big_sepL_elem_of with "BIG1p3") as "H"; [exact liIN|].
        iDestruct "H" as (n γw genli) "(Tli & (%& %keyvn &%&%&%& HMn & [%HGlvl %HGlvl']) & IDXgenli)".

        iAssert (⌜ Vk ⊑ V5 ⌝)%I with "[-]" as %LeVkV5.
        { iDestruct (get_node_observation with "Hγr5 Hnodes5 INITp3 Tγh [] BIG1p3 BIG2p3@V3 VALp3") as "#H".
          { exact liIN. } { repeat iExists _. iFrame "HMl". iPureIntro. clear -LeVkhV0' LeV0'Vl2V2 LeV2V3. solve_lat. }
          iDestruct "H" as (?) "[T (%&%&%&%&%& HM & %Le)]".
          iDestruct (NodeTracked'_agree_1 with "Tli T") as %<-. iClear "T".
          iDestruct (meta_agree with "HMn HM") as %EQ. inversion EQ.
          subst genk0 keyvn0 Vk0 Glvl0 nxt0. clear EQ. iPureIntro. solve_lat. }

        iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tli") as %linodes5.
        iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact linodes5|].
        iDestruct "H" as (??????) "(#T & #HM & Pures & RES & NMI & BIGGlvl)".
        iDestruct (NodeTracked'_agree_1 with "Tli T") as %<-. iClear "T".
        iDestruct (meta_agree with "HMn HM") as %EQmeta. inversion EQmeta.
        subst genk0 keyv0 Vk0 Glvl0 nxt0. clear EQmeta. iClear "HM".

        iDestruct (view_at_mono_2 _ V5 with "RES") as "RES"; [solve_lat|].
        iDestruct "RES" as "[(%opli & #OPli & #⊒opli@V5) _]".
        iEval (rewrite view_at_objective_iff) in "OPli".

        have [x HGlvl''] : is_Some (Glvl !! 0) by destruct Glvl.
        destruct x as [[γl γls] γw'].
        rewrite !list_lookup_fmap !HGlvl'' in HGlvl HGlvl'.
        inversion HGlvl. subst γl. clear HGlvl.
        inversion HGlvl'. subst γw'. clear HGlvl'.
        rename HGlvl'' into HGlvl.

        iDestruct (big_sepL_lookup with "BIGGlvl") as "H"; [exact HGlvl|]. iSimpl in "H".
        iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
        iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgenli") as %Hgenli.

        destruct (decide (keyvn = ub)) as [->|NEQkeyvnub].
        { (* Derive contradiction *)
          iEval (rewrite decide_False; [|lia]) in "Link".
          iDestruct "Link" as (?) "[EINFO [%EQwr %EV]]".

          rewrite elem_of_list_lookup in liIN.
          destruct liIN as [i Hi]. apply lookup_lt_Some in Hi as LTi.
          destruct (decide (i = length p3 - 1)) as [->|NEQi].
          - rewrite -last_lookup' LASTp3 in Hi. inversion Hi. subst li. clear Hi.
            rewrite EQwr in Hgenli. destruct genli; [|done]. inversion Hgenli.
            iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
            rewrite EV in eVlifEV. inversion eVlifEV.
          - have [li' Hi'] : is_Some (p3 !! (i + 1)) by rewrite lookup_lt_is_Some; lia.
            iDestruct ("VALp3" $! i with "[]") as "H"; [done|].
            iDestruct "H" as (???) "(EINFO' & %EV' & T)".
            rewrite EQwr in Hgenli. destruct genli; [|done]. inversion Hgenli.
            iDestruct (OmoEinfo_agree with "EINFO EINFO'") as %<-. iClear "EINFO'".
            rewrite EV in EV'. inversion EV'. }

        iEval (rewrite decide_True; [|lia]) in "Link".
        iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgenli|].
        iDestruct "H" as (eVli n' ? Vm keyvn' ??) "(li✓eVli & [%eVliEV _] & _ & _ & (%&%& HMn') & _ & _ &
          _ & Seen1 & Seen2 & _ & LTBO & BIGLTBO)".
        iEval (rewrite (_: Link li.(node) li.(eid) = li); [|by destruct li]) in "Seen2".

        iAssert (⌜ Vm ⊑ V5 ⌝)%I with "[-]" as %LeVmV5.
        { rewrite elem_of_list_lookup in liIN.
          destruct liIN as [i Hi].
          iDestruct (big_sepL_lookup_obj with "BIG2p3@V3") as "H"; [exact Hi|].
          iDestruct "H" as (?) "[EINFO ⊒Vm@V3]".
          iEval (rewrite view_at_objective_iff) in "EINFO".
          iDestruct (OmoEinfo_agree with "li✓eVli EINFO") as %<-. iClear "EINFO".
          iEval (rewrite eVliEV /= view_at_unfold monPred_at_in) in "⊒Vm@V3".
          iDestruct "⊒Vm@V3" as %LeVmV3.
          iPureIntro. clear -LeVmV3 LeV3Vl5V5. solve_lat. }

        iAssert (⌜ (keyvn ≤ keyv < keyvn')%Z ⌝)%I with "[-]" as %CONDkeyv.
        { iDestruct "InESetli" as (??????) "(Tli' & EINFO & HM1 & HM2 & [%EV %CONDkeyv])".
          iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".

          iAssert (⌜ keyv1 = keyvn ⌝)%I with "[-]" as %->; [|iClear "HM1"].
          { iDestruct "HM1" as (????) "HM1".
            iDestruct (meta_agree with "HMn HM1") as %EQ.
            inversion EQ. done. }

          iDestruct (OmoEinfo_agree with "li✓eVli EINFO") as %<-. iClear "EINFO".
          rewrite eVliEV in EV. inversion EV. subst node2 tval0. clear EV.

          iAssert (⌜ keyv2 = keyvn' ⌝)%I with "[-]" as %->; [|iClear "HM2"].
          { iDestruct "HM2" as (????) "HM2".
            iDestruct (meta_agree with "HMn' HM2") as %EQ.
            inversion EQ. done. }

          iPureIntro. lia. }

        destruct (decide (keyvn = keyv)) as [->|NEQkeyvnkeyv].
        - iAssert (∃ gen Vst, LinkTrackedByOMO γkn li.(node) li.(eid) keyv gen (false, Vst) ∗ ⌜ Vst ⊑ V5 ⌝)%I
            with "[-]" as (??) "[#LTBO' %LeVstV5]".
          { iDestruct "NMI" as (γm γms γmw ????) "(#HMn₃ & Mm● & omom↦ & Hγmw● & _ & _ & #LTBO')".

            (* Prove that we have read `mark = true` on this node `li.(node)` *)
            rewrite elem_of_list_lookup in liIN. destruct liIN as [i Hi].
            apply lookup_lt_Some in Hi as LTi.
            destruct (decide (i = 0)) as [->|NZi].
            { (* Derive contradiction *)
              iDestruct "INITp3" as (?) "[%Hlih %EQli]".
              rewrite Hi in Hlih. inversion Hlih. subst lih. clear Hlih.
              iEval (rewrite EQli) in "Tli".
              iDestruct (NodeTracked'_agree_1 with "Tγh Tli") as %<-. iClear "Tli".
              iDestruct (meta_agree with "HMl HMn") as %EQ. inversion EQ.
              subst genk keyv Vk Glvl nxt. clear EQ. lia. }

            iDestruct (big_sepL_lookup_obj _ _ (i - 1) with "BIG4p3@V3") as "H".
            { rewrite lookup_drop (_: 1 + (i - 1) = i); [|lia]. done. }
            iDestruct "H" as (???? e) "(Tli' & HMn₃' & IDXe & _ & (%eV & e✓eV & ⊒eV@V3) & _)".
            iEval (rewrite view_at_objective_iff) in "Tli' HMn₃' IDXe e✓eV".
            iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".
            iDestruct (meta_agree with "HMn₃ HMn₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn₃'".

            iDestruct (mono_list_auth_idx_lookup with "Hγmw● IDXe") as %He.
            iEval (rewrite He) in "LTBO'".
            iDestruct "LTBO'" as (? Vm') "(EINFO & %eVEV & (%& %Vst & LTBO' & %LeVstVm'))".
            iDestruct (OmoEinfo_agree with "e✓eV EINFO") as %<-. iClear "EINFO".
            iEval (rewrite eVEV /= view_at_unfold monPred_at_in) in "⊒eV@V3".
            iDestruct "⊒eV@V3" as %LeVm'V3.

            iAssert (LinkTrackedByOMO γkn li.(node) li.(eid) keyv (genk + 1) (false, Vst))%I
              with "[-]" as "#LTBO''".
            { iDestruct "LTBO" as (Vst') "[LTBO _]".
              iDestruct "LTBO" as (???? links j) "(keyv↪γ' & GNγk' & IDXgenk & links◯ & %Hj)".
              iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
              iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".

              iDestruct "LTBO'" as (??? γgl' links' j') "(keyv↪γ' & GNγk' & IDXSgenk & _)".
              iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
              iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".

              iAssert (⌜ γgl' = γgl ⌝)%I with "[-]" as %->.
              { iDestruct (mono_list_auth_idx_lookup with "GL5● IDXSgenk") as %HSgenk.
                iDestruct (big_sepL_lookup with "HGL5") as "H"; [exact HSgenk|].
                iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
                iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
                iDestruct "Cond" as (?) "#IDX".
                iEval (rewrite Nat.add_sub) in "IDX".
                iDestruct (mono_list_idx_agree with "IDXgenk IDX") as %[<- _]%pair_inj. done. }

              repeat iExists _. iFrame "keyv↪γ GNγk IDXSgenk links◯". iPureIntro. done. }

            repeat iExists _. iFrame "LTBO''". iPureIntro.
            clear -LeVstVm' LeVm'V3 LeV3Vl5V5. solve_lat. }

          repeat iExists _. iFrame "LTBO' OPli ⊒opli@V5 Seen1 Seen2".
          iPureIntro. solve_lat.
        - iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyv - keyvn - 1)) with "BIGLTBO") as "H".
          { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
            rewrite (_: Z.to_nat (keyv - keyvn - 1) + (keyvn + 1) = keyv)%Z; [|lia]. done. }
          iDestruct "H" as (gen Vst) "[LTBO' %LeVstVm]".

          repeat iExists _. iFrame "LTBO' OPli ⊒opli@V5 Seen1 Seen2".
          iPureIntro. solve_lat. }

      iDestruct "LTBOli" as (??????) "(keyv↪γ' & GNγk' & IDXgen & links◯ & %linksi)".
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
      iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
      iDestruct (mono_list_auth_idx_lookup with "GL5● IDXgen") as %GL5gen.

      have IN : keyv ∈ dom kM.
      { rewrite EQdomkM -EQdomkE elem_of_dom kEkeyv. done. }
      rewrite elem_of_dom in IN. destruct IN as [M kMkeyv].

      iAssert (⌜ OmoUBgen omok5 M gen ⌝)%I with "[-]" as %UBgen.
      { iDestruct (OldestPath_get_from_InitNode with "Iγh") as "OPγh".

        rewrite elem_of_list_lookup in liIN.
        destruct liIN as [j Hj]. apply lookup_lt_Some in Hj as LTj.
        iAssert (PathConsistency γr ([] ++ take (S j) p3))%I with "[-]" as "#PATH✓".
        { rewrite (_: [] ++ take (S j) p3 = take (S j) p3); [|by clear; simplify_list_eq].
          iSplit.
          - iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
            iExists lih. iEval (rewrite EQlih). iFrame "Iγh".
            iPureIntro. rewrite lookup_take_Some. split; [done|]. lia.
          - iIntros (k li1 li2) "[%Hk %HSk]".
            rewrite !lookup_take_Some in Hk, HSk.
            destruct Hk as [Hk _]. destruct HSk as [HSk LTk].

            iDestruct ("VALp3" $! k with "[]") as (???) "(_ & _ & _ & $)".
            iPureIntro. done. }

        iAssert (ObserveAlive γk l [] 0 M)%I with "[-]" as "#Alive".
        { iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
          iDestruct (big_sepL_lookup with "BIG1p3") as "H"; [exact Hlih|].
          iDestruct "H" as (? γw genlih) "(Tγh' & (%&%&%&%&%& HMl' & [%HGlvl %HGlvl']) & IDXgenlih)".
          iEval (rewrite EQlih) in "Tγh'".
          iDestruct (NodeTracked'_agree_1 with "Tγh Tγh'") as %<-. iClear "Tγh'".
          iDestruct (meta_agree with "HMl HMl'") as %EQ. inversion EQ.
          subst genk keyv0 Vk Glvl nxt. clear EQ. iClear "HMl'".

          iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tγh") as %γhnodes5.
          iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γhnodes5|].
          iDestruct "H" as (??????) "(#T & #HM & Pures & RES & NMI & BIGGlvl)".
          iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
          iDestruct (meta_agree with "HMl HM") as %EQmeta. inversion EQmeta.
          subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

          have [x HGlvl''] : is_Some (Glvlh !! 0) by destruct Glvlh.
          destruct x as [[γl γls] γw'].
          rewrite !list_lookup_fmap !HGlvl'' in HGlvl, HGlvl'.
          inversion HGlvl. subst γl. clear HGlvl.
          inversion HGlvl'. subst γw'. clear HGlvl'.
          rename HGlvl'' into HGlvl.

          iDestruct (big_sepL_lookup with "BIGGlvl") as "H"; [exact HGlvl|]. iSimpl in "H".
          iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
          iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgenlih") as %Hgenlih.

          iEval (rewrite decide_True; [|lia]) in "Link".
          iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgenlih|].
          iDestruct "H" as (eVlih ??????) "(lih✓eVlih & [%eVlihEV %CASEtval] & _)".
          destruct CASEtval as [-> | [-> ?]]; [|done].

          iDestruct (big_sepL_lookup with "BIG3p3") as "BIG"; [exact Hlih|].
          iDestruct (big_sepM_lookup with "BIG") as "H"; [exact kMkeyv|].
          iDestruct "H" as (???) "(keyv↪γ' & M⊢M' & UB)".
          iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".

          repeat iExists _. iFrame "lih✓eVlih M⊢M' UB IDXgenlih HMl".
          iPureIntro. split; [by right|].
          rewrite !list_lookup_fmap !HGlvl eVlihEV. split_and!; try done. by eexists. }

        iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
        iDestruct (OmoUBgen_get with "PATH✓ [] [] [] [] [] Alive [] Iγh Tγh [] HGL5 Mk● HBlinks5 []
          GL5● links◯ Hγr5 Hnodes5 HkN5 HLP5 HLnode5 Hγp5") as %UBgen.
        1,5,6: done. 1: { rewrite lookup_take_Some. split; [done|]. lia. }
        { rewrite last_lookup' take_length Nat.min_l; [|lia].
          rewrite (_: S j - 1 = j); [|lia].
          rewrite lookup_take_Some. split; [done|]. lia. }
        { rewrite elem_of_list_lookup. eexists. destruct li. done. }
        3: lia. 3: { iEval (rewrite EQlih). iFrame "OPγh". }
        3: { iApply big_sepL_forall. iIntros (k lk Hk).
          rewrite lookup_take_Some in Hk. destruct Hk as [Hk LTk].
          iDestruct (big_sepL_lookup with "BIG3p3") as "BIG"; [exact Hk|].
          iDestruct (big_sepM_lookup with "BIG") as "H"; [exact kMkeyv|].
          iDestruct "H" as (???) "(keyv↪γ' & M⊢M' & UB)".
          iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
          iExists _. iFrame "M⊢M' UB". }
        3: { iEval (rewrite EQlih). iFrame "Tγh". }
        3: { repeat iExists _. iFrame "HMl". } 1,2: lia.
        { iDestruct (big_sepL_lookup with "BIG1p3") as "$". exact Hlih. }
        { iDestruct (big_sepL_lookup with "BIG1p3") as "H"; [exact Hj|].
          iDestruct "H" as (n ??) "(Tli & (%& %keyvn &%&%&%& HMn & _) & _)".
          repeat iExists _. iFrame "Tli HMn". iSplitR; [done|].

          destruct (decide (keyvn = keyv)) as [->|NEQkeyvnkeyv]; [|done].
          destruct (decide (j = 0)) as [->|NZj].
          { (* Derive contradiction *)
            rewrite Hlih in Hj. inversion Hj. subst li. clear Hj.
            iEval (rewrite EQlih) in "Tli".
            iDestruct (NodeTracked'_agree_1 with "Tγh Tli") as %<-. iClear "Tli".
            iDestruct (meta_agree with "HMl HMn") as %EQ.
            inversion EQ. lia. }

          iDestruct (big_sepL_lookup_obj _ _ (j - 1) with "BIG4p3@V3") as "H".
          { rewrite lookup_drop (_: 1 + (j - 1) = j); [|lia]. done. }
          iDestruct "H" as (?????) "(Tli' & HMn₃ & IDXe & _ & _ & BIG)".
          iEval (rewrite view_at_objective_iff) in "Tli' HMn₃ IDXe BIG".
          iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".
          iDestruct (big_sepM_lookup with "BIG") as "H"; [exact kMkeyv|].
          iDestruct "H" as (???) "(keyv↪γ' & M⊢M' & UB)".
          iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".

          repeat iExists _. iFrame "HMn₃ M⊢M' UB IDXe". iPureIntro. done. }
        { iFrame "HMl". }
        { iDestruct (big_sepM_lookup with "BIGkM") as "H"; [exact kMkeyv|].
          iDestruct "H" as (???????????) "(Hγg' & keyv↪γ' & ⊒M & _)".
          iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
          subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
          iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
          iFrame "⊒M". }

        iPureIntro. done. }

      iAssert (@{V5} OmoEview γk M)%I with "[-]" as "#⊒M@V5".
      { iEval (rewrite big_sepM_lookup; [|exact kMkeyv]) in "BIGkM@V0'".
        iDestruct "BIGkM@V0'" as (???????????) "(Hγg' & keyv↪γ' & ⊒M@V0' & _)".
        iEval (rewrite view_at_objective_iff) in "Hγg' keyv↪γ'".
        iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
        subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
        iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
        iDestruct (view_at_mono_2 _ V5 with "⊒M@V0'") as "$".
        clear -LeV0'Vl2V2 LeV2V3 LeV3Vl5V5. solve_lat. }

      (* Insert a new event *)
      set opId := length Ek5.
      set M' := {[opId]} ∪ M.
      set eVop := mkOmoEvent (Lookup false) V5 M'.

      iMod (OmoAuth_insert_ro_gen_no_Token with "Mk● ⊒M@V5 []") as "(Mk● & #⊒M'@V5 & _ & #opId✓eVop & RCOMMIT)".
      { have ? : step opId eVop (false, Vst) (false, Vst).
        { eapply per_key_step_Lookup; try done. }
        iPureIntro. split_and!; try done.
        rewrite list_lookup_fmap GL5gen. done. }

      set Ek5' := Ek5 ++ [eVop].
      set omok5' := omo_insert_r omok5 gen opId.

      iAssert (|==> OmoHbToken γk γks Ek5' omok5' GL5.*2 opId _ ∗
        [∗ list] li' ∈ (li :: opli),
          OmoHbSingletonS γr γgn γk li'.(node) opId li'.(eid) ∗
          EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γk li' opId))%I
              with "[Mk●]" as ">[Mk● #opId⊒liopli]".
      { iMod (OldestPathHb_new with "Mk● opId✓eVop ⊒liopli@V5") as "[Mk● opId⊒liopli]"; [done|].
        iModIntro. iFrame "Mk● opId⊒liopli". }

      iAssert (|==> OmoHbToken γk γks Ek5' omok5' GL5.*2 opId _ ∗
        HbMarkCond γr γgn γk keyv opId li (false, Vst) lb)%I
        with "[Mk●]" as ">[Mk● #HbMark]".
      { iDestruct (big_sepL_elem_of with "BIG1p3") as "H"; [exact liIN|].
        iDestruct "H" as (???) "(Tli & (%& %keyvn &%&%&%& HMn & _) & _)".

        destruct (decide (keyvn = keyv)) as [->|NEQkeyvnkeyv]; last first.
        { iModIntro. iFrame "Mk●".
          repeat iExists _. iFrame "Tli HMn".
          iEval (rewrite decide_False; [|lia]). done. }

        rewrite elem_of_list_lookup in liIN. destruct liIN as [j Hj].
        apply lookup_lt_Some in Hj as LTj.
        destruct (decide (j = 0)) as [->|NZj].
        { (* Derive contradiction *)
          iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
          rewrite Hlih in Hj. inversion Hj. subst li. clear Hj.
          iEval (rewrite EQlih) in "Tli".
          iDestruct (NodeTracked'_agree_1 with "Tγh Tli") as %<-. iClear "Tli".
          iDestruct (meta_agree with "HMl HMn") as %EQ.
          inversion EQ. lia. }

        iDestruct (big_sepL_lookup_obj _ _ (j - 1) with "BIG4p3@V3") as "H".
        { rewrite lookup_drop (_: 1 + (j - 1) = j); [|lia]. done. }
        iDestruct "H" as (?????) "(Tli' & HMn₃ & IDXe & Seen@V3 & _)".
        iEval (rewrite view_at_objective_iff) in "Tli' HMn₃ IDXe".
        iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".
        iDestruct (view_at_mono_2 _ V5 with "Seen@V3") as "Seen@V5"; [clear -LeV3Vl5V5; solve_lat|].

        iMod (OmoHbSingleton_new with "Mk● opId✓eVop Seen@V5") as "[Mk● opId⊒e]"; [done|].
        iModIntro. iFrame "Mk●".
        repeat iExists _. iFrame "Tli HMn".
        iEval (rewrite decide_True; [|split_and!; try done; lia]).
        repeat iExists _. iFrame "HMn₃ IDXe opId⊒e". }

      iDestruct (OmoHbToken_finish with "Mk●") as "[Mk● Mk●']".
      have LTgen : gen < length omok5.
      { apply lookup_lt_Some in GL5gen as LT.
        rewrite -EQlenGL5 in LT. done. }

      (* Re-establish the invariant *)
      iAssert (PerKeyOmoInv γkn γr γgn kN5 lb)%I with "[HkN5 Mk●' GL5● HGL5 HBlinks5]" as "HkN5".
      { iApply big_sepM_delete; [exact HkN5keyv|]. iFrame "HkN5".
        repeat iExists _. iFrame "keyv↪γ GNγk Mk●' GL5● HGL5". iSplitR.
        { iPureIntro; split; [done|]. rewrite omo_insert_r_length. done. }

        iApply (HbLinks_insert_r with "HBlinks5"); [done|].
        repeat iExists _. iFrame "InESetli HbMark OPli opId⊒liopli IDXgen".
        iDestruct (mono_list_idx_own_get with "links◯") as "$". destruct li. done. }

      iModIntro. iFrame "Hγr5 HkN5 Hnodes5 HLP5 HLnode5 Hγp5".
      iApply big_sepM_delete; [exact kEkeyv|]. iSplitR "BIGkE".
      - iEval (rewrite decide_True; [|lia]).
        repeat iExists _. iSplitR; [iFrame "⊒V5"|]. iSplitL "Mk●"; [repeat iExists _; iFrame "∗#"|].
        iSplitL; last first.
        { iPureIntro. split; [done|]. clear -LeV0V0' LeV0'Vl2V2 LeV2V3 LeV3Vl5V5. solve_lat. }
        repeat iExists _. iFrame "HMl Iγh keyv↪γ". iFrame "#".
        iDestruct (view_at_elim with "⊒V5 ⊒M'@V5") as "$". iPureIntro. lia.
      - iApply (big_sepM_impl with "BIGkE"). iModIntro.
        iIntros (k E Hk) "H".
        destruct (decide (k < keyv)%Z) as [Cond|Cond].
        + iEval (rewrite decide_True; [|lia]). iFrame "H".
        + have NEQ : k ≠ keyv.
          { rewrite lookup_delete_Some in Hk. destruct Hk as [? _]. done. }
          iEval (rewrite decide_False; [|lia]). iFrame "H". }

    iDestruct "H" as "(Hγr5 & HkN5 & Hnodes5 & HLP5 & HLnode5 & Hγp5 & BIGkE)".
    iMod ("Commit" $! lo false 0 with "[BIGkE]") as "HΦ".
    { iApply (big_sepM_impl with "BIGkE"). iModIntro.
      iIntros (k E Hk) "H".

      have IN : k ∈ dom kE by rewrite elem_of_dom.
      rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup in IN.
      destruct IN as [i Hi]. apply lookup_Zseq_Some in Hi as CONDk.
      iEval (rewrite decide_True; [|lia]) in "H". iFrame "H". }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5 TNG5". done. }

    iModIntro. wp_pures. iEval (rewrite bool_decide_true; [|done]).
    wp_pures. iEval (rewrite bool_decide_true; [|done]).
    wp_pures.
    iEval (rewrite own_loc_na_vec_cons own_loc_na_vec_singleton) in "lo↦".
    iDestruct "lo↦" as "[lo↦ lo₁↦]". rewrite shift_0. wp_write.
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
    wp_pures. iApply "HΦ". iFrame. }

  (* Current node is not the tail node. Now check the mark *)
  iEval (rewrite decide_True; [|lia]) in "Linkl5".
  iDestruct (big_sepL_lookup with "Linkl5") as "H"; [exact Eqgenl5|].
  iDestruct "H" as (? n5 tval5 ? keyvn5 Vk5 Glvl5) "(EINFO & [%EV %CONDtval5] & _ & _ &
    (%genk5 & %nxt5 & HMn5) & _ & (%NZGlvl5 & %LEVk5Vl5 & _) & %LTlbkeyvn5 & _ & _ &
    (%γn5 & Tγn5 & el5↦ₗγn5) & _)".
  iDestruct (OmoEinfo_agree with "el5✓eVl5 EINFO") as %<-. iClear "EINFO".
  rewrite eVl5EV in EV. inversion EV. subst vl5 Vm. clear EV.

  (* Close the invariant *)
  iDestruct ("BIGGlvln3" with "[$Ml5● $omol5↦ Hγw3● NLL5]") as "BIGGlvln3".
  { rewrite omo_insert_r_write_op. iFrame "Hγw3● NLL5".
    iEval (rewrite decide_True; [|lia]). iFrame "Linkl5". }
  iDestruct ("Hnodes5" with "[RESn3 BIGGlvln3 NMI]") as "Hnodes5".
  { repeat iExists _. iFrame "Tγn3 HMn3 RESn3 BIGGlvln3 NMI".
    iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvln30. done. }
  iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5 TNG5". done. }

  iModIntro. wp_pures. iEval (rewrite bool_decide_false; [|done]).
  wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_bind (!ᵃᶜ _)%E.

  (* Inv access: read mark field of `n3` *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn6 γr6 γp6 γgn6 lb6 ub6 ML6 kN6) "(%nodes6 & %LP6 & %LPN6 & %NG6 & Hγg' & Hγr6 & Hγkn6 & Hγp6 & Hγgn6 &
    HkN6 & Hnodes6 & HLP6 & HLnode6 & #TNG6 & (%VALdom6 & %VALLP6 & %SubLPN6NG6 & %LPl6 & %LTlb6ub6))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn6 γr6 γp6 γgn6 lb6 ub6 ML6. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr6 Tγn3") as %γn3nodes6.
  iDestruct (big_sepS_elem_of_acc with "Hnodes6") as "[H Hnodes6]"; [exact γn3nodes6|].
  iDestruct "H" as (??????) "(#T & #HM & _ & RESn3 & NMI & BIGGlvln3)".
  iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMn3 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "RESn3") as "[RESn3 RESn3']".
  iDestruct (view_at_mono_2 _ V3 with "RESn3'") as "RESn3'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V3 RESn3'") as "H".
  iDestruct "H" as "(_ & (%γm3 & %γms3 & %γmw3 & #HMn3₃ & #⊒Mm3₀) & _)".
  iMod (OmoEview_update_all with "Hγg HkN6 BIGkM ⊒Mm3₀") as (Mm3) "(HkN6 & #⊒Mm3 & _ & #kM⊢Mm3)"; [done..|].

  iDestruct "NMI" as (??? Em6 omom6 mom6 Vb6) "(HMn3₃' & Mm6● & omom6↦ & Hγmw6● &
    %CONDlenomom6 & #Homom6₀ & #Homom6₁)".
  iDestruct (meta_agree with "HMn3₃ HMn3₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn3₃'".
  iDestruct (mono_list_lb_own_get with "Hγmw6●") as "#Hγmw6◯".

  wp_apply (append_only_loc_acquire_read with "[$Mm6● $⊒Mm3 $omom6↦ $⊒V5]"); [solve_ndisj|].
  iIntros (el6 genl6 vl6 Vl6 V6 eVl6 eVln6)
    "(Pures & Mm6● & _ & #UBl6 & #el6✓eVl6 & _ & #el6=eln6 & #⊒V6 & #⊒Ml6@V6 & omom6↦)".
  iDestruct "Pures" as %(Eqgenl6 & eVl6EV & LeV5Vl6V6 & eVln6EV & eVln6SYNC).

  destruct (decide (genl6 = 0)) as [->|NZgenl6]; last first.
  { (* Read `mark = true`. Continue traversal *)
    apply lookup_lt_Some in Eqgenl6 as LTgenl6. rewrite -omo_write_op_length in LTgenl6.
    have EQ : genl6 = 1 by lia. subst genl6.

    iAssert (⌜ vl6 = #true ⌝)%I with "[-]" as %->.
    { iEval (rewrite Eqgenl6) in "Homom6₁".
      iDestruct "Homom6₁" as (??) "(EINFO & %EV & _)".
      iDestruct (OmoEinfo_agree with "el6✓eVl6 EINFO") as %<-. iClear "EINFO".
      rewrite eVl6EV in EV. inversion EV. subst vl6 Vm. clear EV. done. }

    (* Close the invariant *)
    iAssert (NodeMarkInv γkn n3 γn3 keyvn3 genk3 lb ub Vkn3)%I with "[Mm6● omom6↦ Hγmw6●]" as "NMI".
    { repeat iExists _. iFrame "HMn3₃ Mm6● omom6↦".
      rewrite omo_insert_r_write_op omo_insert_r_length. iFrame "Hγmw6● Homom6₀ Homom6₁".
      iPureIntro. lia. }
    iDestruct ("Hnodes6" with "[RESn3 BIGGlvln3 NMI]") as "Hnodes6".
    { repeat iExists _. iFrame "Tγn3 HMn3 RESn3 BIGGlvln3 NMI".
      iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvln30. done. }
    iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6 TNG6". done. }

    iModIntro. wp_if. wp_op.

    iAssert (LoopInv (p3 ++ [Link γn3 el5]) n5 γkn γr γgn γh kM)%I
      with "[-]" as "#Linv".
    { iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
      - iApply (PathConsistency_snoc with "p3✓ []").
        + done.
        + iFrame "lif↦ₗγn3".
      - iExists (Link γn3 el5),_,_,_. iFrame "el5✓eVl5 Tγn5 el5↦ₗγn5".
        iPureIntro. rewrite last_snoc eVl5EV. done.
      - iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
        iExists lih. iPureIntro. split; [|done].
        rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Hlih as LT. lia.
      - iApply big_sepL_snoc. iFrame "BIG1p3".
        repeat iExists _. iFrame "Tγn3 HMn3".
        iDestruct (mono_list_idx_own_get genl5 with "Hγw3◯₅") as "$"; [done|].
        iPureIntro. rewrite !list_lookup_fmap !Glvln30. done.
      - iApply big_sepL_snoc. iDestruct (view_at_elim with "⊒V3 BIG2p3@V3") as "$".
        iExists _. iFrame "el5✓eVl5". iEval (rewrite eVl5EV /=).
        iApply (monPred_in_mono with "⊒V5"). simpl. solve_lat.
      - iApply big_sepL_snoc. iFrame "BIG3p3".
        iApply big_sepM_forall. iIntros (k M kMk).
        iDestruct (big_sepM_lookup with "kM⊢Mn3") as "H"; [exact kMk|].
        iDestruct "H" as (?? M') "(k↪γ & M⊢M' & %SubM'Mn3)".
        repeat iExists _. iFrame "k↪γ M⊢M'".
        iApply (big_sepS_subseteq with "UBl5"). done.
      - rewrite last_lookup' in LASTp3. apply lookup_lt_Some in LASTp3 as LTp3.
        iEval (rewrite drop_app_le; [|lia]).
        iApply big_sepL_snoc. iDestruct (view_at_elim with "⊒V3 BIG4p3@V3") as "$".

        repeat iExists _. iFrame "Tγn3 HMn3₃ el6✓eVl6".
        iDestruct (mono_list_idx_own_get with "Hγmw6◯") as "$"; [done|].
        iSplitL; last iSplitL.
        + iExists (length Em6). iFrame "el6=eln6".
          iDestruct (view_at_elim with "⊒V6 ⊒Ml6@V6") as "Seen".
          iApply (OmoEview_mono with "Seen"); set_solver-.
        + iEval (rewrite eVl6EV /=).
          iApply (monPred_in_mono with "⊒V6"). simpl. solve_lat.
        + iApply big_sepM_forall. iIntros (k M kMk).
          iDestruct (big_sepM_lookup with "kM⊢Mm3") as "H"; [exact kMk|].
          iDestruct "H" as (?? M') "($ & $ & %Sub)".
          iApply (big_sepS_subseteq with "UBl6"). done.
      - iIntros (i li li') "[%Hi %HSi]".
        apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.

        destruct (decide (i = length p3 - 1)) as [->|NEQi].
        + rewrite lookup_app_l in Hi; [|lia].
          rewrite -last_lookup' LASTp3 in Hi. inversion Hi. subst li. clear Hi.
          rewrite Nat.sub_add in HSi; [|lia].
          rewrite lookup_app_1_eq in HSi. inversion HSi. subst li'. clear HSi.

          repeat iExists _. iFrame "lif✓eVlif Tγn3 lif↦ₗγn3".
          iPureIntro. rewrite eVlifEV. done.
        + rewrite !lookup_app_l in Hi, HSi; [|lia..].
          iApply ("VALp3" $! i with "[]").
          iPureIntro. done. }

    iDestruct (view_at_intro_incl with "Linv ⊒V6") as (V6') "(⊒V6' & %LeV6V6' & Linv@V6')".
    iApply ("IH" with "[] AU †lo lo↦ l₀↦ l₁↦ l₂↦ Linv@V6' ⊒V6'").
    iPureIntro. solve_lat. }

  (* Read `mark = false`. Try to mark this node *)
  iAssert (⌜ vl6 = #false ⌝)%I with "[-]" as %->.
  { iDestruct "Homom6₀" as (?) "(EINFO & [%EQwr %EV] & _)".
    rewrite EQwr in Eqgenl6. inversion Eqgenl6. subst el6. clear Eqgenl6.
    iDestruct (OmoEinfo_agree with "el6✓eVl6 EINFO") as %<-. iClear "EINFO".
    rewrite eVl6EV in EV. inversion EV. subst vl6. done. }

  (* Close the invariant *)
  iAssert (NodeMarkInv γkn n3 γn3 keyvn3 genk3 lb ub Vkn3)%I with "[Mm6● omom6↦ Hγmw6●]" as "NMI".
  { repeat iExists _. iFrame "HMn3₃ Mm6● omom6↦".
    rewrite omo_insert_r_write_op omo_insert_r_length. iFrame "Hγmw6● Homom6₀ Homom6₁".
    iPureIntro. lia. }
  iDestruct ("Hnodes6" with "[RESn3 BIGGlvln3 NMI]") as "Hnodes6".
  { repeat iExists _. iFrame "Tγn3 HMn3 RESn3 BIGGlvln3 NMI".
    iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvln30. done. }
  iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6 TNG6". done. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_bind (casʳᵃ(_,_,_))%E.

  (* Inv access: CAS on the mark field *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn7 γr7 γp7 γgn7 lb7 ub7 ML7 kN7) "(%nodes7 & %LP7 & %LPN7 & %NG7 & Hγg' & Hγr7 & Hγkn7 & Hγp7 & Hγgn7 &
    HkN7 & Hnodes7 & HLP7 & HLnode7 & #TNG7 & (%VALdom7 & %VALLP7 & %SubLPN7NG7 & %LPl7 & %LTlb7ub7))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn7 γr7 γp7 γgn7 lb7 ub7 ML7. clear EQgname. iClear "Hγg'".

  iAssert (⌜ n3 ≠ l ⌝)%I with "[-]" as %NEQn3l.
  { iIntros (EQ). subst n3.
    iDestruct (NodeTracked'_agree_2 with "Tγh Tγn3") as %<-. iClear "Tγn3".
    iDestruct (meta_agree with "HMl HMn3") as %EQ. inversion EQ.
    subst genk3 keyvn3 Vkn3 Glvln3 nxtn3. clear EQ. iClear "HMn3".

    iDestruct (path_key_monotone with "Hγr7 Hnodes7 BIG1p3 VALp3") as "#INCp3".

    rewrite last_lookup' in LASTp3.
    iDestruct (big_sepL_lookup with "BIG1p3") as "H"; [exact LASTp3|].
    iDestruct "H" as (n γw gen) "(Tlif & (%& %keyvn & %&%&%& HMn & [%HGlvl %HGlvl']) & IDXgen)".

    iDestruct (ReachableInv_NodeTracked' with "Hγr7 Tlif") as %lifnodes7.
    iDestruct (big_sepS_delete with "Hnodes7") as "[H Hnodes7]"; [exact lifnodes7|].
    iDestruct "H" as (??????) "(#T & #HM & Pures & RES & NMI & BIG)".
    iDestruct (NodeTracked'_agree_1 with "Tlif T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMn HM") as %EQmeta. inversion EQmeta.
    subst genk0 keyv Vk0 Glvl0 nxt0. clear EQmeta. iClear "HM".
    iDestruct "Pures" as "(_ & _ & _ & %VALkeyvn & _)".

    have [x HGlvl''] : is_Some (Glvl !! 0) by destruct Glvl.
    destruct x as [[γl γls] γw'].
    rewrite !list_lookup_fmap !HGlvl'' in HGlvl, HGlvl'.
    inversion HGlvl. subst γl. clear HGlvl.
    inversion HGlvl'. subst γw'. clear HGlvl'.
    rename HGlvl'' into HGlvl.

    iDestruct (big_sepL_lookup with "BIG") as "H"; [exact HGlvl|]. iSimpl in "H".
    iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
    iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgen") as %Hgen.

    destruct (decide (keyvn = ub)) as [->|NEQkeyvnlb].
    { iEval (rewrite decide_False; [|lia]) in "Link".
      iDestruct "Link" as (?) "[EINFO [%EQwr %EV]]".
      rewrite EQwr in Hgen. destruct gen; [|done]. inversion Hgen.

      iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlifEV. inversion eVlifEV. }

    iEval (rewrite decide_True; [|lia]) in "Link".
    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen|].
    iDestruct "H" as (???????) "(EINFO & [%EV _] & _ & _ & HMl' & _ & _ & %LT & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVlifEV. inversion eVlifEV. subst node' tval. clear eVlifEV.

    iDestruct "HMl'" as (??) "HMl'".
    iDestruct (meta_agree with "HMl HMl'") as %EQ.
    inversion EQ. lia. }

  iAssert (⌜ keyvn3 ≠ lb ⌝)%I with "[-]" as %NEQkeyvn3lb.
  { iPureIntro. rewrite CONDkeyvn3lb. done. }

  iDestruct (ReachableInv_NodeTracked' with "Hγr7 Tγn3") as %γn3nodes7.
  iDestruct (big_sepS_delete with "Hnodes7") as "[H Hnodes7]"; [exact γn3nodes7|].
  iDestruct "H" as (??????) "(#T & #HM & _ & RESn3 & NMI & BIGGlvln3)".
  iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMn3 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct "NMI" as (??? Em7 omom7 mom7 Vb7) "(HMn3₃' & Mm7● & omom7↦ & Hγmw7● &
    %CONDlenomom7 & #Homom7₀ & #Homom7₁)".
  iDestruct (meta_agree with "HMn3₃ HMn3₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn3₃'".
  iDestruct (mono_list_lb_own_get with "Hγmw7●") as "#Hγmw7◯".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Mm7● $omom7↦ $⊒Mm3 $⊒V6]"); try done; [solve_ndisj|].
  iIntros (b7 el7 genl7 vl7 Vl7 V7 mom7' omom7' eVl7 eVln7)
    "(Pures & _ & #el7✓eVl7 & #eln7✓eVln7 & Mm7● & #⊒V7 & #⊒Ml7@V7 & omom7↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl7 & eVl7EV & LeV6V7).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw7]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEqvl7 & -> & Homom7 & eVln7EV & eVln7SYNC).

    (* Close the invariant *)
    iAssert (NodeMarkInv γkn n3 γn3 keyvn3 genk3 lb ub Vkn3)%I with "[Mm7● omom7↦ Hγmw7●]" as "NMI".
    { repeat iExists _. iFrame "HMn3₃ Mm7● omom7↦".
      rewrite Homom7 omo_insert_r_write_op omo_insert_r_length. iFrame "Hγmw7● Homom7₀ Homom7₁".
      iPureIntro. lia. }
    iDestruct (big_sepS_delete_2 with "[RESn3 BIGGlvln3 NMI] Hnodes7") as "Hnodes7".
    { repeat iExists _. iFrame "Tγn3 HMn3 RESn3 BIGGlvln3 NMI".
      iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvln30. done. }
    iMod ("Hclose" with "[Hγr7 Hγkn7 Hγp7 Hγgn7 HkN7 HLP7 HLnode7 Hnodes7]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr7 Hγkn7 Hγp7 Hγgn7 HkN7 HLP7 HLnode7 Hnodes7 TNG7". done. }

    iModIntro. wp_if.
    iApply ("IH" with "[] AU †lo lo↦ l₀↦ l₁↦ l₂↦ Linv@V3 ⊒V3").
    iPureIntro. solve_lat. }

  (* Marking success. Commit here *)
  iClear "IH". iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw7" as (Vw7 (Eqmom7 & Homom7 & eVln7EV & eVln7SYNC & LeVl7V7 & NEqVl7V7 & NLeV7Vl7 & NEqV6V7 & ->)) "_".

  iAssert (⌜ length omom7 = 1 ⌝)%I with "[-]" as %EQlenomom7.
  { destruct (decide (length omom7 = 1)) as [EQlen|NEQlen]; [iPureIntro; done|].
    have EQlenomom7 : length omom7 = 2 by lia.
    rewrite EQlenomom7 /= in Eqgenl7.
    iEval (rewrite Eqgenl7) in "Homom7₁".
    iDestruct "Homom7₁" as (??) "(EINFO & %EV & _)".
    iDestruct (OmoEinfo_agree with "el7✓eVl7 EINFO") as %<-. iClear "EINFO".
    rewrite eVl7EV in EV. inversion EV. }

  (* Prove that current node `n3` is on the latest path from the head *)
  iAssert (⌜ n3 ∈ LP7 ⌝)%I with "[-]" as %n3LP7.
  { iDestruct (big_sepL_lookup with "BIGGlvln3") as "H"; [exact Glvln30|]. iSimpl in "H".
    iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & NLL)".
    iEval (rewrite decide_True; [|lia]) in "Link".
    iDestruct "NLL" as (??? tval) "(elf✓eVlf & [%LASTelf %eVlfEV] & n3↪γp)".
    rewrite last_lookup' in LASTelf.

    destruct (decide (tval = 0%Z)) as [->|NZtval]; last first.
    { (* Derive contradiction *)
      iDestruct (big_sepL_lookup with "Link") as "H"; [exact LASTelf|].
      iDestruct "H" as (???????) "(EINFO & [%EV %CONDtval] & _ & H & _)".
      iDestruct (OmoEinfo_agree with "elf✓eVlf EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlfEV. inversion eVlfEV. subst oloc tval0. clear eVlfEV.
      destruct CONDtval as [-> | [-> _]]; [lia|].

      iDestruct "H" as (??? e eV) "(HMn3₃' & IDXe & _)".
      iDestruct (meta_agree with "HMn3₃ HMn3₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn3₃'".
      iDestruct (mono_list_auth_idx_lookup with "Hγmw7● IDXe") as %He.
      apply lookup_lt_Some in He as LT. rewrite -omo_write_op_length in LT. lia. }

    iDestruct (ghost_map_lookup with "Hγp7 n3↪γp") as %n3IN.
    rewrite lookup_gset_to_gmap_Some in n3IN. destruct n3IN as [n3LPN7 _].
    apply VALLP7 in n3LPN7. iPureIntro. done. }

  rewrite elem_of_list_lookup in n3LP7. destruct n3LP7 as [idxn3 LP7idxn3].
  apply lookup_lt_Some in LP7idxn3 as LTidxn3.

  (* Prove that `n3` is not the last node on the latest path *)
  iAssert (⌜ idxn3 ≠ length LP7 - 1 ⌝)%I with "[-]" as %NEQidxn3.
  { iIntros (EQ). subst idxn3.
    iDestruct "HLnode7" as (????) "[HM %LASTLP7]".
    rewrite -last_lookup' LASTLP7 in LP7idxn3.
    inversion LP7idxn3. subst Lnode. clear LP7idxn3.
    iDestruct (meta_agree with "HMn3 HM") as %EQ.
    inversion EQ. lia. }

  have [n7 LP7Sidxn3] : is_Some (LP7 !! (idxn3 + 1)) by rewrite lookup_lt_is_Some; lia.
  iDestruct (big_sepL_lookup_acc with "HLP7") as "[H HLP7]"; [exact LP7idxn3|].
  iDestruct ("H" with "[]") as "H"; [iPureIntro; done|].
  iDestruct "H" as (? γn7 ??? keyvn7 esl7 links7' elf7 eVlf7 tvalf7 Vmf7) "(Tγn3' & #Tγn7 & #elf7✓eVlf7 &
    %eVlf7EV & _ & Hγw7● & %LASTesl7 & γn7← & %LASTlinks7' & HMn3' & (%genk7 & %Vkn7 & %Glvln7 & %nxtn7 &
    #HMn7) & %LTkeyvn3keyvn7 & BIG_LLILG)".
  iDestruct (NodeTracked'_agree_2 with "Tγn3 Tγn3'") as %<-. iClear "Tγn3'".
  iDestruct "HMn3'" as (???) "[HMn3' %Hlookup]".
  iDestruct (meta_agree with "HMn3 HMn3'") as %EQ. inversion EQ.
  subst genk keyv Vk Glvl nxt. clear EQ. iClear "HMn3'".
  rewrite list_lookup_fmap Glvln30 in Hlookup. inversion Hlookup. subst γw. clear Hlookup.

  iAssert (⌜ tvalf7 = 0%Z ⌝)%I with "[-]" as %->.
  { iDestruct (big_sepL_lookup with "BIGGlvln3") as "H"; [exact Glvln30|]. iSimpl in "H".
    iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & NLL)".
    iEval (rewrite decide_True; [|lia]) in "Link".
    iDestruct (mono_list_auth_own_agree with "Hγw7● Hγw●") as %[_ ->].
    rewrite last_lookup' -omo_write_op_length in LASTesl7.

    iDestruct (big_sepL_lookup with "Link") as "H"; [exact LASTesl7|].
    iDestruct "H" as (???????) "(EINFO & [%EV %CONDtvalf7] & _ & H & _)".
    iDestruct (OmoEinfo_agree with "elf7✓eVlf7 EINFO") as %<-. iClear "EINFO".
    rewrite eVlf7EV in EV. inversion EV. subst node' tval Vm. clear EV.

    destruct CONDtvalf7 as [-> | [-> _]]; [iPureIntro; done|].
    iDestruct "H" as (??? e eV) "(HMn3₃' & IDXe & _)".
    iDestruct (meta_agree with "HMn3₃ HMn3₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn3₃'".
    iDestruct (mono_list_auth_idx_lookup with "Hγmw7● IDXe") as %He.
    apply lookup_lt_Some in He as LT. rewrite -omo_write_op_length in LT. lia. }

  (* Access per-key invariant for `keyvn3` *)
  have keyvn3kN7 : keyvn3 ∈ dom kN7 by apply VALdom7; lia.
  rewrite elem_of_dom in keyvn3kN7. destruct keyvn3kN7 as [x HkN7keyvn3].
  iDestruct (big_sepM_delete with "HkN7") as "[H HkN7]"; [exact HkN7keyvn3|].
  iDestruct "H" as (γk3 γks3 Ek7 omok7 γkg3 GL7) "([-> %EQlenGL7] & #GNγk3 & #keyvn3↪γ &
    Mk7● & GL7● & SBGL7 & HBLomok7)".

  rewrite (_: Zseq keyvn3 (keyvn7 - 1) = keyvn3 :: Zseq (keyvn3 + 1) (keyvn7 - 1)); last first.
  { rewrite (Zseq_split keyvn3 keyvn3 (keyvn7 - 1)); try lia.
    rewrite {1}/Zseq (_: Z.to_nat (keyvn3 - keyvn3 + 1) = 1); [|lia]. done. }
  iDestruct "BIG_LLILG" as "[LLILG BIG_LLILG]".
  iDestruct "LLILG" as (GL7') "[LLILG %Pures]".
  rewrite decide_True in Pures; [|lia].
  destruct Pures as [CONDlenGL7 CONDlastGL7].

  iAssert (⌜ GL7' = GL7 ⌝)%I with "[-]" as %->.
  { iDestruct "LLILG" as (??????) "(keyvn3↪γ' & GNγk3' & GL7●' & _)".
    iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
    iDestruct (OmoGname_agree with "GNγk3 GNγk3'") as %<-. iClear "GNγk3'".
    iDestruct (mono_list_auth_own_agree with "GL7● GL7●'") as %[_ <-]. iPureIntro. done. }

  iAssert (⌜ length GL7 = (genk3 + 1)%nat ⌝)%I with "[-]" as %EQlenGL7genk3.
  { destruct (decide (length GL7 = (genk3 + 1)%nat)) as [EQlenGL7genk3|NEQlenGL7genk3]; [done|].
    have EQlenGL7genk3 : length GL7 = (genk3 + 2)%nat by lia.
    have EQ : genk3 = length GL7 - 2 by lia. subst genk3.

    iDestruct "LLILG" as (??? γgl st links) "(keyvn3↪γ' & GNγk3' & GL7●' & %LASTGL7 &
      links● & %LASTlinks & %AllSamelinks)".
    iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
    iDestruct (OmoGname_agree with "GNγk3 GNγk3'") as %<-. iClear "GNγk3'".
    rewrite bool_decide_true in AllSamelinks; [|done].
    rewrite last_lookup' in LASTGL7.

    have [Vst LASTGL7'] : ∃ Vst, last GL7.*2 = Some (false, Vst) by apply CONDlastGL7; lia.
    rewrite fmap_last last_lookup' LASTGL7 in LASTGL7'. inversion LASTGL7'. subst st. clear LASTGL7'.

    iAssert (⌜ ∃ Vst', GL7 !! (length GL7 - 2) = Some (γgl, (true, Vst')) ⌝)%I with "[-]" as %[Vst' pLASTGL7].
    { iDestruct (big_sepL_lookup with "SBGL7") as "H"; [exact LASTGL7|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
      iDestruct "Cond" as (?) "#IDX".
      iDestruct (mono_list_auth_idx_lookup with "GL7● IDX") as %Hlookup.
      rewrite (_: length GL7 - 1 - 1 = length GL7 - 2) in Hlookup; [|lia].
      iPureIntro. eexists. done. }

    have [e He] : is_Some (omo_write_op omok7 !! (length GL7 - 1)).
    { rewrite lookup_lt_is_Some -omo_write_op_length. lia. }
    rewrite -lookup_omo_wr_event in He.
    iDestruct ("HBLomok7" with "[]") as "H"; [iPureIntro; exact He|]. iSimpl in "H".
    iDestruct "H" as (?????) "(IDX & IDXi & _ & HbMark & _)".
    iDestruct (mono_list_auth_idx_lookup with "GL7● IDX") as %Hlookup. iClear "IDX".
    rewrite LASTGL7 in Hlookup. inversion Hlookup. subst γgl0 st. clear Hlookup.

    iAssert (⌜ li.(node) = γn3 ⌝)%I with "[-]" as %EQli.
    { iDestruct (mono_list_auth_idx_lookup with "links● IDXi") as %Hi.
      eapply Forall_lookup_1 in AllSamelinks as H; [|exact Hi]. iPureIntro. done. }

    iDestruct "HbMark" as (??) "(T & HM & Mark)".
    iEval (rewrite EQli) in "T".
    iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".
    iAssert (⌜ keyvn = keyvn3 ⌝)%I with "[-]" as %->; [|iClear "HM"].
    { iDestruct "HM" as (????) "HM".
      iDestruct (meta_agree with "HMn3 HM") as %EQ.
      inversion EQ. done. }

    iEval (rewrite decide_True; [|split; [done|lia]]) in "Mark".
    iDestruct "Mark" as (??? em) "(HMn3₃' & IDXem & _)".
    iDestruct (meta_agree with "HMn3₃ HMn3₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn3₃'".
    iDestruct (mono_list_auth_idx_lookup with "Hγmw7● IDXem") as %Hlookup.
    apply lookup_lt_Some in Hlookup as LT. rewrite -omo_write_op_length in LT. lia. }

  iDestruct "LLILG" as (??? γgl7 st7 links7) "(keyvn3↪γ' & GNγk3' & GL7●' & %LASTGL7 &
    links7● & %LASTlinks7 & %AllSamelinks7)".
  iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
  iDestruct (OmoGname_agree with "GNγk3 GNγk3'") as %<-. iClear "GNγk3'".
  iCombine "GL7● GL7●'" as "GL7●".

  iAssert (⌜ ∃ Vst7, st7 = (true, Vst7) ∧ Vst7 ⊑ Vkn3 ⌝)%I with "[-]" as %(Vst7 & -> & LeVst7Vkn3).
  { iDestruct "Homom7₀" as (?) "(_ & _ & LTBO)".
    iEval (rewrite decide_True; [|lia]) in "LTBO".
    iDestruct "LTBO" as (??) "[LTBO %Le]".
    iEval (rewrite bool_decide_true; [|lia]) in "LTBO".
    iDestruct "LTBO" as (??????) "(keyvn3↪γ' & GNγk3' & IDX & _)".
    iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
    iDestruct (OmoGname_agree with "GNγk3 GNγk3'") as %<-. iClear "GNγk3'".
    iDestruct (mono_list_auth_idx_lookup with "GL7● IDX") as %Hlookup.
    rewrite (_: genk3 = length GL7 - 1) in Hlookup; [|lia].
    rewrite -last_lookup' LASTGL7 in Hlookup. inversion Hlookup. subst st7 γgl.
    iPureIntro. eexists. split; [done|]. solve_lat. }

  (* Update ghost resources *)
  set GL7' := GL7 ++ [(γgl7, (false, V7))].
  iMod (mono_list_auth_own_update GL7' with "GL7●") as "[[GL7● GL7●'] #GL7'◯]".
  { by apply prefix_app_r. }
  iMod (mono_list_auth_own_update (omo_write_op omom7') with "Hγmw7●") as "[Hγmw7● #Hγmw7'◯]".
  { by rewrite Homom7 omo_append_w_write_op; apply prefix_app_r. }

  (* Insert a new event *)
  iMod "AU" as (kE) "[H [_ Commit]]".
  iDestruct "H" as "[%EQdomkE BIGkE]".

  have IN : keyvn3 ∈ dom kE.
  { rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup.
    exists (Z.to_nat (keyvn3 - lb - 1)).
    rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
    rewrite (_: Z.to_nat (keyvn3 - lb - 1) + (lb + 1) = keyvn3)%Z; [|lia]. done. }
  rewrite elem_of_dom in IN. destruct IN as [Ek kEkeyvn3].

  iDestruct (big_sepM_delete with "BIGkE") as "[H BIGkE]"; [exact kEkeyvn3|].
  iDestruct "H" as (???????????) "(Hγg' & keyvn3↪γ' & Mk7●')".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
  iDestruct (OmoAuth_agree with "Mk7● Mk7●'") as %(_ & <- & <- & <-).
  iCombine "Mk7● Mk7●'" as "Mk7●".
  iDestruct (OmoAuth_Linearizable with "Mk7●") as %OMO_GOODk7.
  apply omo_stlist_length in OMO_GOODk7 as EQlenSTk7.
  rewrite fmap_length in EQlenSTk7.

  have IN : keyvn3 ∈ dom kM.
  { rewrite EQdomkM -EQdomkE elem_of_dom kEkeyvn3. done. }
  rewrite elem_of_dom in IN. destruct IN as [M3 kMkeyvn3].

  set opId7 := length Ek7.
  set M3' := {[opId7]} ∪ M3.
  set eVop7 := mkOmoEvent Delete V7 M3'.

  iAssert (@{V0'} OmoEview γk3 M3)%I with "[-]" as "#⊒M3@V0'".
  { iEval (rewrite big_sepM_lookup; [|exact kMkeyvn3]) in "BIGkM@V0'".
    iDestruct "BIGkM@V0'" as (???????????) "(Hγg' & keyvn3↪γ' & Seen@V0' & _)".
    iEval (rewrite view_at_objective_iff) in "Hγg' keyvn3↪γ'".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
    iFrame "Seen@V0'". }
  iDestruct (view_at_mono_2 _ V7 with "⊒M3@V0'") as "⊒M3@V7".
  { clear -LeV0V0' LeV0'Vl2V2 LeV2V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }

  iMod (OmoAuth_insert_last_no_Token with "Mk7● ⊒M3@V7 []") as "(Mk7● & #⊒M3'@V7 & #opId7✓eVop7 & _)".
  { have ? : step opId7 eVop7 (true, Vst7) (false, V7).
    { apply per_key_step_Delete; try done. subst eVop7. simpl.
      clear -LeVst7Vkn3 LeVkn3V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }
    iPureIntro. split_and!; try done. rewrite fmap_last LASTGL7. done. }

  iAssert (∃ op3, ⌜ Link γn3 el5 ∈ links7 ⌝ ∗ OldestPath γr γn3 op3 ∗
    @{V7} ([∗ list] li ∈ (Link γn3 el5) :: op3,
      OmoSeenEventS γr γgn li.(node) li.(eid) ∗
      EdgeSetInv γr γgn li (EdgeSetInvSeen γkn γr γgn li)))%I
    with "[-]" as (?) "(%el5links7 & #OPγn3 & #⊒el5op3@V7)".
  { iDestruct (view_at_mono_2 _ V7 with "RESn3") as "RES".
    { clear -LeVkn3V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }
    iDestruct "RES" as "[(%op3 & #OPγn3 & $) _]".
    iEval (rewrite view_at_objective_iff) in "OPγn3". iFrame "OPγn3".

    iDestruct (big_sepL_lookup with "Linkl5") as "H"; [exact Eqgenl5|].
    iDestruct "H" as (???????) "(EINFO & [%EV _] & _ & _ & _ & _ & _ & _ &
      Seen1 & Seen2 & _ & LTBO & _)".
    iDestruct (OmoEinfo_agree with "el5✓eVl5 EINFO") as %<-. iClear "EINFO".
    rewrite eVl5EV in EV. inversion EV. subst node' tval Vm. clear EV.

    have LeVl5V7 : Vl5 ⊑ V7 by clear -LeV3Vl5V5 LeV5Vl6V6 LeV6V7; solve_lat.
    iFrame "Seen1 Seen2".

    iDestruct "LTBO" as (?) "[LTBO _]".
    iEval (rewrite (_: genk3 = length GL7 - 1); [|lia]) in "LTBO".
    iDestruct "LTBO" as (??????) "(keyvn3↪γ' & GNγk3' & IDX & links◯ & %Hi)".
    iDestruct (ghost_map_elem_agree with "keyvn3↪γ keyvn3↪γ'") as %[<- <-]%pair_inj. iClear "keyvn3↪γ'".
    iDestruct (OmoGname_agree with "GNγk3 GNγk3'") as %<-. iClear "GNγk3'".
    iDestruct (mono_list_auth_idx_lookup with "GL7● IDX") as %Hlookup. iClear "IDX".
    rewrite lookup_app_l in Hlookup; [|lia].
    rewrite -last_lookup' LASTGL7 in Hlookup. inversion Hlookup. subst γgl V. clear Hlookup.

    iDestruct (mono_list_idx_own_get with "links◯") as "IDX"; [exact Hi|].
    iDestruct (mono_list_auth_idx_lookup with "links7● IDX") as %Hlookup.
    iPureIntro. rewrite elem_of_list_lookup. by eexists. }

  set Ek7' := Ek7 ++ [eVop7].
  set omok7' := omo_append_w omok7 (length Ek7) [].
  iEval (rewrite (_: GL7.*2 ++ [(false, V7)] = GL7'.*2); [|by rewrite fmap_app /=]) in "Mk7●".

  iMod (OldestPathHb_new with "Mk7● opId7✓eVop7 ⊒el5op3@V7") as "[Mk7● #opId7⊒el5op3]"; [done|].
  iAssert (|==> OmoHbToken γk3 γks3 Ek7' omok7' GL7'.*2 opId7 _ ∗
    HbMarkCond γr γgn γk3 keyvn3 opId7 (Link γn3 el5) (false, V7) lb)%I
    with "[Mk7●]" as ">[Mk7● #HbMark7]".
  { iAssert (@{V7} OmoSeenEvent γm3 (length Em7))%I with "[-]" as "#Seen".
    { iExists (length Em7). iSplitL.
      - iApply view_at_objective_iff. iApply (OmoEq_get_from_Einfo with "eln7✓eVln7").
      - iApply (OmoEview_mono_obj with "⊒Ml7@V7"); set_solver-. }

    iMod (OmoHbSingleton_new with "Mk7● opId7✓eVop7 Seen") as "[Mk7● #opId7⊒eln7]"; [done|].
    iModIntro. iFrame "Mk7●".
    repeat iExists _. iFrame "Tγn3 HMn3".
    iEval (rewrite decide_True; [|done]).
    repeat iExists _. iFrame "HMn3₃ opId7⊒eln7".
    iDestruct (mono_list_idx_own_get with "Hγmw7'◯") as "$".
    rewrite Homom7 omo_append_w_write_op lookup_app_r; [|by rewrite -omo_write_op_length; lia].
    rewrite -omo_write_op_length EQlenomom7 /=. done. }

  iDestruct (OmoHbToken_finish with "Mk7●") as "[Mk7● Mk7●']".

  (* Re-establish the invariant *)
  iDestruct (mono_list_lb_own_get with "links7●") as "#links7◯".
  iAssert (PerKeyOmoInv γkn γr γgn kN7 lb)%I with "[HkN7 Mk7●' GL7●' SBGL7 HBLomok7]" as "HkN7".
  { iApply big_sepM_delete; [exact HkN7keyvn3|]. iFrame "HkN7".
    repeat iExists _. iFrame "keyvn3↪γ GNγk3 Mk7●' GL7●'". iSplitR; last iSplitL "SBGL7".
    - iPureIntro. split; [done|]. rewrite !app_length /=. lia.
    - iApply big_sepL_snoc. iFrame "SBGL7".
      repeat iExists _. iSplitR; [done|].
      iEval (rewrite decide_True; [|split; [done|rewrite EQlenGL7genk3; lia]]).

      iDestruct (mono_list_idx_own_get with "GL7'◯") as "$".
      rewrite last_lookup' in LASTGL7.
      rewrite lookup_app_l; [done|].
      rewrite EQlenGL7genk3. lia.
    - iApply (HbLinks_append_w with "HBLomok7 []").
      rewrite elem_of_list_lookup in el5links7. destruct el5links7 as [i Hi].
      iExists _,_,(Link γn3 el5),_,_. iFrame "OPγn3 opId7⊒el5op3 HbMark7".
      iDestruct (mono_list_idx_own_get with "links7◯") as "$"; [exact Hi|].
      iDestruct (mono_list_idx_own_get with "GL7'◯") as "$".
      { rewrite EQlenGL7 lookup_app_1_eq. done. }

      repeat iExists _. iFrame "Tγn3 HMn5 HMn3 el5✓eVl5".
      iPureIntro. rewrite eVl5EV. split; [done|]. lia. }

  iDestruct ("HLP7" with "[GL7● Hγw7● γn7← links7● BIG_LLILG]") as "HLP7".
  { iIntros (n') "%LP7Sidxn3'".
    rewrite LP7Sidxn3 in LP7Sidxn3'. inversion LP7Sidxn3'. subst n'. clear LP7Sidxn3'.

    repeat iExists _. iFrame "Tγn3 Tγn7 elf7✓eVlf7 Hγw7● γn7← HMn3 HMn7".
    iSplitR; [iPureIntro; rewrite eVlf7EV; done|]. iSplitR; [done|].
    iSplitR; [done|]. iSplitR; [done|]. iSplitR. { iPureIntro. rewrite list_lookup_fmap Glvln30. done. }
    iSplitR; [iPureIntro; lia|].

    rewrite (_: Zseq keyvn3 (keyvn7 - 1) = keyvn3 :: Zseq (keyvn3 + 1) (keyvn7 - 1)); last first.
    { rewrite (Zseq_split keyvn3 keyvn3 (keyvn7 - 1)); try lia.
      rewrite {1}/Zseq (_: Z.to_nat (keyvn3 - keyvn3 + 1) = 1); [|lia]. done. }

    iFrame "BIG_LLILG". iExists GL7'. iSplitL.
    - repeat iExists _. iFrame "keyvn3↪γ GNγk3 GL7● links7●".
      iPureIntro. rewrite last_snoc. split_and!; try done.
    - iPureIntro. rewrite decide_True; [|done].
      rewrite app_length /=. split; [lia|]. intros ?.
      eexists. rewrite fmap_app last_snoc. done. }

  iAssert (NodeMarkInv γkn n3 γn3 keyvn3 genk3 lb ub Vkn3)%I with "[Mm7● omom7↦ Hγmw7●]" as "NMI".
  { repeat iExists _. iFrame "HMn3₃ Mm7● omom7↦".
    rewrite Homom7 omo_append_w_write_op omo_append_w_length. iFrame "Hγmw7●".
    iSplitL; last iSplitL.
    - iPureIntro. lia.
    - iDestruct "Homom7₀" as (?) "($ & [%Hlookup %EV] & $)".
      iPureIntro. split; [|done]. rewrite lookup_app_l; [done|].
      rewrite -omo_write_op_length. lia.
    - iEval (rewrite lookup_app_r; [|by rewrite -omo_write_op_length; lia]).
      iEval (rewrite -omo_write_op_length EQlenomom7 /=).
      repeat iExists _. iFrame "eln7✓eVln7". iSplitR; [iPureIntro; rewrite eVln7EV; done|].
      iExists el5,V7. iSplitL; [|iPureIntro; solve_lat].

      rewrite elem_of_list_lookup in el5links7. destruct el5links7 as [i Hi].
      repeat iExists _. iFrame "keyvn3↪γ GNγk3 links7◯". iSplitL; [|done].
      iDestruct (mono_list_idx_own_get with "GL7'◯") as "$".
      rewrite -EQlenGL7genk3 lookup_app_1_eq. done. }

  iDestruct (big_sepS_delete_2 with "[RESn3 BIGGlvln3 NMI] Hnodes7") as "Hnodes7".
  { repeat iExists _. iFrame "Tγn3 HMn3 RESn3 BIGGlvln3 NMI".
    iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap Glvln30. done. }

  iAssert (AddEvent Key SeenKey Delete N γg l keyvn3 Ek7 V0 kM)%I with "[Mk7●]" as "Mk7●".
  { repeat iExists _. iSplitR; [iFrame "⊒V7"|]. iSplitL "Mk7●"; [repeat iExists _; iFrame "∗#"|].
    iSplitL; last first.
    { iPureIntro. split; [done|]. clear -LeV0V0' LeV0'Vl2V2 LeV2V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }
    repeat iExists _. iFrame "HMl Iγh keyvn3↪γ". iFrame "#".
    iDestruct (view_at_elim with "⊒V7 ⊒M3'@V7") as "$". iPureIntro. lia. }

  (* Insert `Loopup false` to every per-key history with key smaller than `keyvn3` *)
  iAssert (|==>
    ReachableInv γr nodes7 ∗
    PerKeyOmoInv γkn γr γgn kN7 lb ∗
    NodesInv γkn γr γp γgn nodes7 lb ub l ML ∗
    LatestPath γkn γr γp γgn LP7 ∗
    LnodeInv LP7 ub ∗
    ⎡ ghost_map_auth γp 1 (gset_to_gmap 0 LPN7) ⎤ ∗
    [∗ map] k↦E ∈ delete keyvn3 kE,
      if decide (k < lb + 1 + (Z.to_nat (ub - lb - 1)))%Z
        then
          if decide (k < keyvn3)%Z
          then AddEvent Key SeenKey (Lookup false) N γg l k E V0 kM
          else Key γg l k E
        else Key γg l k E
  )%I with "[BIGkE Hγr7 HkN7 Hnodes7 HLP7 HLnode7 Hγp7]" as ">H".
  { (* Cleanup some unnecessary resources *)
    iClear "⊒M3'@V7 opId7✓eVop7 opId7⊒el5op3 GL7'◯ HbMark7". subst GL7' opId7 M3' eVop7 Ek7' omok7'.
    clear EQlenGL7 CONDlastGL7 CONDlenGL7 EQlenGL7genk3 LASTGL7 kEkeyvn3 OMO_GOODk7 EQlenSTk7.
    clear Ek7 omok7 GL7.

    move: (Z.to_nat (ub - lb - 1)) => idx.
    iInduction idx as [|idx] "IH".
    { iModIntro. iFrame "Hγr7 HkN7 Hnodes7 HLP7 HLnode7 Hγp7".
      iApply (big_sepM_impl with "BIGkE"). iModIntro.
      iIntros (i x Hi) "Key".

      rewrite lookup_delete_Some in Hi. destruct Hi as [NEQi Hi].
      have IN : i ∈ dom kE by rewrite elem_of_dom Hi.
      rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup in IN.
      destruct IN as [j Hj]. apply lookup_Zseq_Some in Hj as CONDi.
      iEval (rewrite decide_False; [|lia]). iFrame "Key". }

    iMod ("IH" with "BIGkE Hγr7 HkN7 Hnodes7 HLP7 HLnode7 Hγp7") as "(Hγr7 & HkN7 & Hnodes7 &
      HLP7 & HLnode7 & Hγp7 & BIGkE)". iClear "IH".
    destruct (decide (idx < Z.to_nat (ub - lb - 1))) as [CONDidx|CONDidx]; last first.
    { iModIntro. iFrame "Hγr7 HkN7 Hnodes7 HLP7 HLnode7 Hγp7".
      iApply (big_sepM_impl with "BIGkE"). iModIntro.
      iIntros (i x Hi) "H".

      rewrite lookup_delete_Some in Hi. destruct Hi as [NEQi Hi].
      have IN : i ∈ dom kE by rewrite elem_of_dom Hi.
      rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup in IN.
      destruct IN as [j Hj]. apply lookup_Zseq_Some in Hj as CONDi.

      iEval (rewrite decide_True; [|lia]) in "H".
      iEval (rewrite decide_True; [|lia]). iFrame "H". }

    set keyv := (lb + 1 + idx)%Z.
    have IN : keyv ∈ dom kE.
    { rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup.
      exists idx. rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
      rewrite (_: idx + (lb + 1) = keyv)%Z; [|lia]. done. }
    rewrite elem_of_dom in IN. destruct IN as [Ek kEkeyv].

    destruct (decide (keyvn3 ≤ keyv)%Z) as [LEkeyvn3keyv|LTkeyvkeyvn3].
    { iModIntro. iFrame "Hγr7 HkN7 Hnodes7 HLP7 HLnode7 Hγp7".
      iApply (big_sepM_impl with "BIGkE"). iModIntro.

      iIntros (k E Hk) "H".
      rewrite lookup_delete_Some in Hk. destruct Hk as [NEQk Hk].
      destruct (decide (k < keyv)%Z) as [LTkkeyv|LEkeyvk].
      - iEval (rewrite decide_True; [|lia]). iFrame "H".
      - destruct (decide (k = keyv)) as [->|NEQkkeyv].
        + iEval (rewrite decide_True; [|lia]).
          iEval (rewrite decide_False; [|lia]). iFrame "H".
        + iEval (rewrite decide_False; [|lia]). iFrame "H". }

    iDestruct (big_sepM_delete _ _ keyv with "BIGkE") as "[Key BIGkE]".
    { rewrite lookup_delete_ne; [done|]. lia. }
    iEval (rewrite decide_False; [|lia]) in "Key".
    iDestruct "Key" as (????????? omok stlistk) "(Hγg' & #keyv↪γ & Mk●)".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

    have keyvkN7 : keyv ∈ dom kN7 by apply VALdom7; lia.
    rewrite elem_of_dom in keyvkN7. destruct keyvkN7 as [x HkN7keyv].
    iDestruct (big_sepM_delete with "HkN7") as "[H HkN7]"; [exact HkN7keyv|].
    iDestruct "H" as (?? Ek7 omok7 γkg GL7) "([-> %EQlenGL7] & #GNγk & keyv↪γ' &
      Mk●' & GL7● & HGL7 & HBlinks7)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoAuth_agree with "Mk● Mk●'") as %(_ & -> & -> & ->).
    iCombine "Mk● Mk●'" as "Mk●".
    iDestruct (OmoAuth_Linearizable with "Mk●") as %OMO_GOODk.
    apply omo_stlist_length in OMO_GOODk as EQlenSTk.
    rewrite fmap_length in EQlenSTk.

    (* Find the containing edge for this key *)
    iDestruct (find_containing_edge keyv (p3 ++ [Link γn3 el5])
      with "Hγr7 Hnodes7 [] Tγh [] []") as "#CASE"; [lia|..].
    { iDestruct "INITp3" as (?) "[%Hlih %EQlih]".
      iExists lih. iPureIntro. split; [|done].
      rewrite lookup_app_l; [done|].
      apply lookup_lt_Some in Hlih. lia. }
    { iApply big_sepL_snoc. iFrame "BIG1p3".
      repeat iExists _. iFrame "Tγn3".
      iDestruct (mono_list_idx_own_get with "Hγw3◯₅") as "$"; [done|].
      repeat iExists _. iFrame "HMn3". iPureIntro.
      rewrite !list_lookup_fmap Glvln30. done. }
    { iIntros (i li li') "[%Hi %HSi]".
      apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.

      destruct (decide (i = length p3 - 1)) as [->|NEQi].
      - rewrite last_lookup' in LASTp3. apply lookup_lt_Some in LASTp3 as LTp3.
        rewrite lookup_app_l in Hi; [|lia].
        rewrite LASTp3 in Hi. inversion Hi. subst li. clear Hi.
        rewrite Nat.sub_add in HSi; [|lia].
        rewrite lookup_app_1_eq in HSi. inversion HSi. subst li'. clear HSi.

        repeat iExists _. iFrame "lif✓eVlif Tγn3 lif↦ₗγn3". iPureIntro.
        rewrite eVlifEV. done.
      - rewrite !lookup_app_l in Hi, HSi; [|lia..].
        iDestruct ("VALp3" $! i with "[]") as "$".
        iPureIntro. done. }

    iDestruct "CASE" as "[CASE|CASE]"; last first.
    { (* Derive contradiction *)
      iDestruct "CASE" as (???) "([%LAST %LE] & T & HM)".
      rewrite last_snoc in LAST. inversion LAST. subst li. clear LAST.
      iDestruct (NodeTracked'_agree_1 with "Tγn3 T") as %<-. iClear "T".

      iAssert (⌜ keyvn = keyvn3 ⌝)%I with "[-]" as %->; [|iClear "HM"].
      { iDestruct "HM" as (????) "HM".
        iDestruct (meta_agree with "HMn3 HM") as %EQ.
        inversion EQ. done. }

      lia. }

    iDestruct "CASE" as (li) "[%liIN InESetli]".
    rewrite app_length /= Nat.add_sub take_app_length in liIN.

    iAssert (∃ gen Vst opli, LinkTrackedByOMO γkn li.(node) li.(eid) keyv gen (false, Vst) ∗ ⌜ Vst ⊑ V7 ⌝ ∗
      OldestPath γr li.(node) opli ∗
      @{V7} ([∗ list] li' ∈ (li :: opli),
        OmoSeenEventS γr γgn li'.(node) li'.(eid) ∗
        EdgeSetInv γr γgn li' (EdgeSetInvSeen γkn γr γgn li')))%I
      with "[-]" as (???) "(#LTBOli & %LeVstV7 & #OPli & #⊒liopli@V7)".
    { iDestruct (big_sepL_elem_of with "BIG1p3") as "H"; [exact liIN|].
      iDestruct "H" as (n γw genli) "(Tli & (%& %keyvn &%&%&%& HMn & [%HGlvl %HGlvl']) & IDXgenli)".

      iAssert (⌜ Vk ⊑ V7 ⌝)%I with "[-]" as %LeVkV7.
      { iDestruct (get_node_observation with "Hγr7 Hnodes7 INITp3 Tγh [] BIG1p3 BIG2p3@V3 VALp3") as "#H".
        { exact liIN. } { repeat iExists _. iFrame "HMl". iPureIntro. clear -LeVkhV0' LeV0'Vl2V2 LeV2V3. solve_lat. }
        iDestruct "H" as (?) "[T (%&%&%&%&%& HM & %Le)]".
        iDestruct (NodeTracked'_agree_1 with "Tli T") as %<-. iClear "T".
        iDestruct (meta_agree with "HMn HM") as %EQ. inversion EQ.
        subst genk0 keyvn0 Vk0 Glvl0 nxt0. clear EQ. iPureIntro.
        clear -Le LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }

      iDestruct (ReachableInv_NodeTracked' with "Hγr7 Tli") as %linodes7.
      iDestruct (big_sepS_elem_of_acc with "Hnodes7") as "[H Hnodes7]"; [exact linodes7|].
      iDestruct "H" as (??????) "(#T & #HM & Pures & RES & NMI & BIGGlvl)".
      iDestruct (NodeTracked'_agree_1 with "Tli T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMn HM") as %EQmeta. inversion EQmeta.
      subst genk0 keyv0 Vk0 Glvl0 nxt0. clear EQmeta. iClear "HM".

      iDestruct (view_at_mono_2 _ V7 with "RES") as "RES"; [solve_lat|].
      iDestruct "RES" as "[(%opli & #OPli & #⊒opli@V7) _]".
      iEval (rewrite view_at_objective_iff) in "OPli".

      have [x HGlvl''] : is_Some (Glvl !! 0) by destruct Glvl.
      destruct x as [[γl γls] γw'].
      rewrite !list_lookup_fmap !HGlvl'' in HGlvl HGlvl'.
      inversion HGlvl. subst γl. clear HGlvl.
      inversion HGlvl'. subst γw'. clear HGlvl'.
      rename HGlvl'' into HGlvl.

      iDestruct (big_sepL_lookup with "BIGGlvl") as "H"; [exact HGlvl|]. iSimpl in "H".
      iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
      iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgenli") as %Hgenli.

      destruct (decide (keyvn = ub)) as [->|NEQkeyvnub].
      { (* Derive contradiction *)
        iEval (rewrite decide_False; [|lia]) in "Link".
        iDestruct "Link" as (?) "[EINFO [%EQwr %EV]]".

        rewrite elem_of_list_lookup in liIN.
        destruct liIN as [i Hi]. apply lookup_lt_Some in Hi as LTi.
        destruct (decide (i = length p3 - 1)) as [->|NEQi].
        - rewrite -last_lookup' LASTp3 in Hi. inversion Hi. subst li. clear Hi.
          rewrite EQwr in Hgenli. destruct genli; [|done]. inversion Hgenli.
          iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
          rewrite EV in eVlifEV. inversion eVlifEV.
        - have [li' Hi'] : is_Some (p3 !! (i + 1)) by rewrite lookup_lt_is_Some; lia.
          iDestruct ("VALp3" $! i with "[]") as "H"; [done|].
          iDestruct "H" as (???) "(EINFO' & %EV' & T)".
          rewrite EQwr in Hgenli. destruct genli; [|done]. inversion Hgenli.
          iDestruct (OmoEinfo_agree with "EINFO EINFO'") as %<-. iClear "EINFO'".
          rewrite EV in EV'. inversion EV'. }

      iEval (rewrite decide_True; [|lia]) in "Link".
      iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgenli|].
      iDestruct "H" as (eVli n' ? Vm keyvn' ??) "(li✓eVli & [%eVliEV _] & _ & _ & (%&%& HMn') & _ & _ &
        _ & Seen1 & Seen2 & _ & LTBO & BIGLTBO)".
      iEval (rewrite (_: Link li.(node) li.(eid) = li); [|by destruct li]) in "Seen2".

      iAssert (⌜ Vm ⊑ V7 ⌝)%I with "[-]" as %LeVmV7.
      { rewrite elem_of_list_lookup in liIN.
        destruct liIN as [i Hi].
        iDestruct (big_sepL_lookup_obj with "BIG2p3@V3") as "H"; [exact Hi|].
        iDestruct "H" as (?) "[EINFO ⊒Vm@V3]".
        iEval (rewrite view_at_objective_iff) in "EINFO".
        iDestruct (OmoEinfo_agree with "li✓eVli EINFO") as %<-. iClear "EINFO".
        iEval (rewrite eVliEV /= view_at_unfold monPred_at_in) in "⊒Vm@V3".
        iDestruct "⊒Vm@V3" as %LeVmV3.
        iPureIntro. clear -LeVmV3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }

      iAssert (⌜ (keyvn ≤ keyv < keyvn')%Z ⌝)%I with "[-]" as %CONDkeyv.
      { iDestruct "InESetli" as (??????) "(Tli' & EINFO & HM1 & HM2 & [%EV %CONDkeyv])".
        iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".

        iAssert (⌜ keyv1 = keyvn ⌝)%I with "[-]" as %->; [|iClear "HM1"].
        { iDestruct "HM1" as (????) "HM1".
          iDestruct (meta_agree with "HMn HM1") as %EQ.
          inversion EQ. done. }

        iDestruct (OmoEinfo_agree with "li✓eVli EINFO") as %<-. iClear "EINFO".
        rewrite eVliEV in EV. inversion EV. subst node2 tval0. clear EV.

        iAssert (⌜ keyv2 = keyvn' ⌝)%I with "[-]" as %->; [|iClear "HM2"].
        { iDestruct "HM2" as (????) "HM2".
          iDestruct (meta_agree with "HMn' HM2") as %EQ.
          inversion EQ. done. }

        iPureIntro. lia. }

      destruct (decide (keyvn = keyv)) as [->|NEQkeyvnkeyv].
      - iAssert (∃ gen Vst, LinkTrackedByOMO γkn li.(node) li.(eid) keyv gen (false, Vst) ∗ ⌜ Vst ⊑ V7 ⌝)%I
          with "[-]" as (??) "[#LTBO' %LeVstV7]".
        { iDestruct "NMI" as (γm γms γmw ????) "(#HMn₃ & Mm● & omom↦ & Hγmw● & _ & _ & #LTBO')".

          (* Prove that we have read `mark = true` on this node `li.(node)` *)
          rewrite elem_of_list_lookup in liIN. destruct liIN as [i Hi].
          apply lookup_lt_Some in Hi as LTi.
          destruct (decide (i = 0)) as [->|NZi].
          { (* Derive contradiction *)
            iDestruct "INITp3" as (?) "[%Hlih %EQli]".
            rewrite Hi in Hlih. inversion Hlih. subst lih. clear Hlih.
            iEval (rewrite EQli) in "Tli".
            iDestruct (NodeTracked'_agree_1 with "Tγh Tli") as %<-. iClear "Tli".
            iDestruct (meta_agree with "HMl HMn") as %EQ. inversion EQ.
            subst genk keyv Vk Glvl nxt. clear EQ. lia. }

          iDestruct (big_sepL_lookup_obj _ _ (i - 1) with "BIG4p3@V3") as "H".
          { rewrite lookup_drop (_: 1 + (i - 1) = i); [|lia]. done. }
          iDestruct "H" as (???? e) "(Tli' & HMn₃' & IDXe & _ & (%eV & e✓eV & ⊒eV@V3) & _)".
          iEval (rewrite view_at_objective_iff) in "Tli' HMn₃' IDXe e✓eV".
          iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".
          iDestruct (meta_agree with "HMn₃ HMn₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMn₃'".

          iDestruct (mono_list_auth_idx_lookup with "Hγmw● IDXe") as %He.
          iEval (rewrite He) in "LTBO'".
          iDestruct "LTBO'" as (? Vm') "(EINFO & %eVEV & (%& %Vst & LTBO' & %LeVstVm'))".
          iDestruct (OmoEinfo_agree with "e✓eV EINFO") as %<-. iClear "EINFO".
          iEval (rewrite eVEV /= view_at_unfold monPred_at_in) in "⊒eV@V3".
          iDestruct "⊒eV@V3" as %LeVm'V3.

          iAssert (LinkTrackedByOMO γkn li.(node) li.(eid) keyv (genk + 1) (false, Vst))%I
            with "[-]" as "#LTBO''".
          { iDestruct "LTBO" as (Vst') "[LTBO _]".
            iDestruct "LTBO" as (???? links j) "(keyv↪γ' & GNγk' & IDXgenk & links◯ & %Hj)".
            iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
            iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".

            iDestruct "LTBO'" as (??? γgl' links' j') "(keyv↪γ' & GNγk' & IDXSgenk & _)".
            iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
            iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".

            iAssert (⌜ γgl' = γgl ⌝)%I with "[-]" as %->.
            { iDestruct (mono_list_auth_idx_lookup with "GL7● IDXSgenk") as %HSgenk.
              iDestruct (big_sepL_lookup with "HGL7") as "H"; [exact HSgenk|].
              iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
              iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
              iDestruct "Cond" as (?) "#IDX".
              iEval (rewrite Nat.add_sub) in "IDX".
              iDestruct (mono_list_idx_agree with "IDXgenk IDX") as %[<- _]%pair_inj. done. }

            repeat iExists _. iFrame "keyv↪γ GNγk IDXSgenk links◯". iPureIntro. done. }

          repeat iExists _. iFrame "LTBO''". iPureIntro.
          clear -LeVstVm' LeVm'V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }

        repeat iExists _. iFrame "LTBO' OPli ⊒opli@V7 Seen1 Seen2".
        iPureIntro. solve_lat.
      - iDestruct (big_sepL_lookup _ _ (Z.to_nat (keyv - keyvn - 1)) with "BIGLTBO") as "H".
        { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
          rewrite (_: Z.to_nat (keyv - keyvn - 1) + (keyvn + 1) = keyv)%Z; [|lia]. done. }
        iDestruct "H" as (gen Vst) "[LTBO' %LeVstVm]".

        repeat iExists _. iFrame "LTBO' OPli ⊒opli@V7 Seen1 Seen2".
        iPureIntro. solve_lat. }

    iDestruct "LTBOli" as (??????) "(keyv↪γ' & GNγk' & IDXgen & links◯ & %linksi)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
    iDestruct (mono_list_auth_idx_lookup with "GL7● IDXgen") as %GL7gen.

    have IN : keyv ∈ dom kM.
    { rewrite EQdomkM -EQdomkE elem_of_dom kEkeyv. done. }
    rewrite elem_of_dom in IN. destruct IN as [M kMkeyv].

    iAssert (⌜ OmoUBgen omok7 M gen ⌝)%I with "[-]" as %UBgen.
    { iDestruct (OldestPath_get_from_InitNode with "Iγh") as "OPγh".

      rewrite elem_of_list_lookup in liIN.
      destruct liIN as [j Hj]. apply lookup_lt_Some in Hj as LTj.
      iAssert (PathConsistency γr ([] ++ take (S j) p3))%I with "[-]" as "#PATH✓".
      { rewrite (_: [] ++ take (S j) p3 = take (S j) p3); [|by clear; simplify_list_eq].
        iSplit.
        - iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
          iExists lih. iEval (rewrite EQlih). iFrame "Iγh".
          iPureIntro. rewrite lookup_take_Some. split; [done|]. lia.
        - iIntros (k li1 li2) "[%Hk %HSk]".
          rewrite !lookup_take_Some in Hk, HSk.
          destruct Hk as [Hk _]. destruct HSk as [HSk LTk].

          iDestruct ("VALp3" $! k with "[]") as (???) "(_ & _ & _ & $)".
          iPureIntro. done. }

      iAssert (ObserveAlive γk l [] 0 M)%I with "[-]" as "#Alive".
      { iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
        iDestruct (big_sepL_lookup with "BIG1p3") as "H"; [exact Hlih|].
        iDestruct "H" as (? γw genlih) "(Tγh' & (%&%&%&%&%& HMl' & [%HGlvl %HGlvl']) & IDXgenlih)".
        iEval (rewrite EQlih) in "Tγh'".
        iDestruct (NodeTracked'_agree_1 with "Tγh Tγh'") as %<-. iClear "Tγh'".
        iDestruct (meta_agree with "HMl HMl'") as %EQ. inversion EQ.
        subst genk keyv0 Vk Glvl nxt. clear EQ. iClear "HMl'".

        iDestruct (ReachableInv_NodeTracked' with "Hγr7 Tγh") as %γhnodes7.
        iDestruct (big_sepS_elem_of_acc with "Hnodes7") as "[H Hnodes7]"; [exact γhnodes7|].
        iDestruct "H" as (??????) "(#T & #HM & Pures & RES & NMI & BIGGlvl)".
        iDestruct (NodeTracked'_agree_1 with "Tγh T") as %<-. iClear "T".
        iDestruct (meta_agree with "HMl HM") as %EQmeta. inversion EQmeta.
        subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

        have [x HGlvl''] : is_Some (Glvlh !! 0) by destruct Glvlh.
        destruct x as [[γl γls] γw'].
        rewrite !list_lookup_fmap !HGlvl'' in HGlvl, HGlvl'.
        inversion HGlvl. subst γl. clear HGlvl.
        inversion HGlvl'. subst γw'. clear HGlvl'.
        rename HGlvl'' into HGlvl.

        iDestruct (big_sepL_lookup with "BIGGlvl") as "H"; [exact HGlvl|]. iSimpl in "H".
        iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Link & _)".
        iDestruct (mono_list_auth_idx_lookup with "Hγw● IDXgenlih") as %Hgenlih.

        iEval (rewrite decide_True; [|lia]) in "Link".
        iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgenlih|].
        iDestruct "H" as (eVlih ??????) "(lih✓eVlih & [%eVlihEV %CASEtval] & _)".
        destruct CASEtval as [-> | [-> ?]]; [|done].

        iDestruct (big_sepL_lookup with "BIG3p3") as "BIG"; [exact Hlih|].
        iDestruct (big_sepM_lookup with "BIG") as "H"; [exact kMkeyv|].
        iDestruct "H" as (???) "(keyv↪γ' & M⊢M' & UB)".
        iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".

        repeat iExists _. iFrame "lih✓eVlih M⊢M' UB IDXgenlih HMl".
        iPureIntro. split; [by right|].
        rewrite !list_lookup_fmap !HGlvl eVlihEV. split_and!; try done. by eexists. }

      iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
      iDestruct (OmoUBgen_get with "PATH✓ [] [] [] [] [] Alive [] Iγh Tγh [] HGL7 Mk● HBlinks7 []
        GL7● links◯ Hγr7 Hnodes7 HkN7 HLP7 HLnode7 Hγp7") as %UBgen.
      1,7,6: done. 1: { rewrite lookup_take_Some. split; [done|]. lia. }
      { rewrite last_lookup' take_length Nat.min_l; [|lia].
        rewrite (_: S j - 1 = j); [|lia].
        rewrite lookup_take_Some. split; [done|]. lia. }
      { rewrite elem_of_list_lookup. eexists. destruct li. done. }
      3: lia. 3: { iEval (rewrite EQlih). iFrame "OPγh". }
      3: { iApply big_sepL_forall. iIntros (k lk Hk).
        rewrite lookup_take_Some in Hk. destruct Hk as [Hk LTk].
        iDestruct (big_sepL_lookup with "BIG3p3") as "BIG"; [exact Hk|].
        iDestruct (big_sepM_lookup with "BIG") as "H"; [exact kMkeyv|].
        iDestruct "H" as (???) "(keyv↪γ' & M⊢M' & UB)".
        iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
        iExists _. iFrame "M⊢M' UB". }
      3: { iEval (rewrite EQlih). iFrame "Tγh". }
      3: { repeat iExists _. iFrame "HMl". } { done. } { lia. }
      { iDestruct (big_sepL_lookup with "BIG1p3") as "$". exact Hlih. }
      { iDestruct (big_sepL_lookup with "BIG1p3") as "H"; [exact Hj|].
        iDestruct "H" as (n ??) "(Tli & (%& %keyvn &%&%&%& HMn & _) & _)".
        repeat iExists _. iFrame "Tli HMn". iSplitR; [done|].

        destruct (decide (keyvn = keyv)) as [->|NEQkeyvnkeyv]; [|done].
        destruct (decide (j = 0)) as [->|NZj].
        { (* Derive contradiction *)
          rewrite Hlih in Hj. inversion Hj. subst li. clear Hj.
          iEval (rewrite EQlih) in "Tli".
          iDestruct (NodeTracked'_agree_1 with "Tγh Tli") as %<-. iClear "Tli".
          iDestruct (meta_agree with "HMl HMn") as %EQ.
          inversion EQ. lia. }

        iDestruct (big_sepL_lookup_obj _ _ (j - 1) with "BIG4p3@V3") as "H".
        { rewrite lookup_drop (_: 1 + (j - 1) = j); [|lia]. done. }
        iDestruct "H" as (?????) "(Tli' & HMn₃ & IDXe & _ & _ & BIG)".
        iEval (rewrite view_at_objective_iff) in "Tli' HMn₃ IDXe BIG".
        iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".
        iDestruct (big_sepM_lookup with "BIG") as "H"; [exact kMkeyv|].
        iDestruct "H" as (???) "(keyv↪γ' & M⊢M' & UB)".
        iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".

        repeat iExists _. iFrame "HMn₃ M⊢M' UB IDXe". iPureIntro. done. }
      { iFrame "HMl". }
      { iDestruct (big_sepM_lookup with "BIGkM") as "H"; [exact kMkeyv|].
        iDestruct "H" as (???????????) "(Hγg' & keyv↪γ' & ⊒M & _)".
        iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
        subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
        iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
        iFrame "⊒M". }

      iPureIntro. done. }

    iAssert (@{V7} OmoEview γk M)%I with "[-]" as "#⊒M@V7".
    { iEval (rewrite big_sepM_lookup; [|exact kMkeyv]) in "BIGkM@V0'".
      iDestruct "BIGkM@V0'" as (???????????) "(Hγg' & keyv↪γ' & ⊒M@V0' & _)".
      iEval (rewrite view_at_objective_iff) in "Hγg' keyv↪γ'".
      iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
      subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
      iDestruct (view_at_mono_2 _ V7 with "⊒M@V0'") as "$".
      clear -LeV0'Vl2V2 LeV2V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }

    (* Insert a new event *)
    set opId := length Ek7.
    set M' := {[opId]} ∪ M.
    set eVop := mkOmoEvent (Lookup false) V7 M'.

    iMod (OmoAuth_insert_ro_gen_no_Token with "Mk● ⊒M@V7 []") as "(Mk● & #⊒M'@V7 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop (false, Vst) (false, Vst).
      { eapply per_key_step_Lookup; try done. }
      iPureIntro. split_and!; try done.
      rewrite list_lookup_fmap GL7gen. done. }

    set Ek7' := Ek7 ++ [eVop].
    set omok7' := omo_insert_r omok7 gen opId.

    iAssert (|==> OmoHbToken γk γks Ek7' omok7' GL7.*2 opId _ ∗
      [∗ list] li' ∈ (li :: opli),
        OmoHbSingletonS γr γgn γk li'.(node) opId li'.(eid) ∗
        EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γk li' opId))%I
            with "[Mk●]" as ">[Mk● #opId⊒liopli]".
    { iMod (OldestPathHb_new with "Mk● opId✓eVop ⊒liopli@V7") as "[Mk● opId⊒liopli]"; [done|].
      iModIntro. iFrame "Mk● opId⊒liopli". }

    iAssert (|==> OmoHbToken γk γks Ek7' omok7' GL7.*2 opId _ ∗
      HbMarkCond γr γgn γk keyv opId li (false, Vst) lb)%I
      with "[Mk●]" as ">[Mk● #HbMark]".
    { iDestruct (big_sepL_elem_of with "BIG1p3") as "H"; [exact liIN|].
      iDestruct "H" as (???) "(Tli & (%& %keyvn &%&%&%& HMn & _) & _)".

      destruct (decide (keyvn = keyv)) as [->|NEQkeyvnkeyv]; last first.
      { iModIntro. iFrame "Mk●".
        repeat iExists _. iFrame "Tli HMn".
        iEval (rewrite decide_False; [|lia]). done. }

      rewrite elem_of_list_lookup in liIN. destruct liIN as [j Hj].
      apply lookup_lt_Some in Hj as LTj.
      destruct (decide (j = 0)) as [->|NZj].
      { (* Derive contradiction *)
        iDestruct "INITp3" as (lih) "[%Hlih %EQlih]".
        rewrite Hlih in Hj. inversion Hj. subst li. clear Hj.
        iEval (rewrite EQlih) in "Tli".
        iDestruct (NodeTracked'_agree_1 with "Tγh Tli") as %<-. iClear "Tli".
        iDestruct (meta_agree with "HMl HMn") as %EQ.
        inversion EQ. lia. }

      iDestruct (big_sepL_lookup_obj _ _ (j - 1) with "BIG4p3@V3") as "H".
      { rewrite lookup_drop (_: 1 + (j - 1) = j); [|lia]. done. }
      iDestruct "H" as (?????) "(Tli' & HMn₃ & IDXe & Seen@V3 & _)".
      iEval (rewrite view_at_objective_iff) in "Tli' HMn₃ IDXe".
      iDestruct (NodeTracked'_agree_1 with "Tli Tli'") as %<-. iClear "Tli'".
      iDestruct (view_at_mono_2 _ V7 with "Seen@V3") as "Seen@V7".
      { clear -LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }

      iMod (OmoHbSingleton_new with "Mk● opId✓eVop Seen@V7") as "[Mk● opId⊒e]"; [done|].
      iModIntro. iFrame "Mk●".
      repeat iExists _. iFrame "Tli HMn".
      iEval (rewrite decide_True; [|split_and!; try done; lia]).
      repeat iExists _. iFrame "HMn₃ IDXe opId⊒e". }

    iDestruct (OmoHbToken_finish with "Mk●") as "[Mk● Mk●']".
    have LTgen : gen < length omok7.
    { apply lookup_lt_Some in GL7gen as LT.
      rewrite -EQlenGL7 in LT. done. }

    (* Re-establish the invariant *)
    iAssert (PerKeyOmoInv γkn γr γgn kN7 lb)%I with "[HkN7 Mk●' GL7● HGL7 HBlinks7]" as "HkN7".
    { iApply big_sepM_delete; [exact HkN7keyv|]. iFrame "HkN7".
      repeat iExists _. iFrame "keyv↪γ GNγk Mk●' GL7● HGL7". iSplitR.
      { iPureIntro; split; [done|]. rewrite omo_insert_r_length. done. }

      iApply (HbLinks_insert_r with "HBlinks7"); [done|].
      repeat iExists _. iFrame "InESetli HbMark OPli opId⊒liopli IDXgen".
      iDestruct (mono_list_idx_own_get with "links◯") as "$". destruct li. done. }

    iModIntro. iFrame "Hγr7 HkN7 Hnodes7 HLP7 HLnode7 Hγp7".
    iApply (big_sepM_delete _ _ keyv); [by rewrite lookup_delete_ne; [|lia]|]. iSplitR "BIGkE".
    - iEval (rewrite decide_True; [|lia]).
      iEval (rewrite decide_True; [|lia]).
      repeat iExists _. iSplitR; [iFrame "⊒V7"|]. iSplitL "Mk●"; [repeat iExists _; iFrame "∗#"|].
      iSplitL; last first.
      { iPureIntro. split; [done|]. clear -LeV0V0' LeV0'Vl2V2 LeV2V3 LeV3Vl5V5 LeV5Vl6V6 LeV6V7. solve_lat. }
      repeat iExists _. iFrame "HMl Iγh keyv↪γ". iFrame "#".
      iDestruct (view_at_elim with "⊒V7 ⊒M'@V7") as "$". iPureIntro. lia.
    - iApply (big_sepM_impl with "BIGkE"). iModIntro.
      iIntros (k E Hk) "H".
      destruct (decide (k < keyv)%Z) as [Cond|Cond].
      + iEval (rewrite decide_True; [|lia]). iFrame "H".
      + have NEQ : k ≠ keyv.
        { rewrite lookup_delete_Some in Hk. destruct Hk as [? _]. done. }
        iEval (rewrite decide_False; [|lia]). iFrame "H". }

  iDestruct "H" as "(Hγr7 & HkN7 & Hnodes7 & HLP7 & HLnode7 & Hγp7 & BIGkE)".
  iMod ("Commit" $! lo true keyvn3 with "[BIGkE Mk7●]") as "HΦ".
  { iSplitR; [iPureIntro; lia|].
    iApply big_sepM_delete; [exact kEkeyvn3|]. iSplitL "Mk7●".
    - iEval (rewrite decide_False; [|lia]).
      iEval (rewrite decide_True; [|lia]).
      iFrame "Mk7●".
    - iApply (big_sepM_impl with "BIGkE"). iModIntro.
      iIntros (k E Hk) "H".
      rewrite lookup_delete_Some in Hk. destruct Hk as [NEQk Hk].

      have IN : k ∈ dom kE by rewrite elem_of_dom.
      rewrite EQdomkE elem_of_list_to_set elem_of_list_lookup in IN.
      destruct IN as [i Hi]. apply lookup_Zseq_Some in Hi as CONDk.

      iEval (rewrite decide_True; [|lia]) in "H".
      iEval (rewrite (@decide_False _ (k = keyvn3)); [|lia]).
      iFrame "H". }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr7 Hγkn7 Hγp7 Hγgn7 HkN7 HLP7 HLnode7 Hnodes7]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr7 Hγkn7 Hγp7 Hγgn7 HkN7 HLP7 HLnode7 Hnodes7 TNG7". done. }

  iModIntro. wp_pures. iEval (rewrite bool_decide_false; [|done]).
  wp_pures. iEval (rewrite shift_0). wp_read. wp_let.
  wp_apply (queue_delete_spec with "[]"); [done|..].
  { iSplitR; [iFrame "Hγg"|].
    iDestruct (big_sepM_lookup with "BIGkM") as "$"; [exact kMkeyvn3|].
    iFrame "Tγn3 HMn3 HMn3₃ eln7✓eVln7".
    iDestruct (mono_list_idx_own_get with "Hγmw7'◯") as "$".
    { rewrite Homom7 omo_append_w_write_op lookup_app_r; [|by rewrite -omo_write_op_length; lia].
      rewrite -omo_write_op_length EQlenomom7 /=. done. }

    iSplitL.
    - iApply (monPred_in_mono with "⊒V3"). simpl. solve_lat.
    - iEval (rewrite eVln7EV /=). iFrame "⊒V7". }

  iIntros (b8) "_". wp_pures. iEval (rewrite shift_0).
  iEval (rewrite own_loc_na_vec_cons own_loc_na_vec_singleton) in "lo↦".
  iDestruct "lo↦" as "[lo↦ lo₁↦]".
  wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. iApply "HΦ". iEval (rewrite shift_0). iFrame.
Qed.

End proof_removemin.
