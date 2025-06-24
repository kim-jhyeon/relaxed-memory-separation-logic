
From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.algebra Require Import lib.mono_list.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi Require Import fractional.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.examples.algebra Require Import mono_list_list.
From gpfsl.examples.logic Require Import mono_list saved_vprop.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From gpfsl.examples.arc Require Import code spec_composition proof_composition_def_lemma.

Require Import iris.prelude.options.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section Arc.
Context `{!noprolG Σ, !atomicG Σ, !arcG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).
Local Open Scope nat_scope.

Implicit Types
  (γg γn γnl γs γsa γwa γb γm γes γss γew γsw γu γd γl γul : gname) (qs qw qsa qwa : Qp) (alive : bool)
  (omo omos omow : omoT) (l : loc) (mos mow : list loc_state)
  (stlist : list arc_state) (st stf : arc_state)
  (eV : omo_event arc_event) (eVl eVs : omo_event loc_event)
  (E : history arc_event) (Es Ew : history loc_event)
  (arcs sarc warc : gmap event_id ainfo_type)
  (ainfo : ainfo_type)
  (sdom wdom adom upds dgds lcks ulcks : gset event_id)
  .

Local Tactic Notation "gname_agree" "with" constr(Hs) :=
  iDestruct (ArcGname_agree with Hs) as %(<- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <-).

Lemma create_strong :
  create_strong' ArcInv StrongArc.
Proof.
  intros Ec l P1 P2 V0 N. iIntros "%PasFrac #⊒V0 ls↦ lw↦ P1".

  iCombine "ls↦ lw↦ P1" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1) "(#⊒V1 & %LeV0V1 & (ls↦@V1 & lw↦@V1 & P1@V1))".

  iAssert (@{V1} ⊒V1)%I with "[]" as "#⊒V1@V1"; [done|].
  iAssert (|==> @{V1} (∃ γes γss V1' (eVs0 : omo_event loc_event), ⊒V1' ∗
    OmoAuth γes γss (1/2)%Qp [eVs0] (omo_append_w [] 0 []) [(0, (#1, V1'))] _ ∗ @{V1'} OmoEview γes {[0]} ∗
    append_only_loc l γes ∅ cas_only ∗ OmoTokenW γes 0 ∗ OmoEinfo γes 0 eVs0 ∗ ⌜ eVs0.(type) = WriteE (#1, V1') ∧ V1 ⊑ V1' ⌝))%I
      with "[ls↦@V1]" as ">(%γes & %γss & %V1' & %eVs0 & #⊒V1'@V1 & Ms● & #⊒Ms@V1 & omos↦ & WCOMMITs & #es0✓eVs0 & [%eVs0EV %LeV1V1'])".
  { iCombine "ls↦@V1 ⊒V1@V1" as "RES". rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[ls↦ #⊒V1]". iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 ls↦")
      as (γes γss V1' eVs0) "(#⊒V1' & Ms● & [#⊒Ms@V1' #⊒V1'@V1] & omos↦ & WCOMMITs & #es0✓eVs0 & [%eVs0EV _])"; [done|].
    iModIntro. repeat iExists _. iFrame "⊒V1' Ms● omos↦ WCOMMITs ⊒Ms@V1' es0✓eVs0".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1'@V1" as %?. done. }
  iAssert (|==> @{V1} (∃ γew γsw V1'' (eVw0 : omo_event loc_event), ⊒V1'' ∗
    OmoAuth γew γsw (1/2)%Qp [eVw0] (omo_append_w [] 0 []) [(0, (#1, V1''))] _ ∗ @{V1''} OmoEview γew {[0]} ∗
    append_only_loc (l >> 1) γew ∅ cas_only ∗ OmoTokenW γew 0 ∗ OmoEinfo γew 0 eVw0 ∗ ⌜ eVw0.(type) = WriteE (#1, V1'') ∧ V1 ⊑ V1'' ⌝))%I
      with "[lw↦@V1]" as ">(%γew & %γsw & %V1'' & %eVw0 & #⊒V1''@V1 & Mw● & #⊒Mw@V1 & omow↦ & WCOMMITw & #ew0✓eVw0 & [%eVw0EV %LeV1V1''])".
  { iCombine "lw↦@V1 ⊒V1@V1" as "RES". rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[lw↦ #⊒V1]". iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 lw↦")
      as (γew γsw V1'' eVw0) "(#⊒V1'' & Mw● & [#⊒Mw@V1'' #⊒V1''@V1] & omow↦ & WCOMMITw & #ew0✓eVw0 & [%eVw0EV _])"; [done|].
    iModIntro. repeat iExists _. iFrame "⊒V1'' Mw● omow↦ WCOMMITw ⊒Mw@V1'' ew0✓eVw0".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1''@V1" as %?. done. }

  rewrite !view_at_objective_iff.
  iAssert (⌜ V1' ⊑ V1 ∧ V1'' ⊑ V1 ⌝)%I with "[]" as %[LeV1'V1 LeV1''V1].
  { rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1'@V1" as %?. iDestruct "⊒V1''@V1" as %?. done. }
  have [EQV1' EQV1''] : V1 = V1' ∧ V1 = V1'' by solve_lat. subst V1' V1''.

  set M := {[0%nat]}.
  set eVop := mkOmoEvent StrongInit V1 M.
  set stf : arc_state := (({[0]}, V1, M), ({[0]}, V1, M)).

  iMod (@mono_list_own_alloc gname _ _ []) as (γnl) "[Hγnl _]".

  iMod (@OmoAuth_alloc_Gname _ _ _ _ _ eVop stf _ γnl _ arc_interpretable with "WCOMMITs")
    as (γg γs) "(M● & #⊒M@V1 & #opId↦es0 & #opId✓eVop & #opId↪stf & #Hγx & WCOMMIT)"; [by eapply arc_step_StrongInit|done|].
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ 0 M with "M● [] opId✓eVop") as "[M● #opId⊒es0]"; [set_solver-|iFrame "⊒Ms@V1"|].
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ 0 M with "M● [] opId✓eVop") as "[M● #opId⊒ew0]"; [set_solver-|iFrame "⊒Mw@V1"|].
  iDestruct (OmoHbToken_finish with "M●") as "[M● M●']".
  iMod (CWMono_new γg γes) as (γm) "Hγm".
  iMod (CWMono_insert_last_last (wr_event 0) with "Hγm M● Ms● opId↦es0") as "(Hγm & #MONO✓opId & M● & Ms●)"; [done|done|].

  iMod (@ghost_map_alloc_empty _ event_id ainfo_type) as (γsa) "Hγsa".
  iMod (@ghost_map_alloc_empty _ event_id ainfo_type) as (γwa) "Hγwa".
  iMod (@ghost_var_alloc _ bool _ true) as (γb) "Hγb".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γu) "Hγu".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γd) "Hγd".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γl) "Hγl".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γul) "[Hγul Hγul']".
  remember (encode (γsa,γwa,γb,γm,γes,γss,γew,γsw,γu,γd,γl,γul)) as γn eqn:Hγn.
  iMod (mono_list_auth_own_update [γn] with "Hγnl") as "[_ Hγnl']"; [by rewrite -(app_nil_l [γn]); apply prefix_app_r|].
  iDestruct (mono_list_idx_own_get 0 γn with "Hγnl'") as "#Hγnl"; [done|].

  iAssert (ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul)%I with "[]" as "#HN"; [by repeat iExists _; iFrame "#"|].

  set ainfo : ainfo_type := ((1/2)%Qp, V1, ∅, ∅, cas_only).
  iMod (ghost_map_insert 0 ainfo with "Hγsa") as "[Hγsa opId↪ainfo]"; [done|].
  iMod (ghost_map_insert 0 ainfo with "Hγwa") as "[Hγwa e0↪ainfo]"; [done|].
  have Hfrac : (1 = (1/2/2 + 1/2/2) + 1/2/2 + 1/2/2)%Qp by compute_done. rewrite {6}Hfrac. clear Hfrac.
  iDestruct "Hγb" as "[[Hγb Hγb'] Hγb0]". iDestruct "P1@V1" as "[[P1@V1a P1@V1b] P1@V1']".

  iMod (inv_alloc (arcN N) _ (ArcInternalInv γg l P1 P2) with "[-P1@V1' M●' opId↪ainfo Hγb' WCOMMIT]") as "#AInv".
  { iNext. repeat iExists _. iFrame "HN M● Ms● Mw● Hγsa Hγwa Hγm Hγb". simpl.
    do 4 iExists _. iExists stf,0,0,eVs0,eVw0,1,1%Z. iExists V1,V1,V1,(1/2/2)%Qp,(1/2/2)%Qp,_,_. iExists M,M,M,M.
    iFrame "omos↦ omow↦". iFrame "Hγu Hγd Hγul Hγl es0✓eVs0 ew0✓eVw0 P1@V1a P1@V1b Hγb0 Hγul' e0↪ainfo ⊒M@V1 ⊒Mw@V1".
    iSplit; last iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
    - iApply big_sepL_singleton. iExists 0. iFrame "opId↦es0 opId⊒es0 MONO✓opId".
    - iApply big_sepL_singleton. iExists 0,stf,eVs0. iFrame "opId↦es0 opId⊒es0 opId↪stf es0✓eVs0 MONO✓opId".
      subst stf. rewrite eVs0EV size_singleton /=. replace (Z.of_nat 1) with 1%Z by lia. done.
    - iApply big_sepL_singleton. iExists eVw0,1%Z. iFrame "ew0✓eVw0". rewrite eVw0EV /=. done.
    - iApply big_sepL_singleton. iExists eVw0,1%Z. iFrame "ew0✓eVw0". rewrite eVw0EV /=. done.
    - iSplit; [|done]. iExists eVop. iFrame "opId✓eVop". done.
    - subst stf. rewrite size_singleton. iSplit; [|iPureIntro; split; try done; lia]. iLeft. iExists 0. iFrame "opId⊒ew0".
    - iPureIntro. rewrite !last_singleton eVs0EV eVw0EV /= dom_insert_L dom_empty_L.
      have EQ : M ∪ ∅ = M by set_solver-. rewrite EQ. split_and!; try done.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|done]. rewrite map_fold_empty. compute_done.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|done]. rewrite map_fold_empty. compute_done.
      + unfold ArcsValid. intros. subst M. rewrite elem_of_singleton in H. subst e. simpl. lia.
      + unfold ArcsValid. intros. subst M. rewrite elem_of_singleton in H. subst e. simpl. lia.
      + unfold ArcsValid2. intros. destruct e; [|done]. inversion H. subst eV. done.
      + unfold SeenClone. intros. destruct e'; [|done]. inversion H0. subst eV. done.
      + unfold SeenWeakClone. intros. destruct e'; [|done]. inversion H0. subst eV. done.
      + compute_done.
      + rewrite /ArcAlive Forall_singleton. done.
      + unfold EventIdValid. intros. destruct e; [|done]. inversion H. done.
      + rewrite !map_fold_insert_L; [|solve_lat|done]. rewrite !map_fold_empty. solve_lat.
      + unfold SeenUpgrade. intros. destruct e; [|done]. inversion H. subst eV. done.
      + unfold SeenDowngrade. intros. destruct e; [|done]. inversion H. subst eV. done.
      + unfold SeenUnlock. intros. left. done.
      + unfold ArcsSeen. intros. destruct (decide (e = 0)) as [->|NEQ].
        * rewrite lookup_insert in H. inversion H. subst ainfo0. done.
        * rewrite lookup_insert_ne in H; [|done]. done.
      + unfold ArcsSeen. intros. destruct (decide (e = 0)) as [->|NEQ].
        * rewrite lookup_insert in H. inversion H. subst ainfo0. done.
        * rewrite lookup_insert_ne in H; [|done]. done.
      + rewrite /StlistValid Forall_singleton. intros. done. }

  iModIntro. iExists γg,γs,V1,M,(1/2)%Qp. iFrame "M●' P1@V1' WCOMMIT ⊒V1". iSplit; [|done].
  repeat iExists _. iFrame "HN AInv ⊒M@V1 ⊒Ms@V1 ⊒Mw@V1 opId✓eVop opId↪ainfo Hγb'". iSplit.
  - iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
  - iPureIntro. split_and!; try done. by left.
Qed.

Lemma create_weak :
  create_weak' ArcInv WeakArc.
Proof.
  intros Ec l P1 P2 V0 N. iIntros "#⊒V0 ls↦ lw↦ P2".

  iCombine "ls↦ lw↦ P2" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1) "(#⊒V1 & %LeV0V1 & (ls↦@V1 & lw↦@V1 & P2@V1))".

  iAssert (@{V1} ⊒V1)%I with "[]" as "#⊒V1@V1"; [done|].
  iAssert (|==> @{V1} (∃ γes γss V1' (eVs0 : omo_event loc_event), ⊒V1' ∗
    OmoAuth γes γss (1/2)%Qp [eVs0] (omo_append_w [] 0 []) [(0, (#0, V1'))] _ ∗ @{V1'} OmoEview γes {[0]} ∗
    append_only_loc l γes ∅ cas_only ∗ OmoTokenW γes 0 ∗ OmoEinfo γes 0 eVs0 ∗ ⌜ eVs0.(type) = WriteE (#0, V1') ∧ V1 ⊑ V1' ⌝))%I
      with "[ls↦@V1]" as ">(%γes & %γss & %V1' & %eVs0 & #⊒V1'@V1 & Ms● & #⊒Ms@V1 & omos↦ & WCOMMITs & #es0✓eVs0 & [%eVs0EV %LeV1V1'])".
  { iCombine "ls↦@V1 ⊒V1@V1" as "RES". rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[ls↦ #⊒V1]". iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 ls↦")
      as (γes γss V1' eVs0) "(#⊒V1' & Ms● & [#⊒Ms@V1' #⊒V1'@V1] & omos↦ & WCOMMITs & #es0✓eVs0 & [%eVs0EV _])"; [done|].
    iModIntro. repeat iExists _. iFrame "⊒V1' Ms● omos↦ WCOMMITs ⊒Ms@V1' es0✓eVs0".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1'@V1" as %?. done. }
  iAssert (|==> @{V1} (∃ γew γsw V1'' (eVw0 : omo_event loc_event), ⊒V1'' ∗
    OmoAuth γew γsw (1/2)%Qp [eVw0] (omo_append_w [] 0 []) [(0, (#1, V1''))] _ ∗ @{V1''} OmoEview γew {[0]} ∗
    append_only_loc (l >> 1) γew ∅ cas_only ∗ OmoTokenW γew 0 ∗ OmoEinfo γew 0 eVw0 ∗ ⌜ eVw0.(type) = WriteE (#1, V1'') ∧ V1 ⊑ V1'' ⌝))%I
      with "[lw↦@V1]" as ">(%γew & %γsw & %V1'' & %eVw0 & #⊒V1''@V1 & Mw● & #⊒Mw@V1 & omow↦ & WCOMMITw & #ew0✓eVw0 & [%eVw0EV %LeV1V1''])".
  { iCombine "lw↦@V1 ⊒V1@V1" as "RES". rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[lw↦ #⊒V1]". iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 lw↦")
      as (γew γsw V1'' eVw0) "(#⊒V1'' & Mw● & [#⊒Mw@V1'' #⊒V1''@V1] & omow↦ & WCOMMITw & #ew0✓eVw0 & [%eVw0EV _])"; [done|].
    iModIntro. repeat iExists _. iFrame "⊒V1'' Mw● omow↦ WCOMMITw ⊒Mw@V1'' ew0✓eVw0".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1''@V1" as %?. done. }

  rewrite !view_at_objective_iff.
  iAssert (⌜ V1' ⊑ V1 ∧ V1'' ⊑ V1 ⌝)%I with "[]" as %[LeV1'V1 LeV1''V1].
  { rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1'@V1" as %?. iDestruct "⊒V1''@V1" as %?. done. }
  have [EQV1' EQV1''] : V1 = V1' ∧ V1 = V1'' by solve_lat. subst V1' V1''.

  set M := {[0%nat]}.
  set eVop := mkOmoEvent WeakInit V1 M.
  set stf : arc_state := ((∅, V1, M), ({[0]}, V1, M)).

  iMod (@mono_list_own_alloc gname _ _ []) as (γnl) "[Hγnl _]".

  iMod (@OmoAuth_alloc_Gname _ _ _ _ _ eVop stf _ γnl _ arc_interpretable with "WCOMMITs")
    as (γg γs) "(M● & #⊒M@V1 & #opId↦es0 & #opId✓eVop & #opId↪stf & #Hγx & WCOMMIT)"; [by eapply arc_step_WeakInit|done|].
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ 0 M with "M● [] opId✓eVop") as "[M● #opId⊒es0]"; [set_solver-|iFrame "⊒Ms@V1"|].
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ 0 M with "M● [] opId✓eVop") as "[M● #opId⊒ew0]"; [set_solver-|iFrame "⊒Mw@V1"|].
  iDestruct (OmoHbToken_finish with "M●") as "[M● M●']".
  iMod (CWMono_new γg γes) as (γm) "Hγm".
  iMod (CWMono_insert_last_last (wr_event 0) with "Hγm M● Ms● opId↦es0") as "(Hγm & #MONO✓opId & M● & Ms●)"; [done|done|].

  iMod (@ghost_map_alloc_empty _ event_id ainfo_type) as (γsa) "Hγsa".
  iMod (@ghost_map_alloc_empty _ event_id ainfo_type) as (γwa) "Hγwa".
  iMod (@ghost_var_alloc _ bool _ true) as (γb) "Hγb".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γu) "Hγu".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γd) "Hγd".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γl) "Hγl".
  iMod (@ghost_var_alloc _ (gset event_id) _ M) as (γul) "[Hγul Hγul']".
  remember (encode (γsa,γwa,γb,γm,γes,γss,γew,γsw,γu,γd,γl,γul)) as γn eqn:Hγn.
  iMod (mono_list_auth_own_update [γn] with "Hγnl") as "[_ Hγnl']"; [by rewrite -(app_nil_l [γn]); apply prefix_app_r|].
  iDestruct (mono_list_idx_own_get 0 γn with "Hγnl'") as "#Hγnl"; [done|].

  iAssert (ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul)%I with "[]" as "#HN"; [by repeat iExists _; iFrame "#"|].

  set ainfo : ainfo_type := ((1/2)%Qp, V1, ∅, ∅, cas_only).
  iMod (ghost_map_insert 0 ainfo with "Hγwa") as "[Hγwa opId↪ainfo]"; [done|].
  have Hfrac : (1 = (1/2 + 1/2/2) + 1/2/2)%Qp by compute_done. rewrite {6}Hfrac. clear Hfrac.
  iDestruct "Hγb" as "[Hγb Hγb']".

  iMod (inv_alloc (arcN N) _ (ArcInternalInv γg l P1 P2) with "[-P2@V1 M●' opId↪ainfo Hγb' WCOMMIT Hγul']") as "#AInv".
  { iNext. repeat iExists _. iFrame "HN M● Ms● Mw● Hγsa Hγwa Hγm Hγb". simpl.
    do 4 iExists _. iExists stf,0,0,eVs0,eVw0,0,1%Z. iExists V1,V1,V1,(1/2)%Qp,(1/2)%Qp,_,_. iExists M,M,M,M.
    iFrame "omos↦ omow↦". iFrame "Hγu Hγd Hγul Hγl es0✓eVs0 ew0✓eVw0 ⊒M@V1 ⊒Mw@V1".
    iSplit; last iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
    - iApply big_sepL_singleton. iExists 0. iFrame "opId↦es0 opId⊒es0 MONO✓opId".
    - iApply big_sepL_singleton. iExists 0,stf,eVs0. iFrame "opId↦es0 opId⊒es0 opId↪stf es0✓eVs0 MONO✓opId".
      subst stf. rewrite eVs0EV size_empty /=. replace (Z.of_nat 0) with 0%Z by lia. done.
    - iApply big_sepL_singleton. iExists eVw0,1%Z. iFrame "ew0✓eVw0". rewrite eVw0EV /=. done.
    - iApply big_sepL_singleton. iExists eVw0,1%Z. iFrame "ew0✓eVw0". rewrite eVw0EV /=. done.
    - iSplit; [|done]. iRight. iRight. done.
    - iPureIntro. set_solver-.
    - iPureIntro. rewrite !last_singleton eVs0EV eVw0EV /= dom_insert_L dom_empty_L Qp.half_half.
      have EQ : M ∪ ∅ = M by set_solver-. rewrite EQ. split_and!; try done.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|done]. rewrite map_fold_empty. compute_done.
      + unfold ArcsValid. intros. subst M. rewrite elem_of_singleton in H. subst e. simpl. lia.
      + unfold ArcsValid2. intros. destruct e; [|done]. inversion H. subst eV. done.
      + unfold SeenWeakClone. intros. destruct e'; [|done]. inversion H0. subst eV. done.
      + rewrite /ArcAlive Forall_singleton. done.
      + unfold EventIdValid. intros. destruct e; [|done]. inversion H. done.
      + rewrite !map_fold_insert_L; [|solve_lat|done]. rewrite !map_fold_empty. solve_lat.
      + unfold SeenUpgrade. intros. destruct e; [|done]. inversion H. subst eV. done.
      + unfold SeenDowngrade. intros. destruct e; [|done]. inversion H. subst eV. done.
      + unfold SeenUnlock. intros. left. done.
      + unfold ArcsSeen. intros. destruct (decide (e = 0)) as [->|NEQ].
        * rewrite lookup_insert in H. inversion H. subst ainfo0. done.
        * rewrite lookup_insert_ne in H; [|done]. done.
      + rewrite /StlistValid Forall_singleton. intros. done.
      + solve_lat. }

  iModIntro. iExists γg,γs,V1,M. iFrame "M●' WCOMMIT ⊒V1". iSplit; [|done].
  repeat iExists _. iFrame "HN AInv ⊒M@V1 ⊒Ms@V1 ⊒Mw@V1 opId✓eVop opId↪ainfo Hγb' Hγul' P2@V1". iSplit.
  - iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
  - iPureIntro. split_and!; try done. set_solver-.
Qed.

Lemma strong_count_spec :
  strong_count_spec' code.strong_count ArcInv StrongArc.
Proof.
  intros N DISJ l tid γg q M e V0 P1 P2. iIntros "#⊒V0 SArc" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".

  (* Inv access 1 *)
  wp_lam. iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 & >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).

  wp_apply (append_only_loc_relaxed_read with "[$Ms●1 $⊒Ms $omos↦1 $⊒V0']"); [solve_ndisj|].
  iIntros (es1 gens1 vs1 Vs1 V1 eVs1 eVsn1) "(Pures & Ms●1 & RCOMMIT & #MAXes1 & #es1✓eVs1 & #esn1✓eVsn1 & #es1=esn1 & #⊒V1 & _ & #⊒Ms1@V1 & omos↦1)".
  iDestruct "Pures" as %(Hgens1 & eVs1EV & LeV0'V1 & eVsn1EV & eVsn1SYNC).

  iDestruct (big_sepL_lookup with "AllStrongs1") as (e1 st1 eVs1')
    "(e1↦es1 & e1⊒es1 & e1↪st1 & es1✓eVs1' & MONO✓e1 & %eVs1'EV & Hgens1)"; [exact Hgens1|].
  iDestruct (OmoEinfo_agree with "es1✓eVs1 es1✓eVs1'") as %<-.
  rewrite eVs1EV /= in eVs1'EV. subst vs1.
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.

  (* Prove that the message that we read is nonzero *)
  iAssert (⌜ size st1.1.1.1 ≠ 0 ⌝)%I with "[-]" as %NZSZ.
  { iIntros "%ZSZ". destruct (decide (gens1 = length omos1 - 1)) as [->|NEQ].
    - replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Hgens1 by lia.
      rewrite omo_write_op_length -last_lookup LASTesf1 in Hgens1. inversion Hgens1. subst es1.
      iDestruct (OmoEinfo_agree with "esf1✓eVsf1 es1✓eVs1") as %<-. rewrite eVsf1EV in eVs1EV. inversion eVs1EV. subst nsf1 Vs1.
      have Zstf1 : size stf1.1.1.1 = 0 by lia. apply size_empty_inv in Zstf1. fold_leibniz.
      apply elem_of_dom_2 in Hsarc1e. rewrite DOMsarc1 Zstf1 in Hsarc1e. done.
    - have [es1' Hes1'] : is_Some (omo_write_op omos1 !! (S gens1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgens1. rewrite omo_write_op_length in NEQ. lia. }
      iDestruct (big_sepL_lookup with "AllStrongs1") as (e1' st1' eVs1')
        "(e1'↦es1' & e1'⊒es1' & e1'↪st1' & es1'✓eVs1'' & MONO✓e1' & %eVs1'EV' & Hgens1')"; [exact Hes1'|].
      iDestruct "Hgens1'" as (omos e1'' es1'' eV1 eVs1'' st1'') "(Ms◯ & e1''↦es1'' & e1✓eV1 & es1✓eVs1'' & e1↪st1'' &
        _ & (%Hes1'' & %eVs1''EV & %NZ & _))".
      iDestruct (OmoAuth_OmoSnapOmo with "Ms●1 Ms◯") as %PREFIXomos1.
      replace (S gens1 - 1) with gens1 in Hes1'' by lia. rewrite -lookup_omo_wr_event in Hes1''.
      eapply omo_prefix_lookup_Some in Hes1'' as Hes1'''; [|done].
      rewrite lookup_omo_wr_event omo_insert_r_write_op Hgens1 in Hes1'''. inversion Hes1'''. subst es1''.
      iDestruct (OmoCW_agree_2 with "e1↦es1 e1''↦es1''") as %[_ <-]. iDestruct (OmoSnap_agree with "e1↪st1 e1↪st1''") as %<-. lia. }

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set sarc1' := <[e := ainfo1]> (delete e sarc1).
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
  iMod (ghost_map_insert e ainfo1 with "Hγsa1") as "[Hγsa1 e↪ainfo1]"; [by apply lookup_delete|].

  iMod "AU" as (????) "[M●1' [_ Commit]]".
  iMod ("Commit" $! (size st1.1.1.1) with "[$M●1' Hγb e↪ainfo1]") as "HΦ".
  { iSplit; [|iPureIntro;lia]. repeat iExists _. iFrame "HN AInv ⊒M ⊒Ms ⊒Mw e↪ainfo1 Hγb e✓eV".
    replace ainfo1.1.1.1.2 with V1; [|solve_lat]. iFrame "⊒V1". iPureIntro. split_and!; try done. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγm1 Hγb1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo1) in Hsarc1e as EQdom. rewrite -EQdom.
    iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 Hnsf1 esf1✓eVsf1 ewf1✓eVwf1".
    iFrame "⊒upds1@Vwf1 ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1 P2". iSplitR; last iSplitL.
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks1") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
      right. destruct (decide (e0 = e)) as [->|NEQ].
      + rewrite Hsarc1e in H. inversion H. subst ainfo0. exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver +H0.
      + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - iApply (append_only_type_condition_update with "Hty1"); try done.
    - rewrite EQdom. eapply (sarc_update_1 _ _ _ ainfo1) in Hsarc1e as H; try done; [|solve_lat].
      eapply (sarc_update_2 _ _ _ ainfo1 _ _ _ _ lcks1 lcks1) in Hsarc1e as H0; try done. clear eVEV. des. iPureIntro. split_and!; try done.
      rewrite H0. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.

Lemma weak_count_spec :
  weak_count_spec' code.weak_count ArcInv StrongArc.
Proof.
  intros N DISJ l tid γg q M e V0 P1 P2. iIntros "#⊒V0 SArc" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  wp_lam. wp_pures. rewrite -[Z.to_nat 1]/(1%nat).

  (* Inv access 1 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 &
    >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).

  wp_apply (append_only_loc_relaxed_read with "[$Mw●1 $⊒Mw $omow↦1 $⊒V0']"); [solve_ndisj|].
  iIntros (ew1 genw1 vw1 Vw1 V1 eVw1 eVwn1) "(Pures & Mw●1 & _ & #MAXew1 & #ew1✓eVw1 & #ewn1✓eVwn1 & _ & #⊒V1 & _ & #⊒Mw1@V1 & omow↦1)".
  iDestruct "Pures" as %(Hgenw1 & eVw1EV & LeV0'V1 & eVwn1EV & eVwn1SYNC).
  iDestruct (big_sepL_lookup with "AllWeaks1") as (eVw1' zw1) "(ew1✓eVw1' & [%eVw1'EV %GEzw1] & Hgenw1)"; [exact Hgenw1|].
  iDestruct (OmoEinfo_agree with "ew1✓eVw1 ew1✓eVw1'") as %<-. rewrite eVw1EV /= in eVw1'EV. subst vw1.

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set sarc1' := <[e := ainfo1]> (delete e sarc1).
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
  iMod (ghost_map_insert e ainfo1 with "Hγsa1") as "[Hγsa1 e↪ainfo1]"; [by apply lookup_delete|].

  iMod "AU" as (????) "[M●1' [_ Commit]]".
  iMod ("Commit" $! zw1 with "[$M●1' Hγb e↪ainfo1]") as "HΦ".
  { iSplit; [|iPureIntro;lia]. repeat iExists _. iFrame "HN AInv ⊒M ⊒Ms ⊒Mw e↪ainfo1 Hγb e✓eV".
    replace ainfo1.1.1.1.2 with V1; [|solve_lat]. iFrame "⊒V1". iPureIntro. split_and!; try done. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγm1 Hγb1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 esf1✓eVsf1 ewf1✓eVwf1 Hnsf1 P2 ⊒upds1@Vwf1
      ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitR; last iSplitL.
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks1") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
      right. destruct (decide (e0 = e)) as [->|NEQ].
      + rewrite Hsarc1e in H. inversion H. subst ainfo0. exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver +H0.
      + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - iApply (append_only_type_condition_update with "Hty1"); try done.
    - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo1) in Hsarc1e as H; try done; [|solve_lat]. clear eVEV.
      eapply (sarc_update_2 _ _ _ ainfo1 _ _ _ _ lcks1 _ ulcks1) in Hsarc1e as H0; try done. des. split_and!; try done.
      rewrite H0. replace (Vbs1 ⊔ (Vbw1 ⊔ V1)) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.

Lemma is_unique_spec :
  is_unique_spec' code.is_unique ArcInv StrongArc.
Proof.
  intros N DISJ l tid γg q M e V0 P1 P2. iIntros "%PasFrac #⊒V0 SArc P1" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  wp_lam. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casᵃᶜ(_,_,_))%E.

  (* Inv access 1 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Mw") as (Mw') "(M●1 & #⊒Mw' & M⊢Mw' & %SubMwMw')".
  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' P1" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & P1@V0''))".

  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 & >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).
  iDestruct (OmoAuth_omo_nonempty with "Mw●1") as %Nomow1. iDestruct (OmoSnapOmo_get with "Mw●1") as "#Mw◯1".
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [by iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_general with "[$Mw●1 $⊒Mw' $omow↦1 $⊒V0'']"); try done; [solve_ndisj|set_solver|].
  iIntros (b1 ew1 genw1 vw1 Vw1 V1 mow1' omow1' eVw1 eVwn1)
    "(Pures & #MAXew1 & #ew1✓eVw1 & #ewn1✓eVwn1 & Mw●1 & #⊒V1 & #⊒Mw1@V1 & CASE)".
  iDestruct "Pures" as %(Eqgenw1 & eVw1EV & LeV0''V1).
  iDestruct "CASE" as "[(Pures & _ & omow↦1 & _) | [Pures sVw1]]".
  { (* CAS failed, commit *)
    iDestruct "Pures" as %(-> & NEQvw1 & -> & Homow1' & eVwn1EV & eVwn1SYNC).

    set ainfo' := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
    set sarc1' := <[e := ainfo']> (delete e sarc1).
    iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
    iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
    iMod (ghost_map_insert e ainfo' with "Hγsa1") as "[Hγsa1 e↪ainfo]"; [by apply lookup_delete|].
    iAssert (⌜ nsf1 ≠ 0 ⌝)%I with "[-]" as %NZnsf1.
    { iIntros "%Znsf1". rewrite EQnsf1 in Znsf1. apply size_empty_inv in Znsf1. fold_leibniz.
      rewrite Znsf1 in DOMsarc1. apply elem_of_dom_2 in Hsarc1e. rewrite DOMsarc1 in Hsarc1e. set_solver +Hsarc1e. }

    iAssert (⌜ ¬is_unique_must_success E1 stlist1 M e ⌝)%I with "[-]" as %FAIL.
    { unfold not, is_unique_must_success. iIntros (H). destruct H as (stf & LASTstf & H1 & H2 & INCL).
      rewrite LASTstf1 in LASTstf. inversion LASTstf. subst stf. destruct ty1.
      - iDestruct "Hty1" as "[CASE [% %]]". subst zwf1 qu1.
        iAssert (⌜ ewf1 ∈ Mw' ⌝)%I with "[-]" as %e'Mw'.
        { iDestruct "CASE" as "[[%e' #e'⊒ewf1]|[(%e' & %ainfo'' & %He' & %ewf1IN)|%Znsf1]]"; [..|lia].
          - iDestruct (OmoAuth_OmoHb_l with "M●1 e'⊒ewf1") as %VALe'. apply INCL in VALe'.
            by iDestruct (OmoHb_HbIncluded with "e'⊒ewf1 M⊢Mw'") as %e'Mw'.
          - apply elem_of_dom_2 in He' as e'INdom. rewrite DOMsarc1 H1 elem_of_singleton in e'INdom. subst e'.
            rewrite Hsarc1e in He'. inversion He'. subst ainfo''. iPureIntro. set_solver. }
        rewrite last_lookup -omo_write_op_length in LASTewf1.
        replace (Init.Nat.pred (length omow1)) with (length omow1 - 1) in LASTewf1 by lia.

        iAssert (⌜ ewf1 ≠ ew1 ⌝)%I with "[-]" as %NEQ.
        { iIntros (EQ). subst ew1. iDestruct (OmoEinfo_agree with "ewf1✓eVwf1 ew1✓eVw1") as %<-.
          rewrite eVwf1EV in eVw1EV. inversion eVw1EV. subst vw1. rewrite H2 size_singleton in NEQvw1. inversion NEQvw1. lia. }
        iDestruct (OmoLt_get _ _ _ _ _ _ (wr_event genw1) (wr_event (length omow1 - 1)) with "Mw●1") as "#ew1<ewf1".
        { by rewrite Homow1' lookup_omo_wr_event omo_insert_r_write_op. } { by rewrite Homow1' lookup_omo_wr_event omo_insert_r_write_op. }
        { apply lookup_lt_Some in Eqgenw1 as LT. rewrite -omo_write_op_length in LT. simpl.
          destruct (decide (genw1 = length omow1 - 1)) as [->|NEQ']; [|lia].
          rewrite Eqgenw1 in LASTewf1. inversion LASTewf1. subst ew1. done. }
        iDestruct (big_sepS_elem_of with "MAXew1") as "ewf1≤ew1"; [exact e'Mw'|].
        by iDestruct (OmoLe_Lt_contra with "ewf1≤ew1 ew1<ewf1") as %?.
      - iDestruct "Hty1" as %(_ & _ & (e' & ainfo'' & IN & He' & EQswriter) & _). rewrite H1 in IN.
        have EQ : e' = e by set_solver. subst e'.
        rewrite Hsarc1e in He'. inversion He'. subst ainfo''. rewrite Hainfo2 in EQswriter. done. }

    have LeV0V1 : V0 ⊑ V1 by solve_lat.
    iMod "AU" as (????) "[>M●1' [_ Commit]]". iDestruct (OmoAuth_agree with "M●1 M●1'") as %(<- & <- & <- & <-).
    iMod ("Commit" $! false V1 E1 omo1 M with "[$M●1' $⊒V1 $P1@V0'' $⊒M@V0'']") as "HΦ"; [done|].

    iMod ("Hclose" with "[-HΦ Hγb e↪ainfo]") as "_".
    { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγwa1 Hγb1 Hγm1 Hγsa1". rewrite Homow1' omo_insert_r_write_op.
      repeat iExists _. iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 esf1✓eVsf1 ewf1✓eVwf1 Hnsf1
        P2 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1". iSplitR; last iSplitL.
      - iNext. iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks1") as (??) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        repeat iExists _. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H as [H|H]; [by left|].
        right. destruct H as (e' & ainfo'' & Hainfo & IN). destruct (decide (e' = e)) as [->|NEQ].
        + rewrite Hsarc1e in Hainfo. inversion Hainfo. subst ainfo''.
          exists e,ainfo'. rewrite lookup_insert. split; [done|]. subst ainfo'. done.
        + exists e',ainfo''. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iApply (append_only_type_condition_update with "Hty1"); try done.
      - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo') in Hsarc1e as H; try done; [|solve_lat].
        eapply (sarc_update_2 _ _ _ ainfo' _ _ _ _ lcks1 lcks1 ulcks1) in Hsarc1e as H0; try done. clear eVEV. des. split_and!; try done.
        rewrite H0. have EQ : Vbs1 ⊔ (Vbw1 ⊔ V1) = Vbs1 ⊔ Vbw1 ⊔ V1 by solve_lat. rewrite EQ. solve_lat. }

    iModIntro. wp_pures. iApply "HΦ". iExists V1. iFrame "⊒V1". iSplit; [|done].
    repeat iExists _. iFrame "HN AInv ⊒M@V0'' ⊒Ms@V0'' ⊒Mw@V0'' e✓eV e↪ainfo Hγb".
    iSplit; [|done]. iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1. solve_lat. }

  (* CAS success, locked the weak counter *)
  iDestruct "Pures" as %(-> & -> & EQgenw1).
  iDestruct "sVw1" as (Vm1) "((%Hmow1' & %Homow1' & %eVwn1EV & %eVwn1SYNC & %LeVw1Vm1 & %NEqVw1Vm1 & %NLeV1Vw1 & %NEqV0''V1 & _) &
    _ & omow↦1 & %LeVm1V1 & _)".
  rewrite last_lookup -omo_write_op_length in LASTewf1.
  replace (Init.Nat.pred (length omow1)) with (length omow1 - 1) in LASTewf1 by lia.
  rewrite EQgenw1 LASTewf1 in Eqgenw1. inversion Eqgenw1. subst ew1.
  iDestruct (OmoEinfo_agree with "ewf1✓eVwf1 ew1✓eVw1") as %<-.
  rewrite eVwf1EV in eVw1EV. inversion eVw1EV. subst zwf1 Vw1.

  (* ty1 = swriter: this location has been already locked, contradiction *)
  destruct ty1; [|by iDestruct "Hty1" as %[? _]].
  iDestruct "Hty1" as "[_ [%EQsz1 %Hqu1]]". subst qu1. iDestruct "Hγu1" as "[Hγu1 Hγu1']".

  iDestruct (view_at_elim with "⊒V1 ⊒Mw1@V1") as "⊒Mw1".
  iDestruct (cas_only_to_swriter_obj _ _ _ _ _ _ _ _ (length Ew1) (wr_event (length omow1)) with "Mw●1 ⊒Mw1 omow↦1") as "(Mw●1 & omow↦1 & SW)".
  { set_solver-. } { by rewrite Homow1' lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
  { rewrite Homow1' omo_append_w_length /=. lia. }

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2 ∪ {[(length Ew1)]}, swriter).
  set sarc1' := <[e := ainfo1]> (delete e sarc1).
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
  iMod (ghost_map_insert e ainfo1 with "Hγsa1") as "[Hγsa1 e↪ainfo1]"; [by apply lookup_delete|].

  iMod ("Hclose" with "[-Hγb AU e↪ainfo1 M⊢Mw' SW P1@V0'' Hγu1]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγb1 Hγm1".
    do 12 iExists _. iExists Vm1. repeat iExists _. iFrame "AllEvents1 AllStrongs1 omos↦1 omow↦1 Hγu1' Hγd1 Hγl1 Hγul1
      esf1✓eVsf1 ewn1✓eVwn1 Hnsf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1". iSplitR; last iSplitR; last iSplitL.
    - rewrite Homow1' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AllWeaks1".
      repeat iExists _. iFrame "ewn1✓eVwn1". iSplit; [by rewrite eVwn1EV|].
      rewrite -omo_write_op_length. destruct (length omow1) eqn:Hlen; [by destruct omow1|].
      rewrite -Hlen in EQgenw1, LASTewf1. rewrite -Hlen. clear Hlen n.
      iExists omow1,ewf1,eVwf1,1%Z. iFrame "Mw◯1 ewf1✓eVwf1". rewrite eVwf1EV. iSplit; [done|]. iRight. iRight. iLeft. done.
    - rewrite Homow1' omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
      + iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks1") as (eVw z) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,z. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. destruct H as [H|H]; [by left|].
        destruct H as (e' & ainfo' & He' & IN). right. destruct (decide (e' = e)) as [->|NEQ].
        * rewrite Hsarc1e in He'. inversion He'. subst ainfo'.
          exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver.
        * exists e',ainfo'. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      + iExists eVwn1,(-1)%Z. iFrame "ewn1✓eVwn1". iPureIntro. rewrite eVwn1EV. split; [done|]. intros. right.
        exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver-.
    - destruct (warc1 !! 0); [done|]. iFrame "P2".
    - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo1) in Hsarc1e as H; try done; [|solve_lat|set_solver].
      eapply (sarc_update_2 _ _ _ ainfo1 _ _ _ _ lcks1 lcks1 ulcks1) in Hsarc1e as H0; try done; [|set_solver-].
      clear eVEV. des. split_and!; try done; [lia|..].
      + exists e, ainfo1. split_and!; [by rewrite -DOMsarc1; eapply elem_of_dom_2|by rewrite lookup_insert|done].
      + rewrite Homow1' omo_append_w_write_op last_snoc. done.
      + rewrite eVwn1EV. simpl. done.
      + rewrite H0. have EQ : Vbs1 ⊔ (Vbw1 ⊔ V1) = Vbs1 ⊔ Vbw1 ⊔ V1 by solve_lat. rewrite EQ. solve_lat.
      + solve_lat.
      + destruct (decide (nsf1 = 0)) as [->|NEQ]; [|done]. solve_lat. }

  iModIntro. wp_pures. wp_bind (!ᵃᶜ _)%E. iApply wp_hist_inv; [done|]. iIntros "#HInv".

  (* Inv access 2 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%&%&%& %sarc2 & %warc2 & %qsa2 & %qwa2 & %alive2 & %E2 & %Es2 & %Ew2 & %omo2 & %omos2 &
    %omow2 & %stlist2 & %mos2 & %mow2 & %Mono2 & >HN' & >M●2 & >Ms●2 & >Mw●2 & >Hγsa2 & >Hγwa2 & >Hγb2 & >Hγm2 & Alive2)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb2") as %<-.

  iDestruct "Alive2" as (Vbs2 Vbw2 ty2 uf2 stf2 esf2 ewf2 eVsf2 eVwf2 nsf2) "(%zwf2 & %Vsf2 & %Vwf2 & %Vp2 & %qsa2a & %qsa2b & %qu2 & %qd2 & %upds2 &
    %dgds2 & %lcks2 & %ulcks2 & >#AllEvents2 & >#AllStrongs2 & >#AllWeaks2 & >omos↦2 & >omow↦2 & >Hγu2 & >Hγd2 & >Hγl2 & >Hγul2 &
    >#AllLocks2 & [>#⊒upds2@Vwf2 >#⊒ulcks2@Vwf2] & >#esf2✓eVsf2 & >#ewf2✓eVwf2 & Hnsf2 & P2 & Hty2 & >#⊒stf2s@Vsf2 & >#⊒stf2w@Vwf2 & >Pures)".
  iDestruct "Pures" as %(Subuf2 & LASTesf2 & LASTewf2 & eVsf2EV & eVwf2EV & Hqsa2 & Hqwa2 & VALsarc2 & VALwarc2 & VALsarcwarc2 & SeenClone2 &
    SeenWeakClone2 & HInitWrite2 & LASTstf2 & DOMsarc2 & DOMwarc2 & EQqsa2 & Alive2 & VALeid2 & LeVbs2Vbw2 & GeVsf2 & GeVwf2 &
    SeenUpgrade2 & SeenDowngrade2 & SeenUnlock2 & LEsarc2 & LEwarc2 & VALstlist2 & LeVsf2 & EQnsf2).
  iDestruct (swriter_token_type_obj_2 with "SW omow↦2") as %->.
  iDestruct (ghost_map_lookup with "Hγsa2 e↪ainfo1") as %Hsarc2e.

  iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2 _].
  apply omo_stlist_length in OMO_GOOD2 as EQlenST2.

  (* Include local observation of Upgrade events by WeakArcs *)
  iDestruct (view_at_mono_2 _ V1 with "⊒upds1@Vwf1") as "⊒upds1@V1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 ⊒upds1@V1") as "⊒upds1".
  iDestruct (OmoEview_union with "⊒M ⊒upds1") as "⊒M1".
  iDestruct (OmoEview_update with "M●2 ⊒M1 ⊒Ms") as (Ms') "(M●2 & #⊒Ms' & M1⊢Ms' & %SubMsMs')".

  wp_apply (append_only_loc_acquire_read with "[$Ms●2 $⊒Ms' $omos↦2 $⊒V1]"); [solve_ndisj|].
  iIntros (es2 gens2 vs2 Vs2 V2 eVs2 eVsn2) "(Pures & Ms●2 & RCOMMIT & #MAXes2 & #es2✓eVs2 & #esn2✓eVsn2 & _ & #⊒V2 & #⊒Ms2@V2 & omos↦2)".
  iDestruct "Pures" as %(Hgens2 & eVs2EV & LeV1Vs2V2 & eVsn2EV & eVsn2SYNC).

  iDestruct (big_sepL_lookup with "AllStrongs2") as (e2 st2 eVs2')
    "(e2↦es2 & e2⊒es2 & e2↪st2 & es2✓eVs2' & MONO✓e2 & %eVs2'EV & Hgens2)"; [exact Hgens2|].
  iDestruct (OmoEinfo_agree with "es2✓eVs2 es2✓eVs2'") as %<-. iClear "es2✓eVs2'".
  rewrite eVs2EV /= in eVs2'EV. subst vs2. destruct (decide (size st2.1.1.1 = 1)) as [Hvs2|Hvs2].
  - (* Read `1` from strong counter. Commit [Unique] event *)
    (* Prove that we have read the last message *)
    destruct (decide (gens2 = (length omos2 - 1))) as [->|NEQ]; last first.
    { have [es2' Hes2'] : is_Some (omo_write_op omos2 !! (S gens2)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgens2. rewrite omo_write_op_length in NEQ. lia. }
      iDestruct (big_sepL_lookup with "AllStrongs2") as (e2' st2' eVs2')
        "(e2'↦es2' & e2'⊒es2' & e2'↪st2' & es2'✓eVs2' & MONO✓e2' & %eVs2'EV & Hgens2')"; [exact Hes2'|].
      iDestruct "Hgens2'" as (omos2' e2'' es2'' eV2' eVs2'' st2'') "(Ms◯2 & e2''↦es2'' & e2'✓eV2' & es2''✓eVs2'' & e2''↪st2'' & _ & Pures)".
      iDestruct "Pures" as %(Hgens2' & eVs2''EV & NZst2'' & CASE).

      iDestruct (OmoAuth_OmoSnapOmo with "Ms●2 Ms◯2") as %PREFIXomos2.
      replace (S gens2 - 1) with gens2 in Hgens2' by lia.
      rewrite -lookup_omo_wr_event in Hgens2'.
      eapply omo_prefix_lookup_Some in Hgens2'; [|exact PREFIXomos2].
      rewrite lookup_omo_wr_event omo_insert_r_write_op Hgens2 in Hgens2'. inversion Hgens2'. subst es2''. clear Hgens2'.
      iDestruct (OmoCW_agree_2 with "e2↦es2 e2''↦es2''") as %[_ <-].
      iDestruct (OmoSnap_agree with "e2↪st2 e2''↪st2''") as %<-.
      rewrite Hvs2 /= in CASE.

      destruct CASE as [CASE|[Hvs2' _]].
      - (* If next message has value 2: contradiction since we must have observed it already *)
        destruct CASE as [_ [(e'' & eV2'EV & e''IN)|CASE]].
        + (* If next message is due to clone event: that clone event must have been performed by me *)
          iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV") as %HeV.
          iDestruct (OmoAuth_OmoEinfo' with "M●2 e✓eV") as %[eidx Heidx].
          iDestruct (OmoAuth_OmoCW_l' with "M●2 e2↦es2") as %[eidx2 Heidx2].
          iDestruct (OmoAuth_OmoSnap with "M●2 e2↪st2") as %Hst2; [done|].

          have eINdom : e ∈ dom sarc2 by apply elem_of_dom_2 in Hsarc2e.
          specialize (strong_arc_persist e eidx eV _ _ _ _ _ OMO_GOOD2 Heidx HeV eVEV eINdom VALsarcwarc2) as Hstlist2.

          iAssert (∃ es, OmoCW γg γes e es ∗ OmoHb γg γes e es ∗ CWMonoValid γm e)%I with "[]" as (es)
            "(#e↦es & #e⊒es & #MONO✓e)"; [by iDestruct (big_sepL_lookup with "AllEvents2") as "Inner"; [exact HeV|]; des; rewrite eVEV|].
          iDestruct (OmoHb_HbIncluded with "e⊒es M1⊢Ms'") as %esIN; [set_solver +eM|].
          iDestruct (big_sepS_elem_of with "MAXes2") as "es≤es2"; [exact esIN|].
          iDestruct (CWMono_acc with "Hγm2 MONO✓e MONO✓e2 e↦es e2↦es2 es≤es2") as "#e≤e2".
          iDestruct (OmoLe_Le with "M●2 e≤e2") as %LE; try done. simpl in LE.
          specialize (Hstlist2 _ _ Hst2 LE).

          apply size_1_elem_of in Hvs2 as [x Hvs2]. fold_leibniz. rewrite Hvs2 elem_of_singleton in Hstlist2. subst x.
          rewrite Hvs2 elem_of_singleton in e''IN. subst e''.
          iDestruct (OmoAuth_OmoEinfo with "M●2 e2'✓eV2'") as %HeV2'.
          specialize (SeenClone2 _ _ _ _ Hsarc2e HeV2' eV2'EV).
          have e2'IN : e2' ∈ M by set_solver +SeenClone2 SubainfoM.

          iDestruct (OmoHb_HbIncluded with "e2'⊒es2' M1⊢Ms'") as %e2'Ms'; [set_solver +e2'IN|].
          iDestruct (big_sepS_elem_of with "MAXes2") as "es2'≤es2"; [exact e2'Ms'|].
          iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (S gens2)) (wr_event gens2) with "Ms●2 es2'≤es2") as %LE';
          try (by rewrite lookup_omo_wr_event omo_insert_r_write_op). simpl in LE'. lia.
        + (* If next message is due to upgrade event: it is observed by performing acquire cas on weak pointer *)
          iDestruct (ghost_var_agree with "Hγu1 Hγu2") as %<-.
          iDestruct (OmoAuth_OmoEinfo with "M●2 e2'✓eV2'") as %HeV2'.
          eapply SeenUpgrade2 in HeV2' as HeV2''. rewrite CASE in HeV2''. destruct HeV2'' as [e2'IN |(e' & ainfo' & He' & e'IN)]; last first.
          { iDestruct "Hty2" as %(-> & SZstf2 & _). destruct nsf2.
            { have EQ' : stf2.1.1.1 = ∅; [unfold_leibniz; apply size_empty_inv; fold_leibniz; lia|].
              rewrite EQ' dom_empty_iff_L in DOMsarc2. subst sarc2. done. }

            iDestruct "Hnsf2" as "(_ & _ & _ & e0↪ainfo & _)".
            iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.

            have EQdom : dom warc2 = {[0]}.
            { apply (f_equal size) in DOMwarc2 as EQsz. rewrite SZstf2 in EQsz.
              apply size_1_elem_of in EQsz as [e'' EQdom]. fold_leibniz.
              apply elem_of_dom_2 in Hwarc2e0. rewrite EQdom in Hwarc2e0.
              have EQ : e'' = 0 by set_solver +Hwarc2e0. subst e''. done. }

            apply elem_of_dom_2 in He' as e'INdom. rewrite EQdom elem_of_singleton in e'INdom. subst e'.
            rewrite Hwarc2e0 in He'. inversion He'. subst ainfo'. simpl in e'IN. done. }

          iDestruct (OmoHb_HbIncluded with "e2'⊒es2' M1⊢Ms'") as %e2'Ms'; [set_solver +e2'IN|].
          iDestruct (big_sepS_elem_of with "MAXes2") as "es2'≤es2"; [exact e2'Ms'|].
          iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (S gens2)) (wr_event gens2) with "Ms●2 es2'≤es2") as %LE;
          try (by rewrite lookup_omo_wr_event omo_insert_r_write_op). simpl in LE. lia.
      - (* If next message has value 0: contradiction since current strong arc is still alive *)
        destruct (decide (S gens2 = (length omos2 - 1))) as [EQ|NEQ'].
        + rewrite last_lookup -omo_write_op_length in LASTesf2.
          replace (Init.Nat.pred (length omos2)) with (length omos2 - 1) in LASTesf2 by lia.
          rewrite EQ LASTesf2 in Hes2'. inversion Hes2'. subst es2'.
          iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es2'✓eVs2'") as %<-.
          rewrite eVsf2EV Hvs2' /= in eVs2'EV. inversion eVs2'EV. subst nsf2.

          have EQ' : stf2.1.1.1 = ∅ by unfold_leibniz; apply size_empty_inv; fold_leibniz; lia.
          rewrite EQ' dom_empty_iff_L in DOMsarc2. subst sarc2. done.
        + have [es2'' Hes2''] : is_Some (omo_write_op omos2 !! (S (S gens2))).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hes2'. rewrite omo_write_op_length in NEQ'. lia. }
          iClear "e2''↦es2'' e2''↪st2''".
          iDestruct (big_sepL_lookup with "AllStrongs2") as (e2'' st2'' eVs2''')
            "(e2''↦es2'' & e2''⊒es2'' & e2''↪st2'' & es2''✓eVs2''' & MONO✓e2'' & %eVs2'''EV & Hgens2'')"; [exact Hes2''|].
          iDestruct "Hgens2''" as (omos2'' e2''' es2''' eV2'' eVs2'''' st2''')
            "(Ms◯2' & e2'''↦es2''' & e2''✓eV2'' & es2'''✓eVs2'''' & e2'''↪st2''' & _ & Pures)".
          iDestruct "Pures" as %(Hgens2'' & eVs2''''EV & NZst2''' & CASE).

          iDestruct (OmoAuth_OmoSnapOmo with "Ms●2 Ms◯2'") as %PREFIXomos2'.
          replace (S (S gens2) - 1) with (S gens2) in Hgens2'' by lia.
          rewrite -lookup_omo_wr_event in Hgens2''.
          eapply omo_prefix_lookup_Some in Hgens2''; [|exact PREFIXomos2'].
          rewrite lookup_omo_wr_event omo_insert_r_write_op Hes2' in Hgens2''. inversion Hgens2''. subst es2'''. clear Hgens2''.
          iDestruct (OmoCW_agree_2 with "e2'↦es2' e2'''↦es2'''") as %[_ <-].
          iDestruct (OmoSnap_agree with "e2'↪st2' e2'''↪st2'''") as %<-.
          rewrite Hvs2' in NZst2'''. done. }

    (* Now, we can collect all fractions into 1 *)
    rewrite last_lookup -omo_write_op_length in LASTesf2.
    replace (Init.Nat.pred (length omos2)) with (length omos2 - 1) in LASTesf2 by lia.
    rewrite LASTesf2 in Hgens2. inversion Hgens2. subst es2. clear Hgens2.
    iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es2✓eVs2") as %<-.
    rewrite eVsf2EV in eVs2EV. inversion eVs2EV. subst Vs2. rewrite Hvs2 in H0. subst nsf2.
    have SZstf2 : size stf2.1.1.1 = 1 by lia. clear H0. rewrite SZstf2.

    apply size_1_elem_of in SZstf2 as [x EQstf2]. fold_leibniz.
    apply elem_of_dom_2 in Hsarc2e as eINdom. rewrite DOMsarc2 EQstf2 in eINdom. apply elem_of_singleton in eINdom. subst x.
    rewrite EQstf2 in DOMsarc2. apply dom_singleton_inv_L in DOMsarc2 as [x EQsarc2].
    rewrite EQsarc2 lookup_singleton in Hsarc2e. inversion Hsarc2e. subst x sarc2. clear Hsarc2e.
    rewrite map_fold_singleton_frac_sum /frac_sum /= in Hqsa2.

    iDestruct "Hty2" as %(-> & SZstf2 & _ & ->).
    apply size_1_elem_of in SZstf2 as [x EQstf2']. fold_leibniz.
    iDestruct "Hnsf2" as "(P1@Vp2 & [P1@Vsf2 _] & _ & e0↪ainfo & Hγb' & _ & %Hqd2)". subst qd2.
    iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
    apply elem_of_dom_2 in Hwarc2e0 as e0INdom. rewrite DOMwarc2 EQstf2' elem_of_singleton in e0INdom. subst x.
    rewrite EQstf2' in DOMwarc2. apply dom_singleton_inv_L in DOMwarc2 as [x EQwarc2].
    rewrite EQwarc2 lookup_singleton in Hwarc2e0. inversion Hwarc2e0. subst x warc2. clear Hwarc2e0.
    rewrite map_fold_singleton_frac_sum /frac_sum /= in Hqwa2.

    iCombine "Hγb Hγb' Hγb2" as "Hγb".
    have EQfrac : (ainfo.1.1.1.1/2 + (1/2/2 + (qsa2/2 + qwa2/2)) = 1)%Qp.
    { replace (ainfo.1.1.1.1/2 + (1/2/2 + (qsa2/2 + qwa2/2)))%Qp with ((ainfo.1.1.1.1 + qsa2)/2 + (1/2 + qwa2)/2)%Qp; last first.
      { rewrite !Qp.div_add_distr (Qp.add_assoc _ (1/2/2)%Qp) -(Qp.add_assoc _ (qsa2/2)%Qp (1/2/2)%Qp).
        by rewrite (Qp.add_comm (qsa2/2)%Qp (1/2/2)%Qp) (Qp.add_assoc _ (1/2/2)%Qp) -(Qp.add_assoc _ (qsa2/2)%Qp) -(Qp.add_assoc _ (1/2/2)%Qp). }
      rewrite Hqsa2 Hqwa2 Qp.half_half. done. }
    rewrite EQfrac. iMod (ghost_var_update false with "Hγb") as "Hγb". (* Signals deallocation of Arc *)
    rewrite -{19}EQfrac. iDestruct "Hγb" as "[Hγb [Hγb' Hγb'']]".

    iDestruct (view_at_mono_2 _ V2 with "P1@Vp2") as "P1@V2".
    { have COND1 : ({[e := ainfo1]} : gmap event_id ainfo_type) !! e = Some ainfo1 by rewrite lookup_singleton.
      apply LEsarc2 in COND1. subst ainfo1. simpl in *. have LE1 : ainfo.1.1.1.2 ⊑ V0'' by solve_lat. solve_lat. }
    iDestruct (view_at_mono_2 _ V2 with "P1@Vsf2") as "P1@V2'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V2 with "P1@V0''") as "P1@V2''"; [solve_lat|].
    iCombine "P1@V2 P1@V2' P1@V2''" as "P1@V2". rewrite Qp.add_assoc -EQqsa2 (Qp.add_comm qsa2) Hqsa2.

    (* Commit a [Unique] event *)
    have LeV0V2 : V0 ⊑ V2 by clear -LeV0'V0'' LeV0''V1 LeV1Vs2V2; solve_lat.
    set opId := length E2.
    (* FIXME: `set M2 : eView := {[opId]} ∪ (M ∪ stf2.1.2 ∪ stf2.2.2).` causes failure in applying OmoAuth_insert_ro_gen. *)
    have [Mop HMop] : ∃ (Mop : eView), Mop = {[opId]} by eexists.
    set M2 : eView := Mop ∪ (M ∪ stf2.1.2 ∪ stf2.2.2).
    set eVop := mkOmoEvent (Unique e) V2 M2.

    iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [clear -LeV0''V1 LeV1Vs2V2; solve_lat|].
    iDestruct (view_at_mono_2 _ V2 with "⊒stf2s@Vsf2") as "⊒stf2s@V2"; [clear -LeV1Vs2V2; solve_lat|].
    iDestruct (OmoAuth_swriter_token_agree_obj_2 with "Mw●2 omow↦2 SW") as %EQomow1'2.
    rewrite last_lookup -omo_write_op_length in LASTewf2.
    replace (Init.Nat.pred (length omow2)) with (length omow2 - 1) in LASTewf2 by lia.
    rewrite omo_write_op_length -EQomow1'2 Homow1' omo_append_w_write_op app_length /= Nat.add_sub lookup_app_1_eq in LASTewf2.
    inversion LASTewf2. subst ewf2. clear LASTewf2.
    iDestruct (OmoEinfo_agree with "ewn1✓eVwn1 ewf2✓eVwf2") as %<-.
    rewrite eVwn1EV in eVwf2EV. inversion eVwf2EV. subst Vwf2. clear eVwf2EV.
    iDestruct (view_at_mono_2 _ V2 with "⊒stf2w@Vwf2") as "⊒stf2w@V2"; [clear -LeVm1V1 LeV1Vs2V2; solve_lat|].
    iDestruct (OmoEview_union_obj with "⊒M@V2 ⊒stf2s@V2") as "⊒M'@V2".
    iDestruct (OmoEview_union_obj with "⊒M'@V2 ⊒stf2w@V2") as "⊒M2@V2".

    iMod "AU" as (????) "[>M●2' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
    iDestruct (OmoAuth_OmoEview_obj with "M●2 ⊒M2@V2") as %VALM2.
    iDestruct (OmoAuth_omo_nonempty with "M●2") as %Nomo2.
    have NZomo2 : length omo2 ≠ 0 by destruct omo2; try done; lia.

    iMod (OmoAuth_insert_ro_gen _ _ _ _ _ _ _ _ _ _ (length omo2 - 1) with "M●2 ⊒M2@V2 RCOMMIT []") as
      "(M●2 & #⊒M2'@V2 & #opId↦esn2 & #opId↪stf2 & #opId✓eVop & RCOMMIT)".
    { rewrite EQlenST2. replace (length stlist2 - 1) with (Init.Nat.pred (length stlist2)) by lia. rewrite -last_lookup.
      have ? : step opId eVop stf2 stf2.
      { apply (arc_step_Unique _ _ e); try done.
        - subst eVop M2. simpl. rewrite HMop. set_solver-.
        - subst eVop. simpl. clear -GeVsf2 GeVwf2 LeVm1V1 LeV1Vs2V2. solve_lat. }
      iPureIntro. split_and!; try done.
      - unfold OmoUBgen. intros. replace (Init.Nat.pred (length stlist2)) with (length stlist2 - 1) by lia.
        apply VALM2 in H. eapply lookup_omo_surjective in H as [eidx Heidx]; [|done].
        exists eidx. split; [done|]. apply lookup_omo_lt_Some in Heidx. lia.
      - subst eVop M2 Mop. simpl. set_solver. }

    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es2) ({[length Es2]} ∪ Ms') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒esn2]".
    { set_solver-. } { iFrame "#". }
    iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".

    iMod ("Commit" $! true V2 with "[$⊒V2 $M●2' $⊒M2'@V2 $P1@V2 $RCOMMIT]") as "HΦ".
    { iPureIntro. split_and!; try done; [set_solver-|]. by subst eVop M2 Mop. }

    (* Obtain na points-to from append_only_loc *)
    rewrite !map_fold_singleton_view_join_total /view_join_total /= in LeVbs2Vbw2.
    have LE1 : ainfo.1.1.1.2 ⊑ V2 by clear -LeV0'V0'' LeV0''V1 LeV1Vs2V2; solve_lat.
    have LE2: V1 ⊑ V2 by clear -LeV1Vs2V2; solve_lat.
    have LE3 : Vp2 ⊑ V2.
    { have LE : Vp2 ⊑ ainfo1.1.1.1.2 by apply (LEsarc2 e ainfo1); rewrite lookup_singleton. solve_lat. }
    have [LE4 LE5] : Vsf2 ⊑ V2 ∧ Vm1 ⊑ V2 by clear -GeVsf2 GeVwf2 LeVm1V1 LeV1Vs2V2 LeVm1V1; solve_lat.
    have LE6 : Vbs2 ⊔ Vbw2 ⊑ V2 by clear -LE1 LE2 LE3 LE4 LE5 LeVbs2Vbw2; solve_lat.
    have [LE7 LE8] : Vbs2 ⊑ V2 ∧ Vbw2 ⊑ V2 by clear -LE6; solve_lat.
    iDestruct (view_at_mono_2 _ V2 with "omow↦2") as "omow↦2"; [done|].
    iDestruct (view_at_mono_2 _ V2 with "omos↦2") as "omos↦2"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V2 omow↦2") as "omow↦2".
    iDestruct (view_at_elim with "⊒V2 omos↦2") as "omos↦2".
    iMod (append_only_loc_to_na with "HInv Ms●2 omos↦2") as (vs esf eVsf)
      "(l↦ & [Ms●2 _] & #esf✓eVsf & [%LASTesf %eVsfEV])"; [solve_ndisj|].
    iMod (append_only_loc_to_na with "HInv Mw●2 omow↦2") as (vw ewf eVwf)
      "(l↦1 & [Mw●2 _] & #ewf✓eVwf & [%LASTewf %eVwfEV])"; [solve_ndisj|].

    rewrite omo_insert_r_write_op last_lookup -omo_write_op_length in LASTesf.
    replace (Init.Nat.pred (length omos2)) with (length omos2 - 1) in LASTesf by lia.
    rewrite LASTesf2 in LASTesf. inversion LASTesf. subst esf.
    iDestruct (OmoEinfo_agree with "esf2✓eVsf2 esf✓eVsf") as %<-.
    rewrite eVsf2EV /= in eVsfEV. subst vs. rewrite EQstf2 size_singleton.

    rewrite -EQomow1'2 Homow1' omo_append_w_write_op last_snoc in LASTewf. inversion LASTewf. subst ewf.
    iDestruct (OmoEinfo_agree with "ewn1✓eVwn1 ewf✓eVwf") as %<-.
    rewrite eVwn1EV /= in eVwfEV. subst vw.

    iMod ("Hclose" with "[M●2 Ms●2 Mw●2 Hγb'' Hγsa2 Hγwa2 Hγm2]") as "_"; [repeat iExists _; iFrame "HN M●2 Ms●2 Mw●2 Hγb'' Hγsa2 Hγwa2 Hγm2"|].

    iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write. iApply ("HΦ" with "[$l↦ $l↦1]").
  - (* Read non-`1` value from strong counter. Commit nothing *)
    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, swriter).
    set sarc2' := <[e := ainfo2]> (delete e sarc2).
    iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
    iMod (ghost_map_insert e ainfo2 with "Hγsa2") as "[Hγsa2 e↪ainfo2]"; [by apply lookup_delete|].

    iAssert (⌜ ¬is_unique_must_success E2 stlist2 M e ⌝)%I with "[-]" as %FAIL.
    { unfold not, is_unique_must_success. iIntros (H). destruct H as (stf & LASTstf & H1 & H2 & INCL).

      (* Next strong counter message must exist in this case *)
      destruct (decide (gens2 = length omos2 - 1)) as [->|NEQ].
      { rewrite last_lookup -omo_write_op_length in LASTesf2.
        replace (Init.Nat.pred (length omos2)) with (length omos2 - 1) in LASTesf2 by lia.
        rewrite LASTesf2 in Hgens2. inversion Hgens2. subst es2.
        iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es2✓eVs2") as %<-.
        rewrite eVsf2EV in eVs2EV. inversion eVs2EV. subst nsf2 Vs2.
        rewrite LASTstf2 in LASTstf. inversion LASTstf. subst stf.
        have EQsz : size stf2.1.1.1 = size st2.1.1.1 by lia.
        rewrite -EQsz H1 size_singleton in Hvs2. done. }

      have [es2' Hes2'] : is_Some (omo_write_op omos2 !! (gens2 + 1)%nat).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgens2. rewrite omo_write_op_length in NEQ. lia. }
      iDestruct (big_sepL_lookup with "AllStrongs2") as (e2' st2' eVs2')
        "(e2'↦es2' & e2'⊒es2' & _ & es2'✓eVs2' & MONO✓e2' & _)"; [exact Hes2'|].
      iDestruct (OmoAuth_OmoCW_l with "M●2 e2'↦es2'") as %He2'. apply INCL in He2'.
      iDestruct (OmoHb_HbIncluded with "e2'⊒es2' M1⊢Ms'") as %es2'Ms'; [set_solver +He2'|].
      iDestruct (big_sepS_elem_of with "MAXes2") as "es2'≤es2"; [exact es2'Ms'|].
      iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (gens2 + 1)) (wr_event gens2) with "Ms●2 es2'≤es2") as %LE;
      try (by rewrite lookup_omo_wr_event omo_insert_r_write_op). simpl in LE. lia. }

    have LeV0V2 : V0 ⊑ V2 by clear -LeV0'V0'' LeV0''V1 LeV1Vs2V2; solve_lat.
    iMod "AU" as (????) "[>M●2' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-).
    have LeV0''V2 : V0'' ⊑ V2 by clear -LeV0''V1 LeV1Vs2V2; solve_lat.
    iMod ("Commit" $! false V2 _ _ M with "[$M●2' $⊒V2 $⊒M@V0'' $P1@V0'']") as "HΦ"; [done|].

    iMod ("Hclose" with "[-Hγb M⊢Mw' SW e↪ainfo2 HΦ Hγu1]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2". rewrite omo_insert_r_write_op.
      iNext. repeat iExists _. iFrame "AllEvents2 AllStrongs2 AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 P2
        ⊒stf2s@Vsf2 ⊒stf2w@Vwf2 ⊒upds2@Vwf2 ⊒ulcks2@Vwf2 esf2✓eVsf2 ewf2✓eVwf2". iSplitR.
      - iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks2") as (eVw z) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,z. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. destruct H as [H|H]; [by left|].
        right. destruct H as (e' & ainfo' & He' & e'IN). destruct (decide (e' = e)) as [->|NEQ].
        + exists e,ainfo2. rewrite lookup_insert. split; [done|].
          rewrite Hsarc2e in He'. inversion He'. subst ainfo'. done.
        + exists e',ainfo'. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iDestruct "Hty2" as %(EQzwf & EQsz & SWCOND & ->). iPureIntro.
        eapply (sarc_update_1 _ _ _ ainfo2) in Hsarc2e as H; try done; [|solve_lat].
        eapply (sarc_update_2 _ _ _ ainfo2 _ _ _ _ lcks2 lcks2 ulcks2) in Hsarc2e as H0; try done. clear eVEV. des. split_and!; try done.
        + exists e,ainfo2. split_and!; [|by rewrite lookup_insert|done].
          apply elem_of_dom_2 in Hsarc2e. rewrite DOMsarc2 in Hsarc2e. done.
        + rewrite H0. replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
          replace ((((map_fold view_join_total Vp2 sarc2 ⊔ V2) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2) with
            ((((map_fold view_join_total Vp2 sarc2 ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2) ⊔ V2) by solve_lat. solve_lat. }

    iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (_ <-ʳᵉˡ _)%E.

    (* Inv access 3 *)
    iInv "AInv" as "H" "Hclose".
    iDestruct "H" as (?? γs3 ???????) "(%&%&%& %sarc3 & %warc3 & %qsa3 & %qwa3 & %alive3 & %E3 & %Es3 & %Ew3 & %omo3 & %omos3 &
      %omow3 & %stlist3 & %mos3 & %mow3 & %Mono3 & >HN' & >M●3 & >Ms●3 & >Mw●3 & >Hγsa3 & >Hγwa3 & >Hγb3 & >Hγm3 & Alive3)".
    gname_agree with "HN HN'". iClear "HN'".
    iDestruct (ghost_var_agree with "Hγb Hγb3") as %<-.

    iDestruct "Alive3" as (Vbs3 Vbw3 ty3 uf3 stf3 esf3 ewf3 eVsf3 eVwf3 nsf3) "(%zwf3 & %Vsf3 & %Vwf3 & %Vp3 & %qsa3a & %qsa3b & %qu3 & %qd3 & %upds3 &
      %dgds3 & %lcks3 & %ulcks3 & >#AllEvents3 & >#AllStrongs3 & >#AllWeaks3 & >omos↦3 & >omow↦3 & >Hγu3 & >Hγd3 & >Hγl3 & >Hγul3 &
      >#AllLocks3 & [>#⊒upds3@Vwf3 >#⊒ulcks3@Vwf3] & >#esf3✓eVsf3 & >#ewf3✓eVwf3 & Hnsf3 & P2 & Hty3 & >#⊒stf3s@Vsf3 & >#⊒stf3w@Vwf3 & >Pures)".
    iDestruct "Pures" as %(Subuf3 & LASTesf3 & LASTewf3 & eVsf3EV & eVwf3EV & Hqsa3 & Hqwa3 & VALsarc3 & VALwarc3 & VALsarcwarc3 & SeenClone3 &
      SeenWeakClone3 & HInitWrite3 & LASTstf3 & DOMsarc3 & DOMwarc3 & EQqsa3 & Alive3 & VALeid3 & LeVbs3Vbw3 & GeVsf3 & GeVwf3 &
      SeenUpgrade3 & SeenDowngrade3 & SeenUnlock3 & LEsarc3 & LEwarc3 & VALstlist3 & LeVsf3 & EQnsf3).
    iDestruct (swriter_token_type_obj_2 with "SW omow↦3") as %->.
    iDestruct (OmoAuth_swriter_token_agree_obj_2 with "Mw●3 omow↦3 SW") as %EQomow1'3.
    iDestruct (ghost_map_lookup with "Hγsa3 e↪ainfo2") as %Hsarc3e.
    iDestruct (OmoSnapOmo_get with "Mw●3") as "#Mw◯3".
    iDestruct (OmoAuth_omo_nonempty with "Mw●3") as %Nomow3.

    wp_apply (append_only_loc_release_write _ _ _ _ _ _ _ _ _ _ _ _ _ emp with "[$Mw●3 $⊒Mw1 $SW $omow↦3 $⊒V2]"); [solve_ndisj|done|].
    iIntros (V3 eVwn3 ew3 eVw3) "(Pures & #⊒V3 & Mw●3 & _ & #ew3✓eVw3 & #ewn3✓eVwn3 & (SW@V3 & #⊒Mw3@V3 & _) & omow↦3)".
    iDestruct "Pures" as %(LASTew3 & LeV2V3 & NEqV2V3 & eVwn3EV & eVwn3SYNC).
    iDestruct "Hty3" as %(-> & SZstf3 & _ & ->).

    rewrite LASTewf3 in LASTew3. inversion LASTew3. subst ew3.
    iDestruct (OmoEinfo_agree with "ewf3✓eVwf3 ew3✓eVw3") as %<-. rewrite eVwf3EV /=.
    rewrite -EQomow1'3 Homow1' omo_append_w_write_op last_snoc in LASTewf3. inversion LASTewf3. subst ewf3.
    iDestruct (OmoEinfo_agree with "ewn1✓eVwn1 ew3✓eVw3") as %<-. rewrite eVwn1EV in eVwf3EV.
    inversion eVwf3EV. subst Vwf3.
    iDestruct (swriter_to_cas_only_obj_1 with "omow↦3 SW@V3") as "omow↦3".

    set ainfo3 := (ainfo2.1.1.1.1, ainfo2.1.1.1.2 ⊔ V2, ainfo2.1.1.2, ainfo2.1.2 ∪ {[length Ew3]}, cas_only).
    set sarc3' := <[e := ainfo3]> (delete e sarc3).
    iMod (ghost_map_delete with "Hγsa3 e↪ainfo2") as "Hγsa3".
    iMod (ghost_map_insert e ainfo3 with "Hγsa3") as "[Hγsa3 e↪ainfo3]"; [by apply lookup_delete|].

    (* Update ulcks3 *)
    set ulcks3' := ulcks3 ∪ {[length Ew3]}.
    apply size_1_elem_of in SZstf3 as [x Hstf3]. fold_leibniz.
    rewrite Hstf3 in DOMwarc3. apply dom_singleton_inv_L in DOMwarc3 as [x' Hwarc3].
    destruct nsf3.
    { symmetry in EQnsf3. apply size_empty_inv in EQnsf3. fold_leibniz. rewrite EQnsf3 dom_empty_iff_L in DOMsarc3. by rewrite DOMsarc3 in Hsarc3e. }
    iDestruct "Hnsf3" as "(P1@Vp3 & (P1@Vsf3 & #⊒dgds3@Vsf3 & #⊒lcks3@Vsf3) & #He0 & e0↪ainfo & Hγb' & Hγul & ->)".
    iDestruct (ghost_map_lookup with "Hγwa3 e0↪ainfo") as %Hwarc3e0.
    rewrite Hwarc3 lookup_singleton_Some in Hwarc3e0. destruct Hwarc3e0 as [-> ->].
    rewrite Hwarc3 map_fold_singleton_frac_sum /frac_sum /= Qp.add_comm in Hqwa3.
    iCombine "Hγul3 Hγul" as "Hγul3". rewrite Hqwa3.
    iMod (ghost_var_update ulcks3' with "Hγul3") as "Hγul3".
    rewrite -{14}Hqwa3. iDestruct "Hγul3" as "[Hγul3 Hγul]".

    iDestruct (ghost_var_agree with "Hγu1 Hγu3") as %<-. iCombine "Hγu1 Hγu3" as "Hγu3".
    have LeVwf3V3 : Vm1 ⊑ V3 by clear -LeVm1V1 LeV1Vs2V2 LeV2V3; solve_lat.
    iMod ("Hclose" with "[-HΦ Hγb e↪ainfo3]") as "_".
    { repeat iExists _. iFrame "HN M●3 Ms●3 Mw●3 Hγsa3 Hγwa3 Hγb3 Hγm3".
      iNext. do 9 iExists _. iExists (S nsf3),_,Vsf3,V3. repeat iExists _.
      iDestruct (view_at_mono_2 _ V3 with "⊒ulcks3@Vwf3") as "⊒ulcks3@V3"; [solve_lat|].
      iDestruct (OmoEview_union_obj with "⊒ulcks3@V3 ⊒Mw3@V3") as "⊒ulcks3Mw3@V3".
      iDestruct (OmoEview_mono_obj _ _ ulcks3' with "⊒ulcks3Mw3@V3") as "⊒ulcks3'@V3"; [set_solver-|set_solver-|].
      iFrame "AllEvents3 AllStrongs3 omos↦3 omow↦3 Hγu3 Hγd3 Hγl3 Hγul3 esf3✓eVsf3 ewn3✓eVwn3".
      iFrame "P1@Vp3 P1@Vsf3 e0↪ainfo Hγb' ⊒upds3@Vwf3 Hγul ⊒dgds3@Vsf3 ⊒lcks3@Vsf3 ⊒stf3s@Vsf3 ⊒stf3w@Vwf3 ⊒ulcks3'@V3 He0".
      rewrite omo_append_w_write_op. iSplitR; last iSplitR; last iSplitR; last iSplitL; last iSplit.
      - iApply big_sepL_snoc. iSplit.
        + iApply big_sepL_forall. iIntros "%i %ew %Hew".
          iDestruct (big_sepL_lookup with "AllWeaks3") as (eVw zw) "(ew✓eVw & HeVw & Hi)"; [exact Hew|].
          iExists eVw,zw. iFrame "ew✓eVw HeVw". destruct i; [done|].
          iDestruct "Hi" as (omow ew' eVw' zw') "(Mw◯ & ew'✓eVw' & H1 & CASE)".
          iExists omow,ew',eVw',zw'. iFrame "Mw◯ ew'✓eVw' H1".
          iDestruct "CASE" as "[CASE|[CASE|[CASE|(-> & -> & %ewIN)]]]"; [by iLeft|by iRight;iLeft|by iRight;iRight;iLeft|].
          iRight. iRight. iRight. iPureIntro. split_and!; try done. set_solver +ewIN.
        + iExists eVwn3,1%Z. iFrame "ewn3✓eVwn3". rewrite eVwn3EV. iSplit; [done|].
          rewrite -omo_write_op_length. destruct (length omow3) eqn:Hlen; [by destruct omow3|]. rewrite -Hlen. clear Hlen n.
          iExists omow3,(length Ew1),eVwn1,(-1)%Z. iFrame "Mw◯3 ewn1✓eVwn1". iSplit.
          * by rewrite omo_write_op_length -EQomow1'3 Homow1' omo_append_w_write_op app_length /= Nat.add_sub lookup_app_1_eq eVwn1EV.
          * iRight. iRight. iRight. iPureIntro. split_and!; try done. set_solver-.
      - iApply big_sepL_snoc. iSplit.
        + iApply big_sepL_forall. iIntros "%i %ew %Hew".
          iDestruct (big_sepL_lookup with "AllLocks3") as (eVw z) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
          iExists eVw,z. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. destruct H as [H|H]; [by left|].
          right. destruct H as (e' & ainfo' & He' & e'IN). destruct (decide (e' = e)) as [->|NEQ].
          * rewrite Hsarc3e in He'. inversion He'. subst ainfo'. exists e,ainfo3. rewrite lookup_insert.
            split; [done|]. subst ainfo3. clear -e'IN. set_solver.
          * exists e',ainfo'. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
        + iExists eVwn3,1%Z. iFrame "ewn3✓eVwn3". rewrite eVwn3EV. done.
      - done.
      - destruct (warc3 !! 0); [done|]. iFrame "P2".
      - iSplit; [|done]. iRight. iLeft. iExists e,ainfo3. iPureIntro. rewrite lookup_insert. split; [done|]. set_solver-.
      - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo3) in Hsarc3e as H; try done; [|solve_lat|set_solver-].
        eapply (sarc_update_2 _ _ _ ainfo3 _ _ _ _ lcks3 lcks3 ulcks3) in Hsarc3e as H0; try done; [|set_solver-].
        clear eVEV. des. split_and!; try done; [clear -Subuf3; set_solver|by rewrite last_snoc|..].
        + by rewrite eVwn3EV Hstf3 size_singleton.
        + by rewrite Hwarc3 map_fold_singleton_frac_sum /frac_sum /= Qp.add_comm.
        + by rewrite Hwarc3 dom_singleton_L.
        + rewrite H0. replace (Vbs3 ⊔ (Vbw3 ⊔ V3)) with ((Vbs3 ⊔ Vbw3) ⊔ V3) by solve_lat. clear -LeVbs3Vbw3 LeVm1V1 LeV1Vs2V2 LeV2V3. solve_lat.
        + solve_lat.
        + unfold SeenUnlock. intros. destruct (decide (e0 = length Ew3)) as [->|NEQ].
          * right. exists e,ainfo3. rewrite lookup_insert. split; [done|]. set_solver-.
          * apply H2. set_solver +H8 NEQ. }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia]. iApply "HΦ".
    iExists V3. iFrame "⊒V3". iSplit; [|done]. repeat iExists _. replace ainfo.1.1.1.1 with ainfo3.1.1.1.1; [|done].
    iFrame "HN AInv ⊒M@V0'' ⊒Ms@V0'' ⊒Mw3@V3 e✓eV e↪ainfo3 Hγb". iSplit.
    + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1Vs2V2 LeV2V3. solve_lat.
    + iPureIntro. split_and!; try done. clear -SubainfoMw SubMwMw'. set_solver.
Qed.


End Arc.
