From iris.algebra Require Import auth.
From iris.bi Require Import monpred embedding.
From iris.proofmode Require Import proofmode monpred modality_instances.

From gpfsl.base_logic Require Import vprop history.
From gpfsl.base_logic Require Import frame_instances.

Require Import iris.prelude.options.

Local Existing Instances
  histGpreS_na_view hist_inG
  .

Section SC.
  Context `{histGS Σ}.
  Local Notation vProp := (vProp Σ).
  Implicit Types (P Q : vProp).

  Definition sc_mod_def P : vProp :=
    ∃ 𝓢, ⎡ sc_view 𝓢 ⎤ ∗ @{𝓢} P.
  Definition sc_mod_aux : seal (@sc_mod_def). Proof. by eexists. Qed.
  Definition sc_mod := sc_mod_aux.(unseal).
  Definition sc_mod_unseal : @sc_mod = @sc_mod_def := sc_mod_aux.(seal_eq).
End SC.

Global Instance: Params (@sc_mod) 2 := {}.

Notation "<sc> P" := (sc_mod P%I)
  (at level 20, right associativity, format "<sc>  P"): bi_scope.

Local Ltac unseal :=
  rewrite ?sc_mod_unseal /sc_mod_def ?sc_view_eq /sc_view_def.

Section SCProp.
  (* NOTE: `histGS` should be sufficient, but `sc_view_persistent` supuriously requires `noprolG`. *)
  Context `{!noprolG Σ}.
  Local Notation vProp := (vProp Σ).
  Local Notation iProp := (iProp Σ).
  Implicit Types (P Q: vProp).

  Lemma sc_objectively_intro P :
    <obj> P ==∗ <sc> P.
  Proof.
    unseal. iIntros "obj".
    iExists ∅. rewrite -view_at_objectively. iFrame "obj".
    rewrite (_: (◯ to_latT ∅) = ε) //.
    rewrite -embed_bupd. by iApply own_unit.
  Qed.

  Lemma sc_True_intro : ⊢|==> <sc> True.
  Proof. iApply sc_objectively_intro. by iIntros "!>". Qed.

  Lemma sc_sep_objectively P Q :
    <sc> P ∗ <obj> Q ⊢ <sc> (P ∗ Q).
  Proof.
    unseal. iIntros "[sc obj]".
    iDestruct "sc" as (𝓥) "[own P]".
    iExists 𝓥. iFrame "own P". by rewrite -view_at_objectively.
  Qed.

  Lemma sc_mono_objectively P Q :
    <sc> P ∗ <obj> (P -∗ Q) ⊢ <sc> Q.
  Proof.
    unseal. iIntros "[sc obj]".
    iDestruct "sc" as (𝓥) "[own P]".
    iExists 𝓥. iFrame "own". by iApply (view_at_objectively with "obj").
  Qed.

  Lemma sc_mono P Q :
    (P ⊢ Q) → <sc> P ⊢ <sc> Q.
  Proof.
    iIntros (PQ). unseal. iDestruct 1 as (𝓥) "[own P]".
    iExists 𝓥. iFrame "own". by rewrite PQ.
  Qed.

  Lemma sc_pure_elim φ :
    (<sc> ⌜ φ ⌝) ⊢ ⌜ φ ⌝.
  Proof.
    unseal. iDestruct (1) as (?) "[_ ?]". by rewrite view_at_pure.
  Qed.

  Lemma sc_and_elim P Q :
    <sc> (P ∧ Q) ⊢ <sc> P ∧ <sc> Q.
  Proof.
    unseal. iDestruct 1 as (𝓥) "[#own PQ]".
    iSplit; iExists 𝓥; iFrame "#"; by [rewrite bi.and_elim_l|rewrite bi.and_elim_r].
  Qed.

  (* doesn't hold? *)
  (* Lemma sc_and_intro P Q : *)
  (*    <sc> P ∧ <sc> Q ⊢ <sc> (P ∧ Q). *)

  Lemma sc_or_elim P Q :
    <sc> (P ∨ Q) ⊢ <sc> P ∨ <sc> Q.
  Proof.
    unseal. iDestruct 1 as (𝓥) "[#own [P|Q]]";
      [iLeft|iRight]; iExists 𝓥; by iFrame "#".
  Qed.

  Lemma sc_or_intro P Q :
    <sc> P ∨ <sc> Q ⊢ <sc> (P ∨ Q).
  Proof.
    unseal. iIntros "[P|Q]".
    - iDestruct "P" as (𝓥) "[own P]". iExists _. by iFrame.
    - iDestruct "Q" as (𝓥) "[own Q]". iExists _. by iFrame.
  Qed.

  Lemma sc_or P Q :
    <sc> P ∨ <sc> Q ⊣⊢ <sc> (P ∨ Q).
  Proof. iSplit; [by iApply sc_or_intro|by iApply sc_or_elim]. Qed.

  Lemma sc_exist {A: Type} (Ψ: A → vProp) :
    (<sc> ∃ x, Ψ x) ⊣⊢ ∃ x, <sc> Ψ x.
  Proof.
    unseal. setoid_rewrite view_at_exist. setoid_rewrite bi.sep_exist_l.
    by rewrite bi.exist_exist.
  Qed.

  Lemma sc_forall_elim {A: Type} (Ψ: A → vProp) :
    (<sc> ∀ x, Ψ x) ⊢ ∀ x, <sc> Ψ x.
  Proof.
    unseal. setoid_rewrite view_at_forall. setoid_rewrite bi.sep_forall_l.
    by rewrite bi.exist_forall.
  Qed.

  Lemma sc_sep_elim P Q :
    <sc> (P ∗ Q) ⊢ <sc> P ∗ <sc> Q.
  Proof.
    unseal. iDestruct 1 as (𝓥) "[#own [P Q]]". iSplitL "P"; iExists 𝓥; by iFrame "#".
  Qed.

  Lemma sc_sep_intro P Q :
     <sc> P ∗ <sc> Q ⊢ <sc> (P ∗ Q).
  Proof.
    unseal. iIntros "[P Q]".
    iDestruct "P" as (𝓥1) "[#own1 P]". iDestruct "Q" as (𝓥2) "[#own2 Q]".
    iExists (𝓥1 ⊔ 𝓥2). iFrame "P Q".
    rewrite -lat_op_join' auth_frag_op own_op. by iFrame "own1 own2".
  Qed.

  Lemma sc_sep P Q :
    <sc> P ∗ <sc> Q ⊣⊢ <sc> (P ∗ Q).
  Proof. iSplit; [by iApply sc_sep_intro|by iApply sc_sep_elim]. Qed.

  Lemma sc_wand_1 P Q :
    <sc> (P -∗ Q) ⊢ (<sc> P -∗ <sc> Q).
  Proof.
    unseal. iDestruct 1 as (𝓥1) "[own1 PQ]". iDestruct 1 as (𝓥2) "[own2 P]".
    iExists (join 𝓥1 𝓥2). iSplitL "own1 own2".
    - rewrite -lat_op_join' auth_frag_op own_op. by iFrame.
    - iApply (view_at_mono_2 with "PQ [P]"); [solve_lat|]. by iFrame "P".
  Qed.

  Lemma sc_later_intro `{fancy_updates.invGS Σ} P E :
    ▷ (<sc> P) ={E}=∗ <sc> ▷ P.
  Proof.
    unseal. iDestruct 1 as (?) "[>own P]". iIntros "!>". iExists _.
    rewrite view_at_later. iFrame.
  Qed.

  Lemma sc_later_elim P :
    (<sc> ▷ P) ⊢ ▷ <sc> P.
  Proof.
    unseal. iDestruct 1 as (?) "[own P]". rewrite view_at_later. iExists _. by iFrame.
  Qed.
  Lemma sc_laterN_elim P n :
    (<sc> ▷^n P) ⊢ ▷^n <sc> P.
  Proof.
    unseal. iDestruct 1 as (?) "[own P]". rewrite view_at_laterN. iExists _. by iFrame.
  Qed.
  Lemma sc_except_0 P : <sc> ◇ P ⊢ ◇ <sc> P.
  Proof.
    unseal. rewrite bi.except_0_exist.
    setoid_rewrite bi.except_0_sep. setoid_rewrite view_at_except_0.
    by setoid_rewrite <-(bi.except_0_intro (⎡ own _ _ ⎤)).
  Qed.

  Lemma sc_bupd P : (<sc> |==> P) ⊢ |==> <sc> P.
  Proof.
    unseal. rewrite -bupd_exist. setoid_rewrite <-bupd_sep.
    setoid_rewrite view_at_bupd.
    by setoid_rewrite <-(bupd_intro (⎡ own _ _ ⎤)).
  Qed.
  Lemma sc_fupd `{fancy_updates.invGS Σ} (E1 E2 : coPset) P :
    <sc> (|={E1,E2}=> P) ⊢ |={E1,E2}=> <sc> P.
  Proof. unseal. iDestruct 1 as (𝓥) "[own >P]". eauto. Qed.

  Lemma sc_objectively_elim P :
    (<sc> <obj> P) ⊢ <obj> P.
  Proof.
    unseal. iDestruct 1 as (?) "[_ P]". by rewrite view_at_objective_iff.
  Qed.

  Lemma sc_embed_elim (P: iProp) :
    (<sc> ⎡ P ⎤) ⊢ ⎡ P ⎤.
  Proof.
    unseal. iDestruct (1) as (?) "[_ ?]". by rewrite view_at_embed.
  Qed.

  Lemma sc_subjective P :
    <sc> P ⊢ <subj> P.
  Proof.
    unseal. iDestruct 1 as (𝓥) "[_ P]". by rewrite view_at_subjectively.
  Qed.

  Lemma sc_affinely P :
    <affine> <sc> P ⊣⊢ <sc> <affine> P.
  Proof.
    unseal. rewrite bi.affinely_exist. setoid_rewrite bi.affinely_sep.
    setoid_rewrite view_at_affinely.
    setoid_rewrite (bi.affine_affinely ⎡ own _ _ ⎤). done.
  Qed.
  Lemma sc_affinely_if P b :
    <affine>?b <sc> P ⊣⊢ <sc> <affine>?b P.
  Proof. destruct b; [apply sc_affinely|done]. Qed.

  Lemma sc_persistently P :
    <sc> <pers> P ⊣⊢ <pers> <sc> P.
  Proof.
    unseal. rewrite bi.persistently_exist. setoid_rewrite bi.persistently_sep.
    setoid_rewrite view_at_persistently.
    setoid_rewrite (bi.persistent_persistently ⎡ own _ _ ⎤). done.
  Qed.
  Lemma sc_persistently_if P b :
    <sc> <pers>?b P ⊣⊢ <pers>?b <sc> P.
  Proof. destruct b; [apply sc_persistently|done]. Qed.

  Lemma sc_intuitionistically P :
    □ <sc> P ⊣⊢ <sc> □ P.
  Proof.
    unseal. rewrite bi.intuitionistically_exist.
    setoid_rewrite bi.intuitionistically_sep.
    setoid_rewrite view_at_intuitionistically.
    setoid_rewrite (bi.intuitionistic_intuitionistically ⎡ own _ _ ⎤); [done|apply _..].
  Qed.
  Lemma sc_intuitionistically_if P b :
    □?b <sc> P ⊣⊢ <sc> □?b P.
  Proof. destruct b; [apply sc_intuitionistically|done]. Qed.

  Lemma sc_at_unfold P S V :
    (<sc> P) V -∗ own hist_sc_name (● (to_latT S))
    -∗ P S ∗ own hist_sc_name (● (to_latT S)).
  Proof.
    iIntros "P oL". unseal. iDestruct "P" as (S') "[own P]".
    iDestruct (own_lat_auth_max with "oL own") as %SUB.
    rewrite view_at_unfold_2.
    by iFrame.
  Qed.

  Lemma sc_at_intro P V :
    <sc> (⊒V) -∗ @{V} P -∗ <sc> P.
  Proof.
    unseal. iDestruct 1 as (𝓥) "[oV %LE]". iIntros "P".
    iExists _. iFrame "oV". iFrame "P".
  Qed.

  (* TODO: more Proper instances *)
  Global Instance sc_mod_ne : NonExpansive sc_mod.
  Proof. unseal. solve_proper. Qed.
  Global Instance sc_mod_proper : Proper ((≡) ==> (≡)) sc_mod.
  Proof. apply (ne_proper _). Qed.
  Global Instance sc_mod_mono : Proper ((⊢) ==> (⊢)) sc_mod.
  Proof. intros ??. apply sc_mono. Qed.
  Global Instance sc_mod_flip_mono : Proper (flip (⊢) ==> flip (⊢)) sc_mod.
  Proof. intros ??. apply sc_mono. Qed.

  Global Instance sc_objective P : Objective (<sc> P).
  Proof. unseal. apply _. Qed.
  Global Instance sc_persistent P :
    Persistent P → Persistent (<sc> P).
  Proof. unseal. apply _. Qed.
  Global Instance sc_timeless P :
    Timeless P → Timeless (<sc> P).
  Proof. unseal. apply _. Qed.

End SCProp.

Section proofmode.
  Context `{noprolG Σ}.
  Local Notation vProp := (vProp Σ).
  Local Notation iProp := (iProp Σ).
  Implicit Types (P Q: vProp).

  Global Instance into_pure_sc_mod (φ : Prop) P :
    IntoPure P φ → IntoPure (<sc> P) φ.
  Proof. rewrite /IntoPure=> ->. by rewrite sc_pure_elim. Qed.
  (* No FromPure instance because that direction needs a [bupd]. *)

  Global Instance into_wand_sc_mod p q R P Q :
    IntoWand p q R P Q → IntoWand p q (<sc> R) (<sc> P) (<sc> Q).
  Proof.
    rewrite /IntoWand !sc_intuitionistically_if => ->. by rewrite sc_wand_1.
  Qed.

  Global Instance into_and_sc_mod p P Q1 Q2 :
    IntoAnd p P Q1 Q2 → IntoAnd p (<sc> P) (<sc> Q1) (<sc> Q2).
  Proof.
    rewrite /IntoAnd.
    rewrite !bi.intuitionistically_if_and !sc_intuitionistically_if => HP.
    rewrite (sc_mono _ _ HP) sc_and_elim //.
  Qed.
  (* Global Instance from_and_sc_mod P Q1 Q2 : *)
  (*   FromAnd P Q1 Q2 → FromAnd (<sc> P) (<sc> Q1) (<sc> Q2). *)
  (* Proof. by rewrite /FromAnd sc_and => ->. Qed. *)

  Global Instance into_sep_sc_mod P Q1 Q2 :
    IntoSep P Q1 Q2 → IntoSep (<sc> P) (<sc> Q1) (<sc> Q2).
  Proof. by rewrite /IntoSep sc_sep => ->. Qed.
  Global Instance from_sep_sc_mod P Q1 Q2 :
    FromSep P Q1 Q2 → FromSep (<sc> P) (<sc> Q1) (<sc> Q2).
  Proof. by rewrite /FromSep sc_sep => ->. Qed.
  Global Instance maybe_combine_sep_as_rel_mod P Q1 Q2 progress :
    MaybeCombineSepAs P Q1 Q2 progress →
    MaybeCombineSepAs (<sc> P) (<sc> Q1) (<sc> Q2) progress.
  Proof. by rewrite /MaybeCombineSepAs sc_sep => ->. Qed.

  Global Instance into_or_sc_mod P Q1 Q2 :
    IntoOr P Q1 Q2 → IntoOr (<sc> P) (<sc> Q1) (<sc> Q2).
  Proof. by rewrite /IntoOr sc_or => ->. Qed.
  Global Instance from_or_sc_mod P Q1 Q2 :
    FromOr P Q1 Q2 → FromOr (<sc> P) (<sc> Q1) (<sc> Q2).
  Proof. by rewrite /FromOr sc_or => ->. Qed.

  Global Instance into_exist_sc_mod {A} P (Φ : A → vProp) name :
    IntoExist P Φ name → IntoExist (<sc> P) (λ a, (<sc> Φ a)%I) name.
  Proof. by rewrite /IntoExist -sc_exist => ->. Qed.
  Global Instance from_exist_sc_mod {A} P (Φ : A → vProp) :
    FromExist P Φ → FromExist (<sc> P) (λ a, (<sc> Φ a)%I).
  Proof. by rewrite /FromExist -sc_exist => ->. Qed.

  Global Instance into_forall_sc_mod {A} P (Φ : A → vProp) :
    IntoForall P Φ → IntoForall (<sc> P) (λ a, (<sc> Φ a)%I).
  Proof. by rewrite /IntoForall -sc_forall_elim => ->. Qed.
  (* No FromForall instance. *)

  Global Instance into_later_sc_mod n P Q :
    IntoLaterN false n P Q → IntoLaterN false n (<sc> P) (<sc> Q).
  Proof. rewrite /IntoLaterN /MaybeIntoLaterN => ->. by rewrite sc_laterN_elim. Qed.

  Global Instance from_modal_id_sc_mod φ `(sel : A) P Q :
    FromModal φ modality_id sel P Q →
    FromModal φ modality_id sel (<sc> P) (<sc> Q) | 100.
  Proof. rewrite /FromModal /= =>HPQ ?. rewrite HPQ //. Qed.

  Global Instance from_modal_affinely_sc_mod φ `(sel : A) P Q :
    FromModal φ modality_affinely sel P Q →
    FromModal φ modality_affinely sel (<sc> P) (<sc> Q) | 100.
  Proof. rewrite /FromModal /= =>HPQ ?. by rewrite -HPQ // sc_affinely. Qed.
  Global Instance from_modal_intuitionistically_sc_mod φ `(sel : A) P Q :
    FromModal φ modality_intuitionistically sel P Q →
    FromModal φ modality_intuitionistically sel (<sc> P) (<sc> Q) | 100.
  Proof. rewrite /FromModal /= =>HPQ ?. by rewrite -HPQ // sc_intuitionistically. Qed.

  Global Instance elim_modal_sc_mod_bupd_hyp p p' φ P P' Q Q' :
    ElimModal φ p p' (|==> <sc> P)%I P' Q Q' →
    ElimModal φ p p' (<sc> |==> P) P' Q Q'.
  Proof. by rewrite /ElimModal !sc_bupd. Qed.

  Global Instance elim_modal_sc_mod_fupd_hyp `{fancy_updates.invGS Σ}
      p p' φ E1 E2 P P' Q Q' :
    ElimModal φ p p' (|={E1,E2}=> <sc> P)%I P' Q Q' →
    ElimModal φ p p' (<sc> |={E1,E2}=> P) P' Q Q'.
  Proof. by rewrite /ElimModal sc_fupd. Qed.

End proofmode.
