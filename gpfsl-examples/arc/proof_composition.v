From gpfsl.logic Require Import logatom atomics invariants.
From gpfsl.examples.arc Require Import
  code
  spec_composition
  proof_composition_def_lemma
  proof_composition_clone
  proof_composition_create_count
  proof_composition_drop
  proof_composition_unwrap
  proof_composition_upgrade_downgrade
  .

Definition arc_impl `{!noprolG Σ, !atomicG Σ, !arcG Σ}
  : arc_spec Σ := {|
    spec_composition.ArcInv_Linearizable := ArcInv_Linearizable_instance;
    spec_composition.ArcInv_OmoAuth_acc := ArcInv_OmoAuth_acc_instance;
    spec_composition.StrongArc_OmoEview := StrongArc_OmoEview_instance;
    spec_composition.WeakArc_OmoEview := WeakArc_OmoEview_instance;
    spec_composition.FakeArc_OmoEview := FakeArc_OmoEview_instance;
    spec_composition.StrongArc_Eview_update := StrongArc_Eview_update_instance;
    spec_composition.WeakArc_Eview_update := WeakArc_Eview_update_instance;
    spec_composition.FakeArc_Eview_update := FakeArc_Eview_update_instance;

    spec_composition.create_strong := create_strong;
    spec_composition.create_weak := create_weak;
    spec_composition.strong_count_spec := strong_count_spec;
    spec_composition.weak_count_spec := weak_count_spec;
    spec_composition.clone_arc_spec := clone_arc_spec;
    spec_composition.downgrade_spec := downgrade_spec;
    spec_composition.clone_weak_spec := clone_weak_spec;
    spec_composition.upgrade_spec := upgrade_spec;
    spec_composition.drop_weak_spec := drop_weak_spec;
    spec_composition.drop_fake_spec := drop_fake_spec;
    spec_composition.drop_arc_spec := drop_arc_spec;
    spec_composition.try_unwrap_spec := try_unwrap_spec;
    spec_composition.is_unique_spec := is_unique_spec;
    spec_composition.try_unwrap_full_spec := try_unwrap_full_spec;
  |}.
