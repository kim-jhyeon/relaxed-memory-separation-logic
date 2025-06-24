From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.algebra Require Import lib.mono_list.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi Require Import fractional.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.examples.logic Require Import saved_vprop mono_list.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From gpfsl.examples.arc Require Import code spec_composition.

Require Import iris.prelude.options.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Notation ainfo_type := (Qp * view * (gset event_id) * (gset event_id) * append_only_type)%type.

Class arcG Σ := ArcG {
  #[global] arc_omoGeneralG :: omoGeneralG Σ;
  #[global] arc_arcG :: omoSpecificG Σ arc_event arc_state;
  #[global] arc_aolG :: appendOnlyLocG Σ;
  (** Qp:               fraction of strong/weak/fake arc
      view:             lower bound of observation of strong/weak/fake arc
      gset event_id:    lower bound of eView of strong/weak/fake arc
      gset event_id:    lower bound of set of observed message of weak counter
      append_only_type: current state of append_only_loc of weak counter (meaningful only in [sarc]) *)
  #[global] arc_ainfoG :: ghost_mapG Σ event_id ainfo_type;
  #[global] arc_aliveG :: ghost_varG Σ bool;
  #[global] arc_events :: ghost_varG Σ (gset event_id);
  #[global] arc_gname :: mono_listG gname Σ;
}.

Definition arcΣ : gFunctors :=
  #[omoGeneralΣ;
    omoSpecificΣ arc_event arc_state;
    appendOnlyLocΣ;
    ghost_mapΣ event_id ainfo_type;
    ghost_varΣ bool;
    ghost_varΣ (gset event_id);
    mono_listΣ gname].

Global Instance subG_arcΣ {Σ} : subG arcΣ Σ → arcG Σ.
Proof. solve_inG. Qed.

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

Definition arcN (N : namespace) := N .@ "arc".

(* Used by [map_fold] in computing summation of Qp field of [sarc] or [warc] *)
Definition frac_sum := λ (e : event_id) (val : ainfo_type) (q : Qp), (val.1.1.1.1 + q)%Qp.
(* Used by [map_fold] in computing summation of view field of [sarc] or [warc] *)
Definition view_join_total := λ (e : event_id) (val : ainfo_type) (V : view), val.1.1.1.2 ⊔ V.

(* Inexistence of [WeakDrop _ true] or [Unique] that destroys Arc *)
Definition ArcAlive E : Prop :=
  Forall (λ eV, match eV.(type) with | WeakDrop _ true | Unique _ => False | _ => True end) E.

(* Every StrongArc object should observe [Clone] event that it has involved in *)
Definition SeenClone E sarc : Prop :=
  ∀ e e' ainfo eV,
    sarc !! e = Some ainfo →
      E !! e' = Some eV →
        eV.(type) = Clone e →
          e' ∈ ainfo.1.1.2.

(* Every WeakArc/FakeArc object should observe [WeakClone] event that it has involved in *)
(* Note: in fact, FakeArc cannot perform WeakClone event, but we can still state this invariant *)
Definition SeenWeakClone E warc : Prop :=
  ∀ e e' ainfo eV,
    warc !! e = Some ainfo →
      E !! e' = Some eV →
        eV.(type) = WeakClone e →
          e' ∈ ainfo.1.1.2.

(* Every [Upgrade] event should be observed by some WeakArc *)
(* Note: [upds] records observation of [Upgrade] event by destroyed WeakArc *)
Definition SeenUpgrade E warc upds : Prop :=
  ∀ e eV,
    E !! e = Some eV →
      match eV.(type) with
      | Upgrade => e ∈ upds ∨ (∃ e' ainfo, warc !! e' = Some ainfo ∧ e ∈ ainfo.1.1.2)
      | _ => True
      end.

(* Every [Downgrade] event should be observed by some StrongArc *)
(* Note: [dgds] records observation of [Downgrade] event by destroyed StrongArc *)
Definition SeenDowngrade E sarc dgds : Prop :=
  ∀ e eV,
    E !! e = Some eV →
      match eV.(type) with
      | Downgrade => e ∈ dgds ∨ (∃ e' ainfo, sarc !! e' = Some ainfo ∧ e ∈ ainfo.1.1.2)
      | _ => True
      end.

(* Every unlocking message is observed by some StrongArc *)
Definition SeenUnlock sarc lcks ulcks : Prop :=
  ∀ e, e ∈ ulcks → (e ∈ lcks ∨ (∃ e' ainfo, sarc !! e' = Some ainfo ∧ e ∈ ainfo.1.2)).

Definition ArcsValid E adom : Prop :=
  ∀ e, e ∈ adom → e < length E.

(* Dropped element should not be contained in [sarc] and [warc] *)
Definition ArcsValid2 E sdom wdom : Prop :=
  ∀ e eV,
    E !! e = Some eV →
      match eV.(type) with
      | StrongDrop e' _ => e' ∉ sdom
      | WeakDrop e' _ => e' ∉ wdom
      | _ => True
      end.

Definition EventIdValid E : Prop :=
  ∀ e eV,
    E !! e = Some eV →
      match eV.(type) with
      | Clone e' | WeakClone e' | WeakDrop e' _ | StrongDrop e' _ | UnwrapFail e' => e' < length E
      | _ => True
      end.

Definition ArcsSeen arcs Vp : Prop :=
  ∀ e ainfo, arcs !! e = Some ainfo → Vp ⊑ ainfo.1.1.1.2.

(* Whenever FakeArc is absent, StrongArc is also absent *)
Definition StlistValid stlist : Prop :=
  Forall (λ st, 0 ∉ st.2.1.1 → st.1.1.1 = ∅) stlist.

Definition AllLockMessageInner γew sarc lcks ew : vProp :=
  ∃ eVw (z : Z),
    OmoEinfo γew ew eVw ∗
    ⌜ (loc_event_msg eVw.(type)).1 = #z
    ∧ (z = (-1)%Z → (ew ∈ lcks ∨ (∃ e ainfo, sarc !! e = Some ainfo ∧ ew ∈ ainfo.1.2))) ⌝.

Definition AllLockMessage γew esw sarc lcks : vProp :=
  [∗ list] ew ∈ esw, AllLockMessageInner γew sarc lcks ew.

(* Every weak event or strong read-only event observes nearest previous strong write event *)
Definition SeenPrevStrong γg γes ess e : vProp :=
    (* Case 1: [e] is located later than last strong event *)
    (∃ ef esf esfeq, OmoLe γg ef e ∗ OmoEq γes esf esfeq ∗
      OmoCW γg γes ef esf ∗ OmoHb γg γes e esfeq ∗ ⌜ last ess = Some esf ⌝)
    (* Case 2: [e] is located between two consecutive strong events [el] and [er] *)
  ∨ (∃ el er esl esleq esr gen,
      OmoLe γg el e ∗ OmoLt γg e er ∗ OmoEq γes esl esleq ∗
      OmoCW γg γes el esl ∗ OmoCW γg γes er esr ∗ OmoHb γg γes e esleq ∗
      ⌜ ess !! gen = Some esl ∧ ess !! (gen + 1)%nat = Some esr ⌝).

Definition AllEvents γg γes γm E ess : vProp :=
  [∗ list] e↦eV ∈ E,
    match eV.(type) with
    | StrongInit | WeakInit | Clone _ | Upgrade | StrongDrop _ _ =>
      ∃ es, OmoCW γg γes e es ∗ OmoHb γg γes e es ∗ CWMonoValid γm e
    | _ => SeenPrevStrong γg γes ess e
    end.

Definition AllStrongsInner γg γes γs γss γm gen es : vProp :=
  ∃ e st eVs,
    OmoCW γg γes e es ∗ OmoHb γg γes e es ∗ OmoSnap γg γs e st ∗ OmoEinfo γes es eVs ∗ CWMonoValid γm e ∗
    (* every strong counter value matches with set size of abstract state *)
    ⌜ (loc_event_msg eVs.(type)).1 = #(size st.1.1.1) ⌝ ∗
    match gen with
    | 0 => emp
    | S _ => (* Invariant with previous message *)
      ∃ omos e' es' eV eVs' st',
        OmoSnapOmo γes γss omos ∗ OmoCW γg γes e' es' ∗ OmoEinfo γg e eV ∗ OmoEinfo γes es' eVs' ∗ OmoSnap γg γs e' st' ∗ OmoLt γg e' e ∗
        ⌜ omo_write_op omos !! (gen - 1) = Some es' ∧ (loc_event_msg eVs'.(type)).1 = #(size st'.1.1.1) ∧ size st'.1.1.1 ≠ 0
        ∧ ( ( (* Case 1: strong count increases by 1 *)
              size st.1.1.1 = ((size st'.1.1.1) + 1)%nat ∧ ((∃ e'', eV.(type) = Clone e'' ∧ e'' ∈ st'.1.1.1) ∨ eV.(type) = Upgrade))
          ∨ ( (* Case 2: strong count decreases by 1 *)
              size st.1.1.1 = ((size st'.1.1.1) - 1)%nat ∧ (∃ e'' b, eV.(type) = StrongDrop e'' b))) ⌝
    end.

Definition AllStrongs γg γes γs γss γm ess : vProp :=
  [∗ list] gen↦es ∈ ess, AllStrongsInner γg γes γs γss γm gen es.

Definition AllWeaksInner γg γew γsw wdom ulcks gen ew : vProp :=
  ∃ eVw (v : Z),
    OmoEinfo γew ew eVw ∗
    ⌜ (loc_event_msg eVw.(type)).1 = #v ∧ (-1 ≤ v)%Z ⌝ ∗
    match gen with
    | 0 => emp
    | S _ => (* Invariant with previous message *)
      ∃ omow ew' eVw' (v' : Z),
        OmoSnapOmo γew γsw omow ∗ OmoEinfo γew ew' eVw' ∗
        ⌜ omo_write_op omow !! (gen - 1) = Some ew' ∧ (loc_event_msg eVw'.(type)).1 = #v' ⌝ ∗
        ( ( (* Case 1: weak count increases by 1 *)
            ∃ e eV, OmoCW γg γew e ew ∗ OmoEinfo γg e eV ∗ OmoHb γg γew e ew ∗
              ⌜ (1 ≤ v')%Z ∧ (v = v' + 1)%Z
                (** Corresponding event should be either [Downgrade] or [WeakClone].
                    Here, if weak counter increases from 1 to 2 and if we know that 0 is alive currently,
                    then we know it should be cloned from WeakArc with id 0 *)
              ∧ (eV.(type) = Downgrade ∨ (∃ e', eV.(type) = WeakClone e' ∧ ((v' = 1%Z ∧ 0 ∈ wdom) → e' = 0))) ⌝)
        ∨ ( (* Case 2: weak counter decreases by 1 *)
            ⌜ (1 ≤ v')%Z ∧ (v = v' - 1)%Z ⌝)
        ∨ ( (* Case 3: weak counter gets locked (i.e., 1 -> -1) *)
            ⌜ v' = 1%Z ∧ v = (-1)%Z ⌝)
        ∨ ( (* Case 4: weak counter gets unlocked (i.e., -1 -> 1) *)
            ⌜ v' = (-1)%Z ∧ v = 1%Z ∧ ew ∈ ulcks ⌝))
    end.

Definition AllWeaks γg γew γsw wdom ulcks esw : vProp :=
  [∗ list] gen↦ew ∈ esw, AllWeaksInner γg γew γsw wdom ulcks gen ew.

Definition ArcInternalInvAlive l γg γs γes γss γew γsw γsa γwa γb γm γu γd γl γul E omo ess esw sarc warc qsa qwa stlist (P1 : Qp → vProp) (P2 : vProp) : vProp :=
  ∃ Vbs Vbw ty uf stf esf ewf eVsf eVwf (nsf : nat) (zwf : Z) Vsf Vwf Vp q1 q2 qu qd upds dgds lcks ulcks,
    AllEvents γg γes γm E ess ∗
    AllStrongs γg γes γs γss γm ess ∗
    AllWeaks γg γew γsw (dom warc) ulcks esw ∗

    @{Vbs} append_only_loc l γes ∅ cas_only ∗
    @{Vbw} append_only_loc (l >> 1) γew uf ty ∗

    (** [upds]: set of [Upgrade] event observed by destroyed WeakArc
        [dgds]: set of [Downgrade] event observed by destroyed StrongArc
        [lcks]: set of locking/unlocking message of weak counter observed by destroyed StrongArc
        [ulcks]: set of entire unlocking message of weak counter *)
    ⎡ghost_var γu qu upds⎤ ∗
    ⎡ghost_var γd qd dgds⎤ ∗
    ⎡ghost_var γl qd lcks⎤ ∗
    ⎡ghost_var γul qwa ulcks⎤ ∗
    AllLockMessage γew esw sarc lcks ∗
    @{Vwf} (OmoEview γg upds ∗ OmoEview γew ulcks) ∗
    (* @{Vsf} (OmoEview γg dgds ∗ OmoEview γew lcks) ∗ *)

    OmoEinfo γes esf eVsf ∗
    OmoEinfo γew ewf eVwf ∗

    (* P1 is stored in this invariant whenever strong arc counter is nonzero *)
    match nsf with
    | 0 => emp
    | S _ =>
      @{Vp} (P1 q1) ∗ @{Vsf} (P1 q2 ∗ OmoEview γg dgds ∗ OmoEview γew lcks) ∗ (∃ eV0, OmoEinfo γg 0 eV0 ∗ ⌜ eV0.(type) = StrongInit ⌝) ∗
      ⎡0 ↪[γwa] ((1/2)%Qp, Vp, ∅, ∅, cas_only)⎤ ∗ ⎡ghost_var γb (1/2/2)%Qp true⎤ ∗ ⎡ghost_var γul (1/2)%Qp ulcks⎤ ∗
      ⌜ qd = 1%Qp ⌝ (* New [Downgrade] event can be inserted only if there exists a strong arc *)
    end ∗

    (** P2 is stored in this invariant
        whenever [fake_arc] has been returned or the Arc has been initialized by [create_weak] *)
    match warc !! 0 with
    | None => @{Vwf} P2
    | _ => emp
    end ∗

    (* Weak arc counter can be in [swriter] mode iff it is currently locked *)
    match ty with
    | cas_only =>
      ( (∃ e, OmoHb γg γew e ewf) ∨ (∃ e ainfo, ⌜ sarc !! e = Some ainfo ∧ ewf ∈ ainfo.1.2 ⌝) ∨ ⌜ nsf = 0 ⌝) ∗
      ⌜ zwf = Z.of_nat (size stf.2.1.1) ∧ qu = 1%Qp ⌝ (* New [Upgrade] event can only be inserted if current weak counter is unlocked *)
    | swriter =>
      ⌜ zwf = (-1)%Z ∧ size stf.2.1.1 = 1
      ∧ (∃ e ainfo, e ∈ stf.1.1.1 ∧ sarc !! e = Some ainfo ∧ ainfo.2 = swriter)
      ∧ qu = (1/2)%Qp ⌝
    end ∗

    (* Reading last message of strong/weak counter guarantees observing event view in corresponding abstract state *)
    @{Vsf} OmoEview γg (stf.1.2) ∗
    @{Vwf} OmoEview γg (stf.2.2) ∗

    ⌜ uf ⊆ {[#(-1)]} ∧ last ess = Some esf ∧ last esw = Some ewf
    ∧ loc_event_msg eVsf.(type) = (#nsf, Vsf)
    ∧ loc_event_msg eVwf.(type) = (#zwf, Vwf)
    ∧ map_fold frac_sum qsa sarc = 1%Qp
    ∧ map_fold frac_sum qwa warc = 1%Qp
    ∧ ArcsValid E (dom sarc) ∧ ArcsValid E (dom warc) ∧ ArcsValid2 E (dom sarc) (dom warc)
    ∧ SeenClone E sarc ∧ SeenWeakClone E warc
    ∧ omo_write_op omo !! 0 = Some 0
    (* [sarc] and [warc] should contain exactly strong/weak arc objects that are alive *)
    ∧ last stlist = Some stf ∧ dom sarc = stf.1.1.1 ∧ dom warc = stf.2.1.1
    ∧ qsa = (q1 + q2)%Qp
    ∧ ArcAlive E ∧ EventIdValid E
    (* Collecting all thread views and message view guarantees observing all events *)
    ∧ Vbs ⊔ Vbw ⊑ (map_fold view_join_total Vp sarc) ⊔ (map_fold view_join_total Vp warc) ⊔ Vsf ⊔ Vwf
    (* Reading last message of strong/weak counter guarantees observing physical view in abstract state *)
    ∧ stf.1.1.2 ⊑ Vsf ∧ stf.2.1.2 ⊑ Vwf
    (* Observation of [Upgrade], [Downgrade], and unlocking message *)
    ∧ SeenUpgrade E warc upds ∧ SeenDowngrade E sarc dgds ∧ SeenUnlock sarc lcks ulcks
    (* Vp is observed by all arcs *)
    ∧ ArcsSeen sarc Vp ∧ ArcsSeen warc Vp
    (* Whenever FakeArc is absent, StrongArc is also absent *)
    ∧ StlistValid stlist
    (* If there is no strong arc, all events regarding strong arcs are recorded in weak arcs *)
    ∧ (if (decide (nsf = 0)) then Vsf ⊑ (map_fold view_join_total Vp warc) ⊔ Vwf else True)
    ∧ nsf = size stf.1.1.1 ⌝.

Definition ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul : vProp :=
  ∃ γnl γn, OmoGname γg γnl ∗ ⎡mono_list_idx_own γnl 0 γn⎤ ∗
    ⌜ γn = encode (γsa,γwa,γb,γm,γes,γss,γew,γsw,γu,γd,γl,γul) ⌝.

Definition ArcInternalInv γg l (P1 : Qp → vProp) (P2 : vProp) : vProp :=
  ∃ γsa γwa γs γb γm γes γss γew γsw γu γd γl γul sarc warc qsa qwa alive E Es Ew omo omos omow stlist mos mow Mono,
    ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul ∗

    OmoAuth γg γs (1/2)%Qp E omo stlist _ ∗
    OmoAuth γes γss (1/2)%Qp Es omos mos _ ∗
    OmoAuth γew γsw (1/2)%Qp Ew omow mow _ ∗

    ⎡ghost_map_auth γsa 1 sarc⎤ ∗
    ⎡ghost_map_auth γwa 1 warc⎤ ∗
    ⎡ghost_var γb (qsa/2 + qwa/2)%Qp alive⎤ ∗
    CWMono γg γes γm Mono ∗

    (if alive then
      ArcInternalInvAlive l γg γs γes γss γew γsw γsa γwa γb γm γu γd γl γul E omo (omo_write_op omos) (omo_write_op omow) sarc warc qsa qwa stlist P1 P2
    else emp).

Definition ArcInv γg γs (l : loc) E omo stlist : vProp := OmoAuth γg γs (1/2)%Qp E omo stlist _.
Definition InternInv N γg l P1 P2 : vProp := inv (arcN N) (ArcInternalInv γg l P1 P2).

Definition StrongArc N γg l q P1 P2 M e : vProp :=
  ∃ γsa γwa γb γm γes γss γew γsw γu γd γl γul Ms Mw eV ainfo,
    ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul ∗
    InternInv N γg l P1 P2 ∗

    OmoEview γg M ∗
    OmoEview γes Ms ∗
    OmoEview γew Mw ∗
    OmoEinfo γg e eV ∗
    ⊒ainfo.1.1.1.2 ∗

    ⎡ghost_var γb (ainfo.1.1.1.1/2)%Qp true⎤ ∗ (* Arc is alive *)
    ⎡e ↪[γsa] ainfo⎤ ∗

    ⌜ q = ainfo.1.1.1.1 ∧ ainfo.2 = cas_only ∧ e ∈ M ∧ (eV.(type) = StrongInit ∨ (∃ e', eV.(type) = Clone e') ∨ eV.(type) = Upgrade)
    ∧ ainfo.1.1.2 ⊆ M ∧ ainfo.1.2 ⊆ Mw ⌝
    .

Definition WeakArc N γg l P1 P2 M e : vProp :=
  ∃ γsa γwa γb γm γes γss γew γsw γu γd γl γul Ms Mw eV ainfo ulcks,
    ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul ∗
    InternInv N γg l P1 P2 ∗

    OmoEview γg M ∗
    OmoEview γes Ms ∗
    OmoEview γew Mw ∗
    OmoEinfo γg e eV ∗
    ⊒ainfo.1.1.1.2 ∗

    ⎡ghost_var γb (ainfo.1.1.1.1/2)%Qp true⎤ ∗ (* Arc is alive *)
    ⎡e ↪[γwa] ainfo⎤ ∗
    ⎡ghost_var γul ainfo.1.1.1.1 ulcks⎤ ∗

    (if (decide (e = 0)) then P2 ∗ ⌜ eV.(type) = WeakInit ⌝ else emp) ∗

    ⌜ ainfo.2 = cas_only ∧ e ∈ M ∧ (eV.(type) = StrongInit ∨ eV.(type) = WeakInit ∨ (∃ e', eV.(type) = WeakClone e') ∨ eV.(type) = Downgrade)
    ∧ ainfo.1.1.2 ⊆ M ∧ ainfo.1.2 ∪ ulcks ⊆ Mw ⌝
    .

Definition FakeArc N γg l P1 P2 M : vProp :=
  ∃ γsa γwa γb γm γes γss γew γsw γu γd γl γul Ms Mw e eV0 eV ainfo dgds ulcks qd,
    ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul ∗
    InternInv N γg l P1 P2 ∗

    OmoEview γg M ∗
    OmoEview γes Ms ∗
    OmoEview γew Mw ∗
    OmoEinfo γg 0 eV0 ∗
    OmoEinfo γg e eV ∗
    ⊒ainfo.1.1.1.2 ∗

    ⎡ghost_var γb (ainfo.1.1.1.1/2)%Qp true⎤ ∗ (* Arc is alive *)
    ⎡0 ↪[γwa] ainfo⎤ ∗
    ⎡ghost_var γul ainfo.1.1.1.1 ulcks⎤ ∗
    ⎡ghost_var γd qd dgds⎤ ∗

    ⌜ ainfo.2 = cas_only ∧ e ∈ M ∧ eV0.(type) = StrongInit ∧ (∃ e', eV.(type) = StrongDrop e' true)
    ∧ ainfo.1.1.2 ∪ dgds ⊆ M ∧ ainfo.1.2 ∪ ulcks ⊆ Mw ⌝
    .

#[export] Instance AllEvents_timeless γg γes γm E ess : Timeless (AllEvents γg γes γm E ess).
Proof. apply big_sepL_timeless. intros. destruct (x.(type)); apply _. Qed.
#[export] Instance AllEvents_persistent γg γes γm E ess : Persistent (AllEvents γg γes γm E ess).
Proof. apply big_sepL_persistent. intros. destruct (x.(type)); apply _. Qed.
#[export] Instance AllEvents_objective γg γes γm E ess : Objective (AllEvents γg γes γm E ess).
Proof. apply big_sepL_objective. intros. destruct (x.(type)); apply _. Qed.
#[export] Instance AllStrongsInner_timeless γg γes γs γss γm gen es : Timeless (AllStrongsInner γg γes γs γss γm gen es).
Proof. repeat (apply @bi.exist_timeless; intros). destruct gen; apply _. Qed.
#[export] Instance AllStrongsInner_persistent γg γes γs γss γm gen es : Persistent (AllStrongsInner γg γes γs γss γm gen es).
Proof. repeat (apply @bi.exist_persistent; intros). destruct gen; apply _. Qed.
#[export] Instance AllStrongsInner_objective γg γes γs γss γm gen es : Objective (AllStrongsInner γg γes γs γss γm gen es).
Proof. repeat (apply exists_objective; intros). destruct gen; apply _. Qed.
#[export] Instance AllWeaksInner_timeless γg γew γsw wdom ulcks gen ew : Timeless (AllWeaksInner γg γew γsw wdom ulcks gen ew).
Proof. repeat (apply @bi.exist_timeless; intros). destruct gen; apply _. Qed.
#[export] Instance AllWeaksInner_persistent γg γew γsw wdom ulcks gen ew : Persistent (AllWeaksInner γg γew γsw wdom ulcks gen ew).
Proof. repeat (apply @bi.exist_persistent; intros). destruct gen; apply _. Qed.
#[export] Instance AllWeaksInner_objective γg γew γsw wdom ulcks gen ew : Objective (AllWeaksInner γg γew γsw wdom ulcks gen ew).
Proof. repeat (apply exists_objective; intros). destruct gen; apply _. Qed.
#[export] Instance ArcInternalInvAlive_objective l γg γs γes γss γew γsw γsa γwa γb γm γu γd γl γul E omo ess esw sarc warc qsa qwa stlist P1 P2 :
  Objective (ArcInternalInvAlive l γg γs γes γss γew γsw γsa γwa γb γm γu γd γl γul E omo ess esw sarc warc qsa qwa stlist P1 P2).
Proof.
  repeat (apply exists_objective; intros). repeat (apply sep_objective; try apply _);
    [destruct x8; apply _|destruct (warc !! 0); apply _|destruct x1; apply _].
Qed.
#[export] Instance ArcInternalInv_objective γg l P1 P2 : Objective (ArcInternalInv γg l P1 P2).
Proof. repeat (apply exists_objective; intros). repeat (apply sep_objective; try apply _). destruct x16; apply _. Qed.

Lemma ArcGname_agree γg γsa γsa' γwa γwa' γb γb' γm γm' γes γes' γss γss' γew γew' γsw γsw' γu γu' γd γd' γl γl' γul γul' :
  ArcGname γg γsa γwa γb γm γes γss γew γsw γu γd γl γul -∗
  ArcGname γg γsa' γwa' γb' γm' γes' γss' γew' γsw' γu' γd' γl' γul' -∗
  ⌜ γsa = γsa' ∧ γwa = γwa' ∧ γb = γb' ∧ γm = γm' ∧ γes = γes' ∧ γss = γss' ∧ γew = γew' ∧ γsw = γsw' ∧ γu = γu' ∧ γd = γd' ∧ γl = γl' ∧ γul = γul' ⌝.
Proof.
  iDestruct 1 as (γnl γn) "(#Hγnl & #Hγn & %Hγn)". iDestruct 1 as (γnl' γn') "(#Hγnl' & #Hγn' & %Hγn')".
  iDestruct (OmoGname_agree with "Hγnl Hγnl'") as %<-. iDestruct (mono_list_idx_agree with "Hγn Hγn'") as %<-.
  encode_agree Hγn. subst γul'. done.
Qed.

Local Tactic Notation "gname_agree" "with" constr(Hs) :=
  iDestruct (ArcGname_agree with Hs) as %(<- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <-).

Lemma dom_same arcs e ainfo ainfo' (arcs' := <[ e := ainfo' ]> (delete e arcs))
    (He : arcs !! e = Some ainfo) :
  dom arcs = dom arcs'.
Proof.
  subst arcs'. rewrite dom_insert_L dom_delete_L. apply elem_of_dom_2 in He. apply set_eq. intros.
  split; intros; try set_solver. destruct (decide (x = e)) as [->|NEQ]; try set_solver.
Qed.

Lemma frac_sum_wf arcs :
  ∀ (j1 j2 : event_id) (z1 z2 : Qp * view * gset event_id * gset event_id * append_only_type) (y : Qp),
  j1 ≠ j2
  → arcs !! j1 = Some z1
    → arcs !! j2 = Some z2
      → frac_sum j1 z1 (frac_sum j2 z2 y) = frac_sum j2 z2 (frac_sum j1 z1 y).
Proof. intros. by rewrite /frac_sum Qp.add_assoc (Qp.add_comm z1.1.1.1.1 z2.1.1.1.1) -Qp.add_assoc. Qed.

(* FIXME: A lemma [map_fold_singleton] exists in the latest stdpp, but current version does not include it *)
Lemma map_fold_singleton_frac_sum b i x :
  map_fold frac_sum b {[i:=x]} = frac_sum i x b.
Proof. rewrite map_fold_insert_L; [|by apply frac_sum_wf|done]. by rewrite map_fold_empty. Qed.

Lemma map_fold_singleton_view_join_total b i x :
  map_fold view_join_total b {[i:=x]} = view_join_total i x b.
Proof. rewrite map_fold_insert_L; [|solve_lat|done]. by rewrite map_fold_empty. Qed.

Lemma map_fold_init_frac_op arcs qb1 qb2 :
  map_fold frac_sum (qb1 + qb2)%Qp arcs = (qb1 + map_fold frac_sum qb2 arcs)%Qp.
Proof.
  generalize dependent arcs. induction arcs using map_ind; [done|].
  do 2 (rewrite map_fold_insert_L; [|by apply frac_sum_wf|done]).
  by rewrite IHarcs /frac_sum /= Qp.add_assoc (Qp.add_comm (x.1.1.1.1)) -Qp.add_assoc.
Qed.

Lemma map_fold_init_frac arcs qb :
  map_fold frac_sum qb arcs = (qb/2 + map_fold frac_sum (qb/2) arcs)%Qp.
Proof.
  have EQ : (qb = qb/2 + qb/2)%Qp by rewrite Qp.add_diag Qp.mul_div_r.
  rewrite {1}EQ. apply map_fold_init_frac_op.
Qed.

Lemma EventIdValid_update E eV
    (EIDVAL : EventIdValid E)
    (NEWVAL : match eV.(type) with
              | Clone e' | WeakClone e' | WeakDrop e' _ | StrongDrop e' _ | UnwrapFail e' => e' < length E
              | _ => True
              end) :
  EventIdValid (E ++ [eV]).
Proof.
  unfold EventIdValid. intros. destruct (decide (e = length E)) as [->|NEQ].
  - rewrite lookup_app_1_eq in H. inversion H. subst eV0.
    destruct (eV.(type)); try done; rewrite app_length /=; lia.
  - rewrite lookup_app_1_ne in H; [|done]. apply EIDVAL in H.
    destruct (eV0.(type)); try done; rewrite app_length /=; lia.
Qed.

Lemma sarc_update_1 sarc e ainfo ainfo' qsa E warc st (sarc' := <[e:=ainfo']> (delete e sarc))
    (He : sarc !! e = Some ainfo)
    (Hq : ainfo'.1.1.1.1 = ainfo.1.1.1.1)
    (Hv : ainfo.1.1.1.2 ⊑ ainfo'.1.1.1.2)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HMw : ainfo.1.2 ⊆ ainfo'.1.2)
    (Hqsa : map_fold frac_sum qsa sarc = 1%Qp)
    (VALsarc : ArcsValid E (dom sarc))
    (VALsarcwarc : ArcsValid2 E (dom sarc) (dom warc))
    (HSeenClone : SeenClone E sarc)
    (HDOM : dom sarc = st.1.1.1) :
  map_fold frac_sum qsa sarc' = 1%Qp ∧ ArcsValid E (dom sarc') ∧ ArcsValid2 E (dom sarc') (dom warc) ∧ SeenClone E sarc' ∧ dom sarc' = st.1.1.1.
Proof.
  subst sarc'. apply (dom_same _ _ _ ainfo') in He as EQdom. rewrite -EQdom. split_and!; try done.
  - rewrite map_fold_insert_L; [|by apply frac_sum_wf|by apply lookup_delete].
    have EQ : frac_sum e ainfo' (map_fold frac_sum qsa (delete e sarc)) = frac_sum e ainfo (map_fold frac_sum qsa (delete e sarc)).
    { by rewrite /frac_sum Hq. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [done|..|done].
    intros. by rewrite /frac_sum Qp.add_assoc (Qp.add_comm z1.1.1.1.1 z2.1.1.1.1) -Qp.add_assoc.
  - unfold SeenClone. intros. destruct (decide (e0 = e)) as [->|NEQ].
    + specialize (HSeenClone _ _ _ _ He H0 H1). rewrite lookup_insert in H. inversion H. set_solver.
    + eapply HSeenClone; try done. rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done]. done.
Qed.

Lemma warc_update_1 warc e ainfo ainfo' qwa E sarc st (warc' := <[e:=ainfo']> (delete e warc))
    (He : warc !! e = Some ainfo)
    (Hq : ainfo'.1.1.1.1 = ainfo.1.1.1.1)
    (Hv : ainfo.1.1.1.2 ⊑ ainfo'.1.1.1.2)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HMw : ainfo.1.2 ⊆ ainfo'.1.2)
    (Hqwa : map_fold frac_sum qwa warc = 1%Qp)
    (VALwarc : ArcsValid E (dom warc))
    (VALsarcwarc : ArcsValid2 E (dom sarc) (dom warc))
    (HSeenWeakClone : SeenWeakClone E warc)
    (HDOM : dom warc = st.2.1.1) :
  map_fold frac_sum qwa warc' = 1%Qp ∧ ArcsValid E (dom warc') ∧ ArcsValid2 E (dom sarc) (dom warc')
  ∧ SeenWeakClone E warc' ∧ dom warc' = st.2.1.1.
Proof.
  subst warc'. apply (dom_same _ _ _ ainfo') in He as EQdom. rewrite -EQdom. split_and!; try done.
  - rewrite map_fold_insert_L; [|by apply frac_sum_wf|by apply lookup_delete].
    have EQ : frac_sum e ainfo' (map_fold frac_sum qwa (delete e warc)) = frac_sum e ainfo (map_fold frac_sum qwa (delete e warc)).
    { by rewrite /frac_sum Hq. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [done|..|done].
    intros. by rewrite /frac_sum Qp.add_assoc (Qp.add_comm z1.1.1.1.1 z2.1.1.1.1) -Qp.add_assoc.
  - unfold SeenWeakClone. intros. destruct (decide (e0 = e)) as [->|NEQ].
    + specialize (HSeenWeakClone _ _ _ _ He H0 H1). rewrite lookup_insert in H. inversion H. set_solver.
    + eapply HSeenWeakClone; try done. rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done]. done.
Qed.

Lemma sarc_update_snoc_1 sarc e ainfo ainfo' qsa E eV warc st (sarc' := <[e:=ainfo']> (delete e sarc)) (E' := E ++ [eV])
    (He : sarc !! e = Some ainfo)
    (Hq : ainfo'.1.1.1.1 = ainfo.1.1.1.1)
    (Hv : ainfo.1.1.1.2 ⊑ ainfo'.1.1.1.2)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HMw : ainfo.1.2 ⊆ ainfo'.1.2)
    (Hqsa : map_fold frac_sum qsa sarc = 1%Qp)
    (VALsarc : ArcsValid E (dom sarc))
    (VALwarc : ArcsValid E (dom warc))
    (VALsarcwarc : ArcsValid2 E (dom sarc) (dom warc))
    (HSeenClone : SeenClone E sarc)
    (HSeenWeakClone : SeenWeakClone E warc)
    (HDOM : dom sarc = st.1.1.1)
    (HeV : match eV.(type) with
           | Clone e' => e = e' ∧ length E ∈ ainfo'.1.1.2
           | WeakClone _ => False
           | StrongDrop e' _ => e' ∉ dom sarc
           | WeakDrop e' _ => e' ∉ dom warc
           | _ => True
           end) :
  map_fold frac_sum qsa sarc' = 1%Qp ∧ ArcsValid E' (dom sarc') ∧ ArcsValid E' (dom warc)
  ∧ ArcsValid2 E' (dom sarc') (dom warc) ∧ SeenClone E' sarc' ∧ SeenWeakClone E' warc ∧ dom sarc' = st.1.1.1.
Proof.
  subst sarc' E'. apply (dom_same _ _ _ ainfo') in He as EQdom. rewrite -EQdom. split_and!; try done.
  - rewrite map_fold_insert_L; [|by apply frac_sum_wf|by apply lookup_delete].
    have EQ : frac_sum e ainfo' (map_fold frac_sum qsa (delete e sarc)) = frac_sum e ainfo (map_fold frac_sum qsa (delete e sarc)).
    { by rewrite /frac_sum Hq. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [done|..|done].
    intros. by rewrite /frac_sum Qp.add_assoc (Qp.add_comm z1.1.1.1.1 z2.1.1.1.1) -Qp.add_assoc.
  - unfold ArcsValid. intros. apply VALsarc in H. rewrite app_length /=. lia.
  - unfold ArcsValid. intros. apply VALwarc in H. rewrite app_length /=. lia.
  - unfold ArcsValid2. intros. destruct (decide (e0 = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H. inversion H. subst eV0. destruct (eV.(type)); try done.
    + rewrite lookup_app_1_ne in H; [|done]. apply VALsarcwarc in H. done.
  - unfold SeenClone. intros. destruct (decide (e' = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H0. inversion H0. subst eV0.
      rewrite H1 in HeV. destruct HeV as [<- eIN]. rewrite lookup_insert in H. inversion H. subst ainfo0. done.
    + rewrite lookup_app_1_ne in H0; [|done]. destruct (decide (e0 = e)) as [->|NEQ'].
      * specialize (HSeenClone _ _ _ _ He H0 H1). rewrite lookup_insert in H. inversion H. set_solver.
      * eapply HSeenClone; try done. rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done]. done.
  - unfold SeenWeakClone. intros. destruct (decide (e' = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H0. inversion H0. subst eV0. rewrite H1 in HeV. done.
    + rewrite lookup_app_1_ne in H0; [|done]. eapply HSeenWeakClone; try done.
Qed.

Lemma warc_update_snoc_1 warc e ainfo ainfo' qwa E eV sarc sarc' st (warc' := <[e:=ainfo']> (delete e warc)) (E' := E ++ [eV])
    (He : warc !! e = Some ainfo)
    (Hq : ainfo'.1.1.1.1 = ainfo.1.1.1.1)
    (Hv : ainfo.1.1.1.2 ⊑ ainfo'.1.1.1.2)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HMw : ainfo.1.2 ⊆ ainfo'.1.2)
    (Hqsa : map_fold frac_sum qwa warc = 1%Qp)
    (VALsarc : ArcsValid E (dom sarc))
    (VALwarc : ArcsValid E (dom warc))
    (VALsarcwarc : ArcsValid2 E (dom sarc) (dom warc))
    (HSeenClone : SeenClone E sarc)
    (HSeenWeakClone : SeenWeakClone E warc)
    (HDOM : dom warc = st.2.1.1)
    (Subsarc : sarc' ⊆ sarc)
    (HeV : match eV.(type) with
           | Clone _ => False
           | WeakClone e' => e = e' ∧ length E ∈ ainfo'.1.1.2
           | StrongDrop e' _ => e' ∉ dom sarc'
           | WeakDrop e' _ => e' ∉ dom warc
           | _ => True
           end) :
  map_fold frac_sum qwa warc' = 1%Qp ∧ ArcsValid E' (dom sarc') ∧ ArcsValid E' (dom warc')
  ∧ ArcsValid2 E' (dom sarc') (dom warc') ∧ SeenClone E' sarc' ∧ SeenWeakClone E' warc' ∧ dom warc' = st.2.1.1.
Proof.
  apply subseteq_dom in Subsarc as DSubarc.
  subst warc' E'. apply (dom_same _ _ _ ainfo') in He as EQdom. rewrite -EQdom. split_and!; try done.
  - rewrite map_fold_insert_L; [|by apply frac_sum_wf|by apply lookup_delete].
    have EQ : frac_sum e ainfo' (map_fold frac_sum qwa (delete e warc)) = frac_sum e ainfo (map_fold frac_sum qwa (delete e warc)).
    { by rewrite /frac_sum Hq. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [done|..|done].
    intros. by rewrite /frac_sum Qp.add_assoc (Qp.add_comm z1.1.1.1.1 z2.1.1.1.1) -Qp.add_assoc.
  - unfold ArcsValid. intros. have H' : e0 ∈ dom sarc by set_solver. apply VALsarc in H'. rewrite app_length /=. lia.
  - unfold ArcsValid. intros. apply VALwarc in H. rewrite app_length /=. lia.
  - unfold ArcsValid2. intros. destruct (decide (e0 = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H. inversion H. subst eV0. destruct (eV.(type)); try done.
    + rewrite lookup_app_1_ne in H; [|done]. apply VALsarcwarc in H. destruct (eV0.(type)); try done; try set_solver.
  - unfold SeenClone. intros. destruct (decide (e' = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H0. inversion H0. subst eV0. by rewrite H1 in HeV.
    + rewrite lookup_app_1_ne in H0; [|done]. eapply lookup_weaken in H; [|done]. eapply HSeenClone; try done.
  - unfold SeenWeakClone. intros. destruct (decide (e' = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H0. inversion H0. subst eV0. rewrite H1 in HeV.
      destruct HeV as [<- IN]. rewrite lookup_insert in H. inversion H. subst ainfo0. set_solver.
    + rewrite lookup_app_1_ne in H0; [|done]. destruct (decide (e0 = e)) as [->|NEQ'].
      * rewrite lookup_insert in H. inversion H. subst ainfo0. set_solver.
      * rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done]. eapply HSeenWeakClone; try done.
Qed.

Lemma sarc_update_2 sarc e ainfo ainfo' V Vp E dgds lcks lcks' ulcks (sarc' := <[e:=ainfo']> (delete e sarc))
    (He : sarc !! e = Some ainfo)
    (Hv : ainfo'.1.1.1.2 = ainfo.1.1.1.2 ⊔ V)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HMw : ainfo.1.2 ⊆ ainfo'.1.2)
    (Sublcks : lcks ⊆ lcks')
    (HSeenDowngrade : SeenDowngrade E sarc dgds)
    (HSeenUnlock : SeenUnlock sarc lcks ulcks)
    (LEsarc : ArcsSeen sarc Vp) :
  map_fold view_join_total Vp sarc' = map_fold view_join_total Vp sarc ⊔ V ∧ SeenDowngrade E sarc' dgds
  ∧ SeenUnlock sarc' lcks' ulcks ∧ ArcsSeen sarc' Vp.
Proof.
  subst sarc'. split_and!.
  - rewrite map_fold_insert_L; [|solve_lat|apply lookup_delete].
    have EQ : view_join_total e ainfo' (map_fold view_join_total Vp (delete e sarc)) =
          (view_join_total e ainfo (map_fold view_join_total Vp (delete e sarc))) ⊔ V.
    { rewrite /view_join_total Hv /=. solve_lat. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [|solve_lat|done]. solve_lat.
  - unfold SeenDowngrade. intros. apply HSeenDowngrade in H. destruct (eV.(type)); try done.
    destruct H as [H|H]; [by left|]. right. destruct H as (e' & ainfo'' & He' & IN). destruct (decide (e' = e)) as [->|NEQ].
    + rewrite He in He'. inversion He'. subst ainfo''. exists e,ainfo'. split; [|set_solver].
      rewrite lookup_insert. done.
    + exists e',ainfo''. split; [|done]. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
  - unfold SeenUnlock. intros. apply HSeenUnlock in H. destruct H as [H|H]; [by left;set_solver|].
    destruct H as (e' & ainfo'' & He' & IN). right. destruct (decide (e' = e)) as [->|NEQ].
    + rewrite He in He'. inversion He'. subst ainfo''.
      exists e,ainfo'. rewrite lookup_insert. split; [done|]. set_solver.
    + exists e',ainfo''. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
  - unfold ArcsSeen. intros. destruct (decide (e0 = e)) as [->|NEQ].
    + rewrite lookup_insert in H. inversion H. subst ainfo0.
      apply LEsarc in He. rewrite Hv. solve_lat.
    + rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done].
      apply LEsarc in H. done.
Qed.

Lemma warc_update_2 warc e ainfo ainfo' V Vp E upds (warc' := <[e:=ainfo']> (delete e warc))
    (He : warc !! e = Some ainfo)
    (Hv : ainfo'.1.1.1.2 = ainfo.1.1.1.2 ⊔ V)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HSeenUpgrade : SeenUpgrade E warc upds)
    (LEwarc : ArcsSeen warc Vp) :
  map_fold view_join_total Vp warc' = map_fold view_join_total Vp warc ⊔ V ∧ SeenUpgrade E warc' upds ∧ ArcsSeen warc' Vp.
Proof.
  subst warc'. split_and!.
  - rewrite map_fold_insert_L; [|solve_lat|apply lookup_delete].
    have EQ : view_join_total e ainfo' (map_fold view_join_total Vp (delete e warc)) =
          (view_join_total e ainfo (map_fold view_join_total Vp (delete e warc))) ⊔ V.
    { rewrite /view_join_total Hv /=. solve_lat. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [|solve_lat|done]. solve_lat.
  - unfold SeenUpgrade. intros. apply HSeenUpgrade in H. destruct (eV.(type)); try done.
    destruct H as [H|H]; [by left|]. right. destruct H as (e' & ainfo'' & He' & IN). destruct (decide (e' = e)) as [->|NEQ].
    + rewrite He in He'. inversion He'. subst ainfo''. exists e,ainfo'. split; [|set_solver].
      rewrite lookup_insert. done.
    + exists e',ainfo''. split; [|done]. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
  - unfold ArcsSeen. intros. destruct (decide (e0 = e)) as [->|NEQ].
    + rewrite lookup_insert in H. inversion H. subst ainfo0.
      apply LEwarc in He. rewrite Hv. solve_lat.
    + rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done].
      apply LEwarc in H. done.
Qed.

Lemma sarc_update_snoc_2 sarc e ainfo ainfo' V Vp E eV warc upds dgds dgds' lcks ulcks
    (sarc' := <[e:=ainfo']> (delete e sarc))
    (E' := E ++ [eV])
    (He : sarc !! e = Some ainfo)
    (Hv : ainfo'.1.1.1.2 = ainfo.1.1.1.2 ⊔ V)
    (HM : ainfo.1.1.2 ⊆ ainfo'.1.1.2)
    (HMw : ainfo.1.2 ⊆ ainfo'.1.2)
    (HSeenUpgrade : SeenUpgrade E warc upds)
    (HSeenDowngrade : SeenDowngrade E sarc dgds)
    (HSeenUnlock : SeenUnlock sarc lcks ulcks)
    (LEsarc : ArcsSeen sarc Vp)
    (Subdgds : dgds ⊆ dgds')
    (HeV : match eV.(type) with
           | Upgrade => False
           | Downgrade => length E ∈ dgds' ∨ length E ∈ ainfo'.1.1.2
           | _ => True
           end) :
  map_fold view_join_total Vp sarc' = map_fold view_join_total Vp sarc ⊔ V
  ∧ SeenUpgrade E' warc upds ∧ SeenDowngrade E' sarc' dgds' ∧ SeenUnlock sarc' lcks ulcks ∧ ArcsSeen sarc' Vp.
Proof.
  subst sarc' E'. split_and!.
  - rewrite map_fold_insert_L; [|solve_lat|apply lookup_delete].
    have EQ : view_join_total e ainfo' (map_fold view_join_total Vp (delete e sarc)) =
          (view_join_total e ainfo (map_fold view_join_total Vp (delete e sarc))) ⊔ V.
    { rewrite /view_join_total Hv /=. solve_lat. }
    rewrite EQ. clear EQ. rewrite -map_fold_delete_L; [|solve_lat|done]. solve_lat.
  - unfold SeenUpgrade. intros. destruct (decide (e0 = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H. inversion H. subst eV0. destruct (eV.(type)); try done.
    + rewrite lookup_app_1_ne in H; [|done]. apply HSeenUpgrade in H. done.
  - unfold SeenDowngrade. intros. destruct (decide (e0 = length E)) as [->|NEQ].
    + rewrite lookup_app_1_eq in H. inversion H. subst eV0. destruct (eV.(type)); try done.
      destruct HeV as [IN|IN]; [by left|]. right. exists e,ainfo'. rewrite lookup_insert. done.
    + rewrite lookup_app_1_ne in H; [|done]. apply HSeenDowngrade in H. destruct (eV0.(type)); try done.
      destruct H as [IN|IN]; [by left; set_solver|]. right.
      destruct IN as (e' & ainfo'' & He' & IN). destruct (decide (e' = e)) as [->|NEQ'].
      * rewrite He in He'. inversion He'. subst ainfo''.
        exists e,ainfo'. rewrite lookup_insert. split; [done|]. set_solver.
      * exists e',ainfo''. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
  - unfold SeenUnlock. intros. apply HSeenUnlock in H. destruct H as [H|H]; [by left|]. right.
    destruct H as (e' & ainfo'' & He' & IN). destruct (decide (e' = e)) as [->|NEQ].
    + rewrite He in He'. inversion He'. subst ainfo''.
      exists e,ainfo'. rewrite lookup_insert. split; [done|]. set_solver.
    + exists e',ainfo''. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
  - unfold ArcsSeen. intros. destruct (decide (e0 = e)) as [->|NEQ].
    + rewrite lookup_insert in H. inversion H. subst ainfo0.
      apply LEsarc in He. rewrite Hv. solve_lat.
    + rewrite lookup_insert_ne in H; [|done]. rewrite lookup_delete_ne in H; [|done].
      apply LEsarc in H. done.
Qed.

Lemma strong_arc_persist e eidx eV E omo stlist sdom wdom
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (Heidx : lookup_omo omo eidx = Some e)
    (He : E !! e = Some eV)
    (HeV : (eV.(type) = StrongInit ∨ (∃ e', eV.(type) = Clone e') ∨ eV.(type) = Upgrade))
    (eINdom : e ∈ sdom)
    (VALsarcwarc : ArcsValid2 E sdom wdom) :
  ∀ i st, stlist !! i = Some st → gen_of eidx ≤ i → e ∈ st.1.1.1.
Proof.
  eapply omo_stlist_length in OMO_GOOD as EQlenST.
  destruct eidx.
  { (* [e] cannot be a read-only event since it should be either [StrongInit], [Clone], or [Upgrade] *)
    have [st Hst] : is_Some (stlist !! gen).
    { rewrite lookup_lt_is_Some -EQlenST. apply lookup_omo_lt_Some in Heidx. simpl in Heidx. done. }
    eapply omo_read_op_step in OMO_GOOD as STEP; [|exact Heidx|done|done].
    exfalso. inversion STEP; rewrite EVENT in HeV; des; try done;
    destruct st as [[[? ?] ?] [? ?]]; simpl in *; inversion NST; clear -FRESH H4; set_solver. }

  intros i st Hst LEi. generalize dependent st. induction LEi as [|i]; intros.
  - rewrite lookup_omo_wr_event in Heidx. destruct gen.
    + eapply omo_write_op_init_step in OMO_GOOD as STEP; [|exact Heidx|done|done].
      inversion STEP; rewrite EVENT in HeV; des; try done.
    + have [st' Hst'] : is_Some (stlist !! gen).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. simpl in Hst. lia. }
      replace (S gen) with (gen + 1) in Hst, Heidx by lia.
      eapply omo_write_op_step in OMO_GOOD as STEP; try done.
      inversion STEP; rewrite EVENT in HeV; des; try done; subst st; set_solver-.
  - have [st' Hst'] : is_Some (stlist !! i).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. lia. }
    apply IHLEi in Hst' as eIN.
    have [e' He'] : is_Some (omo_write_op omo !! (S i)).
    { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST. apply lookup_lt_Some in Hst. done. }
    rewrite -lookup_omo_wr_event in He'. eapply lookup_omo_event_valid in He' as HeV'; [|done].
    rewrite lookup_omo_wr_event in He'. destruct HeV' as [eV' HeV'].
    replace (S i) with (i + 1) in He', Hst by lia.
    eapply omo_write_op_step in OMO_GOOD as STEP; try done. inversion STEP; try (subst; set_solver +eIN).
    + apply VALsarcwarc in HeV'. rewrite EVENT in HeV'.
      have NEQ' : e ≠ e'0 by set_solver +eINdom HeV'. subst st. set_solver +eIN NEQ'.
    + apply VALsarcwarc in HeV'. rewrite EVENT in HeV'.
      have NEQ' : e ≠ e'0 by set_solver +eINdom HeV'. rewrite STRONG in eIN. set_solver +eIN NEQ'.
Qed.

Lemma weak_arc_persist e eidx eV E omo stlist sdom wdom
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (Heidx : lookup_omo omo eidx = Some e)
    (He : E !! e = Some eV)
    (HeV : (eV.(type) = StrongInit ∨ eV.(type) = WeakInit ∨ (∃ e', eV.(type) = WeakClone e') ∨ eV.(type) = Downgrade))
    (eINdom : e ∈ wdom)
    (VALsarcwarc : ArcsValid2 E sdom wdom) :
  ∀ i st, stlist !! i = Some st → gen_of eidx ≤ i → e ∈ st.2.1.1.
Proof.
  eapply omo_stlist_length in OMO_GOOD as EQlenST.
  destruct eidx.
  { (* [e] cannot be a read-only event since it should be either [WeakInit], [WeakClone], or [Downgrade] *)
    have [st Hst] : is_Some (stlist !! gen).
    { rewrite lookup_lt_is_Some -EQlenST. apply lookup_omo_lt_Some in Heidx. simpl in Heidx. done. }
    eapply omo_read_op_step in OMO_GOOD as STEP; [|exact Heidx|done|done].
    exfalso. inversion STEP; rewrite EVENT in HeV; des; try done;
    destruct st as [? [[? ?] ?]]; simpl in *; inversion NST; set_solver +FRESH H4. }

  intros i st Hst LEi. generalize dependent st. induction LEi as [|i]; intros.
  - rewrite lookup_omo_wr_event in Heidx. destruct gen.
    + eapply omo_write_op_init_step in OMO_GOOD as STEP; [|exact Heidx|done|done].
      inversion STEP; rewrite EVENT in HeV; des; try done.
    + have [st' Hst'] : is_Some (stlist !! gen).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. simpl in Hst. lia. }
      replace (S gen) with (gen + 1) in Hst, Heidx by lia.
      eapply omo_write_op_step in OMO_GOOD as STEP; try done.
      inversion STEP; rewrite EVENT in HeV; des; try done; subst st; set_solver-.
  - have [st' Hst'] : is_Some (stlist !! i).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. lia. }
    apply IHLEi in Hst' as eIN.
    have [e' He'] : is_Some (omo_write_op omo !! (S i)).
    { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST. apply lookup_lt_Some in Hst. done. }
    rewrite -lookup_omo_wr_event in He'. eapply lookup_omo_event_valid in He' as HeV'; [|done].
    rewrite lookup_omo_wr_event in He'. destruct HeV' as [eV' HeV'].
    replace (S i) with (i + 1) in He', Hst by lia.
    eapply omo_write_op_step in OMO_GOOD as STEP; try done. inversion STEP; try (subst; set_solver +eIN).
    + apply VALsarcwarc in HeV'. rewrite EVENT in HeV'.
      have NEQ' : e ≠ e'0 by set_solver +eINdom HeV'. subst st. set_solver +eIN NEQ'.
    + apply VALsarcwarc in HeV'. rewrite EVENT in HeV'.
      have NEQ' : e ≠ e'0 by set_solver +eINdom HeV'. rewrite WEAK in eIN. set_solver +eIN NEQ'.
Qed.

Lemma weak_state_valid E omo stlist i st
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (Hst : stlist !! i = Some st) :
  ∀ e, e ∈ st.2.1.1 → e < length E.
Proof.
  apply omo_stlist_length in OMO_GOOD as EQlenST.
  generalize dependent st. induction i; intros.
  - have [ew Hew] : is_Some (omo_write_op omo !! 0).
    { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST. apply lookup_lt_Some in Hst. done. }
    rewrite -lookup_omo_wr_event in Hew.
    eapply lookup_omo_event_valid in Hew as HeVw; [|done]. destruct HeVw as [eVw HeVw].
    rewrite lookup_omo_wr_event in Hew.
    eapply omo_write_op_init_step in OMO_GOOD as STEP; try done. apply lookup_lt_Some in HeVw.
    inversion STEP; subst st; simpl in *; try done; (have EQ : e = ew by set_solver); subst e; done.
  - have [st' Hst'] : is_Some (stlist !! i).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hst. lia. }
    have [ew Hew] : is_Some (omo_write_op omo !! (S i)).
    { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST. apply lookup_lt_Some in Hst. done. }
    rewrite -lookup_omo_wr_event in Hew.
    eapply lookup_omo_event_valid in Hew as HeVw; [|done]. destruct HeVw as [eVw HeVw].
    rewrite lookup_omo_wr_event in Hew. replace (S i) with (i + 1) in Hew,Hst by lia.
    eapply omo_write_op_step in OMO_GOOD as STEP; try done. apply lookup_lt_Some in HeVw as LTew.
    specialize (IHi _ Hst').

    inversion STEP; subst; simpl in *; try (by apply IHi);
    try ((have [CASE|CASE] : e ∈ st'.2.1.1 ∨ e = ew by set_solver); [by apply IHi|by subst e]).
    + rewrite elem_of_singleton in H. subst e. done.
    + rewrite elem_of_singleton in H. subst e. done.
Qed.

Lemma OmoSnap_update γg γs γs' q E omo stlist pst nst stlist' eV e gen st eidx' (E' := E ++ [eV]) (omo' := omo_insert_w omo (gen + 1) (length E) []) (stlist'' := take (gen + 1) stlist ++ nst :: stlist') :
  e ≠ length E →
  gen < length omo →
  (∀ i stp stn, stlist !! (gen + 1 + i) = Some stp → stlist' !! i = Some stn → stn.1 = stp.1) →
  lookup_omo omo' eidx' = Some e →
  interp_omo E' ((length E, []) :: drop (gen + 1) omo) pst (nst :: stlist') →
  length omo = length stlist →
  OmoAuth γg γs' q E' omo' stlist'' _ -∗
  OmoSnap γg γs e st -∗
  OmoSnapStates γg γs omo stlist -∗
  ∃ st', OmoSnap γg γs' e st' ∗ ⌜ st.1 = st'.1 ⌝.
Proof.
  iIntros "%NEe %LTgen %Hstlist' %Heidx' %Hgengood %EQlenST M● #e↪st #ST◯".
  iDestruct (OmoAuth_wf with "M●") as %[OMO_GOOD _].
  apply interp_omo_length in Hgengood as EQlenST'.
  have EQlen1 : length (take (gen + 1) (omo_write_op omo)) = gen + 1.
  { rewrite take_length Nat.min_l; [done|]. rewrite -omo_write_op_length. lia. }

  destruct (decide (eidx' = wr_event (gen + 1))) as [->|NEQ].
  { subst omo'. rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r in Heidx'; [|lia].
    rewrite EQlen1 in Heidx'. replace (gen + 1 - (gen + 1)) with 0 in Heidx' by lia. by inversion Heidx'. }

  eapply lookup_omo_before_insert_w in Heidx' as Heidx; [|done|lia].
  destruct Heidx as [eidx [Heidx CASE]].

  iDestruct (OmoSnapStates_OmoSnap with "ST◯ e↪st") as %Hst; [done|].
  have EQlenSgen1 : length (take (gen + 1) stlist) = gen + 1.
  { rewrite take_length Nat.min_l; [done|]. rewrite -EQlenST. apply lookup_omo_lt_Some in Heidx. lia. }

  destruct (le_lt_dec (gen + 1) (gen_of eidx')) as [LE|LT].
  - rewrite decide_False in CASE; [|lia].
    destruct CASE as (LTSgen & EQgen' & EQeidx).
    replace (gen_of eidx) with (gen + 1 + (gen_of eidx - 1 - gen)) in Hst by lia.
    have [st' Hst'] : is_Some (stlist' !! (gen_of eidx - 1 - gen)).
    { rewrite lookup_lt_is_Some. inversion EQlenST'.
      rewrite drop_length. apply lookup_omo_lt_Some in Heidx. lia. }
    specialize (Hstlist' _ _ _ Hst Hst').
    iDestruct (OmoSnap_get _ _ _ _ _ _ _ eidx' (gen_of eidx') with "M●") as "#e↪st'"; [|done|done|].
    { rewrite lookup_app_r; [|lia]. rewrite EQlenSgen1 lookup_cons.
      replace (gen_of eidx' - (gen + 1)) with (S (gen_of eidx - 1 - gen)) by lia. done. }
    iExists st'. iFrame "e↪st'". rewrite Hstlist'. done.
  - rewrite decide_True in CASE; [|done]. subst eidx'.
    iDestruct (OmoSnap_get _ _ _ _ _ _ _ eidx (gen_of eidx) with "M●") as "#e↪st'"; [|done|done|].
    { rewrite lookup_app_l; [|lia]. rewrite lookup_take_Some. done. }
    iExists st. iFrame "e↪st'". done.
Qed.

Lemma weak_arc_insert_gen_good E omo stlist eVop gen st (E' := E ++ [eVop]) (opId := length E) (nst := (st.1, (st.2.1.1 ∪ {[opId]}, st.2.1.2, st.2.2)))
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (Hst : stlist !! gen = Some st)
    (STEP : step opId eVop st nst)
    (HInitWrite : omo_write_op omo !! 0 = Some 0)
    (HAlive : ArcAlive E) :
  ∃ stlist', interp_omo E' ((opId, []) :: drop (gen + 1) omo) st (nst :: stlist')
      ∧ (∀ i stp stn, stlist !! (gen + 1 + i)%nat = Some stp → stlist' !! i = Some stn → stn = (stp.1, (stp.2.1.1 ∪ {[opId]}, stp.2.1.2, stp.2.2))).
Proof.
  apply omo_stlist_length in OMO_GOOD as EQlenST.

  have H : ∀ len, ∃ stlist', interp_omo E' ((opId, []) :: take len (drop (gen + 1) omo)) st (nst :: stlist')
      ∧ (∀ i stp stn, stlist !! (gen + 1 + i)%nat = Some stp → stlist' !! i = Some stn → stn = (stp.1, (stp.2.1.1 ∪ {[opId]}, stp.2.1.2, stp.2.2))); last first.
  { specialize (H (length (drop (gen + 1) omo))). rewrite take_ge in H; [|done]. done. }

  intros. induction len.
  - exists []. split; [|done].
    rewrite take_0 -(app_nil_l [(opId, [])]) -(app_nil_l [nst]).
    apply (interp_omo_snoc _ _ _ eVop _ _ st). split_and!; try done; [by rewrite lookup_app_1_eq|by apply interp_omo_nil].
  - destruct IHlen as (stlist' & GEN_GOOD & Hstlist').
    destruct (le_lt_dec (length (drop (gen + 1) omo)) len) as [LE|LT].
    { rewrite take_ge in GEN_GOOD; [|done]. rewrite take_ge; [|lia]. by exists stlist'. }
    rewrite -lookup_lt_is_Some in LT. destruct LT as [[e' es'] Hlen].
    erewrite take_S_r; [|done].

    have [stlen Hstlen] : is_Some (stlist !! ((gen + len) + 1)).
    { rewrite lookup_lt_is_Some -EQlenST. apply lookup_lt_Some in Hlen. rewrite drop_length in Hlen. lia. }
    set nstlen := (stlen.1, (stlen.2.1.1 ∪ {[opId]}, stlen.2.1.2, stlen.2.2)).

    have [stlen' Hstlen'] : is_Some (stlist !! (gen + len)).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstlen. lia. }
    set nstlen' : arc_state := (stlen'.1, (stlen'.2.1.1 ∪ {[opId]}, stlen'.2.1.2, stlen'.2.2)).

    apply interp_omo_length in GEN_GOOD as EQlenST'. simpl in EQlenST'.
    inversion EQlenST'. rename H0 into EQlenST''.
    rewrite take_length Nat.min_l in EQlenST''; [|by apply lookup_lt_Some in Hlen; lia].

    have Hst' : last (nst :: stlist') = Some nstlen'.
    { destruct len.
      - destruct stlist'; [|done]. simpl. rewrite Nat.add_0_r Hst in Hstlen'. inversion Hstlen'. subst stlen'. done.
      - have [st' Hst'] : is_Some (stlist' !! len) by rewrite lookup_lt_is_Some; lia.
        replace (gen + S len) with (gen + 1 + len) in Hstlen' by lia.
        specialize (Hstlist' _ _ _ Hstlen' Hst').
        rewrite last_cons last_lookup- EQlenST'' /= Hst' Hstlist'. done. }

    have He' : lookup_omo omo (wr_event (gen + 1 + len)) = Some e'.
    { rewrite lookup_drop in Hlen. by rewrite lookup_omo_wr_event /omo_write_op list_lookup_fmap Hlen. }
    have [eV' HeV'] : is_Some (E !! e') by eapply lookup_omo_event_valid.
    apply lookup_lt_Some in HeV' as LTe'.

    exists (stlist' ++ [nstlen]). split.
    + replace ((opId, []) :: take len (drop (gen + 1) omo) ++ [(e', es')]) with
        (((opId, []) :: take len (drop (gen + 1) omo)) ++ [(e', es')]); [|by clear; simplify_list_eq].
      replace (nst :: stlist' ++ [nstlen]) with ((nst :: stlist') ++ [nstlen]); [|by clear; simplify_list_eq].
      eapply interp_omo_snoc. split_and!; try done.
      * rewrite lookup_app_l; [done|]. done.
      * rewrite lookup_omo_wr_event in He'. replace (gen + 1 + len) with ((gen + len) + 1) in He' by lia.
        eapply (omo_write_op_step _ _ _ _ _ _ stlen' stlen) in OMO_GOOD as STEP'; try done. inversion STEP'.
        -- subst e'. rewrite -!lookup_omo_wr_event in He',HInitWrite.
            specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD He' HInitWrite) as H. inversion H. lia.
        -- subst e'. rewrite -!lookup_omo_wr_event in He',HInitWrite.
            specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD He' HInitWrite) as H. inversion H. lia.
        -- eapply arc_step_Clone; try done. subst. done.
        -- eapply arc_step_WeakClone; [done|done|..].
            ++ subst nstlen'. simpl. set_solver +IDVAL.
            ++ subst nstlen'. simpl. unfold not. intros. have EQ : e' = opId; [set_solver +FRESH H3|rewrite EQ in LTe'; lia].
            ++ subst nstlen' nstlen. rewrite NST /=.
               replace (stlen'.2.1.1 ∪ {[e']} ∪ {[opId]}) with (stlen'.2.1.1 ∪ {[opId]} ∪ {[e']}); [done|set_solver-].
        -- eapply arc_step_Downgrade; [done|done|..].
            ++ subst nstlen'. simpl. unfold not. intros. done.
            ++ subst nstlen' nstlen. simpl in *. have NEQ : e' ≠ opId by lia. set_solver +FRESH NEQ.
            ++ subst nstlen' nstlen. rewrite NST /=.
               replace (stlen'.2.1.1 ∪ {[e']} ∪ {[opId]}) with (stlen'.2.1.1 ∪ {[opId]} ∪ {[e']}); [done|set_solver-].
        -- eapply arc_step_Upgrade; [done|done|done|done|]. subst nstlen nstlen'. rewrite NST /=. done.
        -- subst nstlen' nstlen. rewrite H2 /=. by eapply arc_step_UpgradeFail.
        -- eapply arc_step_WeakDrop; [done|done|..].
            ++ subst nstlen'. set_solver +STRICT.
            ++ subst nstlen nstlen'. rewrite NST /=. destruct (decide (e'0 = opId)) as [->|NEQ].
              ** specialize (weak_state_valid _ _ _ _ _ OMO_GOOD Hstlen') as VAL.
                  have IN : opId ∈ stlen'.2.1.1; [set_solver +STRICT|apply VAL in IN; lia].
              ** replace (stlen'.2.1.1 ∖ {[e'0]} ∪ {[opId]}) with ((stlen'.2.1.1 ∪ {[opId]}) ∖ {[e'0]}); [done|set_solver +NEQ].
        -- rewrite /ArcAlive Forall_lookup in HAlive. apply HAlive in HeV'. by rewrite EVENT in HeV'.
        -- eapply arc_step_StrongDrop; try done. subst nstlen' nstlen. rewrite NST /=. done.
        -- eapply arc_step_StrongDrop_last; try done. subst nstlen nstlen'. rewrite NST /=. done.
        -- subst nstlen' nstlen. rewrite H2 /=. eapply arc_step_UnwrapFail; try done.
        -- rewrite /ArcAlive Forall_lookup in HAlive. apply HAlive in HeV'. by rewrite EVENT in HeV'.
      * rewrite lookup_drop in Hlen.
        eapply omo_gen_info in OMO_GOOD as (?&?&?&?&?&?&?&?& RO); [|exact Hlen].
        rewrite Forall_lookup. intros. rewrite Forall_lookup in RO. apply RO in H4.
        destruct H4 as (eV'' & HeV'' & STEP' & LT).
        replace (gen + len + 1) with (gen + 1 + len) in Hstlen by lia.
        rewrite Hstlen in H2. inversion H2. subst x1.
        exists eV''. split_and!; try done.
        { rewrite lookup_app_l; [done|]. apply lookup_lt_Some in HeV''. done. }
        inversion STEP';
        try (destruct stlen as [[[? ?] ?] [[? ?] ?]]; simpl in *; inversion NST; set_solver +FRESH H9);
        try (destruct stlen as [[[? ?] ?] [[? ?] ?]]; simpl in *; inversion NST; subst; set_solver +H9).
        -- eapply arc_step_UpgradeFail; try done.
        -- destruct stlen as [[[? ?] ?] [[? ?] ?]]. simpl in *. inversion NST. set_solver +STRICT H9.
        -- destruct stlen as [[[? ?] ?] [[? ?] ?]]. simpl in *. inversion NST. subst. set_solver +STRICT H9.
        -- eapply arc_step_UnwrapFail; try done.
        -- rewrite /ArcAlive Forall_lookup in HAlive. apply HAlive in HeV''. by rewrite EVENT in HeV''.
    + intros. destruct (decide (i = len)) as [->|NEQ].
      * rewrite EQlenST'' lookup_app_1_eq in H0. inversion H0. subst stn.
        replace (gen + len + 1) with (gen + 1 + len) in Hstlen by lia.
        rewrite Hstlen in H. inversion H. subst stp. done.
      * rewrite lookup_app_1_ne in H0; [|by rewrite -EQlenST'']. eapply Hstlist'; try done.
Qed.

Lemma weak_arc_delete_gen_good E omo stlist eVop gen st e V lV (E' := E ++ [eVop]) (opId := length E) (nst := (st.1, (st.2.1.1 ∖ {[e]}, st.2.1.2 ⊔ V, st.2.2 ∪ lV)))
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (Hst : stlist !! gen = Some st)
    (STEP : step opId eVop st nst)
    (HInitWrite : omo_write_op omo !! 0 = Some 0)
    (SSub : ∀ i st, stlist !! i = Some st → gen ≤ i → {[e]} ⊂ st.2.1.1)
    (NoWeakClone : ∀ e' eidx' eV', lookup_omo omo eidx' = Some e' → E !! e' = Some eV' → gen < gen_of eidx' → eV'.(type) ≠ WeakClone e)
    (HAlive : ArcAlive E) :
  ∃ stlist', interp_omo E' ((opId, []) :: drop (gen + 1) omo) st (nst :: stlist')
      ∧ (∀ i stp stn, stlist !! (gen + 1 + i)%nat = Some stp → stlist' !! i = Some stn → stn = (stp.1, (stp.2.1.1 ∖ {[e]}, stp.2.1.2 ⊔ V, stp.2.2 ∪ lV))).
Proof.
  apply omo_stlist_length in OMO_GOOD as EQlenST.

  have H : ∀ len, ∃ stlist', interp_omo E' ((opId, []) :: take len (drop (gen + 1) omo)) st (nst :: stlist')
      ∧ (∀ i stp stn, stlist !! (gen + 1 + i)%nat = Some stp → stlist' !! i = Some stn
            → stn = (stp.1, (stp.2.1.1 ∖ {[e]}, stp.2.1.2 ⊔ V, stp.2.2 ∪ lV))); last first.
  { specialize (H (length (drop (gen + 1) omo))). rewrite take_ge in H; [|done]. done. }

  intros. induction len.
  - exists []. split; [|done]. rewrite take_0 -(app_nil_l [(opId, [])]) -(app_nil_l [nst]).
    apply (interp_omo_snoc _ _ _ eVop _ _ st). split_and!; try done; [by rewrite lookup_app_1_eq|by apply interp_omo_nil].
  - destruct IHlen as (stlist' & GEN_GOOD & Hstlist').
    destruct (le_lt_dec (length (drop (gen + 1) omo)) len) as [LE|LT].
    { rewrite take_ge in GEN_GOOD; [|done]. rewrite take_ge; [|lia]. by exists stlist'. }
    rewrite -lookup_lt_is_Some in LT. destruct LT as [[e' es'] Hlen]. erewrite take_S_r; [|done].

    have [stlen Hstlen] : is_Some (stlist !! ((gen + len) + 1)).
    { rewrite lookup_lt_is_Some -EQlenST. apply lookup_lt_Some in Hlen. rewrite drop_length in Hlen. lia. }
    set nstlen := (stlen.1, (stlen.2.1.1 ∖ {[e]}, stlen.2.1.2 ⊔ V, stlen.2.2 ∪ lV)).

    have [stlen' Hstlen'] : is_Some (stlist !! (gen + len)).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hstlen. lia. }
    have eIN : e ∈ stlen'.2.1.1 by apply SSub in Hstlen'; [|lia]; set_solver +Hstlen'.
    set nstlen' : arc_state := (stlen'.1, (stlen'.2.1.1 ∖ {[e]}, stlen'.2.1.2 ⊔ V, stlen'.2.2 ∪ lV)).

    apply interp_omo_length in GEN_GOOD as EQlenST'. simpl in EQlenST'.
    inversion EQlenST'. rename H0 into EQlenST''.
    rewrite take_length Nat.min_l in EQlenST''; [|by apply lookup_lt_Some in Hlen; lia].

    have Hst' : last (nst :: stlist') = Some nstlen'.
    { destruct len.
      - destruct stlist'; [|done]. simpl. rewrite Nat.add_0_r Hst in Hstlen'. inversion Hstlen'. subst stlen'. done.
      - have [st' Hst'] : is_Some (stlist' !! len) by rewrite lookup_lt_is_Some; lia.
        replace (gen + S len) with (gen + 1 + len) in Hstlen' by lia.
        specialize (Hstlist' _ _ _ Hstlen' Hst').
        rewrite last_cons last_lookup- EQlenST'' /= Hst' Hstlist'. done. }

    have He' : lookup_omo omo (wr_event (gen + 1 + len)) = Some e'.
    { rewrite lookup_drop in Hlen. by rewrite lookup_omo_wr_event /omo_write_op list_lookup_fmap Hlen. }
    have [eV' HeV'] : is_Some (E !! e') by eapply lookup_omo_event_valid.
    apply lookup_lt_Some in HeV' as LTe'.

    exists (stlist' ++ [nstlen]). split.
    + replace ((opId, []) :: take len (drop (gen + 1) omo) ++ [(e', es')]) with
        (((opId, []) :: take len (drop (gen + 1) omo)) ++ [(e', es')]); [|by clear; simplify_list_eq].
      replace (nst :: stlist' ++ [nstlen]) with ((nst :: stlist') ++ [nstlen]); [|by clear; simplify_list_eq].
      eapply interp_omo_snoc. split_and!; try done.
      * rewrite lookup_app_l; [done|]. done.
      * rewrite lookup_omo_wr_event in He'. replace (gen + 1 + len) with ((gen + len) + 1) in He' by lia.
        eapply (omo_write_op_step _ _ _ _ _ _ stlen' stlen) in OMO_GOOD as STEP'; try done. inversion STEP'.
        -- subst e'. rewrite -!lookup_omo_wr_event in He',HInitWrite.
           specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD He' HInitWrite) as H. inversion H. lia.
        -- subst e'. rewrite -!lookup_omo_wr_event in He',HInitWrite.
           specialize (lookup_omo_inj _ _ _ _ _ _ OMO_GOOD He' HInitWrite) as H. inversion H. lia.
        -- eapply arc_step_Clone; try done. subst. simpl. done.
        -- eapply arc_step_WeakClone; [done|done|..].
            ++ subst nstlen'. simpl. destruct (decide (e'0 = e)) as [->|NEQ]; [|set_solver +IDVAL NEQ].
               rewrite -lookup_omo_wr_event in He'. eapply NoWeakClone in He'; try done. simpl. lia.
            ++ subst nstlen'. simpl. unfold not. intros. have EQ : e' = opId; [set_solver +FRESH H3|rewrite EQ in LTe'; lia].
            ++ subst nstlen' nstlen. rewrite NST /=. have NEQ : e' ≠ e by set_solver +FRESH eIN.
               replace ((stlen'.2.1.1 ∪ {[e']}) ∖ {[e]}) with (stlen'.2.1.1 ∖ {[e]} ∪ {[e']}); [done|set_solver +NEQ].
        -- eapply arc_step_Downgrade; [done|done|..].
            ++ subst nstlen'. simpl. unfold not. intros. done.
            ++ subst nstlen' nstlen. simpl in *. set_solver +FRESH.
            ++ subst nstlen' nstlen. rewrite NST /=. have NEQ : e' ≠ e by set_solver +FRESH eIN.
               replace ((stlen'.2.1.1 ∪ {[e']}) ∖ {[e]}) with (stlen'.2.1.1 ∖ {[e]} ∪ {[e']}); [done|set_solver +NEQ].
        -- eapply arc_step_Upgrade; [done|done|done|done|]. subst nstlen nstlen'. rewrite NST /=. done.
        -- subst nstlen' nstlen. rewrite H2 /=. by eapply arc_step_UpgradeFail.
        -- eapply arc_step_WeakDrop; [done|done|..].
            ++ subst nstlen'. simpl. apply SSub in Hstlen; [|lia]. rewrite NST /= in Hstlen.
               destruct (decide (e'0 = e)) as [->|NEQ]; [set_solver +Hstlen|].
               have e'0IN' : e'0 ∈ stlen'.2.1.1 ∖ {[e]} by set_solver +STRICT NEQ.
               destruct (decide (stlen'.2.1.1 ∖ {[e]} = {[e'0]})) as [EQ'|NEQ']; [|set_solver +e'0IN' NEQ'].
               have EQ'' : stlen'.2.1.1 = {[e; e'0]}.
               { apply set_eq. intros. split; intros.
                 - destruct (decide (x = e)) as [->|NEQx]; [set_solver-|].
                   have xIN : x ∈ stlen'.2.1.1 ∖ {[e]} by set_solver +H3 NEQx.
                   rewrite EQ' elem_of_singleton in xIN. subst x. set_solver-.
                 - have [EQx|EQx] : x = e ∨ x = e'0; [set_solver +H3|by subst x|by subst x; set_solver +e'0IN']. }
               rewrite EQ'' in Hstlen. set_solver +Hstlen.
            ++ subst nstlen nstlen'. rewrite NST /=. destruct (decide (e'0 = opId)) as [->|NEQ].
              ** specialize (weak_state_valid _ _ _ _ _ OMO_GOOD Hstlen') as VAL.
                  have IN : opId ∈ stlen'.2.1.1; [set_solver +STRICT|apply VAL in IN; lia].
              ** replace (stlen'.2.1.1 ∖ {[e'0]} ∖ {[e]}) with ((stlen'.2.1.1 ∖ {[e]}) ∖ {[e'0]}); [|set_solver-].
                 replace ((stlen'.2.1.2 ⊔ eV'.(sync)) ⊔ V) with ((stlen'.2.1.2 ⊔ V) ⊔ eV'.(sync)) by solve_lat.
                 replace (stlen'.2.2 ∪ eV'.(eview) ∪ lV) with (stlen'.2.2 ∪ lV ∪ eV'.(eview)) by set_solver-. done.
        -- rewrite /ArcAlive Forall_lookup in HAlive. apply HAlive in HeV'. by rewrite EVENT in HeV'.
        -- eapply arc_step_StrongDrop; try done. subst nstlen' nstlen. rewrite NST /=. done.
        -- eapply arc_step_StrongDrop_last; try done. subst nstlen nstlen'. rewrite NST /=. done.
        -- subst nstlen' nstlen. rewrite H2 /=. eapply arc_step_UnwrapFail; try done.
        -- rewrite /ArcAlive Forall_lookup in HAlive. apply HAlive in HeV'. by rewrite EVENT in HeV'.
      * rewrite lookup_drop in Hlen.
        eapply omo_gen_info in OMO_GOOD as (?&?&?&?&?&?&?&?& RO); [|exact Hlen].
        rewrite Forall_lookup. intros. rewrite Forall_lookup in RO. apply RO in H4.
        destruct H4 as (eV'' & HeV'' & STEP' & LT).
        replace (gen + len + 1) with (gen + 1 + len) in Hstlen by lia.
        rewrite Hstlen in H2. inversion H2. subst x1.
        exists eV''. split_and!; try done.
        { rewrite lookup_app_l; [done|]. apply lookup_lt_Some in HeV''. done. }
        inversion STEP';
        try (destruct stlen as [[[? ?] ?] [[? ?] ?]]; simpl in *; inversion NST; set_solver +FRESH H9);
        try (destruct stlen as [[[? ?] ?] [[? ?] ?]]; simpl in *; inversion NST; subst; set_solver +H9).
        -- eapply arc_step_UpgradeFail; try done.
        -- destruct stlen as [[[? ?] ?] [[? ?] ?]]. simpl in *. inversion NST. set_solver +STRICT H9.
        -- destruct stlen as [[[? ?] ?] [[? ?] ?]]. simpl in *. inversion NST. subst. set_solver +STRICT H9.
        -- eapply arc_step_UnwrapFail; try done.
        -- rewrite /ArcAlive Forall_lookup in HAlive. apply HAlive in HeV''. by rewrite EVENT in HeV''.
    + intros. destruct (decide (i = len)) as [->|NEQ].
      * rewrite EQlenST'' lookup_app_1_eq in H0. inversion H0. subst stn.
        replace (gen + len + 1) with (gen + 1 + len) in Hstlen by lia.
        rewrite Hstlen in H. inversion H. subst stp. done.
      * rewrite lookup_app_1_ne in H0; [|by rewrite -EQlenST'']. eapply Hstlist'; try done.
Qed.

Lemma SeenPrevStrong_after_weak_event e M eidx γg γs γs' γes γss γew γsw γm E Es Ew omo omos omow stlist mos mow Mono eVop Vbs Ms nst stlist' l ewn (opId := length E) :
  e ∈ M →
  lookup_omo omo eidx = Some e →
  is_Some (E !! e) →
  OmoHbToken γg γs' (E ++ [eVop]) (omo_insert_w omo (gen_of eidx + 1) (length E) []) (take (gen_of eidx + 1) stlist ++ nst :: stlist') opId _ -∗
  OmoAuth γes γss (1/2)%Qp Es omos mos _ -∗
  OmoAuth γew γsw (1/2)%Qp Ew omow mow _ -∗
  @{Vbs} append_only_loc l γes ∅ cas_only -∗
  CWMono γg γes γm Mono -∗
  @{eVop.(sync)} OmoEview γes Ms -∗
  HbIncluded γg γes M Ms NonPersist -∗
  AllEvents γg γes γm E (omo_write_op omos) -∗
  AllStrongs γg γes γs γss γm (omo_write_op omos) -∗
  OmoEinfo γg opId eVop -∗
  OmoCW γg γew opId ewn
  ==∗
  SeenPrevStrong γg γes (omo_write_op omos) opId ∗
  OmoAuth γg γs' 1%Qp (E ++ [eVop]) (omo_insert_w omo (gen_of eidx + 1) (length E) []) (take (gen_of eidx + 1) stlist ++ nst :: stlist') _ ∗
  OmoAuth γes γss (1 / 2) Es omos mos _ ∗
  OmoAuth γew γsw (1 / 2) Ew omow mow _ ∗
  @{Vbs} append_only_loc l γes ∅ cas_only ∗
  CWMono γg γes γm Mono ∗
  HbIncluded γg γes M Ms NonPersist.
Proof.
  iIntros "%eM %Heidx %He M● Ms● Mw● omos↦ Hγm #⊒Ms M⊢Ms #AllEvents #AllStrongs #opId✓eVop #opId↦ewn".
  destruct He as [eV HeV].
  iDestruct (big_sepL_lookup with "AllEvents") as "eInner"; [exact HeV|].

  have EQlenWR : length (take (gen_of eidx + 1) (omo_write_op omo)) = gen_of eidx + 1.
  { rewrite take_length Nat.min_l; [done|]. rewrite -omo_write_op_length. apply lookup_omo_lt_Some in Heidx. lia. }
  have EQlenRO : length (take (gen_of eidx + 1) (omo_read_op omo)) = gen_of eidx + 1.
  { rewrite take_length Nat.min_l; [done|]. rewrite -omo_read_op_length. apply lookup_omo_lt_Some in Heidx. lia. }

  have Heidxn : lookup_omo (omo_insert_w omo (gen_of eidx + 1) (length E) []) eidx = Some e.
  { destruct eidx.
    - have LTgen : gen < length (take (gen + 1) (omo_read_op omo)).
      { rewrite take_length -omo_read_op_length Nat.min_l; [lia|]. apply lookup_omo_lt_Some in Heidx. simpl in Heidx. lia. }
      rewrite lookup_omo_ro_event omo_insert_w_read_op /= lookup_app_l; [|done].
      rewrite lookup_omo_ro_event -(take_drop (gen + 1) (omo_read_op omo)) lookup_app_l in Heidx; [|done]. done.
    - have LTgen : gen < length (take (gen + 1) (omo_write_op omo)).
      { rewrite take_length -omo_write_op_length Nat.min_l; [lia|]. apply lookup_omo_lt_Some in Heidx. simpl in Heidx. lia. }
      rewrite lookup_omo_wr_event omo_insert_w_write_op /= lookup_app_l; [|done].
      rewrite lookup_omo_wr_event -(take_drop (gen + 1) (omo_write_op omo)) lookup_app_l in Heidx; [|done]. done. }
  have HopId : lookup_omo (omo_insert_w omo (gen_of eidx + 1) (length E) []) (wr_event (gen_of eidx + 1)) = Some opId.
  { rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r; [|lia].
    rewrite EQlenWR. replace (gen_of eidx + 1 - (gen_of eidx + 1)) with 0 by lia. simpl. done. }

    iAssert (OmoLe γg e opId)%I with "[-]" as "#e≤opId".
    { iDestruct (OmoHbToken_finish with "M●") as "M●".
      iApply (OmoLe_get _ _ _ _ _ _ eidx (wr_event (gen_of eidx + 1)) with "M●"); [done|..|simpl; lia].
      rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r; [|lia]. rewrite EQlenWR.
      replace (gen_of eidx + 1 - (gen_of eidx + 1)) with 0 by lia. simpl. done. }

    iAssert ( (∃ es, OmoCW γg γes e es ∗ OmoHb γg γes e es ∗ CWMonoValid γm e)
            ∨ SeenPrevStrong γg γes (omo_write_op omos) e)%I with "[]" as "[(%es & e↦es & e⊒es & MONO✓e)|[CASE|CASE]]".
    { destruct (eV.(type)); try (iLeft; iFrame "eInner"); try (iRight; iFrame "eInner"). }
    - iDestruct (OmoAuth_OmoCW_r' with "Ms● e↦es") as %[eidxs Heidxs].
      have [es' Hes'] : is_Some (lookup_omo omos (wr_event (gen_of eidxs))).
      { rewrite lookup_omo_wr_event lookup_lt_is_Some -omo_write_op_length. apply lookup_omo_lt_Some in Heidxs. done. }
      iDestruct (OmoEq_get with "Ms●") as "#es'=es"; [exact Hes'|exact Heidxs|done|].
      iDestruct (big_sepL_lookup with "AllStrongs") as (e' ? eVs') "(e'↦es' & _ & _ & es'✓eVs' & MONO✓e' & _)";
        [rewrite lookup_omo_wr_event in Hes'; exact Hes'|]. clear st.
      iDestruct (OmoLe_get_from_Eq with "es'=es") as "es'≤es".
      iDestruct (CWMono_acc with "Hγm MONO✓e' MONO✓e e'↦es' e↦es es'≤es") as "#e'≤e".
      iDestruct (OmoLe_trans with "e'≤e e≤opId") as "e'≤opId".

      iDestruct (OmoHb_HbIncluded with "e⊒es M⊢Ms") as %esMs; [done|].
      iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ es Ms with "M● [] opId✓eVop") as "[M● #opId⊒es]"; [done|iFrame "⊒Ms"|].
      iDestruct (OmoHbToken_finish with "M●") as "M●".

      destruct (decide (gen_of eidxs = length omos - 1)) as [EQgens|NEQgens].
      + iModIntro. iFrame "M● Ms● Mw● omos↦ Hγm M⊢Ms". iLeft. iExists e',es',es. iFrame "e'≤opId es'=es opId⊒es e'↦es'". iPureIntro.
        rewrite last_lookup -omo_write_op_length. replace (Init.Nat.pred (length omos)) with (gen_of eidxs) by lia.
        rewrite lookup_omo_wr_event in Hes'. done.
      + have [es'' Hes''] : is_Some (lookup_omo omos (wr_event (S (gen_of eidxs)))).
        { rewrite lookup_omo_wr_event lookup_lt_is_Some. rewrite lookup_omo_wr_event in Hes'. apply lookup_lt_Some in Hes'.
          rewrite omo_write_op_length in NEQgens. lia. }
        iDestruct (big_sepL_lookup with "AllStrongs") as (e'' st'' eVs'') "(e''↦es'' & _ & _ & es''✓eVs'' & MONO✓e'' & _ & Hgen)";
          [rewrite lookup_omo_wr_event in Hes''; exact Hes''|].
        iDestruct "Hgen" as (omos' e''' es''' eV'' eVs''' st''') "(Ms◯ & e'''↦es''' & _ & _ & _ & e'<e'' & [%Hes''' _])".
        iDestruct (OmoAuth_OmoSnapOmo with "Ms● Ms◯") as %PREFIXomos.
        replace (S (gen_of eidxs) - 1) with (gen_of eidxs) in Hes''' by lia.
        rewrite -lookup_omo_wr_event in Hes'''. eapply omo_prefix_lookup_Some in Hes'''; [|done].
        rewrite Hes' in Hes'''. inversion Hes'''. subst es'''. clear Hes'''.

        iDestruct (OmoCW_agree_2 with "e'↦es' e'''↦es'''") as %[_ <-].
        iDestruct (OmoEq_sym with "es'=es") as "es=es'".
        iDestruct (OmoLe_get_from_Eq with "es=es'") as "es≤es'".
        iDestruct (CWMono_acc with "Hγm MONO✓e MONO✓e' e↦es e'↦es' es≤es'") as "#e≤e'".
        iDestruct (OmoLe_Lt_trans with "e≤e' e'<e''") as "#e<e''".
        iDestruct (OmoAuth_OmoCW_l' with "M● e''↦es''") as %[eidx'' Heidx''].
        iDestruct (OmoLt_Lt with "M● e<e''") as %LTgen1; [done|done|].
        destruct (le_lt_dec (gen_of eidx'') (gen_of eidx + 1)) as [LEgen2|LTgen2].
        { have EQgen : gen_of eidx'' = gen_of eidx + 1 by lia. destruct eidx''; simpl in EQgen; subst gen.
          - rewrite lookup_omo_ro_event omo_insert_w_read_op lookup_app_r in Heidx''; [|lia].
            rewrite EQlenRO in Heidx''. replace (gen_of eidx + 1 - (gen_of eidx + 1)) with 0 in Heidx'' by lia. simpl in Heidx''. done.
          - rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r in Heidx''; [|lia].
            rewrite EQlenWR in Heidx''. replace (gen_of eidx + 1 - (gen_of eidx + 1)) with 0 in Heidx'' by lia. inversion Heidx''. subst e''.
            iDestruct (OmoCW_agree_1 with "opId↦ewn e''↦es''") as %[-> _].
            iDestruct (OmoAuth_agree with "Ms● Mw●") as %(-> & -> & -> & ->). iCombine "Ms● Mw●" as "Ms●".
            iDestruct (OmoAuth_append_only_loc_frac_valid_obj with "Ms● omos↦") as %LE.
            rewrite -{1}Qp.half_half in LE. by apply Qp.not_add_le_l in LE. }
        iDestruct (OmoLt_get _ _ _ _ _ _ (wr_event (gen_of eidx + 1)) eidx'' with "M●") as "#opId<e''"; [done|done|simpl;lia|].

        iModIntro. iFrame "M● Ms● Mw● omos↦ Hγm M⊢Ms". iRight.
        iExists e',e'',es',es,es'',(gen_of eidxs). iFrame "e'≤opId opId<e'' es'=es e'↦es' e''↦es'' opId⊒es". iPureIntro.
        split; [done|]. replace (gen_of eidxs + 1) with (S (gen_of eidxs)) by lia. done.
    - iDestruct "CASE" as (???) "(ef≤e & esf=esfeq & ef↦esf & e⊒esfeq & %LASTesf)".
      iDestruct (OmoLe_trans with "ef≤e e≤opId") as "ef≤opId".

      iDestruct (OmoHb_HbIncluded with "e⊒esfeq M⊢Ms") as %esfeqMs; [done|].
      iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ esfeq Ms with "M● [] opId✓eVop") as "[M● #opId⊒esfeq]"; [done|iFrame "⊒Ms"|].
      iDestruct (OmoHbToken_finish with "M●") as "M●".

      iModIntro. iFrame "M● Ms● Mw● omos↦ Hγm M⊢Ms". iLeft.
      iExists ef,esf,esfeq. iFrame "ef≤opId esf=esfeq ef↦esf opId⊒esfeq". done.
    - iDestruct "CASE" as (??????) "(el≤e & e<er & esl=esleq & el↦esl & er↦esr & e⊒esleq & Pures)".

      iDestruct (OmoHb_HbIncluded with "e⊒esleq M⊢Ms") as %esleqMs; [done|].
      iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ esleq Ms with "M● [] opId✓eVop") as "[M● #opId⊒esleq]"; [done|iFrame "⊒Ms"|].
      iDestruct (OmoHbToken_finish with "M●") as "M●".

      iDestruct (OmoLe_trans with "el≤e e≤opId") as "el≤opId".
      iDestruct (OmoAuth_OmoCW_l' with "M● er↦esr") as %[eidxr Heidxr].
      iDestruct (OmoLt_Lt with "M● e<er") as %LTgen1; [done|done|].
      destruct (le_lt_dec (gen_of eidxr) (gen_of eidx + 1)) as [LEgen2|LTgen2].
      { have EQgen : gen_of eidxr = gen_of eidx + 1 by lia. destruct eidxr; simpl in EQgen; subst gen0.
        - rewrite lookup_omo_ro_event omo_insert_w_read_op lookup_app_r in Heidxr; [|lia].
          rewrite EQlenRO in Heidxr. replace (gen_of eidx + 1 - (gen_of eidx + 1)) with 0 in Heidxr by lia. inversion Heidxr.
        - rewrite lookup_omo_wr_event omo_insert_w_write_op lookup_app_r in Heidxr; [|lia].
          rewrite EQlenWR in Heidxr. replace (gen_of eidx + 1 - (gen_of eidx + 1)) with 0 in Heidxr by lia. inversion Heidxr. subst er.
          iDestruct (OmoCW_agree_1 with "opId↦ewn er↦esr") as %[-> _].
          iDestruct (OmoAuth_agree with "Ms● Mw●") as %(-> & -> & -> & ->). iCombine "Ms● Mw●" as "Ms●".
          iDestruct (OmoAuth_append_only_loc_frac_valid_obj with "Ms● omos↦") as %LE.
          rewrite -{1}Qp.half_half in LE. by apply Qp.not_add_le_l in LE. }
      iDestruct (OmoLt_get _ _ _ _ _ _ (wr_event (gen_of eidx + 1)) eidxr with "M●") as "#opId<er"; [done|done|simpl;lia|].

      iModIntro. iFrame "M● Ms● Mw● omos↦ Hγm M⊢Ms". iRight. repeat iExists _. iFrame "#".
Qed.

Lemma AllStrongs_update γg γs γs' γes γss γew γsw γm q E Es Ew omo omos omow stlist stlist' mos mow Vbs l eVop ewn gen pst nst (E' := E ++ [eVop]) (opId := length E) :
  interp_omo E' ((opId, []) :: drop (gen + 1) omo) pst (nst :: stlist') →
  (∀ (i : nat) (stp stn : arc_state),
          stlist !! (gen + 1 + i) = Some stp → stlist' !! i = Some stn → stn.1 = stp.1) →
  Linearizability_omo E omo stlist →
  gen < length omo →
  OmoAuth γg γs' q (E ++ [eVop]) (omo_insert_w omo (gen + 1) (length E) []) (take (gen + 1) stlist ++ nst :: stlist') _ -∗
  OmoAuth γes γss (1/2)%Qp Es omos mos _ -∗
  OmoAuth γew γsw (1/2)%Qp Ew omow mow _ -∗
  @{Vbs} append_only_loc l γes ∅ cas_only -∗
  AllStrongs γg γes γs γss γm (omo_write_op omos) -∗
  OmoCW γg γew opId ewn -∗
  OmoSnapStates γg γs omo stlist -∗
  AllStrongs γg γes γs' γss γm (omo_write_op omos).
Proof.
  iIntros "%Hgengood %Hstlist' %OMO_GOOD %LTgen M● Ms● Mw● omos↦ #AllStrongs #opId↦ewn #ST◯".
  iApply big_sepL_forall. iIntros "%i %es %Hes".
  iDestruct (big_sepL_lookup with "AllStrongs") as (ei sti eVs)
    "(ei↦es & ei⊒es & ei↪sti & es✓eVs & MONO✓ei & %eVsEV & Hi)"; [exact Hes|].
  iDestruct (OmoAuth_OmoCW_l' with "M● ei↦es") as %[eidxi Heidxi].

  iAssert (⌜ ei ≠ opId ⌝)%I with "[-]" as %NEQei.
  { iIntros "%EQei". subst ei.
    iDestruct (OmoCW_agree_1 with "opId↦ewn ei↦es") as %[<- _].
    iDestruct (OmoAuth_agree with "Ms● Mw●") as %(<- & <- & <- & <-). iCombine "Ms● Mw●" as "Ms●".
    iDestruct (OmoAuth_append_only_loc_frac_valid_obj with "Ms● omos↦") as %LE.
    rewrite -{1}Qp.half_half in LE. by apply Qp.not_add_le_l in LE. }

  eapply omo_stlist_length in OMO_GOOD as EQlenST.
  iDestruct (OmoSnap_update with "M● ei↪sti ST◯") as (sti') "[#ei↪sti' %EQsti]"; [done..|].
  iExists ei,sti',eVs. iFrame "ei↦es ei⊒es ei↪sti' es✓eVs MONO✓ei".
  rewrite eVsEV -EQsti. iSplit; [done|]. destruct i; [done|].
  iDestruct "Hi" as (omos' e' es' eVi eVs' st') "(Ms◯ & e'↦es' & ei✓eVi & es'✓eVs' & e'↪st' & Pures)".

  iAssert (⌜ e' ≠ opId ⌝)%I with "[-]" as %NEQe'.
  { iIntros "%EQe'". subst e'.
    iDestruct (OmoCW_agree_1 with "opId↦ewn e'↦es'") as %[<- _].
    iDestruct (OmoAuth_agree with "Ms● Mw●") as %(<- & <- & <- & <-). iCombine "Ms● Mw●" as "Ms●".
    iDestruct (OmoAuth_append_only_loc_frac_valid_obj with "Ms● omos↦") as %LE.
    rewrite -{1}Qp.half_half in LE. by apply Qp.not_add_le_l in LE. }
  iDestruct (OmoAuth_OmoCW_l' with "M● e'↦es'") as %[eidx' Heidx'].
  iDestruct (OmoSnap_update with "M● e'↪st' ST◯") as (st'') "[#e'↪st'' %EQst']"; [done..|].

  iExists omos',e',es',eVi,eVs',st''. rewrite -EQst'. iFrame "Ms◯ e'↦es' ei✓eVi es'✓eVs' e'↪st'' Pures".
Qed.

Lemma weak_arc_insert_new_state E omo stlist stlist' gen eVop stf pst
    (E' := E ++ [eVop]) (opId := length E) (nst := (pst.1, (pst.2.1.1 ∪ {[opId]}, pst.2.1.2, pst.2.2)))
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (OMO_GOOD' : Linearizability_omo E' (omo_insert_w omo (gen + 1) opId []) (take (gen + 1) stlist ++ nst :: stlist'))
    (LASTstf : last stlist = Some stf)
    (Hpst : stlist !! gen = Some pst)
    (Hstlist' : (∀ (i : nat) (stp stn : arc_state),
          stlist !! (gen + 1 + i) = Some stp
          → stlist' !! i = Some stn
            → stn = (stp.1, (stp.2.1.1 ∪ {[length E]}, stp.2.1.2, stp.2.2)))) :
  ∃ nstf, last (take (gen + 1) stlist ++ nst :: stlist') = Some nstf ∧ nstf = (stf.1, (stf.2.1.1 ∪ {[opId]}, stf.2.1.2, stf.2.2)).
Proof.
  have [nstf Hnstf] : is_Some (last (take (gen + 1) stlist ++ nst :: stlist')).
  { rewrite last_is_Some. unfold not. intros. apply (f_equal length) in H. rewrite app_length /= in H. lia. }
  apply omo_stlist_length in OMO_GOOD as EQlenST. apply omo_stlist_length in OMO_GOOD' as EQlenST'.
  rewrite last_app in Hnstf.
  have [nstf' Hnstf'] : is_Some (last (nst :: stlist')) by rewrite last_is_Some.
  rewrite Hnstf' in Hnstf. inversion Hnstf. subst nstf'. destruct (decide (stlist' = [])) as [->|NEQstlist'].
  - inversion Hnstf'. subst nstf. rewrite omo_insert_w_length app_length /= in EQlenST'.
    have EQlenST'' : length omo = length (take (gen + 1) stlist) by lia.
    rewrite take_length Nat.min_l in EQlenST''; [|apply lookup_lt_Some in Hpst; lia].
    rewrite last_lookup -EQlenST EQlenST'' in LASTstf. replace (Init.Nat.pred (gen + 1)) with gen in LASTstf by lia.
    rewrite Hpst in LASTstf. inversion LASTstf. subst stf. exists nst. rewrite last_snoc. done.
  - rewrite last_lookup -EQlenST in LASTstf.
    rewrite omo_insert_w_length app_length /= take_length Nat.min_l in EQlenST'; [|apply lookup_lt_Some in Hpst; lia].
    replace (Init.Nat.pred (length omo)) with (gen + 1 + Init.Nat.pred (length stlist')) in LASTstf; last first.
    { have NZstlist' : length stlist' ≠ 0 by destruct stlist'. lia. }
    have [nstf' Hnstf''] : is_Some (last stlist') by rewrite last_is_Some.
    rewrite last_cons Hnstf'' in Hnstf'. inversion Hnstf'. subst nstf'.
    exists nstf. rewrite last_app last_cons Hnstf''.
    rewrite last_lookup in Hnstf''. specialize (Hstlist' _ _ _ LASTstf Hnstf''). done.
Qed.

Lemma weak_arc_delete_new_state E omo stlist stlist' gen eVop stf pst e V lV
    (E' := E ++ [eVop]) (opId := length E) (nst := (pst.1, (pst.2.1.1 ∖ {[e]}, pst.2.1.2 ⊔ V, pst.2.2 ∪ lV)))
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (OMO_GOOD' : Linearizability_omo E' (omo_insert_w omo (gen + 1) opId []) (take (gen + 1) stlist ++ nst :: stlist'))
    (LASTstf : last stlist = Some stf)
    (Hpst : stlist !! gen = Some pst)
    (Hstlist' : (∀ (i : nat) (stp stn : arc_state),
          stlist !! (gen + 1 + i) = Some stp
          → stlist' !! i = Some stn
            → stn = (stp.1, (stp.2.1.1 ∖ {[e]}, stp.2.1.2 ⊔ V, stp.2.2 ∪ lV)))) :
  ∃ nstf, last (take (gen + 1) stlist ++ nst :: stlist') = Some nstf ∧ nstf = (stf.1, (stf.2.1.1 ∖ {[e]}, stf.2.1.2 ⊔ V, stf.2.2 ∪ lV)).
Proof.
  have [nstf Hnstf] : is_Some (last (take (gen + 1) stlist ++ nst :: stlist')).
  { rewrite last_is_Some. unfold not. intros. apply (f_equal length) in H. rewrite app_length /= in H. lia. }
  apply omo_stlist_length in OMO_GOOD as EQlenST. apply omo_stlist_length in OMO_GOOD' as EQlenST'.
  rewrite last_app in Hnstf.
  have [nstf' Hnstf'] : is_Some (last (nst :: stlist')) by rewrite last_is_Some.
  rewrite Hnstf' in Hnstf. inversion Hnstf. subst nstf'. destruct (decide (stlist' = [])) as [->|NEQstlist'].
  - inversion Hnstf'. subst nstf. rewrite omo_insert_w_length app_length /= in EQlenST'.
    have EQlenST'' : length omo = length (take (gen + 1) stlist) by lia.
    rewrite take_length Nat.min_l in EQlenST''; [|apply lookup_lt_Some in Hpst; lia].
    rewrite last_lookup -EQlenST EQlenST'' in LASTstf. replace (Init.Nat.pred (gen + 1)) with gen in LASTstf by lia.
    rewrite Hpst in LASTstf. inversion LASTstf. subst stf. exists nst. rewrite last_snoc. done.
  - rewrite last_lookup -EQlenST in LASTstf.
    rewrite omo_insert_w_length app_length /= take_length Nat.min_l in EQlenST'; [|apply lookup_lt_Some in Hpst; lia].
    replace (Init.Nat.pred (length omo)) with (gen + 1 + Init.Nat.pred (length stlist')) in LASTstf; last first.
    { have NZstlist' : length stlist' ≠ 0 by destruct stlist'. lia. }
    have [nstf' Hnstf''] : is_Some (last stlist') by rewrite last_is_Some.
    rewrite last_cons Hnstf'' in Hnstf'. inversion Hnstf'. subst nstf'.
    exists nstf. rewrite last_app last_cons Hnstf''.
    rewrite last_lookup in Hnstf''. specialize (Hstlist' _ _ _ LASTstf Hnstf''). done.
Qed.

Lemma weak_counter_load_valid genw ew eVw (zw zwf : Z) ewf (eVwf : omo_event loc_event) γg γew γsw γwa γb γul Ew omow mow ulcks sarc warc nsf ty stf qu qd Vp (P1 : Qp → vProp) q1 q2 dgds lcks Vsf e ainfo Mw :
  omo_write_op omow !! genw = Some ew →
  last (omo_write_op omow) = Some ewf →
  (loc_event_msg eVw.(type)).1 = #zw →
  (loc_event_msg eVwf.(type)).1 = #zwf →
  nsf = size stf.1.1.1 →
  (-1 ≤ zw)%Z →
  dom warc = stf.2.1.1 →
  ulcks ⊆ Mw →
  OmoAuth γew γsw (1/2)%Qp Ew omow mow _ -∗
  ⎡ghost_map_auth γwa 1 warc⎤ -∗
  AllWeaks γg γew γsw (dom warc) ulcks (omo_write_op omow) -∗
  OmoUB γew Mw ew -∗
  OmoEinfo γew ew eVw -∗
  OmoEinfo γew ewf eVwf -∗
  ⎡e ↪[γwa] ainfo⎤ -∗
  (match nsf with
    | 0 => emp
    | S _ =>
      @{Vp} (P1 q1) ∗ @{Vsf} (P1 q2 ∗ OmoEview γg dgds ∗ OmoEview γew lcks) ∗ (∃ eV0, OmoEinfo γg 0 eV0 ∗ ⌜ eV0.(type) = StrongInit ⌝) ∗
      ⎡0 ↪[γwa] ((1/2)%Qp, Vp, ∅, ∅, cas_only)⎤ ∗ ⎡ghost_var γb (1/2/2)%Qp true⎤ ∗ ⎡ghost_var γul (1/2)%Qp ulcks⎤ ∗
      ⌜ qd = 1%Qp ⌝
    end) -∗
  (match ty with
    | cas_only =>
      ( (∃ e, OmoHb γg γew e ewf) ∨ (∃ e ainfo, ⌜ sarc !! e = Some ainfo ∧ ewf ∈ ainfo.1.2 ⌝) ∨ ⌜ nsf = 0 ⌝) ∗
      ⌜ zwf = Z.of_nat (size stf.2.1.1) ∧ qu = 1%Qp ⌝
    | swriter =>
      ⌜ zwf = (-1)%Z ∧ size stf.2.1.1 = 1
      ∧ (∃ e ainfo, e ∈ stf.1.1.1 ∧ sarc !! e = Some ainfo ∧ ainfo.2 = swriter)
      ∧ qu = (1/2)%Qp ⌝
    end) -∗
  ⌜ (1 ≤ zw)%Z ⌝.
Proof.
  iIntros "%Hgenw %LASTewf %eVwEV %eVwfEV %EQnstf %GEzw %DOMwarc %SubulcksMw Mw● Hγwa #AllWeaks #MAXew #ew✓eVw #ewf✓eVwf e↪ainfo Hnsf Hty".

  destruct (decide (zw = (-1)%Z)) as [->|NEQzw1].
  { destruct (decide (genw = length omow - 1)) as [->|NEQ].
    - replace (length omow - 1) with (Init.Nat.pred (length omow)) in Hgenw by lia.
      rewrite omo_write_op_length -last_lookup LASTewf in Hgenw. inversion Hgenw. subst ew.
      iDestruct (OmoEinfo_agree with "ewf✓eVwf ew✓eVw") as %<-.
      rewrite eVwfEV in eVwEV. inversion eVwEV. subst zwf.

      destruct ty; [by iDestruct "Hty" as "[_ [%SZstf _]]"; lia|].
      iDestruct "Hty" as %(_ & SZstf & (e' & ainfo' & He' & _) & _).
      destruct nsf.
      + symmetry in EQnstf. apply size_empty_inv in EQnstf. fold_leibniz.
        rewrite EQnstf in He'. done.
      + iDestruct "Hnsf" as "(_ & _ & _ & e0↪ainfo & _)".
        iDestruct (ghost_map_lookup with "Hγwa e↪ainfo") as %Hwarce.
        iDestruct (ghost_map_lookup with "Hγwa e0↪ainfo") as %Hwarce0.
        apply size_1_elem_of in SZstf as [x Hstf]. fold_leibniz.
        rewrite Hstf in DOMwarc. apply dom_singleton_inv_L in DOMwarc as [x' Hwarc].
        rewrite !Hwarc !lookup_singleton_Some in Hwarce,Hwarce0.
        destruct Hwarce as [-> _]. destruct Hwarce0 as [-> _].
        by iDestruct (ghost_map_elem_valid_2 with "e↪ainfo e0↪ainfo") as %[? _].
    - have [ew' Hew'] : is_Some (omo_write_op omow !! (S genw)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgenw. rewrite omo_write_op_length in NEQ. lia. }
      iDestruct (big_sepL_lookup with "AllWeaks") as (eVw' zw') "(ew'✓eVw' & [%eVw'EV %GEzw'] & Hgenw')"; [exact Hew'|].
      iDestruct "Hgenw'" as (omow' ew'' eVw'' zw'') "(Mw◯ & ew''✓eVw'' & [%Hew'' %eVw''EV] & CASE)".
      replace (S genw - 1) with genw in Hew'' by lia.
      rewrite -lookup_omo_wr_event in Hew''.
      iDestruct (OmoAuth_OmoSnapOmo with "Mw● Mw◯") as %PREFIXomow.
      eapply omo_prefix_lookup_Some in Hew''; [|exact PREFIXomow].
      rewrite lookup_omo_wr_event Hgenw in Hew''. inversion Hew''. subst ew''.
      iDestruct (OmoEinfo_agree with "ew✓eVw ew''✓eVw''") as %<-.
      rewrite eVwEV /= in eVw''EV. inversion eVw''EV. subst zw''.

      iDestruct "CASE" as "[(%&%& _ & _ & _ & [% _])|[[% _]|[[% _]|(_ & _ & %ew'IN)]]]"; [lia..|].
      iDestruct (big_sepS_elem_of _ _ ew' with "MAXew") as "ew'≤ew"; [set_solver +ew'IN SubulcksMw|].
      iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (S genw)) (wr_event genw) with "Mw● ew'≤ew") as %LE.
      { by rewrite lookup_omo_wr_event. } { by rewrite lookup_omo_wr_event. } simpl in LE. lia. }

  destruct (decide (zw = 0%Z)) as [->|NEQzw2]; [|iPureIntro; lia].
  destruct (decide (genw = length omow - 1)) as [->|NEQ].
  - replace (length omow - 1) with (Init.Nat.pred (length omow)) in Hgenw by lia.
    rewrite omo_write_op_length -last_lookup LASTewf in Hgenw. inversion Hgenw. subst ew.
    iDestruct (OmoEinfo_agree with "ewf✓eVwf ew✓eVw") as %<-.
    rewrite eVwfEV in eVwEV. inversion eVwEV. subst zwf.

    destruct ty; [|by iDestruct "Hty" as %[? _]; lia].
    iDestruct "Hty" as "[_ [%Zsz _]]".
    have Zstf2 : size stf.2.1.1 = 0 by lia.
    apply size_empty_inv in Zstf2. fold_leibniz. rewrite Zstf2 dom_empty_iff_L in DOMwarc.
    iDestruct (ghost_map_lookup with "Hγwa e↪ainfo") as %Hwarce. rewrite DOMwarc in Hwarce. done.
  - have [ew' Hew'] : is_Some (omo_write_op omow !! (S genw)).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgenw. rewrite omo_write_op_length in NEQ. lia. }
    iDestruct (big_sepL_lookup with "AllWeaks") as (eVw' zw') "(ew'✓eVw' & [%eVw'EV %GEzw'] & Hgenw')"; [exact Hew'|].
    iDestruct "Hgenw'" as (omow' ew'' eVw'' zw'') "(Mw◯ & ew''✓eVw'' & [%Hew'' %eVw''EV] & CASE)".
    replace (S genw - 1) with genw in Hew'' by lia.
    rewrite -lookup_omo_wr_event in Hew''.
    iDestruct (OmoAuth_OmoSnapOmo with "Mw● Mw◯") as %PREFIXomow.
    eapply omo_prefix_lookup_Some in Hew''; [|exact PREFIXomow].
    rewrite lookup_omo_wr_event Hgenw in Hew''. inversion Hew''. subst ew''.
    iDestruct (OmoEinfo_agree with "ew✓eVw ew''✓eVw''") as %<-.
    rewrite eVwEV /= in eVw''EV. inversion eVw''EV. subst zw''.
    iDestruct "CASE" as "[(%&%& _ & _ & _ & [% _])|[[% _]|[[% _]|[% _]]]]"; lia.
Qed.

Lemma weak_init_no_strong E omo stlist eV0
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (HInitWrite : omo_write_op omo !! 0 = Some 0)
    (HeV0 : E !! 0 = Some eV0)
    (EVENT : eV0.(type) = WeakInit) :
  ∀ i st, stlist !! i = Some st → st.1.1.1 = ∅.
Proof.
  apply omo_stlist_length in OMO_GOOD as EQlenST.
  intros. generalize dependent st. induction i; intros.
  - eapply omo_write_op_init_step in OMO_GOOD as STEP; try done. inversion STEP; rewrite EVENT in EVENT0; try done.
  - have [st' Hst'] : is_Some (stlist !! i).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in H. lia. }
    apply IHi in Hst' as EQst'.
    have [e He] : is_Some (omo_write_op omo !! (i + 1)%nat).
    { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST. apply lookup_lt_Some in H. lia. }
    replace (S i) with (i + 1) in H by lia.
    rewrite -lookup_omo_wr_event in He. eapply lookup_omo_event_valid in He as HeV; [|done].
    destruct HeV as [eV HeV]. rewrite lookup_omo_wr_event in He.
    eapply omo_write_op_step in OMO_GOOD as STEP; try done.
    inversion STEP; subst; simpl in *; try done.
    + rewrite HeV0 in HeV. inversion HeV. subst eV0. rewrite EVENT in EVENT0. done.
    + rewrite EQst' in IDVAL. done.
    + rewrite EQst' in STRICT. set_solver +STRICT.
Qed.

Lemma AllEvents_after_strong_write_event γg γs γes γm q E omo omos stlist eV esn (opId := length E) :
  length omos ≠ 0 →
  match eV.(type) with
  | StrongInit | WeakInit | Clone _ | Upgrade | StrongDrop _ _ => True
  | _ => False
  end →
  AllEvents γg γes γm E (omo_write_op omos) -∗
  OmoAuth γg γs q (E ++ [eV]) (omo_append_w omo opId []) stlist _ -∗
  OmoCW γg γes opId esn -∗
  OmoHb γg γes opId esn -∗
  CWMonoValid γm opId -∗
  AllEvents γg γes γm (E ++ [eV]) (omo_write_op omos ++ [esn]).
Proof.
  iIntros "%NZomos %eVEV #AllEvents M● #opId↦esn #opId⊒esn #MONO✓opId". iApply big_sepL_snoc. iSplit.
  - iApply big_sepL_forall; [intros; destruct x.(type); apply _|]. iIntros (e' eV') "%HeV'".
    iAssert (SeenPrevStrong γg γes (omo_write_op omos) e' -∗ SeenPrevStrong γg γes (omo_write_op omos ++ [esn]) e')%I with "[-]" as "H".
      { iIntros "[(%ef & %esf & %esfeq & #ef≤e' & #esf=esfeq & #ef↦esf & #e'⊒esfeq & %LASTesf)|(%el & %er & %esl & %esleq &
          %esr & %gensl & #el≤e' & #e'<er & #esl=esleq & #el↦esl & #er↦esr & #e'⊒esleq & [%Hesl %Hesr])]"; iRight.
        - iExists ef,opId,esf,esfeq,esn,(length omos - 1).
          have NEQ : e' ≠ opId by apply lookup_lt_Some in HeV'; lia.
          iDestruct (OmoEinfo_get _ _ _ _ _ _ e' with "M●") as "#e'✓eV'"; [by rewrite lookup_app_1_ne|].
          iDestruct (OmoLt_get_append_w _ _ _ _ _ _ opId e' with "M● e'✓eV'") as "#e'<opId"; [done|].
          iFrame "ef≤e' e'<opId esf=esfeq ef↦esf opId↦esn e'⊒esfeq". iPureIntro.
          rewrite Nat.sub_add; [|lia]. rewrite omo_write_op_length lookup_app_1_eq lookup_app_1_ne; [|rewrite -omo_write_op_length;lia].
          replace (length (omo_write_op omos) - 1) with (Init.Nat.pred (length (omo_write_op omos))) by lia. rewrite -last_lookup. done.
        - iExists el,er,esl,esleq,esr,gensl. iFrame "#". iPureIntro.
          rewrite lookup_app_l; [|by apply lookup_lt_Some in Hesl]. rewrite lookup_app_l; [|by apply lookup_lt_Some in Hesr]. done. }
    iDestruct (big_sepL_lookup with "AllEvents") as "Inner"; [exact HeV'|].
    destruct (eV'.(type)); try done; by iApply "H".
  - destruct (eV.(type)); try done; iExists esn; iFrame "opId↦esn opId⊒esn MONO✓opId".
Qed.

Lemma append_only_type_condition_update γg γew sarc e ainfo nainfo ty ewf zwf nsf (stf : arc_state) qu (sarc' := <[e := nainfo]> (delete e sarc)) :
  sarc !! e = Some ainfo →
  ainfo.1.2 ⊆ nainfo.1.2 →
  ainfo.2 = cas_only →
  match ty with
  | cas_only =>
    ( (∃ e0, OmoHb γg γew e0 ewf) ∨ (∃ e0 ainfo0, ⌜ sarc !! e0 = Some ainfo0 ∧ ewf ∈ ainfo0.1.2 ⌝) ∨ ⌜ nsf = 0 ⌝) ∗
    ⌜ zwf = Z.of_nat (size stf.2.1.1) ∧ qu = 1%Qp ⌝
  | swriter =>
    ⌜ zwf = (-1)%Z ∧ size stf.2.1.1 = 1
    ∧ (∃ e0 ainfo0, e0 ∈ stf.1.1.1 ∧ sarc !! e0 = Some ainfo0 ∧ ainfo0.2 = swriter)
    ∧ qu = (1/2)%Qp ⌝
  end -∗
  match ty with
  | cas_only =>
    ( (∃ e0, OmoHb γg γew e0 ewf) ∨ (∃ e0 ainfo0, ⌜ sarc' !! e0 = Some ainfo0 ∧ ewf ∈ ainfo0.1.2 ⌝) ∨ ⌜ nsf = 0 ⌝) ∗
    ⌜ zwf = Z.of_nat (size stf.2.1.1) ∧ qu = 1%Qp ⌝
  | swriter =>
    ⌜ zwf = (-1)%Z ∧ size stf.2.1.1 = 1
    ∧ (∃ e0 ainfo0, e0 ∈ stf.1.1.1 ∧ sarc' !! e0 = Some ainfo0 ∧ ainfo0.2 = swriter)
    ∧ qu = (1/2)%Qp ⌝
  end.
Proof.
  iIntros "%Hsarce %Subainfo %Hainfo2 Hty". destruct ty.
  - iDestruct "Hty" as "[[H|[(%e' & %ainfo' & %Hsarce' & %ewfIN)|%ZSZ]] H']"; iFrame "H'"; [iLeft; iFrame "H"|..].
    + iRight. iLeft. destruct (decide (e' = e)) as [->|NEQ].
      * rewrite Hsarce in Hsarce'. inversion Hsarce'. subst ainfo'. iExists e,nainfo. iPureIntro.
        rewrite lookup_insert. split; [done|]. set_solver +ewfIN Subainfo.
      * iExists e',ainfo'. iPureIntro. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    + iRight. iRight. done.
  - iDestruct "Hty" as %(H1 & H2 & H3 & H4). iPureIntro. split_and!; try done. des. destruct (decide (e0 = e)) as [->|NEQ].
    + rewrite Hsarce in H0. inversion H0. subst ainfo0. rewrite Hainfo2 in H5. done.
    + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
Qed.

Lemma weak_state_no_decrease E omo stlist i e sti sdom wdom
    (OMO_GOOD : Linearizability_omo E omo stlist)
    (Hsti : stlist !! i = Some sti)
    (EQsti : sti.2.1.1 = {[e]})
    (VALsarcwarc : ArcsValid2 E sdom wdom)
    (HInitWrite : omo_write_op omo !! 0 = Some 0)
    (eIN : e ∈ wdom) :
  ∀ j stj, i ≤ j → stlist !! j = Some stj →
    (sti.2.1.1 = stj.2.1.1 ∨ (∃ k ek eVk stk', i < k ∧ k ≤ j ∧ stlist !! (k - 1) = Some stk' ∧ sti.2.1.1 = stk'.2.1.1
                              ∧ omo_write_op omo !! k = Some ek ∧ E !! ek = Some eVk ∧ (eVk.(type) = WeakClone e ∨ eVk.(type) = Downgrade))).
Proof.
  intros. apply omo_stlist_length in OMO_GOOD as EQlenST. generalize dependent stj. induction H as [|j]; intros.
  - rewrite Hsti in H0. inversion H0. subst stj. by left.
  - have [stj' Hstj'] : is_Some (stlist !! j).
    { rewrite lookup_lt_is_Some. apply lookup_lt_Some in H0. lia. }
    apply IHle in Hstj' as CASE. destruct CASE as [EQstj'|(k & ek & eVk & stk' & LEk1 & LEk2 & Hstk' & EQstk' & Hek & HeVk & eVkEV)]; last first.
    { right. exists k,ek,eVk,stk'. split_and!; try done. lia. }
    have [ej Hej] : is_Some (omo_write_op omo !! (j + 1)%nat).
    { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST. apply lookup_lt_Some in H0. lia. }
    rewrite -lookup_omo_wr_event in Hej. eapply lookup_omo_event_valid in Hej as HeVj; [|done].
    destruct HeVj as [eVj HeVj]. rewrite lookup_omo_wr_event in Hej.
    replace (S j) with (j + 1)%nat in H0 by lia.
    eapply omo_write_op_step in OMO_GOOD as STEP; try done. inversion STEP; subst; simpl in *; try (by left);
    try (rewrite -!lookup_omo_wr_event in Hej, HInitWrite2;
        (eapply lookup_omo_inj in HInitWrite2; [|done|exact Hej]); inversion HInitWrite2; lia).
    + rewrite -!lookup_omo_wr_event in HInitWrite Hej. eapply lookup_omo_inj in HInitWrite; [|done|exact Hej]. inversion HInitWrite. lia.
    + rewrite -!lookup_omo_wr_event in HInitWrite Hej. eapply lookup_omo_inj in HInitWrite; [|done|exact Hej]. inversion HInitWrite. lia.
    + right. exists (j + 1),ej,eVj,stj'. split_and!; try done; [lia|lia|by rewrite Nat.add_sub|]. left.
      rewrite -EQstj' EQsti elem_of_singleton in IDVAL. subst e'. done.
    + right. exists (j + 1),ej,eVj,stj'. split_and!; try done; [lia|lia|by rewrite Nat.add_sub|]. right. done.
    + rewrite -EQstj' EQsti in STRICT. set_solver +STRICT.
    + rewrite -EQstj' EQsti set_eq in WEAK. specialize (WEAK e'). rewrite !elem_of_singleton in WEAK.
      have EQ' : e' = e by rewrite WEAK. subst e'. apply VALsarcwarc in HeVj. rewrite EVENT in HeVj. done.
Qed.

Lemma ArcInv_Linearizable_instance :
  ∀ γg γs l E omo stlist, ArcInv γg γs l E omo stlist ⊢ ⌜ Linearizability_omo E omo stlist ⌝.
Proof. intros. iIntros "M●". by iDestruct (OmoAuth_Linearizable with "M●") as %?. Qed.

Lemma ArcInv_OmoAuth_acc_instance :
  ∀ γg γs l E omo stlist,
    ArcInv γg γs l E omo stlist ⊢ OmoAuth γg γs (1/2)%Qp E omo stlist _ ∗ (OmoAuth γg γs (1/2)%Qp E omo stlist _ -∗ ArcInv γg γs l E omo stlist).
Proof. intros. do 2 (iIntros "M●"; iFrame "M●"). Qed.

Lemma StrongArc_OmoEview_instance :
  ∀ N γg l q P1 P2 M e, StrongArc N γg l q P1 P2 M e ⊢ OmoEview γg M.
Proof. intros. by iDestruct 1 as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & _)". Qed.

Lemma WeakArc_OmoEview_instance :
  ∀ N γg l P1 P2 M e, WeakArc N γg l P1 P2 M e ⊢ OmoEview γg M.
Proof. intros. by iDestruct 1 as (??????????) "(%&%&%&%&%&%&%& #HN & #AInv & #⊒M & _)". Qed.

Lemma FakeArc_OmoEview_instance :
  ∀ N γg l P1 P2 M, FakeArc N γg l P1 P2 M ⊢ OmoEview γg M.
Proof. intros. by iDestruct 1 as (??????????) "(%&%&%&%&%&%&%&%&%&%&%& #HN & #AInv & #⊒M & _)". Qed.

Lemma StrongArc_Eview_update_instance :
  ∀ N γg l q P1 P2 e M1 M2, StrongArc N γg l q P1 P2 M1 e -∗ OmoEview γg M2 -∗ StrongArc N γg l q P1 P2 (M1 ∪ M2) e.
Proof.
  intros. iIntros "SArc #⊒M2".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  iDestruct (OmoEview_union with "⊒M ⊒M2") as "⊒M'".
  repeat iExists _. iFrame "HN AInv ⊒M' ⊒Ms ⊒Mw e✓eV ⊒ainfo Hγb e↪ainfo". iPureIntro. split_and!; try done; try set_solver.
Qed.

Lemma WeakArc_Eview_update_instance :
  ∀ N γg l P1 P2 e M1 M2, WeakArc N γg l P1 P2 M1 e -∗ OmoEview γg M2 -∗ WeakArc N γg l P1 P2 (M1 ∪ M2) e.
Proof.
  intros. iIntros "WArc #⊒M2".
  iDestruct "WArc" as (??????????) "(%&%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo & Hγul & HeP2 &
    (%Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  iDestruct (OmoEview_union with "⊒M ⊒M2") as "⊒M'".
  repeat iExists _. iFrame "HN AInv ⊒M' ⊒Ms ⊒Mw e✓eV ⊒ainfo Hγb e↪ainfo Hγul HeP2". iPureIntro. split_and!; try done; try set_solver.
Qed.

Lemma FakeArc_Eview_update_instance :
  ∀ N γg l P1 P2 M1 M2, FakeArc N γg l P1 P2 M1 -∗ OmoEview γg M2 -∗ FakeArc N γg l P1 P2 (M1 ∪ M2).
Proof.
  intros. iIntros "FArc #⊒M2".
  iDestruct "FArc" as (??????????) "(%&%&%&%&%&%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e0✓eV0 & #e✓eV & #⊒ainfo & Hγb & e0↪ainfo &
    Hγul & Hγd & (%Hainfo2 & %eM & %eV0EV & %eVEV & %SubainfoM & %SubainfoMw))".
  iDestruct (OmoEview_union with "⊒M ⊒M2") as "⊒M'".
  repeat iExists _. iFrame "HN AInv ⊒M' ⊒Ms ⊒Mw e✓eV ⊒ainfo Hγb Hγul e0↪ainfo Hγd e0✓eV0". iPureIntro. split_and!; try done; try set_solver.
Qed.

End Arc.
