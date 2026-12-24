module

public import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter5.PresheafSlices
public import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter6.GiraudLeftExactness
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction

/-!
# Left exactness of colimit-preserving functors out of presheaves

Formalization of [HTT Proposition 6.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=580)
(April 9, 2017, printed p. 562, PDF p. 580) for ∞-topoi (`IsInfinityTopos`):
if `D` is a small quasicategory admitting finite limits (`AdmitsFiniteColimits D.op`) and `Y`
is an ∞-topos, then a small-colimit-preserving functor `F : P(D) ⟶ Y` is left exact whenever
`yoneda D ≫ F` is left exact.

The printed statement (targets satisfying the Giraud axioms) is
`HigherToposTheory.PresheafAmbient.isLeftExact_of_yoneda_giraud`, which is the canonical
ledger entry for 6.1.5.2. The presheaf-target case `isLeftExact_of_yoneda_presheaves` is
that theorem applied to `PresheafAmbient.presheaves E`, whose Giraud axioms are already proved.
The ∞-topos form `isLeftExact_of_yoneda_isInfinityTopos` is kept because the implication from
Definition 6.1.0.4 to the Giraud axioms (part of Theorem 6.1.0.6) is not yet formalized; it
reduces to the presheaf case through the localization presenting the ∞-topos.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Universe-lift and opposite bookkeeping -/

/-- Natural isomorphism `((ulift X).op) ≅ ulift (X.op)`. -/
private def uliftOpIso (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).op ≅ (SSet.uliftFunctor.{v, u}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x).down)
      invFun := fun x ↦ SSet.opObjEquiv.symm (ULift.up (SSet.opObjEquiv x.down))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private theorem uliftOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (uliftOpIso.{u, v} X).hom ≫ (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) ≫
        (uliftOpIso.{u, v} Y).inv =
      SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private def preIso {A B : SSet.{u}} (e : A ≅ B) (C : SSet.{u}) :
    (ihom A).obj C ≅ (ihom B).obj C where
  hom := (pre e.inv).app C
  inv := (pre e.hom).app C
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_pre_app, ← Category.id_comp ((pre e.inv).app C), uncurry_pre_app,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_pre_app, ← Category.id_comp ((pre e.hom).app C), uncurry_pre_app,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Universe lift preserves and reflects `IsLeftExact`. -/
theorem isLeftExact_ulift_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftExact ((SSet.uliftFunctor.{v, u}).map f) ↔ IsLeftExact f := by
  unfold IsLeftExact
  rw [isKappaLeftExact_iff_op, isKappaLeftExact_iff_op]
  have hNat : SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) =
      (uliftOpIso.{u, v} A).hom ≫ (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) ≫
        (uliftOpIso.{u, v} B).inv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hLift : IsKappaRightExact ((SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f))
        Cardinal.aleph0.{max u v} ↔
      IsKappaRightExact (SSet.opFunctor.map f) Cardinal.aleph0.{u} := by
    have h1 := isKappaRightExact_lift_iff.{max u v, u, v}
      ((SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f)) Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h1
    exact h1.trans (isKappaRightExact_ulift_iff (SSet.opFunctor.map f) Cardinal.aleph0.{u})
  constructor
  · intro hf
    let : ((SSet.uliftFunctor.{v, u}).obj A).op.Quasicategory := hf.1
    let : ((SSet.uliftFunctor.{v, u}).obj B).op.Quasicategory := hf.2.1
    let : ((SSet.uliftFunctor.{v, u}).obj A.op).Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} A)
    let : ((SSet.uliftFunctor.{v, u}).obj B.op).Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} B)
    rw [← hLift]
    have hEq : (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) =
        (uliftOpIso.{u, v} A).inv ≫ SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) ≫
          (uliftOpIso.{u, v} B).hom := by
      rw [hNat]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hEq]
    exact (isKappaRightExact_of_isIso hf.2.2.1 (uliftOpIso.{u, v} A).inv).comp
      (hf.comp (isKappaRightExact_of_isIso hf.2.2.1 (uliftOpIso.{u, v} B).hom))
  · intro hf
    let : A.op.Quasicategory := hf.1
    let : B.op.Quasicategory := hf.2.1
    let : ((SSet.uliftFunctor.{v, u}).obj A.op).Quasicategory :=
      (quasicategory_ulift_iff A.op).2 inferInstance
    let : ((SSet.uliftFunctor.{v, u}).obj B.op).Quasicategory :=
      (quasicategory_ulift_iff B.op).2 inferInstance
    let : ((SSet.uliftFunctor.{v, u}).obj A).op.Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} A).symm
    let : ((SSet.uliftFunctor.{v, u}).obj B).op.Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} B).symm
    have hf' := hLift.2 hf
    rw [hNat]
    exact (isKappaRightExact_of_isIso hf'.2.2.1 (uliftOpIso.{u, v} A).hom).comp
      (hf'.comp (isKappaRightExact_of_isIso hf'.2.2.1 (uliftOpIso.{u, v} B).inv))

/-- **HTT Proposition 6.1.5.2 (ambient presheaf target).** This is the presheaf instance of
`PresheafAmbient.isLeftExact_of_yoneda_giraud`, whose Giraud hypotheses are discharged for
`PresheafAmbient.presheaves E` by the presheaf Giraud lemmas. -/
theorem isLeftExact_of_yoneda_presheaves {D E : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op)
    {F : PresheafAmbient.presheaves.{u, v} D ⟶ PresheafAmbient.presheaves.{u, v} E}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hlex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F)) :
    IsLeftExact F :=
  PresheafAmbient.isLeftExact_of_yoneda_giraud hD (presheaves_admitsSmallColimits E)
    (presheaves_hasSmallUniversalColimits E) (PresheafAmbient.hasDisjointCoproducts E)
    (PresheafAmbient.isEffectiveGroupoid E) F hF hlex

private theorem admitsFiniteColimits_op_ulift {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{v, u}).obj D).op := by
  let U := SSet.uliftFunctor.{v, u}
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 inferInstance
  let : (U.obj D).op.Quasicategory := HigherToposTheory.quasicategory_op
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun m ↦ by
    have : Finite (K.obj m) := inferInstance
    let : Fintype (K.obj m) := Fintype.ofFinite (K.obj m)
    exact Small.mk' ((Fintype.equivFin (K.obj m)).trans Equiv.ulift.{u}.symm)
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e := IndAmbient.shrinkLiftIso.{u, v} K
  have hJfin : J.Finite := by
    have hUJ : (U.obj J).Finite := by
      rw [← isKappaSmall_aleph0_iff.{max u v, u}]
      exact ((isKappaSmall_aleph0_iff.{max u v, u} K).2 hK).of_mono e.hom
    rw [← isKappaSmall_aleph0_iff.{max u v, u}] at hUJ
    rw [← isKappaSmall_aleph0_iff.{u, u}]
    exact (isKappaSmall_ulift_iff.{u, v, u} J Cardinal.aleph0.{u}).1 hUJ
  let : J.Finite := hJfin
  let p₀ : J ⟶ D.op := fullyFaithfulSSetULift.{u, v}.preimage (e.hom ≫ p ≫ (uliftOpIso.{u, v} D).hom)
  have hp₀ : U.map p₀ = e.hom ≫ p ≫ (uliftOpIso.{u, v} D).hom :=
    fullyFaithfulSSetULift.{u, v}.map_preimage _
  obtain ⟨q₀, hq₀_base, hq₀_colim⟩ := hD J p₀
  let q : simplicialRightCone K ⟶ (U.obj D).op :=
    simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, v} q₀ ≫ (uliftOpIso.{u, v} D).inv
  have hq_base : simplicialRightConeDiagram.app K ≫ q = p := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Category.assoc,
      ← Category.assoc (simplicialRightConeDiagram.app _), IndAmbient.liftCone_diagram]
    change e.inv ≫ U.map (simplicialJoinInl J Δ[0] ≫ q₀) ≫ (uliftOpIso.{u, v} D).inv = p
    rw [hq₀_base, hp₀, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  have hq_colim : IsColimitDiagram q := by
    have h1 : IsColimitDiagram (IndAmbient.liftCone.{u, v} q₀) :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, v} q₀).2 hq₀_colim
    have h2 : IsColimitDiagram (simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, v} q₀) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) (IndAmbient.liftCone.{u, v} q₀)).1 h1
    rw [show q = (simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, v} q₀) ≫
      (uliftOpIso.{u, v} D).inv from (Category.assoc _ _ _).symm]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (uliftOpIso.{u, v} D).inv) _).2 h2
  exact ⟨q, hq_base, hq_colim⟩

/-- For a reflective localization `L ⊣ R` (`R` fully faithful), the counit gives `R ≫ L ~ 𝟙 Y`.
This is `IsQuasicategoryLeftAdjoint.areHomotopic_counit`, kept under this name for downstream
users. -/
theorem areHomotopic_right_comp_left_id {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    AreHomotopic (R ≫ L) (𝟙 Y) :=
  adj.areHomotopic_counit hR

/-- **HTT Proposition 6.1.5.2 (∞-topos target).** Let `D` be a small ∞-category admitting finite
limits (`AdmitsFiniteColimits D.op`), and let `Y` be an ∞-topos (`IsInfinityTopos.{u, v} Y`).
If `F : PresheafAmbient.presheaves.{u, v} D ⟶ Y` preserves `u`-small colimits and
`PresheafAmbient.yoneda.{u, v} D ≫ F` is left exact, then `F` is left exact. -/
theorem isLeftExact_of_yoneda_isInfinityTopos {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) {F : PresheafAmbient.presheaves.{u, v} D ⟶ Y}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hlex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F)) :
    IsLeftExact F := by
  have hYColim : PresheafAmbient.AdmitsSmallColimits.{u} Y := hY.admitsSmallColimits
  obtain ⟨E, _, L, R, adj, hR, hL, _, _⟩ := hY
  let PD := PresheafAmbient.presheaves.{u, v} D
  let PE := PresheafAmbient.presheaves.{u, v} E
  let D' := PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)
  let : PD.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 (functorSimplicialSet_quasicategory _ _)
  let : PE.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves E)).2 (functorSimplicialSet_quasicategory _ _)
  let : D'.Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D).2 inferInstance)
  let : ((ihom PD).obj PE).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D').obj PE).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom PD).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D').obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hRL : AreHomotopic (R ≫ L) (𝟙 Y) := areHomotopic_right_comp_left_id adj hR
  -- Step 1: Extend `yoneda D ≫ F ≫ R` to a colimit-preserving `Ftilde : P(D) ⟶ P(E)`.
  have hEqPE : SimplicialMap.IsCategoricalEquivalence
      (PresheafAmbient.yonedaRestriction.{u, v} D PE) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction D
        (admitsSmallColimits_presheaves E))
  let CcolPE := PresheafAmbient.colimitPreservingFunctors.{u, v} D PE
  let : (CcolPE : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  have hEss : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, v} D PE)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hEqPE).2
  obtain ⟨v0, ⟨e0⟩⟩ := hEss.mem_essImage
    (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv D' PE
      (PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R)))
  induction v0 using HomotopyCategory.rec with
  | mk v0 =>
    let Ftilde : PD ⟶ PE := (SSet.functionSpaceVertexEquiv PD PE).symm v0.val
    have hFtilde_colim : PresheafAmbient.PreservesSmallColimits.{u} Ftilde :=
      (mem_fullSubcategory_obj_zero _ _).1 v0.property
    have hFtilde_restr : AreHomotopic (PresheafAmbient.yoneda.{u, v} D ≫ Ftilde)
        (PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R) := by
      have hv : (PresheafAmbient.yonedaRestriction.{u, v} D PE).app (op ⦋0⦌) v0 =
          SSet.functionSpaceVertexEquiv D' PE (PresheafAmbient.yoneda.{u, v} D ≫ Ftilde) := by
        change ((pre (PresheafAmbient.yoneda.{u, v} D)).app PE).app (op ⦋0⦌) v0.val = _
        rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv PD PE) v0.val,
          ← functionSpaceVertexEquiv_pre]
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ e0⟩
    -- Step 2: `yoneda D ≫ F ≫ R` is left exact because `R` is a right adjoint.
    let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
      (quasicategory_ulift_iff D).2 inferInstance
    have hD'_lim : AdmitsFiniteColimits D'.op :=
      admitsFiniteColimits_op_ulift (admitsFiniteColimits_op_ulift hD)
    have hFR_lex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R) := by
      refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD'_lim _).2 fun K _ q hq ↦ ?_
      have h1 : IsLimitDiagram (q ≫ PresheafAmbient.yoneda.{u, v} D ≫ F) :=
        hlex.isLimitDiagram_postcomp inferInstance hq
      have h2 : IsLimitDiagram ((q ≫ PresheafAmbient.yoneda.{u, v} D ≫ F) ≫ R) :=
        adj.isLimitDiagram_comp _ h1
      simpa only [Category.assoc] using h2
    -- Step 3: `Ftilde` is left exact by `isLeftExact_of_yoneda_presheaves`.
    have hFtilde_lex : IsLeftExact Ftilde :=
      isLeftExact_of_yoneda_presheaves hD hFtilde_colim
        (IsLeftExact.of_homotopic hFR_lex hFtilde_restr.symm)
    -- Step 4: `Ftilde ≫ L` is left exact, preserves small colimits, and agrees with `F` on `D`.
    have hFL_lex : IsLeftExact (Ftilde ≫ L) := hFtilde_lex.comp hL
    have hFL_colim : PresheafAmbient.PreservesSmallColimits.{u} (Ftilde ≫ L) :=
      fun {_} _ q hq ↦ adj.isColimitDiagram_comp (q ≫ Ftilde) (hFtilde_colim q hq)
    have hFL_restr : AreHomotopic (PresheafAmbient.yoneda.{u, v} D ≫ (Ftilde ≫ L))
        (PresheafAmbient.yoneda.{u, v} D ≫ F) := by
      have h1 : AreHomotopic ((PresheafAmbient.yoneda.{u, v} D ≫ Ftilde) ≫ L)
          ((PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R) ≫ L) :=
        hFtilde_restr.comp_right L
      have h2 : AreHomotopic ((PresheafAmbient.yoneda.{u, v} D ≫ F) ≫ (R ≫ L))
          ((PresheafAmbient.yoneda.{u, v} D ≫ F) ≫ 𝟙 Y) :=
        hRL.comp_left (PresheafAmbient.yoneda.{u, v} D ≫ F)
      simp only [Category.assoc, Category.comp_id] at h1 h2 ⊢
      exact h1.trans h2
    -- Step 5: Full faithfulness of `yonedaRestriction D Y` gives `Ftilde ≫ L ~ F`.
    have hEqY : SimplicialMap.IsCategoricalEquivalence
        (PresheafAmbient.yonedaRestriction.{u, v} D Y) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (PresheafAmbient.categoricalEquivalences_yonedaRestriction D hYColim)
    let CcolY := PresheafAmbient.colimitPreservingFunctors.{u, v} D Y
    let : (CcolY : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
    let mkVY (H : PD ⟶ Y) (hH : PresheafAmbient.PreservesSmallColimits.{u} H) :
        (CcolY : SSet.{max (u + 1) v}) _⦋0⦌ :=
      ⟨SSet.functionSpaceVertexEquiv PD Y H, (mem_fullSubcategory_obj_zero _ _).2 (by
        have hv : (SSet.functionSpaceVertexEquiv PD Y).symm
            (SSet.HomotopyCategory.objEquiv (HomotopyCategory.mk
              (SSet.functionSpaceVertexEquiv PD Y H))) = H :=
          Equiv.symm_apply_apply _ H
        show PresheafAmbient.PreservesSmallColimits.{u} _
        rw [hv]
        exact hH)⟩
    have hMapVY (H : PD ⟶ Y) (hH : PresheafAmbient.PreservesSmallColimits.{u} H) :
        (PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) (mkVY H hH) =
          SSet.functionSpaceVertexEquiv D' Y (PresheafAmbient.yoneda.{u, v} D ≫ H) := by
      change ((pre (PresheafAmbient.yoneda.{u, v} D)).app Y).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv PD Y H) = _
      rw [← functionSpaceVertexEquiv_pre]
    obtain ⟨eY⟩ := hFL_restr
    have hRestrIsoY : HomotopyCategory.mk
        ((PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) (mkVY (Ftilde ≫ L) hFL_colim)) ≅
        HomotopyCategory.mk
          ((PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) (mkVY F hF)) := by
      rw [hMapVY (Ftilde ≫ L) hFL_colim, hMapVY F hF]
      exact eqToIso (congrArg HomotopyCategory.mk
          (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm) ≪≫
        eY ≪≫
        eqToIso (congrArg HomotopyCategory.mk
          (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _))
    obtain ⟨ffY⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1 hEqY).1.ordinary
    have hIsoY : HomotopyCategory.mk (mkVY (Ftilde ≫ L) hFL_colim) ≅
        HomotopyCategory.mk (mkVY F hF) :=
      ffY.preimageIso hRestrIsoY
    have hFLF : AreHomotopic (Ftilde ≫ L) F := by
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨(mapHomotopyCategory CcolY.ι).mapIso hIsoY⟩
    exact IsLeftExact.of_homotopic hFL_lex hFLF

end

end HigherToposTheory
