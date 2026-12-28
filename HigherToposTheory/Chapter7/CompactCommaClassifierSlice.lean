module

public import HigherToposTheory.Chapter7.CompactCommaClassifierShape
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration

/-! Rectify the target of the actual presheaf diagram arrow without changing
its source, then use the original diagram slice. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
private theorem exists_arrowFamily_in_fixedTargetSlice
    {C T : SSet.{u}} [C.Quasicategory] (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (v : C _⦋0⦌) (h : AreHomotopic (a ≫ arrowEndpoint C 1) (SSet.const v)) :
    ∃ (b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (d : T ⟶ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)),
      b ≫ arrowEndpoint C 0 = a ≫ arrowEndpoint C 0 ∧
      b ≫ arrowEndpoint C 1 = SSet.const v ∧
      AreHomotopic a b ∧
      AreHomotopic (d ≫ overcategoryArrow (SSet.const v)) b := by
  let E := (ihom (Δ[1] : SSet.{u})).obj C
  let p := arrowEndpoints C
  let r := lift (a ≫ arrowEndpoint C 0) (SSet.const v)
  let J := coherentIso.{u}
  let j (x : J _⦋0⦌) : T ⟶ T ⊗ J := lift (𝟙 T) (SSet.const x)
  let : J.KanComplex := coherentIso_kanComplex
  let : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (C ⊗ C).Quasicategory := quasicategory_of_innerFibration (snd C C)
  have hEnd : AreHomotopic (a ≫ p) r := by
    simpa only [p, r, arrowEndpoints, comp_lift] using
      (AreHomotopic.refl (a ≫ arrowEndpoint C 0)).lift h
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hEnd
  let i := T ◁ coherentIso.sourceInclusion.{u}
  let t := stdSimplex.isTerminalObj₀.{u}.from T
  let w : T ⟶ T ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 T) t
  have hw₀ : w ≫ i = j coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · simp only [w, i, j, Category.assoc, whiskerLeft_snd,
        coherentIso.sourceInclusion_eq_const, SSet.comp_const, lift_snd]
  let : Mono coherentIso.sourceInclusion.{u} := stdSimplex.isTerminalObj₀.mono_from _
  have hi : categoricalAnodyneExtensions i :=
    ⟨inferInstanceAs (Mono ((tensorLeft T).map coherentIso.sourceInclusion.{u})),
      coherentIso.categoricalEquivalence_sourceInclusion.whiskerLeft T⟩
  have hp : categoricalFibrations p :=
    categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_arrowEndpoints C)
  have hSquare : CommSq (fst T (Δ[0] : SSet.{u}) ≫ a) i p H := by
    constructor
    have he : i ≫ H = fst T (Δ[0] : SSet.{u}) ≫ (j coherentIso.x₀ ≫ H) := by
      rw [← hw₀, ← Category.assoc, ← Category.assoc]
      have hf : fst T (Δ[0] : SSet.{u}) ≫ w = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [w, Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hf, Category.id_comp]
    rw [Category.assoc, he, h₀]
  obtain ⟨L⟩ := ((hp i hi).sq_hasLift hSquare).exists_lift
  let b : T ⟶ E := j coherentIso.x₁ ≫ L.l
  have hb : b ≫ p = r := by
    change (j coherentIso.x₁ ≫ L.l) ≫ p = r
    rw [Category.assoc, L.fac_right]
    exact h₁
  have hb₀ : b ≫ arrowEndpoint C 0 = a ≫ arrowEndpoint C 0 := by
    simpa only [p, r, arrowEndpoints, Category.assoc, lift_fst] using
      (congrArg (· ≫ fst C C) hb)
  have hb₁ : b ≫ arrowEndpoint C 1 = SSet.const v := by
    simpa only [p, r, arrowEndpoints, Category.assoc, lift_snd] using
      (congrArg (· ≫ snd C C) hb)
  have hAb : AreHomotopic a b := by
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨L.l, ?_, rfl⟩
    change j coherentIso.x₀ ≫ L.l = a
    rw [← hw₀, Category.assoc, L.fac_left]
    simp only [w, ← Category.assoc, lift_fst, Category.id_comp]
  let z : (Δ[0] : SSet.{u}) ⟶ C := SSet.const v
  let M := fixedTargetArrowFiber z
  let v' : T ⟶ M := pullback.lift b t (by rw [hb₁, SSet.comp_const])
  let : (simplicialOvercategory z).Quasicategory := quasicategory_simplicialOvercategory z
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) z) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 (arrowTarget_innerFibration (X := C))))
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : M.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) z)
  obtain ⟨e, -, he⟩ := PresheafToposCotensors.exists_homotopyInverse
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber z)
  refine ⟨b, v' ≫ e, hb₀, hb₁, hAb, ?_⟩
  have hc := ((he.comp_left v').comp_right (pullback.fst (arrowEndpoint C 1) z))
  have hp' : v' ≫ pullback.fst (arrowEndpoint C 1) z = b := pullback.lift_fst _ _ _
  rw [Category.comp_id, hp'] at hc
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- The original family of presheaf arrows gives a family in the slice over
the actual fixed presheaf diagram. The comparison first keeps the source
strictly fixed and then uses the join-model slice. -/
theorem exists_parameterizedCompactCommaPresheafDiagramSlice
    {S X : SSet.{u + 1}}
    {c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}}
    {c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}}
    (h : AreHomotopic (((S ⊗ X).op.op ◁ nerveMap (unpointedDegreeCoreIndex.{u + 1})) ≫ c)
      ((opFunctor.map (opFunctor.map (fst S X)) ▷ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ)) ≫ c₀)) :
    let K := (simplexCategoryNerve.{u + 1}).op
    let P := functorSimplicialSet S spaces.{u}
    let W := functorSimplicialSet K P
    let I := (functorSimplicialSetVertexEquiv K P).symm (compactCommaPresheafClassifierDiagram c₀)
    let a := curry (parameterizedCompactCommaPresheafDiagramArrow c)
    ∃ (b : X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj W)
      (d : X ⟶ InternalLeftFibration.DiagramSlice I),
      b ≫ arrowEndpoint W 0 = a ≫ arrowEndpoint W 0 ∧
      b ≫ arrowEndpoint W 1 = SSet.const I ∧
      AreHomotopic a b ∧
      AreHomotopic (d ≫ overcategoryArrow (SSet.const I)) b := by
  intro K P W I a
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : W.Quasicategory := functorSimplicialSet_quasicategory _ _
  apply exists_arrowFamily_in_fixedTargetSlice a I
  have h' := areHomotopic_parameterizedCompactCommaPresheafDiagramArrow_target h
  change AreHomotopic (curry (parameterizedCompactCommaPresheafDiagramArrow c) ≫ arrowEndpoint W 1) _
  rw [curry_arrowEndpoint]
  exact h'

end HigherToposTheory
