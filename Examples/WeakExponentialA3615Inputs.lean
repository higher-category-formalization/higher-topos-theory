module

import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter4.WeakExponentialLimit.Recognition
import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEquivalence
import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEdge
import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitReadback
import HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonSymmetricUnit
import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialInterchange
import HigherToposTheory.Chapter4.WeakExponentialLimit.StationarySymmetricUnit
import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedMateEquivalence
import HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantCartesianProduct
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter4.WeakExponentialLimit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all Examples.WeakExponentialExponentMate
import all Examples.WeakExponentialCofinalUnit

/-!
# Consolidated focused compatibility for the verified HTT A.3.6.15 inputs

This module imports in one environment:
- localized model recognition (`Recognition`, keeping `HomotopicallySurjective`
  explicit for the derived counit comparison endofunctor),
- general canonical end comparison (`EndComparisonEquivalence`),
- stationary-boundary surjectivity and projective classifier edge
  (`ClassifierEdge`, `ClassifierEndReadback`),
- original product evaluation transport and the diagonal evaluation test
  (`GeneralCoherentMateAssembly`), and
- symmetric unit readback (`SymmetricUnitReadback`, `OneSkeletonSymmetricUnit`,
  `StationarySymmetricUnit`).

On the four-element chain `Fin 4` with minimum product and target `1`, taking
`Z(a) = (a ⇒ 1)` (`3, 3, 1, 1`) gives a genuinely moving diagram whose realized
diagonal evaluation tests are all bijective, discharging `DiagonalEquivalences`
on the realized end mate in the same environment where the canonical end
comparison and stationary readback supply the moving symmetric adjunction.

Full HTT Proposition A.3.6.15 is **not** claimed here: density of the
simplicial presentation, the derived counit comparison endofunctor
(`HomotopicallySurjective`), `LocalizedWeakExponential` (automatically
discharged when `d.Y` is fibrant or `M` is right proper), and pointwise right
adjoints to `(- × a)` on `modelBifibrantNerve N` (Adjoint Functor Theorem,
HTT 5.5.2.9) remain explicit hypotheses in
`conditional_dugger_weakExponential_boundary`, while the coherent binary
product `mul₀`, `CartesianProductInterchange`, `ProductComparison`,
`CartesianAt`, `diagonalTest` bijectivity, `DiagonalEquivalences`, and the
realized original mate equivalence are now all discharged by
`isHomotopyLimit_zCone_of_duggerPresentation`.
-/

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite OrderDual SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
  HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

local instance : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op

private def heytingZ : Aᵒᵖ ⥤ A where
  obj a := implication a.unop 1
  map {a b} f := by
    have hab : b.unop ≤ a.unop := leOfHom f.unop
    apply homOfLE
    dsimp [implication]
    by_cases ha : a.unop ≤ 1
    · have hb : b.unop ≤ 1 := le_trans hab ha
      simp [ha, hb]
    · by_cases hb : b.unop ≤ 1
      · simp [ha, hb]
      · simp [ha, hb]

private def heytingProduct : Index A ⥤ A :=
  ((first ⋙ heytingZ).prod' second) ⋙ minimum

private def heytingEvaluation : Cocone heytingProduct where
  pt := 1
  ι :=
    { app := fun p ↦ homOfLE (by
        change min (implication (ofDual p.val.1) 1) p.val.2 ≤ (1 : A)
        have h : p.val.2 ≤ ofDual p.val.1 := p.property
        by_cases hp : p.val.2 ≤ 1
        · exact (min_le_right _ _).trans hp
        · have ha : ¬ ofDual p.val.1 ≤ 1 := fun hle ↦ hp (h.trans hle)
          simp [implication, ha])
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- Moving Heyting-implication input `Z = (3, 3, 1, 1)` into `X = 1` on `(Fin 4, min)`. -/
private def heytingInput : ModelDiagram A A where
  X := 1
  Y := 𝟭 A
  Z := heytingZ
  P := heytingProduct
  fst := { app := fun _ ↦ homOfLE (min_le_left _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  snd := { app := fun _ ↦ homOfLE (min_le_right _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  eval := heytingEvaluation.ι

private abbrev I₀ := Raised.{0,0} A
private abbrev J₀ := nerve (Index I₀)
private abbrev r₀ : ModelNerve.{0,0,0} A ⟶ C := nerveMap AsSmall.down

set_option backward.isDefEq.respectTransparency false in
private theorem heytingRealizedProduct :
    ModelDiagram.realizedP.{0,0,0,0} heytingInput r₀ =
      ModelDiagram.productDiagram.{0,0,0,0} heytingInput r₀ mul := by
  apply ext_from_vertices
  intro v
  apply nerveEquiv.injective
  simp only [ModelDiagram.productDiagram, mul, NatTrans.comp_app, ConcreteCategory.comp_apply,
    lift_app_value, nerveProdComparison_app]
  rfl

private theorem heytingProjectionEdge {F G : J₀ ⟶ C} (H : J₀ ⊗ Δ[1] ⟶ C)
    (h : SSet.ι₀ ≫ H = F ∧ SSet.ι₁ ≫ H = G) : ∃ e : DiagramEdge F G, diagramEdgeCylinder e = H := by
  refine ⟨⟨SSet.yonedaEquiv (curry H), ?_, ?_⟩, ?_⟩
  · exact (LeftExtension.curry_edge_face H 1).trans (congrArg diagramVertex h.1)
  · exact (LeftExtension.curry_edge_face H 0).trans (congrArg diagramVertex h.2)
  · change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H))) = H
    rw [Equiv.symm_apply_apply, uncurry_curry]

private theorem heytingProductComparison :
    ∃ p : ProductComparison.{0,0,0,0} heytingInput r₀ mul,
      ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a))) := by
  obtain ⟨f, hf⟩ := heytingProjectionEdge _ (ModelDiagram.realizedFst_endpoints.{0,0,0,0} heytingInput r₀)
  obtain ⟨g, hg⟩ := heytingProjectionEdge _ (ModelDiagram.realizedSnd_endpoints.{0,0,0,0} heytingInput r₀)
  let P := ModelDiagram.realizedP.{0,0,0,0} heytingInput r₀
  let T := ModelDiagram.productDiagram.{0,0,0,0} heytingInput r₀ mul
  obtain ⟨c, hc, ht⟩ : ∃ c : DiagramEdge P T,
      (∀ a, IsIso (homMk (c.map (PointwiseIsomorphisms.evaluation J₀ C a)))) ∧
      ∀ {F : J₀ ⟶ C} (e : DiagramEdge P F),
        ∃ e' : DiagramEdge T F, Nonempty (c.CompStruct e' e) := by
    rw [show T = P from heytingRealizedProduct.symm]
    refine ⟨SSet.Edge.id _, ?_, fun e ↦ ⟨e, ⟨SSet.Edge.CompStruct.idComp e⟩⟩⟩
    intro a
    rw [SSet.Edge.map_id, SSet.HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨f', ⟨tf⟩⟩ := ht f
  obtain ⟨g', ⟨tg⟩⟩ := ht g
  exact ⟨⟨c, f', g', f, g, tf, tg, hf, hg⟩, hc⟩

private theorem chainHomExt₀ {V W : C.HomotopyCategory} (f g : V ⟶ W) : f = g := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  rw [show e = e' from nerve.homEquiv.injective (Subsingleton.elim _ _)]

set_option backward.isDefEq.respectTransparency false in
/-- Every realized diagonal evaluation test is bijective for the moving Heyting
diagram `Z(a) = (a ⇒ 1)`. -/
private theorem heytingDiagonalTest_bijective
    (p : ProductComparison.{0,0,0,0} heytingInput r₀ mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a))))
    (a : A) (W : C.HomotopyCategory) :
    Function.Bijective (p.diagonalTest hp a W) := by
  refine ⟨fun f g _ ↦ chainHomExt₀ f g, ?_⟩
  intro g
  let w := HomotopyCategory.objEquiv W
  let y := (ModelDiagram.realizedY.{0,0,0,0} heytingInput r₀).app (op ⦋0⦌)
    (nerveEquiv.symm (ULift.up a : I₀))
  let L₀ := atPoint C (SSet.yonedaEquiv.symm y) ≫ mul
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom g
  have hi : nerveEquiv (L₀.app (op ⦋0⦌) w) ≤ 1 := leOfHom (nerve.homEquiv e)
  have hL : nerveEquiv (L₀.app (op ⦋0⦌) w) = min (nerveEquiv w) a := by
    rw [show L₀.app (op ⦋0⦌) w = _ from fixedProduct_app_vertex mul y w]
    simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  rw [hL] at hi
  have hw : nerveEquiv w ≤ implication a 1 := (minimum_gc a (nerveEquiv w) 1).1 hi
  let z := (ModelDiagram.realizedZ.{0,0,0,0} heytingInput r₀).app (op ⦋0⦌)
    (nerveEquiv.symm (op (ULift.up a : I₀)))
  have hz : nerveEquiv z = implication a 1 := rfl
  let f : C.Edge w z := nerve.homEquiv.symm (homOfLE (hz ▸ hw))
  exact ⟨homMk f, chainHomExt₀ _ _⟩

/-- Consolidated moving compatibility check: in one environment, the moving
Heyting diagram satisfies `DiagonalEquivalences` via `diagonalEquivalences_iff`,
while the canonical end comparison (`5b644d95`), boundary-normalization
surjectivity and classifier edge (`dfda5d50`, `a0c5cac6`), and symmetric unit
readbacks (`1d8b93b0`, `53a86b86`) all produce the moving symmetric adjunction
and preserve the limit of the opposite moving cocone. -/
example :
    heytingZ.obj (op 0) ≠ heytingZ.obj (op 2) ∧
    (∃ (p : ProductComparison.{0,0,0,0} heytingInput r₀ mul)
      (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a)))),
      let x := ModelDiagram.realizedX.{0,0,0,0} heytingInput r₀
      let m := fun i : A ↦ MappingEnd.edgeAt
        (p.matePoint hp (chosen.exponential x) (chosen.realizedEndMate.{0,0,0,0} heytingInput r₀))
        (SSet.Edge.id (X := nerve I₀ᵒᵖ) (nerveEquiv.symm (op (ULift.up i : I₀)))).edge
      m 0 ≠ m 2 ∧
      DiagonalEquivalences
        (p.matePoint hp (chosen.exponential x) (chosen.realizedEndMate.{0,0,0,0} heytingInput r₀))) ∧
    IsQuasicategoryLeftAdjoint L R ∧
    (∃ η : AdjunctionUnitTransformation L R,
      η.IsUnit ∧ (η.component (point 0)).edge ≠ (Edge.id (point 0)).edge ∧
      ∀ a, chosen.SymmetricUnitTriangles (point 1) interchange a (η.component a).edge) ∧
    (∃ e : ((ihom C).obj C).Edge (diagramVertex (𝟙 C)) (diagramVertex (L ≫ R)),
      ∃ s : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R), ClassifiedEndSectionMatchesEdge s e) ∧
    IsLimitDiagram (oppositeCoconeDiagram originalDiagram ≫ R) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := heytingProductComparison
    refine ⟨p, hp, ?_, (p.diagonalEquivalences_iff hp chosen).2 (heytingDiagonalTest_bijective p hp)⟩
    intro h
    have src (i : A) :
        nerveEquiv (C.δ 1 (MappingEnd.edgeAt
          (p.matePoint hp (chosen.exponential (ModelDiagram.realizedX.{0,0,0,0} heytingInput r₀))
            (chosen.realizedEndMate.{0,0,0,0} heytingInput r₀))
          (SSet.Edge.id (X := nerve I₀ᵒᵖ) (nerveEquiv.symm (op (ULift.up i : I₀)))).edge)) =
        implication i 1 := by
      obtain ⟨_, _, _, _, f, _, hf, _⟩ := p.matePoint_transposes hp chosen i
      exact congrArg nerveEquiv ((congrArg (C.δ 1) hf.symm).trans f.src_eq)
    have eq := (src 0).symm.trans ((congrArg (fun e ↦ nerveEquiv (C.δ 1 e)) h).trans (src 2))
    exact (by decide : (3 : A) ≠ 1) eq
  · -- Canonical end comparison (5b644d95) composed directly with SymmetricUnitReadback (1d8b93b0):
    exact chosen.symmetricAdjunction_of_end_inverse (point 1) interchange
      (hasSimplicialHomotopyInverse_rightTransformationsToEnd (𝟙 C) (L ≫ R))
  · -- Stationary-boundary surjectivity (a0c5cac6 / dfda5d50) + stationary readback (53a86b86):
    have _ := chosen.exists_symmetricUnit_of_end_surjective (point 1) interchange
      (fun s ↦ rightTransformationsToEnd_surjective s)
    obtain ⟨η, hu, ht, _⟩ := chosen.exists_stationary_symmetricUnit (point 1) interchange
    exact ⟨η, hu, unitAtZero_moves _, ht⟩
  · obtain ⟨s, _⟩ := chosen.exists_symmetricUnitEnd_triangles (point 1) interchange
    obtain ⟨e, he⟩ := ClassifierEdge.exists_classifiedEndSectionMatchesEdge s
    exact ⟨e, s, he⟩
  · exact chosen.isLimitDiagram_oppositeCocone_of_interchange interchange (point 1) originalDiagram
      ((isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCocone_isColimit⟩)

/-- Explicit checked boundary for HTT Proposition A.3.6.15: localized Dugger
model recognition (`9c354ba6`), coherent bifibrant-nerve binary product
`exists_cartesianProduct_modelBifibrantNerve`, `CartesianProductInterchange`,
`ProductComparison` / `CartesianAt` / `diagonalTest` bijectivity, and the
realized original mate equivalence, composed via
`isHomotopyLimit_zCone_of_duggerPresentation`.
The remaining explicit obligations are:
(1) a left-proper simplicial presentation `adj : L₀ ⊣ G₀` (`N ⇄ M`),
(2) `HomotopicallySurjective hI adj` (derived counit comparison endofunctor),
(3) `LocalizedWeakExponential` on the diagonal (discharged automatically if
`∀ a, IsFibrant (d.Y.obj a)` or `IsRightProper M`), and
(4) pointwise right adjoints to `(- × a)` on `modelBifibrantNerve N`
(Adjoint Functor Theorem, HTT 5.5.2.9). -/
theorem conditional_dugger_weakExponential_boundary.{u}
    {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
    [Category.{u} N] [ModelCategory N] {L₀ : N ⥤ M} {G₀ : M ⥤ N} {adj : L₀ ⊣ G₀}
    [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N]
    {P₀ : Type u} [PartialOrder P₀] [OrderTop P₀]
    [HasColimitsOfShape (BelowTop P₀) M] [HasLimitsOfShape (BelowTop P₀)ᵒᵖ M]
    {d : ModelDiagram P₀ M} (H : ModelHypotheses.{u,u+1,u,u} d)
    (q : IsQuillenAdjunction adj)
    {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
    (hN : IsSimplicialModelCategory.{u} N) (hP : IsLeftProper N)
    (hDerivedCounit : HomotopicallySurjective hI adj)
    (hw : ∀ a : P₀, LocalizedWeakExponential
      (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) (d.eval.app (diagonal a)))
    (hExp : ∀ (m : ModelCategory N), letI := m
      IsSimplicialModelCategory.{u} N →
        let C₀ := modelBifibrantNerve.{u,u+1,u} N
        ∀ (mul₀ : C₀ ⊗ C₀ ⟶ C₀),
          IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀ →
          ∀ a : C₀ _⦋0⦌, ∃ g : C₀ ⟶ C₀,
            IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (SSet.const a) ≫ mul₀) g) :
    IsHomotopyLimit d.zCone :=
  isHomotopyLimit_zCone_of_duggerPresentation H q hI hN hP hDerivedCounit hw hExp

end

end WeakExponentialExponentMateExamples
