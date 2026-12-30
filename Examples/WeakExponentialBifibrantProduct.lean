module

import HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantCartesianProduct
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
import Mathlib.CategoryTheory.Limits.Lattice
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all Examples.WeakExponentialCoherentProduct
import all Examples.WeakExponentialRealizedMateEquivalence
import all Examples.WeakExponentialExponentMate

/-!
# Moving fixtures for bifibrant-nerve Cartesian products and right-proper localization (HTT A.3.6.15)

1. **Simplicial model category fixture (`SharpEnrichment.{0}` = `MarkedSSet.{0}`)**:
   Using the absolute marked simplicial model of `Cat∞` (`exists_absoluteSimplicialModelNerveIso`),
   - `exists_cartesianProduct_modelBifibrantNerve` constructs a coherent binary product
     `mul₀` on `C₀ = modelBifibrantNerve SharpEnrichment.{0}` right adjoint to the diagonal;
   - `exists_cartesianProductInterchange_of_diagonalAdjunction` derives
     `CartesianProductInterchange mul₀`;
   - on a genuinely moving diagram `d : ModelDiagram (Fin 2) SharpEnrichment.{0}` whose
     transition morphism `Y(0) ⟶ Y(1)` is a fibrant resolution of the non-weak-equivalence
     flat collapse `Δ[1]♭ ⟶ Δ[0]♭` (hence not invertible even in the homotopy category
     `C₀.HomotopyCategory`), `exists_cartesianProductComparison_of_diagonalAdjunction`
     assembles `CartesianMultiplication mul₀` and `ProductComparison d r mul₀` with pointwise
     invertible comparison for `r = quillenRealization hG hI hG (𝟭 SharpEnrichment.{0})`.

2. **Right-proper localization fixture (`Fin 4`, moving Heyting diagram)**:
   Without invoking any `[IsFibrant (d.Y.obj a)]` instance, `ModelWeakExponential.localized_of_rightProper`
   upgrades the moving Heyting-implication weak exponentials (`Y = (0, 1, 3, 3)`, `X = 1`,
   `Z = (3, 3, 1, 1)`) to `LocalizedWeakExponential` at all four indices of `Fin 4`.
-/

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
  HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.CatInfinityMarkedModel HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace WeakExponentialBifibrantProductExamples

noncomputable section

set_option backward.isDefEq.respectTransparency false

section MarkedSimplicialModelFixture

local instance : EnrichedOrdinaryCategory SSet.{0} SharpEnrichment.{0} :=
  sharpEnrichedOrdinaryCategory

private abbrev flatCollapse : flat.obj (Δ[1] : SSet.{0}) ⟶ flat.obj Δ[0] :=
  flat.map (stdSimplex.isTerminalObj₀.from Δ[1])

private theorem flatCollapse_not_weakEquivalence (m : ModelCategory MarkedSSet.{0}) :
    letI := m
    weakEquivalences MarkedSSet.{0} = absoluteCartesianEquivalences →
      ¬ WeakEquivalence flatCollapse := by
  intro hW hw
  rw [weakEquivalence_iff, hW] at hw
  have hCart : IsCartesianEquivalence
      (flatOverPointMap (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))) := by
    have heq : overPointFunctor.map flatCollapse =
        flatOverPointMap (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) := by
      ext1
      rfl
    change IsCartesianEquivalence (overPointFunctor.map flatCollapse) at hw
    rwa [heq] at hw
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    ((isCartesianEquivalence_flatOverPointMap_iff _).1 hCart)

/-- Two-point moving functor `Fin 2 ⥤ E` picking out a single morphism `f : U ⟶ V`. -/
private def arrowFunctor {E : Type 1} [Category.{0} E] {U V : E} (f : U ⟶ V) : Fin 2 ⥤ E where
  obj i := if i = 0 then U else V
  map {i j} h :=
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 U
    | ⟨1, _⟩, ⟨1, _⟩ => 𝟙 V
    | ⟨0, _⟩, ⟨1, _⟩ => f
    | ⟨1, _⟩, ⟨0, _⟩ => ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom h)).elim
  map_id i := by fin_cases i <;> rfl
  map_comp {i j k} g h := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact (Category.id_comp (𝟙 U)).symm
    · exact (Category.id_comp f).symm
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom h)).elim
    · exact (Category.comp_id f).symm
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom g)).elim
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom g)).elim
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom h)).elim
    · exact (Category.id_comp (𝟙 V)).symm

/-- Moving `ModelDiagram (Fin 2) E` built from a fibrant arrow `f : U ⟶ V`
with `Y = (U ⟶ V)`, `Z = const V`, `X = V`, `P(a, b) = V ⨯ Y(b)`. -/
private def movingArrowDiagram {E : Type 1} [Category.{0} E] [HasBinaryProducts E]
    {U V : E} (f : U ⟶ V) : ModelDiagram (Fin 2) E where
  X := V
  Y := arrowFunctor f
  Z := (Functor.const (Fin 2)ᵒᵖ).obj V
  P :=
    { obj := fun p ↦ V ⨯ (arrowFunctor f).obj (second.obj p)
      map := fun {p q} g ↦ Limits.prod.map (𝟙 V) ((arrowFunctor f).map (second.map g))
      map_id := fun p ↦ by
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Limits.prod.map_id_id]
      map_comp := fun g h ↦ by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        ext <;> simp }
  fst :=
    { app := fun _ ↦ Limits.prod.fst
      naturality := fun _ _ _ ↦ by
        change Limits.prod.map (𝟙 V) _ ≫ Limits.prod.fst = Limits.prod.fst ≫ 𝟙 V
        rw [Limits.prod.map_fst, Category.comp_id] }
  snd :=
    { app := fun _ ↦ Limits.prod.snd
      naturality := fun _ _ g ↦ by
        change Limits.prod.map (𝟙 V) ((arrowFunctor f).map (second.map g)) ≫ Limits.prod.snd =
          Limits.prod.snd ≫ (arrowFunctor f).map (second.map g)
        rw [Limits.prod.map_snd] }
  eval :=
    { app := fun _ ↦ Limits.prod.fst
      naturality := fun _ _ _ ↦ by
        change Limits.prod.map (𝟙 V) _ ≫ Limits.prod.fst = Limits.prod.fst ≫ 𝟙 V
        rw [Limits.prod.map_fst, Category.comp_id] }

private theorem sharpBifibrantProductAndComparison {E : Type 1} [Category.{0} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{0} E] [IsLocallyPresentable.{0} E]
    {I G : MorphismProperty E} [IsSmall.{0} I] [IsSmall.{0} G]
    (hI : I.rlp = trivialFibrations E) (hG : G.rlp = fibrations E)
    (hM : IsSimplicialModelCategory.{0} E)
    {U₀ V₀ : E} (fc : U₀ ⟶ V₀) (hnw : ¬ WeakEquivalence fc) :
    let C₀ := modelBifibrantNerve.{0,1,0} E
    let r := quillenRealization hG hI hG (𝟭 E)
    let RQ := realizationFunctor.{1,0,0} r
    ∃ (_hQ : C₀.Quasicategory) (U V : E) (f : U ⟶ V)
      (mul₀ : C₀ ⊗ C₀ ⟶ C₀),
      ¬ IsIso (RQ.map f) ∧
      IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀ ∧
      Nonempty (CartesianProductInterchange mul₀) ∧
      ∃ (_cm : CartesianMultiplication mul₀)
        (p : ProductComparison.{0,1,0,0} (movingArrowDiagram f) r mul₀),
        (∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C₀ a)))) ∧
        (∀ a, p.CartesianAt a) := by
  let C₀ := modelBifibrantNerve.{0,1,0} E
  let r := quillenRealization hG hI hG (𝟭 E)
  let RQ := realizationFunctor.{1,0,0} r
  have hQ : C₀.Quasicategory := bifibrantNerve_quasicategory.{0, 1, 0, 0} E hM
  let adj : 𝟭 E ⊣ 𝟭 E := Adjunction.id
  have q : IsQuillenAdjunction adj := ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩
  have eqv : q.WeakEquivalenceCriterion := fun X Y _ _ g ↦ by
    have hg : (adj.homEquiv X Y).symm g = g := Category.comp_id (show X ⟶ Y from g)
    rw [hg]
  have hLoc : RQ.IsLocalization (weakEquivalences E) :=
    quillenRealization_isLocalization q eqv hG hI hG hM
  let := hLoc
  -- Construct a fibrant replacement `f : U ⟶ V` of the non-weak-equivalence `fc : U₀ ⟶ V₀`
  let V := FibrantObject.HoCat.resolutionObj V₀
  let iV : V₀ ⟶ V := FibrantObject.HoCat.iResolutionObj V₀
  obtain ⟨fac⟩ := HasFactorization.nonempty_mapFactorizationData
    (W₁ := trivialCofibrations E) (W₂ := fibrations E) (fc ≫ iV)
  let U : E := fac.Z
  let jU : U₀ ⟶ U := fac.i
  let f : U ⟶ V := fac.p
  have hjW : WeakEquivalence jU := (weakEquivalence_iff _).2 fac.hi.2
  have hfFib : Fibration f := (fibration_iff _).2 fac.hp
  have hUFib : IsFibrant U := by
    rw [isFibrant_iff]
    have hcomp : terminal.from U = f ≫ terminal.from V := terminalIsTerminal.hom_ext _ _
    rw [hcomp, fibration_iff]
    exact (fibrations E).comp_mem f (terminal.from V) (mem_fibrations f) (mem_fibrations _)
  have hfnw : ¬ WeakEquivalence f := by
    intro hwf
    have hcomp : WeakEquivalence (fc ≫ iV) := by
      rw [← fac.fac, weakEquivalence_iff]
      exact (weakEquivalences E).comp_mem jU f (mem_weakEquivalences jU) (mem_weakEquivalences f)
    exact hnw ((weakEquivalence_iff _).2
      ((weakEquivalences E).of_postcomp fc iV (mem_weakEquivalences iV)
        ((weakEquivalence_iff _).1 hcomp)))
  have hNotIso : ¬ IsIso (RQ.map f) := by
    intro hIso
    have hEdge : IsIso (homMk (Edge.mk' (r.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (AsSmall.up.map f))))) :=
      isIso_of_same_edge ((nerve.edgeMk (AsSmall.up.map f)).map r) _ rfl hIso
    exact hfnw ((quillenRealization_isIso_iff q eqv hG hI hG hM f).1 hEdge)
  obtain ⟨mul₀, hMul⟩ := exists_cartesianProduct_modelBifibrantNerve hM
  have hInter : Nonempty (CartesianProductInterchange mul₀) :=
    exists_cartesianProductInterchange_of_diagonalAdjunction hMul
  have hProd : ∀ p : Index (Fin 2),
      PresentsHomotopyProduct ((movingArrowDiagram f).fst.app p)
        ((movingArrowDiagram f).snd.app p) := by
    intro p
    have hFibY : IsFibrant ((arrowFunctor f).obj (second.obj p)) := by
      rcases p with ⟨⟨_, b⟩, _⟩
      fin_cases b
      · exact hUFib
      · change IsFibrant V
        infer_instance
    exact fibrantProduct_isHomotopyProduct V ((arrowFunctor f).obj (second.obj p))
  obtain ⟨cm, p, h1, h2⟩ :=
    exists_cartesianProductComparison_of_diagonalAdjunction.{0,1,0,0} hMul (movingArrowDiagram f) r
  have hfst : ∀ j, homMk (DiagramEdge.component p.firstProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramFirstProjection.{0,1,0,0} cm (movingArrowDiagram f) r) j) := by
    intro j; rw [h1]
  have hsnd : ∀ j, homMk (DiagramEdge.component p.secondProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramSecondProjection.{0,1,0,0} cm (movingArrowDiagram f) r) j) := by
    intro j; rw [h2]
  have hp := fun j ↦
    CartesianMultiplication.isIso_comparison.{0,1,0,0} cm p j (hfst j) (hsnd j) (hProd _)
  refine ⟨hQ, U, V, f, mul₀, hNotIso, hMul, hInter, cm, p, hp, fun a ↦ ?_⟩
  exact CartesianMultiplication.cartesianAt.{0,1,0,0} cm p a (hfst _) (hsnd _)

/-- On the absolute marked simplicial model of `Cat∞` (`SharpEnrichment.{0}`),
`exists_cartesianProduct_modelBifibrantNerve` produces a coherent binary product
`mul₀` on `modelBifibrantNerve SharpEnrichment.{0}` with `CartesianProductInterchange`,
and `exists_cartesianProductComparison_of_diagonalAdjunction` constructs a pointwise
invertible, fiberwise Cartesian `ProductComparison` for `quillenRealization` on a
genuinely moving diagram whose transition morphism is not invertible in the homotopy
category. -/
theorem movingMarkedSimplicialBifibrantProduct :
    ∃ (m : ModelCategory SharpEnrichment.{0}) (I G : MorphismProperty SharpEnrichment.{0}),
      letI := m
      ∃ (_hp : IsLocallyPresentable.{0} SharpEnrichment.{0})
        (_hi : IsSmall.{0} I) (_hg : IsSmall.{0} G)
        (hI : I.rlp = trivialFibrations SharpEnrichment.{0})
        (hG : G.rlp = fibrations SharpEnrichment.{0}),
        let C₀ := modelBifibrantNerve.{0,1,0} SharpEnrichment.{0}
        let r := quillenRealization hG hI hG (𝟭 SharpEnrichment.{0})
        let RQ := realizationFunctor.{1,0,0} r
        ∃ (_hQ : C₀.Quasicategory) (U V : SharpEnrichment.{0}) (f : U ⟶ V)
          (mul₀ : C₀ ⊗ C₀ ⟶ C₀),
          ¬ IsIso (RQ.map f) ∧
          IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀ ∧
          Nonempty (CartesianProductInterchange mul₀) ∧
          ∃ (_cm : CartesianMultiplication mul₀)
            (p : ProductComparison.{0,1,0,0} (movingArrowDiagram f) r mul₀),
            (∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C₀ a)))) ∧
            (∀ a, p.CartesianAt a) := by
  obtain ⟨M, G, _, hW, _, _, hM, hP, hIs, hGs, hI, hG, _⟩ :=
    exists_absoluteSimplicialModelNerveIso.{0}
  exact ⟨M, cofibrationGenerators, G, hP, hIs, hGs, hI, hG,
    @sharpBifibrantProductAndComparison SharpEnrichment.{0} _ M _ hP cofibrationGenerators G
      hIs hGs hI hG hM _ _ flatCollapse (flatCollapse_not_weakEquivalence M hW)⟩

end MarkedSimplicialModelFixture

section RightProperMovingFixture

open WeakExponentialExponentMateExamples (A implication minimum_gc)
open WeakExponentialRealizedMateExamples (movingY movingColimitInput)
open WeakExponentialCoherentProductExamples (localizedLE localizedExt)

local instance : ModelCategory A := trivialModelStructure A
local notation "Q" => MorphismProperty.Q (weakEquivalences A)

private instance trivialModel_isRightProper : IsRightProper A :=
  (isRightProper_iff A).2 fun X' Y' X Y p' q' q p sq _ hq ↦ by
    have : IsIso q := (trivialModelStructure_weakEquivalence_iff A q).1 hq
    have hX : X ≤ X' := leOfHom (sq.lift (p ≫ inv q) (𝟙 X) (by simp))
    have hEq : X' = X := le_antisymm (leOfHom q') hX
    subst hEq
    have hId : q' = 𝟙 X' := Subsingleton.elim _ _
    rw [hId]
    exact (trivialModelStructure_weakEquivalence_iff A (𝟙 X')).2 inferInstance

private theorem movingColimit_modelWeakExponential (a : A) :
    ModelWeakExponential
      (movingColimitInput.fst.app (diagonal a))
      (movingColimitInput.snd.app (diagonal a))
      (movingColimitInput.eval.app (diagonal a)) := by
  have hc : IsLimit (BinaryFan.mk (movingColimitInput.fst.app (diagonal a))
      (movingColimitInput.snd.app (diagonal a))) :=
    BinaryFan.isLimitMk (fun s ↦ homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  refine ⟨mapIsLimitOfPreservesOfIsLimit (Q) _ _ hc, ?_⟩
  intro W V l r hv
  obtain ⟨hv⟩ := hv
  refine ⟨fun f g _ ↦ localizedExt f g, ?_⟩
  intro g
  let lx : min W (movingY.obj a) ⟶ W := homOfLE (min_le_left _ _)
  let ly : min W (movingY.obj a) ⟶ movingY.obj a := homOfLE (min_le_right _ _)
  have hle : min W (movingY.obj a) ≤ V :=
    localizedLE (BinaryFan.IsLimit.lift hv ((Q).map lx) ((Q).map ly))
  exact ⟨(Q).map (homOfLE ((minimum_gc (movingY.obj a) W 1).1 (hle.trans (localizedLE g)))),
    localizedExt _ _⟩

/-- On the moving Heyting-implication diagram `movingColimitInput`
(`Y = (0, 1, 3, 3)`, `X = 1`, `Z = (3, 3, 1, 1)`),
`ModelWeakExponential.localized_of_rightProper` discharges
`LocalizedWeakExponential` at all four indices without any fibrancy hypothesis. -/
theorem movingRightProperLocalizedWeakExponential :
    movingY.obj 0 ≠ movingY.obj 1 ∧
    movingY.obj 1 ≠ movingY.obj 2 ∧
    movingColimitInput.Z.obj (op 0) ≠ movingColimitInput.Z.obj (op 2) ∧
    ∀ a : A, LocalizedWeakExponential
      (movingColimitInput.fst.app (diagonal a))
      (movingColimitInput.snd.app (diagonal a))
      (movingColimitInput.eval.app (diagonal a)) :=
  ⟨by decide, by decide, by decide,
    fun a ↦ (movingColimit_modelWeakExponential a).localized_of_rightProper⟩

end RightProperMovingFixture

end

end WeakExponentialBifibrantProductExamples
