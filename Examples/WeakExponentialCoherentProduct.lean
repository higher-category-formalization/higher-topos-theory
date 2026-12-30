module

import HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentCartesianProduct
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Lattice
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all Examples.WeakExponentialExponentMate
import all Examples.WeakExponentialRealizedMateEquivalence

/-!
# Moving fixtures for coherent Cartesian product assembly (HTT A.3.6.15)

On the four-element chain `A = Fin 4` (`0 < 1 < 2 < 3`, `⊤ = 3`) equipped with
the trivial model structure and minimum multiplication `mul : C ⊗ C ⟶ C`:

1. Starting solely from the diagonal adjunction `IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul`,
   - `exists_cartesianProductInterchange_of_diagonalAdjunction` produces
     `CartesianProductInterchange mul` automatically (no hand-built homotopy),
   - `isQuasicategoryLeftAdjoint_ihom` lifts `Δ ⊣ mul` to the diagram
     quasicategory `Fun(nerve (Index I₀), C)`,
   - `exists_cartesianProductComparison_of_diagonalAdjunction` assembles
     `CartesianMultiplication mul` and `ProductComparison d r₀ mul` automatically
     for both moving diagrams, and
   - `isLimitDiagram_realizedZ_of_diagonalAdjunction` proves
     `IsLimitDiagram (topChartOp ≫ realizedZ movingColimitInput r₀)` and
     `Nonempty (IsLimit movingColimitInput.zCone)` on the moving colimit diagram
     `Y = (0, 1, 3, 3)`, `X = 1`, `Z = (3, 3, 1, 1)`.

2. On the moving non-colimit counterexample `nonColimitInput`
   (`Y = (0, 1, 2, 3)`, `X = 2`, `Z = (3, 3, 3, 2)`),
   `exists_cartesianProductComparison_of_diagonalAdjunction` still constructs
   `cm` and `p` satisfying `DiagonalEquivalences`, while
   `¬ IsColimitDiagram (topChart ≫ realizedY nonColimitInput r₀)` and
   `¬ IsLimitDiagram (topChartOp ≫ realizedZ nonColimitInput r₀)`.
-/

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
  HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace WeakExponentialCoherentProductExamples

noncomputable section

set_option backward.isDefEq.respectTransparency false

open WeakExponentialExponentMateExamples (A C minimum implication minimum_gc mul chosen)
open WeakExponentialRealizedMateExamples (I₀ J₀ r₀ chainHomExt heytingDiagramOf
  movingY movingColimitInput movingColimitInput_isColimitDiagram_realizedY
  nonColimitInput nonColimitCounterexample)

local instance : ModelCategory A := trivialModelStructure A
local instance (W : A) : IsFibrant W := (isFibrant_iff W).2 (trivialModelStructure_fibration _ _)
local instance : (𝟭 A).IsLocalization (weakEquivalences A) :=
  CategoryTheory.Functor.IsLocalization.for_id _ fun _ _ _ h ↦ h

local notation "Q" => MorphismProperty.Q (weakEquivalences A)

private abbrev R₀ := realizationFunctor.{0,0,0} r₀
private abbrev val (W : C.HomotopyCategory) : A := nerveEquiv (HomotopyCategory.objEquiv W)

private theorem chainHom {W V : C.HomotopyCategory} (f : W ⟶ V) : val W ≤ val V := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  exact leOfHom (nerve.homEquiv e)

private def chainMap {W V : C.HomotopyCategory} (h : val W ≤ val V) : W ⟶ V :=
  homMk (nerve.homEquiv.symm (homOfLE h))

private instance : R₀.IsLocalization (weakEquivalences A) := by
  have : R₀.IsEquivalence := by
    refine ⟨⟨fun _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun f ↦ ⟨homOfLE (chainHom f), chainHomExt _ _⟩⟩, ⟨fun W ↦ ⟨val W, ⟨?_⟩⟩⟩⟩
    exact ⟨chainMap le_rfl, chainMap le_rfl, chainHomExt _ _, chainHomExt _ _⟩
  exact CategoryTheory.Functor.IsLocalization.of_isEquivalence _ _ (by rfl)

private instance : (Q).IsEquivalence := by
  have : (Q ⋙ Localization.Construction.lift (𝟭 A)
      (Localization.inverts (𝟭 A) (weakEquivalences A))).IsEquivalence := by
    rw [Localization.Construction.fac]
    infer_instance
  exact CategoryTheory.Functor.isEquivalence_of_comp_right (Q)
    (Localization.Construction.lift (𝟭 A) (Localization.inverts (𝟭 A) (weakEquivalences A)))

private theorem localizedLE {V W : A} (f : (Q).obj V ⟶ (Q).obj W) : V ≤ W :=
  leOfHom ((Q).preimage f)

private theorem localizedExt {V W : A} (f g : (Q).obj V ⟶ (Q).obj W) : f = g := by
  rw [← (Q).map_preimage f, ← (Q).map_preimage g,
    Subsingleton.elim ((Q).preimage f) ((Q).preimage g)]

private instance : Mono (opFunctor.map (nerveProdComparison A A) ≫ (nerveOpIso (A × A)).inv) where
  right_cancellation {Z} g h eq := by
    have hInv : nerveProdComparison A A ≫
        lift (nerveMap (CategoryTheory.Prod.fst A A)) (nerveMap (CategoryTheory.Prod.snd A A)) =
        𝟙 (C ⊗ C) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp]
        apply SSet.hom_ext
        rintro ⟨n⟩
        apply ConcreteCategory.hom_ext
        intro x
        apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
        intro i
        rfl
      · rw [Category.assoc, lift_snd, Category.id_comp]
        apply SSet.hom_ext
        rintro ⟨n⟩
        apply ConcreteCategory.hom_ext
        intro x
        apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
        intro i
        rfl
    have eq' : g ≫ opFunctor.map (nerveProdComparison A A) =
        h ≫ opFunctor.map (nerveProdComparison A A) := by
      rw [← cancel_mono (nerveOpIso (A × A)).inv, Category.assoc, Category.assoc]
      exact eq
    have hCancel := congrArg (· ≫ opFunctor.map
      (lift (nerveMap (CategoryTheory.Prod.fst A A)) (nerveMap (CategoryTheory.Prod.snd A A)))) eq'
    simpa only [Category.assoc, ← opFunctor.map_comp, hInv, opFunctor.map_id,
      Category.comp_id] using hCancel

private theorem chainDiagonalAdjunction :
    IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul := by
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : Quiver.IsThin (A × A)ᵒᵖ :=
    fun _ _ ↦ ⟨fun _ _ ↦ Quiver.Hom.unop_inj
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  apply adjoint_of_edge_iff_from_poset
    (opFunctor.map (nerveProdComparison A A) ≫ (nerveOpIso (A × A)).inv)
  intro z y
  have hMul : nerveEquiv (mul.app (op ⦋0⦌) y) = min (nerveEquiv y.1) (nerveEquiv y.2) := by
    simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  constructor
  · rintro ⟨e⟩
    have h₁ : nerveEquiv z ≤ nerveEquiv y.1 := by
      have e₁ : C.Edge z y.1 := Edge.mk ((fst C C).app (op ⦋1⦌) e.edge)
        (congrArg Prod.fst e.src_eq) (congrArg Prod.fst e.tgt_eq)
      exact leOfHom (nerve.homEquiv e₁)
    have h₂ : nerveEquiv z ≤ nerveEquiv y.2 := by
      have e₂ : C.Edge z y.2 := Edge.mk ((snd C C).app (op ⦋1⦌) e.edge)
        (congrArg Prod.snd e.src_eq) (congrArg Prod.snd e.tgt_eq)
      exact leOfHom (nerve.homEquiv e₂)
    exact ⟨nerve.homEquiv.symm (homOfLE ((le_min h₁ h₂).trans hMul.ge))⟩
  · rintro ⟨e⟩
    have hle : nerveEquiv z ≤ min (nerveEquiv y.1) (nerveEquiv y.2) :=
      (leOfHom (nerve.homEquiv e)).trans hMul.le
    have e₁ : C.Edge z y.1 := nerve.homEquiv.symm (homOfLE (hle.trans (min_le_left _ _)))
    have e₂ : C.Edge z y.2 := nerve.homEquiv.symm (homOfLE (hle.trans (min_le_right _ _)))
    exact ⟨Edge.mk (e₁.edge, e₂.edge)
      (Prod.ext e₁.src_eq e₂.src_eq) (Prod.ext e₁.tgt_eq e₂.tgt_eq)⟩

private theorem chainPointwiseExponentials :
    ∀ a : C _⦋0⦌, ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint (lift (𝟙 C) (SSet.const a) ≫ mul) g := by
  intro a
  let a₀ : (Δ[0] : SSet.{0}) ⟶ C := SSet.yonedaEquiv.symm a
  have hEq : lift (𝟙 C) (SSet.const a) ≫ mul =
      leftAt (familyOfPairedMap chosen.paired).left a₀ := by
    change lift (𝟙 C) (SSet.const a) ≫ mul = atPoint C a₀ ≫ leftFamily (chosen.paired ≫ leftEndpoint C C)
    rw [chosen.originalProduct]
    rfl
  rw [hEq]
  exact ⟨_, Families.adjoint_at (familyOfPairedMap_isPointwiseUnit chosen.paired) a₀⟩

private theorem heytingDiagramOf_presentsHomotopyProduct (Y : A ⥤ A) (x : A) (i : Index A) :
    PresentsHomotopyProduct ((heytingDiagramOf Y x).fst.app i) ((heytingDiagramOf Y x).snd.app i) := by
  have hc : IsLimit (BinaryFan.mk ((heytingDiagramOf Y x).fst.app i)
      ((heytingDiagramOf Y x).snd.app i)) :=
    BinaryFan.isLimitMk (fun s ↦ homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨mapIsLimitOfPreservesOfIsLimit (Q) _ _ hc⟩

private theorem heytingDiagramOf_localizedWeakExponential (Y : A ⥤ A) (x : A) (a : A) :
    LocalizedWeakExponential
      ((heytingDiagramOf Y x).fst.app (diagonal a))
      ((heytingDiagramOf Y x).snd.app (diagonal a))
      ((heytingDiagramOf Y x).eval.app (diagonal a)) := by
  have hc : IsLimit (BinaryFan.mk ((heytingDiagramOf Y x).fst.app (diagonal a))
      ((heytingDiagramOf Y x).snd.app (diagonal a))) :=
    BinaryFan.isLimitMk (fun s ↦ homOfLE (le_min (leOfHom s.fst) (leOfHom s.snd)))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  have hm : ModelWeakExponential
      ((heytingDiagramOf Y x).fst.app (diagonal a))
      ((heytingDiagramOf Y x).snd.app (diagonal a))
      ((heytingDiagramOf Y x).eval.app (diagonal a)) := by
    refine ⟨mapIsLimitOfPreservesOfIsLimit (Q) _ _ hc, ?_⟩
    intro W V l r hv
    obtain ⟨hv⟩ := hv
    refine ⟨fun f g _ ↦ localizedExt f g, ?_⟩
    intro g
    let lx : min W (Y.obj a) ⟶ W := homOfLE (min_le_left _ _)
    let ly : min W (Y.obj a) ⟶ Y.obj a := homOfLE (min_le_right _ _)
    have hle : min W (Y.obj a) ≤ V := localizedLE (BinaryFan.IsLimit.lift hv ((Q).map lx) ((Q).map ly))
    exact ⟨(Q).map (homOfLE ((minimum_gc (Y.obj a) W x).1 (hle.trans (localizedLE g)))),
      localizedExt _ _⟩
  exact hm.localized

/-- End-to-end moving witness exercising every public theorem of
`CoherentCartesianProduct.lean` solely from `chainDiagonalAdjunction`:
- `exists_cartesianProductInterchange_of_diagonalAdjunction`,
- `isQuasicategoryLeftAdjoint_ihom` on the moving diagram category `Fun(J₀, C)`,
- `exists_cartesianProductComparison_of_diagonalAdjunction`, and
- `isLimitDiagram_realizedZ_of_diagonalAdjunction`, proving
  `IsLimitDiagram (topChartOp ≫ realizedZ movingColimitInput r₀)` and
  `Nonempty (IsLimit movingColimitInput.zCone)` on the moving diagram
  `Y = (0, 1, 3, 3)`, `X = 1`, `Z = (3, 3, 1, 1)`. -/
theorem movingCoherentProductLimit :
    movingColimitInput.Y.obj 0 ≠ movingColimitInput.Y.obj 1 ∧
    movingColimitInput.Y.obj 1 ≠ movingColimitInput.Y.obj 2 ∧
    movingColimitInput.Z.obj (op 0) ≠ movingColimitInput.Z.obj (op 2) ∧
    Nonempty (CartesianProductInterchange mul) ∧
    IsQuasicategoryLeftAdjoint ((ihom J₀).map (lift (𝟙 C) (𝟙 C))) ((ihom J₀).map mul) ∧
    (∃ (cm : CartesianMultiplication mul)
      (p : ProductComparison.{0,0,0,0} movingColimitInput r₀ mul),
      p.firstProjection = CartesianMultiplication.diagramFirstProjection.{0,0,0,0} cm
        movingColimitInput r₀ ∧
      p.secondProjection = CartesianMultiplication.diagramSecondProjection.{0,0,0,0} cm
        movingColimitInput r₀) ∧
    IsLimitDiagram (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} movingColimitInput r₀) ∧
    Nonempty (IsLimit movingColimitInput.zCone) := by
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  have hInter : Nonempty (CartesianProductInterchange mul) :=
    exists_cartesianProductInterchange_of_diagonalAdjunction chainDiagonalAdjunction
  have hIhom : IsQuasicategoryLeftAdjoint ((ihom J₀).map (lift (𝟙 C) (𝟙 C))) ((ihom J₀).map mul) :=
    isQuasicategoryLeftAdjoint_ihom chainDiagonalAdjunction J₀
  have hCmp := exists_cartesianProductComparison_of_diagonalAdjunction.{0,0,0,0}
    chainDiagonalAdjunction movingColimitInput r₀
  have hLim : IsLimitDiagram
      (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} movingColimitInput r₀) :=
    isLimitDiagram_realizedZ_of_diagonalAdjunction.{0,0,0,0}
      chainDiagonalAdjunction
      (heytingDiagramOf_presentsHomotopyProduct movingY 1)
      (heytingDiagramOf_localizedWeakExponential movingY 1)
      chainPointwiseExponentials
      movingColimitInput_isColimitDiagram_realizedY
  have hCone : Nonempty (IsLimit movingColimitInput.zCone) := by
    refine ⟨{ lift := fun s ↦ homOfLE ?_
              fac := fun _ _ ↦ Subsingleton.elim _ _
              uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
    let b₂ : (BelowTop A)ᵒᵖ := op ⟨2, by decide⟩
    exact leOfHom (s.π.app b₂)
  exact ⟨by decide, by decide, by decide, hInter, hIhom, hCmp, hLim, hCone⟩

/-- Moving non-colimit counterexample: `exists_cartesianProductComparison_of_diagonalAdjunction`
still assembles `cm`, `p`, and `DiagonalEquivalences` on `nonColimitInput`
(`Y = (0, 1, 2, 3)`, `X = 2`, `Z = (3, 3, 3, 2)`), while neither the colimit
hypothesis nor the limit conclusion holds. -/
theorem movingCoherentProductNonColimitCounterexample :
    (∃ (cm : CartesianMultiplication mul)
      (p : ProductComparison.{0,0,0,0} nonColimitInput r₀ mul)
      (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a)))),
      p.firstProjection = CartesianMultiplication.diagramFirstProjection.{0,0,0,0} cm
        nonColimitInput r₀ ∧
      p.secondProjection = CartesianMultiplication.diagramSecondProjection.{0,0,0,0} cm
        nonColimitInput r₀ ∧
      DiagonalEquivalences
        (p.matePoint hp (chosen.exponential (ModelDiagram.realizedX.{0,0,0,0} nonColimitInput r₀))
          (chosen.realizedEndMate.{0,0,0,0} nonColimitInput r₀))) ∧
    ¬ IsColimitDiagram (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} nonColimitInput r₀) ∧
    ¬ IsLimitDiagram (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} nonColimitInput r₀) := by
  obtain ⟨cm, p, h1, h2⟩ := exists_cartesianProductComparison_of_diagonalAdjunction.{0,0,0,0}
    chainDiagonalAdjunction nonColimitInput r₀
  have hfst : ∀ j, homMk (DiagramEdge.component p.firstProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramFirstProjection.{0,0,0,0} cm nonColimitInput r₀) j) := by
    intro j; rw [h1]
  have hsnd : ∀ j, homMk (DiagramEdge.component p.secondProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramSecondProjection.{0,0,0,0} cm nonColimitInput r₀) j) := by
    intro j; rw [h2]
  have hprod := heytingDiagramOf_presentsHomotopyProduct (𝟭 A) 2
  have hw := heytingDiagramOf_localizedWeakExponential (𝟭 A) 2
  let hp := fun j ↦ CartesianMultiplication.isIso_comparison.{0,0,0,0} cm p j (hfst j) (hsnd j) (hprod _)
  have hDiag := cm.diagonalEquivalences p hfst hsnd hprod chosen hw
  have hNC := nonColimitCounterexample
  exact ⟨⟨cm, p, hp, h1, h2, hDiag⟩, hNC.2.2.1, hNC.2.2.2⟩

end

end WeakExponentialCoherentProductExamples
