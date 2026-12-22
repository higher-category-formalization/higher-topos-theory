module

import HigherToposTheory.Chapter5.ProductPreservingDiagramEquivalence
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.QuillenTheoremA
import all HigherToposTheory.Chapter5.ProductExtensionAlpha
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.Data.Sym.Sym2

/-! Two diagrams on the category of finite sets. The first preserves products only up to weak
equivalence and has a strict replacement. The second, the unordered pairs, preserves the empty
product but lies outside the essential image of the right derived inclusion. -/

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet MonoidalCategory
open CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.ProductPreservingDiagramModel
open scoped Simplicial

noncomputable section

private abbrev FiniteShape := FintypeCat.Skeleton.{0}
private abbrev one := FintypeCat.Skeleton.mk 1
private abbrev two := FintypeCat.Skeleton.mk 2

private local instance : HasFiniteLimits FiniteShape where
  out _J _ _ := Adjunction.hasLimitsOfShape_of_equivalence FintypeCat.Skeleton.incl

/-- A finite set, as a discrete simplicial set. -/
private abbrev points : FiniteShape ⥤ SSet.{0} :=
  coyoneda.obj (op one) ⋙ SimplicialObject.const (Type 0)

private def strictPoints : Diagram FiniteShape := ⟨points, inferInstance⟩

/-- The product of a finite set with a fixed interval. -/
private def thickened : FiniteShape ⥤ SSet.{0} := points ⋙ tensorRight Δ[1]

private def collapse : thickened ⟶ points where
  app S := fst (points.obj S) Δ[1]

private theorem collapse_weakEquivalence (S : FiniteShape) :
    simplicialGeometricWeakEquivalences (collapse.app S) := by
  have h : simplicialGeometricWeakEquivalences (toUnit (Δ[1] : SSet.{0})) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      (isWeaklyContractible_stdSimplex _)
      ((isWeaklyContractible_iff_of_iso
        (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀)).2
          (isWeaklyContractible_stdSimplex _))
  have h' := simplicialGeometricWeakEquivalences_tensor (𝟙 (points.obj S)) _
    (simplicialGeometricWeakEquivalences.id_mem _) h
  have e : collapse.app S =
      (𝟙 (points.obj S) ⊗ₘ toUnit (Δ[1] : SSet.{0})) ≫ (ρ_ (points.obj S)).hom := rfl
  rw [e]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h'
    (EnrichedProductReflection.Diagram.weakEquivalence_of_isIso _)

private theorem thickened_weaklyPreserves : WeaklyPreservesFiniteProducts thickened :=
  (weaklyPreservesFiniteProducts_iff_of_weakEquivalence collapse collapse_weakEquivalence).2
    (weaklyPreservesFiniteProducts_of_preserves points)

private def oneIsTerminal : IsTerminal one :=
  IsTerminal.ofUniqueHom (fun _ _ ↦ ⟨(0 : Fin 1)⟩) (by
    intro X f
    funext x
    exact ULift.ext (Fin.eq_zero _))

/-- The value at the terminal set is an interval, which is not a point. -/
example : ¬ PreservesFiniteProducts thickened := by
  intro _
  have h := oneIsTerminal.isTerminalObj thickened
  let i : one ⟶ one := 𝟙 one
  let a (j : Fin 2) : (thickened.obj one).obj (op ⦋0⦌) := (i, stdSimplex.obj₀Equiv.symm j)
  have e : a 0 = a 1 := SSet.yonedaEquiv.symm.injective (h.hom_ext _ _)
  have := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd e)
  exact (by decide : (0 : Fin 2) ≠ 1) this

/-- The derived inclusion sends the discrete diagram to the thickened one. -/
example : Nonempty ((derivedInclusion FiniteShape).obj
    ((toStrictHomotopyCategory FiniteShape).obj strictPoints) ≅
      (toHomotopyCategory FiniteShape).obj thickened) := by
  have : IsIso ((toHomotopyCategory FiniteShape).map collapse) := by
    let := projectiveKanQuillenModelCategory FiniteShape
    refine Localization.inverts _ _ _ ((HomotopicalAlgebra.weakEquivalence_iff _).1 ?_)
    rw [HomotopicalAlgebra.weakEquivalence_iff,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact collapse_weakEquivalence
  exact ⟨((asIso (derivedInclusionComparison FiniteShape)).app strictPoints).symm ≪≫
    (asIso ((toHomotopyCategory FiniteShape).map collapse)).symm⟩

private def symmetricSquare : Type ⥤ Type where
  obj A := Sym2 A
  map f := ↾(Sym2.map f)
  map_id A := by
    apply ConcreteCategory.hom_ext
    exact fun x ↦ congrFun Sym2.map_id x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun x ↦ (Sym2.map_map (g := g) (f := f) x).symm

/-- Unordered pairs of points of a finite set, as a discrete simplicial set. -/
private def unorderedPairs : FiniteShape ⥤ SSet.{0} :=
  coyoneda.obj (op one) ⋙ symmetricSquare ⋙ SimplicialObject.const (Type 0)

private theorem component_injective {A : Type} {x y : A}
    (h : (π₀.mk x : π₀ ((SimplicialObject.const (Type 0)).obj A)) = π₀.mk y) : x = y :=
  congrArg (π₀.lift (X := (SimplicialObject.const (Type 0)).obj A) id
    fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq) h

private def point (i : Fin 2) : one ⟶ two := fun _ ↦ ⟨i⟩

private theorem point_injective : Function.Injective point := fun _ _ h ↦
  congrArg ULift.down (congrFun h ⟨(0 : Fin 1)⟩)

private abbrev square : FiniteShape := ∏ᶜ fun _ : Bool ↦ two

private def corner (i j : Fin 2) : one ⟶ square :=
  Pi.lift fun b ↦ point (if b then j else i)

private theorem corner_projection (i j : Fin 2) (b : Bool) :
    corner i j ≫ Pi.π (fun _ : Bool ↦ two) b = point (if b then j else i) := by
  simp [corner]

private theorem corner_injective {i j k l : Fin 2} (h : corner i j = corner k l) :
    i = k ∧ j = l := by
  have e (b : Bool) := (corner_projection i j b).symm.trans
    ((congrArg (· ≫ Pi.π (fun _ : Bool ↦ two) b) h).trans
      (corner_projection k l b))
  exact ⟨point_injective (e false), point_injective (e true)⟩

/-- The unordered pairs `{(0,0), (1,1)}` and `{(0,1), (1,0)}` of points of a square have the same
two projections, so the comparison map for the square is not injective on components. -/
private theorem unorderedPairs_not_weaklyPreserves :
    ¬ WeaklyPreservesFiniteProducts unorderedPairs := by
  intro hw
  have hc := (isIso_iff_bijective _).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ (hw Bool fun _ ↦ two))
  let x : Sym2 (one ⟶ square) := s(corner 0 0, corner 1 1)
  let y : Sym2 (one ⟶ square) := s(corner 0 1, corner 1 0)
  have e : (piComparison unorderedPairs fun _ : Bool ↦ two).app (op ⦋0⦌) x =
      (piComparison unorderedPairs fun _ : Bool ↦ two).app (op ⦋0⦌) y := by
    apply SSet.yonedaEquiv.symm.injective
    apply Pi.hom_ext
    intro b
    have k (z : Sym2 (one ⟶ square)) :
        SSet.yonedaEquiv.symm ((piComparison unorderedPairs fun _ : Bool ↦ two).app (op ⦋0⦌) z) ≫
          Pi.π (fun _ : Bool ↦ unorderedPairs.obj two) b =
        SSet.yonedaEquiv.symm
          ((unorderedPairs.map (Pi.π (fun _ : Bool ↦ two) b)).app (op ⦋0⦌) z) := by
      rw [← piComparison_comp_π, SSet.yonedaEquiv_symm_comp]
      rfl
    rw [k, k]
    refine congrArg _ (Sym2.eq_iff.2 ?_)
    cases b
    · exact Or.inl ⟨(corner_projection 0 0 false).trans (corner_projection 0 1 false).symm,
        (corner_projection 1 1 false).trans (corner_projection 1 0 false).symm⟩
    · exact Or.inr ⟨(corner_projection 0 0 true).trans (corner_projection 1 0 true).symm,
        (corner_projection 1 1 true).trans (corner_projection 0 1 true).symm⟩
  have hxy : x = y := component_injective (hc.injective (congrArg π₀.mk e))
  rcases Sym2.eq_iff.1 hxy with h | h
  · exact (by decide : (0 : Fin 2) ≠ 1) (corner_injective h.1).2
  · exact (by decide : (0 : Fin 2) ≠ 1) (corner_injective h.1).1

/-- The value at the terminal set is a point. -/
example : Nonempty (IsTerminal (unorderedPairs.obj one)) := by
  have := oneIsTerminal.isTerminalObj points
  let e : unorderedPairs.obj one ≅ points.obj one :=
    (SimplicialObject.const (Type 0)).mapIso (Equiv.toIso
      { toFun _ := 𝟙 one
        invFun f := s(f, f)
        left_inv := fun z ↦ by
          induction z using Sym2.ind with
          | _ f g => exact Sym2.eq_iff.2 (Or.inl
              ⟨oneIsTerminal.hom_ext _ _, oneIsTerminal.hom_ext _ _⟩)
        right_inv f := oneIsTerminal.hom_ext _ _ })
  exact ⟨this.ofIso e.symm⟩

example : ¬ (derivedInclusion FiniteShape).essImage
    ((toHomotopyCategory FiniteShape).obj unorderedPairs) :=
  fun h ↦ unorderedPairs_not_weaklyPreserves ((essImage_derivedInclusion_iff _).1 h)
