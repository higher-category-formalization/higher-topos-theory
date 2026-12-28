module

public import HigherToposTheory.Chapter7.DisjointEtaleChartGeneratedComparison
public import HigherToposTheory.Chapter7.DisjointEtaleClassicalIndex
public import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy

/-! The original component stages are augmented to the actual type of geometric
summands, viewed as a discrete simplicial set. All boundary fillers are inherited
from the original chartwise augmentations. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet AlgebraicGeometry
open HigherToposTheory.HypercoverFiniteRefinement
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

/-- Include an evaluated original simplicial set into the scheme-component stage. -/
def originalComponentSummand (a : OriginalHypercover K) (i : I) :
    (originalSummandDiagram K i).obj a ⟶ (originalSchemeComponents K).obj a where
  app n := TypeCat.ofHom fun x ↦ originalSchemeLabel K a n ⟨i, x⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (originalSchemeLabel_operator K a g i x).symm

/-- The original geometric augmentation on components remembers the base point
of the actual chart that contributed the component. -/
def originalComponentAugmentation :
    originalSchemeComponents K ⟶ (Functor.const (OriginalHypercover K)).obj (discreteKan I).obj where
  app a :=
    { app := fun n ↦ TypeCat.ofHom (fun z ↦ ((originalSchemeLabel K a n).symm z).1)
      naturality := by
        intro n m g
        apply ConcreteCategory.hom_ext
        intro z
        obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
        change ((originalSchemeLabel K a m).symm
          (((originalSchemeComponents K).obj a).map g (originalSchemeLabel K a n ⟨i, x⟩))).1 =
            ((originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)).1
        rw [originalSchemeLabel_operator, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  naturality a b r := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
    change ((originalSchemeLabel K b n).symm
      (((originalSchemeComponents K).map r).app n (originalSchemeLabel K a n ⟨i, x⟩))).1 =
        ((originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)).1
    rw [originalSchemeLabel_refinement, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem originalComponentAugmentation_label (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) :
    ((originalComponentAugmentation K).app a).app n (originalSchemeLabel K a n ⟨i, x⟩) = i := by
  change ((originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)).1 = i
  rw [Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- On genuine scheme points the augmentation is induced by the structure map
to the base scheme, followed by its geometric summand label. -/
theorem originalComponentAugmentation_point (a : OriginalHypercover K) (n : SimplexCategoryᵒᵖ)
    (y : ((originalSchemeStage K a).obj n).left) :
    ((originalComponentAugmentation K).app a).app n
      ((Equiv.cast (originalSchemeComponents_obj K a n)).symm (ConnectedComponents.mk y)) =
      component K (((originalSchemeStage K a).obj n).hom y) := by
  let T := (originalSchemeStage K a).obj n
  let e := Equiv.cast (originalSchemeComponents_obj K a n)
  obtain ⟨⟨i, x⟩, hx⟩ := (originalSchemeLabel K a n).surjective (e.symm (ConnectedComponents.mk y))
  change ((originalComponentAugmentation K).app a).app n (e.symm (ConnectedComponents.mk y)) =
    component K (T.hom y)
  rw [← hx, originalComponentAugmentation_label]
  let f := originalSchemeChartInclusion K a n i x
  have h : ConnectedComponents.mk (sectionPoint K ⟨i, f⟩) = ConnectedComponents.mk y := by
    rw [← chartComponentEquiv_apply, ← originalSchemeLabel_chart K a n i x]
    exact (congrArg e hx).trans (Equiv.apply_symm_apply e _)
  let := etaleDiscrete K T
  have hy : sectionPoint K ⟨i, f⟩ = y := by
    have hy' := ConnectedComponents.coe_eq_coe'.1 h
    rw [connectedComponent_eq_singleton] at hy'
    exact hy'
  have hw : f.left ≫ T.hom = Sigma.ι (summands K) i := MorphismProperty.Over.w f
  have hf : T.hom (sectionPoint K ⟨i, f⟩) = Sigma.ι (summands K) i (default : summands K i) :=
    congrArg (fun g : summands K i ⟶ base K ↦ g (default : summands K i)) hw
  rw [← hy, hf, component_ι]

/-- Every original parameterized refinement, including the actual homotopy
families, is over the same discrete geometric base. -/
theorem schemeComponentFamily_over_augmentation {a b : OriginalHypercover K} {L : SSet.{u}}
    (h : presheafTensor a.obj.left L ⟶ b.obj.left) :
    schemeComponentFamily K h ≫ (originalComponentAugmentation K).app b =
      fst ((originalSchemeComponents K).obj a) L ≫ (originalComponentAugmentation K).app a := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨z, t⟩
  obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
  change ((originalComponentAugmentation K).app b).app n
      ((schemeComponentFamily K h).app n (originalSchemeLabel K a n ⟨i, x⟩, t)) =
    ((originalComponentAugmentation K).app a).app n (originalSchemeLabel K a n ⟨i, x⟩)
  rw [originalComponentAugmentation_label, schemeComponentFamily_apply]
  exact originalComponentAugmentation_label K b n i _

omit [Finite I] in
private theorem simplexToDiscrete_apply {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ (discreteKan I).obj)
    (m : SimplexCategoryᵒᵖ) (z : (Δ[n] : SSet.{u}).obj m) :
    b.app m z = SSet.yonedaEquiv b := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
  have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv b) f
  rw [Equiv.symm_apply_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Boundary fillers for the component augmentation are the original strict
fillers at the unique geometric summand selected by the target simplex. -/
theorem originalComponentAugmentation_trivialKanFibration (a : OriginalHypercover K) :
    trivialKanFibrations ((originalComponentAugmentation K).app a) := by
  refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {x b} sq ↦ ?_⟩
  change (Δ[n] : SSet.{u}) ⟶ (discreteKan I).obj at b
  let i : I := SSet.yonedaEquiv b
  let D := (originalSummandDiagram K i).obj a
  let j := originalComponentSummand K a i
  have hj (m) : Function.Injective (j.app m) := by
    intro x y h
    injection (originalSchemeLabel K a m).injective h
  have liftVertex (m : SimplexCategoryᵒᵖ) (z : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}).obj m) :
      ∃ y : D.obj m, j.app m y = x.app m z := by
    obtain ⟨⟨q, y⟩, hy⟩ := (originalSchemeLabel K a m).surjective (x.app m z)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z
    change ((originalComponentAugmentation K).app a).app m (x.app m z) =
      b.app m ((SSet.boundary n).ι.app m z) at h
    rw [← hy, originalComponentAugmentation_label, simplexToDiscrete_apply] at h
    change q = i at h
    subst q
    exact ⟨y, hy⟩
  let x' : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ D :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦ (liftVertex m z).choose
      naturality := by
        intro m m' g
        apply ConcreteCategory.hom_ext
        intro z
        apply hj m'
        change j.app m' ((liftVertex m' _).choose) = j.app m' (D.map g ((liftVertex m z).choose))
        rw [(liftVertex m' _).choose_spec]
        have h := ConcreteCategory.congr_hom (j.naturality g) ((liftVertex m z).choose)
        change j.app m' (D.map g ((liftVertex m z).choose)) =
          ((originalSchemeComponents K).obj a).map g (j.app m ((liftVertex m z).choose)) at h
        rw [h, (liftVertex m z).choose_spec]
        exact ConcreteCategory.congr_hom (x.naturality g) z }
  have hx' : x' ≫ j = x := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro z
    exact (liftVertex m z).choose_spec
  let T := smallAffineSummand K i
  let p := a.obj.hom.app (op T)
  let y : (Δ[n] : SSet.{u}) ⟶ (representableSSet (smallAffineTerminal K)).obj (op T) :=
    SSet.const ((smallAffineTerminalIsTerminal K).from T)
  have w : x' ≫ p = (SSet.boundary n).ι ≫ y := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro z
    exact (smallAffineTerminalIsTerminal K).hom_ext _ _
  obtain ⟨l, hl, _⟩ := (trivialKanFibrations_iff p).1 (originalAugmentation_atSummand K a i) n |>.sq_hasLift
    (CommSq.mk w)
  refine ⟨⟨l ≫ j, ?_, ?_⟩⟩
  · rw [← Category.assoc, hl, hx']
  · apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro z
    exact (originalComponentAugmentation_label K a m i (l.app m z)).trans
      (simplexToDiscrete_apply b m z).symm

/-- On chart-generated covers the affine colimit carries the same actual
geometric augmentation through the degreewise chart isomorphism. -/
def chartAffineAugmentation (a : OriginalHypercover K) (ha : ChartGenerated K a) :
    colimit a.obj.left ⟶ (discreteKan I).obj :=
  letI := schemeToAffineColimit_isIso_of_chartGenerated K a ha
  inv (schemeToAffineColimit K a) ≫ (originalComponentAugmentation K).app a

theorem schemeToAffineColimit_comp_chartAffineAugmentation (a : OriginalHypercover K)
    (ha : ChartGenerated K a) :
    schemeToAffineColimit K a ≫ chartAffineAugmentation K a ha =
      (originalComponentAugmentation K).app a := by
  let := schemeToAffineColimit_isIso_of_chartGenerated K a ha
  change schemeToAffineColimit K a ≫ inv (schemeToAffineColimit K a) ≫ _ = _
  rw [IsIso.hom_inv_id_assoc]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
