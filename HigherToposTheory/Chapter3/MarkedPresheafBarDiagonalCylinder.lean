module

public import HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationCylinder
public import HigherToposTheory.Chapter3.MarkedPresheafBarSharpContraction
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationCylinder
import all HigherToposTheory.Chapter3.MarkedPresheafBarFiberCylinder
import all HigherToposTheory.Chapter3.MarkedPresheafBarCounitNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarSharpContraction
import all HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

private abbrev barChain (d : SimplexCategoryᵒᵖ) :=
  ComposableArrows (MarkedBarEvaluationCategory F x d) d.unop.len

private abbrev intervalChain (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d) :
    ComposableArrows (ULift.{u} (Fin 2)) d.unop.len :=
  (stdSimplex.isoNerve 1).hom.app d s

private theorem intervalChain_map {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (s : (Δ[1] : SSet.{u}).obj d) :
    intervalChain e ((Δ[1] : SSet.{u}).map k s) =
      (SimplexCategory.toCat.map k.unop).toFunctor ⋙ intervalChain d s :=
  (stdSimplex.isoNerve 1).hom.naturality_apply k s

/-- The diagonal cylinder inserts the identity factorization at the
positions selected by the zero segment of the interval simplex. -/
def markedBarDiagonalUnderlyingCylinder :
    (Δ[1] : SSet.{u}) ⊗ markedBarEvaluationDiagonal F x ⟶ markedBarEvaluationDiagonal F x where
  app d := ↾fun a ↦
    ((show barChain F x d from a.2).prod' (intervalChain d a.1)) ⋙ markedBarEvaluationCylinder F x d
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, a⟩
    let a' : barChain F x d := a
    let t := (SimplexCategory.toCat.map k.unop).toFunctor
    let T := markedBarEvaluationDegreeMap F x k
    let U := markedBarEvaluationCylinder F x d
    let U' := markedBarEvaluationCylinder F x e
    let r := intervalChain d s
    change (((t ⋙ a') ⋙ T).prod' (intervalChain e ((Δ[1] : SSet.{u}).map k s))) ⋙ U' =
      t ⋙ (a'.prod' r) ⋙ U ⋙ T
    rw [intervalChain_map]
    change t ⋙ (a'.prod' r) ⋙ (T.prod (𝟭 _)) ⋙ U' = t ⋙ (a'.prod' r) ⋙ U ⋙ T
    exact congrArg (fun f ↦ t ⋙ (a'.prod' r) ⋙ f) (markedBarEvaluationCylinder_naturality F x d k).symm

private theorem diagonalCylinder_final (e : (Δ[1] : SSet.{u}) ⟶
    (Δ[1] : SSet.{u}) ⊗ markedBarEvaluationDiagonal F x) :
    let w := SSet.yonedaEquiv e
    let a : barChain F x (op ⦋1⦌) := w.2
    let s := (intervalChain (op ⦋1⦌) w.1).obj 1
    markedBarFinalFactorization F x (e ≫ markedBarDiagonalUnderlyingCylinder F x) =
      ⟨(a.obj 1).1, markedBarFiberCylinderObj s.down (a.obj 1).2⟩ := by
  unfold markedBarFinalFactorization
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- The diagonal contraction is a sharp marked homotopy. The final value
is either unchanged or replaced by its original marked augmentation. -/
def markedBarDiagonalCylinder :
    sharp.obj (Δ[1] : SSet.{u}) ⊗ markedBarEvaluationDiagonalMarked F x ⟶
      markedBarEvaluationDiagonalMarked F x where
  hom := markedBarDiagonalUnderlyingCylinder F x
  map_mem {e} he := by
    let w := SSet.yonedaEquiv e
    let a : barChain F x (op ⦋1⦌) := w.2
    let s := (intervalChain (op ⦋1⦌) w.1).obj 1
    let u : (Δ[1] : SSet.{u}) ⟶ markedBarEvaluationDiagonal F x :=
      e ≫ (snd (sharp.obj (Δ[1] : SSet.{u})) (markedBarEvaluationDiagonalMarked F x)).hom
    have hu : u ∈ (markedBarEvaluationDiagonalMarked F x).marked := he.2
    have heq : markedBarFinalFactorization F x u = a.obj 1 := by
      unfold markedBarFinalFactorization
      rw [SSet.yonedaEquiv_comp]
      rfl
    change SSet.yonedaEquiv.symm (markedBarFinalFactorization F x
      (e ≫ markedBarDiagonalUnderlyingCylinder F x)).2.value ∈
        F.marked (markedBarFinalFactorization F x (e ≫ markedBarDiagonalUnderlyingCylinder F x)).2.label
    have hfinal : markedBarFinalFactorization F x (e ≫ markedBarDiagonalUnderlyingCylinder F x) =
        ⟨(a.obj 1).1, markedBarFiberCylinderObj s.down (a.obj 1).2⟩ :=
      diagonalCylinder_final F x e
    rw [hfinal]
    by_cases h : s.down = 0
    · change SSet.yonedaEquiv.symm (markedBarFiberCylinderObj s.down (a.obj 1).2).value ∈
        F.marked (markedBarFiberCylinderObj s.down (a.obj 1).2).label
      rw [markedBarFiberCylinderObj, ite_eq_left h]
      change SSet.yonedaEquiv.symm (a.obj 1).1 ∈ F.marked x
      have hr := (markedBarEvaluationDiagonalAugmentationMarked F x).map_mem hu
      have hidx : (a.obj 0).1 = (a.obj 1).1 :=
        evaluationIndex_eq F x (a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      have hs : SSet.yonedaEquiv (u ≫ markedBarEvaluationDiagonalAugmentation F x) = (a.obj 1).1 := by
        rw [SSet.yonedaEquiv_comp]
        exact (markedBarEvaluationDiagonalAugmentation_app F x (op ⦋1⦌) a).trans hidx
      rw [← hs, Equiv.symm_apply_apply]
      exact hr
    · change SSet.yonedaEquiv.symm (markedBarFiberCylinderObj s.down (a.obj 1).2).value ∈
        F.marked (markedBarFiberCylinderObj s.down (a.obj 1).2).label
      rw [markedBarFiberCylinderObj, ite_eq_right h]
      change SSet.yonedaEquiv.symm (markedBarFinalFactorization F x u).2.value ∈
        F.marked (markedBarFinalFactorization F x u).2.label at hu
      rwa [heq] at hu


private theorem barEvaluationCylinder_zero (d : SimplexCategoryᵒᵖ) :
    (𝟭 (MarkedBarEvaluationCategory F x d)).prod'
      ((Functor.const (MarkedBarEvaluationCategory F x d)).obj (ULift.up 0 : ULift.{u} (Fin 2))) ⋙
        markedBarEvaluationCylinder F x d = markedBarEvaluationContract F x d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f with
  | @mk v a b f =>
    let g := markedBarFiberCylinderMap (by decide : (0 : Fin 2) ≤ 0) f
    change Sigma.SigmaHom.mk g =
      Sigma.SigmaHom.mk (𝟙 (MarkedBarEvaluationFiber.identityFactorization F x d v))
    exact congrArg Sigma.SigmaHom.mk (Subtype.ext (markedBarFiberCylinderMap_zero _ f))

private theorem barEvaluationCylinder_one (d : SimplexCategoryᵒᵖ) :
    (𝟭 (MarkedBarEvaluationCategory F x d)).prod'
      ((Functor.const (MarkedBarEvaluationCategory F x d)).obj (ULift.up 1 : ULift.{u} (Fin 2))) ⋙
        markedBarEvaluationCylinder F x d = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f with
  | @mk v a b f =>
    let g := markedBarFiberCylinderMap (by decide : (1 : Fin 2) ≤ 1) f
    change Sigma.SigmaHom.mk g = Sigma.SigmaHom.mk f
    exact congrArg Sigma.SigmaHom.mk (markedBarFiberCylinderMap_one _ f)

private theorem diagonalCylinder_endpoint_one :
    sharpIntervalVertex (markedBarEvaluationDiagonalMarked F x) 1 ≫ markedBarDiagonalCylinder F x =
      𝟙 (markedBarEvaluationDiagonalMarked F x) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let a' : barChain F x d := a
  let T := (𝟭 (MarkedBarEvaluationCategory F x d)).prod'
    ((Functor.const (MarkedBarEvaluationCategory F x d)).obj (ULift.up 1 : ULift.{u} (Fin 2)))
  change a' ⋙ T ⋙ markedBarEvaluationCylinder F x d = a'
  exact (congrArg (a' ⋙ ·) (barEvaluationCylinder_one F x d)).trans a'.comp_id

private theorem identityFactorization_heq (d : SimplexCategoryᵒᵖ)
    {v w : (F.diagram.presheaf.value x).obj d} (h : v = w) :
    MarkedBarEvaluationFiber.identityFactorization F x d v ≍
      MarkedBarEvaluationFiber.identityFactorization F x d w := by
  cases h
  rfl

private theorem barEvaluationContractMap_label
    (d : SimplexCategoryᵒᵖ) {a b : MarkedBarEvaluationCategory F x d} (f : a ⟶ b) :
    let := homCategoryAtDegree B d
    (barEvaluationLabels F x d).map ((markedBarEvaluationContract F x d).map f) = 𝟙 x := by
  change Sigma.SigmaHom a b at f
  cases f
  rfl

private theorem diagonalCylinder_endpoint_zero :
    sharpIntervalVertex (markedBarEvaluationDiagonalMarked F x) 0 ≫ markedBarDiagonalCylinder F x =
      markedBarEvaluationDiagonalAugmentationMarked F x ≫ markedBarEvaluationDiagonalIdentityMarked F x := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let a' : barChain F x d := a
  let T := (𝟭 (MarkedBarEvaluationCategory F x d)).prod'
    ((Functor.const (MarkedBarEvaluationCategory F x d)).obj (ULift.up 0 : ULift.{u} (Fin 2)))
  change a' ⋙ T ⋙ markedBarEvaluationCylinder F x d =
    (Functor.const (Fin (d.unop.len + 1))).obj
      ⟨(a'.obj 0).1, MarkedBarEvaluationFiber.identityFactorization F x d (a'.obj 0).1⟩
  rw [barEvaluationCylinder_zero]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · have h := evaluationIndex_eq F x (a'.map (homOfLE (Fin.zero_le i)))
    exact Sigma.ext h.symm (identityFactorization_heq F x d h.symm)
  · let E := barEvaluationLabels F x d
    let := homCategoryAtDegree B d
    apply E.map_injective
    rw [E.map_comp, E.map_comp, eqToHom_map, eqToHom_map]
    change E.map ((markedBarEvaluationContract F x d).map (a'.map f)) =
      𝟙 x ≫ E.map (𝟙 (⟨(a'.obj 0).1,
        MarkedBarEvaluationFiber.identityFactorization F x d (a'.obj 0).1⟩ :
          MarkedBarEvaluationCategory F x d)) ≫ 𝟙 x
    rw [barEvaluationContractMap_label, E.map_id]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The actual evaluated diagonal augmentation is an absolute Cartesian
equivalence, using the marked diagonal cylinder and the original model. -/
theorem absoluteCartesianEquivalences_markedBarDiagonalAugmentation
    [HomotopicalAlgebra.ModelCategory MarkedSSet.{u}]
    (hW : HomotopicalAlgebra.weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences) :
    absoluteCartesianEquivalences (markedBarEvaluationDiagonalAugmentationMarked F x) :=
  absoluteCartesianEquivalences_of_sharpInterval_contraction hW
    (markedBarEvaluationDiagonalAugmentationMarked F x) (markedBarEvaluationDiagonalIdentityMarked F x)
    (markedBarEvaluationDiagonalIdentityMarked_comp F x) (markedBarDiagonalCylinder F x)
    (diagonalCylinder_endpoint_zero F x) (diagonalCylinder_endpoint_one F x)


/-- The original marked bar augmentation is a projective weak equivalence,
checked at all its original marked evaluations. -/
theorem projectiveWeakEquivalences_markedBarDiagonalDiagramAugmentation
    [HomotopicalAlgebra.ModelCategory MarkedSSet.{u}]
    (hW : HomotopicalAlgebra.weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences) :
    projectiveWeakEquivalences B (markedBarDiagonalDiagramAugmentation F) := by
  intro x
  unfold markedBarDiagonalDiagramAugmentation
  rw [component_ofMarkedComponents]
  exact absoluteCartesianEquivalences_markedBarDiagonalAugmentation F x hW

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
