module

public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter1.WeakContractibility

import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter7.YonedaPathComponents
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import HigherToposTheory.Chapter1.GeometricRealizationUniverse

/-!
# Contractible mapping spaces of presheaves

The mapping space from the Yoneda image `j(x)` to a presheaf `F` is weakly contractible exactly
when the value `F(x)` is
([HTT Lemma 5.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342)). Each presheaf `F`
is the colimit of the presheaves `j(x)` over the maps `j(x) ⟶ F`
([HTT Lemma 5.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=343)). So the mapping
space from `F` to `G` is weakly contractible as soon as `G(x)` is so whenever `F(x)` has a point.

These facts are used to find the initial sheaf on a site in
`HigherToposTheory.Chapter6.InitialSheaves`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace presheaves

private theorem contractible_fiber_iff_of_zigzag {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsWeaklyContractible (pullback P.hom v) ↔ IsWeaklyContractible (pullback Q.hom v) := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, a, ha⟩ := h
    exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      ((covariantHEquivalences_iff_geometric_vertexFibres a hp hq).1 ha v)

private theorem contractible_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    IsWeaklyContractible X ↔ IsWeaklyContractible Y :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso e.hom)

private theorem contractible_pointedSpaceFiber_iff (X : KanCat.{u}) :
    IsWeaklyContractible (pointedSpaceFiber (spaces.ofKan X)) ↔ IsWeaklyContractible X.obj :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (liftedSpaceToPointedFiber_inverse X))).symm.trans (isWeaklyContractible_ulift_iff X.obj)

/-- **Yoneda lemma for contractibility.** The mapping space from the Yoneda image of `x` to a
presheaf `F` is weakly contractible exactly when the value `F(x)` is. -/
theorem isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff {C : SSet.{u}}
    (x : C _⦋0⦌) (F : (presheaves C) _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace (printedYonedaVertex x) F) ↔
      IsWeaklyContractible (kanValue F x).obj := by
  let v : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C := SSet.const F
  have hv : v ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      SSet.const (spaces.ofKan (kanValue F x)) := by
    rw [SSet.const_comp]
    exact congrArg _ (eval_presheaf F x)
  have h := contractible_fiber_iff_of_zigzag (printedYonedaEvaluation_corepresentable x) v
  have h₁ := contractible_iff_of_iso
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace (printedYonedaVertex x) F)
  let e : pullback (pullback.snd pointedSpacesProjection.{u}
      (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})) v ≅
      pointedSpaceFiber (spaces.ofKan (kanValue F x)) :=
    pullbackLeftPullbackSndIso _ _ v ≪≫ pullbackSymmetry _ _ ≪≫
      eqToIso (congrArg (fun t ↦ pullback t pointedSpacesProjection.{u}) hv)
  exact h₁.symm.trans (h.trans ((contractible_iff_of_iso e).trans
    (contractible_pointedSpaceFiber_iff _)))

/-- The value of the Yoneda image of `x` at `x` has a point, namely the identity. -/
theorem nonempty_kanValue_printedYonedaVertex {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty ((kanValue (printedYonedaVertex x) x).obj _⦋0⦌) := by
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex x
  obtain ⟨v, -⟩ := π₀.mk_surjective (Y.homEquiv (𝟙 (HomotopyCategory.mk (printedYonedaVertex x))))
  have h := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌)
    (eval_presheaf (printedYonedaVertex x) x)
  rw [spaces.vertexEquiv_ofKan] at h
  exact ⟨cast h v⟩

/-- A map of presheaves carries points of values to points of values. -/
theorem nonempty_kanValue_of_edge {C : SSet.{u}} {F G : (presheaves C) _⦋0⦌}
    (f : (presheaves C).Edge F G) (x : C _⦋0⦌) (h : Nonempty ((kanValue F x).obj _⦋0⦌)) :
    Nonempty ((kanValue G x).obj _⦋0⦌) := by
  have e := (f.map (evalAtVertex (liftedVertex x) spaces.{u})).ofEq
    (eval_presheaf F x) (eval_presheaf G x)
  have := spaceNonempty_of_edge e
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at this
  exact this h

/-- A presheaf has a point at `x` exactly when it receives a map from the Yoneda image of `x`. -/
theorem nonempty_kanValue_iff_nonempty_edge {C : SSet.{u}} (F : (presheaves C) _⦋0⦌)
    (x : C _⦋0⦌) : Nonempty ((kanValue F x).obj _⦋0⦌) ↔
      Nonempty ((presheaves C).Edge (printedYonedaVertex x) F) := by
  refine ⟨fun h ↦ nonempty_edge_printedYonedaVertex x F ?_, fun ⟨f⟩ ↦
    nonempty_kanValue_of_edge f x (nonempty_kanValue_printedYonedaVertex x)⟩
  have he := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) (eval_presheaf F x)
  rw [spaces.vertexEquiv_ofKan] at he
  exact h.map (cast he.symm)

private theorem oppositeCocone_apex {K X : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (x : X _⦋0⦌)
    (hx : simplicialJoinInr K Δ[0] ≫ f = SSet.const x) :
    simplicialJoinInl Δ[0] K.op ≫ oppositeCoconeDiagram f = SSet.const (opObjEquiv.symm x) := by
  have h := oppositeUnderJoinSimplexIso_free K ⦋0⦌
  have h' : simplicialJoinInl (Δ[0] : SSet.{u}) K.op =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr K Δ[0]) ≫
        (oppositeUnderJoinSimplexIso K ⦋0⦌).hom := (Iso.eq_inv_comp _).2 h.symm
  have hf : oppositeCoconeDiagram f =
    (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map f := by rw [oppositeCoconeDiagram]
  rw [hf, h', Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← opFunctor.map_comp]
  erw [hx]
  rfl

private theorem contractible_leftMappingSpace_of_colimit {K C : SSet.{u}} [C.Quasicategory]
    {f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hf : IsColimitDiagram f) {x : C _⦋0⦌}
    (hx : simplicialJoinInr K Δ[0] ≫ f = SSet.const x) (z : C _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, IsWeaklyContractible
      (leftMappingSpace ((simplicialJoinInl K Δ[0] ≫ f).app (op ⦋0⦌) k) z)) :
    IsWeaklyContractible (leftMappingSpace x z) := by
  have hC : C.op.Quasicategory := quasicategory_op
  have key (y : C _⦋0⦌) : IsWeaklyContractible (leftMappingSpace y z) ↔
      IsHomotopyTruncated (-2) (HigherToposTheory.rightMappingSpace (C := C.op)
        (opObjEquiv.symm z) (opObjEquiv.symm y)) := by
    rw [isHomotopyTruncated_rightMappingSpace_op_iff,
      ← isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace]
    simp only [IsHomotopyTruncated, le_refl, ite_eq_left]
  have hL := (isColimitDiagram_iff_isLimitDiagram_opposite f).1 hf
  have := hL.isHomotopyTruncated_rightMappingSpace (k := -2) (d := opObjEquiv.symm z) (by
    intro v
    rw [oppositeCoconeDiagram_restrict]
    exact (key _).1 (h (opObjEquiv v)))
  rw [oppositeCocone_apex f x hx, SSet.yonedaEquiv_const] at this
  exact (key x).2 this

/-- **Maps out of a presheaf see only its support.** If `G(x)` is weakly contractible whenever
`F(x)` has a point, then the mapping space from `F` to `G` is weakly contractible: `F` is the
colimit of the Yoneda images `j(x)` over the points of its values. -/
theorem isWeaklyContractible_leftMappingSpace_of_support {C : SSet.{u}}
    (F G : (presheaves C) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, Nonempty ((kanValue F x).obj _⦋0⦌) →
      IsWeaklyContractible (kanValue G x).obj) :
    IsWeaklyContractible (leftMappingSpace F G) := by
  refine contractible_leftMappingSpace_of_colimit
    (isColimitDiagram_printedYonedaDensityCone C F) (printedYonedaDensityCone_apex C F) G ?_
  intro k
  let x := printedYonedaDensityVertex k
  have hx : (simplicialJoinInl _ Δ[0] ≫ printedYonedaDensityCone C F).app (op ⦋0⦌) k =
      printedYonedaVertex x := by
    erw [printedYonedaDensityCone_diagram]
    rfl
  rw [hx, isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff]
  exact h x (nonempty_kanValue_of_edge (printedYonedaDensityLeg k) x
    (nonempty_kanValue_printedYonedaVertex x))

end presheaves

/-- An object `x` of an ∞-category is initial exactly when each mapping space out of `x` is
weakly contractible. -/
theorem isInitial_iff_isWeaklyContractible_leftMappingSpace {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) : IsInitial C x ↔ ∀ y : C _⦋0⦌, IsWeaklyContractible (leftMappingSpace x y) := by
  have hC : C.op.Quasicategory := quasicategory_op
  have key (y : C _⦋0⦌) : IsWeaklyContractible (leftMappingSpace x y) ↔
      IsHomotopyTruncated (-2) (HigherToposTheory.rightMappingSpace (C := C.op)
        (opObjEquiv.symm y) (opObjEquiv.symm x)) := by
    rw [isHomotopyTruncated_rightMappingSpace_op_iff,
      ← isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace]
    simp only [IsHomotopyTruncated, le_refl, ite_eq_left]
  refine (isTruncatedObject_neg_two_iff_isFinal (C := C.op) (opObjEquiv.symm x)).symm.trans
    ⟨fun h y ↦ (key y).2 (h _), fun h y ↦ (key (opObjEquiv y)).1 (h _)⟩

end

end HigherToposTheory
