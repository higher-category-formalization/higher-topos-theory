module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter5.ProductPreservingPresheaves
public import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation

/-!
# Truncated presheaves

The truncated objects of `P_Σ(C)` in
[HTT Remark 5.5.8.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=533), April 2017, printed
p. 515. HTT writes `n` for the truncation level; here it is an integer `k`, with the conventions of
`IsTruncatedObject`.

* `isTruncatedObject_productPreservingPresheaves_iff`: an object of `P_Σ(C)` is `k`-truncated
  exactly when its values are `k`-truncated spaces.
* `isTruncatedObject_printedPresheaves_iff`: the same for the ∞-category `𝒫(A)` of all presheaves
  on a small simplicial set `A`.
* `isTruncatedObject_fullSubcategory_printedPresheaves_iff`: the same for every full subcategory of
  `𝒫(A)` which contains the representable presheaves.

If `F` is truncated, then so is the mapping space `Map(j(a), F)`, which is equivalent to `F(a)` by
the Yoneda lemma. HTT proves the converse by writing each presheaf as a colimit of representable
ones. Here it is the statement that a diagram with truncated values is a truncated object
(`isTruncatedObject_functionSpaceVertexEquiv`), so no colimits are needed. Mapping spaces in a full
subcategory are those of the ambient ∞-category.

The remark also says that composition with the truncation functor of spaces gives the truncation
functor of `P_Σ(C)`. See `HigherToposTheory/Chapter7/ProductPreservingPresheafTruncation.lean`.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem isHomotopyTruncated_iff_of_covariantHEquivalences {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) (v : (Δ[0] : SSet.{u}) ⟶ S) (k : ℤ) :
    IsHomotopyTruncated k (pullback P.hom v) ↔ IsHomotopyTruncated k (pullback Q.hom v) :=
  isHomotopyTruncated_iff_of_geometricWeakEquivalence
    ((covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf v) k

/-- Covariantly equivalent left fibrations have `k`-truncated fibres over the same vertices. -/
theorem LeftFibrationCovariantZigzag.isHomotopyTruncated_fiber_iff {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) (v : (Δ[0] : SSet.{u}) ⟶ S) (k : ℤ) :
    IsHomotopyTruncated k (pullback P.hom v) ↔ IsHomotopyTruncated k (pullback Q.hom v) := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    exact isHomotopyTruncated_iff_of_covariantHEquivalences f hp hq hf v k
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The fibres of the undercategory of `a` are the mapping spaces out of `a`. -/
private theorem isHomotopyTruncated_undercategory_fiber_iff {C : SSet.{u}} [C.Quasicategory]
    (a x : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (pullback (simplicialUndercategoryProjection
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) ↔
        IsHomotopyTruncated k (rightMappingSpace a x) :=
  (isHomotopyTruncated_iff_of_geometricWeakEquivalence (simplicialGeometricWeakEquivalences.of_isIso
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace a x).hom) k).trans
    (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace a x k)

/-- A space is truncated when the space of maps from the point to it is truncated. -/
private theorem isTruncatedObject_spaces_iff_point (x : spaces.{u} _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k x ↔
      IsHomotopyTruncated k (rightMappingSpace (spaces.ofKan onePointSpace) x) := by
  refine ⟨fun h ↦ h _, fun h ↦ ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X, spaces.ofKan X = x := ⟨_, spaces.ofKan_vertexEquiv x⟩
  have : (rightMappingSpace (spaces.ofKan onePointSpace) (spaces.ofKan X)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : X.obj.KanComplex := X.property
  have : ((ihom onePointSpace.{u}.obj).obj X.obj).KanComplex :=
    KanCat.kanComplex_sHom onePointSpace X
  have h₁ := (isHomotopyTruncated_ulift_iff _ k).1
    ((isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (spacesInternalHomToRightMapping_homotopyInverse onePointSpace X) k).2 h)
  let e : (Δ[0] : SSet.{u}) ≅ onePointSpace.{u}.obj :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  let i : (ihom onePointSpace.{u}.obj).obj X.obj ≅ X.obj :=
    ⟨(pre e.hom).app _, (pre e.inv).app _, by
      rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app], by
      rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]⟩ ≪≫
        ihomPointIso X.obj
  exact (isTruncatedObject_spaces_iff k X.obj).2
    ((isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso i.hom) k).1 h₁)

/-- By the Yoneda lemma, the space of maps from the representable presheaf `j(a)` to a presheaf `F`
is `k`-truncated exactly when the space `F(a)` is. -/
theorem isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff {A : SSet.{u}} (a : A _⦋0⦌)
    (F : (printedPresheaves A) _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (rightMappingSpace (printedYonedaVertex a) F) ↔
      IsTruncatedObject k
        ((evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌) F) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let q := evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}
  have h := (printedYonedaEvaluation_corepresentable a).isHomotopyTruncated_fiber_iff
    (SSet.const F) k
  rw [← isHomotopyTruncated_undercategory_fiber_iff, isTruncatedObject_spaces_iff_point,
    ← isHomotopyTruncated_undercategory_fiber_iff]
  refine h.trans (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (pullbackLeftPullbackSndIso pointedSpacesProjection q (SSet.const F)).hom) k |>.trans ?_)
  have h₁ : (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ q = SSet.const (q.app (op ⦋0⦌) F) :=
    SSet.const_comp _ _
  have h₂ : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have key {a a' b b' : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (ha : a = a') (hb : b = b') :
      IsHomotopyTruncated k (pullback (simplicialUndercategoryProjection a) b) ↔
        IsHomotopyTruncated k (pullback (simplicialUndercategoryProjection a') b') := by
    subst ha hb
    rfl
  exact key h₂ h₁

/-- **Truncated presheaves.** Let `A` be a small simplicial set. A presheaf on `A` is a
`k`-truncated object of `𝒫(A)` if and only if its values are `k`-truncated spaces. -/
theorem isTruncatedObject_printedPresheaves_iff {A : SSet.{u}} (F : (printedPresheaves A) _⦋0⦌)
    (k : ℤ) : IsTruncatedObject k F ↔ ∀ a : A _⦋0⦌, IsTruncatedObject k
      ((evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌) F) := by
  refine ⟨fun h a ↦ (isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff a F k).1 (h _),
    fun h ↦ ?_⟩
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective F
  refine isTruncatedObject_functionSpaceVertexEquiv f fun x ↦ ?_
  obtain ⟨a, rfl⟩ : ∃ a, printedYonedaEvaluationVertex a = x := ⟨opObjEquiv x.down, rfl⟩
  rw [← evalAtVertex_app_functionSpaceVertexEquiv]
  exact h a

/-- Let `Q` be a class of presheaves on `A` which contains the representable presheaves. An object
of the full subcategory `Q` of `𝒫(A)` is `k`-truncated there if and only if its values are
`k`-truncated spaces. -/
theorem isTruncatedObject_fullSubcategory_printedPresheaves_iff {A : SSet.{u}}
    {Q : ObjectProperty (printedPresheaves A).HomotopyCategory}
    (hQ : ∀ a : A _⦋0⦌, Q (HomotopyCategory.mk (printedYonedaVertex a)))
    (F : (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1}) _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k F ↔ ∀ a : A _⦋0⦌, IsTruncatedObject k
      ((evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌) F.val) := by
  let i := (fullSubcategory (printedPresheaves A) Q).ι
  have key (G) : IsHomotopyTruncated k (rightMappingSpace G F) ↔
      IsHomotopyTruncated k (rightMappingSpace (i.app (op ⦋0⦌) G) (i.app (op ⦋0⦌) F)) := by
    have := isIso_rightMappingSpaceMap_fullSubcategory_ι Q G F
    exact ((isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso G F).hom) k).trans
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap i G F)) k)).trans
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso
          (rightMappingSpaceIso (i.app (op ⦋0⦌) G) (i.app (op ⦋0⦌) F)).hom) k).symm
  constructor
  · intro h a
    let G : (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1}) _⦋0⦌ :=
      ⟨printedYonedaVertex a, (mem_fullSubcategory_obj_zero Q _).2 (hQ a)⟩
    exact (isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff a F.val k).1
      ((key G).1 (h G))
  · exact fun h G ↦ (key G).2 ((isTruncatedObject_printedPresheaves_iff F.val k).2 h _)

/-- **HTT Remark 5.5.8.26, truncated objects.** An object `F` of `P_Σ(C)` is `k`-truncated if and
only if its values are `k`-truncated spaces. The ∞-category `C` need not have finite coproducts. -/
theorem isTruncatedObject_productPreservingPresheaves_iff {C : SSet.{u}} [C.Quasicategory]
    (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k F ↔ ∀ c : C _⦋0⦌, IsTruncatedObject k
      ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌) F.val) :=
  isTruncatedObject_fullSubcategory_printedPresheaves_iff
    (fun c ↦ productPreservingPresheafObjects_printedYoneda (ULift.up c)) F k

end

end HigherToposTheory
