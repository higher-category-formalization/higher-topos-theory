module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos

/-!
# Pro-spaces

[HTT Definition 7.1.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732). The ∞-category
`Pro(𝒮)` of pro-spaces is the opposite of the full subcategory of `Fun(𝒮, 𝒮)` on the accessible left
exact functors.

* `IsAccessibleFunctor F`: the functor `F` is `κ`-continuous for some small regular cardinal `κ`.
* `proSpaces`: the ∞-category `Pro(𝒮)`. Its objects are the vertices `proVertex F hF`, see
  `exists_eq_proVertex`.
* `isFinal_proVertex_id`: the identity functor of `𝒮` is a final object of `Pro(𝒮)`. By the Yoneda
  lemma, `Map(id, F)` is `F(pt)`, which is contractible for a left exact functor `F`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial leftMappingSpace)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

open ClosedComplementLocality

/-- A functor between ∞-categories is accessible if it is `κ`-continuous for some small regular
cardinal `κ`: the source has small `κ`-filtered colimits and the functor preserves them.
HTT Definition 5.4.2.5 also assumes that the source is an accessible ∞-category. This is not part of
the definition here. It holds for the source `𝒮`, the only case used for pro-spaces, by HTT Example
5.4.2.7. -/
@[expose] def IsAccessibleFunctor {C D : SSet.{v}} (F : C ⟶ D) : Prop :=
  ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize F κ

/-- The functors `𝒮 ⟶ 𝒮` which represent pro-spaces: the accessible left exact ones. -/
structure IsProSpace (F : spaces.{u} ⟶ spaces.{u}) : Prop where
  /-- The functor is left exact. -/
  isLeftExact : IsLeftExact F
  /-- The functor is accessible. -/
  isAccessible : IsAccessibleFunctor.{u} F

/-- The objects of `Fun(𝒮, 𝒮)` which are accessible left exact functors. -/
@[expose] def proSpaceObjects :
    ObjectProperty ((ihom spaces.{u}).obj spaces.{u}).HomotopyCategory :=
  fun x ↦ IsProSpace ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x))

/-- The full subcategory of `Fun(𝒮, 𝒮)` on the accessible left exact functors. -/
abbrev proSpaceFunctors : ((ihom spaces.{u}).obj spaces.{u}).Subcomplex :=
  fullSubcategory _ proSpaceObjects

/-- **HTT Definition 7.1.6.1.** The ∞-category `Pro(𝒮)` of pro-spaces is the opposite of the full
subcategory of `Fun(𝒮, 𝒮)` spanned by the accessible left exact functors. -/
abbrev proSpaces : SSet.{u + 1} := (proSpaceFunctors.{u} : SSet.{u + 1}).op

instance : ((ihom spaces.{u}).obj spaces.{u}).Quasicategory := quasicategory_ihom _ _

/-- `Pro(𝒮)` is an ∞-category. -/
instance quasicategory_proSpaces : proSpaces.{u}.Quasicategory :=
  LeanFormalizations.Quasicategories.quasicategory_op

/-- An accessible left exact functor as an object of the full subcategory of `Fun(𝒮, 𝒮)`. -/
@[expose] def proSpaceFunctorVertex (F : spaces.{u} ⟶ spaces.{u}) (hF : IsProSpace F) :
    (proSpaceFunctors.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ F, (mem_fullSubcategory_obj_zero _ _).2 (by
    change IsProSpace ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F))
    rwa [Equiv.symm_apply_apply])⟩

/-- The object of `Fun(𝒮, 𝒮)` underlying `proSpaceFunctorVertex F hF` is `F`. -/
@[simp]
theorem proSpaceFunctorVertex_val (F : spaces.{u} ⟶ spaces.{u}) (hF : IsProSpace F) :
    (proSpaceFunctorVertex F hF).val = functionSpaceVertexEquiv _ _ F := by
  rw [proSpaceFunctorVertex]

/-- The pro-space given by an accessible left exact functor. -/
@[expose] def proVertex (F : spaces.{u} ⟶ spaces.{u}) (hF : IsProSpace F) : proSpaces.{u} _⦋0⦌ :=
  opObjEquiv.symm (proSpaceFunctorVertex F hF)

/-- Every object of `Pro(𝒮)` is given by an accessible left exact functor. -/
theorem exists_eq_proVertex (x : proSpaces.{u} _⦋0⦌) : ∃ F hF, x = proVertex F hF := by
  let y := opObjEquiv x
  have hy : IsProSpace ((functionSpaceVertexEquiv _ _).symm y.val) :=
    (mem_fullSubcategory_obj_zero _ _).1 y.property
  refine ⟨_, hy, opObjEquiv.injective (Eq.trans (Subtype.ext ?_) (Equiv.apply_symm_apply _ _).symm)⟩
  exact ((proSpaceFunctorVertex_val _ hy).trans (Equiv.apply_symm_apply _ _)).symm

/-- The ∞-category of spaces has small colimits. -/
theorem admitsSmallColimits_spaces : PresheafAmbient.AdmitsSmallColimits.{u} spaces.{u} :=
  isInfinityTopos_spaces.admitsSmallColimits

/-- The identity functor of `𝒮` is accessible and left exact. -/
theorem isProSpace_id : IsProSpace (𝟙 spaces.{u}) where
  isLeftExact := isLeftExact_of_isIso _
  isAccessible := ⟨Cardinal.aleph0, inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ d ↦ admitsSmallColimits_spaces d,
    fun {K} _ _ c hc ↦ (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩

/-- The space of natural transformations from the identity of `𝒮` to a left exact functor is
contractible. -/
theorem isWeaklyContractible_leftMappingSpace_id {F : spaces.{u} ⟶ spaces.{u}}
    (hF : IsLeftExact F) : IsWeaklyContractible (leftMappingSpace
      (functionSpaceVertexEquiv _ _ (𝟙 spaces.{u})) (functionSpaceVertexEquiv _ _ F)) :=
  isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits admitsSmallColimits_spaces
    (fun {K} _ c hc ↦ (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc)
    (hF.isFinal_image isFinal_onePointSpace)

/-- Contractibility of mapping spaces in a full subcategory. -/
private theorem isWeaklyContractible_leftMappingSpace_fullSubcategory {C : SSet.{u}}
    [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌)
    (h : IsWeaklyContractible (leftMappingSpace x.val y.val)) :
    IsWeaklyContractible (leftMappingSpace x y) := by
  rw [isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace] at h ⊢
  have := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι x y))).2 h

/-- **The final pro-space.** The identity functor of `𝒮` is a final object of `Pro(𝒮)`. HTT uses
this in Remark 7.1.6.12. -/
theorem isFinal_proVertex_id : IsFinal proSpaces.{u} (proVertex (𝟙 _) isProSpace_id) := by
  refine (isInitial_iff_isFinal_op _).1
    ((isInitial_iff_isWeaklyContractible_leftMappingSpace _).2 fun y ↦ ?_)
  apply isWeaklyContractible_leftMappingSpace_fullSubcategory
  have hy : IsProSpace ((functionSpaceVertexEquiv _ _).symm y.val) :=
    (mem_fullSubcategory_obj_zero _ _).1 y.property
  have h := isWeaklyContractible_leftMappingSpace_id hy.isLeftExact
  rwa [Equiv.apply_symm_apply] at h

end

end HigherToposTheory.ToposShape
