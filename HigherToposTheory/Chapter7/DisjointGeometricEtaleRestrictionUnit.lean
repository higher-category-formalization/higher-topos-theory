module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleRestrictionEdges
public import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.PresheafRestrictionYoneda
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import all HigherToposTheory.Chapter7.DisjointGeometricEtaleRestrictionEdges

/-! The unit of the chosen left adjoint to restriction on actual affine geometric charts. -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite SSet MonoidalClosed
open LeanFormalizations.Quasicategories
open HigherToposTheory.PresheafUniversalProperty
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

local notation "A" => nerve (Discrete I)
local notation "B" => nerve (SmallAffineEtale K)
local notation "j" => nerveMap (smallAffineBasis K)

set_option backward.isDefEq.respectTransparency false in
theorem affinePresheafRestriction_preservesSmallColimits :
    PreservesSmallColimits (affinePresheafRestriction K) := by
  intro J hJ q hq
  let hasColim := @exists_colimitDiagram_spaces.{u} J hJ
  let f := presheaves.oppositeLift j
  refine (isColimitDiagram_functorSimplicialSet_iff _ (fun v ↦
    hasColim ((simplicialRightConeDiagram.app J ≫
      (q ≫ affinePresheafRestriction K)) ≫ evalAtVertex v spaces.{u}))).2 fun v ↦ ?_
  rw [Category.assoc, show affinePresheafRestriction K ≫ evalAtVertex v spaces.{u} =
    evalAtVertex (f.app (op ⦋0⦌) v) spaces.{u} from evalAtVertex_pre_eq f v]
  exact (isColimitDiagram_functorSimplicialSet_iff q (fun w ↦
    hasColim ((simplicialRightConeDiagram.app J ≫ q) ≫
      evalAtVertex w spaces.{u}))).1 hq _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem affinePushforward_restrict_areHomotopic :
    AreHomotopic (presheaves.pushforward j ≫ affinePresheafRestriction K) (𝟙 (presheaves A)) := by
  let P := presheaves A
  let L := presheaves.pushforward j ≫ affinePresheafRestriction K
  have hL : PreservesSmallColimits L := fun q hq ↦ by
    rw [← Category.assoc]
    exact affinePresheafRestriction_preservesSmallColimits K _
      (presheaves.pushforward_preservesColimit j q hq)
  have hId : PreservesSmallColimits (𝟙 P) := fun q hq ↦ by rwa [Category.comp_id]
  let Q := colimitPreservingFunctors A P
  let E := yonedaRestriction A P
  have hE : categoricalEquivalences E :=
    categoricalEquivalences_yonedaRestriction A fun q ↦
      (exists_limitAndColimitDiagrams_presheaves q).2
  have hj : SimplicialMap.IsFullyFaithful j := isFullyFaithful_nerveMap_iff.2
    ⟨inferInstance, inferInstance⟩
  have hJ : AreHomotopic (printedYonedaEmbedding A ≫ L)
      (printedYonedaEmbedding A ≫ 𝟙 P) := by
    have h₁ := (presheaves.pushforward_printedYoneda_square (f := j)).comp_right
      (affinePresheafRestriction K)
    have h₂ : AreHomotopic
        (((SSet.uliftFunctor.{u + 1, u}).map j ≫ printedYonedaEmbedding B) ≫
          affinePresheafRestriction K) (printedYonedaEmbedding A) := by
      rw [Category.assoc]
      exact (areHomotopic_printedYonedaEmbedding_of_isFullyFaithful hj).symm
    exact (congrArg₂ AreHomotopic (Category.assoc _ _ _) (Category.comp_id _).symm).mp
      (h₁.trans h₂)
  let prop : ObjectProperty ((ihom P).obj P).HomotopyCategory :=
    fun x ↦ PreservesSmallColimits ((SSet.functionSpaceVertexEquiv P P).symm (HomotopyCategory.objEquiv x))
  let v (f : P ⟶ P) (hf : PreservesSmallColimits f) : Q.toSSet _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv _ _ f, (mem_fullSubcategory_obj_zero prop _).2 (by
      change PreservesSmallColimits
        ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.functionSpaceVertexEquiv _ _ f))
      rwa [Equiv.symm_apply_apply])⟩
  let v₁ := v L hL
  let v₂ := v (𝟙 P) hId
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨ff⟩ := (fullyFaithful_of_categorical _ hE).ordinary
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hJ ⊢
  obtain ⟨e⟩ := hJ
  have he (f : P ⟶ P) (hf : PreservesSmallColimits f) :
      (mapHomotopyCategory E).obj (HomotopyCategory.mk (v f hf)) =
        HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding A ≫ f)) := by
    rw [mapHomotopyCategory_obj_mk]
    change HomotopyCategory.mk (((pre (printedYonedaEmbedding A)).app P).app
      (op ⦋0⦌) (SSet.functionSpaceVertexEquiv P P f)) = _
    exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre (printedYonedaEmbedding A) f)
  let e' : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂ :=
    ff.preimageIso (eqToIso (he _ hL) ≪≫ e ≪≫ eqToIso (he _ hId).symm)
  exact ⟨eqToIso (mapHomotopyCategory_obj_mk Q.ι v₁).symm ≪≫
    (mapHomotopyCategory Q.ι).mapIso e' ≪≫ eqToIso (mapHomotopyCategory_obj_mk Q.ι v₂)⟩

theorem affinePushforwardUnit_isIso (x : (presheaves A) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk ((presheaves.pushforwardUnit j).component x)) := by
  have hff := (presheaves.pushforward_isLeftAdjoint j).isFullyFaithful_iff_areHomotopic_id.2
    (affinePushforward_restrict_areHomotopic K)
  exact ((presheaves.pushforwardUnit j).isFullyFaithful_iff_isIso_component
    (presheaves.pushforwardUnit_isUnit j)).1 hff x

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
