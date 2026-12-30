module

import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import HigherToposTheory.Chapter6.LTopEtaleDuality

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial
universe u
namespace HigherToposTheory.LTopRepresentableSheaves
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev vertexImage25 {T E : SSet.{u}} (j : T ⟶ E)
    (y : E.HomotopyCategory) : Prop :=
  ∃ x : T _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) x) ≅ y)

def family : (LTop.{u} : SSet.{u+2}).op ⟶ (ihom (LTop.{u} : SSet.{u+2})).obj spaces.{u+1} :=
  flipFamily (locallySmallYonedaEmbedding _ isLocallySmallQuasicategory_LTop)
theorem family_value (x : (LTop.{u} : SSet.{u+2}).op _⦋0⦌) :
    IsCorepresentedBy ((functionSpaceVertexEquiv _ _).symm (family.app (op ⦋0⦌) x)) (opObjEquiv x) := by
  rw [family, ← flipFamily_eval, flipFamily_flipFamily]
  have hj := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding (LTop.{u} : SSet.{u + 2})
    isLocallySmallQuasicategory_LTop
  have h := hj.comp_right (evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv x)) spaces.{u + 2})
  rw [Category.assoc, presheavesValueLift_evalAtVertex, ← Category.assoc, ← Functor.map_comp] at h
  exact h

theorem family_range : Subcomplex.range family.{u} ≤ lTopSheaves.{u} := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  exact (family_value x).isLTopSheaf

def toSheaves : (rTop.{u} : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2}) :=
  rTopToLTopOp ≫ Subcomplex.lift family family_range

theorem family_ff : SimplicialMap.IsFullyFaithful family.{u} := by
  exact RTopPullbacks.isFullyFaithful_coYoneda (LTop.{u} : SSet.{u+2})
    isLocallySmallQuasicategory_LTop

end
end HigherToposTheory.LTopRepresentableSheaves

namespace HigherToposTheory.LTopRepresentableSheaves
private noncomputable def mapPairIso {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : A _⦋0⦌) (y : B _⦋0⦌)
    (e : (mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk x) ≅ SSet.HomotopyCategory.mk y) :
    SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) ≅
    SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) y) :=
  (mapHomotopyCategory g).mapIso e
set_option backward.isDefEq.respectTransparency false in
/-- HTT 6.3.5.20 and the representability step of 6.3.5.15, pp. 633–634. -/
theorem essImage_toSheaves_of_representable
    (F : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌)
    (hF : IsRepresentableLTopSheaf ((functionSpaceVertexEquiv _ _).symm F.val)) :
    vertexImage25 toSheaves (SSet.HomotopyCategory.mk F) := by
  let : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨x, hx⟩ := hF
  let y : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌ := opObjEquiv.symm x
  have hy := family_value y
  rw [show opObjEquiv y = x from Equiv.apply_symm_apply _ _] at hy
  have hHom := hy.areHomotopic hx
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hHom
  obtain ⟨eF⟩ := hHom
  have hFF : SimplicialMap.IsFullyFaithful lTopSheaves.{u}.ι := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
    apply isFullyFaithful_fullSubcategory_ι
  have hEq := isCategoricalEquivalence_rTopToLTopOp.{u}.isEquivalence_mapHomotopyCategory
  obtain ⟨v, ⟨ev⟩⟩ := hEq.essSurj.mem_essImage (SSet.HomotopyCategory.mk y)
  induction v using SSet.HomotopyCategory.rec with
  | mk v =>
    refine ⟨v, ⟨?_⟩⟩
    apply hFF.ordinary.some.preimageIso
    change SSet.HomotopyCategory.mk (family.app (op ⦋0⦌) (rTopToLTopOp.app (op ⦋0⦌) v)) ≅ SSet.HomotopyCategory.mk F.val
    refine Iso.trans ?_ eF
    exact mapPairIso rTopToLTopOp family v y ev

end HigherToposTheory.LTopRepresentableSheaves

end

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories

open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution
noncomputable section

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

theorem toSheaves_corepresentedBy :
    IsCorepresentedBy ((functionSpaceVertexEquiv _ _).symm
      (toSheaves.app (op ⦋0⦌) (rTopVertexOf hX)).val) (lTopVertexOf hX) := by
  have h := family_value (rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf hX))
  have hv : opObjEquiv (rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf hX)) =
      lTopVertexOf hX := by
    exact rTopOpToLTop_vertex (opObjEquiv.symm (rTopVertexOf hX))
  rw [hv] at h
  exact h

/-- The actual pushforward edge of the geometric morphism, with fixed endpoints. -/
def projectionEdge {Y : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} Y X) :
    (rTop.{u} : SSet.{u + 2}).Edge (rTopVertexOf π.sourceTopos)
      (rTopVertexOf π.targetTopos) := by
  let C : SmallQuasicategory.{u + 1} := ⟨Y, π.sourceTopos.quasicategory⟩
  let D : SmallQuasicategory.{u + 1} := ⟨X, π.targetTopos.quasicategory⟩
  have he : (SSet.yonedaEquiv π.rTopEdge).val =
      SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) π.pushforward) := by
    rw [← π.rTopEdge_comp_ι, SSet.yonedaEquiv_comp]
    rfl
  refine ⟨SSet.yonedaEquiv π.rTopEdge, ?_, ?_⟩
  · apply Subtype.ext
    change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv π.rTopEdge).val =
      catInfinity.vertexEquiv.symm C
    rw [he, ← stdSimplex.yonedaEquiv_δ_comp]
    exact catInfinity.vertexEquiv.eq_symm_apply.mpr
      ((catInfinity.edgeEquiv C D).symm π.pushforward).property.1
  · apply Subtype.ext
    change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv π.rTopEdge).val =
      catInfinity.vertexEquiv.symm D
    rw [he, ← stdSimplex.yonedaEquiv_δ_comp]
    exact catInfinity.vertexEquiv.eq_symm_apply.mpr
      ((catInfinity.edgeEquiv C D).symm π.pushforward).property.2

variable (U : X _⦋0⦌)

/-- The geometric morphism of the literal overcategory in the square on p. 630. -/
def sliceProjection : GeometricMorphism.{u, u + 1}
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X :=
  (hX.exists_isEtale_slice U).choose

theorem sliceProjection_spec :
    IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (sliceProjection hX U).inverseImage ∧
    (projectionEdge (sliceProjection hX U)).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨hadj, het⟩ := (hX.exists_isEtale_slice U).choose_spec
  exact ⟨hadj, (sliceProjection hX U).rTopEdge_mem_rTopEt_iff.mpr het⟩

end
end HigherToposTheory.EtaleGroupoidResolution

end
