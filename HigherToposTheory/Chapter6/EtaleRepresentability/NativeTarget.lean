module

import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import HigherToposTheory.Chapter6.SmallSheavesOnTopos
import HigherToposTheory.Chapter6.LargeUniverseToposSheaves
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

section
open CategoryTheory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
universe u

namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
private noncomputable abbrev nativeEmbedding :=
  rTopToLTopOp.{u} ≫ lTopYoneda.{u}

end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet MonoidalClosed LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial
namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
open HigherToposTheory.LargeUniverseToposSheaves
universe u
set_option backward.isDefEq.respectTransparency false

private theorem nativeFF :
    SimplicialMap.IsFullyFaithful (rTopToLTopOp.{u} ≫ lTopYoneda.{u}) := by
  let L : SSet.{u + 2} := LTop.{u}
  let U := SSet.uliftFunctor.{u+3,u+2}
  let : L.Quasicategory := quasicategory_LTop
  let : L.op.Quasicategory := quasicategory_op
  let : L.op.op.Quasicategory := quasicategory_op
  let : ((ihom L).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom L.op.op).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves L.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U.obj ((ihom L.op.op).obj spaces.{u+1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj L.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let j := locallySmallYonedaEmbedding L.op isEssentiallySmallSpace_rightMappingSpace_LTop_op
  let eL : L ≅ L.op.op := (SSet.opFunctorCompOpFunctorIso.app L).symm
  have : IsIso ((pre eL.hom).app spaces.{u + 1}) := (preIso eL).isIso_hom
  have hj : IsLocallySmallYonedaEmbedding L.op j :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L.op
      isEssentiallySmallSpace_rightMappingSpace_LTop_op
  have hj' : SimplicialMap.IsFullyFaithful j := by
    apply (isFullyFaithful_ulift_iff j).1
    exact RTopPullbacks.isFullyFaithful_of_comp_isFullyFaithful
      (isFullyFaithful_presheavesValueLift L.op)
      (isFullyFaithful_of_areHomotopic hj.symm (printedYonedaEmbedding_isFullyFaithful L.op))
  apply (CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences
    isCategoricalEquivalence_rTopToLTopOp.{u}.categoricalEquivalences).comp
  apply CompactlyGeneratedLocalization.isFullyFaithful_of_comp_right (g := lTopSheaves.{u}.ι)
  · unfold lTopSheaves sheavesOnLTop
    apply isFullyFaithful_fullSubcategory_ι
  rw [lTopYoneda_ι]
  exact hj'.comp (CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso ((pre eL.hom).app spaces.{u + 1})))

end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

variable {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}

/-- Use the actual represented target, in the orientation of the map g in
the book. The vertex of RTop is recovered without a universe change. -/
private theorem chooseTarget
    (h : vertexImage25 toSheaves
      (mk₀ (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    ∃ (X : SSet.{u+1}) (hX : IsInfinityTopos.{u,u+1} X) (g : Edge (rep hX) (edgeTgt α)),
      IsIso (homMk g) := by
  have ht : edgeTgt α = α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    unfold edgeTgt
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [← ht] at h
  obtain ⟨r, ⟨i⟩⟩ := h
  let X := (catInfinity.vertexEquiv r.val).1
  have hX : IsInfinityTopos.{u,u+1} X := (mem_rTop_vertex_iff r.val).1 r.property
  have hr : rTopVertexOf hX = r := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    change catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory⟩) = _
    rw [Equiv.apply_symm_apply]
  rw [← hr] at i
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom i.hom
  exact ⟨X, hX, g, hg.symm ▸ i.isIso_hom⟩

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.EtaleRepresentabilityTransport
open scoped Simplicial

universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

/-- Undo the double-opposite reindexing inside the same comparison functor
used for the corepresentable family. -/
private theorem nativeJrep (y : L.{u}.op _⦋0⦌) :
    Nonempty (K.obj (mk₀ (lTopYonedaAmbient.app (op ⦋0⦌) y)) ≅
      mk₀ (printedYonedaVertex y)) := by
  let : L.{u}.op.Quasicategory := quasicategory_op
  let : (printedPresheaves L.{u}.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let j := locallySmallYonedaEmbedding L.op isEssentiallySmallSpace_rightMappingSpace_LTop_op
  have hj : IsLocallySmallYonedaEmbedding L.op j :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L.op
      isEssentiallySmallSpace_rightMappingSpace_LTop_op
  have cancel : (pre D.{u}.inv).app spaces.{u+1} ≫ preD = 𝟙 _ := by
    unfold preD
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
    rfl
  change Nonempty (mk₀ ((presheavesValueLift L.op).app (op ⦋0⦌)
    (ULift.up (((pre D.inv).app spaces.{u+1} ≫ preD).app (op ⦋0⦌)
      (j.app (op ⦋0⦌) y)))) ≅ _)
  rw [cancel]
  exact hj.nonempty_iso_app (ULift.up y)


/-- Both sheaves represent the same vertex. Reflect the comparison first
through the universe lift and then through the full sheaf inclusion. -/
private theorem nativeObjectIso (r : (rTop.{u} : SSet.{u+2}) _⦋0⦌) :
    Nonempty (mk₀ (toSheaves.app (op ⦋0⦌) r) ≅
      mk₀ (nativeEmbedding.app (op ⦋0⦌) r)) := by
  let : A.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (up.obj A.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (printedPresheaves L.{u}.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ff : K.{u}.FullyFaithful :=
    (homotopyCategoryULiftEquivalence.{u+3} A).fullyFaithfulInverse.comp Jff.ordinary.some
  have inc : SimplicialMap.IsFullyFaithful lTopSheaves.{u}.ι := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
    apply isFullyFaithful_fullSubcategory_ι
  let y := rTopToLTopOp.app (op ⦋0⦌) r
  have h := Jrep (opObjEquiv y) (LTopRepresentableSheaves.family.app (op ⦋0⦌) y) (family_value y)
  rw [Equiv.symm_apply_apply] at h
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := nativeJrep y
  refine ⟨inc.ordinary.some.preimageIso ?_⟩
  change mk₀ (LTopRepresentableSheaves.family.app (op ⦋0⦌) y) ≅ mk₀ (lTopYonedaAmbient.app (op ⦋0⦌) y)
  exact ff.preimageIso (i ≪≫ j.symm)

/-- HTT 6.3.5.25, p. 630. Retain the given representing topos and the
original target of the sheaf arrow. -/
private theorem essImage_toSheaves_of_native
    {G : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
    (h : vertexImage25 nativeEmbedding (mk₀ G)) :
    vertexImage25 toSheaves (mk₀ G) := by
  obtain ⟨r, ⟨i⟩⟩ := h
  obtain ⟨j⟩ := nativeObjectIso r
  exact ⟨r, ⟨j ≪≫ i⟩⟩

private theorem chooseNativeTarget
    {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}
    (h : vertexImage25 nativeEmbedding
      (mk₀ (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    ∃ (X : SSet.{u+1}) (hX : IsInfinityTopos.{u,u+1} X) (g : Edge (rep hX) (edgeTgt α)),
      IsIso (SSet.HomotopyCategory.homMk g) :=
  chooseTarget (α := α) (essImage_toSheaves_of_native h)

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
