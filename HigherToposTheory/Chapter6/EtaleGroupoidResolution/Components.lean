module

import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.GeometricMorphismAccessibility
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter5.AccessibleLocalization
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import HigherToposTheory.Chapter6.RealizationSmallFibers
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.WallFinitenessConverse
import HigherToposTheory.Chapter6.EssentiallySmallRealizationFibers
import all HigherToposTheory.Chapter6.LTopEdges
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.RepresentableToposSheaves
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-! HTT 6.3.5.15, pp. 634–635. Evaluate the restricted Yoneda image at a slice.
Proposition 6.3.1.13 gives local smallness of the inverse image functors,
so each connected component of their core is essentially small. -/

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
namespace HigherToposTheory
open AccessibleLocalization
universe u
noncomputable section
variable {C : SSet.{u+1}} [C.Quasicategory]
abbrev K (C : SSet.{u+1}) [C.Quasicategory] : KanCat.{u+1} :=
  ⟨equivalenceCore C, kanComplex_equivalenceCore C⟩
def classP (k : π₀ (K C).obj) : ObjectProperty C.HomotopyCategory :=
  fun z ↦ π₀.mk (equivalenceCoreVertex (HomotopyCategory.objEquiv z)) = k

def componentIso (k : π₀ (K C).obj) :
    (kanComponent (K C) k).obj ≅ (equivalenceCore (fullSubcategory C (classP k) : SSet.{u+1}) : SSet.{u+1}) where
  hom :=
    { app := fun d ↦ ↾fun x ↦ ⟨⟨x.val.val, by
        rw [mem_fullSubcategory_obj]
        intro i
        exact (mem_componentSubcomplex_iff (· = k) x.val i).1 x.property⟩,
        mem_equivalenceCore_fullSubcategory_of_ambient (classP k) _ x.val.property⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun d ↦ ↾fun x ↦ ⟨⟨x.val.val,
        mem_equivalenceCore_ambient_of_fullSubcategory (classP k) x.val x.property⟩, by
        let i := SimplexCategory.const ⦋0⦌ d.unop 0
        apply (mem_componentSubcomplex_iff (· = k) _ i).2
        exact (mem_fullSubcategory_obj (classP k) _).1 x.val.property i⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem core_component_small (hC : IsLocallySmallQuasicategory.{u,u+1} C)
    (k : π₀ (K C).obj) :
    IsEssentiallySmallSpace.{u} (kanComponent (K C) k).obj := by
  let P := classP k
  let : (fullSubcategory C P : SSet.{u+1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨x,hx⟩ := π₀.mk_surjective k
  let a : (fullSubcategory C P : SSet.{u+1}) _⦋0⦌ :=
    ⟨x.val, (mem_fullSubcategory_obj_zero P _).2 hx⟩
  apply essentiallySmallSpace_iso (componentIso k).symm
  apply IsEssentiallySmallQuasicategory.essentiallySmall_equivalenceCore
  apply essentiallySmall_of_smallRepresentativeVertices (locallySmall_fullSubcategory hC P) (fun _ : Unit ↦ a)
  intro y
  have hy := (mem_fullSubcategory_obj_zero P _).1 y.property
  have he : π₀.mk (equivalenceCoreVertex x.val) = π₀.mk (equivalenceCoreVertex y.val) :=
    hx.trans (Eq.symm hy)
  obtain ⟨e⟩ := (nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore _ _).2 he
  exact ⟨(), ⟨(isFullyFaithful_fullSubcategory_ι P).ordinary.some.preimageIso e⟩⟩

end
end HigherToposTheory

namespace HigherToposTheory

universe u

theorem locallySmall_inverseImageFunctors {X Z : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hZ : IsInfinityTopos.{u, u + 1} Z) :
    IsLocallySmallQuasicategory.{u, u + 1} (inverseImageFunctors X Z : SSet.{u + 1}) := by
  rw [← funInverseImages_eq_inverseImageFunctors hZ hX]
  have := IsInfinityTopos.quasicategory_funInverseImages X hZ
  exact (hZ.isIndAccessible_funInverseImages hX).isAccessibleQuasicategory.1

end HigherToposTheory

namespace HigherToposTheory
theorem inverseImageCore_component_small {X Z : SSet.{u+1}}
    (hX : IsInfinityTopos.{u,u+1} X) (hZ : IsInfinityTopos.{u,u+1} Z)
    (hK : (inverseImageCore X Z).KanComplex) (k : π₀ (inverseImageCore X Z)) :
    IsEssentiallySmallSpace.{u} (kanComponent ⟨inverseImageCore X Z,hK⟩ k).obj := by
  have : (inverseImageFunctors X Z : SSet.{u+1}).Quasicategory := by
    rw [← funInverseImages_eq_inverseImageFunctors hZ hX]
    exact IsInfinityTopos.quasicategory_funInverseImages X hZ
  exact core_component_small (locallySmall_inverseImageFunctors hX hZ) k
end HigherToposTheory

end

section
open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

set_option backward.isDefEq.respectTransparency false in
/-- Transport the component bound in HTT 6.3.5.15 along the identification of spaces. -/
theorem essentiallySmallComponents_of_iso {a b : spaces.{u + 1} _⦋0⦌}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b)
    (ha : ∀ c, IsEssentiallySmallSpace.{u} (kanComponent (spaces.vertexEquiv a) c).obj)
    (d : π₀ (spaces.vertexEquiv b).obj) :
    IsEssentiallySmallSpace.{u} (kanComponent (spaces.vertexEquiv b) d).obj := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective b
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
  let f : X ⟶ Y := spacesHom e
  have hi : IsIso (homMk (spacesEdgeOfHom f)) := by
    change IsIso (homMk (spacesEdgeOfHom (spacesHom e)))
    rw [spacesEdgeOfHom_spacesHom, he]
    exact i.isIso_hom
  let := X.property
  let := Y.property
  have hf : HasSimplicialHomotopyInverse f.hom := by
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact hi
  obtain ⟨c, g, hg⟩ := exists_component_weakEquivalence_of_weakEquivalence f.hom
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hf) d
  obtain ⟨K, hK, hKan, p, hp⟩ := ha c
  exact ⟨K, hK, hKan, p ≫ g, simplicialGeometricWeakEquivalences.comp_mem _ _ hp hg⟩

end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.FamilySections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Every vertex `s` of `LTop.{u}` is of the form `lTopVertex (LTopStrict.of i.isTopos)`
for some `i : ToposObj.{u}`. -/
theorem exists_toposObj_eq_lTopVertex (s : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ i : ToposObj.{u}, s = lTopVertex (LTopStrict.of i.isTopos) := by
  let X : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv s.1
  have hX : IsInfinityTopos.{u, u + 1} X.1 := (mem_LTop_vertex_iff s.1).1 s.2
  refine ⟨⟨X.1, hX⟩, ?_⟩
  apply Subtype.ext
  apply catInfinity.vertexEquiv.injective
  exact (vertexEquiv_lTopVertex (LTopStrict.of hX)).symm

end
end HigherToposTheory.FamilySections

end

section
open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.RepresentableToposSheaves
open scoped Simplicial
universe u
namespace HigherToposTheory.LTopRepresentableSheaves
set_option backward.isDefEq.respectTransparency false
private theorem evaluate {D C : SSet.{u}} (v : ((ihom D).obj C) _⦋0⦌) (d : D _⦋0⦌) :
    ((functorSimplicialSetVertexEquiv D C) v).app (op ⦋0⦌) d =
      (evalAtVertex d C).app (op ⦋0⦌) v := by
  rw [← evalAtVertex_app_functionSpaceVertexEquiv,
    ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.symm_apply_apply]

end HigherToposTheory.LTopRepresentableSheaves

end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.LargeUniverseToposSheaves
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
set_option backward.isDefEq.respectTransparency false
private theorem nativeValue (A B : LTopStrict.{u}) :
    let _ := B.val.2
    let h := kanComplex_inverseImageCore A.val.1 B.val.1
    Nonempty (SSet.HomotopyCategory.mk
      ((evalAtVertex (lTopVertex B) spaces.{u+1}).app (op ⦋0⦌)
       (lTopYonedaAmbient.app (op ⦋0⦌) (opObjEquiv.symm (lTopVertex A)))) ≅
      SSet.HomotopyCategory.mk (spaces.ofKan ⟨inverseImageCore A.val.1 B.val.1,h⟩)) := by
  let : A.val.1.Quasicategory := A.val.2
  let : B.val.1.Quasicategory := B.val.2
  let h := RepresentableToposSheaves.isInverseImageFunctor_id A.val.1
  have hv := areHomotopic_lTopRepresentableEdge_eval (X := A) (Y := A) h B
  have z := nonempty_iso_app_of_areHomotopic hv (stdSimplex.obj₀Equiv.symm 0)
  have hzero {C : SSet.{u+2}} (k : Δ[1] ⟶ C) :
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = C.δ 1 (yonedaEquiv k) :=
    (EtaleSliceFunctor.edgeVertex_zero_eq k).trans (stdSimplex.yonedaEquiv_δ_comp k 1)
  rw [hzero, hzero, Equiv.apply_symm_apply, (spacesEdgeOfHom _).src_eq,
    ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, lTopRepresentableEdge_eq,
    ← Category.assoc,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,← Category.assoc,SSet.yonedaEquiv_comp,EtaleSliceFunctor.opEdgeMap_δ_one,EtaleSliceFunctor.edgeVertex_one_eq,
    stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply,(lTopEdge _).tgt_eq] at z
  rw [← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,← Category.assoc,lTopYoneda_ι] at z
  exact z
end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.LargeUniverseToposSheaves
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
set_option backward.isDefEq.respectTransparency false
open LTopRepresentableSheaves
private theorem nativeComponents (X : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u,u+1} Z) (c : Z _⦋0⦌) (k) :
    IsEssentiallySmallSpace.{u}
      (kanComponent (presheaves.kanValue
        ((lTopSheafRestriction.{u} hZ ≫ (largeSheaves.{u} Z).ι).app (op ⦋0⦌)
          ((rTopToLTopOp ≫ lTopYoneda).app (op ⦋0⦌) X)) c) k).obj := by
  let d := printedYonedaEvaluationVertex c
  let x := rTopToLTopOp.app (op ⦋0⦌) X
  let y := (etaleSliceFunctor hZ).app (op ⦋0⦌) d
  let v := lTopYonedaAmbient.app (op ⦋0⦌) x
  have hv : spaces.ofKan (presheaves.kanValue
          ((lTopSheafRestriction.{u} hZ ≫ (largeSheaves.{u} Z).ι).app (op ⦋0⦌)
            ((rTopToLTopOp ≫ lTopYoneda).app (op ⦋0⦌) X)) c) =
      (evalAtVertex y spaces.{u+1}).app (op ⦋0⦌) v := by
    rw [lTopSheafRestriction_ι]
    unfold presheaves.kanValue
    rw [spaces.ofKan_vertexEquiv]
    change ((functorSimplicialSetVertexEquiv _ _)
      (((pre (etaleSliceFunctor hZ)).app spaces.{u+1}).app (op ⦋0⦌) v)).app (op ⦋0⦌) d = _
    rw [evaluate]
    change (((pre (etaleSliceFunctor hZ)).app spaces.{u+1} ≫
      evalAtVertex d spaces.{u+1}).app (op ⦋0⦌) v) = _
    rw [← evalAtVertex_pre_eq]
  obtain ⟨a,ha⟩ := FamilySections.exists_toposObj_eq_lTopVertex (opObjEquiv x)
  obtain ⟨b,hb⟩ := FamilySections.exists_toposObj_eq_lTopVertex y
  have hx : x = opObjEquiv.symm (lTopVertex (LTopStrict.of a.isTopos)) :=
    opObjEquiv.eq_symm_apply.mpr ha
  unfold v at hv
  rw [hx,hb] at hv
  obtain ⟨i⟩ := nativeValue (LTopStrict.of a.isTopos) (LTopStrict.of b.isTopos)
  rw [← hv] at i
  have ht := essentiallySmallComponents_of_iso i.symm
  simp only [spaces.vertexEquiv_ofKan] at ht
  exact ht (inverseImageCore_component_small a.isTopos b.isTopos _) k
end HigherToposTheory.EtaleGroupoidResolution

end
