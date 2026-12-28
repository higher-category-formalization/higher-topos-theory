module

public import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedHypersheaves
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.RightFibrationLocalizations

/-! The change-of-site comparison needed to identify the derived equivalence with native restriction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.HypercompletePresentation
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- The precise change-of-site square on the original local model and chosen injective
comparisons. Both maps land in native affine presheaves. -/
def NativeAffineRanComparison : Prop :=
  AreHomotopic
    (affineRanLocalNerve X ≫ (hullModels X).F ≫ hypersheavesToPresheaves (topology X) ≫
      restrictAffineSpaces X)
    ((affineModels X).F ≫ hypersheavesToPresheaves (smallAffineTopology X))

set_option backward.isDefEq.respectTransparency false in
private theorem affineHypersheaf_image_of_iso (y : (affineHypersheaves X) _⦋0⦌)
    (z : (presheaves (nerve (AffineSite X))) _⦋0⦌)
    (e : HomotopyCategory.mk ((hypersheavesToPresheaves (smallAffineTopology X)).app (op ⦋0⦌) y) ≅
      HomotopyCategory.mk z) :
    ∃ z' : (affineHypersheaves X) _⦋0⦌,
      (hypersheavesToPresheaves (smallAffineTopology X)).app (op ⦋0⦌) z' = z := by
  let J := nerveTopology (smallAffineTopology X)
  let S := SiteSheaves.sheavesOnSite J
  let : S.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let w : S.toSSet _⦋0⦌ := ⟨z, (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_of_iso J e).1 y.val.property⟩
  have ew : HomotopyCategory.mk (S.ι.app (op ⦋0⦌) y.val) ≅
      HomotopyCategory.mk (S.ι.app (op ⦋0⦌) w) := e
  obtain ⟨i⟩ := nonempty_iso_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) ew
  exact ⟨⟨w, (mem_hypercompletion_vertex_iff w).2
    (isLocal_of_iso i ((mem_hypercompletion_vertex_iff y.val).1 y.property))⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A change-of-site comparison on the actual model nerve identifies the derived left adjoint
with the literal native hypersheaf restriction, on every simplex. -/
theorem exists_literalAffineHypersheafEquivalence (h : NativeAffineRanComparison X) :
    ∃ r : hullHypersheaves X ⟶ affineHypersheaves X,
      categoricalEquivalences r ∧
      r ≫ hypersheavesToPresheaves (smallAffineTopology X) =
        hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X ∧
      AreHomotopic ((affineRanLocalNerve X ≫ (hullModels X).F) ≫ r) (affineModels X).F := by
  let I := hypersheavesToPresheaves (smallAffineTopology X)
  let R := hypersheavesToPresheaves (topology X) ≫ restrictAffineSpaces X
  let E := affineRanLocalNerve X ≫ (hullModels X).F
  let : (bifibrantNerve (affineModels X).M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory _ _ (affineModels X).hMcof (affineModels X).hMw
  let : (Sheaves (topology X)).Quasicategory := fullSubcategory_quasicategory _
  let : (Sheaves (smallAffineTopology X)).Quasicategory := fullSubcategory_quasicategory _
  let : (hullHypersheaves X).Quasicategory := fullSubcategory_quasicategory _
  let : (affineHypersheaves X).Quasicategory := fullSubcategory_quasicategory _
  have hE : categoricalEquivalences E :=
    categoricalEquivalences.comp_mem _ _ (affineRanLocalNerve_categoricalEquivalence X)
      (hullModels X).heF
  obtain ⟨g, _, hg⟩ := (categoricalEquivalences_iff_exists_inverse E).1 hE
  have eh : AreHomotopic (g ≫ E) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  obtain ⟨r, hr, hm⟩ := exists_derivedAffineHypersheafRestriction X
  have he : AreHomotopic (E ≫ (r ≫ I)) (E ≫ R) := by
    simpa only [Category.assoc, E, R, I] using (hm.comp_right I).trans h.symm
  have hrR : AreHomotopic (r ≫ I) R := by
    have h₁ := eh.comp_right (r ≫ I)
    have h₂ := he.comp_left g
    have h₃ := eh.comp_right R
    simpa only [Category.assoc, Category.id_comp] using h₁.symm.trans (h₂.trans h₃)
  have hV := (existsUnique_restrictAffineHypersheaves_iff X).2 (fun x ↦ by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hrR
    obtain ⟨e⟩ := hrR
    have ex := (mapHomotopyCategory (evalAtVertex x _)).mapIso e
    change HomotopyCategory.mk ((evalAtVertex x _).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ (r ≫ I))) ≅
      HomotopyCategory.mk ((evalAtVertex x _).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ R)) at ex
    rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at ex
    exact affineHypersheaf_image_of_iso X (r.app (op ⦋0⦌) x) _ ex)
  obtain ⟨r', hr', -⟩ := hV
  have hi : SimplicialMap.IsFullyFaithful I :=
    (isFullyFaithful_fullSubcategory_ι _).comp (isFullyFaithful_fullSubcategory_ι _)
  have hrr' : AreHomotopic r r' :=
    AreHomotopic.of_comp_isFullyFaithful hi (hr'.symm ▸ hrR)
  exact ⟨r', categoricalEquivalences_of_areHomotopic hrr' hr, hr',
    (hrr'.symm.comp_left E).trans hm⟩

set_option backward.isDefEq.respectTransparency false in
/-- On each original affine index simplex, native restriction is literal precomposition
of the space-valued diagram. -/
theorem restrictAffineSpaces_vertexEquiv (F : (presheaves (nerve (Site X))) _⦋0⦌) :
    presheaves.vertexEquiv (nerve (AffineSite X)) ((restrictAffineSpaces X).app (op ⦋0⦌) F) =
      presheaves.oppositeLift (nerveMap (smallAffineInclusion X)) ≫
        presheaves.vertexEquiv (nerve (Site X)) F := by
  let j := presheaves.oppositeLift (nerveMap (smallAffineInclusion X))
  change (SSet.functionSpaceVertexEquiv _ _).symm
    (((MonoidalClosed.pre j).app spaces.{u}).app (op ⦋0⦌) F) =
    j ≫ (SSet.functionSpaceVertexEquiv _ _).symm F
  apply (SSet.functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply, ← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]

end HigherToposTheory.SmallEtaleLimitSite
