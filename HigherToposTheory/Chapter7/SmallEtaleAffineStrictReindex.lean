module

public import HigherToposTheory.Chapter7.SmallEtaleAffineRanCounit
public import HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRestriction

/-! Strictification of the original simplicial presheaves commutes with affine reindexing. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial SimplicialSelfEnrichment
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- The original affine inclusion on the contravariant discretely enriched indices. -/
abbrev affinePresheafIndexMap : presheafIndex (AffineSite X) ⟶ presheafIndex (Site X) :=
  discreteSimplicialMap (smallAffineInclusion X).op.toCatHom

set_option backward.isDefEq.respectTransparency false in
/-- The strict diagram underlying an ordinary affine restriction is the original
strict diagram restricted along the actual affine index map. -/
theorem presheafObj_affine_restrict (P : (Site X)ᵒᵖ ⥤ SSet.{u}) :
    presheafObj (AffineSite X) ((restrictAffinePresheaves X).obj P) =
      (affinePresheafIndexMap X).comp SSet.{u} (presheafObj (Site X) P) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun c d ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem presheafToStrict_projection {C : Type u} [SmallCategory C]
    (P Q : Cᵒᵖ ⥤ SSet.{u}) (c : presheafIndex C) :
    (presheafToStrict C).map P Q ≫ diagramEnrichedHomProjection
      (presheafObj C P) (presheafObj C Q) c = toHomMap C P Q ≫ homApp _ _ c := by
  let F := (presheafToStrict C).obj P
  let G := (presheafToStrict C).obj Q
  change (presheafToStrict C).map P Q ≫ diagramEnrichedHomProjection
    F.toEnrichedFunctor G.toEnrichedFunctor c = _
  rw [← diagramHomIso_hom_app F G c]
  change (toHomMap C P Q ≫ (diagramHomIso F G).inv) ≫
    (diagramHomIso F G).hom ≫ homApp _ _ c = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Strictifying after literal restriction keeps each original affine component
of every mapping simplex. -/
theorem presheafToStrict_affine_restrict_projection (P Q : (Site X)ᵒᵖ ⥤ SSet.{u})
    (c : presheafIndex (AffineSite X)) :
    (restrictAffineEnriched X).map P Q ≫
      (presheafToStrict (AffineSite X)).map ((restrictAffinePresheaves X).obj P)
        ((restrictAffinePresheaves X).obj Q) ≫
      diagramEnrichedHomProjection (presheafObj _ ((restrictAffinePresheaves X).obj P))
        (presheafObj _ ((restrictAffinePresheaves X).obj Q)) c =
    (presheafToStrict (Site X)).map P Q ≫
      diagramEnrichedHomProjection (presheafObj _ P) (presheafObj _ Q)
        ((affinePresheafIndexMap X).obj c) := by
  rw [presheafToStrict_projection, presheafToStrict_projection]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The enriched strictification square for the original affine restriction. -/
theorem presheafToStrict_affine_restrict :
    (restrictAffineEnriched X).comp SSet.{u} (presheafToStrict (AffineSite X)) =
      (presheafToStrict (Site X)).comp SSet.{u}
        (EnrichedModel.DiagramCurrying.enrichedRestriction SSet.{u} (affinePresheafIndexMap X)) := by
  let L := (restrictAffineEnriched X).comp SSet.{u} (presheafToStrict (AffineSite X))
  let R := (presheafToStrict (Site X)).comp SSet.{u}
    (EnrichedModel.DiagramCurrying.enrichedRestriction SSet.{u} (affinePresheafIndexMap X))
  have ho (P) : L.obj P = R.obj P := congrArg EnrichedFunctorCategory.of (presheafObj_affine_restrict X P)
  refine EnrichedFunctor.ext _ ho fun P Q ↦ ?_
  apply EnrichedModel.DiagramCurrying.ext_projection
  intro c
  rw [Category.assoc, EnrichedModel.DiagramCurrying.eqToHom_projection (ho P) (ho Q)]
  simp only [eqToHom_refl, Category.comp_id]
  let F := (presheafToStrict (Site X)).obj P
  let G := (presheafToStrict (Site X)).obj Q
  let j := affinePresheafIndexMap X
  let J := EnrichedModel.DiagramCurrying.enrichedRestriction SSet.{u} j
  change ((restrictAffineEnriched X).map P Q ≫ (presheafToStrict (AffineSite X)).map
      ((restrictAffinePresheaves X).obj P) ((restrictAffinePresheaves X).obj Q)) ≫
    diagramEnrichedHomProjection (presheafObj _ ((restrictAffinePresheaves X).obj P))
      (presheafObj _ ((restrictAffinePresheaves X).obj Q)) c =
    ((presheafToStrict (Site X)).map P Q ≫ J.map F G) ≫
      diagramEnrichedHomProjection (J.obj F).toEnrichedFunctor (J.obj G).toEnrichedFunctor c
  rw [Category.assoc, Category.assoc, EnrichedModel.DiagramCurrying.enrichedRestriction_map_projection]
  exact presheafToStrict_affine_restrict_projection X P Q c

end HigherToposTheory.SmallEtaleLimitSite
