module

public import HigherToposTheory.Chapter7.SmallEtaleAffineModelReindex
import all HigherToposTheory.Chapter5.SimplicialQuillenUniverseTransport
import HigherToposTheory.Chapter3.EnrichedTransformationHomotopy

/-! Coherent nerve transport of the original affine right Kan counit. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.SplitUniverseQuillen
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

abbrev AffineLocalModel := BifibrantSubcategory (affineModels X).M

set_option backward.isDefEq.respectTransparency false in
/-- The original right Kan counit is an isomorphism of affine local model objects. -/
def restrictRanLocalCounitIso (P : AffineLocalModel X) :
    ForgetEnrichment.of SSet.{u} ((restrictRanLocalEnriched X).obj P) ≅
      ForgetEnrichment.of SSet.{u} P where
  hom := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (affineRanCounitIso X P.val).hom)
  inv := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (affineRanCounitIso X P.val).inv)
  hom_inv_id := by
    rw [← ForgetEnrichment.homOf_comp]
    let R := (restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj P.val)
    let c := affineRanCounitIso X P.val
    change ForgetEnrichment.homOf SSet.{u} ((λ_ (𝟙_ SSet.{u})).inv ≫
        (eHomEquiv SSet.{u} c.hom ⊗ₘ eHomEquiv SSet.{u} c.inv) ≫ eComp SSet.{u} R P.val R) = _
    rw [← eHomEquiv_comp, Iso.hom_inv_id, eHomEquiv_id]
    exact ForgetEnrichment.homOf_eId _ _
  inv_hom_id := by
    rw [← ForgetEnrichment.homOf_comp]
    let R := (restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj P.val)
    let c := affineRanCounitIso X P.val
    change ForgetEnrichment.homOf SSet.{u} ((λ_ (𝟙_ SSet.{u})).inv ≫
        (eHomEquiv SSet.{u} c.inv ⊗ₘ eHomEquiv SSet.{u} c.hom) ≫ eComp SSet.{u} P.val R P.val) = _
    rw [← eHomEquiv_comp, Iso.inv_hom_id, eHomEquiv_id]
    exact ForgetEnrichment.homOf_eId _ _


set_option backward.isDefEq.respectTransparency false in
/-- The counit intertwines all simplices of the affine local model mapping complexes. -/
theorem restrictRanLocalCounit_naturality (P Q : AffineLocalModel X) :
    (restrictRanLocalEnriched X).map P Q ≫
      eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} ((restrictRanLocalEnriched X).obj P))
        (restrictRanLocalCounitIso X Q).hom =
    eHomWhiskerRight SSet.{u} (restrictRanLocalCounitIso X P).hom (ForgetEnrichment.of SSet.{u} Q) := by
  rw [restrictRanLocalEnriched_map]
  let cP := affineRanCounitIso X P.val
  let cQ := affineRanCounitIso X Q.val
  change (eHomWhiskerRight SSet.{u} cP.hom Q.val ≫ eHomWhiskerLeft SSet.{u} _ cQ.inv) ≫
    eHomWhiskerLeft SSet.{u} _ cQ.hom = eHomWhiskerRight SSet.{u} cP.hom Q.val
  rw [Category.assoc, ← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id, Category.comp_id]

abbrev LiftedAffineModel : SmallSimplicialCategory.{u + 1} := lifted.{u, u + 1} (AffineLocalModel X)

private abbrev liftedRestrictRan : LiftedAffineModel X ⟶ LiftedAffineModel X :=
  liftFunctor.{u, u + 1} (AffineLocalModel X) (restrictRanLocalEnriched X)

private def liftedRestrictRanCounitIso (P : LiftedAffineModel X) :
    ForgetEnrichment.of SSet.{u + 1} ((liftedRestrictRan X).obj P) ≅
      ForgetEnrichment.of SSet.{u + 1} P :=
  (ordinaryEquiv.{u, u + 1} (AffineLocalModel X)).functor.mapIso (restrictRanLocalCounitIso X P)

set_option backward.isDefEq.respectTransparency false in
private def liftedRestrictRanCounit : GradedNatTrans (𝟙_ (Center SSet.{u + 1}))
    (liftedRestrictRan X)
    ((EnrichedFunctor.id SSet.{u + 1} (LiftedAffineModel X)).comp SSet.{u + 1}
      (EnrichedFunctor.id SSet.{u + 1} (LiftedAffineModel X))) where
  app P := ForgetEnrichment.homTo SSet.{u + 1} (liftedRestrictRanCounitIso X P).hom
  naturality P Q := by
    apply (pointNaturality _ _ _ P Q).2
    simp only [ForgetEnrichment.homOf_homTo, EnrichedFunctor.comp_map, EnrichedFunctor.id_map,
      Category.id_comp]
    change (SSet.uliftFunctor.{u + 1, u}).map ((restrictRanLocalEnriched X).map P Q) ≫
      eHomWhiskerLeft SSet.{u + 1} _
        ((ordinaryEquiv.{u, u + 1} (AffineLocalModel X)).functor.map (restrictRanLocalCounitIso X Q).hom) =
      eHomWhiskerRight SSet.{u + 1}
        ((ordinaryEquiv.{u, u + 1} (AffineLocalModel X)).functor.map (restrictRanLocalCounitIso X P).hom) _
    have hl := whiskerLeft_map.{u, u + 1} (AffineLocalModel X)
      (ForgetEnrichment.of SSet.{u} ((restrictRanLocalEnriched X).obj P)) (restrictRanLocalCounitIso X Q).hom
    have hr := whiskerRight_map.{u, u + 1} (AffineLocalModel X) (restrictRanLocalCounitIso X P).hom
      (ForgetEnrichment.of SSet.{u} Q)
    refine (congrArg (_ ≫ ·) hl).trans ?_
    exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg (SSet.uliftFunctor.{u + 1, u}).map (restrictRanLocalCounit_naturality X P Q)).trans hr.symm)


set_option backward.isDefEq.respectTransparency false in
private theorem isoComponent_invertible {D : SmallSimplicialCategory.{u}} {a b : D}
    (e : ForgetEnrichment.of SSet.{u} a ≅ ForgetEnrichment.of SSet.{u} b) :
    IsHomotopyInvertible (x := a) (y := b)
      ((ForgetEnrichment.homTo SSet.{u} e.hom).app (op ⦋0⦌) PUnit.unit) := by
  refine ⟨(ForgetEnrichment.homTo SSet.{u} e.inv).app (op ⦋0⦌) PUnit.unit, ?_, ?_⟩
  · have h := congrArg (fun f ↦ (ForgetEnrichment.homTo SSet.{u} f).app (op ⦋0⦌) PUnit.unit)
      e.hom_inv_id
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id] at h
    exact ⟨(Edge.id _).ofEq h.symm rfl⟩
  · have h := congrArg (fun f ↦ (ForgetEnrichment.homTo SSet.{u} f).app (op ⦋0⦌) PUnit.unit)
      e.inv_hom_id
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id] at h
    exact ⟨(Edge.id _).ofEq h.symm rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original affine right Kan counit identifies the restricted composite with the
identity on the affine local model nerve. -/
theorem restrictRanLocalNerve_areHomotopic_id :
    AreHomotopic (ModelStructureChange.enrichedNerveMap (restrictRanLocalEnriched X)) (𝟙 _) := by
  let B := AffineLocalModel X
  let e := nerveLiftIso.{u, u + 1} B
  have hKan (p q : LiftedAffineModel X) : (p ⟶[SSet.{u + 1}] q).KanComplex := by
    let := (affineModels X).M
    let : IsCofibrant (show B from p).val := (show B from p).property.1
    let : IsFibrant (show B from q).val := (show B from q).property.2
    exact (kanComplex_ulift_iff _).2
      (IsSimplicialModelCategory.kanComplex_eHom (affineLocalSimplicial X)
        (show B from p).val (show B from q).val)
  have h := areHomotopic_nerve_of_enrichedTransformation hKan (liftedRestrictRan X)
    (𝟙 (LiftedAffineModel X)) (liftedRestrictRanCounit X)
    (fun P ↦ isoComponent_invertible (liftedRestrictRanCounitIso X P))
  have hn := (h.comp_right e.hom).comp_left e.inv
  rw [simplicialNerveFunctor.map_id, Category.id_comp, Iso.inv_hom_id,
    nerveLiftIso_naturality, Iso.inv_hom_id_assoc] at hn
  exact hn

end HigherToposTheory.SmallEtaleLimitSite
