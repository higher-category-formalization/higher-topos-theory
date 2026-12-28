module

public import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart

/-! The original Kan coefficient map through the bifibrant nerve chart. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open LocalModelStructure

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory

public abbrev BifibrantSimplicialNerve :=
  StrictSimplicialDiagrams.enrichedNerve
    (StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory

private theorem compareTransportedHoms {A B C D E F : SSet.{u}}
    (f : A ⟶ B) (g : C ⟶ D) (e : E ⟶ F) (s : E = C) (t : F = D) (s' : E = A) (t' : F = B)
    (hg : e = eqToHom s ≫ g ≫ eqToHom t.symm)
    (hf : e ≫ eqToHom t' = eqToHom s' ≫ f) :
    g = eqToHom (s.symm.trans s') ≫ f ≫ eqToHom (t'.symm.trans t) := by
  subst C D A B
  simpa using hg.symm.trans hf

set_option backward.isDefEq.respectTransparency false in
private theorem bifibrantEdge_source {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (s : BifibrantSimplicialNerve.{u} _⦋1⦌)
    (hs : kanBifibrantNerveIso.hom.app (op ⦋1⦌) s = (spacesEdgeOfHom f).edge) :
    Y.obj = (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj :=
  by
    have h := kanBifibrantNerveIso_hom_edge_src s
    rw [hs, (spacesEdgeOfHom f).src_eq, spaces.vertexEquiv_ofKan] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
private theorem bifibrantEdge_target {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (s : BifibrantSimplicialNerve.{u} _⦋1⦌)
    (hs : kanBifibrantNerveIso.hom.app (op ⦋1⦌) s = (spacesEdgeOfHom f).edge) :
    Z.obj = (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)).obj := by
  have h := kanBifibrantNerveIso_hom_edge_tgt s
  rw [hs, (spacesEdgeOfHom f).tgt_eq, spaces.vertexEquiv_ofKan] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 425000 in
public theorem bifibrantInverseEdge_map_eq {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (s : BifibrantSimplicialNerve.{u} _⦋1⦌)
    (hs : kanBifibrantNerveIso.hom.app (op ⦋1⦌) s = (spacesEdgeOfHom f).edge) :
    ∃ (hY : Y.obj = (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj)
      (hZ : Z.obj = (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)).obj),
      kanEdgeMap s = eqToHom hY.symm ≫ f.hom ≫ eqToHom hZ := by
  let w := kanBifibrantNerveIso.hom.app (op ⦋1⦌) s
  let s' : Edge (spaces.δ 1 w) (spaces.δ 0 w) := Edge.mk' w
  have h₀ : spaces.δ 1 w = spaces.ofKan Y :=
    (congrArg (spaces.δ 1) hs).trans (spacesEdgeOfHom f).src_eq
  have h₁ : spaces.δ 0 w = spaces.ofKan Z :=
    (congrArg (spaces.δ 0) hs).trans (spacesEdgeOfHom f).tgt_eq
  let E := fun v ↦ (spaces.vertexEquiv v).obj
  have hh : (spacesHom s').hom ≫ eqToHom (congrArg E h₁) =
      eqToHom (congrArg E h₀) ≫ f.hom :=
    (HoyoisEquivalenceRecognition.spacesLeg_transport s' (spacesEdgeOfHom f) h₀ h₁ hs).trans
      (congrArg (eqToHom (congrArg E h₀) ≫ ·) (congrArg (fun k : Y ⟶ Z ↦ k.hom) (spacesHom_spacesEdgeOfHom f)))
  exact ⟨bifibrantEdge_source f s hs, bifibrantEdge_target f s hs,
    compareTransportedHoms f.hom (kanEdgeMap s) (spacesHom s').hom
      (kanBifibrantNerveIso_hom_edge_src s) (kanBifibrantNerveIso_hom_edge_tgt s)
      (congrArg E h₀) (congrArg E h₁) (kanBifibrantNerveIso_hom_edge s) hh⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality
