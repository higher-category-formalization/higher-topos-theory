module

public import HigherToposTheory.Chapter3.MarkedBergnerLocalizedRestriction
public import HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition
import all HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition

section

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def localizedRestrictionPastingFacet {A B C X Y Z : Type*}
    [Category* A] [Category* B] [Category* C] [Category* X] [Category* Y] [Category* Z]
    {QA : A ⥤ X} {QB : B ⥤ Y} {QC : C ⥤ Z} {R : B ⥤ A} {S : C ⥤ B}
    {L : Y ⥤ X} {M : Z ⥤ Y}
    (e : QB ⋙ L ≅ R ⋙ QA) (f : QC ⋙ M ≅ S ⋙ QB) :
    QC ⋙ M ⋙ L ≅ (S ⋙ R) ⋙ QA :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f L ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S e ≪≫ (Functor.associator _ _ _).symm

private theorem localizedRestrictionPastingFacet_hom_app {A B C X Y Z : Type*}
    [Category* A] [Category* B] [Category* C] [Category* X] [Category* Y] [Category* Z]
    {QA : A ⥤ X} {QB : B ⥤ Y} {QC : C ⥤ Z} {R : B ⥤ A} {S : C ⥤ B}
    {L : Y ⥤ X} {M : Z ⥤ Y}
    (e : QB ⋙ L ≅ R ⋙ QA) (f : QC ⋙ M ≅ S ⋙ QB) (G : C) :
    (localizedRestrictionPastingFacet e f).hom.app G = L.map (f.hom.app G) ≫ e.hom.app (S.obj G) := by
  simp [localizedRestrictionPastingFacet]

private theorem localizedRestrictionPastingFacet_inv_app {A B C X Y Z : Type*}
    [Category* A] [Category* B] [Category* C] [Category* X] [Category* Y] [Category* Z]
    {QA : A ⥤ X} {QB : B ⥤ Y} {QC : C ⥤ Z} {R : B ⥤ A} {S : C ⥤ B}
    {L : Y ⥤ X} {M : Z ⥤ Y}
    (e : QB ⋙ L ≅ R ⋙ QA) (f : QC ⋙ M ≅ S ⋙ QB) (G : C) :
    (localizedRestrictionPastingFacet e f).inv.app G = e.inv.app (S.obj G) ≫ L.map (f.inv.app G) := by
  simp [localizedRestrictionPastingFacet]

private def localizedRestrictionPastingIso
    {A B C X Y Z : Type*} [Category* A] [Category* B] [Category* C]
    [Category* X] [Category* Y] [Category* Z]
    (W : MorphismProperty C) {QA : A ⥤ X} {QB : B ⥤ Y} {QC : C ⥤ Z} [QC.IsLocalization W]
    {R : B ⥤ A} {S : C ⥤ B} {P : C ⥤ A}
    {L : Y ⥤ X} {M : Z ⥤ Y} {N : Z ⥤ X}
    (e : QB ⋙ L ≅ R ⋙ QA) (f : QC ⋙ M ≅ S ⋙ QB) (g : QC ⋙ N ≅ P ⋙ QA)
    (v : P ≅ S ⋙ R) : N ≅ M ⋙ L := by
  let h := localizedRestrictionPastingFacet e f
  let : Localization.Lifting QC W (P ⋙ QA) N := ⟨g⟩
  let : Localization.Lifting QC W ((S ⋙ R) ⋙ QA) (M ⋙ L) := ⟨h⟩
  exact Localization.liftNatIso QC W (P ⋙ QA) ((S ⋙ R) ⋙ QA) N (M ⋙ L)
    (Functor.isoWhiskerRight v QA)

private theorem localizedRestrictionPastingIso_app
    {A B C X Y Z : Type*} [Category* A] [Category* B] [Category* C]
    [Category* X] [Category* Y] [Category* Z]
    (W : MorphismProperty C) {QA : A ⥤ X} {QB : B ⥤ Y} {QC : C ⥤ Z} [QC.IsLocalization W]
    {R : B ⥤ A} {S : C ⥤ B} {P : C ⥤ A}
    {L : Y ⥤ X} {M : Z ⥤ Y} {N : Z ⥤ X}
    (e : QB ⋙ L ≅ R ⋙ QA) (f : QC ⋙ M ≅ S ⋙ QB) (g : QC ⋙ N ≅ P ⋙ QA)
    (v : P ≅ S ⋙ R) (G : C) :
    (localizedRestrictionPastingIso W e f g v).hom.app (QC.obj G) =
      g.hom.app G ≫ QA.map (v.hom.app G) ≫ e.inv.app (S.obj G) ≫ L.map (f.inv.app G) := by
  let h := localizedRestrictionPastingFacet e f
  let v' := Functor.isoWhiskerRight v QA
  let : Localization.Lifting QC W (P ⋙ QA) N := ⟨g⟩
  let : Localization.Lifting QC W ((S ⋙ R) ⋙ QA) (M ⋙ L) := ⟨h⟩
  have hs := Localization.liftNatTrans_app QC W (P ⋙ QA) ((S ⋙ R) ⋙ QA)
    N (M ⋙ L) v'.hom G
  change (localizedRestrictionPastingIso W e f g v).hom.app (QC.obj G) =
    g.hom.app G ≫ QA.map (v.hom.app G) ≫ _
  exact hs.trans (congrArg (fun k ↦ g.hom.app G ≫ QA.map (v.hom.app G) ≫ k)
    (localizedRestrictionPastingFacet_inv_app e f G))

/-- Sliding a localized morphism through two exact restriction
comparisons agrees with using the original composite restriction. -/
private theorem localizedRestrictionPasting_natural
    {A B C X Y Z : Type*} [Category* A] [Category* B] [Category* C]
    [Category* X] [Category* Y] [Category* Z]
    (W : MorphismProperty C) {QA : A ⥤ X} {QB : B ⥤ Y} {QC : C ⥤ Z} [QC.IsLocalization W]
    {R : B ⥤ A} {S : C ⥤ B} {P : C ⥤ A}
    {L : Y ⥤ X} {M : Z ⥤ Y} {N : Z ⥤ X}
    (e : QB ⋙ L ≅ R ⋙ QA) (f : QC ⋙ M ≅ S ⋙ QB) (g : QC ⋙ N ≅ P ⋙ QA)
    (v : P ≅ S ⋙ R) {F G : C} (p : QC.obj F ⟶ QC.obj G) :
    QA.map (v.hom.app F) ≫
      e.inv.app (S.obj F) ≫ L.map (f.inv.app F ≫ M.map p ≫ f.hom.app G) ≫ e.hom.app (S.obj G) =
      (g.inv.app F ≫ N.map p ≫ g.hom.app G) ≫ QA.map (v.hom.app G) := by
  let q := localizedRestrictionPastingIso W e f g v
  have h := q.hom.naturality p
  change N.map p ≫ q.hom.app (QC.obj G) = q.hom.app (QC.obj F) ≫ L.map (M.map p) at h
  rw [localizedRestrictionPastingIso_app, localizedRestrictionPastingIso_app] at h
  have h' := congrArg (fun a ↦ g.inv.app F ≫ a ≫ L.map (f.hom.app G) ≫ e.hom.app (S.obj G)) h.symm
  have he : e.inv.app (S.obj G) ≫ e.hom.app (S.obj G) = 𝟙 (QA.obj (R.obj (S.obj G))) :=
    (e.app (S.obj G)).inv_hom_id
  have hf : L.map (f.inv.app G) ≫ L.map (f.hom.app G) ≫ e.hom.app (S.obj G) = e.hom.app (S.obj G) := by
    rw [← L.map_comp_assoc, Iso.inv_hom_id_app, L.map_id, Category.id_comp]
  simpa only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc, he, Functor.comp_obj, Category.comp_id, hf] using h'

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
