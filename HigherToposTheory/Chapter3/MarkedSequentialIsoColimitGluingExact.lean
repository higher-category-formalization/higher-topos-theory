module

public import HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluing
import all HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluing
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

section

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {E : ℕ ⥤ SmallSimplicialCategory.{u}} (c : Cocone E)

private theorem sequentialColimitRestrictionEq (H : Dg c.pt) (n : ℕ) :
    (restrict (c.ι.app n)).obj H =
      (restrict (sequentialLabelMap E n)).obj ((restrict (c.ι.app (n + 1))).obj H) := by
  let j := sequentialLabelMap E n
  let w : j ≫ c.ι.app (n + 1) = c.ι.app n :=
    (c.ι.naturality (homOfLE (Nat.le_succ n))).trans (Category.comp_id _)
  exact (congrArg (fun k ↦ (restrict k).obj H) w).symm.trans (restrict_obj_comp_eq j _ H).symm

private abbrev sequentialColimitRestrictionIso (H : Dg c.pt) (n : ℕ) :=
  eqToIso (sequentialColimitRestrictionEq c H n)

private theorem exactSequentialIsoTransport {C D : Type*} [Category* C] [Category* D]
    (R : C ⥤ D) {X Y F : C} (eY : Y ≅ F)
    {S T G : D} (a : S = T) (b : X = Y) (j : S = R.obj X) (k : R.obj Y = T)
    (eT : T ≅ G) (e : G ≅ R.obj F)
    (h : eqToHom k.symm ≫ R.map eY.hom = eT.hom ≫ e.hom) :
    (eqToIso a ≪≫ eT).hom ≫ e.hom =
      (eqToIso j).hom ≫ R.map (eqToIso b ≪≫ eY).hom := by
  change (eqToHom a ≫ eT.hom) ≫ e.hom = eqToHom j ≫ R.map (eqToHom b ≫ eY.hom)
  have ht : eqToHom a ≫ eqToHom k.symm = eqToHom j ≫ R.map (eqToHom b) := by
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
  rw [Category.assoc, ← h, ← Category.assoc, ht, R.map_comp, Category.assoc]

/-- Actual isomorphism-compatible original marked diagrams on a
sequential cellular label diagram glue with the prescribed
successor isomorphisms. -/
private theorem exists_markedSequentialColimitDesc_of_iso_compatible
    (hc : IsColimit c)
    (hE : ∀ n, weakSaturation.{u} bergnerGenerators (sequentialLabelMap E n))
    (F : ∀ n, Dg (E.obj n))
    (e : ∀ n, F n ≅ (restrict (sequentialLabelMap E n)).obj (F (n + 1))) :
    ∃ (H : Dg c.pt) (f : ∀ n, (restrict (c.ι.app n)).obj H ≅ F n),
      ∀ n, (f n).hom ≫ (e n).hom =
        (sequentialColimitRestrictionIso c H n).hom ≫
          (restrict (sequentialLabelMap E n)).map (f (n + 1)).hom := by
  let D (n : ℕ) := Σ H : Dg (E.obj n), H ≅ F n
  have hs (n : ℕ) (p : D n) : ∃ (q : D (n + 1))
      (j : (restrict (sequentialLabelMap E n)).obj q.1 = p.1),
      eqToHom j.symm ≫ (restrict (sequentialLabelMap E n)).map q.2.hom = p.2.hom ≫ (e n).hom := by
    obtain ⟨H, f, h, hh⟩ := exists_markedRelativeIso (sequentialLabelMap E n)
      (hE n) (F (n + 1)) p.1 (p.2 ≪≫ e n)
    exact ⟨⟨H, f⟩, h, hh⟩
  let d : ∀ n, D n := Nat.rec ⟨F 0, Iso.refl _⟩ (fun n p ↦ (hs n p).choose)
  let j (n : ℕ) : (restrict (sequentialLabelMap E n)).obj (d (n + 1)).1 = (d n).1 :=
    (hs n (d n)).choose_spec.choose
  have hj (n : ℕ) : eqToHom (j n).symm ≫ (restrict (sequentialLabelMap E n)).map (d (n + 1)).2.hom =
      (d n).2.hom ≫ (e n).hom :=
    (hs n (d n)).choose_spec.choose_spec
  obtain ⟨H, hH⟩ := exists_markedColimitDesc hc (fun n ↦ (d n).1)
    (fun f ↦ strictlyMatching_of_successor E (fun n ↦ (d n).1) j f)
  refine ⟨H, fun n ↦ eqToIso (hH n) ≪≫ (d n).2, fun n ↦ ?_⟩
  exact exactSequentialIsoTransport (restrict (sequentialLabelMap E n)) (d (n + 1)).2
    (hH n) (hH (n + 1)) (sequentialColimitRestrictionEq c H n) (j n) (d n).2 (e n) (hj n)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
