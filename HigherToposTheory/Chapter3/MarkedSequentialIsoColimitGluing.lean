module

public import HigherToposTheory.Chapter3.MarkedSequentialStrictifyRestriction
public import HigherToposTheory.Chapter3.MarkedRestrictionObjectComposition
public import HigherToposTheory.Chapter3.MarkedPresheafStrictColimitGluing
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Dg" => MarkedSimplicialPresheafDiagram

/-- The actual successor label functor in a countable attachment. -/
abbrev sequentialLabelMap (E : ℕ ⥤ SmallSimplicialCategory.{u}) (n : ℕ) :
    E.obj n ⟶ E.obj (n + 1) := E.map (homOfLE (Nat.le_succ n))

private theorem strictlyMatching_of_successor
    (E : ℕ ⥤ SmallSimplicialCategory.{u}) (F : ∀ n, Dg (E.obj n))
    (h : ∀ n, (restrict (sequentialLabelMap E n)).obj (F (n + 1)) = F n) :
    ∀ {m n : ℕ} (f : m ⟶ n), (restrict (E.map f)).obj (F n) = F m := by
  have hl (m n : ℕ) (e : m ≤ n) : (restrict (E.map (homOfLE e))).obj (F n) = F m := by
    induction n, e using Nat.le_induction with
    | base =>
      have hm : (homOfLE (Nat.le_refl m) : m ⟶ m) = 𝟙 m := Subsingleton.elim _ _
      rw [hm, E.map_id]
      exact restrict_obj_id_eq (F m)
    | succ n e he =>
      have hmap : (homOfLE e : m ⟶ n) ≫ homOfLE (Nat.le_succ n) =
          homOfLE (e.trans (Nat.le_succ n)) := Subsingleton.elim _ _
      rw [← hmap, E.map_comp, ← restrict_obj_comp_eq, h, he]
  intro m n f
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [hf]
  exact hl m n (leOfHom f)

/-- Actual isomorphism-compatible marked diagrams on a sequential
cellular label diagram glue up to isomorphism. Strictification uses
the given original restriction isomorphisms on every old label. -/
theorem exists_markedSequentialColimitDesc_of_iso
    (E : ℕ ⥤ SmallSimplicialCategory.{u}) {c : Cocone E} (hc : IsColimit c)
    (hE : ∀ n, weakSaturation.{u} bergnerGenerators (sequentialLabelMap E n))
    (F : ∀ n, Dg (E.obj n))
    (e : ∀ n, F n ≅ (restrict (sequentialLabelMap E n)).obj (F (n + 1))) :
    ∃ (H : Dg c.pt), ∀ n, Nonempty ((restrict (c.ι.app n)).obj H ≅ F n) := by
  let D (n : ℕ) := Σ H : Dg (E.obj n), H ≅ F n
  have hs (n : ℕ) (p : D n) : ∃ q : D (n + 1),
      (restrict (sequentialLabelMap E n)).obj q.1 = p.1 := by
    obtain ⟨H, f, h, -⟩ := exists_markedRelativeIso (sequentialLabelMap E n)
      (hE n) (F (n + 1)) p.1 (p.2 ≪≫ e n)
    exact ⟨⟨H, f⟩, h⟩
  let d : ∀ n : ℕ, D n := Nat.rec ⟨F 0, Iso.refl _⟩ (fun n p ↦ (hs n p).choose)
  have hd (n : ℕ) : (restrict (sequentialLabelMap E n)).obj (d (n + 1)).1 = (d n).1 :=
    (hs n (d n)).choose_spec
  obtain ⟨H, hH⟩ := exists_markedColimitDesc hc (fun n ↦ (d n).1)
    (fun f ↦ strictlyMatching_of_successor E (fun n ↦ (d n).1) hd f)
  exact ⟨H, fun n ↦ ⟨eqToIso (hH n) ≪≫ (d n).2⟩⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
