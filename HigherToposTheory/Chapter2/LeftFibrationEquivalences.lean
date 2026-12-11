/-
Copyright (c) 2026 Higher Category Formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter1.HomotopyGroupoids
public import HigherToposTheory.Chapter2.NerveLeftFibrations

/-!
# Left fibrations reflect equivalences

An edge of a quasicategory represents an isomorphism in the homotopy category
exactly when a single reverse edge admits both inverse triangles. For a left
fibration, two lifts of left outer 2-horns give the inverse equations upstairs
(HTT Proposition 2.1.1.5).
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)

variable {X Y : SSet.{u}} {x y : X _⦋0⦌}

/-- An equivalence of a quasicategory admits two actual inverse triangles
on the same backward edge. -/
theorem isIso_homMk_iff_nonempty_invStruct [X.Quasicategory] (f : SSet.Edge x y) :
    IsIso (homMk f) ↔ Nonempty (SSet.Edge.InvStruct f) := by
  constructor
  · intro hf
    have hmap : IsIso ((homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
        (homMk f)) := inferInstance
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hmap
    let a := SSet.Truncated.HomotopyCategory₂.homMk f.toTruncated
    have : IsIso a := hmap
    obtain ⟨g, hg⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (inv a)
    have hfg : a ≫ SSet.Truncated.HomotopyCategory₂.homMk g =
        SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id x).toTruncated := by
      rw [hg, IsIso.hom_inv_id]
      rfl
    have hgf : SSet.Truncated.HomotopyCategory₂.homMk g ≫ a =
        SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id y).toTruncated := by
      rw [hg, IsIso.inv_hom_id]
      rfl
    exact ⟨{
      inv := SSet.Edge.ofTruncated g
      homInvId := SSet.Edge.CompStruct.ofTruncated
        (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hfg)
      invHomId := SSet.Edge.CompStruct.ofTruncated
        (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hgf) }⟩
  · rintro ⟨e⟩
    exact ⟨⟨homMk e.inv,
      (homMk_comp_homMk e.homInvId).trans (homMk_id x),
      (homMk_comp_homMk e.invHomId).trans (homMk_id y)⟩⟩

private theorem exists_left_inverse_with_invertible_image (p : X ⟶ Y)
    (hp : IsLeftFibration p) (f : SSet.Edge x y) (e : (f.map p).InvStruct) :
    ∃ g : SSet.Edge y x, homMk f ≫ homMk g = 𝟙 _ ∧ Nonempty (g.map p).InvStruct := by
  have triangle : SSet.Edge.CompStruct (f.map p) e.inv ((SSet.Edge.id x).map p) := by
    rw [SSet.Edge.map_id]
    exact e.homInvId
  obtain ⟨g, hg, ⟨t⟩⟩ := exists_edge_lift_of_leftTwoHorn p (hp 1 0 (by decide))
    f (SSet.Edge.id x) e.inv triangle
  refine ⟨g, (homMk_comp_homMk t).trans (homMk_id x), ?_⟩
  rw [hg]
  exact ⟨e.invStructInv⟩

/-- A left fibration of quasicategories reflects equivalences of edges
(HTT Proposition 2.1.1.5). -/
theorem isIso_homMk_of_isLeftFibration [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (hp : IsLeftFibration p) (f : SSet.Edge x y)
    (hf : IsIso (homMk (f.map p))) : IsIso (homMk f) := by
  obtain ⟨e⟩ := (isIso_homMk_iff_nonempty_invStruct (f.map p)).mp hf
  obtain ⟨g, hfg, ⟨e'⟩⟩ := exists_left_inverse_with_invertible_image p hp f e
  obtain ⟨k, hgk, _⟩ := exists_left_inverse_with_invertible_image p hp g e'
  have hk : homMk k = homMk f := calc
    homMk k = (homMk f ≫ homMk g) ≫ homMk k := by rw [hfg, Category.id_comp]
    _ = homMk f := by rw [Category.assoc, hgk, Category.comp_id]
  exact ⟨⟨homMk g, hfg, by simpa only [hk] using hgk⟩⟩

end HigherToposTheory
