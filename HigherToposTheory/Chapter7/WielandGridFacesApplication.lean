module

public import HigherToposTheory.Chapter7.WielandGridFacesCut
public import HigherToposTheory.Chapter7.WielandGridFacesExtract
public import HigherToposTheory.Chapter7.WielandGridFacesDrop
public import HigherToposTheory.Chapter7.WielandGridFacesUniq
public import HigherToposTheory.Chapter7.WielandGridFacesInsert
public import HigherToposTheory.Chapter7.WielandGridFacesProjection

/-!
# Reindexing the right boundary terms of a shuffle

Deleting a vertex where the right coordinate occurs just once gives
a shorter path. The omitted right coordinate determines where to insert
that vertex again, including when it is an endpoint.
-/

public section

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- The right boundary faces correspond to shuffles of right faces. -/
theorem reindex (p q : ℕ) :
    ∃ e : Mark p q ≃ Grid p q × Fin (q + 2),
      ∀ t, Fits t.val.1 t.val.2 (e t).1 (e t).2 := by
  classical
  have hex (t : Mark p q) : ∃ b, Fits t.val.1 t.val.2 b (t.val.1.R t.val.2) :=
    drop_exists _ _ t.property
  let f := fun t : Mark p q => ((hex t).choose, t.val.1.R t.val.2)
  have hf (t : Mark p q) : Fits t.val.1 t.val.2 (f t).1 (f t).2 := (hex t).choose_spec
  have hi : Function.Injective f := by
    intro s t h
    have hs := hf s
    rw [h] at hs
    have he := cut_unique (fits_cut hs) (fits_cut (hf t))
    apply Subtype.ext
    refine Prod.ext ?_ he
    rw [he] at hs
    exact insert_unique hs (hf t)
  have ho : Function.Surjective f := by
    rintro ⟨b, k⟩
    obtain ⟨i, hi⟩ := cut_exists b k
    obtain ⟨a, ha⟩ := insert_exists b k i hi
    let t : Mark p q := ⟨(a, i), fits_single ha⟩
    obtain ⟨hl, hr⟩ := drop_unique (hf t) ha
    exact ⟨t, Prod.ext hl hr⟩
  exact ⟨Equiv.ofBijective f ⟨hi, ho⟩, hf⟩

end HigherToposTheory.WielandTower.GridFaces
