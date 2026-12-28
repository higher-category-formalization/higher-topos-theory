module

public import HigherToposTheory.Chapter7.WielandStrictTranslation

/-!
# Sections compatible with degeneracies

For integration of strict translations, it suffices to lift nondegenerate simplices
and extend along the unique degeneracy presentation of each simplex.
-/

public section

open CategoryTheory SSet Simplicial Opposite

namespace HigherToposTheory.WielandTower

/-- A degreewise surjection of simplicial sets admits a section commuting with all
degeneracy operators. -/
theorem exists_degeneracy_section {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : ∀ i, Function.Surjective (p.app i)) : Nonempty (DegeneracySection p) := by
  choose pre hpre using fun (m : ℕ) (z : Y.nonDegenerate m) => hp _ z.val
  have extend (i : SimplexCategoryᵒᵖ) (y : Y.obj i) :
      ∃ x : X.obj i, ∀ (m : ℕ) (f : i.unop ⟶ ⦋m⦌) [Epi f] (z : Y.nonDegenerate m),
        y = Y.map f.op z → x = X.map f.op (pre m z) := by
    obtain ⟨m, f, hf, z, hz⟩ := Y.exists_nonDegenerate (n := i.unop.len) y
    refine ⟨X.map f.op (pre m z), ?_⟩
    intro k g hg w hw
    obtain rfl := Y.unique_nonDegenerate_dim y f z hz g w hw
    obtain rfl := Y.unique_nonDegenerate_simplex y f z hz g w hw
    obtain rfl := Y.unique_nonDegenerate_map y f z hz g z hw
    rfl
  choose lift hlift using extend
  refine ⟨⟨lift, ?_, ?_⟩⟩
  · intro i y
    obtain ⟨m, f, hf, z, hz⟩ := Y.exists_nonDegenerate (n := i.unop.len) y
    rw [hlift i y m f z hz, p.naturality_apply, hpre, ← hz]
  · intro a b θ hθ y
    obtain ⟨m, f, hf, z, hz⟩ := Y.exists_nonDegenerate (n := b.len) y
    rw [hlift (op b) y m f z hz]
    exact (hlift (op a) _ m (θ ≫ f) z (by rw [hz, op_comp, Y.map_comp_apply])).trans
      (X.map_comp_apply f.op θ.op _)

end HigherToposTheory.WielandTower
