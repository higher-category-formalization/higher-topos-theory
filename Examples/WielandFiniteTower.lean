module

import HigherToposTheory.Chapter7.WielandFiniteTower

/-!
# One mod-two generator in every degree

The degree-zero factor includes into the unbounded product by setting every
positive coordinate to zero. Its two vertices stay distinct in the product.
-/

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

private theorem locallyFinite_id : LocallyFinite (@id ℕ) := by
  intro n
  exact Finite.of_injective (fun _ => ()) fun i j _ =>
    Subtype.ext (i.property.trans j.property.symm)

example : ∀ n : ℕ, ∃ i : ℕ, n < id i := fun n => ⟨n + 1, Nat.lt_succ_self n⟩

example (k : SimplexCategoryᵒᵖ) : Finite ((gem (@id ℕ)).obj k) :=
  finite_gem locallyFinite_id k

private abbrev K₀ : SSet.{0} := (cocycles (ZMod 2) 0 : SSet.{0})

private noncomputable def includeZero : K₀ ⟶ gem (@id ℕ) :=
  gemLift id fun
    | 0 => 𝟙 K₀
    | n + 1 => SSet.const (zeroVertex (ZMod 2) (n + 1))

private def oneVertex : K₀ _⦋0⦌ :=
  ⟨⟨fun _ => 1, by
    intro α h
    refine (h ?_).elim
    rw [SimplexCategory.mono_iff_injective]
    exact fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩,
    by
      change cobdry (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => (1 : ZMod 2)) = 0
      funext β
      simp [cobdry]
      decide⟩

example : includeZero.app _ oneVertex ≠ includeZero.app _ (zeroVertex (ZMod 2) 0) := by
  intro h
  have he := congrArg (fun x : (gem (@id ℕ)) _⦋0⦌ => (x 0).1.1 (𝟙 ⦋0⦌)) h
  exact one_ne_zero (α := ZMod 2) he

example (k : SimplexCategoryᵒᵖ) : Finite ((gemFiber includeZero).obj k) :=
  finite_gemFiber locallyFinite_id includeZero (finite_cocycles (ZMod 2) 0) k

open MonoidalCategory MonoidalClosed in
example : Nonempty ((gemFiber includeZero) _⦋0⦌) := by
  let z := zeroVertex (ZMod 2) 0
  let H : K₀ ⊗ Δ[1] ⟶ gem (@id ℕ) := SSet.const (gemPoint id)
  let p := curry ((β_ _ _).hom ≫ H)
  refine ⟨⟨(z, p.app _ z), ?_, ?_⟩⟩
  · have h := curry_pathStart H
    simp only [H, SSet.comp_const] at h
    exact (ConcreteCategory.congr_hom (congr_app h _) z).trans (by
      funext i
      cases i <;> rfl)
  · have h := curry_pathEnd H
    simp only [H, SSet.comp_const] at h
    exact ConcreteCategory.congr_hom (congr_app h _) z

end HigherToposTheory.WielandTower
