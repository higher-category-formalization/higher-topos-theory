module

public import HigherToposTheory.Chapter7.WielandBasisEmpty
public import HigherToposTheory.Chapter7.WielandBasisShear
public import HigherToposTheory.Chapter7.WielandBasisSplit
public import HigherToposTheory.Chapter7.WielandBasisStandard
public import HigherToposTheory.Chapter7.WielandBasisTerms

/-!
# A basis containing all translated shuffles

First index each free orbit by its representative starting at the identity.
In the orbit indexed by the initial horizontal segment of length `p`, replace
that representative by the sum of all words with `p` horizontal steps.
Every other summand belongs to the complement, so this change is invertible.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange
noncomputable section

/-- Generators retained alongside the shuffle sums. -/
def extra {n : ℕ} (z : Other n) : Chain n := gen z.val.val

/-- The translated shuffles and complementary generators freely generate. -/
theorem adapted_colimit (n : ℕ) : Nonempty (IsColimit (adapted n (Other n) extra)) := by
  let e := Equiv.prodCongr (Equiv.refl Exchange.S) (split n)
  let f := fun z : Exchange.S × Based n => gen z.2.val ≫ (N (L z.1)).f n
  obtain ⟨h⟩ := standard_colimit n
  obtain ⟨h'⟩ := reindex f e h
  have hs := shear (fun z => f (e z)) otherTerms h'
  suffices he : (fun z : Exchange.S × (Fin (n+1) ⊕ Other n) =>
      f (e z) + Sum.elim (fun i => ∑ j ∈ otherTerms i, f (e (z.1, Sum.inr j)))
        (fun _ => 0) z.2) =
      (fun z => Sum.elim (fun p : Fin (n+1) => image n p.val) extra z.2 ≫
        (N (L z.1)).f n) by
    rw [he] at hs
    exact hs
  funext ⟨g, i⟩
  cases i with
  | inl p =>
    simp only [f, e, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, split_inl, split_inr,
      Sum.elim_inl, image_eq_chosen_add p, Preadditive.add_comp, Preadditive.sum_comp]
  | inr j =>
    simp only [f, e, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, split_inr,
      Sum.elim_inr, add_zero, extra]

end
end HigherToposTheory.WielandTower.ShuffleBasis
