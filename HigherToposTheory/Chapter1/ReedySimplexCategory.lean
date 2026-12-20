module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.AlgebraicTopology.Reedy.SimplexCategory

/-!
# The Reedy structure on the simplex category

We compare Mathlib's degree-based Reedy structures with the Book's orthogonal
factorization systems and specialize to the simplex category in
[HTT Example A.2.9.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853).
-/

@[expose] public section

open CategoryTheory

namespace HomotopicalAlgebra.ReedyStructure

open HigherToposTheory

universe u v w

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  [L.IsMultiplicative] [R.IsMultiplicative]
  {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure L R α)

include r in
private theorem orthogonal {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : L i) (hp : R p) : HasUniqueLiftingProperty i p := by
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g square
  obtain ⟨M, lf, rf, hf, hlf, hrf⟩ := r.mapFactorizationData f
  obtain ⟨N, lg, rg, hg, hlg, hrg⟩ := r.mapFactorizationData g
  -- Factor the two equal boundary composites through the middle objects of f and g.
  let throughF : L.MapFactorizationData R (i ≫ g) :=
    ⟨M, lf, rf ≫ p, by rw [← Category.assoc, hf, square.w], hlf, R.comp_mem _ _ hrf hp⟩
  let throughG : L.MapFactorizationData R (i ≫ g) :=
    ⟨N, i ≫ lg, rg, by rw [Category.assoc, hg], L.comp_mem _ _ hi hlg, hrg⟩
  obtain ⟨e, heLeft, heRight⟩ := r.unique throughF throughG
  change M = N at e
  subst N
  have left : i ≫ lg = lf := by
    simpa [throughF, throughG] using heLeft.symm
  have right : rf ≫ p = rg := by
    simpa [throughF, throughG] using heRight
  refine ⟨lg ≫ rf, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, left, hf]
  · rw [Category.assoc, right, hg]
  -- Factor a candidate diagonal, then recover its two factors from f and g.
  intro d hd
  obtain ⟨K, ld, rd, hdf, hld, hrd⟩ := r.mapFactorizationData d
  let factorG : L.MapFactorizationData R g := ⟨M, lg, rg, hg, hlg, hrg⟩
  let viaD : L.MapFactorizationData R g :=
    ⟨K, ld, rd ≫ p, by rw [← Category.assoc, hdf, hd.2], hld, R.comp_mem _ _ hrd hp⟩
  obtain ⟨e, heLeft, _⟩ := r.unique factorG viaD
  change M = K at e
  subst K
  have diagonalLeft : lg = ld := by
    simpa [factorG, viaD] using heLeft
  let factorF : L.MapFactorizationData R f := ⟨M, lf, rf, hf, hlf, hrf⟩
  let viaD : L.MapFactorizationData R f :=
    ⟨M, i ≫ ld, rd, by rw [Category.assoc, hdf, hd.1], L.comp_mem _ _ hi hld, hrd⟩
  obtain ⟨_, _, heRight⟩ := r.unique factorF viaD
  have diagonalRight : rf = rd := by
    simpa [factorF, viaD] using heRight
  rw [← hdf, diagonalLeft, diagonalRight]

include r in
/-- The distinguished classes of a Mathlib Reedy structure are the Book's
unique-lifting orthogonals. -/
theorem isOrthogonalFactorizationSystem : IsOrthogonalFactorizationSystem L R where
  hasFactorization := ⟨fun f ↦ ⟨r.mapFactorizationData f⟩⟩
  left_iff {A B} i := by
    refine ⟨fun hi {_ _} _ hp ↦ r.orthogonal hi hp, fun lifts ↦ ?_⟩
    obtain ⟨Z, l, p, hfac, hl, hp⟩ := r.mapFactorizationData i
    obtain ⟨d, hd, _⟩ := hasUniqueLiftingProperty_iff.mp (lifts p hp)
      (show CommSq l i p (𝟙 _) from ⟨by simpa using hfac⟩)
    -- The lift is a section of p. Its composite with p bounds the degree of B.
    have degree_le : r.deg B ≤ r.deg Z := by
      calc
        _ = r.degHom (d ≫ p) := by rw [hd.2, r.degHom_id]
        _ ≤ r.degHom p := r.degHom_comp_le_right d p
        _ ≤ r.deg Z := r.degHom_le_deg_left p
    obtain ⟨_⟩ := r.identities_of_prop₂_of_eq hp (le_antisymm (r.le₂ p hp) degree_le)
    simpa [← hfac] using hl
  right_iff {X Y} p := by
    refine ⟨fun hp {_ _} _ hi ↦ r.orthogonal hi hp, fun lifts ↦ ?_⟩
    obtain ⟨Z, i, q, hfac, hi, hq⟩ := r.mapFactorizationData p
    obtain ⟨d, hd, _⟩ := hasUniqueLiftingProperty_iff.mp (lifts i hi)
      (show CommSq (𝟙 _) i p q from ⟨by simpa using hfac.symm⟩)
    -- The lift is a retraction of i. Its composite with i bounds the degree of X.
    have degree_le : r.deg X ≤ r.deg Z := by
      calc
        _ = r.degHom (i ≫ d) := by rw [hd.1, r.degHom_id]
        _ ≤ r.degHom i := r.degHom_comp_le_left i d
        _ ≤ r.deg Z := r.degHom_le_deg_right i
    obtain ⟨_⟩ := r.identities_of_prop₁_of_eq hi (le_antisymm degree_le (r.le₁ i hi))
    simpa [← hfac] using hq

/-- Every Book strict step in these distinguished classes increases the original degree. -/
theorem deg_lt_of_reedyStep {X Y : C} (step : reedyStep L R X Y) : r.deg X < r.deg Y := by
  rcases reedyStep_iff.mp step with ⟨ne, ⟨f, hf⟩ | ⟨f, hf⟩⟩
  · exact r.lt₂ f hf (by rintro ⟨_⟩; exact ne rfl)
  · exact r.lt₁ f hf (by rintro ⟨_⟩; exact ne rfl)

/-- A degree-based Mathlib Reedy structure gives the Book Reedy category on the
same category, with the original distinguished classes. -/
def toBookReedyCategory : ReedyCategory C where
  left := L
  right := R
  factorizationSystem := r.isOrthogonalFactorizationSystem
  iso_eqToHom := by
    intro _ _ f hf
    have hf := r.identities_of_prop₁_of_eq (r.prop₁_of_iso (asIso f))
      (r.deg_eq_of_iso (asIso f))
    obtain ⟨_⟩ := hf
    exact ⟨rfl, rfl⟩
  wellFounded_step := (InvImage.wf r.deg wellFounded_lt).mono fun _ _ ↦ r.deg_lt_of_reedyStep

end HomotopicalAlgebra.ReedyStructure

namespace HigherToposTheory

/-- The actual simplex category has the Reedy factorization by surjections followed by injections. -/
def simplexReedyCategory : ReedyCategory SimplexCategory :=
  SimplexCategory.reedyStructure.toBookReedyCategory

/-- The left Reedy maps of the simplex category are the surjective maps of finite orders. -/
theorem simplexReedyCategory_left_iff {m n : SimplexCategory} (f : m ⟶ n) :
    simplexReedyCategory.left f ↔ Function.Surjective f.toOrderHom :=
  SimplexCategory.epi_iff_surjective

/-- The right Reedy maps of the simplex category are the injective maps of finite orders. -/
theorem simplexReedyCategory_right_iff {m n : SimplexCategory} (f : m ⟶ n) :
    simplexReedyCategory.right f ↔ Function.Injective f.toOrderHom :=
  SimplexCategory.mono_iff_injective

end HigherToposTheory
