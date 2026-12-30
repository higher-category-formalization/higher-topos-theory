module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Homotopy inverses from cylinders with a common retraction

The last step of the proof of
[HTT Lemma A.3.6.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=922),
April 2017, printed p. 904, is an argument in an arbitrary model category
(there, the model category of enriched categories). A homotopy is a map
`h : Z ⟶ Y` out of an object `Z` with two sections `i₀, i₁ : X ⟶ Z` of a common
retraction `p : Z ⟶ X`, and the inclusions of the ends are weak equivalences.
Then `i₀ ≫ h` and `i₁ ≫ h` agree in the homotopy category. If `j ≫ i` and
`i ≫ j` are each joined to an identity in this way, then `i` is a weak
equivalence.

Only one of the two ends needs to be a weak equivalence: the common retraction
is then a weak equivalence by two out of three, and so is the other end.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe v u

variable {M : Type u} [Category.{v} M] [ModelCategory M]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

/-- Two sections of a common retraction, one of them a weak equivalence, have
the same image in the homotopy category. -/
theorem localization_map_eq_of_common_retraction {X Z : M} (i₀ i₁ : X ⟶ Z) (p : Z ⟶ X)
    (h₀ : i₀ ≫ p = 𝟙 X) (h₁ : i₁ ≫ p = 𝟙 X) [WeakEquivalence i₀] :
    (Q[M]).map i₀ = (Q[M]).map i₁ := by
  have hi₀ : IsIso ((Q[M]).map i₀) := (weakEquivalence_iff_localization_isIso i₀).1 inferInstance
  have hp : (Q[M]).map p = inv ((Q[M]).map i₀) :=
    IsIso.eq_inv_of_hom_inv_id (by rw [← Functor.map_comp, h₀, CategoryTheory.Functor.map_id])
  have e := congrArg (Q[M]).map h₁
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, hp, IsIso.comp_inv_eq,
    Category.id_comp] at e
  exact e.symm

/-- A homotopy between two maps out of the ends of a cylinder with a common
retraction: the two composites agree in the homotopy category. -/
theorem localization_map_comp_eq_of_common_retraction {X Z Y : M} (i₀ i₁ : X ⟶ Z)
    (p : Z ⟶ X) (h₀ : i₀ ≫ p = 𝟙 X) (h₁ : i₁ ≫ p = 𝟙 X) [WeakEquivalence i₀]
    (h : Z ⟶ Y) : (Q[M]).map (i₀ ≫ h) = (Q[M]).map (i₁ ≫ h) := by
  rw [Functor.map_comp, Functor.map_comp,
    localization_map_eq_of_common_retraction i₀ i₁ p h₀ h₁]

/-- A map with a two-sided inverse in the homotopy category is a weak equivalence. -/
theorem weakEquivalence_of_localization_inverse {X Y : M} (i : X ⟶ Y) (j : Y ⟶ X)
    (hij : (Q[M]).map (i ≫ j) = 𝟙 _) (hji : (Q[M]).map (j ≫ i) = 𝟙 _) :
    WeakEquivalence i := by
  rw [Functor.map_comp] at hij hji
  exact (weakEquivalence_iff_localization_isIso i).2 ⟨(Q[M]).map j, hij, hji⟩

/-- A cylinder homotopy from the identity of `X` to an endomorphism `e`: two
sections of a common retraction, the first a weak equivalence, and a map out of
the cylinder restricting to the identity and to `e` on the two ends. -/
structure RetractionCylinderHomotopy {X : M} (e : X ⟶ X) where
  /-- The cylinder object. -/
  cyl : M
  /-- The first end. -/
  i₀ : X ⟶ cyl
  /-- The second end. -/
  i₁ : X ⟶ cyl
  /-- The common retraction. -/
  p : cyl ⟶ X
  i₀_p : i₀ ≫ p = 𝟙 X
  i₁_p : i₁ ≫ p = 𝟙 X
  weakEquivalence_i₀ : WeakEquivalence i₀
  /-- The homotopy. -/
  h : cyl ⟶ X
  i₀_h : i₀ ≫ h = 𝟙 X
  i₁_h : i₁ ≫ h = e

/-- A cylinder homotopy from the identity to `e` makes `e` the identity in the
homotopy category. -/
theorem RetractionCylinderHomotopy.localization_map_eq_id {X : M} {e : X ⟶ X}
    (H : RetractionCylinderHomotopy e) : (Q[M]).map e = 𝟙 _ := by
  have := H.weakEquivalence_i₀
  have k := localization_map_comp_eq_of_common_retraction H.i₀ H.i₁ H.p H.i₀_p H.i₁_p H.h
  rw [H.i₀_h, H.i₁_h, CategoryTheory.Functor.map_id] at k
  exact k.symm

/-- The final step of the proof of HTT Lemma A.3.6.17: if `j ≫ i` and `i ≫ j` are
joined to the identities by cylinder homotopies, then `i` is a weak equivalence. -/
theorem weakEquivalence_of_retractionCylinderHomotopies {X Y : M} (i : X ⟶ Y) (j : Y ⟶ X)
    (left : RetractionCylinderHomotopy (i ≫ j)) (right : RetractionCylinderHomotopy (j ≫ i)) :
    WeakEquivalence i :=
  weakEquivalence_of_localization_inverse i j left.localization_map_eq_id
    right.localization_map_eq_id

end HigherToposTheory
