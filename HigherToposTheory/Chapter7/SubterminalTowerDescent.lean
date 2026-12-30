module

public import HigherToposTheory.Chapter7.TopologicalTowerProducts
public import Mathlib.Topology.Sets.Opens

/-!
# Descent of opens along an increasing tower

The open-set criterion underlying subterminal descent in
[HTT Proposition 7.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728).
For a covering increasing sequence of subspaces, an arbitrary compatible
family of opens has a unique possible underlying subset in the ambient space.
It is effective precisely when that subset is open. The restriction map is an
order isomorphism exactly when the original inclusions exhibit the final
topology. No closedness or separation assumptions are needed here.

Adapted from Yonoha's native proof handoff on
[Hub #3861](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3861#issuecomment-7982988508),
using Mathlib's bundled opens and inverse images.
-/

public section

universe u

namespace HigherToposTheory.TopologicalTowerProducts.Subterminal

open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits

variable {X : Type u} [TopologicalSpace X]
variable (A : ℕ → Set X) (hA : Monotone A)

/-- A family of stage opens compatible under every stage inclusion. The order
is stagewise inclusion. -/
abbrev Family := { f : ∀ n, Opens (A n) //
  ∀ n m (h : n ≤ m) (x : A n), Set.inclusion (hA h) x ∈ f m ↔ x ∈ f n }

/-- Restrict an ambient open along the actual inclusions. -/
@[expose]
def restriction (U : Opens X) : Family A hA :=
  ⟨fun _ => Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ U, fun _ _ _ _ => Iff.rfl⟩

@[simp]
theorem restriction_apply (U : Opens X) (n : ℕ) :
    (restriction A hA U).1 n = Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ U :=
  rfl

/-- The compatibility is precisely equality after inverse image. -/
theorem family_comap_eq (f : Family A hA) (n m : ℕ) (h : n ≤ m) :
    Opens.comap ⟨Set.inclusion (hA h), continuous_inclusion _⟩ (f.1 m) = f.1 n :=
  Opens.ext (Set.ext (f.2 n m h))

/-- The union in the ambient space of the images of the stage opens. -/
@[expose]
def support (f : Family A hA) : Set X :=
  {x | ∃ (n : ℕ) (hn : x ∈ A n), ⟨x, hn⟩ ∈ f.1 n}

@[simp]
theorem support_on_stage (f : Family A hA) (n : ℕ) (x : A n) :
    (x : X) ∈ support A hA f ↔ x ∈ f.1 n := by
  constructor
  · rintro ⟨m, hm, hy⟩
    let k := max n m
    have e : Set.inclusion (hA (le_max_right n m)) (⟨(x : X), hm⟩ : A m) =
        Set.inclusion (hA (le_max_left n m)) x := Subtype.ext rfl
    have hk := (f.2 m k (le_max_right n m) ⟨_, hm⟩).2 hy
    rw [e] at hk
    exact (f.2 n k (le_max_left n m) x).1 hk
  · exact fun hx => ⟨n, x.property, hx⟩

theorem support_restriction (hc : (⋃ n, A n) = univ) (U : Opens X) :
    support A hA (restriction A hA U) = (U : Set X) := by
  ext x
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ n, A n)
  exact support_on_stage A hA _ n ⟨x, hn⟩

theorem restrict_injective (hc : (⋃ n, A n) = univ) :
    Function.Injective (restriction A hA) := by
  intro U V h
  apply Opens.ext
  rw [← support_restriction A hA hc U, ← support_restriction A hA hc V, h]

/-- A compatible family comes from an ambient open precisely when its
underlying subset is open. -/
theorem support_isOpen_iff_lifts (hc : (⋃ n, A n) = univ) (f : Family A hA) :
    IsOpen (support A hA f) ↔ ∃ U, restriction A hA U = f := by
  constructor
  · intro ho
    refine ⟨⟨support A hA f, ho⟩, Subtype.ext ?_⟩
    funext n
    exact Opens.ext (Set.ext (support_on_stage A hA f n))
  · rintro ⟨U, rfl⟩
    rw [support_restriction A hA hc U]
    exact U.isOpen

/-- Surjectivity of restriction detects the final topology of the covering
inclusions. -/
theorem restrict_surjective_iff_final (hc : (⋃ n, A n) = univ) :
    Function.Surjective (restriction A hA) ↔
      ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (A n)) := by
  constructor
  · intro hs U
    refine ⟨fun ho _ => ho.preimage continuous_subtype_val, fun h => ?_⟩
    let f : Family A hA :=
      ⟨fun n => ⟨Subtype.val ⁻¹' U, h n⟩, fun _ _ _ _ => Iff.rfl⟩
    have e : support A hA f = U := by
      ext x
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ n, A n)
      exact support_on_stage A hA f n ⟨x, hn⟩
    rw [← e]
    exact (support_isOpen_iff_lifts A hA hc f).2 (hs f)
  · intro h f
    apply (support_isOpen_iff_lifts A hA hc f).1
    apply (h _).2
    intro n
    have e : (Subtype.val ⁻¹' support A hA f : Set (A n)) = (f.1 n : Set (A n)) :=
      Set.ext (support_on_stage A hA f n)
    rw [e]
    exact (f.1 n).isOpen

theorem restriction_order_iff (hc : (⋃ n, A n) = univ) (U V : Opens X) :
    restriction A hA U ≤ restriction A hA V ↔ U ≤ V := by
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ n, A n)
    exact h n (show (⟨x, hn⟩ : A n) ∈ (restriction A hA U).1 n from hx)
  · intro h n x hx
    exact h hx

/-- Restriction is an order isomorphism under the covering and final topology
hypotheses of the original topological colimit. -/
@[expose]

noncomputable def restrictionOrderIso (hc : (⋃ n, A n) = univ)
    (ht : ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (A n))) :
    Opens X ≃o Family A hA where
  toEquiv := Equiv.ofBijective _ ⟨restrict_injective A hA hc,
    (restrict_surjective_iff_final A hA hc).2 ht⟩
  map_rel_iff' := restriction_order_iff A hA hc _ _

@[simp]
theorem restrictionOrderIso_apply (hc : (⋃ n, A n) = univ)
    (ht : ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (A n)))
    (U : Opens X) : restrictionOrderIso A hA hc ht U = restriction A hA U :=
  rfl

/-- Bijective open-set restriction detects the colimit property of the original
Book cocone (HTT Remark 7.1.5.9). -/
theorem restrict_bijective_iff_book_colimit (hc : (⋃ n, A n) = univ) :
    Function.Bijective (restriction A hA) ↔ Nonempty (IsColimit (subsetTowerCocone A hA)) := by
  rw [subsetTowerCocone_isColimit_iff, and_iff_right hc, ← restrict_surjective_iff_final A hA hc]
  exact ⟨And.right, fun h => ⟨restrict_injective A hA hc, h⟩⟩

/-- The actual restriction map is an order isomorphism exactly when the
original Book cocone is a topological colimit. -/
theorem exists_restrictionOrderIso_iff_book_colimit (hc : (⋃ n, A n) = univ) :
    (∃ e : Opens X ≃o Family A hA, ∀ U, e U = restriction A hA U) ↔
      Nonempty (IsColimit (subsetTowerCocone A hA)) := by
  rw [← restrict_bijective_iff_book_colimit A hA hc]
  constructor
  · rintro ⟨e, he⟩
    have heq : (e : Opens X → Family A hA) = restriction A hA := funext he
    rw [← heq]
    exact e.bijective
  · intro h
    exact ⟨restrictionOrderIso A hA hc ((restrict_surjective_iff_final A hA hc).1 h.2),
      fun _ => rfl⟩

end HigherToposTheory.TopologicalTowerProducts.Subterminal
