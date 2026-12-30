module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SphereLiftCocone

/-!
# HTT Proposition 6.2.2.7

Let `C` be a small ∞-category with a Grothendieck topology `J`. Then the full subcategory
`Shv(C) ⊆ P(C)` of sheaves is a topological localization of `P(C)`, and `Shv(C)` is an ∞-topos.

The covering monomorphisms `U ⟶ j(c)` are monomorphisms (`isMonomorphism_monoOfSieve`), so their
higher sphere arrows admit base changes (`sphereBaseChange_of_isMonomorphism`), and the plus
construction inverts them (`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_sphereBaseChange`).
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem isMonomorphism_congr_edge {C : SSet.{u}} [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) (he : IsMonomorphism e) :
    IsMonomorphism e' := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst ha; subst hb
  rwa [show e' = e from Edge.ext h.symm]

/-- The covering monomorphisms of a Grothendieck topology admit sphere base changes. -/
theorem sphereBaseChange_of_mem_coveringMonos {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hi : i ∈ coveringMonos J) (n : ℕ) : SphereBaseChange i n := by
  obtain ⟨c, R, -, rfl⟩ := hi
  have hR : IsMonomorphism (coveringEdge (monoOfSieve R)) :=
    isMonomorphism_congr_edge (e := Edge.mk' (SSet.yonedaEquiv (monoOfSieve R)))
      (e' := coveringEdge (monoOfSieve R)) rfl (isMonomorphism_monoOfSieve R)
  exact sphereBaseChange_of_isMonomorphism _ hR n

/-- **HTT Proposition 6.2.2.7.** For a Grothendieck topology `J` on a small ∞-category `C`,
`Shv(C) ⊆ P(C)` is a topological localization and `Shv(C)` is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves {C : SSet.{u}}
    [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_sphereBaseChange J
    fun _ hi n ↦ sphereBaseChange_of_mem_coveringMonos J hi n

/-- **HTT Proposition 6.2.2.7**, the topological localization. -/
theorem isTopologicalReflectiveSubcategory_siteSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) :=
  (isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves J).1

/-- **HTT Proposition 6.2.2.7**, `Shv(C)` is an ∞-topos. -/
theorem isInfinityTopos_siteSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  (isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves J).2

end HigherToposTheory
