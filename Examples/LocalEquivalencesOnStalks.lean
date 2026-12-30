module

import HigherToposTheory.Chapter6.LocalModelStructure.Stalks
import Mathlib.CategoryTheory.Sites.Point.Presheaf
import Mathlib.Topology.Sheaves.Points
import Mathlib.Topology.Separation.Basic

/-!
# Local equivalences tested on stalks (HTT Remark 6.5.2.2)

1. For simplicial presheaves on a topological space `X`, a map is a local equivalence iff it is a
   weak homotopy equivalence on the stalks at the points `x ∈ X`.
2. For the topology in which only the maximal sieves cover, every object is a point, the stalk is
   the value at this object, and the local equivalences are the sectionwise weak homotopy
   equivalences.
3. On a T₁ space `X` with at least two points, the simplicial presheaf with value `∅` on `X` and
   `Δ⁰` on the other open sets maps to the constant presheaf `Δ⁰`. This is a weak homotopy
   equivalence on all stalks, but not on the sections over `X`.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.LocalModelStructure
open scoped Simplicial

namespace HigherToposTheoryExamples.LocalEquivalencesOnStalks

universe u

/-! ### Topological spaces -/

/-- On a topological space `X`, the stalks at the points `x ∈ X` suffice. -/
theorem isLocalEquivalence_opens_iff {X : Type u} [TopologicalSpace X]
    {F G : (Opens X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    IsLocalEquivalence (Opens.grothendieckTopology X) f ↔
      ∀ x : X, simplicialGeometricWeakEquivalences
        ((Opens.pointGrothendieckTopology x).presheafFiber.map f) := by
  rw [isLocalEquivalence_iff_of_isConservativeFamilyOfPoints f
    (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X)]
  exact ⟨fun h x ↦ h _ ⟨x⟩, by rintro h _ ⟨x⟩; exact h x⟩

/-! ### The topology without nontrivial coverings -/

/-- For the smallest topology, the local equivalences are the sectionwise weak homotopy
equivalences. -/
theorem isLocalEquivalence_bot_iff {C : Type u} [SmallCategory C] {F G : Cᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ G) :
    IsLocalEquivalence (⊥ : GrothendieckTopology C) f ↔
      ∀ X : C, simplicialGeometricWeakEquivalences (f.app (op X)) := by
  have e (X : C) := simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso
      (GrothendieckTopology.pointBotPresheafFiberIso.{u} X SSet.{u})).app (Arrow.mk f))
  rw [isLocalEquivalence_iff_of_isConservativeFamilyOfPoints f
    (GrothendieckTopology.isConservative_pointsBot.{u} C)]
  exact ⟨fun h X ↦ (e X).1 (h _ ⟨X⟩), by rintro h _ ⟨X⟩; exact (e X).2 (h X)⟩

/-! ### A local equivalence that is not a sectionwise weak homotopy equivalence -/

/-- A map that is an isomorphism on the members of a covering of every object is a local
equivalence. -/
theorem isLocalEquivalence_of_isIso_on_covering {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    (h : ∀ X, ∃ S ∈ J X, ∀ ⦃Y⦄ (g : Y ⟶ X), S g → IsIso (f.app (op Y))) :
    IsLocalEquivalence J f := by
  intro X n a b hab
  obtain ⟨S, hS, hf⟩ := h X
  refine ⟨S.arrows, by rwa [Sieve.generate_sieve], fun Y g hg ↦ ?_⟩
  have := hf g hg
  refine ⟨(b ≫ toTop.map (G.map g.op)) ≫ toTop.map (inv (f.app (op Y))), ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, hab, Category.assoc, Category.assoc,
      ← toTop.map_comp_assoc, ← f.naturality, ← toTop.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, ← toTop.map_comp, IsIso.inv_hom_id, toTop.map_id, Category.comp_id]
    exact .refl _

variable (X : Type u) [TopologicalSpace X]

/-- The presheaf with value `Δ⁰` on the open sets `U ≠ X`, and `∅` on `X`. -/
abbrev properOpens : (Opens X)ᵒᵖ ⥤ SSet.{u} :=
  { obj U := ULift.{u} (PLift (U.unop ≠ ⊤))
    map g := TypeCat.ofHom fun h ↦ ⟨⟨fun e ↦ h.down.down (top_le_iff.1 (e ▸ leOfHom g.unop))⟩⟩ } ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- The map to the constant presheaf `Δ⁰`. -/
abbrev properOpensMap : properOpens X ⟶ (Functor.const _).obj PUnit.{u + 1} ⋙
    Functor.const SimplexCategoryᵒᵖ :=
  Functor.whiskerRight { app _ := TypeCat.ofHom fun _ ↦ PUnit.unit } _

theorem weakEquivalence_stalks_properOpensMap [T1Space X] [Nontrivial X] (x : X) :
    simplicialGeometricWeakEquivalences
      ((Opens.pointGrothendieckTopology x).presheafFiber.map (properOpensMap X)) := by
  refine (isLocalEquivalence_opens_iff _).1 (isLocalEquivalence_of_isIso_on_covering _ ?_) x
  intro U
  refine ⟨{ arrows V _ := V ≠ ⊤
            downward_closed {V W} _ hV g e := hV (top_le_iff.1 (e ▸ leOfHom g)) }, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := exists_ne x
    refine ⟨U ⊓ ⟨{z}ᶜ, isOpen_compl_singleton⟩, homOfLE inf_le_left, ?_, hx, hz.symm⟩
    intro e
    have : z ∈ U ⊓ ⟨{z}ᶜ, isOpen_compl_singleton⟩ := e ▸ Opens.mem_top z
    exact this.2 rfl
  · intro V _ (hV : V ≠ ⊤)
    have : IsIso (TypeCat.ofHom fun _ : ULift.{u} (PLift (V ≠ ⊤)) ↦ PUnit.unit.{u + 1}) :=
      (isIso_iff_bijective _).2
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨⟨⟨hV⟩⟩, rfl⟩⟩
    exact inferInstanceAs (IsIso ((Functor.const SimplexCategoryᵒᵖ).map
      (TypeCat.ofHom fun _ : ULift.{u} (PLift (V ≠ ⊤)) ↦ PUnit.unit.{u + 1})))

theorem not_weakEquivalence_sections_properOpensMap :
    ¬ simplicialGeometricWeakEquivalences ((properOpensMap X).app (op ⊤)) := by
  intro h
  have := simplicialGeometricWeakEquivalences_invertedBy_components _ h
  obtain ⟨a, -⟩ := ((isIso_iff_bijective _).1 this).2 (π₀.mk (X := (((Functor.const _).obj
    PUnit.{u + 1} ⋙ Functor.const SimplexCategoryᵒᵖ : (Opens X)ᵒᵖ ⥤ SSet.{u}).obj (op ⊤)))
      PUnit.unit)
  induction a using π₀.rec with
  | mk a => exact a.down.down rfl

end HigherToposTheoryExamples.LocalEquivalencesOnStalks
