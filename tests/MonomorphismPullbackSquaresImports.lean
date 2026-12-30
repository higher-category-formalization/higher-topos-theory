module

import HigherToposTheory.Chapter7.CoherentNerveMonomorphisms
import HigherToposTheory.Chapter7.MonomorphismPullbackSquares
import HigherToposTheory.Chapter7.RTopMonomorphisms

/-!
A `module` import of the three modules on monomorphisms of ∞-categories gives their statements. The
criterion for pullback squares applies to a square whose lower side is an equivalence.
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsTruncatedObject.isFinal_of_forall_nonempty_edge,
    ``IsSquareWithSides.isPullbackSquare_iff_of_isMonomorphism,
    ``IsPCartesianEdge.isMonomorphism, ``isMonomorphism_of_coherentNerveEdgeOfPoint,
    ``isMonomorphism_of_map_subcomplex_ι, ``catInfinity.isMonomorphism_of_mono_of_isofibration,
    ``ProperGeometricMorphisms.mem_rTop_of_vertices_of_edges,
    ``ProperGeometricMorphisms.isMonomorphism_of_geometricMorphismEdge]

/-- A square with two parallel monomorphisms and two parallel equivalences is a pullback. -/
example {C : SSet.{u}} [C.Quasicategory] {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsSquareWithSides s xa xb ac bc) (hxb : IsMonomorphism xb) (hac : IsMonomorphism ac)
    (w : homMk xa ≫ homMk ac = homMk xb ≫ homMk bc) (h : ∀ {z : C _⦋0⦌} (za : Edge z a),
      ∃ k : Edge z x, homMk k ≫ homMk xa = homMk za) [IsIso (homMk bc)] : IsPullbackSquare s :=
  (hs.isPullbackSquare_iff_of_isMonomorphism hxb hac).2 fun za zb hz ↦ by
    obtain ⟨k, hk⟩ := h za
    refine ⟨k, ?_⟩
    rw [← cancel_mono (homMk bc), Category.assoc, ← w, ← Category.assoc, hk, hz]
