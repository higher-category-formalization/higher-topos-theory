module

import HigherToposTheory.Chapter6.HomotopyGroupMaps
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# The map induced on homotopy groups by a morphism of spaces

Every morphism of spaces `f : x ⟶ y` induces a morphism `πₙ(x) ⟶ πₙ(y)` over `f`, carrying the
base point of `πₙ(x)` to the base point of `πₙ(y)`. It is the unique morphism compatible with the
square `x ^ Sⁿ ⟶ y ^ Sⁿ` over `f`, for every cone over `f` presenting that square.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.HomotopyGroupMaps

/-- A morphism of spaces induces a based map of homotopy groups over it. -/
theorem exists_spaces_homotopyGroupMap {x y : spaces.{u} _⦋0⦌} (f : Edge x y) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    haveI := isInfinityTopos_spaces.{u}.quasicategory_ambient
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t)
      (t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (b' : Edge (overcategoryVertex (Edge.id y)) t')
      (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) t) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t')),
      IsSphereHomotopyGroup n k b ∧ IsSphereHomotopyGroup n k b' ∧
        homotopyCategoryMap (ArrowsOver.ofSource f) (homMk b) ≫ ψ =
          homMk (identityArrowSquare f) ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk b') := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  obtain ⟨t, b, hb⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup x n k
  obtain ⟨t', b', hb'⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup y n k
  obtain ⟨c₀, c₁, hc₀, hc₁, hlim₁, σ, hσ, σ', -, -, h⟩ :=
    isInfinityTopos_spaces.{u}.exists_sphereHomotopyGroupMap f hb hb'
  exact ⟨t, b, t', b', _, hb, hb', h⟩

end HigherToposTheory.Examples.HomotopyGroupMaps
