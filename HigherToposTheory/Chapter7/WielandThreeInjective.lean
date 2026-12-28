module

public import HigherToposTheory.Chapter7.WielandUnaryInjectivity
public import HigherToposTheory.Chapter7.WielandFundamentalSquare
import HigherToposTheory.Chapter7.WielandTetraRank
public import HigherToposTheory.Chapter7.WielandThreeSquare
import HigherToposTheory.Chapter7.WielandOneSquareNonzero
import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# The first above-generator suspension kernel

For HTT Warning 7.2.2.31, the tetrahedron calculation leaves at most one
nonzero class in degree three on the degree-two space. Its suspension is
detected by the all-one triangle on the degree-one space.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => PointH (z 2) 3
local notation "s" => pointSqLinear (z 2) 1 2 (pointRep (z 2) (𝟙 (EM 2)) rfl)

/-- There are at most two pointed classes, and the first square realizes
the nonzero one. -/
theorem three_alternative (a : V) : a = 0 ∨ a = s := by
  have hn : (s : V) ≠ 0 := by
    intro h
    apply one_square_nonzero
    rw [← three_square_suspends, h, map_zero]
  generalize (s : V) = b at hn ⊢
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  have hg : g.map ≠ emZero 3 := by
    intro h
    have he : g = RelativeMorphism.ofSimplex₀ (emZero 3) _ _ rfl := RelativeMorphism.ext h
    apply hn
    rw [he]
    exact pointRep_zero _ _
  rcases tetra_alternative f.map g.map hg with h | h
  · have he : f = RelativeMorphism.ofSimplex₀ (emZero 3) _ _ rfl := RelativeMorphism.ext h
    rw [he]
    exact Or.inl (pointRep_zero _ _)
  · have he : f = g := RelativeMorphism.ext h
    rw [he]
    exact Or.inr rfl

/-- The square words already span this group without any general kernel hypothesis. -/
theorem three_square_classification (a : V) : UnarySquareSpan 2 3 a := by
  rcases three_alternative a with rfl | rfl
  · exact .zero _
  · exact three_square_span

/-- Suspension detects the degree-three pointed classes on the second coordinate. -/
theorem three_injective : Function.Injective (unarySuspension 1 2) := by
  intro a b h
  have hz : unarySuspension 1 2 (a-b) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  rcases three_alternative (a-b) with e | e
  · exact e
  rw [e, three_square_suspends] at hz
  exact (one_square_nonzero hz).elim

/-- The reverse kernel inclusion at the first index above the generator. -/
theorem three_kernel (a : V) (ha : unarySuspension 1 2 a = 0) :
    UnaryDecomposable 2 3 a :=
  (unary_injective_range (n := 1) (k := 2) (by decide)).mpr three_injective a ha

end HigherToposTheory.WielandTower
