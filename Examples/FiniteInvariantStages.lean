module

public import HigherToposTheory.Chapter7.FiniteInvariantStages
public import Mathlib.Algebra.Group.End

/-! An infinite continuous action which has two-point orbits but is not compact. -/

@[expose] public section
namespace HigherToposTheory.FiniteInvariantStages.Examples
open CategoryTheory Limits Set
abbrev H := Equiv.Perm Bool
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
local instance : Finite H :=
  Finite.of_injective (fun σ : H => (σ.toFun false,σ.toFun true)) (by
    intro σ τ h
    ext b
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)

def manyOrbits : SingleObj H ⥤ Type where
  obj _ := ℕ × Bool
  map σ := ↾fun p => (p.1, Equiv.toFun (show Equiv.Perm Bool from σ) p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def X : (discreteContinuous H).FullSubcategory := ⟨manyOrbits, by
  intro x
  let : TopologicalSpace (Carrier manyOrbits) := ⊥
  exact continuous_of_discreteTopology⟩

/-- The union is directed by finite *subactions*, not by individual orbits:
0 and 1 label different orbits, but both are in one finite invariant stage. -/
theorem two_orbits_one_stage :
    (¬ ∃ g : H, act manyOrbits g (0,false) = (1,false)) ∧
    ∃ s : Stage manyOrbits, (0,false) ∈ s.val ∧ (0,true) ∈ s.val ∧ (1,false) ∈ s.val ∧ (1,true) ∈ s.val := by
  constructor
  · rintro ⟨g,h⟩
    have : (0:ℕ) = 1 := congrArg Prod.fst h
    exact Nat.zero_ne_one this
  · let v : Set (Carrier manyOrbits) := {(0,false),(1,false)}
    have hv : v.Finite := (finite_singleton _).insert _
    let s := hull manyOrbits X.property v hv
    have h0 : (0,false) ∈ s.val := subset_hull manyOrbits X.property v hv (Or.inl rfl)
    have h1 : (1,false) ∈ s.val := subset_hull manyOrbits X.property v hv (Or.inr rfl)
    have swap (n : ℕ) (hn : (n,false) ∈ s.val) : (n,true) ∈ s.val := by
      have h := s.2.2 (Equiv.swap false true) _ hn
      change (n, Equiv.swap false true false) ∈ s.val at h
      simpa using h
    exact ⟨s,h0,swap 0 h0,h1,swap 1 h1⟩

/-- An explicit filtered colimit the covariant Hom of this infinite action
does not preserve; an abstract constancy/finite-action assumption would miss it. -/
theorem infinite_action_fails_its_presentation :
    ¬ PreservesColimit (continuousStages X) (coyoneda.obj (Opposite.op X)) := by
  intro hp
  let : Finite (Carrier X.obj) := finite_of_preserves_own_presentation X
  let : Finite (ℕ × Bool) := (inferInstance : Finite (Carrier X.obj))
  let : Finite ℕ := Finite.of_injective (fun n : ℕ => ((n,false) : Carrier X.obj))
    (fun _ _ h => congrArg Prod.fst h)
  exact not_finite ℕ
end HigherToposTheory.FiniteInvariantStages.Examples
