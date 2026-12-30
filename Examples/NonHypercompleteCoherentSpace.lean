module

import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import HigherToposTheory.Chapter6.HypercompletionWhitehead
import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Whitehead's theorem fails for sheaves on a coherent space

1. Let `X` be the product of countably many copies of the three-point space of HTT Counterexample
   6.5.4.5. We check that `X` is coherent and that there is a morphism of sheaves of spaces on `X`
   which is not an equivalence although all its stalks are equivalences. The space is not
   Hausdorff, and the two open subsets on which the first coordinate is not `right`, or not `left`,
   cover `X` without being equal to `X`.
2. The free simplicial abelian group on the simplicial set `Δ[1]` is a Kan complex. The simplicial
   set `Δ[1]` is not one, since the edge from `0` to `1` has no inverse.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.NonHypercompleteCoherentSpace

open ThreePointSpace

/-- The product of the three-point spaces. -/
abbrev X : Type := Sequences.{0}

example : CompactSpace X ∧ PrespectralSpace X ∧ QuasiSeparatedSpace X :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `X` is not a Hausdorff space: the points `left, left, …` and `right, right, …` do not have
disjoint neighbourhoods. -/
example : ¬ T2Space X := fun _ ↦ by
  obtain ⟨U, V, hU, hV, hl, hr, h⟩ := t2_separation (X := X) (x := fun _ ↦ left)
    (y := fun _ ↦ right) fun h ↦ by cases congrFun h 0
  have key (W : Set X) (hW : IsOpen W) (s : X) (hs : s ∈ W) : (fun _ ↦ generic) ∈ W := by
    obtain ⟨I, w, hw, hI⟩ := isOpen_pi_iff.1 hW s hs
    exact hI fun i hi ↦ generic_mem_of_isOpen (hw i hi).1 (hw i hi).2
  exact Set.disjoint_left.1 h (key U hU _ hl) (key V hV _ hr)

/-- The two open subsets given by the first coordinate cover `X`, and `X` is not one of them. -/
example :
    let U : Set X := (fun s ↦ s 0) ⁻¹' {generic, left}
    let V : Set X := (fun s ↦ s 0) ⁻¹' {generic, right}
    IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧ U ≠ Set.univ ∧ V ≠ Set.univ := by
  refine ⟨isOpen_generic_left.preimage (continuous_apply 0),
    isOpen_generic_right.preimage (continuous_apply 0), Set.eq_univ_of_forall fun s ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · change s 0 ∈ ({generic, left} : Set ThreePointSpace) ∨
      s 0 ∈ ({generic, right} : Set ThreePointSpace)
    cases s 0
    exacts [.inl (.inl rfl), .inl (.inr rfl), .inr (.inr rfl)]
  · rcases Set.eq_univ_iff_forall.1 h fun _ ↦ right with h | h <;> cases h
  · rcases Set.eq_univ_iff_forall.1 h fun _ ↦ left with h | h <;> cases h

/-- There is a morphism of sheaves of spaces on `X` which is not an equivalence, but whose stalks at
all points of `X` are equivalences. -/
example : ∃ (F G : (sheavesOfSpace (ULift.{1} X) spaces.{0} : SSet.{1}) _⦋0⦌) (f : Edge F G),
    ¬ IsIso (homMk f) ∧ ∀ x, IsIso (homMk (f.map (pointOfSpace x).inverseImage)) := by
  by_contra h
  refine hypercompletion_sheavesOfSpace_sequences_ne_top.{0} (hypercompletion_eq_top_iff.2 ?_)
  intro f hf
  by_contra hne
  exact h ⟨_, _, Edge.mk' (yonedaEquiv f), hne, isNConnective_top_iff_forall_isIso_map.1 hf⟩

/-- The free simplicial abelian group on a simplicial set. -/
def free (K : SSet.{0}) : SSet.{0} where
  obj n := FreeAbelianGroup (K.obj n)
  map θ := TypeCat.ofHom (FreeAbelianGroup.map (K.map θ))
  map_id n := by
    ext x
    exact (congrArg (FreeAbelianGroup.map · x) (funext fun y ↦ by simp)).trans
      (FreeAbelianGroup.map_id_apply x)
  map_comp θ θ' := by
    ext x
    exact (congrArg (FreeAbelianGroup.map · x) (funext fun y ↦ by simp)).trans
      (FreeAbelianGroup.map_comp_apply x)

/-- The free simplicial abelian group on `Δ[1]` is a Kan complex. -/
example : (free Δ[1]).KanComplex :=
  let (n : SimplexCategoryᵒᵖ) : AddGroup ((free Δ[1]).obj n) :=
    inferInstanceAs (AddGroup (FreeAbelianGroup (Δ[1].obj n)))
  kanComplex_of_map_add fun _ a b ↦ map_add (FreeAbelianGroup.map _) a b

end HigherToposTheory.Examples.NonHypercompleteCoherentSpace
