module

public import HigherToposTheory.Chapter7.WielandFreeModule
import HigherToposTheory.Chapter7.BrownGitlerDetection
import HigherToposTheory.Chapter7.CyclicNervePolynomial

/-!
# Induction on free unstable modules

For the Sullivan argument in HTT Warning 7.2.2.31, this reduces realization of
a homogeneous vector to the generators, zero, addition and Steenrod squares.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A graded predicate closed under addition and squares and containing zero and
the generators holds everywhere. The indexing type can be empty or infinite,
and different generators may have the same degree. -/
theorem freeOn_induction {ι : Type} (d : ι → ℕ) (P : ∀ k, (freeOn d).grade k → Prop)
    (zero : ∀ k, P k 0)
    (add : ∀ k x y, P k x → P k y → P k (x + y))
    (sq : ∀ i k x, P k x → P (k + i) ((freeOn d).sq i k x))
    (gen : ∀ i, P (d i) (freeGen d i)) :
    ∀ k v, P k v := by
  let S (k : ℕ) : Submodule (ZMod 2) ((freeOn d).grade k) := {
    carrier := {x | P k x}
    zero_mem' := zero k
    add_mem' := fun hx hy => add k _ _ hx hy
    smul_mem' := by
      intro a x hx
      rcases ClassifyingSteenrod.zmod2_eq_zero_or_one a with rfl | rfl
      · rw [zero_smul]
        exact zero k
      · rw [one_smul]
        exact hx }
  let A : SquareAction := {
    grade k := S k
    sq i k := ((freeOn d).sq i k).restrict (fun x hx => sq i k x hx)
    sq_zero k x := Subtype.ext ((freeOn d).sq_zero k x.val)
    unstable h x := Subtype.ext ((freeOn d).unstable h x.val) }
  let incl : A.Hom (freeOn d).toSquareAction :=
    ⟨fun k => (S k).subtype, fun _ _ _ => rfl⟩
  let M : UnstableModule :=
    ⟨A, reflectAdem (N := freeOn d) incl (fun k => (S k).subtype_injective)⟩
  -- The extension into the submodule is a section of its inclusion.
  let gens : ∀ i, M.grade (d i) := fun i => ⟨freeGen d i, gen i⟩
  let lift := freeLift d M gens
  let idMap : (freeOn d).Hom (freeOn d) := ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩
  intro k v
  have hv : (lift.map k v).val = v :=
    free_ext d (freeOn d) (BrownGitler.precomp (N := M) (J := freeOn d) lift incl) idMap
      (fun i => congrArg (incl.map (d i)) (freeLift_gen d M gens i)) k v
  rw [← hv]
  exact (lift.map k v).property

end HigherToposTheory.WielandTower
