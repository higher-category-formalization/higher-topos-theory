module

public import HigherToposTheory.Chapter7.WielandFiniteCompactness
public import HigherToposTheory.Chapter7.WielandUnstableSquares

/-!
# Finite extension problems for graded square actions

On the Sullivan route to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the target of interest is the polynomial module over the field of two elements.
The equations also make sense without the Adem relations.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- A candidate value on each homogeneous element, with no laws imposed. -/
abbrev Assignment (N P : SquareAction) := ∀ n, N.grade n → P.grade n

/-- Indices for the individual equations defining an extension from `M` to `N`. -/
inductive Constraint (M N : SquareAction) where
  | add (n : ℕ) (x y : N.grade n)
  | smul (n : ℕ) (a : ZMod 2) (x : N.grade n)
  | sq (k n : ℕ) (x : N.grade n)
  | restrict (n : ℕ) (x : M.grade n)

variable {M N P : SquareAction}

/-- Interpret one equation for an assignment extending `f` along `i`. -/
def Constraint.Holds (c : Constraint M N) (i : M.Hom N) (f : M.Hom P)
    (v : Assignment N P) : Prop :=
  match c with
  | .add n x y => v n (x + y) = v n x + v n y
  | .smul n a x => v n (a • x) = a • v n x
  | .sq k n x => v (n + k) (N.sq k n x) = P.sq k n (v n x)
  | .restrict n x => v n (i.map n x) = f.map n x

/-- Each finite subsystem admits a single assignment satisfying all its equations.
The assignment may depend on the subsystem. -/
def FinitelySolvable (i : M.Hom N) (f : M.Hom P) : Prop :=
  ∀ t : Finset (Constraint M N), ∃ v : Assignment N P, ∀ c ∈ t, c.Holds i f v

private theorem holds_local (i : M.Hom N) (f : M.Hom P) (c : Constraint M N) :
    ∃ s : Finset (Σ n, N.grade n), ∀ v w : Assignment N P,
      (∀ j ∈ s, v j.1 j.2 = w j.1 j.2) → c.Holds i f v → c.Holds i f w := by
  classical
  cases c with
  | add n x y =>
    refine ⟨{⟨n, x + y⟩, ⟨n, x⟩, ⟨n, y⟩}, fun v w h => ?_⟩
    simp only [Constraint.Holds]
    rw [h ⟨n, x + y⟩ (by simp), h ⟨n, x⟩ (by simp), h ⟨n, y⟩ (by simp)]
    exact id
  | smul n a x =>
    refine ⟨{⟨n, a • x⟩, ⟨n, x⟩}, fun v w h => ?_⟩
    simp only [Constraint.Holds]
    rw [h ⟨n, a • x⟩ (by simp), h ⟨n, x⟩ (by simp)]
    exact id
  | sq k n x =>
    refine ⟨{⟨n + k, N.sq k n x⟩, ⟨n, x⟩}, fun v w h => ?_⟩
    simp only [Constraint.Holds]
    rw [h ⟨n + k, N.sq k n x⟩ (by simp), h ⟨n, x⟩ (by simp)]
    exact id
  | restrict n x =>
    refine ⟨{⟨n, i.map n x⟩}, fun v w h => ?_⟩
    simp only [Constraint.Holds]
    rw [h ⟨n, i.map n x⟩ (by simp)]
    exact id

/-- For a target with finite homogeneous pieces, solvability of every finite system
is equivalent to extension. Neither injectivity of `i` nor finite generation is needed. -/
theorem finitelySolvable_iff_exists_extension (i : M.Hom N) (f : M.Hom P)
    [∀ n, Finite (P.grade n)] :
    FinitelySolvable i f ↔ ∃ g : N.Hom P, ∀ n x, g.map n (i.map n x) = f.map n x := by
  constructor
  · intro sat
    obtain ⟨u, hu⟩ := finite_constraints (I := Σ n, N.grade n) (V := fun j => P.grade j.1)
      (fun c v => Constraint.Holds c i f (fun n x => v ⟨n, x⟩))
      (by
        intro c
        obtain ⟨s, hs⟩ := holds_local i f c
        exact ⟨s, fun v w => hs (fun n x => v ⟨n, x⟩) (fun n x => w ⟨n, x⟩)⟩)
      (by
        intro t
        obtain ⟨v, hv⟩ := sat t
        exact ⟨fun j => v j.1 j.2, hv⟩)
    let g : N.Hom P :=
      { map := fun n =>
          { toFun := fun x => u ⟨n, x⟩
            map_add' := fun x y => hu (.add n x y)
            map_smul' := fun a x => hu (.smul n a x) }
        comm_sq := fun k n x => hu (.sq k n x) }
    exact ⟨g, fun n x => hu (.restrict n x)⟩
  · rintro ⟨g, hg⟩ t
    refine ⟨fun n x => g.map n x, fun c _ => ?_⟩
    cases c with
    | add n x y => exact map_add (g.map n) x y
    | smul n a x => exact map_smul (g.map n) a x
    | sq k n x => exact g.comm_sq k n x
    | restrict n x => exact hg n x

end HigherToposTheory.WielandUnstableSquares
