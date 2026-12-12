module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Connected.PathConnected

/-!
# Weak homotopy equivalences of spaces

HTT Definition 1.1.3.4. Use path components in degree zero and the
homomorphism induced by the given continuous map at every source point
in each positive degree. No global base point is needed.
-/

@[expose] public section

open scoped Topology unitInterval

universe u v

namespace HigherToposTheory

noncomputable section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The induced map on path components. -/
def zerothHomotopyMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.mk (f x))
    (fun _ _ p ↦ Quotient.sound (Joined.map ⟨p⟩ f.continuous))

@[simp]
theorem zerothHomotopyMap_mk (f : C(X, Y)) (x : X) :
    zerothHomotopyMap f (.mk x) = .mk (f x) := rfl

@[simp]
theorem zerothHomotopyMap_id (a : ZerothHomotopy X) :
    zerothHomotopyMap (ContinuousMap.id X) a = a := by
  induction a with
  | mk x => rfl

/-- Postcomposition takes the boundary value of a cube from x to f(x). -/
def postcomposeGenLoop {N : Type*} (f : C(X, Y)) {x : X} (p : GenLoop N X x) :
    GenLoop N Y (f x) :=
  ⟨f.comp p.val, fun t ht ↦ congrArg f (GenLoop.boundary p t ht)⟩

@[simp]
theorem postcomposeGenLoop_apply {N : Type*} (f : C(X, Y)) {x : X} (p : GenLoop N X x)
    (t : N → I) : postcomposeGenLoop f p t = f (p t) := rfl

theorem postcomposeGenLoop_transAt {N : Type*} [DecidableEq N] (f : C(X, Y))
    {x : X} (i : N) (p q : GenLoop N X x) :
    postcomposeGenLoop f (GenLoop.transAt i p q) =
      GenLoop.transAt i (postcomposeGenLoop f p) (postcomposeGenLoop f q) := by
  apply GenLoop.ext
  intro t
  simp only [postcomposeGenLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl

/-- The map induced on the homotopy group of cubes in degree n + 1. -/
def homotopyGroupMap (f : C(X, Y)) (x : X) (n : ℕ) :
    π_ (n + 1) X x →* π_ (n + 1) Y (f x) :=
  let m : π_ (n + 1) X x → π_ (n + 1) Y (f x) :=
    Quotient.map (postcomposeGenLoop f)
      (fun _ _ h ↦ ContinuousMap.HomotopicRel.comp_continuousMap h f)
  { toFun := m
    map_one' := rfl
    map_mul' := by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro p q
      -- Mathlib's product of [p] and [q] traverses q first.
      let i : Fin (n + 1) := 0
      refine (congrArg m (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans ?_
      refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)
        (p := postcomposeGenLoop f p) (q := postcomposeGenLoop f q)).symm
      exact congrArg (fun r : GenLoop (Fin (n + 1)) Y (f x) ↦
        (⟦r⟧ : π_ (n + 1) Y (f x))) (postcomposeGenLoop_transAt f i q p) }

@[simp]
theorem homotopyGroupMap_mk (f : C(X, Y)) (x : X) (n : ℕ) (p : GenLoop (Fin (n + 1)) X x) :
    homotopyGroupMap f x n ⟦p⟧ = ⟦postcomposeGenLoop f p⟧ := rfl

@[simp]
theorem homotopyGroupMap_id (x : X) (n : ℕ) (a : π_ (n + 1) X x) :
    homotopyGroupMap (ContinuousMap.id X) x n a = a := by
  obtain ⟨p⟩ := a
  rfl

/-- HTT Definition 1.1.3.4. Bijectivity of a group homomorphism is equivalent
to its invertibility, with the same forward map. -/
def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (zerothHomotopyMap f) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (homotopyGroupMap f x n)

/-- The group isomorphism whose forward map is the induced homomorphism. -/
def IsWeakHomotopyEquivalence.groupIso {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f)
    (x : X) (n : ℕ) : π_ (n + 1) X x ≃* π_ (n + 1) Y (f x) :=
  MulEquiv.ofBijective _ (hf.2 x n)

theorem isWeakHomotopyEquivalence_id (X : Type u) [TopologicalSpace X] :
    IsWeakHomotopyEquivalence (ContinuousMap.id X) := by
  constructor
  · exact (show zerothHomotopyMap (ContinuousMap.id X) = id from
      funext zerothHomotopyMap_id).symm ▸ Function.bijective_id
  · intro x n
    show Function.Bijective (⇑(homotopyGroupMap (ContinuousMap.id X) x n))
    rw [show ⇑(homotopyGroupMap (ContinuousMap.id X) x n) = id from
      funext (homotopyGroupMap_id x n)]
    exact Function.bijective_id

end

end HigherToposTheory
