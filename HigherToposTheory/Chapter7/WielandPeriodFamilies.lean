module

public import HigherToposTheory.Chapter7.WielandPeriodAction
public import HigherToposTheory.Chapter7.WielandLoopTorsion
public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences

/-!
# Pointed families under restriction in the Wieland tower

For HTT Warning 7.2.2.31 (April 2017, printed p. 737), we use the fiber of
evaluation at zero in the compact-open mapping space of each period circle.
A `j`-cube in this fiber, constant on its boundary, transposes to a circle
in the space of generalized `j`-loops. The previous degree calculation then
kills this particular family, including when `j = 0`. No common exponent
for all classes is required.
-/

@[expose] public section

noncomputable section

open scoped Topology unitInterval

namespace HigherToposTheory.WielandProfiniteSite

variable {p m n j : ℕ} [Fact p.Prime] {K : Type*} [TopologicalSpace K] {x : K}

/-- The fiber at `x` of evaluation at zero, with the subspace topology. -/
abbrev basedPeriodLoops (p n : ℕ) (x : K) :=
  {f : C(wielandCircle p n, K) // f 0 = x}

/-- The basepoint of the evaluation fiber is the constant loop. -/
def constantPeriodLoop (p n : ℕ) (x : K) : basedPeriodLoops p n x :=
  ⟨ContinuousMap.const _ x, rfl⟩

/-- Precomposition with the period map preserves the evaluation fiber. -/
def basedPeriodRestriction (p : ℕ) [Fact p.Prime] (x : K) (h : n ≤ m) :
    C(basedPeriodLoops p n x, basedPeriodLoops p m x) := by
  let g : C(C(wielandCircle p n, K), C(wielandCircle p m, K)) :=
    ContinuousMap.compRightContinuousMap K (periodMap p h)
  have hg (f : basedPeriodLoops p n x) : g f.val 0 = x := by
    change f.val (periodMap p h 0) = x
    rw [periodMap_zero, f.property]
  exact ⟨fun f ↦ ⟨g f.val, hg f⟩, (g.continuous.comp continuous_subtype_val).subtype_mk hg⟩

@[simp] theorem basedPeriodRestriction_constant (h : n ≤ m) :
    basedPeriodRestriction p x h (constantPeriodLoop p n x) = constantPeriodLoop p m x := rfl

/-- Restriction at a fixed level is the identity. -/
theorem basedPeriodRestriction_refl :
    basedPeriodRestriction p x (le_refl n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro f
  apply Subtype.ext
  ext z
  exact congrArg f.val (circleProjection_refl n z)

/-- The restrictions on the fibers compose in the direction of increasing levels. -/
theorem basedPeriodRestriction_comp {l : ℕ} (h : n ≤ m) (g : m ≤ l) :
    (basedPeriodRestriction p x g).comp (basedPeriodRestriction p x h) =
      basedPeriodRestriction p x (h.trans g) := by
  apply ContinuousMap.ext
  intro f
  apply Subtype.ext
  ext z
  exact congrArg f.val (circleProjection_comp h g z)

private def transposeFamily (a : GenLoop (Fin j) _ (constantPeriodLoop p n x)) :
    C(wielandCircle p n, GenLoop (Fin j) K x) := by
  let : Fact (0 < (p : ℝ) ^ n) := ⟨wielandCircle_period_pos (p := p) n⟩
  let b : C(wielandCircle p n × (Fin j → I), K) :=
    ⟨fun z ↦ (a z.2).1 z.1, by fun_prop⟩
  have hb (z : wielandCircle p n) : b.curry z ∈ GenLoop (Fin j) K x := by
    intro y hy
    change (a y).1 z = x
    rw [GenLoop.boundary a y hy]
    rfl
  exact ⟨fun z ↦ ⟨b.curry z, hb z⟩, b.curry.continuous.subtype_mk hb⟩

private theorem transposeFamily_zero (a : GenLoop (Fin j) _ (constantPeriodLoop p n x)) :
    transposeFamily a 0 = GenLoop.const :=
  GenLoop.ext _ _ fun y ↦ (a y).2

private theorem family_homotopic_of_transpose
    (a : GenLoop (Fin j) _ (constantPeriodLoop p n x)) (h : n ≤ m)
    (H : ((transposeFamily a).comp (periodMap p h)).HomotopicRel
      (ContinuousMap.const _ GenLoop.const) {0}) :
    GenLoop.Homotopic (postcomposeGenLoop (basedPeriodRestriction p x h) a)
      GenLoop.const := by
  obtain ⟨H⟩ := H
  let F : C((I × (Fin j → I)) × wielandCircle p m, K) :=
    ⟨fun z ↦ H (z.1.1, z.2) z.1.2, by fun_prop⟩
  have hF (z : I × (Fin j → I)) : F.curry z 0 = x := by
    change H (z.1, 0) z.2 = x
    rw [H.eq_snd _ (Set.mem_singleton _)]
    rfl
  refine ⟨{ toFun := fun z ↦ ⟨F.curry z, hF z⟩
            continuous_toFun := F.curry.continuous.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro y
    apply Subtype.ext
    ext z
    exact congrArg (fun b : GenLoop (Fin j) K x ↦ b y) (H.apply_zero z)
  · intro y
    apply Subtype.ext
    ext z
    exact congrArg (fun b : GenLoop (Fin j) K x ↦ b y) (H.apply_one z)
  · intro t y hy
    apply Subtype.ext
    ext z
    change H (t, z) y = (a y).1 (periodMap p h z)
    rw [GenLoop.boundary (H (t, z)) y hy, GenLoop.boundary a y hy]
    rfl

/-- If each class in degree `j+1` of the coefficient space has p-power order,
each pointed family of dimension `j` is nullhomotopic after a possibly
family-dependent number of period restrictions. -/
theorem basedPeriodRestriction_eventually_homotopic_const
    (ht : ∀ γ : π_ (j + 1) K x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (a : GenLoop (Fin j) _ (constantPeriodLoop p n x)) :
    ∃ k : ℕ, GenLoop.Homotopic
      (postcomposeGenLoop (basedPeriodRestriction p x (Nat.le_add_right n k)) a)
      GenLoop.const := by
  have ht' := fundamentalGroup_genLoop_pPowerTorsion ht
  rw [← transposeFamily_zero a] at ht'
  obtain ⟨k, hk⟩ := ht' (FundamentalGroup.map (transposeFamily a) 0
    (positiveCircleClass ((p : ℝ) ^ n)))
  have H := periodMap_homotopicRel_const (transposeFamily a) k hk
  rw [transposeFamily_zero a] at H
  exact ⟨k, family_homotopic_of_transpose a _ H⟩

/-- Every class in positive degree eventually vanishes under the actual
induced homomorphism of the compact-open evaluation fibers. -/
theorem basedPeriodRestriction_eventually_one
    (ht : ∀ γ : π_ (j + 2) K x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (a : π_ (j + 1) _ (constantPeriodLoop p n x)) :
    ∃ k : ℕ, homotopyGroupMap (basedPeriodRestriction p x (Nat.le_add_right n k))
      (constantPeriodLoop p n x) j a = 1 := by
  induction a using Quotient.inductionOn with
  | _ b =>
    obtain ⟨k, hk⟩ := basedPeriodRestriction_eventually_homotopic_const ht b
    exact ⟨k, Quotient.sound hk⟩

/-- In degree zero, each path component
eventually maps to the component of the constant loop. -/
theorem basedPeriodRestriction_eventually_constant_component
    (ht : ∀ γ : π_ 1 K x, ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (a : ZerothHomotopy (basedPeriodLoops p n x)) :
    ∃ k : ℕ, zerothHomotopyMap (basedPeriodRestriction p x (Nat.le_add_right n k)) a =
      ZerothHomotopy.mk (constantPeriodLoop p (n + k) x) := by
  induction a with
  | mk f =>
    let b : GenLoop (Fin 0) _ (constantPeriodLoop p n x) :=
      ⟨ContinuousMap.const _ f, fun _ ⟨i, _⟩ ↦ Fin.elim0 i⟩
    obtain ⟨k, ⟨H⟩⟩ := basedPeriodRestriction_eventually_homotopic_const (j := 0) ht b
    exact ⟨k, ZerothHomotopy.sound (H.toHomotopy.evalAt (fun i ↦ Fin.elim0 i))⟩

end HigherToposTheory.WielandProfiniteSite
