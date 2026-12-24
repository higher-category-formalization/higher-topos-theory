module

import HigherToposTheory

/-!
# Examples for `ShapeMappingTests`

Non-vacuous consumer checks (through `module` and `import HigherToposTheory`) for:
1. All-degree evaluation of `pre`, `post`, and simplex operators on `family`, plus
   base-coordinate restoration by `sectionIso`.
2. Non-discrete Kan-complex witness `family ℝ ℝ`.
3. Non-trivial, non-connected homotopy equivalence `ℝ × Bool ≃ₕ Bool` recovered from
   the two-target `π₀` detector with `e.toFun = p` by `rfl`.
4. Sharpness counterexamples showing both detector hypotheses (surjectivity at the
   source homotopy type `A` and injectivity at the target homotopy type `B`) are
   necessary: `PUnit → Bool` satisfies surjectivity at `PUnit` but fails injectivity
   at `Bool`; `Bool → PUnit` satisfies injectivity at `PUnit` but fails surjectivity
   at `Bool`.
-/

open CategoryTheory Convexity Opposite SSet TopologicalSpace ContinuousMap
open HigherToposTheory HigherToposTheory.ShapeMappingTests
open scoped Simplicial

namespace HigherToposTheory.Examples.ShapeMappingTests

noncomputable section

/-! ### 1. All-degree simplex evaluation and section isomorphism -/

example {W X T S : Type} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace T] [TopologicalSpace S]
    {m n : SimplexCategory} (θ : m ⟶ n) (g : C(W, X)) (f : C(T, S))
    (s : FamilySimplex X T n) (w : W) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    toContinuousMap ((family W S).map θ.op (((post f).app (op n)) (((pre g).app (op n)) s)))
        (w, t) =
      f (s (g w, t.map θ)) :=
  rfl

example (V : Opens ℝ) (n : SimplexCategory)
    (s : RelativeSingularSimplex (productOver ℝ ℝ) V n)
    (z : V × StdSimplex ℝ (Fin (n.len + 1))) :
    (((sectionIso V).inv.app (op n)) (((sectionIso V).hom.app (op n)) s)).val z =
      ((z.1 : ℝ), (s.val z).2) :=
  rfl

/-! ### 2. Non-discrete Kan complex witness -/

example : (family ℝ ℝ).KanComplex :=
  family_kanComplex ℝ ℝ

/-! ### 3. Non-trivial, non-connected homotopy equivalence via two-target detector -/

private def projBool : C(ℝ × Bool, Bool) := ContinuousMap.snd

private def inclBool : C(Bool, ℝ × Bool) :=
  ⟨fun b ↦ (0, b), continuous_const.prodMk continuous_id⟩

private def projBoolHomotopyEquiv : ContinuousMap.HomotopyEquiv (ℝ × Bool) Bool where
  toFun := projBool
  invFun := inclBool
  left_inv := ⟨{
    toFun := fun z ↦ ((z.1 : ℝ) * z.2.1, z.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ by simp [inclBool, projBool]
    map_one_left := fun z ↦ by simp
  }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Bool)⟩

example :
    (∃ e : ContinuousMap.HomotopyEquiv (ℝ × Bool) Bool, e.toFun = projBool) ∧
      simplicialGeometricWeakEquivalences (pre (T := ℝ) projBool) := by
  refine ⟨?_, simplicialGeometricWeakEquivalences_pre_of_homotopyEquiv projBoolHomotopyEquiv⟩
  exact exists_homotopyEquiv_of_twoTargetPiZeroTest projBool
    projBoolHomotopyEquiv (ContinuousMap.HomotopyEquiv.refl Bool)
    (pre_bijective_mapπ₀_of_homotopyEquiv projBoolHomotopyEquiv).2
    (pre_bijective_mapπ₀_of_homotopyEquiv projBoolHomotopyEquiv).1

/-! ### 4. Sharpness: both detector hypotheses are needed -/

private def inclFalse : C(PUnit.{1}, Bool) := ⟨fun _ ↦ false, continuous_const⟩

private def collapseBool : C(Bool, PUnit.{1}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩

private theorem discrete_homotopic_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] {f g : C(A, B)} (h : f.Homotopic g) : f = g := by
  obtain ⟨H⟩ := h
  ext a
  have hc : Continuous (fun t : unitInterval ↦ H (t, a)) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have hconst : ∀ t : unitInterval, H (t, a) = H (0, a) :=
    fun t ↦ IsPreconnected.constant isPreconnected_univ (f := fun t : unitInterval ↦ H (t, a))
      hc.continuousOn trivial trivial
  have h1 := hconst 1
  rw [H.apply_one, H.apply_zero] at h1
  exact h1.symm

/-- For `PUnit → Bool`, `π₀`-precomposition at target `PUnit` is surjective,
but injectivity at target `Bool` fails. -/
example :
    Function.Surjective (SSet.mapπ₀ (pre (T := PUnit.{1}) inclFalse)) ∧
      ¬ Function.Injective (SSet.mapπ₀ (pre (T := Bool) inclFalse)) := by
  constructor
  · intro c
    obtain ⟨f, rfl⟩ := vertex_surj c
    refine ⟨π₀.mk (vertex (⟨fun _ ↦ PUnit.unit, continuous_const⟩ : C(Bool, PUnit.{1}))), ?_⟩
    rw [pre_vertex, vertex_iff]
    exact (show (⟨fun _ ↦ PUnit.unit, continuous_const⟩ : C(Bool, PUnit.{1})).comp inclFalse = f by
      ext x) ▸ ContinuousMap.Homotopic.refl _
  · intro hinj
    let idB : C(Bool, Bool) := ContinuousMap.id Bool
    let cF : C(Bool, Bool) := ⟨fun _ ↦ false, continuous_const⟩
    have heq : SSet.mapπ₀ (pre (T := Bool) inclFalse) (π₀.mk (vertex idB)) =
        SSet.mapπ₀ (pre (T := Bool) inclFalse) (π₀.mk (vertex cF)) := by
      rw [pre_vertex, pre_vertex, vertex_iff]
      exact (show idB.comp inclFalse = cF.comp inclFalse by ext x; rfl) ▸
        ContinuousMap.Homotopic.refl _
    have hht : idB.Homotopic cF := (vertex_iff idB cF).mp (hinj heq)
    have hfun : idB = cF := discrete_homotopic_eq hht
    have htrue := congrArg (fun k : C(Bool, Bool) ↦ k true) hfun
    exact Bool.false_ne_true htrue.symm

/-- For `Bool → PUnit`, `π₀`-precomposition at target `PUnit` is injective,
but surjectivity at target `Bool` fails. -/
example :
    Function.Injective (SSet.mapπ₀ (pre (T := PUnit.{1}) collapseBool)) ∧
      ¬ Function.Surjective (SSet.mapπ₀ (pre (T := Bool) collapseBool)) := by
  constructor
  · intro c₁ c₂ _
    obtain ⟨f₁, rfl⟩ := vertex_surj c₁
    obtain ⟨f₂, rfl⟩ := vertex_surj c₂
    rw [vertex_iff]
    exact (show f₁ = f₂ by ext x) ▸
      ContinuousMap.Homotopic.refl _
  · intro hsurj
    let idB : C(Bool, Bool) := ContinuousMap.id Bool
    obtain ⟨c, hc⟩ := hsurj (π₀.mk (vertex idB))
    obtain ⟨f, rfl⟩ := vertex_surj c
    have hht : (f.comp collapseBool).Homotopic idB := (vertex_iff _ _).mp hc
    have hfun : f.comp collapseBool = idB := discrete_homotopic_eq hht
    have hf := congrArg (fun k : C(Bool, Bool) ↦ k false) hfun
    have ht := congrArg (fun k : C(Bool, Bool) ↦ k true) hfun
    have : false = true := hf.symm.trans ht
    exact Bool.false_ne_true this

end

end HigherToposTheory.Examples.ShapeMappingTests
