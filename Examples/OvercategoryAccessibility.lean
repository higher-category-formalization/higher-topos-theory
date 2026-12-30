import HigherToposTheory.Chapter6.OvercategoryAccessibility
import Examples.LiteralAccessibility

/-!
# Overcategories of infinite diagrams

* The ∞-category of the finite subsets of `ℕ` is accessible and does not have small colimits, so it
  is not presentable. For the infinite discrete diagram of the sets `{0, n + 1}`, HTT Corollary
  5.4.6.7 shows that the overcategory is accessible. Its objects are those over `∅` and over `{0}`,
  the common subsets of all `{0, n + 1}`.
* For a sequence of spaces, that is, a diagram indexed by the infinite discrete simplicial set `ℕ`,
  the overcategory is `ℵ₀`-accessible, although `ℕ` is not `ℵ₀`-small.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.OvercategoryAccessibility

private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  simp [SimplexCategory.const_eq_id]

/-- For a diagram `p` in the nerve of a partially ordered set `A`, there is an object of
`N(A)_{/p}` over `a` if and only if `a` is a lower bound of the values of `p`. -/
theorem exists_overcategory_object_iff {A : Type u} [PartialOrder A] {K : SSet.{u}}
    (p : K ⟶ nerve A) (a : A) :
    (∃ x : (simplicialOvercategory p) _⦋0⦌,
      nerveEquiv ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x) = a) ↔
      ∀ k : K _⦋0⦌, a ≤ posetNerveEval p k := by
  constructor
  · rintro ⟨x, rfl⟩ k
    let t : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm x
    have h := (nervePosetJoinHomEquiv Δ[0] K A (simplicialOvercategoryHomEquiv p Δ[0] t).val).2
      (stdSimplex.obj₀Equiv.symm 0) k
    have h₁ : simplicialJoinInl Δ[0] K ≫ (simplicialOvercategoryHomEquiv p Δ[0] t).val =
        SSet.const ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x) := by
      rw [← simplicialOvercategoryProjection_homEquiv]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    change posetNerveEval (simplicialJoinInl Δ[0] K ≫ _) _ ≤
      posetNerveEval (simplicialJoinInr Δ[0] K ≫ _) k at h
    rw [h₁, (simplicialOvercategoryHomEquiv p Δ[0] t).property] at h
    exact (congrArg nerveEquiv (const_app_zero _ _)).ge.trans h
  · intro h
    let q : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.const (nerveEquiv.symm a)
    let c := (nervePosetJoinHomEquiv Δ[0] K A).symm
      ⟨(q, p), fun l k ↦ (congrArg nerveEquiv (const_app_zero _ l)).le.trans (h k)⟩
    refine ⟨SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[0]).symm
      ⟨c, nervePosetJoinHomEquiv_symm_inr _⟩), ?_⟩
    rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change nerveEquiv (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ c)) = a
    rw [nervePosetJoinHomEquiv_symm_inl]
    exact (congrArg nerveEquiv (SSet.yonedaEquiv_const _)).trans (Equiv.apply_symm_apply _ a)

/-! ### Finite sets below infinitely many finite sets -/

/-- The simplicial set `K` of the examples: the infinite discrete set `ℕ`. -/
abbrev Shape : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} ℕ))

instance : FunctorToTypes.Small.{u} Shape.{u} := fun ⟨d⟩ ↦
  small_of_injective (f := fun (s : Shape.{u}.obj (op d)) (i : Fin (d.len + 1)) ↦
    ((s.obj i).as.down : ℕ)) fun _ _ h ↦
      CategoryTheory.Functor.ext (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
        fun _ _ _ ↦ Subsingleton.elim _ _

/-- The infinite discrete diagram `n ↦ {0, n + 1}` in the nerve of the finite subsets of `ℕ`. -/
def pairs : Shape.{0} ⟶ nerve (ULift.{1} (Finset ℕ)) :=
  nerveMap (Discrete.functor fun n ↦ ⟨{0, n.down + 1}⟩)

/-- The overcategory of the diagram `n ↦ {0, n + 1}` is accessible, and it has an object over a
finite set `a` if and only if `a ⊆ {0}`. The ambient ∞-category is not presentable. -/
theorem overcategory_pairs :
    IsIndAccessible.{0} (simplicialOvercategory pairs) ∧
      ¬ AdmitsSmallColimits.{0, 1} (nerve (ULift.{1} (Finset ℕ))) ∧
      ∀ a : Finset ℕ, (∃ x : (simplicialOvercategory pairs) _⦋0⦌,
        nerveEquiv ((simplicialOvercategoryProjection pairs).app (op ⦋0⦌) x) = ULift.up a) ↔
          a ⊆ {0} := by
  refine ⟨(LiteralAccessibility.isIndAccessible_nerve _).simplicialOvercategory _,
    LiteralAccessibility.nerve_finset_nat_accessible_not_admitsSmallColimits.2, fun a ↦ ?_⟩
  rw [exists_overcategory_object_iff]
  constructor
  · intro h m hm
    have h' (n : ℕ) : m ∈ ({0, n + 1} : Finset ℕ) := h (nerveEquiv.symm ⟨⟨n⟩⟩) hm
    have h₀ := h' m
    simpa using h₀
  · intro h k
    exact h.trans (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))

/-! ### Spaces over a sequence of spaces -/

/-- For every sequence `X` of spaces, the ∞-category of spaces over all `X n` is `ℵ₀`-accessible.
The shape `ℕ` of the diagram is not `ℵ₀`-small. -/
theorem isIndKappaAccessible_spacesOverSequence (X : Shape.{u} ⟶ spaces.{u}) :
    IsIndKappaAccessible.{u} (simplicialOvercategory X) Cardinal.aleph0 ∧
      ¬ HasCardinalLT Shape.{u}.N Cardinal.aleph0.{u} := by
  refine ⟨(isIndKappaAccessible_spaces Cardinal.isRegular_aleph0).simplicialOvercategory X,
    fun h ↦ ?_⟩
  have := (hasCardinalLT_aleph0_iff _).1 h
  let v (n : ℕ) : Shape.{u} _⦋0⦌ := nerveEquiv.symm ⟨⟨n⟩⟩
  have hv (n : ℕ) : v n ∈ Shape.{u}.nonDegenerate 0 := by simp
  refine not_injective_infinite_finite (fun n ↦ SSet.N.mk (v n) (hv n)) fun m n hmn ↦ ?_
  have h₀ : v m = v n := by
    have h₁ := congrArg SSet.N.toS hmn
    exact eq_of_heq (SSet.S.mk.inj h₁).2
  exact congrArg (fun x : Discrete (ULift.{u + 1} ℕ) ↦ x.as.down) (nerveEquiv.symm.injective h₀)

end HigherToposTheory.Examples.OvercategoryAccessibility
