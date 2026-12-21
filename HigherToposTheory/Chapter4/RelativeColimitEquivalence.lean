module

public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Relative colimits and categorical equivalences

[HTT Remark 4.3.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=279)
(April 2017, printed p. 261). Let `f : C ⟶ D` be an inner fibration and `p : K ⋆ Δ⁰ ⟶ C` a cone
with base `p₀`. The cone is an `f`-colimit diagram (Definition 4.3.1.1) exactly when the relative
undercategory comparison `φ : C_{p/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f p/}` is a categorical
equivalence. Indeed `φ` is a left fibration (Proposition 2.1.2.1), hence a coCartesian fibration
(the dual of Proposition 2.4.2.4) and a categorical fibration over its original base (the dual of
Proposition 3.3.1.7), and a categorical fibration that is a categorical equivalence lifts against
all monomorphisms. This first assertion holds for arbitrary simplicial sets `K`, `C` and `D`.

The second assertion compares `φ` with the Joyal homotopy pullback of the square of
undercategories. Here `D` is assumed to be a quasicategory. Then `C` and all four undercategories
are quasicategories, and restriction `D_{f p/} ⟶ D_{f p₀/}` is a left fibration
(`isLeftFibration_simplicialUndercategoryRestrict`), so a categorical fibration. The strict pullback
is therefore a Joyal homotopy pullback, and the square is homotopy Cartesian in the sense of
`IsJoyalHomotopyCartesian` exactly when `φ` is a categorical equivalence.

Without that hypothesis the second paragraph of the remark is false (source erratum, hub #3120).
The printed argument applies Proposition 2.1.2.1 to `D ⟶ Δ⁰`, which needs `D` to be an
∞-category. For `D = Λ²₁`, `f` its identity, `K` empty and the cone at the vertex `0`, the
restriction is the projection `D_{0/} ⟶ D` up to the isomorphism `D_{∅/} ≅ D`, and it is not a
left fibration (`not_isLeftFibration_simplicialUndercategoryProjection_horn_two_one`): the edge
`1 ⟶ 2` has no lift from the vertex `0 ⟶ 1`, since the horn has no `2`-simplex on `0, 1, 2`.
The hub report also gives a cone over a non-quasicategory `D` that is an `f`-colimit although its
square of undercategories is not homotopy Cartesian; that example is not formalized here.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For a monomorphic diagram restriction `k` and an inner fibration `q`, the relative
undercategory comparison is a trivial Kan fibration exactly when it is a weak categorical
equivalence. It is a left fibration (HTT Proposition 2.1.2.1), hence a categorical fibration
over its original base, and categorical fibrations that are categorical equivalences are the maps
lifting against all monomorphisms. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y) [InnerFibration q] :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q) ↔
      categoricalEquivalences (simplicialUndercategoryRelativeComparison k p q) := by
  have hφ : categoricalFibrations (simplicialUndercategoryRelativeComparison k p q) :=
    (isLeftFibration_simplicialUndercategoryRelativeComparison k p q).isCocartesianFibration
      |>.categoricalFibrations_of_arbitrary_base
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hφ, h⟩⟩

/-- **HTT Remark 4.3.1.2, first assertion.** For an inner fibration `f : C ⟶ D` and a cone
`p : K ⋆ Δ⁰ ⟶ C`, `p` is an `f`-colimit diagram exactly when the relative undercategory comparison
`C_{p/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f p/}` is a categorical equivalence in the sense of HTT
Definition 1.1.5.14. All simplicial sets are arbitrary and lie in one universe. -/
theorem isPRelativeColimitDiagram_iff_isCategoricalEquivalence {K C D : SSet.{u}} (f : C ⟶ D)
    [InnerFibration f] (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔ SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f) := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences
    _ p f

/-- HTT Remark 4.3.1.2, first assertion, with the weak categorical equivalences
`SSet.categoricalEquivalences`. -/
theorem isPRelativeColimitDiagram_iff_categoricalEquivalences {K C D : SSet.{u}} (f : C ⟶ D)
    [InnerFibration f] (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔ categoricalEquivalences
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f) := by
  rw [isPRelativeColimitDiagram_iff_isCategoricalEquivalence,
    SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]

section HomotopyCartesian

/-- Restriction `S_{qp/} ⟶ S_{qpi/}` of undercategories of a quasicategory along a monomorphism is a
categorical fibration. -/
private theorem categoricalFibrations_restrict {A B X S : SSet.{u}} [S.Quasicategory]
    (i : A ⟶ B) [Mono i] (p : B ⟶ X) (q : X ⟶ S) :
    categoricalFibrations
      (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)) :=
  (isLeftFibration_simplicialUndercategoryRestrict i (p ≫ q)).isCocartesianFibration
    |>.categoricalFibrations_of_arbitrary_base

private theorem quasicategory_restrictedSource {A B X S : SSet.{u}} [S.Quasicategory]
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) [InnerFibration q] :
    (simplicialUndercategory (i ≫ p)).Quasicategory := by
  let : X.Quasicategory := quasicategory_of_innerFibration q
  exact quasicategory_simplicialUndercategory (i ≫ p)

/-- HTT Remark 4.3.1.2 for an ∞-category `S`: the strict pullback
`X_{pi/} ×_{S_{qpi/}} S_{qp/}` is a Joyal homotopy pullback. The cospan leg from `S_{qp/}` is the
restriction `S_{qp/} ⟶ S_{qpi/}`, a categorical fibration. -/
theorem isJoyalHomotopyCartesian_relativeSimplicialUndercategory {A B X S : SSet.{u}}
    [S.Quasicategory] (i : A ⟶ B) [Mono i] (p : B ⟶ X) (q : X ⟶ S) [InnerFibration q] :
    IsJoyalHomotopyCartesian
      (pullback.snd (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)))
      (pullback.fst (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)))
      (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))
      (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp)) := by
  let := quasicategory_restrictedSource i p q
  exact IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (categoricalFibrations_restrict i p q)

/-- For an ∞-category `S`, the square of undercategories with vertices `X_{p/}`, `S_{qp/}`,
`X_{pi/}` and `S_{qpi/}` is Joyal homotopy Cartesian exactly when the relative undercategory
comparison is a weak categorical equivalence. -/
theorem isJoyalHomotopyCartesian_simplicialUndercategory_iff_categoricalEquivalences
    {A B X S : SSet.{u}} [S.Quasicategory] (i : A ⟶ B) [Mono i] (p : B ⟶ X) (q : X ⟶ S)
    [InnerFibration q] :
    IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp))
        (simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp)) ↔
      categoricalEquivalences (simplicialUndercategoryRelativeComparison i p q) := by
  let := quasicategory_restrictedSource i p q
  let := quasicategory_simplicialUndercategory (i ≫ p ≫ q)
  let φ := simplicialUndercategoryRelativeComparison i p q
  let bottom := simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp)
  let right := simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)
  have sq : CommSq (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp))
      (simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp)) right bottom := ⟨by
    have h := simplicialUndercategoryRelativeComparison i p q ≫= pullback.condition
    simp only [simplicialUndercategoryRelativeComparison_fst_assoc,
      simplicialUndercategoryRelativeComparison_snd_assoc] at h
    exact h.symm⟩
  rw [isJoyalHomotopyCartesian_iff_of_fibrantCospan sq (𝟙 _) (𝟙 _) (Category.id_comp _)
    (Category.id_comp _) (categoricalFibrations_restrict i p q) (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _)]
  have hgap : joyalPullbackGap sq (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) =
      φ ≫ (pullbackSymmetry bottom right).hom := by
    apply pullback.hom_ext <;> simp [φ, bottom, right]
  rw [hgap]
  exact categoricalEquivalences.cancel_right_of_respectsIso _ _

end HomotopyCartesian

/-- **HTT Remark 4.3.1.2, second assertion, for an ∞-category `D`.** Let `f : C ⟶ D` be an inner
fibration into a quasicategory and `p : K ⋆ Δ⁰ ⟶ C` a cone with base `p₀`. Then `p` is an
`f`-colimit diagram exactly when the square of undercategories
`C_{p/} ⟶ D_{f p/}`, `C_{p/} ⟶ C_{p₀/}`, `D_{f p/} ⟶ D_{f p₀/}`, `C_{p₀/} ⟶ D_{f p₀/}`
is Joyal homotopy Cartesian. -/
theorem isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian {K C D : SSet.{u}}
    [D.Quasicategory] (f : C ⟶ D) [InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔
      IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := p ≫ f) p (𝟙 _) f (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
          (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f) (p ≫ f)
          (simplicialJoinInl K Δ[0]) (𝟙 D) (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f)
          (simplicialJoinInl K Δ[0] ≫ p) (𝟙 K) f (by simp)) := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  rw [isPRelativeColimitDiagram_iff_categoricalEquivalences,
    isJoyalHomotopyCartesian_simplicialUndercategory_iff_categoricalEquivalences]

/-! ### The erratum for non-quasicategory bases -/

/-- The edge `0 ⟶ 1` of `Λ²₁`. -/
private abbrev hornEdge01 : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u}) := horn.ι 1 2 (by decide)

/-- The edge `1 ⟶ 2` of `Λ²₁`. -/
private abbrev hornEdge12 : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u}) := horn.ι 1 0 (by decide)

private theorem δ_one_comp_hornEdge01 :
    stdSimplex.δ 1 ≫ hornEdge01.{u} = SSet.const (innerHornTwoOneVertex 0) := by
  apply yonedaEquiv.injective
  apply Subtype.ext
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

private theorem inl'_zero_zero :
    AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
  ext i
  fin_cases i
  simp [AugmentedSimplexCategory.inl'_eval]
  rfl

private theorem inr'_zero_zero :
    AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
  ext i
  fin_cases i
  simp [AugmentedSimplexCategory.inr'_eval]
  rfl

/-- **Source erratum for HTT Remark 4.3.1.2 (hub #3120).** The undercategory projection
`(Λ²₁)_{0/} ⟶ Λ²₁` at the vertex `0` is not a left fibration. With `f` the identity of `Λ²₁`,
`K` empty and the cone at `0`, this projection is the restriction `D_{f p/} ⟶ D_{f p₀/}` of the
remark up to the isomorphism `D_{∅/} ≅ D`, so the claim that this restriction is a left fibration
fails when `D` is not an ∞-category. The edge `1 ⟶ 2` of the horn has no lift starting at the
vertex `0 ⟶ 1`, because a lift would be a `2`-simplex of the horn meeting all three vertices. The
proof adapts the Lean probe of the independent semantic review of hub #3107. -/
theorem not_isLeftFibration_simplicialUndercategoryProjection_horn_two_one :
    ¬ IsLeftFibration (simplicialUndercategoryProjection
      (SSet.const (innerHornTwoOneVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Λ[2, 1])) := by
  rw [← δ_one_comp_hornEdge01]
  intro h
  have hl := isLeftAnodyne_stdSimplex_δ_one.{u} _ h
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom ≫
      hornEdge01 = stdSimplex.δ 1 ≫ hornEdge01.{u} := by
    rw [← Category.assoc, simplicialJoinStdIso_inl, inl'_zero_zero]
    rfl
  let t : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (stdSimplex.δ 1 ≫ hornEdge01.{u}) :=
    (simplicialUndercategoryHomEquiv _ _).symm ⟨_, hinl⟩
  have sq : CommSq t (stdSimplex.δ 1) (simplicialUndercategoryProjection _) hornEdge12 := ⟨by
    rw [simplicialUndercategoryProjection_homEquiv]
    simp only [t, Equiv.apply_symm_apply]
    rw [← Category.assoc, simplicialJoinStdIso_inr, inr'_zero_zero]
    rw [← cancel_mono (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι]
    simp only [Category.assoc, horn.ι_ι]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (SimplexCategory.δ_comp_δ (i := 0) (j := 1) (by decide))⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  let L := simplicialUndercategoryHomEquiv _ _ l.l
  have hL0 : simplicialJoinInl _ _ ≫ L.val = stdSimplex.δ 1 ≫ hornEdge01.{u} := L.property
  have hL1 : simplicialJoinInr _ _ ≫ L.val = hornEdge12 := by
    rw [← simplicialUndercategoryProjection_homEquiv]; exact l.fac_right
  let σ : (Δ[2] : SSet.{u}) ⟶ Δ[2] :=
    (simplicialJoinStdIso 0 1).inv ≫ L.val ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
  obtain ⟨φ, hφ⟩ : ∃ φ : ⦋2⦌ ⟶ ⦋2⦌, stdSimplex.map φ = σ := ⟨stdSimplex.preimage σ, by simp⟩
  have h0 : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ ≫ φ =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
    apply stdSimplex.{u}.map_injective
    rw [Functor.map_comp, hφ, Functor.map_comp]
    simp only [σ]
    have e : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
        (simplicialJoinStdIso.{u} 0 1).inv = simplicialJoinInl _ _ := by
      rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [reassoc_of% e, reassoc_of% hL0]
    simp only [horn.ι_ι]
    rfl
  have h1 : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ φ = SimplexCategory.δ (0 : Fin 3) := by
    apply stdSimplex.{u}.map_injective
    rw [Functor.map_comp, hφ]
    simp only [σ]
    have e : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
        (simplicialJoinStdIso.{u} 0 1).inv = simplicialJoinInr _ _ := by
      rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [reassoc_of% e, reassoc_of% hL1, horn.ι_ι]
    rfl
  have v0 : φ.toOrderHom 0 = 0 := by
    have := congrArg (fun g ↦ g.toOrderHom 0) h0
    simp [AugmentedSimplexCategory.inl'_eval] at this
    exact this.trans rfl
  have v1 : φ.toOrderHom 1 = 1 := by
    have := congrArg (fun g ↦ g.toOrderHom 0) h1
    simp [AugmentedSimplexCategory.inr'_eval] at this
    exact this.trans rfl
  have v2 : φ.toOrderHom 2 = 2 := by
    have := congrArg (fun g ↦ g.toOrderHom 1) h1
    simp [AugmentedSimplexCategory.inr'_eval] at this
    exact this.trans rfl
  let x : (Λ[2, 1] : SSet.{u}) _⦋2⦌ := yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫ L.val)
  have hx := x.property
  rw [mem_horn_iff_notMem_range] at hx
  obtain ⟨j, -, hj⟩ := hx
  apply hj
  have hval : x.val = SSet.yonedaEquiv σ := by
    rw [show σ = ((simplicialJoinStdIso 0 1).inv ≫ L.val) ≫
        (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι from (Category.assoc _ _ _).symm,
      SSet.yonedaEquiv_comp]
    rfl
  rw [hval, ← hφ, SSet.yonedaEquiv_map]
  fin_cases j
  · exact ⟨0, v0⟩
  · exact ⟨1, v1⟩
  · exact ⟨2, v2⟩

end HigherToposTheory
