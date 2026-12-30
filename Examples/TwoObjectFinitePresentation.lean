module

import HigherToposTheory.Chapter1.TwoObjectFinitePresentation
import HigherToposTheory.Chapter5.CompactNonFiniteSpace

/-!
# Examples for HTT Example 1.2.14.3 (two-object ∞-categories and finite presentation)

Concrete positive and negative witnesses exercising the actual exported theorems of
`HigherToposTheory.TwoObjectFinitePresentation`:

1. **Positive disconnected witness (`Bool`)**: `twoObjectQuasicategory (const Bool)` is a
   quasicategory with two objects, contractible endomorphism spaces, empty backward Hom, and
   two-point discrete forward Hom; it is finitely presented by `directedSuspension (const Bool)`.
2. **Positive higher-dimensional witness (`∂Δ[2]`, the simplicial circle)**:
   `directedSuspension ∂Δ[2]` is finite and presents `walkingArrow ∂Δ[2]`, and
   `exists_twoObject_quasicategory_of_homotopyType ∂Δ[2]` realizes the homotopy type `|∂Δ[2]|` in
   a finitely presented two-object quasicategory.
3. **Negative witness (`ℕ`)**: `twoObjectQuasicategory (const ℕ)` satisfies all hypotheses of HTT
   Example 1.2.14.3, yet is *not* finitely presented because `|const ℕ|` has infinitely many path
   components while the geometric realization of every finite simplicial set has finitely many.
4. **Wall finiteness contrast (`wallCounterexample`)**: `wallCounterexample` is compact in `𝒮`
   (HTT §5.3.4 / Remark 5.4.1.6 — a homotopy retract of a finite 2-dimensional simplicial set), yet
   its realization is not homotopy equivalent to any finite CW complex; consequently, neither
   `walkingArrow wallCounterexample.obj` nor `twoObjectQuasicategory wallCounterexample.obj` is
   finitely presented in the literal §1.2.14 sense.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.TwoObjectFinitePresentation
open HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.WalkingArrow
open scoped Simplicial

namespace HigherToposTheory.TwoObjectFinitePresentationExamples

noncomputable section

/-- Constant simplicial set on a type `α`. -/
private abbrev constSSet (α : Type 0) : SSet.{0} :=
  (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj α

private theorem constSSet_kanComplex (α : Type 0) : (constSSet α).KanComplex :=
  kanComplex_const α

/-- Positive Witness 1 (`Bool`): `directedSuspension (const Bool)` is finite and presents
`walkingArrow (const Bool)`, and `twoObjectQuasicategory (const Bool)` is finitely presented. -/
theorem witness_bool_finitelyPresented :
    (directedSuspension (constSSet Bool)).Finite ∧
      (∃ Φ : coherentRealization.obj (directedSuspension (constSSet Bool)) ⟶
          walkingArrow.{0} (constSSet Bool),
        SimplicialFunctor.IsGeometricEquivalence Φ) ∧
      (∃ (S : SSet.{0}), S.Finite ∧
        ∃ f : S ⟶ twoObjectQuasicategory (constSSet Bool),
          SimplicialMap.IsCategoricalEquivalence f) := by
  have hfinBool : (constSSet Bool).Finite := by
    have hdim : (constSSet Bool).HasDimensionLT 1 := by
      rw [SSet.hasDimensionLT_iff]
      intro n hn
      ext b
      simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
      cases n with
      | zero => omega
      | succ m =>
        rw [SSet.degenerate_eq_iUnion_range_σ]
        simp only [Set.mem_iUnion, Set.mem_range]
        exact ⟨0, b, rfl⟩
    exact SSet.finite_of_hasDimensionLT (constSSet Bool) 1 (fun i hi ↦ by
      have hi0 : i = 0 := Nat.lt_one_iff.1 hi
      subst hi0
      exact @Subtype.finite Bool inferInstance _)
  have : (constSSet Bool).KanComplex := constSSet_kanComplex Bool
  obtain ⟨htwo, hEndY, hEndX, hBack, ⟨eFwd⟩⟩ := twoObjectQuasicategory_properties (constSSet Bool)
  refine ⟨directedSuspension_finite (constSSet Bool),
    exists_directedSuspension_geometricEquivalence (constSSet Bool), ?_⟩
  exact (isFinitelyPresented_quasicategory_twoObject_iff_finite_realization
    (twoObjectQuasicategory_source (constSSet Bool))
    (twoObjectQuasicategory_target (constSSet Bool))
    (fun z ↦ (htwo z).imp (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩)
      (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩))
    hEndY hEndX hBack).2 ⟨constSSet Bool, hfinBool, ⟨eFwd⟩⟩

/-- Positive Witness 2 (`∂Δ[2]`, simplicial circle): finite presentation of a non-discrete,
1-dimensional two-object ∞-category. -/
theorem witness_circle_finitelyPresented :
    (directedSuspension (∂Δ[2] : SSet.{0})).Finite ∧
      (∃ Φ : coherentRealization.obj (directedSuspension (∂Δ[2] : SSet.{0})) ⟶
          walkingArrow.{0} (∂Δ[2] : SSet.{0}),
        SimplicialFunctor.IsGeometricEquivalence Φ) ∧
      ∃ (C : SSet.{0}) (_ : C.Quasicategory) (y x : C _⦋0⦌),
        (∀ z : C _⦋0⦌, z = y ∨ z = x) ∧
        Nonempty (ContinuousMap.HomotopyEquiv |(∂Δ[2] : SSet.{0})| |rightMappingSpace y x|) ∧
        (∃ (S : SSet.{0}), S.Finite ∧ ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f) := by
  obtain ⟨C, hC, y, x, htwo, hEndY, hEndX, hBack, ⟨eFwd⟩⟩ :=
    exists_twoObject_quasicategory_of_homotopyType (∂Δ[2] : SSet.{0})
  have hfp : ∃ (S : SSet.{0}), S.Finite ∧ ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f :=
    (isFinitelyPresented_quasicategory_twoObject_iff_finite_realization y x
      (fun z ↦ (htwo z).imp (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩)
        (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩))
      hEndY hEndX hBack).2 ⟨(∂Δ[2] : SSet.{0}), inferInstance, ⟨eFwd⟩⟩
  exact ⟨directedSuspension_finite (∂Δ[2] : SSet.{0}),
    exists_directedSuspension_geometricEquivalence (∂Δ[2] : SSet.{0}),
    C, hC, y, x, htwo, ⟨eFwd⟩, hfp⟩

/-- Negative Witness 1 (`ℕ`): `twoObjectQuasicategory (const ℕ)` satisfies every printed
hypothesis of HTT Example 1.2.14.3, yet admits NO finite presentation because `|const ℕ|` has
infinitely many path components. -/
theorem witness_nat_not_finitelyPresented :
    let C := twoObjectQuasicategory (constSSet ℕ)
    let y := twoObjectQuasicategory_source (constSSet ℕ)
    let x := twoObjectQuasicategory_target (constSSet ℕ)
    (∀ z : C _⦋0⦌, z = y ∨ z = x) ∧
    simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace y y)) ∧
    simplicialGeometricWeakEquivalences (toUnit (rightMappingSpace x x)) ∧
    IsEmpty ((rightMappingSpace x y) _⦋0⦌) ∧
    ¬ ∃ (S : SSet.{0}), S.Finite ∧ ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f := by
  intro C y x
  have : (constSSet ℕ).KanComplex := constSSet_kanComplex ℕ
  obtain ⟨htwo, hEndY, hEndX, hBack, ⟨eFwd⟩⟩ := twoObjectQuasicategory_properties (constSSet ℕ)
  refine ⟨htwo, hEndY, hEndX, hBack, ?_⟩
  intro hfp
  obtain ⟨K, hK, ⟨eK⟩⟩ :=
    (isFinitelyPresented_quasicategory_twoObject_iff_finite_realization y x
      (fun z ↦ (htwo z).imp (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩)
        (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩))
      hEndY hEndX hBack).1 hfp
  let e : ContinuousMap.HomotopyEquiv |K| |constSSet ℕ| := eK.trans eFwd.symm
  -- Every point of `|K|` is joined by a path to `realizedVertex v` for some `v : K _⦋0⦌`.
  have hsurj : Function.Surjective (fun v : K _⦋0⦌ ↦
      (Quot.mk _ (realizedVertex v) : ZerothHomotopy |K|)) := by
    intro c
    induction c using Quot.ind with
    | _ p =>
      have hcolim := isColimitOfPreserves (toTop ⋙ forget TopCat.{0}) (denseAtUliftYoneda K)
      obtain ⟨j, pt, rfl⟩ := Types.jointly_surjective_of_isColimit hcolim p
      let m := j.left.len
      let v0 : (Δ[m] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))
      have hpc : PathConnectedSpace |(Δ[m] : SSet.{0})| :=
        j.left.toTopHomeo.symm.pathConnectedSpace
      obtain ⟨γ⟩ := PathConnectedSpace.joined (realizedVertex v0) pt
      refine ⟨j.hom.app (op ⦋0⦌) v0, ?_⟩
      apply Quot.sound
      exact ⟨(γ.map (toTop.map j.hom).hom.continuous).cast
        (realizedVertex_naturality j.hom v0).symm rfl⟩
  have hfin_K0 : Finite (K _⦋0⦌) := inferInstance
  have hfin_pi0K : Finite (ZerothHomotopy |K|) := Finite.of_surjective _ hsurj
  -- Inject `ℕ` into `ZerothHomotopy |K|` via `e.invFun ∘ realizedVertex`, tested by `realizedLabel`.
  let decode : ZerothHomotopy |K| → ℕ :=
    ZerothHomotopy.lift (e.toFun.comp (ContinuousMap.id _) |> fun _ ↦
      (realizedLabel (constSSet ℕ)).hom.comp e.toFun) (fun _ _ γ ↦ by
        have h := (((realizedLabel (constSSet ℕ)).hom.comp e.toFun).continuous.comp
          γ.continuous).isConst_of_preconnectedSpace 0 1
        simp only [Function.comp_apply, Path.source, Path.target] at h
        exact h) |> fun f c ↦
      SSet.π₀.lift id (fun {a b} edge ↦
        (edge.src_eq : edge.edge = a).symm.trans (edge.tgt_eq : edge.edge = b)) (f c)
  have hleft : Function.LeftInverse decode (fun n : ℕ ↦
      (Quot.mk _ (e.invFun (realizedVertex (X := constSSet ℕ) n)) : ZerothHomotopy |K|)) := by
    intro n
    dsimp only [decode]
    have hpath : Joined (e.toFun (e.invFun (realizedVertex (X := constSSet ℕ) n)))
        (realizedVertex (X := constSSet ℕ) n) :=
      ⟨(e.right_inv.some.evalAt (realizedVertex (X := constSSet ℕ) n))⟩
    obtain ⟨γ⟩ := hpath
    have hconst := ((realizedLabel (constSSet ℕ)).hom.continuous.comp
      γ.continuous).isConst_of_preconnectedSpace 0 1
    simp only [Function.comp_apply, Path.source, Path.target] at hconst
    change SSet.π₀.lift id _ (realizedLabel (constSSet ℕ)
      (e.toFun (e.invFun (realizedVertex (X := constSSet ℕ) n)))) = n
    rw [hconst, realizedLabel_vertex]
    rfl
  have : Finite ℕ := Finite.of_injective _ hleft.injective
  exact not_finite ℕ

/-- Negative Witness 2 (`wallCounterexample`, HTT Remark 5.4.1.6 vs Example 1.2.14.3):
`wallCounterexample` is compact in `𝒮` (§5.3.4), yet neither `walkingArrow wallCounterexample.obj`
nor `twoObjectQuasicategory wallCounterexample.obj` is finitely presented in the literal §1.2.14
sense. -/
theorem witness_wallCounterexample_compact_but_not_finitelyPresented :
    IsCompactObject.{1, 0} (spaces.ofKan wallCounterexample) ∧
    (¬ ∃ (S : SSet.{0}), S.Finite ∧
      ∃ F : coherentRealization.obj S ⟶ walkingArrow.{0} wallCounterexample.obj,
        SimplicialFunctor.IsGeometricEquivalence F) ∧
    (¬ ∃ (S : SSet.{0}), S.Finite ∧
      ∃ f : S ⟶ twoObjectQuasicategory wallCounterexample.obj,
        SimplicialMap.IsCategoricalEquivalence f) := by
  have hEnd : simplicialGeometricWeakEquivalences (toUnit (𝟙_ SSet.{0})) := by
    rw [toUnit_unit]
    change IsWeakHomotopyEquivalence (SSet.toTop.map (𝟙 _)).hom
    rw [CategoryTheory.Functor.map_id]
    exact isWeakHomotopyEquivalence_id _
  have : ∀ a b : walkingArrow.{0} wallCounterexample.obj,
      (a ⟶[SSet.{0}] b).KanComplex := fun a b ↦ by
    cases a <;> cases b
    · rw [KanComplex.iff]; intro n i f _
      exact ⟨toUnit (Δ[n + 1] : SSet.{0}), fun _ _ ↦ toUnit_unique _ _⟩
    · exact wallCounterexample.property
    · rw [KanComplex.iff]; intro n i f _
      let j : Fin (n + 2) := if i = 0 then 1 else 0
      have hji : j ≠ i := by
        dsimp only [j]; split_ifs with h
        · rw [h]; exact Fin.zero_ne_one.symm
        · exact Ne.symm h
      have hEmpty : IsEmpty ((⊥_ SSet.{0}).obj (op ⦋0⦌)) :=
        (Types.initial_iff_empty _).1
          ⟨IsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)) _
            initialIsInitial⟩
      exact False.elim (hEmpty.false ((f j hji).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    · rw [KanComplex.iff]; intro n i f _
      exact ⟨toUnit (Δ[n + 1] : SSet.{0}), fun _ _ ↦ toUnit_unique _ _⟩
  refine ⟨isCompactObject_wallCounterexample, ?_, ?_⟩
  · intro hfp
    have hcw := (isFinitelyPresented_twoObject_iff_finiteCW_of_locallyKan
      (D := walkingArrow.{0} wallCounterexample.obj) .source .target
      (fun z ↦ by cases z; exact Or.inl ⟨Iso.refl _⟩; exact Or.inr ⟨Iso.refl _⟩)
      hEnd hEnd initialIsInitial).1 hfp
    exact not_exists_finiteCW_homotopyEquiv_wallCounterexample hcw
  · intro hfp
    obtain ⟨htwo, hEndY, hEndX, hBack, ⟨eFwd⟩⟩ :=
      twoObjectQuasicategory_properties wallCounterexample.obj
    obtain ⟨T, hT, ⟨eT⟩⟩ :=
      (isFinitelyPresented_quasicategory_twoObject_iff_finiteCW
        (twoObjectQuasicategory_source wallCounterexample.obj)
        (twoObjectQuasicategory_target wallCounterexample.obj)
        (fun z ↦ (htwo z).imp (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩)
          (fun h ↦ ⟨eqToIso (congrArg SSet.HomotopyCategory.mk h)⟩))
        hEndY hEndX hBack).1 hfp
    exact not_exists_finiteCW_homotopyEquiv_wallCounterexample ⟨T, hT, ⟨eT.trans eFwd.symm⟩⟩

end
end HigherToposTheory.TwoObjectFinitePresentationExamples
