import HigherToposTheory.Chapter5.CompactRankLimitClosure
import HigherToposTheory.Chapter5.CompactRankLimitClosureLiteral
import HigherToposTheory.Chapter5.CardinalPowerBounds
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter4.SmallSubcomplexIndex

/-!
# Examples for HTT Lemma 5.4.7.5 and Proposition 5.4.7.4

We take `κ = ℵ₀` and the uncountable regular cardinal `τ = ℵ₁`, which satisfies `κ ≪ τ`.

* **Lemma 5.4.7.5.** In `Ind_ℵ₀(Δ¹)` the two distinct Yoneda vertices `j(0)` and `j(1)` are
  `ℵ₁`-compact, so all their right mapping spaces from Yoneda vertices are essentially
  `ℵ₁`-small. Conversely, the reverse direction recovers compactness from these mapping-space
  bounds.
* **Proposition 5.4.7.4.** The nerve `X` of the Boolean lattice `Set (Fin 2)` is `ℵ₀`-accessible.
  Its full subcategory of `ℵ₀`-compact objects is a subcomplex of a finite simplicial set, so it is
  `ℵ₁`-small. The nonconstant meet cone `∅ = {0} ∩ {1}` over `∂Δ[1]` is a `κ`-small limit cone with
  `ℵ₁`-compact base vertices, and the proposition shows that its apex is `ℵ₁`-compact.
* **Proposition 5.4.7.4, literal form.** The same cone, with `X` shown `ℵ₀`-accessible in the sense
  of Definition 5.4.2.1 and its `ℵ₀`-compact objects shown essentially `ℵ₁`-small in the sense of
  Definition 5.4.1.3.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.CompactRankLimitClosure

noncomputable section

private abbrev κ : Cardinal.{0} := ℵ₀
private abbrev τ : Cardinal.{0} := ℵ₁

private local instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem hBound : HasSharpCardinalBound κ τ :=
  cardinalPower_lt_of_lt_aleph0 Cardinal.isRegular_aleph_one

private theorem hκτ : κ ≤ τ := Cardinal.aleph0_lt_aleph_one.le

/-! ### Lemma 5.4.7.5 in `Ind_ℵ₀(Δ¹)` -/

abbrev ArrowShape : SSet.{0} := Δ[1]

private local instance : ArrowShape.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory

abbrev endpoint (i : Fin 2) : ArrowShape _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem arrowShape_small : IsKappaSmall ArrowShape τ :=
  lt_of_lt_of_le ((isKappaSmall_aleph0_iff ArrowShape).2 inferInstance)
    (Cardinal.lift_le.2 hκτ)

/-- The Yoneda vertex `j(i)` of `Ind_ℵ₀(Δ¹)`. -/
abbrev yonedaVertex (i : Fin 2) : (indObjects ArrowShape κ : SSet.{1}) _⦋0⦌ :=
  printedIndYonedaVertex Cardinal.isRegular_aleph0 (endpoint i)

theorem endpoint_zero_ne_one : endpoint 0 ≠ endpoint 1 := by
  intro h
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- The Yoneda vertices are `ℵ₁`-compact in `Ind_ℵ₀(Δ¹)`. -/
theorem yonedaVertex_isKappaCompactObject (i : Fin 2) :
    IsKappaCompactObject.{1, 0, 0} τ (yonedaVertex i) :=
  (isKappaCompactObject_printedIndYonedaVertex Cardinal.isRegular_aleph0 (endpoint i)).of_le
    Cardinal.isRegular_aleph_one hκτ

/-- Forward direction of HTT Lemma 5.4.7.5: every right mapping space from a Yoneda vertex into
either Yoneda vertex is essentially `ℵ₁`-small. -/
theorem rightMappingSpace_small (i : Fin 2) (x : ArrowShape _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace.{1, 0} τ
      (spaces.ofKan ⟨rightMappingSpace (printedIndYonedaVertex Cardinal.isRegular_aleph0 x)
        (yonedaVertex i), rightMappingSpace_kanComplex _ _⟩) :=
  (isKappaCompactObject_indObjects_iff_rightMappingSpace Cardinal.isRegular_aleph0
    Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one hBound arrowShape_small
    (yonedaVertex i)).1 (yonedaVertex_isKappaCompactObject i) x

/-- Reverse direction of HTT Lemma 5.4.7.5, applied to the mapping-space bounds at each of the
two distinct Yoneda vertices. -/
theorem yonedaVertex_compact_of_rightMappingSpaces (i : Fin 2) :
    IsKappaCompactObject.{1, 0, 0} τ (yonedaVertex i) :=
  (isKappaCompactObject_indObjects_iff_rightMappingSpace Cardinal.isRegular_aleph0
    Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one hBound arrowShape_small
    (yonedaVertex i)).2 (rightMappingSpace_small i)

/-! ### Proposition 5.4.7.4 in the nerve of a Boolean lattice -/

/-- The four-element Boolean lattice `Set (Fin 2)` lifted to `Type 1`. -/
abbrev BoolLocale : Type 1 := ULift.{1, 0} (Set (Fin 2))

/-- The ambient quasicategory `X = nerve (ULift (Set (Fin 2)))`. -/
abbrev X : SSet.{1} := nerve BoolLocale

abbrev vEmpty : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (∅ : Set (Fin 2)))
abbrev vZero : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ({0} : Set (Fin 2)))
abbrev vOne : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ({1} : Set (Fin 2)))

private theorem hFin : HasCardinalLT (Set (Fin 2)) Cardinal.aleph0.{0} := by
  rw [HasCardinalLT]
  exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Set (Fin 2)))

private theorem hFinLift (μ : Cardinal.{0}) (hμ : Cardinal.aleph0 ≤ μ) :
    HasCardinalLT BoolLocale μ :=
  (hFin.of_le hμ).of_injective ULift.down ULift.down_injective

/-- `X` is `ℵ₀`-accessible. -/
theorem isKappaAccessible_X : IsKappaAccessibleQuasicategory.{1, 0, 0} X κ :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hFin
    (categoricalEquivalences.of_isIso (𝟙 X))

/-- Every vertex of `X` is `μ`-compact for each regular `μ ≥ ℵ₀`. -/
private theorem isKappaCompactObject_X {μ : Cardinal.{0}} (hμ : μ.IsRegular) (x : X _⦋0⦌) :
    IsKappaCompactObject.{1, 0, 0} μ x :=
  isKappaCompactObject_of_smallPoset (hFinLift μ hμ.aleph0_le)
    (hasKappaFilteredColimits_nerve hμ (hFinLift μ hμ.aleph0_le))
    (categoricalEquivalences.of_isIso (𝟙 X)) x

private abbrev compactSubcategory : X.Subcomplex :=
  fullSubcategory X (fun x ↦ IsKappaCompactObject.{1, 0, 0} κ (SSet.HomotopyCategory.objEquiv x))

/-- The full subcategory of `ℵ₀`-compact objects of `X` is `ℵ₁`-small. -/
theorem compactSubcategory_small :
    ∃ (M : SSet.{1}) (_ : M.Quasicategory) (e : M ⟶ (compactSubcategory : SSet.{1})),
      IsKappaSmall M τ ∧ categoricalEquivalences e := by
  have hX : IsKappaSmall X τ :=
    hasCardinalLT_nerve_of_partialOrder Cardinal.isRegular_aleph_one.aleph0_le
      (hFinLift τ Cardinal.isRegular_aleph_one.aleph0_le)
  exact ⟨_, inferInstance, 𝟙 _, hX.subcomplex _, categoricalEquivalences.of_isIso _⟩

abbrev K₂ : SSet.{1} := (∂Δ[1] : SSet.{1})

def d₂ : K₂ ⟶ X :=
  (nervePosetHomEquiv K₂ BoolLocale).symm
    ⟨fun v ↦ if stdSimplex.obj₀Equiv v.1 = 0 then ULift.up {0} else ULift.up {1}, by
      intro e
      have hEq : K₂.δ 1 e = K₂.δ 0 e := by
        rcases e with ⟨s, hs⟩
        obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range s).1 hs
        have hNe : ∀ a : Fin 2, (stdSimplex.objEquiv s).toOrderHom a ≠ i :=
          fun a ha ↦ hi ⟨a, ha⟩
        have hConst : ∀ a b : Fin 2, (stdSimplex.objEquiv s).toOrderHom a =
            (stdSimplex.objEquiv s).toOrderHom b := by
          intro a b
          have hCases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
          have ha := hNe a
          have hb := hNe b
          rcases hCases ((stdSimplex.objEquiv s).toOrderHom a) with ha0 | ha1 <;>
            rcases hCases ((stdSimplex.objEquiv s).toOrderHom b) with hb0 | hb1 <;>
            fin_cases i <;> simp_all
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        exact hConst 0 1
      rw [hEq]⟩

/-- The meet cone `∅ = {0} ∩ {1}` over `∂Δ[1]`. -/
def c₂ : simplicialJoin (Δ[0] : SSet.{1}) K₂ ⟶ X :=
  (nervePosetJoinHomEquiv Δ[0] K₂ BoolLocale).symm
    ⟨(SSet.const vEmpty, d₂), fun _ k ↦ show (∅ : Set (Fin 2)) ⊆ (posetNerveEval d₂ k).down from
      Set.empty_subset _⟩

private theorem c₂_inr : simplicialJoinInr (Δ[0] : SSet.{1}) K₂ ≫ c₂ = d₂ :=
  nervePosetJoinHomEquiv_symm_inr _

private theorem c₂_inl : simplicialJoinInl (Δ[0] : SSet.{1}) K₂ ≫ c₂ = SSet.const vEmpty :=
  nervePosetJoinHomEquiv_symm_inl _

private theorem d₂_vertex (k : K₂ _⦋0⦌) :
    d₂.app (op ⦋0⦌) k =
      nerveEquiv.symm (if stdSimplex.obj₀Equiv k.1 = 0 then ULift.up {0} else ULift.up {1}) := by
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (nervePosetHomEquiv K₂ BoolLocale d₂).1 k = _
  dsimp only [d₂]
  rw [Equiv.apply_symm_apply]

private theorem c₂_isLimitDiagram : IsLimitDiagram c₂ := by
  rw [isLimitDiagram_nerve_iff]
  change IsGLB (Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{1}) K₂ ≫ c₂)))
    (leftConeApex c₂)
  rw [c₂_inr]
  have hApex : leftConeApex c₂ = ULift.up (∅ : Set (Fin 2)) := by
    dsimp only [leftConeApex]
    change nerveEquiv ((simplicialJoinInl (Δ[0] : SSet.{1}) K₂ ≫ c₂).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [c₂_inl]; rfl
  rw [hApex]
  refine ⟨fun w _ ↦ Set.empty_subset w.down, fun w hw ↦ ?_⟩
  have h0 : w ≤ ULift.up ({0} : Set (Fin 2)) := hw ⟨⟨stdSimplex.obj₀Equiv.symm 0,
      (mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨a, ha⟩ ↦ by
        fin_cases a; exact absurd ha (by decide)⟩⟩, by
    change (nervePosetHomEquiv K₂ BoolLocale d₂).1 _ = _
    dsimp only [d₂]
    rw [Equiv.apply_symm_apply]
    simp only [Equiv.apply_symm_apply, ↓reduceIte]⟩
  have h1 : w ≤ ULift.up ({1} : Set (Fin 2)) := hw ⟨⟨stdSimplex.obj₀Equiv.symm 1,
      (mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨a, ha⟩ ↦ by
        fin_cases a; exact absurd ha (by decide)⟩⟩, by
    change (nervePosetHomEquiv K₂ BoolLocale d₂).1 _ = _
    dsimp only [d₂]
    rw [Equiv.apply_symm_apply]
    simp only [Equiv.apply_symm_apply]
    rfl⟩
  intro a ha
  have ha0 : a = 0 := h0 ha
  have ha1 : a = 1 := h1 ha
  exact absurd (ha0.symm.trans ha1) (by decide)

/-- The two base vertices of the meet cone are distinct. -/
theorem vZero_ne_vOne : vZero ≠ vOne := fun h ↦ by
  have hSet : ({0} : Set (Fin 2)) = {1} := congrArg (fun v : X _⦋0⦌ ↦ (v.obj 0).down) h
  have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hSet ▸ Set.mem_singleton 0
  exact absurd this (by decide)

/-- HTT Proposition 5.4.7.4 on the nonconstant meet cone: its apex `∅` is `ℵ₁`-compact. -/
theorem vEmpty_isKappaCompactObject : IsKappaCompactObject.{1, 0, 0} τ vEmpty := by
  have : K₂.Finite := inferInstanceAs (∂Δ[1] : SSet.{1}).Finite
  have hK : IsKappaSmall K₂ κ := (isKappaSmall_aleph0_iff K₂).2 inferInstance
  have hRes := IsKappaCompactObject.of_isLimitDiagram_of_isKappaAccessibleQuasicategory
    isKappaAccessible_X Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one hBound
    compactSubcategory_small hK c₂ c₂_isLimitDiagram
    (fun k ↦ isKappaCompactObject_X Cardinal.isRegular_aleph_one _)
  have hApexV : c₂.app (op ⦋0⦌) (simplicialLeftConeVertex K₂) = vEmpty :=
    (congrArg SSet.yonedaEquiv c₂_inl).trans (SSet.yonedaEquiv_const vEmpty)
  exact hApexV ▸ hRes

/-- `X` is `ℵ₀`-accessible in the sense of HTT Definition 5.4.2.1. -/
theorem isIndKappaAccessible_X : IsIndKappaAccessible.{0} X κ :=
  isIndKappaAccessible_iff.2 isKappaAccessible_X

/-- The full subcategory of `ℵ₀`-compact objects of `X` is essentially `ℵ₁`-small in the sense of
HTT Definition 5.4.1.3. -/
theorem kappaCompactObjects_isEssentiallyKappaSmall :
    EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall
      (kappaCompactObjects.{1, 0, 0} X κ : SSet.{1}) τ := by
  obtain ⟨M, hMq, e, hMτ, he⟩ := compactSubcategory_small
  exact ⟨M, e, hMq, hMτ, .of_categoricalEquivalences _ he⟩

/-- HTT Proposition 5.4.7.4 in the literal form, on the nonconstant meet cone: its apex `∅` is
`ℵ₁`-compact. -/
theorem vEmpty_isKappaCompactObject_literal : IsKappaCompactObject.{1, 0, 0} τ vEmpty := by
  have : K₂.Finite := inferInstanceAs (∂Δ[1] : SSet.{1}).Finite
  have hK : IsKappaSmall K₂ κ := (isKappaSmall_aleph0_iff K₂).2 inferInstance
  have hRes := IsKappaCompactObject.of_isLimitDiagram_of_isIndKappaAccessible
    isIndKappaAccessible_X Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one hBound
    kappaCompactObjects_isEssentiallyKappaSmall hK c₂ c₂_isLimitDiagram
    (fun k ↦ isKappaCompactObject_X Cardinal.isRegular_aleph_one _)
  have hApexV : c₂.app (op ⦋0⦌) (simplicialLeftConeVertex K₂) = vEmpty :=
    (congrArg SSet.yonedaEquiv c₂_inl).trans (SSet.yonedaEquiv_const vEmpty)
  exact hApexV ▸ hRes

/-- The base diagram of the meet cone sends the two boundary vertices to `{0}` and `{1}`. -/
theorem d₂_vertices :
    d₂.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0,
      (mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨a, ha⟩ ↦ by
        fin_cases a; exact absurd ha (by decide)⟩⟩ = vZero ∧
    d₂.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 1,
      (mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨a, ha⟩ ↦ by
        fin_cases a; exact absurd ha (by decide)⟩⟩ = vOne := by
  refine ⟨?_, ?_⟩ <;> rw [d₂_vertex] <;> simp <;> rfl

end

end HigherToposTheory.Examples.CompactRankLimitClosure
