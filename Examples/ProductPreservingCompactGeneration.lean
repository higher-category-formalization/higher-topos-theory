module

import HigherToposTheory.Chapter4.CoequalizerCoproductColimits
import HigherToposTheory.Chapter5.CompactProjectiveSpaces
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.ProductPreservingCompactGeneration
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all Examples.IndFreeCocompletion

/-!
Examples for HTT Propositions 5.5.8.10 (6) and 5.5.8.25.

1. Let `Fin` be the category of finite sets, in the small model with one object for each natural
   number. Then `P_Σ(N(Fin))` is compactly generated.
2. The ∞-category of spaces is compactly generated, with the one-point space as a compact projective
   generator.
3. The nerve of the unit interval is presentable, but it is not compactly generated: only the least
   element is compact. So it is not equivalent to `P_Σ(A)` for any small ∞-category `A` with finite
   coproducts, and it has no set of compact projective generators.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v w

namespace ProductPreservingCompactGenerationExamples

noncomputable section

/-! ### Finite sets and spaces -/

private theorem hasFiniteColimits_skeleton : HasFiniteColimits FintypeCat.Skeleton.{u} :=
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence FintypeCat.Skeleton.incl⟩

/-- The nerve of the category of finite sets has finite coproducts. -/
theorem admitsKappaSmallCoproducts_nerve_finiteSets :
    AdmitsKappaSmallCoproducts (nerve FintypeCat.Skeleton.{u}) Cardinal.aleph0.{u} := by
  have := hasFiniteColimits_skeleton.{u}
  exact ((isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts
    Cardinal.isRegular_aleph0).1
    (IndFreeCocompletionExamples.isKappaClosed_nerve_of_hasFiniteColimits
      FintypeCat.Skeleton.{u})).2

/-- The product-preserving presheaves on finite sets form a compactly generated ∞-category. -/
theorem isCompactlyGeneratedQuasicategory_productPreservingPresheaves_finiteSets :
    IsCompactlyGeneratedQuasicategory.{u, u + 1}
      (productPreservingPresheaves (nerve FintypeCat.Skeleton.{u}) : SSet.{u + 1}) :=
  isCompactlyGeneratedQuasicategory_productPreservingPresheaves
    admitsKappaSmallCoproducts_nerve_finiteSets

/-- The ∞-category of spaces is compactly generated, since the point generates it. -/
theorem isCompactlyGeneratedQuasicategory_spaces :
    IsCompactlyGeneratedQuasicategory.{u, u + 1} spaces.{u} :=
  isSetOfCompactProjectiveGenerators_onePointSpace.isCompactlyGeneratedQuasicategory
    isProjectivelyGenerated_spaces.admitsColimits fun x y _ ↦ locallySmall_spaces x y

/-! ### The unit interval -/

private theorem le_of_edge {U : Type u} [PartialOrder U] (e : (Δ[1] : SSet.{u}) ⟶ nerve U) :
    nerveEquiv (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) ≤
      nerveEquiv (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
  exact leOfHom ((yonedaEquiv e).map' 0 1)

private theorem nerveEquiv_le_of_edge {U : Type u} [PartialOrder U] {x y : (nerve U) _⦋0⦌}
    (g : Edge x y) : nerveEquiv x ≤ nerveEquiv y := by
  have h := le_of_edge (yonedaEquiv.symm g.edge)
  rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    g.src_eq, g.tgt_eq] at h

private theorem inl_stdIso : simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) =
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv := by
  refine (Iso.eq_comp_inv _).2 ((simplicialJoinStdIso_inl 0 0).trans ?_)
  congr 1
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i
  rfl

private theorem rightConeApex_eq {K : SSet.{u}} {U : Type u} [PartialOrder U]
    (c : simplicialRightCone K ⟶ nerve U) :
    rightConeApex c = nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  have h : simplicialRightConeVertex K =
      (simplicialRightConePoint.app K).app (op ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) := by
    rw [← yonedaEquiv_comp, Category.id_comp]
    rfl
  have h' : yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [h, h']
  rfl

/-- Let `x` be a compact object in the nerve of a partially ordered set `U`. If `x` is the least
upper bound of a monotone family `f` indexed by a small directed partially ordered set `P`, then
`x ≤ f p` for some `p`. -/
theorem exists_le_of_isCompactObject_nerve {P U : Type u} [PartialOrder P] [PartialOrder U]
    [Nonempty P] [IsDirectedOrder P] [FunctorToTypes.Small.{w} (nerve P)] {x : (nerve U) _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} Cardinal.aleph0 x) (f : P →o U)
    (hf : IsLUB (Set.range f) (nerveEquiv x)) : ∃ p, nerveEquiv x ≤ f p := by
  have hP : IsKappaFiltered (nerve P) Cardinal.aleph0.{v} :=
    (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ by
      have : Finite S := (hasCardinalLT_aleph0_iff _).1 hS
      exact S.toFinite.bddAbove
  let F : nerve P ⟶ nerve U := nerveMap f.monotone.functor
  have hr : Set.range (posetNerveEval F) = Set.range f := by
    ext a
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨nerveEquiv k, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨nerveEquiv.symm p, rfl⟩
  obtain ⟨c, hc, hcc⟩ := (exists_isColimitDiagram_nerve_iff_isLUB F).2 ⟨_, hr ▸ hf⟩
  have hx' : yonedaEquiv (simplicialRightConePoint.app (nerve P) ≫ c) = x := by
    refine nerveEquiv.injective (IsLUB.unique ?_ hf)
    have h := (isColimitDiagram_nerve_iff c).1 hcc
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app _ ≫ c))) _ at h
    rw [hc, hr, rightConeApex_eq] at h
    rwa [yonedaEquiv_comp]
  obtain ⟨k, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hP c hcc
    (y := x) (yonedaEquiv.injective (hx'.trans (yonedaEquiv_const x).symm)) (Edge.id x)
  refine ⟨nerveEquiv k, ?_⟩
  have hle := le_of_edge (stdSimplex.δ (2 : Fin 3) ≫ T)
  have a₀ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ T =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ T :=
    stdSimplex.δ_comp_δ_assoc (i := (1 : Fin 2)) (j := 1) le_rfl T
  have a₁ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ T =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ T :=
    stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 1) (by decide) T
  have a₂ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ T = SSet.const k ≫ F := by
    rw [h₀, ← Category.assoc, ← inl_stdIso, ← hc]
    exact (simplicialRightConeDiagram.naturality_assoc (SSet.const k) c).symm
  rw [a₀, a₁, a₂, h₁, SSet.const_comp, yonedaEquiv_const] at hle
  refine le_of_eq_of_le ?_ hle
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact congrArg nerveEquiv (Edge.id x).src_eq.symm

/-- The unit interval, lifted to `Type 1`. -/
abbrev Interval : Type 1 := ULift.{1} (Set.Icc (0 : ℝ) 1)

/-- A compact object in the nerve of the unit interval is the least element. -/
theorem eq_bot_of_isCompactObject_nerve_interval {x : (nerve Interval) _⦋0⦌}
    (hx : IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 x) : (nerveEquiv x).down = 0 := by
  by_contra h
  have h₀ : 0 < (nerveEquiv x).down := bot_lt_iff_ne_bot.2 h
  let P := Set.Iio (nerveEquiv x).down
  have : Nonempty P := ⟨⟨0, h₀⟩⟩
  have := small_nerve_liftedPoset.{0} P
  obtain ⟨⟨p⟩, hp⟩ := exists_le_of_isCompactObject_nerve hx
    (P := ULift.{1} P) ⟨fun p ↦ ⟨p.down.1⟩, fun _ _ h ↦ h⟩ (by
      constructor
      · rintro _ ⟨p, rfl⟩
        exact p.down.2.le
      · intro b hb
        exact le_of_forall_lt fun a ha ↦ by
          obtain ⟨c, hac, hc⟩ := exists_between (α := Set.Icc (0 : ℝ) 1) ha
          exact hac.trans_le (hb ⟨⟨⟨c, hc⟩⟩, rfl⟩))
  exact not_lt_of_ge hp p.2

/-- The nerve of the unit interval is presentable. -/
theorem isPresentableQuasicategory_nerve_interval :
    IsPresentableQuasicategory.{0, 1} (nerve Interval) :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- The nerve of the unit interval is not compactly generated. -/
theorem not_isCompactlyGeneratedQuasicategory_nerve_interval :
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} (nerve Interval) := by
  rintro ⟨-, -, B, _, _, f, -, hf, h⟩
  obtain ⟨K, _, _, d, c, hc, hcc, ⟨e⟩⟩ := h (nerveEquiv.symm ⟨1⟩)
  have hlub := (isColimitDiagram_nerve_iff c).1 hcc
  have h₀ : rightConeApex c ≤ ⟨0⟩ := hlub.2 (by
    rintro _ ⟨k, rfl⟩
    change nerveEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) ≤ _
    rw [hc]
    exact (eq_bot_of_isCompactObject_nerve_interval (hf _)).le)
  obtain ⟨g, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.inv
  have h₁ : (⟨1⟩ : Interval) ≤ rightConeApex c := by
    rw [rightConeApex_eq]
    exact nerveEquiv_le_of_edge g
  exact absurd (h₁.trans h₀) (not_le_of_gt (zero_lt_one' (Set.Icc (0 : ℝ) 1)))

/-- The unit interval is not of the form `P_Σ(A)`. -/
theorem not_categoricalEquivalences_productPreservingPresheaves_nerve_interval {A : SSet.{0}}
    [A.Quasicategory] (hA : AdmitsKappaSmallCoproducts A Cardinal.aleph0.{0})
    (F : (productPreservingPresheaves A : SSet.{1}) ⟶ nerve Interval) :
    ¬ categoricalEquivalences F := fun hF ↦ by
  have : (productPreservingPresheaves A : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  exact not_isCompactlyGeneratedQuasicategory_nerve_interval
    (IsKappaCompactlyGeneratedQuasicategory.of_categoricalEquivalences hF
      (isCompactlyGeneratedQuasicategory_productPreservingPresheaves hA))

/-- The nerve of the unit interval has no set of compact projective generators. -/
theorem not_isSetOfCompactProjectiveGenerators_nerve_interval
    (S : ObjectProperty (nerve Interval).HomotopyCategory) :
    ¬ IsSetOfCompactProjectiveGenerators S := fun hS ↦
  not_isCompactlyGeneratedQuasicategory_nerve_interval
    (hS.isCompactlyGeneratedQuasicategory
      (fun _ (_ : FunctorToTypes.Small _) d ↦ isPresentableQuasicategory_nerve_interval.2 d)
      fun x y _ ↦ isPresentableQuasicategory_nerve_interval.1.1 x y)

end

end ProductPreservingCompactGenerationExamples
