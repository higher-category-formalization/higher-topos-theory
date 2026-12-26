module

public import HigherToposTheory.Chapter5.HomotopyPullbackColimits
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import all HigherToposTheory.Chapter6.DisjointCoproductPullback

/-!
# Small descent and Giraud axioms for homotopy pullbacks of ∞-topoi

This module provides the unconditional small-descent adapter and immediate Giraud-axiom
consequences toward
[HTT Proposition 6.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621)
(April 9, 2017 IAS PDF, printed pp. 603–604, PDF pp. 621–622).

In a Joyal homotopy Cartesian square of quasicategories
```
P —a→ X
|     | p
b     ↓
↓     Y
B —q→ Y
```
where `X` and `B` are ∞-topoi and `p`, `q` are `LTop`-morphisms (preserving small colimits and
finite limits), `HigherToposTheory.Chapter6.LTopLimits` already proves the second clause of
HTT Proposition 6.3.2.2 (`isLTopMorphism_of_joyalHomotopyCartesian_iff`,
`isLTopMorphism_of_joyalHomotopyCartesian_legs`, `isLTopMorphism_into_pullback_iff`,
`isLTopMorphism_pullback_legs`). This module complements that half with the small-descent half of
the first clause, following the prerequisite-reuse specification contributed by `Yonoha` on Hub
[#3947](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3947#issuecomment-8019704202):

1. **General Joyal homotopy Cartesian descent transfer (universe-polymorphic in `SSet.{v}`):**
   - `isCartesianTransformation_iff_of_joyalHomotopyCartesian`: when `X`, `B` admit pullbacks and
     `p`, `q` preserve pullbacks, a transformation `α : A ⟶ Fun(Δ¹, P)` is Cartesian if and only if
     its projections along `(ihom Δ[1]).map a` and `(ihom Δ[1]).map b` are Cartesian.
   - `isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian`: when `X`, `B`
     admit `K`-colimits and pullbacks, `p`, `q` preserve them, and both `X` and `B` satisfy
     `K`-colimit descent (HTT Theorem 6.1.3.9(4)), `P` satisfies `K`-colimit descent.
   - `hasDisjointCoproducts_of_joyalHomotopyCartesian`: disjointness of coproducts descends along
     any Joyal homotopy Cartesian square whose legs preserve initial objects, pushouts, and
     pullbacks.
2. **Unconditional ∞-topos specializations (`SSet.{u + 1}`):**
   - `admitsSmallColimits_of_joyalHomotopyCartesian`,
     `isColimitDiagram_iff_of_joyalHomotopyCartesian`,
     `admitsFiniteLimits_of_joyalHomotopyCartesian`,
     `isLimitDiagram_iff_of_joyalHomotopyCartesian`, and
     `isCartesianFibration_arrowEndpoint_of_joyalHomotopyCartesian`.
   - `isCartesianTransformation_iff_of_joyalHomotopyCartesian_topos` and
     `isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos`: Giraud
     condition (2) / small colimit descent (HTT Theorem 6.1.3.9(4)) for `P`, directly matching
     the descent hypothesis required by Giraud's theorem (HTT Theorem 6.1.0.6).
   - `hasSmallUniversalColimits_and_hasCartesianArrowPushouts_of_joyalHomotopyCartesian`,
     `hasSmallUniversalColimits_of_joyalHomotopyCartesian`,
     `hasCartesianArrowPushouts_of_joyalHomotopyCartesian`, and
     `hasDisjointCoproducts_of_joyalHomotopyCartesian_topos`: Giraud axioms for universality of
     small colimits, stability of Cartesian transformations under pushouts (HTT 6.1.3.10(2)), and
     disjointness of coproducts.
3. **Strict pullback specializations along a categorical fibration (`pullback p q`):**
   - `admitsSmallColimits_pullback_topos`, `admitsFiniteLimits_pullback_topos`,
     `isCartesianFibration_arrowEndpoint_pullback_topos`,
     `isColimitDiagram_iff_isCartesianTransformation_pullback_topos`,
     `hasSmallUniversalColimits_pullback_topos`, `hasCartesianArrowPushouts_pullback_topos`, and
     `hasDisjointCoproducts_pullback_topos`.

The remaining clause `IsInfinityTopos (pullback p q)` of HTT Proposition 6.3.2.2, and with it
`PullbackToposHypothesis` in `LTopLimits`, is proved in `Chapter6/LTopPullbackTopoi` from these
results, HTT Proposition 5.5.3.12 and HTT Theorem 6.1.0.6.

## Attribution

The small-descent adapter route (`isCartesianTransformation_iff_of_joyalHomotopyCartesian`,
`isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian`, and their ∞-topos and
strict pullback specializations) implements the source-level specification contributed by `Yonoha`
in Hub issue #3947 comment
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3947#issuecomment-8019704202.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: General Joyal homotopy pullback descent and disjointness -/

private theorem arrowCoherentSquare_postcomp {X Y : SSet.{v}} (f : X ⟶ Y)
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj X) :
    arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{v})).map f) =
      arrowCoherentSquare e ≫ f := by
  simp only [arrowCoherentSquare_eq, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- In a Joyal homotopy Cartesian square where `X` and `B` admit pullbacks and `p`, `q` preserve
pullbacks, a transformation `α : A ⟶ Fun(Δ¹, P)` is Cartesian if and only if its projections to
`Fun(Δ¹, X)` and `Fun(Δ¹, B)` are Cartesian. -/
theorem isCartesianTransformation_iff_of_joyalHomotopyCartesian
    {P X B Y A : SSet.{v}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hXLim : ∀ d : (Λ[2, 2] : SSet.{v}) ⟶ X, ∃ c : simplicialLeftCone Λ[2, 2] ⟶ X,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ c = d ∧ IsLimitDiagram c)
    (hBLim : ∀ d : (Λ[2, 2] : SSet.{v}) ⟶ B, ∃ c : simplicialLeftCone Λ[2, 2] ⟶ B,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ c = d ∧ IsLimitDiagram c)
    (hpLim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ p))
    (hqLim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ B,
      IsLimitDiagram c → IsLimitDiagram (c ≫ q))
    (α : A ⟶ (ihom (Δ[1] : SSet.{v})).obj P) :
    IsCartesianTransformation α ↔
      IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{v})).map a) ∧
      IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{v})).map b) := by
  have hLim := (sq.limits (Λ[2, 2] : SSet.{v}) hXLim hBLim hpLim hqLim).1
  constructor
  · intro hα
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [← Category.assoc, arrowCoherentSquare_postcomp]
      exact (hLim (arrowCoherentSquare (e ≫ α))).1 (hα e) |>.1
    · rw [← Category.assoc, arrowCoherentSquare_postcomp]
      exact (hLim (arrowCoherentSquare (e ≫ α))).1 (hα e) |>.2
  · rintro ⟨hαa, hαb⟩ e
    refine (hLim (arrowCoherentSquare (e ≫ α))).2 ⟨?_, ?_⟩
    · simpa only [← Category.assoc, arrowCoherentSquare_postcomp] using hαa e
    · simpa only [← Category.assoc, arrowCoherentSquare_postcomp] using hαb e

/-- **General small-descent transfer along a Joyal homotopy Cartesian square.**
If `X` and `B` admit `K`-colimits and pullbacks, `p` and `q` preserve them, and both `X` and `B`
satisfy colimit descent for `K`-shaped transformations, then `P` satisfies colimit descent for
`K`-shaped transformations. -/
theorem isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian
    {P X B Y K : SSet.{v}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hXCol : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hBCol : ∀ d : K ⟶ B, ∃ c : simplicialRightCone K ⟶ B,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hpCol : ∀ c : simplicialRightCone K ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    (hqCol : ∀ c : simplicialRightCone K ⟶ B,
      IsColimitDiagram c → IsColimitDiagram (c ≫ q))
    (hXLim : ∀ d : (Λ[2, 2] : SSet.{v}) ⟶ X, ∃ c : simplicialLeftCone Λ[2, 2] ⟶ X,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ c = d ∧ IsLimitDiagram c)
    (hBLim : ∀ d : (Λ[2, 2] : SSet.{v}) ⟶ B, ∃ c : simplicialLeftCone Λ[2, 2] ⟶ B,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ c = d ∧ IsLimitDiagram c)
    (hpLim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ p))
    (hqLim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ B,
      IsLimitDiagram c → IsLimitDiagram (c ≫ q))
    (hDescX : ∀ αX : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X,
      IsColimitDiagram (αX ≫ arrowEndpoint X 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ αX) →
      (IsColimitDiagram (αX ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation αX))
    (hDescB : ∀ αB : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj B,
      IsColimitDiagram (αB ≫ arrowEndpoint B 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ αB) →
      (IsColimitDiagram (αB ≫ arrowEndpoint B 0) ↔ IsCartesianTransformation αB))
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj P)
    (hTarget : IsColimitDiagram (α ≫ arrowEndpoint P 1))
    (hBase : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint P 0) ↔ IsCartesianTransformation α := by
  have hCol := (sq.colimits K hXCol hBCol hpCol hqCol).1
  let αa : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X :=
    α ≫ (ihom (Δ[1] : SSet.{v})).map a
  let αb : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj B :=
    α ≫ (ihom (Δ[1] : SSet.{v})).map b
  have hEndA (i : Fin 2) : αa ≫ arrowEndpoint X i = (α ≫ arrowEndpoint P i) ≫ a := by
    dsimp only [αa]
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i a,
      ← Category.assoc]
  have hEndB (i : Fin 2) : αb ≫ arrowEndpoint B i = (α ≫ arrowEndpoint P i) ≫ b := by
    dsimp only [αb]
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i b,
      ← Category.assoc]
  have hTargetAB := (hCol (α ≫ arrowEndpoint P 1)).1 hTarget
  have hTargetA : IsColimitDiagram (αa ≫ arrowEndpoint X 1) := by
    rw [hEndA 1]; exact hTargetAB.1
  have hTargetB : IsColimitDiagram (αb ≫ arrowEndpoint B 1) := by
    rw [hEndB 1]; exact hTargetAB.2
  have hBaseAB :=
    (isCartesianTransformation_iff_of_joyalHomotopyCartesian sq hXLim hBLim hpLim hqLim
      (simplicialRightConeDiagram.app K ≫ α)).1 hBase
  have hBaseA : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ αa) := by
    simpa only [αa, Category.assoc] using hBaseAB.1
  have hBaseB : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ αb) := by
    simpa only [αb, Category.assoc] using hBaseAB.2
  calc
    IsColimitDiagram (α ≫ arrowEndpoint P 0)
      ↔ IsColimitDiagram ((α ≫ arrowEndpoint P 0) ≫ a) ∧
          IsColimitDiagram ((α ≫ arrowEndpoint P 0) ≫ b) :=
        hCol (α ≫ arrowEndpoint P 0)
    _ ↔ IsColimitDiagram (αa ≫ arrowEndpoint X 0) ∧
          IsColimitDiagram (αb ≫ arrowEndpoint B 0) := by
        rw [hEndA 0, hEndB 0]
    _ ↔ IsCartesianTransformation αa ∧ IsCartesianTransformation αb :=
        and_congr (hDescX αa hTargetA hBaseA) (hDescB αb hTargetB hBaseB)
    _ ↔ IsCartesianTransformation α :=
        (isCartesianTransformation_iff_of_joyalHomotopyCartesian sq hXLim hBLim hpLim hqLim α).symm

/-- Disjointness of coproducts descends along any Joyal homotopy Cartesian square whose legs
preserve initial objects, pushouts, and pullbacks. -/
theorem hasDisjointCoproducts_of_joyalHomotopyCartesian
    {P X B Y : SSet.{v}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hXInit : ∃ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial X x)
    (hBInit : ∃ y : B _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial B y)
    (hpInit : PreservesInitialObjects p) (hqInit : PreservesInitialObjects q)
    (hXPush : ∀ d : (Λ[2, 0] : SSet.{v}) ⟶ X, ∃ c : simplicialRightCone Λ[2, 0] ⟶ X,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (hBPush : ∀ d : (Λ[2, 0] : SSet.{v}) ⟶ B, ∃ c : simplicialRightCone Λ[2, 0] ⟶ B,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (hpPush : ∀ c : simplicialRightCone (Λ[2, 0] : SSet.{v}) ⟶ X,
      IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    (hqPush : ∀ c : simplicialRightCone (Λ[2, 0] : SSet.{v}) ⟶ B,
      IsColimitDiagram c → IsColimitDiagram (c ≫ q))
    (hXLim : ∀ d : (Λ[2, 2] : SSet.{v}) ⟶ X, ∃ c : simplicialLeftCone Λ[2, 2] ⟶ X,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ c = d ∧ IsLimitDiagram c)
    (hBLim : ∀ d : (Λ[2, 2] : SSet.{v}) ⟶ B, ∃ c : simplicialLeftCone Λ[2, 2] ⟶ B,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ c = d ∧ IsLimitDiagram c)
    (hpLim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ p))
    (hqLim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⟶ B,
      IsLimitDiagram c → IsLimitDiagram (c ≫ q))
    (hDisjX : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hDisjB : DisjointCoproductPullback.HasDisjointCoproducts B) :
    DisjointCoproductPullback.HasDisjointCoproducts P := by
  intro σ hInit hPush
  have hInitAB := (sq.initialObjects hXInit hBInit hpInit hqInit).1
    (DisjointCoproductPullback.upperLeftCorner σ) |>.1 hInit
  have hULMap {Z : SSet.{v}} (f : P ⟶ Z) :
      f.app (op ⦋0⦌) (DisjointCoproductPullback.upperLeftCorner σ) =
        DisjointCoproductPullback.upperLeftCorner (σ ≫ f) := by
    dsimp only [DisjointCoproductPullback.upperLeftCorner]
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  have hPushAB :=
    (sq.colimits (Λ[2, 0] : SSet.{v}) hXPush hBPush hpPush hqPush).1
      (horn20RightConeIsoSquare.hom ≫ σ) |>.1 hPush
  have hPbA : IsPullbackSquare (σ ≫ a) :=
    hDisjX (σ ≫ a) (hULMap a ▸ hInitAB.1) (by simpa only [IsPushoutSquare, Category.assoc] using hPushAB.1)
  have hPbB : IsPullbackSquare (σ ≫ b) :=
    hDisjB (σ ≫ b) (hULMap b ▸ hInitAB.2) (by simpa only [IsPushoutSquare, Category.assoc] using hPushAB.2)
  exact (sq.limits (Λ[2, 2] : SSet.{v}) hXLim hBLim hpLim hqLim).1
    (horn22LeftConeIsoSquare.hom ≫ σ) |>.2
    ⟨by simpa only [IsPullbackSquare, Category.assoc] using hPbA,
     by simpa only [IsPullbackSquare, Category.assoc] using hPbB⟩

/-! ### Section 2: Unconditional ∞-topos specializations (toward HTT Proposition 6.3.2.2) -/

private theorem small_initial_sset : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦
  have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
    ⟨fun x ↦ ((initialIsInitial.to
      ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})).app d x).property⟩
  ⟨PEmpty, ⟨Equiv.equivOfIsEmpty ((⊥_ SSet.{u + 1}).obj d) PEmpty⟩⟩

private theorem exists_initial_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial X x := by
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := small_initial_sset.{u}
  obtain ⟨c, -, hc⟩ :=
    admitsSmallColimitsOfSize_of_isInfinityTopos hX (⊥_ SSet.{u + 1}) (initial.to X)
  exact ⟨SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫ c),
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u + 1})) c).1 hc⟩

private theorem preservesInitialObjects_of_isLTopMorphism {X Y : SSet.{u + 1}}
    {f : X ⟶ Y} (hf : IsLTopMorphism.{u} f) :
    PreservesInitialObjects f := by
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := small_initial_sset.{u}
  intro x hx
  let c : simplicialRightCone (⊥_ SSet.{u + 1}) ⟶ X := SSet.const x
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u + 1})) c).2
      (by simpa only [c, SSet.comp_const, SSet.yonedaEquiv_const] using hx)
  have hcf : IsColimitDiagram (c ≫ f) := hf.1 c hc
  have hInit :=
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u + 1})) (c ≫ f)).1 hcf
  simpa only [c, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using hInit

private theorem hasDisjointCoproducts_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    DisjointCoproductPullback.HasDisjointCoproducts X := by
  intro σ hInit hPush
  have hUL : DisjointCoproductPullback.upperLeftCorner σ =
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [DisjointCoproductPullback.upperLeftCorner]
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl
  exact (TruncatedSubcategoryLocalMorphisms.isInfinityTopos_hasDisjointCoproducts
    hX σ hPush (hUL ▸ hInit)).1

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, the homotopy
pullback `P` admits all `u`-small colimits. -/
theorem admitsSmallColimits_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    PresheafAmbient.AdmitsSmallColimits.{u} P := fun {K} _ ↦
  (sq.colimits K
    (admitsSmallColimitsOfSize_of_isInfinityTopos hX K)
    (admitsSmallColimitsOfSize_of_isInfinityTopos hB K)
    (fun c hc ↦ hp.1 c hc) (fun c hc ↦ hq.1 c hc)).2

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, a small cocone in `P`
is a colimit diagram if and only if its projections to `X` and `B` are colimit diagrams. -/
theorem isColimitDiagram_iff_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q)
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ P) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) :=
  (sq.colimits K
    (admitsSmallColimitsOfSize_of_isInfinityTopos hX K)
    (admitsSmallColimitsOfSize_of_isInfinityTopos hB K)
    (fun c hc ↦ hp.1 c hc) (fun c hc ↦ hq.1 c hc)).1 c

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, the homotopy
pullback `P` admits all finite limits. -/
theorem admitsFiniteLimits_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q)
    (K : SSet.{u + 1}) [SSet.Finite K] :
    ∀ d : K ⟶ P, ∃ c : simplicialLeftCone K ⟶ P,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  exact (sq.limits K
    (admitsSmallLimitsOfSize_of_isInfinityTopos hX K)
    (admitsSmallLimitsOfSize_of_isInfinityTopos hB K)
    (fun c hc ↦ hp.2 K c hc) (fun c hc ↦ hq.2 K c hc)).2

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, a finite cone in `P`
is a limit diagram if and only if its projections to `X` and `B` are limit diagrams. -/
theorem isLimitDiagram_iff_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q)
    (K : SSet.{u + 1}) [SSet.Finite K]
    (c : simplicialLeftCone K ⟶ P) :
    IsLimitDiagram c ↔ IsLimitDiagram (c ≫ a) ∧ IsLimitDiagram (c ≫ b) := by
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  exact (sq.limits K
    (admitsSmallLimitsOfSize_of_isInfinityTopos hX K)
    (admitsSmallLimitsOfSize_of_isInfinityTopos hB K)
    (fun c hc ↦ hp.2 K c hc) (fun c hc ↦ hq.2 K c hc)).1 c

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, the target
evaluation `arrowEndpoint P 1 : Fun(Δ¹, P) ⟶ P` is a Cartesian fibration (pullbacks exist in
`P`). -/
theorem isCartesianFibration_arrowEndpoint_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    IsCartesianFibration (arrowEndpoint P 1) := by
  refine (isCartesianFibration_arrowTarget_iff_cospanLimits (X := P)).2 fun d ↦ ?_
  obtain ⟨c, hc, hLim⟩ :=
    admitsFiniteLimits_of_joyalHomotopyCartesian sq hX hB hp hq (Λ[2, 2] : SSet.{u + 1}) d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨c, hc⟩,
    (isInfinityLimit_iff_isLimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, a transformation
`α : A ⟶ Fun(Δ¹, P)` is Cartesian if and only if its projections to `Fun(Δ¹, X)` and
`Fun(Δ¹, B)` are Cartesian. -/
theorem isCartesianTransformation_iff_of_joyalHomotopyCartesian_topos
    {P X B Y A : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q)
    (α : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P) :
    IsCartesianTransformation α ↔
      IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{u + 1})).map a) ∧
      IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{u + 1})).map b) := by
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exact isCartesianTransformation_iff_of_joyalHomotopyCartesian sq
    (admitsSmallLimitsOfSize_of_isInfinityTopos hX (Λ[2, 2] : SSet.{u + 1}))
    (admitsSmallLimitsOfSize_of_isInfinityTopos hB (Λ[2, 2] : SSet.{u + 1}))
    (fun c hc ↦ hp.2 (Λ[2, 2] : SSet.{u + 1}) c hc)
    (fun c hc ↦ hq.2 (Λ[2, 2] : SSet.{u + 1}) c hc) α

/-- **Small descent adapter for HTT Proposition 6.3.2.2 (Giraud condition (2) / HTT 6.1.3.9(4)).**
In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, the homotopy pullback
`P` satisfies descent for all `u`-small colimits: for every transformation `α : p ⟶ q` of cones
`K^▷ ⟶ P` over a `u`-small simplicial set `K` such that `q` is a colimit cone and `α|K` is
Cartesian, `p` is a colimit cone if and only if `α` is Cartesian.

Partially applied to `sq hX hB hp hq`, this matches the exact descent interface required by
Giraud's theorem (HTT Theorem 6.1.0.6). -/
theorem isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q)
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P)
    (hTarget : IsColimitDiagram (α ≫ arrowEndpoint P 1))
    (hBase : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint P 0) ↔ IsCartesianTransformation α := by
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exact isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian sq
    (admitsSmallColimitsOfSize_of_isInfinityTopos hX K)
    (admitsSmallColimitsOfSize_of_isInfinityTopos hB K)
    (fun c hc ↦ hp.1 c hc) (fun c hc ↦ hq.1 c hc)
    (admitsSmallLimitsOfSize_of_isInfinityTopos hX (Λ[2, 2] : SSet.{u + 1}))
    (admitsSmallLimitsOfSize_of_isInfinityTopos hB (Λ[2, 2] : SSet.{u + 1}))
    (fun c hc ↦ hp.2 (Λ[2, 2] : SSet.{u + 1}) c hc)
    (fun c hc ↦ hq.2 (Λ[2, 2] : SSet.{u + 1}) c hc)
    (fun αX hqX hKX ↦ hX.isColimitDiagram_iff_isCartesianTransformation hqX hKX)
    (fun αB hqB hKB ↦ hB.isColimitDiagram_iff_isCartesianTransformation hqB hKB)
    α hTarget hBase

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, `u`-small colimits
in `P` are universal and Cartesian transformations are stable under pushouts in `Fun(Δ¹, P)`
(HTT Theorem 6.1.3.9(1) / Proposition 6.1.3.10). -/
theorem hasSmallUniversalColimits_and_hasCartesianArrowPushouts_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    HasSmallUniversalColimits.{u + 1, u} P ∧ HasCartesianArrowPushouts P :=
  (SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent
    (isCartesianFibration_arrowEndpoint_of_joyalHomotopyCartesian sq hX hB hp hq)
    (admitsSmallColimits_of_joyalHomotopyCartesian sq hX hB hp hq)).2
    (isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos
      sq hX hB hp hq)

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, `u`-small colimits
in `P` are universal (Giraud axiom (ii)). -/
theorem hasSmallUniversalColimits_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    HasSmallUniversalColimits.{u + 1, u} P :=
  (hasSmallUniversalColimits_and_hasCartesianArrowPushouts_of_joyalHomotopyCartesian
    sq hX hB hp hq).1

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, Cartesian
transformations are stable under pushouts in `Fun(Δ¹, P)`. -/
theorem hasCartesianArrowPushouts_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    HasCartesianArrowPushouts P :=
  (hasSmallUniversalColimits_and_hasCartesianArrowPushouts_of_joyalHomotopyCartesian
    sq hX hB hp hq).2

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, coproducts in `P`
are disjoint (Giraud axiom (iii)). -/
theorem hasDisjointCoproducts_of_joyalHomotopyCartesian_topos
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    DisjointCoproductPullback.HasDisjointCoproducts P := by
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exact hasDisjointCoproducts_of_joyalHomotopyCartesian sq
    (exists_initial_of_isInfinityTopos hX)
    (exists_initial_of_isInfinityTopos hB)
    (preservesInitialObjects_of_isLTopMorphism hp)
    (preservesInitialObjects_of_isLTopMorphism hq)
    (admitsSmallColimitsOfSize_of_isInfinityTopos hX (Λ[2, 0] : SSet.{u + 1}))
    (admitsSmallColimitsOfSize_of_isInfinityTopos hB (Λ[2, 0] : SSet.{u + 1}))
    (fun c hc ↦ hp.1 c hc) (fun c hc ↦ hq.1 c hc)
    (admitsSmallLimitsOfSize_of_isInfinityTopos hX (Λ[2, 2] : SSet.{u + 1}))
    (admitsSmallLimitsOfSize_of_isInfinityTopos hB (Λ[2, 2] : SSet.{u + 1}))
    (fun c hc ↦ hp.2 (Λ[2, 2] : SSet.{u + 1}) c hc)
    (fun c hc ↦ hq.2 (Λ[2, 2] : SSet.{u + 1}) c hc)
    (hasDisjointCoproducts_of_isInfinityTopos hX)
    (hasDisjointCoproducts_of_isInfinityTopos hB)

/-! ### Section 3: Strict pullback specializations along a categorical fibration -/

/-- The strict pullback of two `LTop`-morphisms of ∞-topoi along a categorical fibration admits
all `u`-small colimits. -/
theorem admitsSmallColimits_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    PresheafAmbient.AdmitsSmallColimits.{u} (pullback p q) := fun {K} _ ↦ by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact admitsSmallColimits_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL

/-- The strict pullback of two `LTop`-morphisms of ∞-topoi along a categorical fibration admits
all finite limits. -/
theorem admitsFiniteLimits_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q)
    (K : SSet.{u + 1}) [SSet.Finite K] :
    ∀ d : K ⟶ pullback p q, ∃ c : simplicialLeftCone K ⟶ pullback p q,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact admitsFiniteLimits_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL K

/-- The target evaluation `arrowEndpoint (pullback p q) 1` on the strict pullback of two
`LTop`-morphisms of ∞-topoi along a categorical fibration is a Cartesian fibration. -/
theorem isCartesianFibration_arrowEndpoint_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    IsCartesianFibration (arrowEndpoint (pullback p q) 1) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact isCartesianFibration_arrowEndpoint_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL

/-- **Small descent adapter for `pullback p q` (Giraud condition (2) / HTT 6.1.3.9(4)).**
The strict pullback of two `LTop`-morphisms of ∞-topoi along a categorical fibration satisfies
descent for all `u`-small colimits. -/
theorem isColimitDiagram_iff_isCartesianTransformation_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q)
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pullback p q))
    (hTarget : IsColimitDiagram (α ≫ arrowEndpoint (pullback p q) 1))
    (hBase : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint (pullback p q) 0) ↔ IsCartesianTransformation α := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL K α hTarget hBase

/-- Small colimits in the strict pullback of two `LTop`-morphisms of ∞-topoi along a categorical
fibration are universal. -/
theorem hasSmallUniversalColimits_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    HasSmallUniversalColimits.{u + 1, u} (pullback p q) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact hasSmallUniversalColimits_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL

/-- Cartesian transformations in the strict pullback of two `LTop`-morphisms of ∞-topoi along a
categorical fibration are stable under pushouts in `Fun(Δ¹, pullback p q)`. -/
theorem hasCartesianArrowPushouts_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    HasCartesianArrowPushouts (pullback p q) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact hasCartesianArrowPushouts_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL

/-- Coproducts in the strict pullback of two `LTop`-morphisms of ∞-topoi along a categorical
fibration are disjoint. -/
theorem hasDisjointCoproducts_pullback_topos
    {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    DisjointCoproductPullback.HasDisjointCoproducts (pullback p q) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact hasDisjointCoproducts_of_joyalHomotopyCartesian_topos
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL

end

end HigherToposTheory
