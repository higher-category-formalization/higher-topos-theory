module

public import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
public import HigherToposTheory.Chapter6.GiraudTheorem
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter6.ToposHomotopyPullbacks

/-!
# Pullbacks of ∞-topoi and small limits in `LTop`

[HTT Proposition 6.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621) (April 9, 2017,
printed pp. 603–604) and
[HTT Proposition 6.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622) (printed p. 604).

Let
```
X' —q'→ X
|       |
p'      p
↓       ↓
Y' —q→  Y
```
be a homotopy Cartesian square of ∞-categories for the Joyal model structure, where `X`, `Y'` and
`Y` are ∞-topoi and `p`, `q` are left exact and preserve small colimits. Then `X'` is an ∞-topos.
As in the printed proof, `X'` is presentable by HTT Proposition 5.5.3.12
(`IsJoyalHomotopyCartesian.isPresentableQuasicategory`), and it satisfies descent for small
colimits, criterion (2) of HTT Theorem 6.1.0.6, because `X` and `Y'` do
(`isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos`). Theorem 6.1.0.6
(2) ⇒ (1) (`isInfinityTopos_of_hasColimitDescent`) concludes. The second assertion of 6.3.2.2 is
`isLTopMorphism_of_joyalHomotopyCartesian_iff`, which holds for every quasicategory `Z`.

## Main statements

* `isInfinityTopos_of_joyalHomotopyCartesian`: **HTT Proposition 6.3.2.2**, first assertion.
* `isInfinityTopos_and_isLTopMorphism_iff_of_joyalHomotopyCartesian`: **HTT Proposition 6.3.2.2**,
  both assertions and the consequence for the projections.
* `isInfinityTopos_pullback_topos`: the strict pullback along a categorical fibration.
* `pullbackToposHypothesis`: discharges `PullbackToposHypothesis` of `LTopLimits`.
* `admitsSmallLimitsOfSize_LTop` and `preservesSmallLimitsOfSize_LTop_ι`:
  **HTT Proposition 6.3.2.3.** `LTop` admits small limits and the inclusion `LTop ⊆ Cat̂∞`
  preserves them.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

/-- **HTT Proposition 6.3.2.2, first assertion.** In a Joyal homotopy Cartesian square
`a : P ⟶ X`, `b : P ⟶ B`, `p : X ⟶ Y`, `q : B ⟶ Y` of quasicategories, if `X`, `B` and `Y` are
∞-topoi and `p` and `q` are left exact and preserve small colimits, then `P` is an ∞-topos. -/
theorem isInfinityTopos_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    IsInfinityTopos.{u, u + 1} P :=
  isInfinityTopos_of_hasColimitDescent.{u, u + 1}
    (sq.isPresentableQuasicategory.{u, u + 1} hX.isPresentableQuasicategory_anyUniverse
      hB.isPresentableQuasicategory_anyUniverse hY.isPresentableQuasicategory_anyUniverse hp.1 hq.1)
    fun K _ α hTarget hBase ↦
      isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos sq hX hB hp hq
        K α hTarget hBase

/-- **HTT Proposition 6.3.2.2.** In a Joyal homotopy Cartesian square `a : P ⟶ X`, `b : P ⟶ B`,
`p : X ⟶ Y`, `q : B ⟶ Y` of quasicategories where `X`, `B` and `Y` are ∞-topoi and `p` and `q` are
left exact and preserve small colimits:
* `P` is an ∞-topos;
* a functor `f : Z ⟶ P` from any quasicategory (in particular any ∞-topos) is left exact and
  preserves small colimits if and only if `f ≫ a` and `f ≫ b` are;
* in particular `a` and `b` are left exact and preserve small colimits. -/
theorem isInfinityTopos_and_isLTopMorphism_iff_of_joyalHomotopyCartesian
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    IsInfinityTopos.{u, u + 1} P ∧
      (∀ (Z : SSet.{u + 1}) [Z.Quasicategory] (f : Z ⟶ P),
        IsLTopMorphism.{u} f ↔ IsLTopMorphism.{u} (f ≫ a) ∧ IsLTopMorphism.{u} (f ≫ b)) ∧
      IsLTopMorphism.{u} a ∧ IsLTopMorphism.{u} b :=
  ⟨isInfinityTopos_of_joyalHomotopyCartesian sq hX hB hY hp hq,
    fun _ _ f ↦ isLTopMorphism_of_joyalHomotopyCartesian_iff sq hX hB hp hq f,
    isLTopMorphism_of_joyalHomotopyCartesian_legs sq hX hB hp hq⟩

/-- **HTT Proposition 6.3.2.2, first assertion, for a strict pullback.** The strict pullback of
two `LTop`-morphisms of ∞-topoi along a categorical fibration is an ∞-topos. -/
theorem isInfinityTopos_pullback_topos
    {X B Y : SSet.{u + 1}} [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    IsInfinityTopos.{u, u + 1} (pullback p q) :=
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  isInfinityTopos_of_joyalHomotopyCartesian
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hY hpL hqL

/-- `PullbackToposHypothesis` (HTT Proposition 6.3.2.2(1) for strict pullbacks along categorical
fibrations) holds. -/
theorem pullbackToposHypothesis : PullbackToposHypothesis.{u} :=
  fun hX hB hY p q hp hpL hqL ↦ isInfinityTopos_pullback_topos p q hp hX hB hY hpL hqL

/-- **HTT Proposition 6.3.2.3, existence of limits.** The ∞-category `LTop` of ∞-topoi and
left exact, colimit-preserving functors admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_LTop :
    AdmitsSmallLimitsOfSize.{u, u + 2} (LTop.{u} : SSet.{u + 2}) :=
  admitsSmallLimitsOfSize_LTop_of_pullbackTopos pullbackToposHypothesis

/-- **HTT Proposition 6.3.2.3, preservation of limits.** The inclusion `LTop ⊆ Cat̂∞` preserves
all `u`-small limits. -/
theorem preservesSmallLimitsOfSize_LTop_ι :
    PreservesSmallLimitsOfSize.{u, u + 2} LTop.{u}.ι :=
  preservesSmallLimitsOfSize_LTop_ι_of_pullbackTopos pullbackToposHypothesis

end HigherToposTheory
