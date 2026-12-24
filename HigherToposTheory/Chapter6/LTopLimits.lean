module

public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter5.HomotopyPullbackColimits
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.RightExactInvariance
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.LTopProducts
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport
public import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import all HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import all HigherToposTheory.Chapter6.CatInfinityStrictLimits
import all HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Pullbacks in `Cat̂∞`, HTT Proposition 6.3.2.2, and HTT Proposition 6.3.2.3

This module establishes:

1. **Strict pullbacks in `largeCatInfinity.{u}`** (`isLimitDiagram_largeCatInfinityPullbackCone`,
   `admitsPullbacks_largeCatInfinity`): for any categorical fibration `p : X ⟶ Y` and functor
   `q : B ⟶ Y` of quasicategories in `SSet.{u + 1}`, the strict pullback `pullback p q` is a
   pullback in `largeCatInfinity.{u}`, and arbitrary cospans admit pullbacks by categorical
   fibration replacement.
2. **Limits, colimits, and equivalence invariance of ∞-topoi**
   (`admitsSmallLimitsOfSize_of_isInfinityTopos`, `admitsSmallColimitsOfSize_of_isInfinityTopos`,
   `isInfinityTopos_of_categoricalEquivalence`, `isLTopMorphism_of_categoricalEquivalence`):
   every ∞-topos admits all `u`-small limits and colimits, and both `IsInfinityTopos` and
   `IsLTopMorphism` are invariant under categorical equivalences.
3. **Preservation and detection half of
   [HTT Proposition 6.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621)**
   (`isLTopMorphism_of_joyalHomotopyCartesian_iff`, `isLTopMorphism_pullback_legs`,
   `isLTopMorphism_into_pullback_iff`): unconditionally, in any Joyal homotopy Cartesian square
   of `LTop`-morphisms between ∞-topoi, the projection legs are `LTop`-morphisms and detect
   `LTop`-morphisms into the homotopy pullback (via HTT Lemma 5.4.5.5 and its limit dual).
4. **Conditional assembly of
   [HTT Proposition 6.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622)**
   (`admitsSmallLimitsOfSize_LTop_of_pullbackTopos`,
   `preservesSmallLimitsOfSize_LTop_ι_of_pullbackTopos`): combining the unconditional small
   products in `LTop` (HTT Proposition 6.3.2.1), the unconditional preservation/detection half of
   HTT Proposition 6.3.2.2, and the dual small-limit reduction (HTT 4.4.2.6/4.4.2.7), the full
   statement of HTT Proposition 6.3.2.3 reduces to the single explicit upstream hypothesis
   `PullbackToposHypothesis.{u}` (HTT Proposition 6.3.2.2(1): that the strict pullback of two
   `LTop`-morphisms of ∞-topoi along a categorical fibration is again an ∞-topos, which in HTT
   relies on accessibility of homotopy pullbacks 5.4.6.6 / 5.5.3.12 and Giraud's theorem 6.1.0.6).
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

/-- Negated inequality helper for `SquarePoset.{v}` without universe metavariables. -/
theorem not_le_squarePoset {a b : SquarePoset.{v}} (h : ¬ a.down ≤ b.down) : ¬ a ≤ b :=
  fun h' ↦ h h'

private def fin3Skip (i x : Fin 3) : Fin 2 :=
  match i, x with
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 0
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 0 => 0
  | 1, 0 => 0
  | 1, 2 => 1
  | 1, 1 => 0

private theorem fin3Skip_mono :
    ∀ (i x y : Fin 3), x ≤ y → x ≠ i → y ≠ i → fin3Skip i x ≤ fin3Skip i y := by decide

private theorem fin3Skip_succAbove :
    ∀ (i x : Fin 3), x ≠ i → i.succAbove (fin3Skip i x) = x := by decide

private theorem fin3_succAbove_eq_const :
    ∀ (i j : Fin 3), i ≠ j → ∀ (a0 ak b0 bk : Fin 2),
      i.succAbove a0 = j.succAbove b0 → i.succAbove ak = j.succAbove bk → ak = a0 ∧ bk = b0 := by
  decide

private theorem fin3_succAbove_pair_20 :
    ∀ (v w : Fin 2), (2 : Fin 3).succAbove v = (0 : Fin 3).succAbove w → v = 1 ∧ w = 0 := by decide

private theorem fin3_succAbove_pair_21 :
    ∀ (v w : Fin 2), (2 : Fin 3).succAbove v = (1 : Fin 3).succAbove w → v = 0 ∧ w = 0 := by decide

private theorem fin3_succAbove_pair_01 :
    ∀ (v w : Fin 2), (0 : Fin 3).succAbove v = (1 : Fin 3).succAbove w → v = 1 ∧ w = 1 := by decide

/-- The thin 6-element poset `CospanPoset × Fin 2` indexing a cospan equivalence cylinder. -/
@[ext]
structure CospanCylPoset : Type v where
  pos : CospanPoset.{v}
  step : Fin 2

instance : PartialOrder CospanCylPoset.{v} where
  le a b := a.pos ≤ b.pos ∧ a.step ≤ b.step
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := CospanCylPoset.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

/-- Small 6-element index classifying the objects of `CospanCylPoset`. -/
private inductive CospanCylIdx : Type where
  | x0
  | x1
  | b0
  | b1
  | y0
  | y1

private def cospanCylIdxOf (a : CospanCylPoset.{v}) : CospanCylIdx :=
  match h : a.pos.down.1, a.step with
  | (1, 0), 0 => .x0
  | (1, 0), 1 => .x1
  | (0, 1), 0 => .b0
  | (0, 1), 1 => .b1
  | (1, 1), 0 => .y0
  | (1, 1), 1 => .y1
  | (0, 0), _ => (a.pos.down.2 h).elim

private def cospanCylIdxLE (a b : CospanCylIdx) : Prop :=
  match a, b with
  | .x0, .x0 => True
  | .x0, .x1 => True
  | .x0, .y0 => True
  | .x0, .y1 => True
  | .x1, .x1 => True
  | .x1, .y1 => True
  | .b0, .b0 => True
  | .b0, .b1 => True
  | .b0, .y0 => True
  | .b0, .y1 => True
  | .b1, .b1 => True
  | .b1, .y1 => True
  | .y0, .y0 => True
  | .y0, .y1 => True
  | .y1, .y1 => True
  | _, _ => False

private theorem cospanCylIdxLE_of_le {a b : CospanCylPoset.{v}} (h : a ≤ b) :
    cospanCylIdxLE (cospanCylIdxOf a) (cospanCylIdxOf b) := by
  rcases a with ⟨⟨⟨⟨a₁, a₂⟩, ha⟩⟩, ta⟩
  rcases b with ⟨⟨⟨⟨b₁, b₂⟩, hb⟩⟩, tb⟩
  have h1 : (a₁, a₂) ≤ (b₁, b₂) := ULift.up_le.{0, v}.1 h.1
  have h2 : ta ≤ tb := h.2
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases ta <;>
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases tb <;>
    first
    | exact (ha rfl).elim
    | exact (hb rfl).elim
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)
    | trivial

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Strict pullbacks in `largeCatInfinity.{u}` -/

/-- The strict pullback of a categorical fibration of quasicategories is a quasicategory. -/
theorem quasicategory_pullback_of_categoricalFibration {X B Y : SSet.{v}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p) :
    (pullback p q).Quasicategory := by
  have hpIso : quasicategoryIsofibrations p :=
    (categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp
  have hsnd : InnerFibration (pullback.snd p q) :=
    ((quasicategoryIsofibrations_iff (pullback.snd p q)).1
      (quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasPullback p q) hpIso)).1
  exact quasicategory_of_innerFibration (pullback.snd p q)

/-- Object assignment of a strict pullback square on `SquarePoset`. -/
def pullbackSquareObj {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    (a : SquarePoset.{u + 2}) : SmallQuasicategory.{u + 1} :=
  letI : X.1.Quasicategory := X.2
  letI : B.1.Quasicategory := B.2
  letI : Y.1.Quasicategory := Y.2
  match a.down with
  | (0, 0) => ⟨pullback p q, quasicategory_pullback_of_categoricalFibration p q hp⟩
  | (1, 0) => X
  | (0, 1) => B
  | (1, 1) => Y

/-- Arrow assignment of a strict pullback square on `SquarePoset`. -/
def pullbackSquareMap {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
    (pullbackSquareObj p q hp a).1 ⟶ (pullbackSquareObj p q hp b).1 :=
  match a, b, h with
  | ⟨(0, 0)⟩, ⟨(0, 0)⟩, _ => 𝟙 _
  | ⟨(0, 0)⟩, ⟨(1, 0)⟩, _ => pullback.fst p q
  | ⟨(0, 0)⟩, ⟨(0, 1)⟩, _ => pullback.snd p q
  | ⟨(0, 0)⟩, ⟨(1, 1)⟩, _ => pullback.fst p q ≫ p
  | ⟨(1, 0)⟩, ⟨(1, 0)⟩, _ => 𝟙 _
  | ⟨(1, 0)⟩, ⟨(1, 1)⟩, _ => p
  | ⟨(0, 1)⟩, ⟨(0, 1)⟩, _ => 𝟙 _
  | ⟨(0, 1)⟩, ⟨(1, 1)⟩, _ => q
  | ⟨(1, 1)⟩, ⟨(1, 1)⟩, _ => 𝟙 _
  | ⟨(1, 0)⟩, ⟨(0, 0)⟩, h => (not_le_squarePoset (by decide) h).elim
  | ⟨(1, 0)⟩, ⟨(0, 1)⟩, h => (not_le_squarePoset (by decide) h).elim
  | ⟨(0, 1)⟩, ⟨(0, 0)⟩, h => (not_le_squarePoset (by decide) h).elim
  | ⟨(0, 1)⟩, ⟨(1, 0)⟩, h => (not_le_squarePoset (by decide) h).elim
  | ⟨(1, 1)⟩, ⟨(0, 0)⟩, h => (not_le_squarePoset (by decide) h).elim
  | ⟨(1, 1)⟩, ⟨(1, 0)⟩, h => (not_le_squarePoset (by decide) h).elim
  | ⟨(1, 1)⟩, ⟨(0, 1)⟩, h => (not_le_squarePoset (by decide) h).elim

private theorem pullbackSquareMap_comp {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    {a b c : SquarePoset.{u + 2}} (hab : a ≤ b) (hbc : b ≤ c) :
    pullbackSquareMap p q hp hab ≫ pullbackSquareMap p q hp hbc =
      pullbackSquareMap p q hp (hab.trans hbc) := by
  rcases a with ⟨⟨a₁, a₂⟩⟩
  rcases b with ⟨⟨b₁, b₂⟩⟩
  rcases c with ⟨⟨c₁, c₂⟩⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    first
    | exact (not_le_squarePoset (by decide) hab).elim
    | exact (not_le_squarePoset (by decide) hbc).elim
    | simp [pullbackSquareMap, pullback.condition]

/-- The strict pullback square on `SquarePoset.{u + 2}` in the underlying ordinary category of
`catInfinitySimplicial.{u + 1}`. -/
def largeCatInfinityPullbackFunctor {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p) :
    SquarePoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} where
  obj a := pullbackSquareObj p q hp a
  map {a b} h :=
    (eHomEquiv SSet.{u + 2}).symm
      (catInfinity.homPointEquiv (pullbackSquareObj p q hp a) (pullbackSquareObj p q hp b)
        (pullbackSquareMap p q hp (leOfHom h)))
  map_id a := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id]
    have hId : pullbackSquareMap p q hp (leOfHom (𝟙 a)) = 𝟙 (pullbackSquareObj p q hp a).1 := by
      rcases a with ⟨⟨a₁, a₂⟩⟩
      fin_cases a₁ <;> fin_cases a₂ <;> rfl
    rw [hId]
    exact catInfinity.homPointEquiv_id _
  map_comp {a b c} f g := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.homPointEquiv _ _ (pullbackSquareMap p q hp ((leOfHom f).trans (leOfHom g))) = _
    rw [← pullbackSquareMap_comp p q hp (leOfHom f) (leOfHom g)]
    exact catInfinity.homPointEquiv_comp _ _

/-- The explicit strict pullback cone in `largeCatInfinity.{u}` associated to a categorical
fibration `p : X ⟶ Y` and a functor `q : B ⟶ Y`. -/
def largeCatInfinityPullbackCone {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p) :
    simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  squareConeChart.{u + 2} ≫
    nerveMap (largeCatInfinityPullbackFunctor p q hp) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})

private theorem simplicialULiftExpComparison_naturality_right {A B C : SSet.{v}} (f : B ⟶ C) :
    (SSet.uliftFunctor.{v + 1, v}).map ((ihom A).map f) ≫
        simplicialULiftExpComparison.{v, v + 1} A C =
      simplicialULiftExpComparison.{v, v + 1} A B ≫
        (ihom ((SSet.uliftFunctor.{v + 1, v}).obj A)).map ((SSet.uliftFunctor.{v + 1, v}).map f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    uncurry_natural_left, uncurry_eq]
  have hEv : ((SSet.uliftFunctor.{v + 1, v}).obj A) ◁
      (ihom ((SSet.uliftFunctor.{v + 1, v}).obj A)).map ((SSet.uliftFunctor.{v + 1, v}).map f) ≫
      (ihom.ev ((SSet.uliftFunctor.{v + 1, v}).obj A)).app ((SSet.uliftFunctor.{v + 1, v}).obj C) =
      (ihom.ev ((SSet.uliftFunctor.{v + 1, v}).obj A)).app ((SSet.uliftFunctor.{v + 1, v}).obj B) ≫
      (SSet.uliftFunctor.{v + 1, v}).map f :=
    (ihom.ev ((SSet.uliftFunctor.{v + 1, v}).obj A)).naturality ((SSet.uliftFunctor.{v + 1, v}).map f)
  rw [hEv]
  conv_rhs =>
    rw [← Category.assoc, ← uncurry_eq, simplicialULiftExpComparison, uncurry_curry]
  rw [← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun x ↦ _ ≫ (SSet.uliftFunctor.{v + 1, v}).map x) ((ihom.ev A).naturality f)

private theorem homIsoULiftEquivalenceCore_naturality {Z C D : SmallQuasicategory.{v}}
    (f : C.1 ⟶ D.1) :
    eHomWhiskerLeft SSet.{v + 1}
        (show ForgetEnrichment SSet.{v + 1} catInfinitySimplicial.{v} from Z)
        ((eHomEquiv SSet.{v + 1}).symm (catInfinity.homPointEquiv C D f)) ≫
      (catInfinity.homIsoULiftEquivalenceCore Z D).hom =
      (catInfinity.homIsoULiftEquivalenceCore Z C).hom ≫
        (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCoreMap ((ihom Z.1).map f)) := by
  let : IsIso (simplicialULiftExpComparison.{v, v + 1} Z.1 D.1) :=
    isIso_simplicialULiftExpComparison.{v, v + 1} Z.1 D.1
  let m := (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCore ((ihom Z.1).obj D.1)).ι ≫
      simplicialULiftExpComparison.{v, v + 1} Z.1 D.1
  have hm : Mono m := mono_comp _ _
  apply (cancel_mono m).1
  dsimp only [m]
  rw [Category.assoc, catInfinity.homIsoULiftEquivalenceCore_hom_comp,
    catInfinity_eHomWhiskerLeft_homInclusion, Category.assoc,
    ← Category.assoc ((SSet.uliftFunctor.{v + 1, v}).map (equivalenceCoreMap _)),
    ← Functor.map_comp, equivalenceCoreMap_ι, Functor.map_comp, Category.assoc,
    simplicialULiftExpComparison_naturality_right, ← Category.assoc, ← Category.assoc]
  rw [Category.assoc (catInfinity.homIsoULiftEquivalenceCore Z C).hom,
    catInfinity.homIsoULiftEquivalenceCore_hom_comp]

/-- Transfer `isLimitDiagram_strictKanSquare` from `liftedSquareConeChart` to `strictKanCone`. -/
theorem isLimitDiagram_strictKanCone_square (H : SquarePoset.{v} ⥤ SSet.{v})
    (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{v}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{v}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{v}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{v}) ⟶ ⟨(1, 1)⟩)
    (hpb : IsPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂))
    (hfib : Fibration (H.map g₁) ∨ Fibration (H.map g₂)) :
    IsLimitDiagram (strictKanCone squareConeChart.{v} H hH) := by
  have hSq := isLimitDiagram_strictKanSquare H hH f₁ f₂ g₁ g₂ hpb hfib
  let e : (SSet.uliftFunctor.{v + 1, v}).obj (Λ[2, 2] : SSet.{v}) ≅ (Λ[2, 2] : SSet.{v + 1}) :=
    uliftHornIso.{v, v + 1} 2 2
  have hConeEq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v + 1}) ×ₘ e.hom) ≫
      (liftedSquareConeChart.{v} ≫ strictKanDiagramNerve H hH) =
      strictKanCone squareConeChart.{v} H hH := by
    dsimp only [liftedSquareConeChart, liftedHornConeIso, strictKanCone]
    rw [Iso.trans_inv, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← Category.assoc (simplicialJoinBifunctor.map _)]
    have hCancel : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v + 1}) ×ₘ e.hom) ≫
        (simplicialLeftConeFunctor.mapIso e).inv = 𝟙 _ :=
      (simplicialLeftConeFunctor.mapIso e).hom_inv_id
    rw [hCancel, Category.id_comp]
  rw [← hConeEq]
  exact (isLimitDiagram_precomp_iso_iff e _).2 hSq

private abbrev pullbackSmallQuasicategory {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p) :
    SmallQuasicategory.{u + 1} :=
  ⟨pullback p q, by
    let : X.1.Quasicategory := X.2; let : B.1.Quasicategory := B.2; let : Y.1.Quasicategory := Y.2
    exact quasicategory_pullback_of_categoricalFibration p q hp⟩

private theorem isPullback_uliftCore_ihom_pullback {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    (Z : SmallQuasicategory.{u + 1}) :
    IsPullback
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map (pullback.fst p q))))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map (pullback.snd p q))))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map p)))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map q))) := by
  let : X.1.Quasicategory := X.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hpIso : quasicategoryIsofibrations p :=
    (categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp
  have hpIhom : quasicategoryIsofibrations ((ihom Z.1).map p) := isofibration_ihomMap hpIso Z.1
  have hPbIhom : IsPullback ((ihom Z.1).map (pullback.fst p q))
      ((ihom Z.1).map (pullback.snd p q)) ((ihom Z.1).map p) ((ihom Z.1).map q) :=
    (IsPullback.of_hasPullback p q).map (ihom Z.1)
  have hPbCore : IsPullback (equivalenceCoreMap ((ihom Z.1).map (pullback.fst p q)))
      (equivalenceCoreMap ((ihom Z.1).map (pullback.snd p q)))
      (equivalenceCoreMap ((ihom Z.1).map p))
      (equivalenceCoreMap ((ihom Z.1).map q)) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations hPbIhom.flip hpIhom).flip
  exact hPbCore.map SSet.uliftFunctor.{u + 2, u + 1}

private theorem isPullback_of_iso_helper {C : Type*} [Category C]
    {P X B Y P' X' B' Y' : C}
    {f₁ : P ⟶ X} {f₂ : P ⟶ B} {g₁ : X ⟶ Y} {g₂ : B ⟶ Y}
    {f₁' : P' ⟶ X'} {f₂' : P' ⟶ B'} {g₁' : X' ⟶ Y'} {g₂' : B' ⟶ Y'}
    (h : IsPullback f₁ f₂ g₁ g₂)
    (eP : P ≅ P') (eX : X ≅ X') (eB : B ≅ B') (eY : Y ≅ Y')
    (h₁ : f₁ ≫ eX.hom = eP.hom ≫ f₁') (h₂ : f₂ ≫ eB.hom = eP.hom ≫ f₂')
    (h₃ : g₁ ≫ eY.hom = eX.hom ≫ g₁') (h₄ : g₂ ≫ eY.hom = eB.hom ≫ g₂') :
    IsPullback f₁' f₂' g₁' g₂' :=
  IsPullback.of_iso h eP eX eB eY h₁ h₂ h₃ h₄

private theorem isPullback_enrichedHom_pullback {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    (Z : SmallQuasicategory.{u + 1}) :
    let P := pullbackSmallQuasicategory p q hp
    let w {C D : SmallQuasicategory.{u + 1}} (f : C.1 ⟶ D.1) :=
      eHomWhiskerLeft SSet.{u + 2}
        (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C D f))
    IsPullback (w (C := P) (D := X) (pullback.fst p q)) (w (C := P) (D := B) (pullback.snd p q))
      (w (C := X) (D := Y) p) (w (C := B) (D := Y) q) := by
  intro P w
  have hPbUL := isPullback_uliftCore_ihom_pullback p q hp Z
  have hNat {C D : SmallQuasicategory.{u + 1}} (f : C.1 ⟶ D.1) :
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map f)) ≫
          (catInfinity.homIsoULiftEquivalenceCore Z D).inv =
        (catInfinity.homIsoULiftEquivalenceCore Z C).inv ≫ w f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (homIsoULiftEquivalenceCore_naturality (Z := Z) f).symm
  exact isPullback_of_iso_helper hPbUL
    (catInfinity.homIsoULiftEquivalenceCore Z P).symm
    (catInfinity.homIsoULiftEquivalenceCore Z X).symm
    (catInfinity.homIsoULiftEquivalenceCore Z B).symm
    (catInfinity.homIsoULiftEquivalenceCore Z Y).symm
    (hNat (C := P) (D := X) (pullback.fst p q))
    (hNat (C := P) (D := B) (pullback.snd p q))
    (hNat (C := X) (D := Y) p)
    (hNat (C := B) (D := Y) q)

private theorem fibration_enrichedHom_pullback {X Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    (Z : SmallQuasicategory.{u + 1}) :
    Fibration (eHomWhiskerLeft SSet.{u + 2}
      (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
      ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X Y p))) := by
  let : X.1.Quasicategory := X.2
  let : Y.1.Quasicategory := Y.2
  have hpIso : quasicategoryIsofibrations p :=
    (categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp
  have hpIhom : quasicategoryIsofibrations ((ihom Z.1).map p) := isofibration_ihomMap hpIso Z.1
  have hFibCore : Fibration (equivalenceCoreMap ((ihom Z.1).map p)) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _ hpIhom
  have hFibUL : Fibration ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap ((ihom Z.1).map p))) :=
    SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2} _
  have hEq : eHomWhiskerLeft SSet.{u + 2}
        (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X Y p)) =
      (catInfinity.homIsoULiftEquivalenceCore Z X).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map p)) ≫
      (catInfinity.homIsoULiftEquivalenceCore Z Y).inv := by
    rw [← Category.assoc, ← homIsoULiftEquivalenceCore_naturality (Z := Z) p, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hEq, HomotopicalAlgebra.fibration_iff]
  exact (SSet.modelCategoryQuillen.J.rlp).comp_mem _ _
    ((SSet.modelCategoryQuillen.J.rlp).of_isIso _)
    ((SSet.modelCategoryQuillen.J.rlp).comp_mem _ _
      ((HomotopicalAlgebra.fibration_iff _).1 hFibUL)
      ((SSet.modelCategoryQuillen.J.rlp).of_isIso _))

/-- **Strict pullbacks along categorical fibrations are pullbacks in `largeCatInfinity.{u}`.** -/
theorem isLimitDiagram_largeCatInfinityPullbackCone {X B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p) :
    IsLimitDiagram (largeCatInfinityPullbackCone p q hp) := by
  let F := largeCatInfinityPullbackFunctor p q hp
  apply isLimitDiagram_strictCoherentCone_of_strictKanCone (B := catInfinitySimplicial.{u + 1})
    catInfinity.kanComplex_hom F squareConeChart.{u + 2}
  intro Z
  let H := enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} F Z
  have hH : ∀ a, (H.obj a).KanComplex := fun a ↦ catInfinity.kanComplex_hom Z (F.obj a)
  let f₁ : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₁ : (⟨(1, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₂ : (⟨(0, 1)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  exact isLimitDiagram_strictKanCone_square H hH f₁ f₂ g₁ g₂
    (isPullback_enrichedHom_pullback p q hp Z)
    (Or.inl (fibration_enrichedHom_pullback p hp Z))

/-! ### Section 2: Limits, colimits, and equivalence invariance of ∞-topoi -/

/-- Every ∞-topos admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ c : simplicialLeftCone K ⟶ X,
        simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  obtain ⟨C, hC, L, R, hAdj, hR, _, _, _⟩ := hX
  let : C.Quasicategory := hC
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (by intros; rfl)
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let : X.Quasicategory := by obtain ⟨M, _, _⟩ := hAdj; exact M.targetQuasicategory
  intro K _ d
  refine ReflectiveTargetLimits.exists_target_limit hAdj hR (fun b ↦ ?_) d
  obtain ⟨c, hc, hLim⟩ := (exists_limitAndColimitDiagrams_presheaves (b ≫ e.hom)).1
  refine ⟨c ≫ e.inv, ?_, ?_⟩
  · change (simplicialLeftConeDiagram.app K ≫ c) ≫ e.inv = b
    rw [hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  · exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c).2 hLim

/-- Every ∞-topos admits all `u`-small colimits. -/
theorem admitsSmallColimitsOfSize_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ c : simplicialRightCone K ⟶ X,
        simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨C, hC, L, R, hAdj, hR, _, _, _⟩ := hX
  let : C.Quasicategory := hC
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ presheaves C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (by intros; rfl)
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  intro K _ d
  refine IsLocalizationFunctor.hasColimitsOfShape ⟨R, hAdj, hR⟩ (fun b ↦ ?_) d
  obtain ⟨c, hc, hCol⟩ := (exists_limitAndColimitDiagrams_presheaves (b ≫ e.hom)).2
  refine ⟨c ≫ e.inv, ?_, ?_⟩
  · change (simplicialRightConeDiagram.app K ≫ c) ≫ e.inv = b
    rw [hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c).2 hCol

/-- A categorical equivalence between quasicategories is an `LTop`-morphism. -/
theorem isLTopMorphism_of_categoricalEquivalence {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) :
    IsLTopMorphism.{u} e := by
  refine ⟨fun {_} _ q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq,
    fun _ _ q hq ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq⟩

/-- Postcomposing with a categorical equivalence preserves and reflects `IsLTopMorphism`. -/
theorem isLTopMorphism_comp_iff_of_categoricalEquivalence_right {X Y Z : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (f : X ⟶ Y) {e : Y ⟶ Z} (he : SSet.categoricalEquivalences e) :
    IsLTopMorphism.{u} (f ≫ e) ↔ IsLTopMorphism.{u} f := by
  refine ⟨fun h ↦ ⟨fun {_} _ q hq ↦ ?_, fun K _ q hq ↦ ?_⟩,
    fun hf ↦ hf.comp (isLTopMorphism_of_categoricalEquivalence he)⟩
  · have := h.1 q hq
    rw [← Category.assoc] at this
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences he (q ≫ f)).1 this
  · have := h.2 K q hq
    rw [← Category.assoc] at this
    exact (isLimitDiagram_comp_iff_of_categoricalEquivalences he (q ≫ f)).1 this

private theorem categoricalEquivalences_of_homotopyInverse {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y} {s : Y ⟶ X}
    (hs₁ : AreHomotopic (e ≫ s) (𝟙 X)) (hs₂ : AreHomotopic (s ≫ e) (𝟙 Y)) :
    SSet.categoricalEquivalences s :=
  (categoricalEquivalences_iff_exists_inverse s).2
    ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₂,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁⟩

/-- Precomposing with a categorical equivalence preserves and reflects `IsLTopMorphism`. -/
theorem isLTopMorphism_comp_iff_of_categoricalEquivalence_left {X Y Z : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) (f : Y ⟶ Z) :
    IsLTopMorphism.{u} (e ≫ f) ↔ IsLTopMorphism.{u} f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ (isLTopMorphism_of_categoricalEquivalence he).comp hf⟩
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s := categoricalEquivalences_of_homotopyInverse hs₁ hs₂
  have hHom : AreHomotopic (s ≫ e ≫ f) f := by
    have := hs₂.comp_right f
    rwa [Category.assoc, Category.id_comp] at this
  exact (isLTopMorphism_iff_of_areHomotopic hHom).1
    ((isLTopMorphism_of_categoricalEquivalence hsCat).comp h)

/-- Being an ∞-topos is invariant under categorical equivalences. -/
theorem isInfinityTopos_of_categoricalEquivalence {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e)
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} Y := by
  obtain ⟨C, hC, L, R, hAdj, hR, hLex, κ, hCont⟩ := hX
  let : C.Quasicategory := hC
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s := categoricalEquivalences_of_homotopyInverse hs₁ hs₂
  have hAdj' : IsQuasicategoryLeftAdjoint (L ≫ e) (s ≫ R) := by
    have hAdjE : IsQuasicategoryLeftAdjoint e s :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁ hs₂
    exact isQuasicategoryLeftAdjoint_comp L e R s hAdj hAdjE
  have hsFF : SimplicialMap.IsFullyFaithful s :=
    ((EnrichedEquivalence.isEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences s hsCat)).1
  have hR' : SimplicialMap.IsFullyFaithful (s ≫ R) :=
    SimplicialMap.IsFullyFaithful.comp hsFF hR
  have hLexE : IsLeftExact e := by
    let : X.op.Quasicategory := quasicategory_op
    let : Y.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op e _).2
      (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff e).2 he))
  have hLex' : IsLeftExact (L ≫ e) := hLex.comp hLexE
  have hHom : AreHomotopic ((L ≫ e) ≫ (s ≫ R)) (L ≫ R) := by
    have h1 : AreHomotopic ((e ≫ s) ≫ R) R := by
      simpa only [Category.id_comp] using hs₁.comp_right R
    have h2 : AreHomotopic (L ≫ (e ≫ s) ≫ R) (L ≫ R) := h1.comp_left L
    simpa only [Category.assoc] using h2
  have hCont' : IsKappaContinuousOfSize ((L ≫ e) ≫ (s ≫ R)) κ :=
    { sourceQuasicategory := hCont.sourceQuasicategory
      targetQuasicategory := hCont.targetQuasicategory
      isRegular := hCont.isRegular
      exists_colimit := hCont.exists_colimit
      preserves_colimit := fun hK c hc ↦
        (isColimitDiagram_comp_iff_of_areHomotopic hHom c).2 (hCont.preserves_colimit hK c hc) }
  exact ⟨C, hC, L ≫ e, s ≫ R, hAdj', hR', hLex', κ, hCont'⟩

/-! ### Section 3: Unconditional preservation and detection half of HTT Proposition 6.3.2.2 -/

/-- **HTT Proposition 6.3.2.2 (preservation and detection half, unconditional).**
In any Joyal homotopy Cartesian square of quasicategories where `X, B, Y` are ∞-topoi and
`p, q` are `LTop`-morphisms, a functor `f : Z ⟶ P` from any quasicategory `Z` is an
`LTop`-morphism if and only if both `f ≫ a` and `f ≫ b` are `LTop`-morphisms. -/
theorem isLTopMorphism_of_joyalHomotopyCartesian_iff
    {P X B Y Z : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q)
    (f : Z ⟶ P) :
    IsLTopMorphism.{u} f ↔ IsLTopMorphism.{u} (f ≫ a) ∧ IsLTopMorphism.{u} (f ≫ b) := by
  have hCol (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (c : simplicialRightCone K ⟶ P) :
      IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) :=
    (sq.colimits K
      (admitsSmallColimitsOfSize_of_isInfinityTopos hX K)
      (admitsSmallColimitsOfSize_of_isInfinityTopos hB K)
      (fun c hc ↦ hp.1 c hc) (fun c hc ↦ hq.1 c hc)).1 c
  have hLim (K : SSet.{u + 1}) [SSet.Finite K] (c : simplicialLeftCone K ⟶ P) :
      IsLimitDiagram c ↔ IsLimitDiagram (c ≫ a) ∧ IsLimitDiagram (c ≫ b) := by
    let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    exact (sq.limits K
      (admitsSmallLimitsOfSize_of_isInfinityTopos hX K)
      (admitsSmallLimitsOfSize_of_isInfinityTopos hB K)
      (fun c hc ↦ hp.2 K c hc) (fun c hc ↦ hq.2 K c hc)).1 c
  constructor
  · intro hf
    refine ⟨⟨fun {K} _ c hc ↦ ?_, fun K _ c hc ↦ ?_⟩, ⟨fun {K} _ c hc ↦ ?_, fun K _ c hc ↦ ?_⟩⟩
    · rw [← Category.assoc]; exact ((hCol K (c ≫ f)).1 (hf.1 c hc)).1
    · rw [← Category.assoc]; exact ((hLim K (c ≫ f)).1 (hf.2 K c hc)).1
    · rw [← Category.assoc]; exact ((hCol K (c ≫ f)).1 (hf.1 c hc)).2
    · rw [← Category.assoc]; exact ((hLim K (c ≫ f)).1 (hf.2 K c hc)).2
  · rintro ⟨hfa, hfb⟩
    refine ⟨fun {K} _ c hc ↦ (hCol K (c ≫ f)).2 ?_, fun K _ c hc ↦ (hLim K (c ≫ f)).2 ?_⟩
    · exact ⟨by simpa only [Category.assoc] using hfa.1 c hc,
        by simpa only [Category.assoc] using hfb.1 c hc⟩
    · exact ⟨by simpa only [Category.assoc] using hfa.2 K c hc,
        by simpa only [Category.assoc] using hfb.2 K c hc⟩

/-- In a Joyal homotopy Cartesian square of `LTop`-morphisms between ∞-topoi, both projections
are `LTop`-morphisms (HTT Proposition 6.3.2.2(2), unconditional). -/
theorem isLTopMorphism_of_joyalHomotopyCartesian_legs
    {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hp : IsLTopMorphism.{u} p) (hq : IsLTopMorphism.{u} q) :
    IsLTopMorphism.{u} a ∧ IsLTopMorphism.{u} b := by
  have h := (isLTopMorphism_of_joyalHomotopyCartesian_iff sq hX hB hp hq (𝟙 P)).1
    (isLTopMorphism_id P)
  simpa only [Category.id_comp] using h

/-- A strict pullback square along a categorical fibration is Joyal homotopy Cartesian. -/
theorem isJoyalHomotopyCartesian_pullback_of_categoricalFibration
    {X B Y : SSet.{v}} [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p) :
    IsJoyalHomotopyCartesian (pullback.fst p q) (pullback.snd p q) p q := by
  refine ⟨⟨pullback.condition⟩, X, B, inferInstance, p, q, 𝟙 X, 𝟙 B,
    Category.id_comp p, Category.id_comp q, hp,
    SSet.categoricalEquivalences.id_mem X, SSet.categoricalEquivalences.id_mem B, ?_⟩
  have hGap : joyalPullbackGap ⟨pullback.condition⟩ (𝟙 X) (𝟙 B)
      (Category.id_comp p) (Category.id_comp q) = 𝟙 (pullback p q) := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.comp_id, Category.id_comp]
    · rw [joyalPullbackGap_snd, Category.comp_id, Category.id_comp]
  rw [hGap]
  exact SSet.categoricalEquivalences.id_mem _

/-- Detection of `LTop`-morphisms into a strict pullback along a categorical fibration. -/
theorem isLTopMorphism_into_pullback_iff {X B Y Z : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q)
    (f : Z ⟶ pullback p q) :
    IsLTopMorphism.{u} f ↔
      IsLTopMorphism.{u} (f ≫ pullback.fst p q) ∧ IsLTopMorphism.{u} (f ≫ pullback.snd p q) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact isLTopMorphism_of_joyalHomotopyCartesian_iff
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL f

/-- The projections from a strict pullback of `LTop`-morphisms along a categorical fibration are
`LTop`-morphisms. -/
theorem isLTopMorphism_pullback_legs {X B Y : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) (hp : SSet.categoricalFibrations p)
    (hX : IsInfinityTopos.{u, u + 1} X) (hB : IsInfinityTopos.{u, u + 1} B)
    (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    IsLTopMorphism.{u} (pullback.fst p q) ∧ IsLTopMorphism.{u} (pullback.snd p q) := by
  let : (pullback p q).Quasicategory := quasicategory_pullback_of_categoricalFibration p q hp
  exact isLTopMorphism_of_joyalHomotopyCartesian_legs
    (isJoyalHomotopyCartesian_pullback_of_categoricalFibration p q hp) hX hB hpL hqL

/-! ### Section 4: Cospan replacement and arbitrary pullbacks in `largeCatInfinity.{u}` and `LTop.{u}` -/

private theorem areHomotopic_to_ulift_funSpace_iso {C D : SmallQuasicategory.{v}}
    {f g : C.1 ⟶ D.1} (h : AreHomotopic f g) :
    ∃ e : Edge (SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{v + 1, v}).map f)))
        (SSet.unitHomEquiv (catInfinity.funSpace C D)
          (curry' ((SSet.uliftFunctor.{v + 1, v}).map g))),
      IsIso (HomotopyCategory.homMk e) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  obtain ⟨eIso⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  let φ : (SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1) ≅ catInfinity.funSpace C D :=
    @asIso _ _ _ _ (simplicialULiftExpComparison.{v, v + 1} C.1 D.1)
      (isIso_simplicialULiftExpComparison.{v, v + 1} C.1 D.1)
  have hUpVert (k : C.1 ⟶ D.1) :
      φ.hom.app (op ⦋0⦌) (ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm k)) =
        SSet.unitHomEquiv (catInfinity.funSpace C D)
          (curry' ((SSet.uliftFunctor.{v + 1, v}).map k)) := by
    let v0 : ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1)) _⦋0⦌ :=
      ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm k)
    apply (SSet.unitHomEquiv (catInfinity.funSpace C D)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    have hUnit : (SSet.unitHomEquiv ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1))).symm v0 =
        Functor.LaxMonoidal.ε SSet.uliftFunctor.{v + 1, v} ≫
          (SSet.uliftFunctor.{v + 1, v}).map (curry' k) := by
      ext d x; rfl
    have hComp : (SSet.unitHomEquiv (catInfinity.funSpace C D)).symm (φ.hom.app (op ⦋0⦌) v0) =
        (SSet.unitHomEquiv ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1))).symm v0 ≫
          φ.hom := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change φ.hom.app (op ⦋0⦌) v0 =
        φ.hom.app (op ⦋0⦌) (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v0))
      rw [Equiv.apply_symm_apply]
    rw [hComp, hUnit, Category.assoc]
    change uncurry (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v + 1, v} ≫
      (SSet.uliftFunctor.{v + 1, v}).map (curry' k) ≫ simplicialULiftExpComparison.{v, v + 1} C.1 D.1) = _
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_natural_left, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← CategoryTheory.Functor.map_comp,
      ← uncurry_eq, curry', uncurry_curry, curry', uncurry_curry, CategoryTheory.Functor.map_comp,
      ← Category.assoc, ← Category.assoc, Category.assoc (SSet.uliftFunctor.obj C.1 ◁ _),
      ← Functor.LaxMonoidal.right_unitality]
  let : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom C.1 D.1
  have hVertEq (k : C.1 ⟶ D.1) :
      HomotopyCategory.objEquiv (HomotopyCategory.mk ((C.1.functionSpaceVertexEquiv D.1) k)) =
        (functorSimplicialSetVertexEquiv C.1 D.1).symm k := rfl
  obtain ⟨eDown, heDown⟩ := exists_edge_of_homotopyCategory_hom eIso.hom
  have hInvDown : Nonempty eDown.InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct eDown).1 (by rw [heDown]; infer_instance)
  rcases hInvDown with ⟨I⟩
  let eUL : Edge (X := (SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1))
      (ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm f))
      (ULift.up ((functorSimplicialSetVertexEquiv C.1 D.1).symm g)) :=
    Edge.mk (ULift.up eDown.edge)
      (congrArg ULift.up (eDown.src_eq.trans (hVertEq f)))
      (congrArg ULift.up (eDown.tgt_eq.trans (hVertEq g)))
  have hInvUL : Nonempty eUL.InvStruct :=
    ⟨⟨Edge.mk (ULift.up I.inv.edge)
        (congrArg ULift.up (I.inv.src_eq.trans (hVertEq g)))
        (congrArg ULift.up (I.inv.tgt_eq.trans (hVertEq f))),
      Edge.CompStruct.mk (ULift.up I.homInvId.simplex)
        (congrArg ULift.up I.homInvId.d₂) (congrArg ULift.up I.homInvId.d₀)
        (congrArg ULift.up (I.homInvId.d₁.trans (congrArg (fun x ↦ (Edge.id x).edge) (hVertEq f)))),
      Edge.CompStruct.mk (ULift.up I.invHomId.simplex)
        (congrArg ULift.up I.invHomId.d₂) (congrArg ULift.up I.invHomId.d₀)
        (congrArg ULift.up (I.invHomId.d₁.trans (congrArg (fun x ↦ (Edge.id x).edge) (hVertEq g))))⟩⟩
  let eFun := (eUL.map φ.hom).ofEq (hUpVert f) (hUpVert g)
  refine ⟨eFun, (isIso_homMk_iff_nonempty_invStruct eFun).2 ?_⟩
  rcases hInvUL with ⟨J⟩
  exact ⟨⟨(J.inv.map φ.hom).ofEq (hUpVert g) (hUpVert f),
    Edge.CompStruct.mk (φ.hom.app (op ⦋2⦌) J.homInvId.simplex)
      ((NatTrans.naturality_apply φ.hom (SimplexCategory.δ 2).op _).symm.trans
        (congrArg (φ.hom.app (op ⦋1⦌)) J.homInvId.d₂))
      ((NatTrans.naturality_apply φ.hom (SimplexCategory.δ 0).op _).symm.trans
        (congrArg (φ.hom.app (op ⦋1⦌)) J.homInvId.d₀))
      ((NatTrans.naturality_apply φ.hom (SimplexCategory.δ 1).op _).symm.trans
        ((congrArg (φ.hom.app (op ⦋1⦌)) J.homInvId.d₁).trans
          ((NatTrans.naturality_apply φ.hom (SimplexCategory.σ 0).op _).trans
            (congrArg (fun x ↦ (Edge.id x).edge) (hUpVert f))))),
    Edge.CompStruct.mk (φ.hom.app (op ⦋2⦌) J.invHomId.simplex)
      ((NatTrans.naturality_apply φ.hom (SimplexCategory.δ 2).op _).symm.trans
        (congrArg (φ.hom.app (op ⦋1⦌)) J.invHomId.d₂))
      ((NatTrans.naturality_apply φ.hom (SimplexCategory.δ 0).op _).symm.trans
        (congrArg (φ.hom.app (op ⦋1⦌)) J.invHomId.d₀))
      ((NatTrans.naturality_apply φ.hom (SimplexCategory.δ 1).op _).symm.trans
        ((congrArg (φ.hom.app (op ⦋1⦌)) J.invHomId.d₁).trans
          ((NatTrans.naturality_apply φ.hom (SimplexCategory.σ 0).op _).trans
            (congrArg (fun x ↦ (Edge.id x).edge) (hUpVert g)))))⟩⟩

/-- Assemble a map `∂Δ[2] ⟶ Z` from three compatible 1-simplices `e₀` (opposite `0`),
`e₁` (opposite `1`), and `e₂` (opposite `2`), together with its face equations. -/
private theorem exists_boundaryTwoDesc {Z : SSet.{v}}
    (e₀ e₁ e₂ : (Δ[1] : SSet.{v}) ⟶ Z)
    (h01 : stdSimplex.δ (1 : Fin 2) ≫ e₂ = stdSimplex.δ (1 : Fin 2) ≫ e₁)
    (h12 : stdSimplex.δ (0 : Fin 2) ≫ e₂ = stdSimplex.δ (1 : Fin 2) ≫ e₀)
    (h02 : stdSimplex.δ (0 : Fin 2) ≫ e₀ = stdSimplex.δ (0 : Fin 2) ≫ e₁) :
    ∃ b : (∂Δ[2] : SSet.{v}) ⟶ Z,
      boundary.ι 2 ≫ b = e₂ ∧ boundary.ι 0 ≫ b = e₀ ∧ boundary.ι 1 ≫ b = e₁ := by
  have factor (d : SimplexCategory) (s : (∂Δ[2] : SSet.{v}).obj (op d)) :
      (∃ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ (2 : Fin 3))) ∨
      (∃ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ (0 : Fin 3))) ∨
      (∃ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ (1 : Fin 3))) := by
    obtain ⟨m, hm⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
    have hMk (i : Fin 3) (hi : i ∉ Set.range (stdSimplex.asOrderHom s.1)) :
        ∃ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ i) := by
      let f : Fin (d.len + 1) →o Fin 2 :=
        { toFun := fun k ↦ fin3Skip i (stdSimplex.asOrderHom s.1 k)
          monotone' := fun a b hab ↦
            fin3Skip_mono i _ _ ((stdSimplex.asOrderHom s.1).monotone hab)
              (fun h ↦ hi ⟨a, h⟩) (fun h ↦ hi ⟨b, h⟩) }
      refine ⟨SimplexCategory.Hom.mk f, ?_⟩
      apply stdSimplex.ext; intro k
      exact (fin3Skip_succAbove i _ (fun h ↦ hi ⟨k, h⟩)).symm
    fin_cases m
    · exact Or.inr (Or.inl (hMk 0 hm))
    · exact Or.inr (Or.inr (hMk 1 hm))
    · exact Or.inl (hMk 2 hm)
  have evalFace (d : SimplexCategory) (s : (∂Δ[2] : SSet.{v}).obj (op d)) :
      ∃ z : Z.obj (op d),
        (∀ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ (2 : Fin 3)) →
          z = Z.map α.op (SSet.yonedaEquiv e₂)) ∧
        (∀ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ (0 : Fin 3)) →
          z = Z.map α.op (SSet.yonedaEquiv e₀)) ∧
        (∀ α : d ⟶ ⦋1⦌, s.1 = stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ (1 : Fin 3)) →
          z = Z.map α.op (SSet.yonedaEquiv e₁)) := by
    have hConst (i j : Fin 3) (hij : i ≠ j) (ei ej : (Δ[1] : SSet.{v}) ⟶ Z)
        (α β : d ⟶ ⦋1⦌)
        (heq : stdSimplex.objEquiv.symm (α ≫ SimplexCategory.δ i) =
          stdSimplex.objEquiv.symm (β ≫ SimplexCategory.δ j))
        (hagree : ∀ (v : Fin 2) (w : Fin 2),
          (SimplexCategory.δ i).toOrderHom v = (SimplexCategory.δ j).toOrderHom w →
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) ≫ ei =
            stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ w) ≫ ej) :
        Z.map α.op (SSet.yonedaEquiv ei) = Z.map β.op (SSet.yonedaEquiv ej) := by
      have hαβ : α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j :=
        stdSimplex.objEquiv.symm.injective heq
      have hconstα : α = SimplexCategory.const d ⦋1⦌ (α.toOrderHom 0) := by
        ext k
        exact congrArg Fin.val (fin3_succAbove_eq_const i j hij (α.toOrderHom 0) (α.toOrderHom k)
          (β.toOrderHom 0) (β.toOrderHom k)
          (congrArg (fun φ : d ⟶ ⦋2⦌ ↦ φ.toOrderHom 0) hαβ)
          (congrArg (fun φ : d ⟶ ⦋2⦌ ↦ φ.toOrderHom k) hαβ)).1
      have hconstβ : β = SimplexCategory.const d ⦋1⦌ (β.toOrderHom 0) := by
        ext k
        exact congrArg Fin.val (fin3_succAbove_eq_const i j hij (α.toOrderHom 0) (α.toOrderHom k)
          (β.toOrderHom 0) (β.toOrderHom k)
          (congrArg (fun φ : d ⟶ ⦋2⦌ ↦ φ.toOrderHom 0) hαβ)
          (congrArg (fun φ : d ⟶ ⦋2⦌ ↦ φ.toOrderHom k) hαβ)).2
      have hvw : (SimplexCategory.δ i).toOrderHom (α.toOrderHom 0) =
          (SimplexCategory.δ j).toOrderHom (β.toOrderHom 0) :=
        congrArg (fun φ : d ⟶ ⦋2⦌ ↦ φ.toOrderHom 0) hαβ
      have hFac (u : Fin 2) : SimplexCategory.const d ⦋1⦌ u =
          SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ u := by
        ext k; rfl
      rw [hconstα, hconstβ, hFac (α.toOrderHom 0), hFac (β.toOrderHom 0),
        op_comp, op_comp, Z.map_comp, Z.map_comp]
      apply congrArg (Z.map (SimplexCategory.const d ⦋0⦌ 0).op)
      change Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (α.toOrderHom 0)).op (SSet.yonedaEquiv ei) =
        Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (β.toOrderHom 0)).op (SSet.yonedaEquiv ej)
      rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, hagree _ _ hvw]
    have hConst0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by
      ext k; fin_cases k; rfl
    have hConst1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by
      ext k; fin_cases k; rfl
    have h01' : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ e₂ =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ e₁ := by
      rw [hConst0]; exact h01
    have h12' : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e₂ =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ e₀ := by
      rw [hConst1, hConst0]; exact h12
    have h02' : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e₀ =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e₁ := by
      rw [hConst1]; exact h02
    have hDeltaInj (i : Fin 3) {α β : d ⟶ ⦋1⦌}
        (h' : α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ i) : α = β := by
      ext k
      have hk : i.succAbove (α.toOrderHom k) = i.succAbove (β.toOrderHom k) :=
        congrArg (fun φ : d ⟶ ⦋2⦌ ↦ φ.toOrderHom k) h'
      exact congrArg Fin.val (Fin.succAbove_right_injective hk)
    rcases factor d s with ⟨α, hα⟩ | ⟨α, hα⟩ | ⟨α, hα⟩
    · refine ⟨Z.map α.op (SSet.yonedaEquiv e₂),
        fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
      · rw [hDeltaInj 2 (stdSimplex.objEquiv.symm.injective (hα.symm.trans hβ))]
      · exact hConst 2 0 (by decide) e₂ e₀ α β (hα.symm.trans hβ) fun v w hvw ↦ by
          obtain ⟨rfl, rfl⟩ := fin3_succAbove_pair_20 v w hvw; exact h12'
      · exact hConst 2 1 (by decide) e₂ e₁ α β (hα.symm.trans hβ) fun v w hvw ↦ by
          obtain ⟨rfl, rfl⟩ := fin3_succAbove_pair_21 v w hvw; exact h01'
    · refine ⟨Z.map α.op (SSet.yonedaEquiv e₀),
        fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
      · exact hConst 0 2 (by decide) e₀ e₂ α β (hα.symm.trans hβ) fun v w hvw ↦ by
          obtain ⟨rfl, rfl⟩ := fin3_succAbove_pair_20 w v hvw.symm; exact h12'.symm
      · rw [hDeltaInj 0 (stdSimplex.objEquiv.symm.injective (hα.symm.trans hβ))]
      · exact hConst 0 1 (by decide) e₀ e₁ α β (hα.symm.trans hβ) fun v w hvw ↦ by
          obtain ⟨rfl, rfl⟩ := fin3_succAbove_pair_01 v w hvw; exact h02'
    · refine ⟨Z.map α.op (SSet.yonedaEquiv e₁),
        fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
      · exact hConst 1 2 (by decide) e₁ e₂ α β (hα.symm.trans hβ) fun v w hvw ↦ by
          obtain ⟨rfl, rfl⟩ := fin3_succAbove_pair_21 w v hvw.symm; exact h01'.symm
      · exact hConst 1 0 (by decide) e₁ e₀ α β (hα.symm.trans hβ) fun v w hvw ↦ by
          obtain ⟨rfl, rfl⟩ := fin3_succAbove_pair_01 w v hvw.symm; exact h02'.symm
      · rw [hDeltaInj 1 (stdSimplex.objEquiv.symm.injective (hα.symm.trans hβ))]
  let b : (∂Δ[2] : SSet.{v}) ⟶ Z :=
    { app := fun d ↦ ↾fun s ↦ (evalFace d.unop s).choose
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext
        intro s
        have hs := (evalFace d₁.unop s).choose_spec
        have ht := (evalFace d₂.unop ((∂Δ[2] : SSet.{v}).map θ s)).choose_spec
        change (evalFace d₂.unop ((∂Δ[2] : SSet.{v}).map θ s)).choose =
          Z.map θ (evalFace d₁.unop s).choose
        rcases factor d₁.unop s with ⟨α, hα⟩ | ⟨α, hα⟩ | ⟨α, hα⟩
        · have h1 : (evalFace d₁.unop s).choose = Z.map α.op (SSet.yonedaEquiv e₂) := hs.1 α hα
          have h2 : (evalFace d₂.unop ((∂Δ[2] : SSet.{v}).map θ s)).choose =
              Z.map (θ.unop ≫ α).op (SSet.yonedaEquiv e₂) := by
            apply ht.1 (θ.unop ≫ α)
            change (Δ[2] : SSet.{v}).map θ s.1 = _
            rw [hα]; rfl
          rw [h1, h2, op_comp, Z.map_comp]; rfl
        · have h1 : (evalFace d₁.unop s).choose = Z.map α.op (SSet.yonedaEquiv e₀) := hs.2.1 α hα
          have h2 : (evalFace d₂.unop ((∂Δ[2] : SSet.{v}).map θ s)).choose =
              Z.map (θ.unop ≫ α).op (SSet.yonedaEquiv e₀) := by
            apply ht.2.1 (θ.unop ≫ α)
            change (Δ[2] : SSet.{v}).map θ s.1 = _
            rw [hα]; rfl
          rw [h1, h2, op_comp, Z.map_comp]; rfl
        · have h1 : (evalFace d₁.unop s).choose = Z.map α.op (SSet.yonedaEquiv e₁) := hs.2.2 α hα
          have h2 : (evalFace d₂.unop ((∂Δ[2] : SSet.{v}).map θ s)).choose =
              Z.map (θ.unop ≫ α).op (SSet.yonedaEquiv e₁) := by
            apply ht.2.2 (θ.unop ≫ α)
            change (Δ[2] : SSet.{v}).map θ s.1 = _
            rw [hα]; rfl
          rw [h1, h2, op_comp, Z.map_comp]; rfl }
  refine ⟨b, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    have hs := (evalFace ⦋1⦌ (SSet.yonedaEquiv (boundary.ι (2 : Fin 3)))).choose_spec
    exact (hs.1 (𝟙 ⦋1⦌) (by apply stdSimplex.ext; intro k; fin_cases k <;> rfl)).trans (by simp)
  · apply SSet.yonedaEquiv.injective
    have hs := (evalFace ⦋1⦌ (SSet.yonedaEquiv (boundary.ι (0 : Fin 3)))).choose_spec
    exact (hs.2.1 (𝟙 ⦋1⦌) (by apply stdSimplex.ext; intro k; fin_cases k <;> rfl)).trans (by simp)
  · apply SSet.yonedaEquiv.injective
    have hs := (evalFace ⦋1⦌ (SSet.yonedaEquiv (boundary.ι (1 : Fin 3)))).choose_spec
    exact (hs.2.2 (𝟙 ⦋1⦌) (by apply stdSimplex.ext; intro k; fin_cases k <;> rfl)).trans (by simp)

/-- Build a 2-simplex in `catInfinity.{v}` witnessing `AreHomotopic h (f ≫ g)`. -/
private theorem exists_catInfinity_twoSimplex_of_areHomotopic
    {C₀ C₁ C₂ : SmallQuasicategory.{v}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hh : AreHomotopic h (f ≫ g)) :
    ∃ σ : (Δ[2] : SSet.{v + 1}) ⟶ catInfinity.{v},
      stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val := by
  let ef := ((catInfinity.edgeEquiv C₀ C₁).symm f)
  let eg := ((catInfinity.edgeEquiv C₁ C₂).symm g)
  let eh := ((catInfinity.edgeEquiv C₀ C₂).symm h)
  have h12 : stdSimplex.δ (0 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eg.val := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.injective
    exact ef.property.2.trans eg.property.1.symm
  have h01 : stdSimplex.δ (1 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.injective
    exact ef.property.1.trans eh.property.1.symm
  have h02 : stdSimplex.δ (0 : Fin 2) ≫ eg.val = stdSimplex.δ (0 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective
    apply catInfinity.vertexEquiv.injective
    exact eg.property.2.trans eh.property.2.symm
  obtain ⟨b, hf, hg, hh'⟩ := exists_boundaryTwoDesc eg.val eh.val ef.val h01 h12 h02
  obtain ⟨σ, hσ⟩ := (catInfinity.exists_twoSimplex_iff b hf hg hh').2
    (areHomotopic_to_ulift_funSpace_iso hh)
  refine ⟨σ, ?_, ?_, ?_⟩
  · change (boundary.ι 2 ≫ (boundary 2).ι) ≫ σ = ef.val; rw [Category.assoc, hσ, hf]
  · change (boundary.ι 0 ≫ (boundary 2).ι) ≫ σ = eg.val; rw [Category.assoc, hσ, hg]
  · change (boundary.ι 1 ≫ (boundary 2).ι) ≫ σ = eh.val; rw [Category.assoc, hσ, hh']

/-- A categorical equivalence between quasicategories represents an invertible edge in
`catInfinity.{v}`. -/
theorem isIso_catInfinity_edge_of_categoricalEquivalence {C D : SmallQuasicategory.{v}}
    {e : C.1 ⟶ D.1} (he : SSet.categoricalEquivalences e) :
    IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm e).val))) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  obtain ⟨σ₁, hσ₁₂, hσ₁₀, hσ₁₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₁.symm
  obtain ⟨σ₂, hσ₂₂, hσ₂₀, hσ₂₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₂.symm
  have hIdC : ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val =
      SSet.const (catInfinity.vertexEquiv.symm C) := catInfinity_edgeEquiv_symm_id C
  have hIdD : ((catInfinity.edgeEquiv D D).symm (𝟙 D.1)).val =
      SSet.const (catInfinity.vertexEquiv.symm D) := catInfinity_edgeEquiv_symm_id D
  have hSrc (A B : SmallQuasicategory.{v}) (k : A.1 ⟶ B.1) :
      (catInfinity.{v}).δ (1 : Fin 2) (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        catInfinity.vertexEquiv.symm A := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv A B).symm k).property.1
  have hTgt (A B : SmallQuasicategory.{v}) (k : A.1 ⟶ B.1) :
      (catInfinity.{v}).δ (0 : Fin 2) (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        catInfinity.vertexEquiv.symm B := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv A B).symm k).property.2
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨⟨Edge.mk (SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm s).val)
      ((hSrc D C s).trans (hTgt C D e).symm)
      ((hTgt D C s).trans (hSrc C D e).symm),
    Edge.CompStruct.mk (SSet.yonedaEquiv σ₁)
      (by rw [delta_yonedaEquiv, hσ₁₂]; rfl)
      (by rw [delta_yonedaEquiv, hσ₁₀]; rfl)
      (by rw [delta_yonedaEquiv, hσ₁₁, hIdC, ← edge_id_eq_yonedaEquiv_const, hSrc C D e]),
    Edge.CompStruct.mk (SSet.yonedaEquiv σ₂)
      (by rw [delta_yonedaEquiv, hσ₂₂]; rfl)
      (by rw [delta_yonedaEquiv, hσ₂₀]; rfl)
      (by rw [delta_yonedaEquiv, hσ₂₁, hIdD, ← edge_id_eq_yonedaEquiv_const, hTgt C D e])⟩⟩

/-- A categorical equivalence between ∞-topoi represents an invertible edge in `LTop.{u}`. -/
theorem isIso_LTop_edge_of_categoricalEquivalence {C D : SmallQuasicategory.{u + 1}}
    (hC : IsInfinityTopos.{u, u + 1} C.1) (hD : IsInfinityTopos.{u, u + 1} D.1)
    {e : C.1 ⟶ D.1} (he : SSet.categoricalEquivalences e)
    (eL : (LTop.{u} : SSet.{u + 2}) _⦋1⦌)
    (heL : LTop.{u}.ι.app (op ⦋1⦌) eL = SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm e).val) :
    IsIso (HomotopyCategory.homMk (Edge.mk' eL)) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hsCat : SSet.categoricalEquivalences s := categoricalEquivalences_of_homotopyInverse hs₁ hs₂
  obtain ⟨σ₁, hσ₁₂, hσ₁₀, hσ₁₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₁.symm
  obtain ⟨σ₂, hσ₂₂, hσ₂₀, hσ₂₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hs₂.symm
  have hMemEdge (A B : SmallQuasicategory.{u + 1}) (hA : IsInfinityTopos.{u, u + 1} A.1)
      (hB : IsInfinityTopos.{u, u + 1} B.1) (k : A.1 ⟶ B.1) (hk : IsLTopMorphism.{u} k) :
      SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val ∈ LTop.{u}.obj (op ⦋1⦌) := by
    rw [mem_LTop_edge_iff]
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val)) = A := by
      rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv A B).symm k).property.1
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val)) = B := by
      rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv A B).symm k).property.2
    refine ⟨by rw [hSrc]; exact hA, by rw [hTgt]; exact hB, ?_⟩
    have hEdge := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) hSrc hTgt
    have hEq := congrArg (catInfinity.edgeEquiv A B)
      (Subtype.ext (hEdge.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)) :
        (catInfinity.edgeEquiv A B).symm _ = (catInfinity.edgeEquiv A B).symm k)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hEq
    have hK :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) hEq
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hK]
    exact isLTopMorphism_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hk
  have hMem2 {A B E : SmallQuasicategory.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A.1)
      (hB : IsInfinityTopos.{u, u + 1} B.1) (hE : IsInfinityTopos.{u, u + 1} E.1)
      {f : A.1 ⟶ B.1} {g : B.1 ⟶ E.1} {h : A.1 ⟶ E.1}
      (hf : IsLTopMorphism.{u} f) (hg : IsLTopMorphism.{u} g) (hh : IsLTopMorphism.{u} h)
      (σ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
      (h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A B).symm f).val)
      (h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv B E).symm g).val)
      (h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A E).symm h).val) :
      SSet.yonedaEquiv σ ∈ LTop.{u}.obj (op ⦋2⦌) := by
    have hVert2 (v : Fin 3) :
        (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op (SSet.yonedaEquiv σ) ∈
          LTop.{u}.obj (op ⦋0⦌) := by
      rw [mem_LTop_vertex_iff, SSet.yonedaEquiv_naturality]
      fin_cases v
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ σ))).1
        rw [hEq, Category.assoc, h2]
        have hV := ((catInfinity.edgeEquiv A B).symm f).property.1
        erw [hV]; exact hA
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ σ))).1
        rw [hEq, Category.assoc, h2]
        have hV := ((catInfinity.edgeEquiv A B).symm f).property.2
        erw [hV]; exact hB
      · have hEq : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        change IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ σ))).1
        rw [hEq, Category.assoc, h0]
        have hV := ((catInfinity.edgeEquiv B E).symm g).property.2
        erw [hV]; exact hE
    apply isVertexEdgeDetermined_LTop.{u} (SSet.yonedaEquiv σ) hVert2
    intro α
    have hDegOrFace :
        (∃ v : Fin 3, α = SimplexCategory.const ⦋1⦌ ⦋2⦌ v) ∨
        α = SimplexCategory.δ (2 : Fin 3) ∨
        α = SimplexCategory.δ (0 : Fin 3) ∨
        α = SimplexCategory.δ (1 : Fin 3) := by
      have h01 := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      generalize ha0 : α.toOrderHom 0 = a0 at h01
      generalize ha1 : α.toOrderHom 1 = a1 at h01
      fin_cases a0 <;> fin_cases a1
      · exact Or.inl ⟨0, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl)))
      · exact absurd h01 (by decide)
      · exact Or.inl ⟨1, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1]; rfl; rfl)))
      · exact absurd h01 (by decide)
      · exact absurd h01 (by decide)
      · exact Or.inl ⟨2, by ext i; fin_cases i <;> simp [ha0, ha1]⟩
    rcases hDegOrFace with ⟨v, rfl⟩ | rfl | rfl | rfl
    · have hFactor : SimplexCategory.const ⦋1⦌ ⦋2⦌ v =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v := by
        ext i; rfl
      rw [hFactor, op_comp, (largeCatInfinity.{u}).map_comp]
      exact LTop.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (hVert2 v)
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ) ∈ LTop.{u}.obj (op ⦋1⦌)
      rw [h2]; exact hMemEdge A B hA hB f hf
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ) ∈ LTop.{u}.obj (op ⦋1⦌)
      rw [h0]; exact hMemEdge B E hB hE g hg
    · rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∈ LTop.{u}.obj (op ⦋1⦌)
      rw [h1]; exact hMemEdge A E hA hE h hh
  let sL : (LTop.{u} : SSet.{u + 2}) _⦋1⦌ :=
    ⟨SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm s).val,
      hMemEdge D C hD hC s (isLTopMorphism_of_categoricalEquivalence hsCat)⟩
  let σ₁L : (LTop.{u} : SSet.{u + 2}) _⦋2⦌ :=
    ⟨SSet.yonedaEquiv σ₁, hMem2 hC hD hC (isLTopMorphism_of_categoricalEquivalence he)
      (isLTopMorphism_of_categoricalEquivalence hsCat) (isLTopMorphism_id C.1) σ₁ hσ₁₂ hσ₁₀ hσ₁₁⟩
  let σ₂L : (LTop.{u} : SSet.{u + 2}) _⦋2⦌ :=
    ⟨SSet.yonedaEquiv σ₂, hMem2 hD hC hD (isLTopMorphism_of_categoricalEquivalence hsCat)
      (isLTopMorphism_of_categoricalEquivalence he) (isLTopMorphism_id D.1) σ₂ hσ₂₂ hσ₂₀ hσ₂₁⟩
  have hSrc (A B : SmallQuasicategory.{u + 1}) (k : A.1 ⟶ B.1) :
      (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        catInfinity.vertexEquiv.symm A := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv A B).symm k).property.1
  have hTgt (A B : SmallQuasicategory.{u + 1}) (k : A.1 ⟶ B.1) :
      (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
        catInfinity.vertexEquiv.symm B := by
    rw [delta_yonedaEquiv]; apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]; exact ((catInfinity.edgeEquiv A B).symm k).property.2
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨⟨Edge.mk sL
      (Subtype.ext ((hSrc D C s).trans ((hTgt C D e).symm.trans (congrArg _ heL.symm))))
      (Subtype.ext ((hTgt D C s).trans ((hSrc C D e).symm.trans (congrArg _ heL.symm)))),
    Edge.CompStruct.mk σ₁L
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv σ₁) = eL.1
                       rw [delta_yonedaEquiv, hσ₁₂, ← heL]; rfl))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv σ₁) = sL.1
                       rw [delta_yonedaEquiv, hσ₁₀]))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv σ₁) =
                         (Edge.id ((LTop.{u} : SSet.{u + 2}).δ 1 eL)).edge.1
                       rw [delta_yonedaEquiv, hσ₁₁, catInfinity_edgeEquiv_symm_id C,
                         ← edge_id_eq_yonedaEquiv_const]
                       exact congrArg (fun x ↦ (Edge.id x).edge)
                         ((hSrc C D e).symm.trans (congrArg _ heL.symm)))),
    Edge.CompStruct.mk σ₂L
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 2 (SSet.yonedaEquiv σ₂) = sL.1
                       rw [delta_yonedaEquiv, hσ₂₂]))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv σ₂) = eL.1
                       rw [delta_yonedaEquiv, hσ₂₀, ← heL]; rfl))
      (Subtype.ext (by change (largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv σ₂) =
                         (Edge.id ((LTop.{u} : SSet.{u + 2}).δ 0 eL)).edge.1
                       rw [delta_yonedaEquiv, hσ₂₁, catInfinity_edgeEquiv_symm_id D,
                         ← edge_id_eq_yonedaEquiv_const]
                       exact congrArg (fun x ↦ (Edge.id x).edge)
                         ((hTgt C D e).symm.trans (congrArg _ heL.symm))))⟩⟩

private def cospanCylObjIdx {X X' B Y : SmallQuasicategory.{u + 1}}
    (a : CospanCylIdx) : SmallQuasicategory.{u + 1} :=
  match a with
  | .x0 => X
  | .x1 => X'
  | .b0 => B
  | .b1 => B
  | .y0 => Y
  | .y1 => Y

private def cospanCylMapIdx {X X' B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1)
    {a b : CospanCylIdx} (h : cospanCylIdxLE a b) :
    (cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y) a).1 ⟶
      (cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y) b).1 :=
  match a, b, h with
  | .x0, .x0, _ => 𝟙 _
  | .x0, .x1, _ => i
  | .x0, .y0, _ => p
  | .x0, .y1, _ => p
  | .x1, .x1, _ => 𝟙 _
  | .x1, .y1, _ => p'
  | .b0, .b0, _ => 𝟙 _
  | .b0, .b1, _ => 𝟙 _
  | .b0, .y0, _ => q
  | .b0, .y1, _ => q
  | .b1, .b1, _ => 𝟙 _
  | .b1, .y1, _ => q
  | .y0, .y0, _ => 𝟙 _
  | .y0, .y1, _ => 𝟙 _
  | .y1, .y1, _ => 𝟙 _

private theorem cospanCylMapIdx_id {X X' B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1)
    (a : CospanCylIdx) (h : cospanCylIdxLE a a) :
    cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y) p p' q i h = 𝟙 _ := by
  cases a <;> rfl

private theorem cospanCylMapIdx_comp {X X' B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p)
    {a b c : CospanCylIdx} (hab : cospanCylIdxLE a b) (hbc : cospanCylIdxLE b c)
    (hac : cospanCylIdxLE a c) :
    cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y) p p' q i hab ≫
      cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y) p p' q i hbc =
      cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y) p p' q i hac := by
  cases a <;> cases b <;> cases c <;>
    first
    | exact False.elim hab
    | exact False.elim hbc
    | (cases hab; cases hbc; cases hac; simp [cospanCylMapIdx, hi])

private def cospanCylFunctor {X X' B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p) :
    CospanCylPoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} where
  obj a := cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y) (cospanCylIdxOf a)
  map {a b} h :=
    (eHomEquiv SSet.{u + 2}).symm
      (catInfinity.homPointEquiv _ _
        (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y) p p' q i
          (cospanCylIdxLE_of_le (leOfHom h))))
  map_id a := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, cospanCylMapIdx_id]
    exact catInfinity.homPointEquiv_id _
  map_comp {a b c} f g := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.homPointEquiv _ _
      (cospanCylMapIdx p p' q i (cospanCylIdxLE_of_le ((leOfHom f).trans (leOfHom g)))) = _
    rw [← cospanCylMapIdx_comp p p' q i hi
      (cospanCylIdxLE_of_le (leOfHom f)) (cospanCylIdxLE_of_le (leOfHom g)) _]
    exact catInfinity.homPointEquiv_comp _ _

/-- Canonical isomorphism `Λ²₂ ⊗ Δ¹ ≅ N(CospanCylPoset)`. -/
private def horn22CylinderIsoNerve :
    ((Λ[2, 2] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) ≅ nerve CospanCylPoset.{v} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun ⟨x, t⟩ ↦
        let F := (horn22IsoNerveCospan.{v}.hom.app d) x
        { obj := fun k ↦ ⟨F.obj k, stdSimplex.asOrderHom t k⟩
          map := fun {i j} hij ↦ homOfLE ⟨leOfHom (F.map hij),
            (stdSimplex.asOrderHom t).monotone (leOfHom hij)⟩
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      invFun := fun G ↦
        let F : ComposableArrows CospanPoset.{v} d.unop.len :=
          { obj := fun k ↦ (G.obj k).pos
            map := fun hij ↦ homOfLE (leOfHom (G.map hij)).1
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        let m : Fin (d.unop.len + 1) →o Fin 2 :=
          ⟨fun k ↦ (G.obj k).step, fun _ _ hij ↦ (leOfHom (G.map (homOfLE hij))).2⟩
        ((horn22IsoNerveCospan.{v}.inv.app d) F, stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk m))
      left_inv := fun ⟨x, t⟩ ↦ by
        apply Prod.ext
        · exact ConcreteCategory.congr_hom (congr_app horn22IsoNerveCospan.{v}.hom_inv_id d) x
        · apply stdSimplex.ext; intro k; rfl
      right_inv := fun G ↦ by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply CospanCylPoset.ext
        · exact congrArg (fun F : ComposableArrows CospanPoset.{v} d.unop.len ↦ F.obj k)
            (ConcreteCategory.congr_hom (congr_app horn22IsoNerveCospan.{v}.inv_hom_id d) _)
        · rfl })
    (by
      intro d₁ d₂ α
      apply ConcreteCategory.hom_ext
      rintro ⟨x, t⟩
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      apply CospanCylPoset.ext
      · exact congrArg (fun F : ComposableArrows CospanPoset.{v} d₂.unop.len ↦ F.obj k)
          (NatTrans.naturality_apply horn22IsoNerveCospan.{v}.hom α x)
      · rfl)

/-- Evaluate an edge of `nerveMap F ≫ ordinaryToSimplicialNerve _` as `catInfinity.edgeEquiv`. -/
private theorem ordinaryToSimplicialNerve_catInfinity_edge {D : Type (u + 2)} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    {a b : D} (f : a ⟶ b) (k : (F.obj a).1 ⟶ (F.obj b).1)
    (hk : F.map f = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k)) :
    let arr : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ f
    (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) arr =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv (F.obj a) (F.obj b)).symm k).val := by
  intro arr
  let eVal := (nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) arr
  have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eVal) = F.obj a := by
    have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
      (SimplexCategory.δ (1 : Fin 2)).op arr
    have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) eVal =
        (nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
          ((nerve D).δ (1 : Fin 2) arr) := hN.symm
    rw [hD]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eVal) = F.obj b := by
    have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
      (SimplexCategory.δ (0 : Fin 2)).op arr
    have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) eVal =
        (nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
          ((nerve D).δ (0 : Fin 2) arr) := hN.symm
    rw [hD]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  let ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from F.obj a) (F.obj b) :=
    ⟨SSet.yonedaEquiv.symm eVal,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩
  have hEq : catInfinity.edgeEquiv (F.obj a) (F.obj b) ce = k := by
    apply (catInfinity.homVertexEquiv (F.obj a) (F.obj b)).symm.injective
    rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    apply (SSet.unitHomEquiv _).symm.injective
    rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
    have hRHS : (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv (F.obj a) (F.obj b)).symm k) =
        catInfinity.homPointEquiv (F.obj a) (F.obj b) k := by
      simp [catInfinity.homVertexEquiv]
    rw [hRHS]
    have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm eVal) =
        ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr) := Equiv.apply_symm_apply _ _
    have hMap := ordinaryChainSimplex_map ((nerveMap F).app (op ⦋1⦌) arr)
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide : (0 : Fin 2) ≤ 1)
    have hGen : ∀ (G : EnrichedFunctor SSet.{u + 2} (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
        catInfinitySimplicial.{u + 1}) (hG : G = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr))
        (h0 : G.obj ⟨⟨0⟩⟩ = F.obj a) (h1 : G.obj ⟨⟨1⟩⟩ = F.obj b),
        RightMappingComparison.homMap (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) G h0 h1 =
          SemiCartesianMonoidalCategory.toUnit _ ≫ catInfinity.homPointEquiv (F.obj a) (F.obj b) k := by
      rintro G rfl h0 h1
      change (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _ = _
      rw [Category.comp_id, hMap]
      have hFMap : (((nerveMap F).app (op ⦋1⦌) arr).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) := hk
      rw [hFMap, Equiv.apply_symm_apply]
    have hHomMap := hGen _ hY (by rw [hY]; rfl) (by rw [hY]; rfl)
    dsimp only [ce]
    erw [hHomMap]
    rw [← Category.assoc,
      show coherentIntervalPathIso.hom ≫ SemiCartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ SSet.{u + 2}) from
        SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]
  have hCe : ce = (catInfinity.edgeEquiv (F.obj a) (F.obj b)).symm k :=
    (Equiv.eq_symm_apply (catInfinity.edgeEquiv (F.obj a) (F.obj b))).2 hEq
  have hVal : SSet.yonedaEquiv.symm eVal = ((catInfinity.edgeEquiv (F.obj a) (F.obj b)).symm k).val :=
    congrArg Subtype.val hCe
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv eVal).symm.trans (congrArg SSet.yonedaEquiv hVal)

/-- Invert an equivalence cylinder `h : A ⊗ Δ¹ ⟶ Q` to obtain an equivalence cylinder in the
opposite direction (swapping `ι₀` and `ι₁`). -/
private theorem exists_inverse_equivalenceCylinder {A Q : SSet.{v}} [Q.Quasicategory]
    (h : A ⊗ (Δ[1] : SSet.{v}) ⟶ Q) (hh : IsEquivalenceCylinder h) :
    ∃ h' : A ⊗ (Δ[1] : SSet.{v}) ⟶ Q,
      SSet.ι₀ ≫ h' = SSet.ι₁ ≫ h ∧ SSet.ι₁ ≫ h' = SSet.ι₀ ≫ h ∧
        Nonempty (Edge.mk' (SSet.yonedaEquiv (curry h'))).InvStruct := by
  let : ((ihom A).obj Q).Quasicategory := quasicategory_ihom A Q
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (curry h))).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hh
  rcases hInv with ⟨I⟩
  let h' : A ⊗ (Δ[1] : SSet.{v}) ⟶ Q := uncurry (SSet.yonedaEquiv.symm I.inv.edge)
  have hCurry : curry h' = SSet.yonedaEquiv.symm I.inv.edge := curry_uncurry _
  let tA : A ⟶ A ⊗ (Δ[0] : SSet.{v}) :=
    CartesianMonoidalCategory.lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  have hEnd₀ (u : A ⊗ (Δ[1] : SSet.{v}) ⟶ Q) :
      SSet.ι₀ ≫ u = tA ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ curry u) := by
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ u) ?_
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.ι₀, tA, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hEnd₁ (u : A ⊗ (Δ[1] : SSet.{v}) ⟶ Q) :
      SSet.ι₁ ≫ u = tA ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ curry u) := by
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ u) ?_
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.ι₁, tA, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  refine ⟨h', ?_, ?_, ?_⟩
  · rw [hEnd₀, hEnd₁, hCurry]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, I.inv.src_eq, ← delta_yonedaEquiv]
  · rw [hEnd₁, hEnd₀, hCurry]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [← delta_yonedaEquiv, Equiv.apply_symm_apply, I.inv.tgt_eq, ← delta_yonedaEquiv]
  · have hEdgeEq : SSet.yonedaEquiv (curry h') = I.inv.edge := by
      rw [hCurry, Equiv.apply_symm_apply]
    have hEdgeSrc : ((ihom A).obj Q).δ (1 : Fin 2) (SSet.yonedaEquiv (curry h')) =
        ((ihom A).obj Q).δ (0 : Fin 2) (SSet.yonedaEquiv (curry h)) := by
      rw [hEdgeEq]; exact I.inv.src_eq
    have hEdgeTgt : ((ihom A).obj Q).δ (0 : Fin 2) (SSet.yonedaEquiv (curry h')) =
        ((ihom A).obj Q).δ (1 : Fin 2) (SSet.yonedaEquiv (curry h)) := by
      rw [hEdgeEq]; exact I.inv.tgt_eq
    exact ⟨⟨Edge.mk (SSet.yonedaEquiv (curry h)) hEdgeTgt.symm hEdgeSrc.symm,
      Edge.CompStruct.mk I.invHomId.simplex
        (I.invHomId.d₂.trans hEdgeEq.symm)
        I.invHomId.d₀
        (I.invHomId.d₁.trans (congrArg (fun x ↦ (Edge.id x).edge) hEdgeSrc.symm)),
      Edge.CompStruct.mk I.homInvId.simplex
        I.homInvId.d₂
        (I.homInvId.d₀.trans hEdgeEq.symm)
        (I.homInvId.d₁.trans (congrArg (fun x ↦ (Edge.id x).edge) hEdgeTgt.symm))⟩⟩

/-- The strict cospan `(p, q)` on `Λ²₂` agrees with any cospan `d : Λ²₂ ⟶ largeCatInfinity.{u}`
whose two edges extract `p` and `q`. -/
private theorem cospan_extract_cylinder (d : (Λ[2, 2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    {X X' B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1)
    (hi : i ≫ p' = p) (hp' : SSet.categoricalFibrations p')
    (h₀₂ : SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm p).val)
    (h₁₂ : SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv B Y).symm q).val) :
    let H : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      horn22CylinderIsoNerve.{u + 2}.hom ≫
        nerveMap (cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    SSet.ι₀ ≫ H = d ∧
    SSet.ι₁ ≫ H = simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
      largeCatInfinityPullbackCone p' q hp' := by
  intro H
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  constructor
  · apply horn₂₂.isPushout.hom_ext
    · apply SSet.yonedaEquiv.injective
      change (nerveMap G ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
          ((horn₂₂.ι₀₂ ≫ SSet.ι₀ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2})))) = SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d)
      let f₀ : (⟨⟨⟨(1, 0), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ :=
        homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
      have hArr : (horn₂₂.ι₀₂ ≫ SSet.ι₀ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) = ComposableArrows.mk₁ f₀ := by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases k <;> rfl
      rw [hArr, ordinaryToSimplicialNerve_catInfinity_edge G f₀ p rfl, h₀₂]
      rfl
    · apply SSet.yonedaEquiv.injective
      change (nerveMap G ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
          ((horn₂₂.ι₁₂ ≫ SSet.ι₀ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2})))) = SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d)
      let f₁ : (⟨⟨⟨(0, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ :=
        homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
      have hArr : (horn₂₂.ι₁₂ ≫ SSet.ι₀ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) = ComposableArrows.mk₁ f₁ := by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases k <;> rfl
      rw [hArr, ordinaryToSimplicialNerve_catInfinity_edge G f₁ q rfl, h₁₂]
      rfl
  · apply horn₂₂.isPushout.hom_ext
    · apply SSet.yonedaEquiv.injective
      change (nerveMap G ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
          ((horn₂₂.ι₀₂ ≫ SSet.ι₁ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2})))) =
        (nerveMap (largeCatInfinityPullbackFunctor p' q hp') ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
          ((horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
            squareConeChart.{u + 2}).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))))
      let fL : (⟨⟨⟨(1, 0), by decide⟩⟩, 1⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
        homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
      let fR : (⟨(1, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ :=
        homOfLE (ULift.up_le.{0, u + 2}.2 (by decide))
      have hArrL : (horn₂₂.ι₀₂ ≫ SSet.ι₁ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) = ComposableArrows.mk₁ fL := by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases k <;> rfl
      have hArrR : (horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
            squareConeChart.{u + 2}).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) =
          ComposableArrows.mk₁ fR := by
        rw [squareConeChart_base]
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases k <;> rfl
      rw [hArrL, hArrR,
        ordinaryToSimplicialNerve_catInfinity_edge G fL p' rfl,
        ordinaryToSimplicialNerve_catInfinity_edge (largeCatInfinityPullbackFunctor p' q hp') fR p' rfl]
      rfl
    · apply SSet.yonedaEquiv.injective
      change (nerveMap G ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
          ((horn₂₂.ι₁₂ ≫ SSet.ι₁ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2})))) =
        (nerveMap (largeCatInfinityPullbackFunctor p' q hp') ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
          ((horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
            squareConeChart.{u + 2}).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))))
      let fL : (⟨⟨⟨(0, 1), by decide⟩⟩, 1⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
        homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
      let fR : (⟨(0, 1)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ :=
        homOfLE (ULift.up_le.{0, u + 2}.2 (by decide))
      have hArrL : (horn₂₂.ι₁₂ ≫ SSet.ι₁ ≫ horn22CylinderIsoNerve.{u + 2}.hom).app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) = ComposableArrows.mk₁ fL := by
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases k <;> rfl
      have hArrR : (horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
            squareConeChart.{u + 2}).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) =
          ComposableArrows.mk₁ fR := by
        rw [squareConeChart_base]
        refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases k <;> rfl
      rw [hArrL, hArrR,
        ordinaryToSimplicialNerve_catInfinity_edge G fL q rfl,
        ordinaryToSimplicialNerve_catInfinity_edge (largeCatInfinityPullbackFunctor p' q hp') fR q rfl]
      rfl

private theorem isEquivalenceCylinder_cospanCyl {X X' B Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p)
    (hiCat : SSet.categoricalEquivalences i) :
    let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
    let H : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      horn22CylinderIsoNerve.{u + 2}.hom ≫ nerveMap G ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    IsEquivalenceCylinder H := by
  intro G H
  apply (isEquivalenceCylinder_iff H).2
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases k
  · let f₀ : (⟨⟨⟨(1, 0), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 0), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩ =
        ComposableArrows.mk₁ f₀ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    have hEdge : cylinderEdge H ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩ =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv X X').symm i).val := by
      dsimp only [H]
      rw [cylinderEdge_comp, hArr']
      exact ordinaryToSimplicialNerve_catInfinity_edge G f₀ i rfl
    change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge H ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩)))
    rw [hEdge]; exact isIso_catInfinity_edge_of_categoricalEquivalence hiCat
  · let f₁ : (⟨⟨⟨(0, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(0, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩ =
        ComposableArrows.mk₁ f₁ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    have hEdge : cylinderEdge H ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩ =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv B B).symm (𝟙 B.1)).val := by
      dsimp only [H]
      rw [cylinderEdge_comp, hArr']
      exact ordinaryToSimplicialNerve_catInfinity_edge G f₁ (𝟙 B.1) rfl
    change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge H ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩)))
    rw [hEdge]; exact isIso_catInfinity_edge_of_categoricalEquivalence (SSet.categoricalEquivalences.id_mem B.1)
  · let f₂ : (⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩ =
        ComposableArrows.mk₁ f₂ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    have hEdge : cylinderEdge H ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩ =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv Y Y).symm (𝟙 Y.1)).val := by
      dsimp only [H]
      rw [cylinderEdge_comp, hArr']
      exact ordinaryToSimplicialNerve_catInfinity_edge G f₂ (𝟙 Y.1) rfl
    change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge H ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩)))
    rw [hEdge]; exact isIso_catInfinity_edge_of_categoricalEquivalence (SSet.categoricalEquivalences.id_mem Y.1)

/-- Transporting a limit cone back along a diagram equivalence cylinder in a quasicategory. -/
private theorem exists_limit_of_equivalenceCylinder {K X : SSet.{v}} [X.Quasicategory]
    {d : K ⟶ X} (q₁ : simplicialLeftCone K ⟶ X)
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ X) (hH : IsEquivalenceCylinder H)
    (hH₀ : SSet.ι₀ ≫ H = d)
    (hH₁ : SSet.ι₁ ≫ H = simplicialLeftConeDiagram.app K ≫ q₁)
    (hq₁ : IsLimitDiagram q₁) :
    ∃ q : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨Hinv, hInv₀, hInv₁, hInvEq⟩ := exists_inverse_equivalenceCylinder H hH
  let incl := simplicialLeftConeDiagram.app K
  let : Mono incl := LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{v}) K
  obtain ⟨E, hE₀, hEbase, hEinv⟩ := exists_equivalenceCylinder_extension_of_mono incl
    q₁ Hinv (hInv₀.trans hH₁) hInvEq
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  refine ⟨SSet.ι₁ ≫ E, ?_, ?_⟩
  · change incl ≫ SSet.ι₁ ≫ E = d
    rw [← SSet.ι₁_comp_assoc, hEbase, hInv₁, hH₀]
  · exact (isLimitDiagram_iff_of_equivalenceCylinder E hE).1 (hE₀.symm ▸ hq₁)

/-- Any functor `p : X.1 ⟶ Y.1` between small quasicategories factors as a categorical equivalence
followed by a categorical fibration through a small quasicategory `X'`. -/
private theorem exists_categoricalFibration_factorization {X Y : SmallQuasicategory.{u + 1}}
    (p : X.1 ⟶ Y.1) :
    ∃ (X' : SmallQuasicategory.{u + 1}) (i : X.1 ⟶ X'.1) (p' : X'.1 ⟶ Y.1),
      i ≫ p' = p ∧ SSet.categoricalEquivalences i ∧ SSet.categoricalFibrations p' := by
  let : X.1.Quasicategory := X.2
  let : Y.1.Quasicategory := Y.2
  let fac := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations p
  have hp'Iso : quasicategoryIsofibrations fac.p := fac.hp
  have hp' : SSet.categoricalFibrations fac.p :=
    (categoricalFibrations_iff_quasicategoryIsofibrations fac.p).2 hp'Iso
  let : InnerFibration fac.p := ((quasicategoryIsofibrations_iff fac.p).1 hp'Iso).1
  have hX'Q : fac.Z.Quasicategory := quasicategory_of_innerFibration fac.p
  have hiCat : SSet.categoricalEquivalences fac.i :=
    (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions fac.i fac.hi).2
  exact ⟨⟨fac.Z, hX'Q⟩, fac.i, fac.p, fac.fac, hiCat, hp'⟩

/-- Transporting a limit cone in `X` preserved by `F : X ⟶ Y` back along a diagram equivalence
cylinder in `X`. -/
private theorem exists_preserved_limit_of_equivalenceCylinder {K X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (F : X ⟶ Y)
    {d : K ⟶ X} (q₁ : simplicialLeftCone K ⟶ X)
    (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ X) (hH : IsEquivalenceCylinder H)
    (hH₀ : SSet.ι₀ ≫ H = d)
    (hH₁ : SSet.ι₁ ≫ H = simplicialLeftConeDiagram.app K ≫ q₁)
    (hq₁ : IsLimitDiagram q₁) (hq₁F : IsLimitDiagram (q₁ ≫ F)) :
    ∃ q : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q ∧ IsLimitDiagram (q ≫ F) := by
  obtain ⟨Hinv, hInv₀, hInv₁, hInvEq⟩ := exists_inverse_equivalenceCylinder H hH
  let incl := simplicialLeftConeDiagram.app K
  let : Mono incl := LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{v}) K
  obtain ⟨E, hE₀, hEbase, hEinv⟩ := exists_equivalenceCylinder_extension_of_mono incl
    q₁ Hinv (hInv₀.trans hH₁) hInvEq
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hEF : IsEquivalenceCylinder (E ≫ F) := by
    apply (isEquivalenceCylinder_iff (E ≫ F)).2
    intro v
    have hV : IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge E v))) :=
      (isEquivalenceCylinder_iff E).1 hE v
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hV
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    have hNatδ (n : ℕ) (i : Fin (n + 2)) (s : X _⦋n + 1⦌) :
        Y.δ i (F.app (op ⦋n + 1⦌) s) = F.app (op ⦋n⦌) (X.δ i s) :=
      (NatTrans.naturality_apply F (SimplexCategory.δ i).op s).symm
    have hNatσ (s : X _⦋0⦌) :
        Y.σ (0 : Fin 1) (F.app (op ⦋0⦌) s) = F.app (op ⦋1⦌) (X.σ (0 : Fin 1) s) :=
      (NatTrans.naturality_apply F (SimplexCategory.σ (0 : Fin 1)).op s).symm
    let invF : Edge (X := Y) (Y.δ (0 : Fin 2) (cylinderEdge (E ≫ F) v))
        (Y.δ (1 : Fin 2) (cylinderEdge (E ≫ F) v)) := Edge.mk (X := Y) (F.app (op ⦋1⦌) I.inv.edge)
      (by rw [hNatδ 0 1, I.inv.src_eq, ← hNatδ 0 0]; rfl)
      (by rw [hNatδ 0 0, I.inv.tgt_eq, ← hNatδ 0 1]; rfl)
    refine ⟨⟨invF,
      Edge.CompStruct.mk (F.app (op ⦋2⦌) I.homInvId.simplex)
        (by rw [hNatδ 1 2]; exact congrArg (F.app (op ⦋1⦌)) I.homInvId.d₂)
        (by rw [hNatδ 1 0]; exact congrArg (F.app (op ⦋1⦌)) I.homInvId.d₀)
        (by
          rw [hNatδ 1 1]
          have h1 : X.δ (1 : Fin 3) I.homInvId.simplex = X.σ (0 : Fin 1) (X.δ (1 : Fin 2) (cylinderEdge E v)) :=
            I.homInvId.d₁
          rw [h1, ← hNatσ, ← hNatδ 0 1]; rfl),
      Edge.CompStruct.mk (F.app (op ⦋2⦌) I.invHomId.simplex)
        (by rw [hNatδ 1 2]; exact congrArg (F.app (op ⦋1⦌)) I.invHomId.d₂)
        (by rw [hNatδ 1 0]; exact congrArg (F.app (op ⦋1⦌)) I.invHomId.d₀)
        (by
          rw [hNatδ 1 1]
          have h1 : X.δ (1 : Fin 3) I.invHomId.simplex = X.σ (0 : Fin 1) (X.δ (0 : Fin 2) (cylinderEdge E v)) :=
            I.invHomId.d₁
          rw [h1, ← hNatσ, ← hNatδ 0 0]; rfl)⟩⟩
  refine ⟨SSet.ι₁ ≫ E, ?_, ?_, ?_⟩
  · change incl ≫ SSet.ι₁ ≫ E = d
    rw [← SSet.ι₁_comp_assoc, hEbase, hInv₁, hH₀]
  · exact (isLimitDiagram_iff_of_equivalenceCylinder E hE).1 (hE₀.symm ▸ hq₁)
  · rw [Category.assoc]
    exact (isLimitDiagram_iff_of_equivalenceCylinder (E ≫ F) hEF).1
      (by rw [← Category.assoc, hE₀]; exact hq₁F)

/-- **Pullbacks exist in `largeCatInfinity.{u}`.** Every cospan `Λ²₂ ⟶ largeCatInfinity.{u}`
admits a limit cone. -/
theorem admitsPullbacks_largeCatInfinity :
    AdmitsPullbacks (largeCatInfinity.{u}) := by
  intro d
  let e₀₂ := horn₂₂.ι₀₂ ≫ d
  let e₁₂ := horn₂₂.ι₁₂ ≫ d
  let X : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₀₂))
  let B : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₁₂))
  let Y : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₀₂))
  have hY : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₁₂)) = Y :=
    congrArg catInfinity.vertexEquiv (by
      rw [delta_yonedaEquiv, delta_yonedaEquiv]
      exact congrArg SSet.yonedaEquiv (horn₂₂.isPushout.w_assoc d).symm)
  let p : X.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₀₂)
  let q : B.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₁₂) ≫
    eqToHom (congrArg Subtype.val hY)
  have h₀₂ : SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm p).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := X) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₀₂) rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₀₂))).symm
  have h₁₂ : SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv B Y).symm q).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := B) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₁₂) rfl hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₁₂))).symm
  obtain ⟨X', i, p', hi, hiCat, hp'⟩ := exists_categoricalFibration_factorization p
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  let H : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    horn22CylinderIsoNerve.{u + 2}.hom ≫ nerveMap G ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  obtain ⟨hH₀, hH₁⟩ := cospan_extract_cylinder (X := X) (X' := X') (B := B) (Y := Y)
    d p p' q i hi hp' h₀₂ h₁₂
  have hHEquiv : IsEquivalenceCylinder H :=
    isEquivalenceCylinder_cospanCyl (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi hiCat
  exact exists_limit_of_equivalenceCylinder (largeCatInfinityPullbackCone (X := X') p' q hp') H hHEquiv
    hH₀ hH₁ (isLimitDiagram_largeCatInfinityPullbackCone (X := X') p' q hp')

/-! ### Section 5: Conditional assembly of HTT Proposition 6.3.2.3 -/

/-- **Single upstream blocker (HTT Proposition 6.3.2.2(1)).**
The strict pullback of two `LTop`-morphisms of ∞-topoi along a categorical fibration is again an
∞-topos. In HTT, this requires accessibility of homotopy pullbacks (Propositions 5.4.6.6 and
5.5.3.12) and Lurie's Giraud characterization of ∞-topoi (Theorem 6.1.0.6). -/
def PullbackToposHypothesis : Prop :=
  ∀ {X B Y : SSet.{u + 1}} [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory],
    IsInfinityTopos.{u, u + 1} X → IsInfinityTopos.{u, u + 1} B → IsInfinityTopos.{u, u + 1} Y →
    ∀ (p : X ⟶ Y) (q : B ⟶ Y),
      SSet.categoricalFibrations p → IsLTopMorphism.{u} p → IsLTopMorphism.{u} q →
      IsInfinityTopos.{u, u + 1} (pullback p q)

/-- Any map `A ⟶ largeCatInfinity.{u}` factoring through `nerveMap F ≫ ordinaryToSimplicialNerve`
for a poset diagram `F` of ∞-topoi and `LTop`-morphisms lifts to `LTop.{u}`. -/
private theorem ordinaryPosetDiagram_factors_LTop {D : Type (u + 2)} [PartialOrder D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    (hObj : ∀ d : D, IsInfinityTopos.{u, u + 1} (F.obj d).1)
    (hMor : ∀ {a b : D} (h : a ≤ b),
      ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
        F.map (homOfLE h) = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
        IsLTopMorphism.{u} k)
    {A : SSet.{u + 2}} (φ : A ⟶ nerve D) :
    ∃ ψ : A ⟶ LTop.{u},
      ψ ≫ LTop.{u}.ι =
        φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
  let q := φ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  have hVert : ∀ v : A _⦋0⦌, q.app (op ⦋0⦌) v ∈ LTop.{u}.obj (op ⦋0⦌) := by
    intro v
    rw [mem_LTop_vertex_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj ((φ.app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]; exact hObj _
  have hEdge : ∀ e : A _⦋1⦌, q.app (op ⦋1⦌) e ∈ LTop.{u}.obj (op ⦋1⦌) := by
    intro e
    let arr : ComposableArrows D 1 := φ.app (op ⦋1⦌) e
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 0) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (1 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
            ((nerve D).δ (1 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 1) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (0 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌)
            ((nerve D).δ (0 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [mem_LTop_edge_iff]
    refine ⟨by rw [hSrc]; exact hObj _, by rw [hTgt]; exact hObj _, ?_⟩
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    obtain ⟨k, hkMap, hkLTop⟩ := hMor hle
    have hArrEq : arr = ComposableArrows.mk₁ (homOfLE hle) :=
      CategoryTheory.Functor.ext (fun t ↦ by fin_cases t <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hVal : q.app (op ⦋1⦌) e =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm k).val := by
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hArrEq
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle) k hkMap)
    have hEdgeF : catInfinityOneSimplexFunctor (q.app (op ⦋1⦌) e) =
        eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := F.obj (arr.obj 0))
        (C₁' := F.obj (arr.obj 1)) rfl rfl (q.app (op ⦋1⦌) e) hSrc hTgt
      have hApply := congrArg (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        (Subtype.ext (hEq.trans (by rw [hVal, Equiv.symm_apply_apply])) :
          (catInfinity.edgeEquiv _ _).symm _ = (catInfinity.edgeEquiv _ _).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) hApply
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hEdgeF]
    exact isLTopMorphism_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm) hkLTop
  refine ⟨Subcomplex.lift q (by
    rintro ⟨d⟩ _ ⟨x, rfl⟩
    apply isVertexEdgeDetermined_LTop.{u} (q.app (op d) x)
    · intro v
      have hNat := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
      exact hNat ▸ hVert _
    · intro α
      have hNat := NatTrans.naturality_apply q α.op x
      exact hNat ▸ hEdge _), Subcomplex.lift_ι _ _⟩

private theorem largeCatInfinityPullbackCone_factors_LTop
    (hPBTopos : PullbackToposHypothesis.{u})
    {X B Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hB : IsInfinityTopos.{u, u + 1} B.1)
    (hY : IsInfinityTopos.{u, u + 1} Y.1)
    (p : X.1 ⟶ Y.1) (q : B.1 ⟶ Y.1)
    (hp : SSet.categoricalFibrations p) (hpL : IsLTopMorphism.{u} p) (hqL : IsLTopMorphism.{u} q) :
    ∃ qL : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ LTop.{u},
      qL ≫ LTop.{u}.ι = largeCatInfinityPullbackCone p q hp ∧ IsLimitDiagram qL := by
  let : X.1.Quasicategory := X.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hPTopos : IsInfinityTopos.{u, u + 1} (pullback p q) :=
    hPBTopos hX hB hY p q hp hpL hqL
  have ⟨hFstL, hSndL⟩ := isLTopMorphism_pullback_legs p q hp hX hB hpL hqL
  let F := largeCatInfinityPullbackFunctor p q hp
  let qc := largeCatInfinityPullbackCone p q hp
  have hToposObj (a : SquarePoset.{u + 2}) : IsInfinityTopos.{u, u + 1} (F.obj a).1 := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact hPTopos
    · exact hB
    · exact hX
    · exact hY
  have hLTopMap {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
      IsLTopMorphism.{u} (pullbackSquareMap p q hp h) := by
    rcases a with ⟨⟨a₁, a₂⟩⟩
    rcases b with ⟨⟨b₁, b₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first
      | exact (not_le_squarePoset (by decide) h).elim
      | exact isLTopMorphism_id _
      | exact hFstL
      | exact hSndL
      | exact hpL
      | exact hqL
      | exact hFstL.comp hpL
  obtain ⟨qL, hqLι⟩ := ordinaryPosetDiagram_factors_LTop F hToposObj
    (fun h ↦ ⟨pullbackSquareMap p q hp h, rfl, hLTopMap h⟩) squareConeChart.{u + 2}
  refine ⟨qL, hqLι, ?_⟩
  let P : SmallQuasicategory.{u + 1} :=
    ⟨pullback p q, quasicategory_pullback_of_categoricalFibration p q hp⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) ≫ qL ≫ LTop.{u}.ι)) = P := by
    rw [hqLι]
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      ((simplicialLeftConePoint.app _ ≫ squareConeChart.{u + 2}) ≫
        nerveMap F ≫ ordinaryToSimplicialNerve _)) = P
    rw [squareConeChart_apex]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  apply isLimitDiagram_LTop_of_detection qL (by rw [hqLι]; exact isLimitDiagram_largeCatInfinityPullbackCone p q hp)
  intro Z _ f hf
  let : Z.1.Quasicategory := Z.2
  apply isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hPt)
  apply (isLTopMorphism_into_pullback_iff p q hp hX hB hpL hqL _).2
  have hConeProj (v : (Λ[2, 2] : SSet.{u + 2}) _⦋0⦌) (a : SquarePoset.{u + 2})
      (hv : (squareConeChart.{u + 2}.app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) v)).obj 0 = a)
      (hle : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ≤ a) :
      IsLTopMorphism.{u} (f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle) := by
    have hfv := hf v
    let rawEdge : (Δ[1] : SSet.{u + 2}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm v)
    have hEdgeArr : squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge) =
        ComposableArrows.mk₁ (homOfLE hle) := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t
      · have hSrcEdge : stdSimplex.δ (1 : Fin 2) ≫ rawEdge =
            simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv,
            simplicialJoinInl_naturality, Category.id_comp]; rfl
        have hApp0 : (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 =
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫ squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 0 = _
        rw [hApp0, ← Category.assoc, hSrcEdge, squareConeChart_apex]; rfl
      · have hTgtEdge : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
            SSet.yonedaEquiv.symm v ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
            simplicialJoinInr_naturality]; rfl
        have hApp1 : (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 =
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫ squareConeChart.{u + 2})).obj 0 := by
          rw [← SSet.yonedaEquiv_comp, ← delta_yonedaEquiv]; rfl
        change (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)).obj 1 = _
        rw [hApp1, ← Category.assoc, hTgtEdge, Category.assoc, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        exact hv
    have hEdgeVal : SSet.yonedaEquiv (leftConeEdge (qL ≫ LTop.{u}.ι) v) =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).val := by
      have hFactor : leftConeEdge (qL ≫ LTop.{u}.ι) v =
          rawEdge ≫ squareConeChart.{u + 2} ≫ nerveMap F ≫ ordinaryToSimplicialNerve _ := by
        dsimp only [leftConeEdge, rawEdge]
        simp only [Category.assoc, hqLι]
        rfl
      rw [hFactor, SSet.yonedaEquiv_comp]
      change (nerveMap F ≫ ordinaryToSimplicialNerve _).app (op ⦋1⦌)
        (squareConeChart.{u + 2}.app (op ⦋1⦌) (SSet.yonedaEquiv rawEdge)) = _
      have hApp := congrArg (fun x ↦ (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) x) hEdgeArr
      exact hApp.trans (ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE hle)
        (pullbackSquareMap p q hp hle) rfl)
    have hSrcEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ LTop.{u}.ι) v))) = P := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.1
    have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ LTop.{u}.ι) v))) = F.obj a := by
      rw [hEdgeVal, delta_yonedaEquiv]
      exact ((catInfinity.edgeEquiv P (F.obj a)).symm (pullbackSquareMap p q hp hle)).property.2
    have hEdgeF :
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qL ≫ LTop.{u}.ι) v)) =
        eqToHom (congrArg Subtype.val hSrcEq) ≫ pullbackSquareMap p q hp hle ≫
          eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := F.obj a) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qL ≫ LTop.{u}.ι) v)) hSrcEq hTgtEq
      have hApply := congrArg (catInfinity.edgeEquiv P (F.obj a))
        (Subtype.ext (hEq.trans (by rw [hEdgeVal, Equiv.symm_apply_apply])) :
          (catInfinity.edgeEquiv P (F.obj a)).symm _ = (catInfinity.edgeEquiv P (F.obj a)).symm _)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrcEq) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm)) hApply
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    have hComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ pullbackSquareMap p q hp hle =
        (f ≫ eqToHom (congrArg (fun x ↦ (catInfinity.vertexEquiv x).1)
          (catInfinity.vertexEquiv.injective (hPt.trans hSrcEq.symm))) ≫
          catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qL ≫ LTop.{u}.ι) v))) ≫
          eqToHom (congrArg Subtype.val hTgtEq) := by
      rw [hEdgeF]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hComp]
    simpa only [eqToHom_refl, Category.id_comp] using
      isLTopMorphism_of_eqToHom_both rfl (congrArg Subtype.val hTgtEq) hfv
  constructor
  · rw [Category.assoc]
    exact hConeProj ⟨stdSimplex.obj₀Equiv.symm 0, by
        rw [horn_obj]; intro h
        have h1 : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ∪ {2} := by rw [h]; trivial
        rcases h1 with ⟨i, hi⟩ | h2
        · fin_cases i; exact absurd hi (by decide)
        · exact absurd h2 (by decide)⟩
      ⟨(1, 0)⟩
      (by
        change ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
          squareConeChart.{u + 2}).app (op ⦋0⦌) _).obj 0 = _
        rw [squareConeChart_base]; rfl)
      (ULift.up_le.{0, u + 2}.2 (by decide))
  · rw [Category.assoc]
    exact hConeProj ⟨stdSimplex.obj₀Equiv.symm 1, by
        rw [horn_obj]; intro h
        have h0 : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ∪ {2} := by rw [h]; trivial
        rcases h0 with ⟨i, hi⟩ | h2
        · fin_cases i; exact absurd hi (by decide)
        · exact absurd h2 (by decide)⟩
      ⟨(0, 1)⟩
      (by
        change ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫
          squareConeChart.{u + 2}).app (op ⦋0⦌) _).obj 0 = _
        rw [squareConeChart_base]; rfl)
      (ULift.up_le.{0, u + 2}.2 (by decide))

private theorem isEquivalenceCylinder_cospanCyl_LTop {X X' B Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hX' : IsInfinityTopos.{u, u + 1} X'.1)
    (hB : IsInfinityTopos.{u, u + 1} B.1) (hY : IsInfinityTopos.{u, u + 1} Y.1)
    (p : X.1 ⟶ Y.1) (p' : X'.1 ⟶ Y.1) (q : B.1 ⟶ Y.1) (i : X.1 ⟶ X'.1) (hi : i ≫ p' = p)
    (hiCat : SSet.categoricalEquivalences i)
    (HL : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ LTop.{u})
    (hHLι : HL ≫ LTop.{u}.ι =
      horn22CylinderIsoNerve.{u + 2}.hom ≫
        nerveMap (cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) :
    IsEquivalenceCylinder HL := by
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  let H₀ : (Λ[2, 2] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    horn22CylinderIsoNerve.{u + 2}.hom ≫ nerveMap G ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  apply (isEquivalenceCylinder_iff HL).2
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have hCylVal (j : Fin 3) (hj : stdSimplex.obj₀Equiv.symm j ∈ (horn 2 (2 : Fin 3)).obj (op ⦋0⦌)) :
      LTop.{u}.ι.app (op ⦋1⦌) (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm j, hj⟩) =
      cylinderEdge H₀ ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := by
    rw [← cylinderEdge_comp, hHLι]
  fin_cases k
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩)))
    apply isIso_LTop_edge_of_categoricalEquivalence hX hX' hiCat
    rw [hCylVal 0 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₀ : (⟨⟨⟨(1, 0), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 0), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 0, hx⟩ =
        ComposableArrows.mk₁ f₀ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₀ i rfl
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩)))
    apply isIso_LTop_edge_of_categoricalEquivalence hB hB (SSet.categoricalEquivalences.id_mem B.1)
    rw [hCylVal 1 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₁ : (⟨⟨⟨(0, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(0, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 1, hx⟩ =
        ComposableArrows.mk₁ f₁ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₁ (𝟙 B.1) rfl
  · change IsIso (HomotopyCategory.homMk (Edge.mk' (cylinderEdge HL ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩)))
    apply isIso_LTop_edge_of_categoricalEquivalence hY hY (SSet.categoricalEquivalences.id_mem Y.1)
    rw [hCylVal 2 hx]
    dsimp only [H₀]
    rw [cylinderEdge_comp]
    let f₂ : (⟨⟨⟨(1, 1), by decide⟩⟩, 0⟩ : CospanCylPoset.{u + 2}) ⟶ ⟨⟨⟨(1, 1), by decide⟩⟩, 1⟩ :=
      homOfLE ⟨ULift.up_le.{0, u + 2}.2 (by decide), by decide⟩
    have hArr' : cylinderEdge horn22CylinderIsoNerve.{u + 2}.hom ⟨stdSimplex.obj₀Equiv.symm 2, hx⟩ =
        ComposableArrows.mk₁ f₂ := by
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t <;> rfl
    rw [hArr']; exact ordinaryToSimplicialNerve_catInfinity_edge G f₂ (𝟙 Y.1) rfl

/-- Under `PullbackToposHypothesis.{u}`, every cospan in `LTop.{u}` admits a pullback cone
preserved by the inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_pullback_LTop_of_pullbackTopos
    (hPBTopos : PullbackToposHypothesis.{u})
    (d : (Λ[2, 2] : SSet.{u + 2}) ⟶ LTop.{u}) :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u + 2}) ⟶ LTop.{u},
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ q = d ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ LTop.{u}.ι) := by
  let d₀ := d ≫ LTop.{u}.ι
  let e₀₂ := horn₂₂.ι₀₂ ≫ d₀
  let e₁₂ := horn₂₂.ι₁₂ ≫ d₀
  let X : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₀₂))
  let B : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e₁₂))
  let Y : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv
    ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₀₂))
  have hY : catInfinity.vertexEquiv
      ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e₁₂)) = Y :=
    congrArg catInfinity.vertexEquiv (by
      rw [delta_yonedaEquiv, delta_yonedaEquiv]
      exact congrArg SSet.yonedaEquiv (horn₂₂.isPushout.w_assoc d₀).symm)
  let p : X.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₀₂)
  let q : B.1 ⟶ Y.1 := catInfinityOneSimplexFunctor (SSet.yonedaEquiv e₁₂) ≫
    eqToHom (congrArg Subtype.val hY)
  have h₀₂ : SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d₀) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv X Y).symm p).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := X) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₀₂) rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₀₂))).symm
  have h₁₂ : SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d₀) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv B Y).symm q).val := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := B) (C₁' := Y) rfl rfl
      (SSet.yonedaEquiv e₁₂) rfl hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hEq
    exact (congrArg SSet.yonedaEquiv (hEq.trans (Equiv.symm_apply_apply SSet.yonedaEquiv e₁₂))).symm
  have hMem₀₂ : SSet.yonedaEquiv e₀₂ ∈ LTop.{u}.obj (op ⦋1⦌) := by
    have : e₀₂ = (horn₂₂.ι₀₂ ≫ d) ≫ LTop.{u}.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ d)).property
  have hMem₁₂ : SSet.yonedaEquiv e₁₂ ∈ LTop.{u}.obj (op ⦋1⦌) := by
    have : e₁₂ = (horn₂₂.ι₁₂ ≫ d) ≫ LTop.{u}.ι := (Category.assoc _ _ _).symm
    rw [this, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ d)).property
  obtain ⟨hX, hYTop, hpL⟩ := (mem_LTop_edge_iff _).1 hMem₀₂
  obtain ⟨hB, _, hqL₀⟩ := (mem_LTop_edge_iff _).1 hMem₁₂
  have hqL : IsLTopMorphism.{u} q := by
    simpa only [q, eqToHom_refl, Category.id_comp] using
      isLTopMorphism_of_eqToHom_both rfl (congrArg Subtype.val hY) hqL₀
  obtain ⟨X', i, p', hi, hiCat, hp'⟩ := exists_categoricalFibration_factorization p
  let : X.1.Quasicategory := X.2
  let : X'.1.Quasicategory := X'.2
  let : B.1.Quasicategory := B.2
  let : Y.1.Quasicategory := Y.2
  have hX'Top : IsInfinityTopos.{u, u + 1} X'.1 :=
    isInfinityTopos_of_categoricalEquivalence hiCat hX
  have hiL : IsLTopMorphism.{u} i := isLTopMorphism_of_categoricalEquivalence hiCat
  have hp'L : IsLTopMorphism.{u} p' :=
    (isLTopMorphism_comp_iff_of_categoricalEquivalence_left hiCat p').1
      (hi.symm ▸ hpL)
  obtain ⟨qL, hqLι, hqLLim⟩ :=
    largeCatInfinityPullbackCone_factors_LTop (X := X') (B := B) (Y := Y)
      hPBTopos hX'Top hB hYTop p' q hp' hp'L hqL
  let G := cospanCylFunctor (X := X) (X' := X') (B := B) (Y := Y) p p' q i hi
  obtain ⟨hH₀, hH₁⟩ := cospan_extract_cylinder (X := X) (X' := X') (B := B) (Y := Y)
    d₀ p p' q i hi hp' h₀₂ h₁₂
  have hGObj (a : CospanCylPoset.{u + 2}) : IsInfinityTopos.{u, u + 1} (G.obj a).1 := by
    change IsInfinityTopos.{u, u + 1} (cospanCylObjIdx (X := X) (X' := X') (B := B) (Y := Y)
      (cospanCylIdxOf a)).1
    cases cospanCylIdxOf a
    · exact hX
    · exact hX'Top
    · exact hB
    · exact hB
    · exact hYTop
    · exact hYTop
  have hGMapIdx {ia ib : CospanCylIdx} (h' : cospanCylIdxLE ia ib) :
      IsLTopMorphism.{u} (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y)
        p p' q i h') :=
    match ia, ib, h' with
    | .x0, .x0, _ => isLTopMorphism_id _
    | .x0, .x1, _ => hiL
    | .x0, .y0, _ => hpL
    | .x0, .y1, _ => hpL
    | .x1, .x1, _ => isLTopMorphism_id _
    | .x1, .y1, _ => hp'L
    | .b0, .b0, _ => isLTopMorphism_id _
    | .b0, .b1, _ => isLTopMorphism_id _
    | .b0, .y0, _ => hqL
    | .b0, .y1, _ => hqL
    | .b1, .b1, _ => isLTopMorphism_id _
    | .b1, .y1, _ => hqL
    | .y0, .y0, _ => isLTopMorphism_id _
    | .y0, .y1, _ => isLTopMorphism_id _
    | .y1, .y1, _ => isLTopMorphism_id _
  have hGMap {a b : CospanCylPoset.{u + 2}} (h : a ≤ b) :
      IsLTopMorphism.{u} (cospanCylMapIdx (X := X) (X' := X') (B := B) (Y := Y)
        p p' q i (cospanCylIdxLE_of_le h)) :=
    hGMapIdx (cospanCylIdxLE_of_le h)
  obtain ⟨HL, hHLι⟩ := ordinaryPosetDiagram_factors_LTop G hGObj
    (fun h ↦ ⟨cospanCylMapIdx p p' q i (cospanCylIdxLE_of_le h), rfl, hGMap h⟩)
    horn22CylinderIsoNerve.{u + 2}.hom
  have hHL₀ : SSet.ι₀ ≫ HL = d := by
    apply (cancel_mono LTop.{u}.ι).1; rw [Category.assoc, hHLι, hH₀]
  have hHL₁ : SSet.ι₁ ≫ HL = simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 2}) ≫ qL := by
    apply (cancel_mono LTop.{u}.ι).1; rw [Category.assoc, hHLι, hH₁, Category.assoc, hqLι]
  have hHLEquiv : IsEquivalenceCylinder HL :=
    isEquivalenceCylinder_cospanCyl_LTop (X := X) (X' := X') (B := B) (Y := Y)
      hX hX'Top hB hYTop p p' q i hi hiCat HL hHLι
  exact exists_preserved_limit_of_equivalenceCylinder LTop.{u}.ι qL HL hHLEquiv hHL₀ hHL₁
    hqLLim (by rw [hqLι]; exact isLimitDiagram_largeCatInfinityPullbackCone (X := X') p' q hp')

/-- Under `PullbackToposHypothesis.{u}`, `LTop.{u}` admits pullbacks. -/
theorem admitsPullbacks_LTop_of_pullbackTopos
    (hPBTopos : PullbackToposHypothesis.{u}) :
    AdmitsPullbacks (LTop.{u} : SSet.{u + 2}) := fun d ↦ by
  obtain ⟨q, hq, hLim, _⟩ := exists_preserved_pullback_LTop_of_pullbackTopos hPBTopos d
  exact ⟨q, hq, hLim⟩

/-- Under `PullbackToposHypothesis.{u}`, the inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`
preserves pullbacks. -/
theorem preservesPullbacks_LTop_ι_of_pullbackTopos
    (hPBTopos : PullbackToposHypothesis.{u}) :
    PreservesPullbacks LTop.{u}.ι := fun c hc ↦ by
  obtain ⟨q₁, hBase, h₁, hF₁⟩ :=
    exists_preserved_pullback_LTop_of_pullbackTopos hPBTopos (simplicialLeftConeDiagram.app _ ≫ c)
  exact isLimitDiagram_postcomp_of_exists_preserved_limit LTop.{u}.ι hBase h₁ hc hF₁

/-- **HTT Proposition 6.3.2.3 (existence of small limits in `LTop`, conditional on HTT 6.3.2.2(1)).**
Assuming `PullbackToposHypothesis.{u}` (that pullbacks of `LTop`-morphisms of ∞-topoi along
categorical fibrations are ∞-topoi), the ∞-category `LTop.{u}` admits all `u`-small limits. -/
theorem admitsSmallLimitsOfSize_LTop_of_pullbackTopos
    (hPBTopos : PullbackToposHypothesis.{u}) :
    AdmitsSmallLimitsOfSize.{u, u + 2} (LTop.{u} : SSet.{u + 2}) :=
  admitsSmallLimitsOfSize_of_admitsPullbacks_and_products
    (admitsPullbacks_LTop_of_pullbackTopos hPBTopos)
    admitsSmallProducts_LTop.{u}

/-- **HTT Proposition 6.3.2.3 (preservation of small limits by `LTop ⊆ Cat̂∞`, conditional on
HTT 6.3.2.2(1)).** Assuming `PullbackToposHypothesis.{u}`, the inclusion functor
`LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}` preserves all `u`-small limits. -/
theorem preservesSmallLimitsOfSize_LTop_ι_of_pullbackTopos
    (hPBTopos : PullbackToposHypothesis.{u}) :
    PreservesSmallLimitsOfSize.{u, u + 2} LTop.{u}.ι :=
  preservesSmallLimitsOfSize_of_preservesPullbacks_and_products
    (admitsPullbacks_LTop_of_pullbackTopos hPBTopos)
    admitsSmallProducts_LTop.{u}
    (preservesPullbacks_LTop_ι_of_pullbackTopos hPBTopos)
    preservesSmallProducts_LTop_ι.{u}

end

end HigherToposTheory
