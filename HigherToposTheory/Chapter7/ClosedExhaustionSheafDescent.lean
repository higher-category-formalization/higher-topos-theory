module

public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter6.GeometricMorphismTruncation
public import HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent.TowerCounit
public import HigherToposTheory.Chapter6.LTopPullbackTopoi
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
public import HigherToposTheory.Chapter7.ClosedSubspaceGermsCorollary
public import HigherToposTheory.Chapter7.ExhaustionSheafColimit
public import HigherToposTheory.Chapter7.HypercompleteSheaves
public import HigherToposTheory.Chapter7.OpenCoverSheafTower
public import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter1.SimplicialJoinEdges
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.NatSpineCofinality
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import all HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.RightAdjoint
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter5.StrictKanRectification
import HigherToposTheory.Chapter5.TruncationLeftExactComparison
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.ConvergentPostnikovEquivalenceCriterion
import HigherToposTheory.Chapter6.HypercompleteMorphisms
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposSectionProperties
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.GermEffectiveEpimorphisms
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter7.StalkFunctors
import all HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import all HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter7.ClosedSubspaceGermsCorollary

/-!
# Weak closed-exhaustion sheaf descent (Toward HTT Proposition 7.1.5.8 & Remark 7.1.5.10)

This module formalizes the **unconditional counit equivalence**, **all-finite-truncation (`τ_{≤n}`)
weak closed-exhaustion descent**, **hypercomplete / locally-finite-dimensional full `LTop`/`rTop`
sheaf colimit descent**, and **Postnikov-completion comparison** for
[HTT Proposition 7.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728)
(April 9, 2017, printed pp. 710–712) and its application to
[HTT Remark 7.1.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=730) (printed pp. 712–713),
bypassing the refuted Kan-fibration Lemma 7.1.5.7 (Hub `#3281`, `#3583`, `#4227`) and requiring
**no** open-interior exhaustion hypothesis `A n ⊆ interior (A (n + 1))`.

## Attribution

The mathematical decomposition of weak closed-exhaustion descent without Lemma 7.1.5.7—establishing
all-finite-truncation descent `Shv(X)_{≤n} ≃ (lim_k Shv(X_k))_{≤n}`, the Postnikov-completion
comparison `Post(Shv(X)) ≃ Post(lim_k Shv(X_k))`, the nonuniform locally-finite-dimensional
sufficiency criterion, and the countable weak bouquet positive control—follows `@Yonoha`'s analysis
on Hub `#3583`:
- [Hub `#3583#issuecomment-8027368841`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8027368841)
  (all-finite-truncation weak closed-exhaustion descent),
- [Hub `#3583#issuecomment-8031669527`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8031669527)
  (Postnikov-completion comparison, nonuniform locally-finite-dimensional sufficiency, countable
  weak bouquet positive control, and descending subterminal negative limit-preservation control),
- [Hub `#3583#issuecomment-7953577208`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-7953577208)
  (countable weak bouquet non-interior-exhaustiveness and paracompact Hausdorffness).

The Lean proof below achieves an even cleaner unconditional factorization by observing that the
**counit half** of Lurie's printed proof of HTT Proposition 7.1.5.8 (pp. 711–712) does **not** use
the refuted Lemma 7.1.5.7: using only the already-proved unconditional HTT Corollaries 7.1.5.5 and
7.1.5.6 (`ClosedSubspaceSectionExtensionCorollary`, `ClosedSubspaceGermsCorollary`) together with
`ClosedGermDatum.isGermEquivalence_of_extendsSectionComponents`, the counit `R ∘ G ⟶ id_D` is an
equivalence on **all** space-valued sheaves (without truncation or hypercompleteness). By the
adjunction triangle and `StalkwiseEquivalences`, the unit `id ⟶ G ∘ R` is therefore unconditionally
`∞`-connective (a stalkwise equivalence), which simultaneously yields:
1. Unconditional all-finite-truncation descent `Shv(X)_{≤k} ≃ (lim_m Shv(A_m))_{≤k}` for all
   `k : ℤ` (via HTT Lemma 6.5.2.9, `IsInfinityTopos.mem_hypercompletion_of_isTruncatedObject`) and
   unconditional Postnikov-pretower equivalence `Post(Shv(X)) ≃ Post(lim_m Shv(A_m))`,
2. Full `LTop` limit / `largeCatInfinity` limit / `rTop` colimit descent
   `Shv(X) ≃ colim_m Shv(A_m)` whenever `Shv(X)` is hypercomplete (via HTT 6.3.1.8 and 6.3.2.3),
3. Full `LTop` limit / `largeCatInfinity` limit / `rTop` colimit descent whenever `X` admits an
   open cover by paracompact Hausdorff open subsets of (not necessarily uniformly bounded) finite
   covering dimension, and
4. Specialization to sequential retract filtrations (HTT Remark 7.1.5.10).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite Set SSet
  TopologicalSpace Topology
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.OpenCoverSheafTower HigherToposTheory.ExhaustionSheafColimit
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.ClosedExhaustionSheafDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 4a: Tower limit detection, joint conservativity, and tail-trivial Kan fibrations -/

section TowerLimitDetection

private theorem natTowerStep_naturality {C : Type*} [Category C]
    {A B : NatTower.{v} ⥤ C} (app : ∀ n : ℕ, A.obj (towerStage n) ⟶ B.obj (towerStage n))
    (hStep : ∀ n : ℕ, A.map (natTowerStep n) ≫ app n = app (n + 1) ≫ B.map (natTowerStep n))
    {i j : NatTower.{v}} (f : i ⟶ j) :
    A.map f ≫ app j.unop.down = app i.unop.down ≫ B.map f := by
  obtain ⟨⟨m⟩⟩ := i
  obtain ⟨⟨n⟩⟩ := j
  have hle : n ≤ m := ULift.up_le.1 (leOfHom f.unop)
  suffices h : ∀ (g : towerStage.{v} m ⟶ towerStage.{v} n),
      A.map g ≫ app n = app m ≫ B.map g from h f
  clear f
  induction hle with
  | refl =>
    intro g
    have hg : g = 𝟙 (towerStage n) := Subsingleton.elim _ _
    rw [hg, A.map_id, B.map_id, Category.id_comp, Category.comp_id]
  | @step k hnk ih =>
    intro g
    let gPrev : towerStage.{v} k ⟶ towerStage.{v} n :=
      (homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 hnk)).op
    have hg : g = natTowerStep k ≫ gPrev := Subsingleton.elim _ _
    rw [hg, A.map_comp, B.map_comp, Category.assoc, ih gPrev, ← Category.assoc, hStep k,
      Category.assoc]

private theorem trivialKanFibrations_iff_fibration_and_weakEquivalence {X Y : SSet.{v}}
    (p : X ⟶ Y) :
    trivialKanFibrations p ↔ Fibration p ∧ simplicialGeometricWeakEquivalences p := by
  let : ModelCategory SSet.{v} := kanQuillenModelCategory
  have hEq : trivialKanFibrations p ↔ trivialFibrations SSet.{v} p := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms, ← cofibrations_rlp]
    constructor
    · intro hp A B i hi
      have : Cofibration i := ⟨hi⟩
      exact hp i ((cofibration_iff i).1 this)
    · intro hp A B i hi
      have : Cofibration i := (cofibration_iff i).2 hi
      exact hp i (mem_cofibrations i)
  rw [hEq, mem_trivialFibrations_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hw ↦ (weakEquivalence_iff p).1 hw,
     fun hw ↦ (weakEquivalence_iff p).2 hw⟩

private theorem trivialKanFibrations_of_fibration_of_trivialKan_to_terminal {X Y : SSet.{v}}
    (p : X ⟶ Y) (hp : Fibration p)
    (hX : trivialKanFibrations (terminal.from X))
    (hY : trivialKanFibrations (terminal.from Y)) :
    trivialKanFibrations p := by
  refine (trivialKanFibrations_iff_fibration_and_weakEquivalence p).2 ⟨hp, ?_⟩
  let : ModelCategory SSet.{v} := kanQuillenModelCategory
  have hwX : WeakEquivalence (terminal.from X) :=
    (weakEquivalence_iff _).2 ((trivialKanFibrations_iff_fibration_and_weakEquivalence _).1 hX).2
  have hwY : WeakEquivalence (terminal.from Y) :=
    (weakEquivalence_iff _).2 ((trivialKanFibrations_iff_fibration_and_weakEquivalence _).1 hY).2
  have hcomp : p ≫ terminal.from Y = terminal.from X := terminal.hom_ext _ _
  have hwComp : WeakEquivalence (p ≫ terminal.from Y) := by
    rw [hcomp]; exact hwX
  exact (weakEquivalence_iff p).1 (weakEquivalence_of_postcomp p (terminal.from Y))

private theorem hasLiftingProperty_of_trivialKanFibrations {A B X Y : SSet.{v}}
    (i : A ⟶ B) [Mono i] {p : X ⟶ Y} (hp : trivialKanFibrations p) :
    HasLiftingProperty i p := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  exact hp i inferInstance

/-- Inductive lifting builder for a tower `F : NatTower ⥤ SSet` from stage `m` upward when all
steps `r ≥ m` are trivial Kan fibrations. -/
private def buildTailLift {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    {F : NatTower.{v} ⥤ SSet.{v}} {c : Cone F} (m : ℕ)
    (hTail : ∀ r : ℕ, m ≤ r → trivialKanFibrations (F.map (natTowerStep r)))
    (f : A ⟶ c.pt) (g : B ⟶ F.obj (towerStage m)) (hfg : i ≫ g = f ≫ c.π.app (towerStage m))
    (k : ℕ) : { l : B ⟶ F.obj (towerStage (m + k)) //
      i ≫ l = f ≫ c.π.app (towerStage (m + k)) } :=
  match k with
  | 0 => ⟨g, hfg⟩
  | k + 1 =>
    let prev := buildTailLift i m hTail f g hfg k
    let sq : CommSq (f ≫ c.π.app (towerStage (m + k + 1))) i
        (F.map (natTowerStep (m + k))) prev.1 :=
      ⟨by rw [Category.assoc, c.w, prev.2]⟩
    have hLift : HasLiftingProperty i (F.map (natTowerStep (m + k))) :=
      hasLiftingProperty_of_trivialKanFibrations i (hTail (m + k) (Nat.le_add_right m k))
    let hl := (hLift.sq_hasLift sq).exists_lift.some
    ⟨hl.l, hl.fac_left⟩

private theorem buildTailLift_step {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    {F : NatTower.{v} ⥤ SSet.{v}} {c : Cone F} (m : ℕ)
    (hTail : ∀ r : ℕ, m ≤ r → trivialKanFibrations (F.map (natTowerStep r)))
    (f : A ⟶ c.pt) (g : B ⟶ F.obj (towerStage m)) (hfg : i ≫ g = f ≫ c.π.app (towerStage m))
    (k : ℕ) :
    (buildTailLift i m hTail f g hfg (k + 1)).1 ≫ F.map (natTowerStep (m + k)) =
      (buildTailLift i m hTail f g hfg k).1 := by
  dsimp only [buildTailLift]
  let prev := buildTailLift i m hTail f g hfg k
  let sq : CommSq (f ≫ c.π.app (towerStage (m + k + 1))) i
      (F.map (natTowerStep (m + k))) prev.1 :=
    ⟨by rw [Category.assoc, c.w, prev.2]⟩
  have hLift : HasLiftingProperty i (F.map (natTowerStep (m + k))) :=
    hasLiftingProperty_of_trivialKanFibrations i (hTail (m + k) (Nat.le_add_right m k))
  exact (hLift.sq_hasLift sq).exists_lift.some.fac_right

/-- If all transitions of a tower `F : NatTower ⥤ SSet` from stage `m` onward are trivial Kan
fibrations, then the strict limit projection `c.pt ⟶ F(m)` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_limit_π_of_trivialFibration_tail
    (F : NatTower.{v} ⥤ SSet.{v}) {c : Cone F} (hc : IsLimit c) (m : ℕ)
    (hTail : ∀ r : ℕ, m ≤ r → trivialKanFibrations (F.map (natTowerStep r))) :
    trivialKanFibrations (c.π.app (towerStage m)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  let : Mono i := hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hfg : i ≫ g = f ≫ c.π.app (towerStage m) := sq.w.symm
  let appN (n : ℕ) : B ⟶ F.obj (towerStage n) :=
    if h : m ≤ n then
      (buildTailLift i m hTail f g hfg (n - m)).1 ≫
        eqToHom (congrArg (fun t ↦ F.obj (towerStage t)) (Nat.add_sub_cancel' h))
    else
      g ≫ F.map ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_of_not_ge h))).op)
  have hAppStep (n : ℕ) : appN (n + 1) ≫ F.map (natTowerStep n) = appN n := by
    by_cases hmn : m ≤ n
    · have hmn1 : m ≤ n + 1 := Nat.le_succ_of_le hmn
      have hSub : n + 1 - m = (n - m) + 1 := Nat.succ_sub hmn
      dsimp only [appN]
      rw [dite_eq_left hmn1, dite_eq_left hmn]
      have hAux : ∀ (a b : ℕ) (hab : m + a = b) (hba : m + (a + 1) = b + 1),
          (buildTailLift i m hTail f g hfg (a + 1)).1 ≫
            eqToHom (congrArg (fun t ↦ F.obj (towerStage t)) hba) ≫ F.map (natTowerStep b) =
          (buildTailLift i m hTail f g hfg a).1 ≫
            eqToHom (congrArg (fun t ↦ F.obj (towerStage t)) hab) := by
        intro a b hab hba
        subst hab
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact buildTailLift_step i m hTail f g hfg a
      have hCast : (buildTailLift i m hTail f g hfg (n + 1 - m)).1 ≫
          eqToHom (congrArg (fun t ↦ F.obj (towerStage t)) (Nat.add_sub_cancel' hmn1)) =
          (buildTailLift i m hTail f g hfg ((n - m) + 1)).1 ≫
            eqToHom (congrArg (fun t ↦ F.obj (towerStage t))
              (by rw [← Nat.add_assoc, Nat.add_sub_cancel' hmn])) := by
        generalize_proofs hp1 hp2
        clear hAux
        revert hp1 hp2
        rw [hSub]
        intro hp1 hp2
        rfl
      rw [Category.assoc, ← Category.assoc _ (eqToHom _), hCast, Category.assoc]
      exact hAux (n - m) n (Nat.add_sub_cancel' hmn) (by rw [← Nat.add_assoc, Nat.add_sub_cancel' hmn])
    · by_cases hmn1 : m ≤ n + 1
      · have hEq : n + 1 = m := Nat.le_antisymm (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn)) hmn1
        dsimp only [appN]
        rw [dite_eq_left hmn1, dite_eq_right hmn]
        subst hEq
        have hSub0 : (n + 1) - (n + 1) = 0 := Nat.sub_self _
        have hG0 : (buildTailLift i (n + 1) hTail f g hfg ((n + 1) - (n + 1))).1 ≫
            eqToHom (congrArg (fun t ↦ F.obj (towerStage t)) (Nat.add_sub_cancel' hmn1)) = g := by
          generalize_proofs hp1
          revert hp1
          rw [hSub0]
          intro hp1
          simp [buildTailLift]
        rw [Category.assoc]
        calc
          (buildTailLift i (n + 1) hTail f g hfg ((n + 1) - (n + 1))).1 ≫
              eqToHom _ ≫ F.map (natTowerStep n)
            = ((buildTailLift i (n + 1) hTail f g hfg ((n + 1) - (n + 1))).1 ≫ eqToHom _) ≫
                F.map (natTowerStep n) := (Category.assoc _ _ _).symm
          _ = g ≫ F.map (natTowerStep n) := congrArg (· ≫ _) hG0
          _ = g ≫ F.map ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_of_not_ge hmn))).op) :=
              congrArg (fun e ↦ g ≫ F.map e) (Subsingleton.elim _ _)
      · dsimp only [appN]
        rw [dite_eq_right hmn1, dite_eq_right hmn, Category.assoc, ← F.map_comp]
        exact congrArg (fun e ↦ g ≫ F.map e) (Subsingleton.elim _ _)
  let sCone : Cone F :=
    { pt := B
      π :=
        { app j := appN j.unop.down
          naturality j k u := by
            have hNat := natTowerStep_naturality (A := (Functor.const NatTower.{v}).obj B)
              (B := F) appN (fun n ↦ by
                change 𝟙 B ≫ appN n = appN (n + 1) ≫ F.map (natTowerStep n)
                rw [Category.id_comp, hAppStep n]) u
            simpa only [Functor.const_obj_map, Category.id_comp] using hNat } }
  refine ⟨⟨hc.lift sCone, ?_, ?_⟩⟩
  · apply hc.hom_ext
    intro j
    obtain ⟨⟨n⟩⟩ := j
    rw [Category.assoc, hc.fac]
    change i ≫ appN n = f ≫ c.π.app (towerStage n)
    by_cases hmn : m ≤ n
    · dsimp only [appN]
      rw [dite_eq_left hmn, ← Category.assoc, (buildTailLift i m hTail f g hfg _).2]
      have hAux : ∀ (a : ℕ) (ha : m + a = n),
          (f ≫ c.π.app (towerStage (m + a))) ≫
            eqToHom (congrArg (fun t ↦ F.obj (towerStage t)) ha) =
          f ≫ c.π.app (towerStage n) := by
        rintro _ rfl; simp
      exact hAux (n - m) (Nat.add_sub_cancel' hmn)
    · dsimp only [appN]
      rw [dite_eq_right hmn, ← Category.assoc, ← sq.w, Category.assoc, c.w]
  · rw [hc.fac]
    change appN m = g
    dsimp only [appN]; rw [dite_eq_left (le_refl m)]
    have hSub0 : m - m = 0 := Nat.sub_self m
    generalize_proofs hp
    revert hp
    rw [hSub0]
    intro hp
    simp [buildTailLift]

/-- **Joint conservativity of stage projections** on a strict limit of a categorical-fibration
tower of quasicategories. -/
private theorem isIso_homMk_of_forall_tower_proj (E : NatTower.{v} ⥤ SSet.{v})
    (hQ : ∀ n : ℕ, (E.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (E.map (natTowerStep n)))
    {c : Cone E} (hc : IsLimit c)
    {x y : c.pt _⦋0⦌} (e : Edge x y)
    (he : ∀ n : ℕ, IsIso (homMk (e.map (c.π.app (towerStage n))))) :
    IsIso (homMk e) := by
  let : c.pt.Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib hc
  have hCoreLim := isLimit_equivalenceCore_of_categoricalFibrationTower E hQ hFib hc
  let liftEdge (n : ℕ) : (Δ[1] : SSet.{v}) ⟶ (equivalenceCore (E.obj (towerStage n)) : SSet.{v}) :=
    Subcomplex.lift (SSet.yonedaEquiv.symm (e.map (c.π.app (towerStage n))).edge) (by
      let : (E.obj (towerStage n)).Quasicategory := hQ n
      have hMem : (e.map (c.π.app (towerStage n))).edge ∈
          (equivalenceCore (E.obj (towerStage n))).obj (op ⦋1⦌) :=
        (edge_mem_equivalenceCore_iff_isIso_homMk _).2 (he n)
      rintro ⟨k⟩ x ⟨σ, rfl⟩
      have h1 := (equivalenceCore (E.obj (towerStage n))).map (SSet.stdSimplex.objEquiv σ).op hMem
      have hApp : (SSet.yonedaEquiv.symm (e.map (c.π.app (towerStage n))).edge).app (op k) σ =
          (E.obj (towerStage n)).map (SSet.stdSimplex.objEquiv σ).op
            (e.map (c.π.app (towerStage n))).edge := by
        simp [SSet.yonedaEquiv_symm_app]
      rwa [hApp])
  have hLift_ι (n : ℕ) :
      liftEdge n ≫ (equivalenceCore (E.obj (towerStage n))).ι =
        SSet.yonedaEquiv.symm e.edge ≫ c.π.app (towerStage n) := by
    rw [Subcomplex.lift_ι, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  let edgeCone : Cone (equivalenceCoreTower E) :=
    { pt := Δ[1]
      π :=
        { app j := liftEdge j.unop.down
          naturality j k u := by
            apply (cancel_mono (equivalenceCore (E.obj k)).ι).1
            change (𝟙 Δ[1] ≫ liftEdge k.unop.down) ≫ (equivalenceCore (E.obj k)).ι =
              (liftEdge j.unop.down ≫ equivalenceCoreMap (E.map u)) ≫
                (equivalenceCore (E.obj k)).ι
            rw [Category.id_comp, Category.assoc, equivalenceCoreMap_ι, ← Category.assoc,
              hLift_ι, hLift_ι, Category.assoc, c.w] } }
  let lifted : (Δ[1] : SSet.{v}) ⟶ (equivalenceCore c.pt : SSet.{v}) := hCoreLim.lift edgeCone
  have hLifted_ι : lifted ≫ (equivalenceCore c.pt).ι = SSet.yonedaEquiv.symm e.edge := by
    apply hc.hom_ext
    intro j
    have hfac := hCoreLim.fac edgeCone j
    have hEq := congrArg (· ≫ (equivalenceCore (E.obj j)).ι) hfac
    dsimp only [equivalenceCoreTowerCone, edgeCone] at hEq
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, hLift_ι] at hEq
    simpa only [Category.assoc] using hEq
  have hMem : e.edge ∈ (equivalenceCore c.pt).obj (op ⦋1⦌) := by
    have h1 := congrArg SSet.yonedaEquiv hLifted_ι
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h1
    rw [← h1]
    exact (SSet.yonedaEquiv lifted).property
  exact (edge_mem_equivalenceCore_iff_isIso_homMk e).1 hMem

private theorem rightMappingSpaceHomEquiv_eqToHom {X : SSet.{v}} {a a' b b' : X _⦋0⦌}
    (ha : a = a') (hb : b = b') (T : SSet.{v}) (u : T ⟶ rightMappingSpace a b) :
    (rightMappingSpaceHomEquiv T a' b' (u ≫ eqToHom (by rw [ha, hb]))).val =
      (rightMappingSpaceHomEquiv T a b u).val := by
  subst ha hb; simp

private def rightMappingSpaceTowerMap {G : NatTower.{v} ⥤ SSet.{v}} (c : Cone G)
    (x y : c.pt _⦋0⦌) {j k : NatTower.{v}} (f : j ⟶ k) :
    rightMappingSpace ((c.π.app j).app (op ⦋0⦌) x) ((c.π.app j).app (op ⦋0⦌) y) ⟶
      rightMappingSpace ((c.π.app k).app (op ⦋0⦌) x) ((c.π.app k).app (op ⦋0⦌) y) :=
  rightMappingSpaceMap (G.map f) ((c.π.app j).app (op ⦋0⦌) x) ((c.π.app j).app (op ⦋0⦌) y) ≫
    eqToHom (by
      have hx : (G.map f).app (op ⦋0⦌) ((c.π.app j).app (op ⦋0⦌) x) =
          (c.π.app k).app (op ⦋0⦌) x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) (op ⦋0⦌)) x
      have hy : (G.map f).app (op ⦋0⦌) ((c.π.app j).app (op ⦋0⦌) y) =
          (c.π.app k).app (op ⦋0⦌) y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) (op ⦋0⦌)) y
      rw [hx, hy])

private theorem rightMappingSpaceTowerMap_homEquiv {G : NatTower.{v} ⥤ SSet.{v}} (c : Cone G)
    (x y : c.pt _⦋0⦌) {j k : NatTower.{v}} (f : j ⟶ k) (T : SSet.{v})
    (u : T ⟶ rightMappingSpace ((c.π.app j).app (op ⦋0⦌) x) ((c.π.app j).app (op ⦋0⦌) y)) :
    (rightMappingSpaceHomEquiv T _ _ (u ≫ rightMappingSpaceTowerMap c x y f)).val =
      (rightMappingSpaceHomEquiv T _ _ u).val ≫ G.map f := by
  dsimp only [rightMappingSpaceTowerMap]
  rw [← Category.assoc]
  have hx : (G.map f).app (op ⦋0⦌) ((c.π.app j).app (op ⦋0⦌) x) =
      (c.π.app k).app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) (op ⦋0⦌)) x
  have hy : (G.map f).app (op ⦋0⦌) ((c.π.app j).app (op ⦋0⦌) y) =
      (c.π.app k).app (op ⦋0⦌) y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) (op ⦋0⦌)) y
  exact (rightMappingSpaceHomEquiv_eqToHom hx hy T
    (u ≫ rightMappingSpaceMap (G.map f) ((c.π.app j).app (op ⦋0⦌) x)
      ((c.π.app j).app (op ⦋0⦌) y))).trans (rightMappingSpaceMap_homEquiv (G.map f) _ _ u)

/-- Tower of right mapping spaces associated to a cone `c : Cone G` and two vertices of `c.pt`. -/
private def rightMappingSpaceTower {G : NatTower.{v} ⥤ SSet.{v}} (c : Cone G)
    (x y : c.pt _⦋0⦌) : NatTower.{v} ⥤ SSet.{v} where
  obj j := rightMappingSpace ((c.π.app j).app (op ⦋0⦌) x) ((c.π.app j).app (op ⦋0⦌) y)
  map f := rightMappingSpaceTowerMap c x y f
  map_id j := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceTowerMap c x y (𝟙 j)),
      rightMappingSpaceTowerMap_homEquiv, G.map_id, Category.comp_id]
  map_comp {j k l} f g := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceTowerMap c x y (f ≫ g)),
      rightMappingSpaceTowerMap_homEquiv, G.map_comp, ← Category.assoc,
      ← rightMappingSpaceTowerMap_homEquiv, ← Category.id_comp (rightMappingSpaceTowerMap c x y f),
      rightMappingSpaceTowerMap_homEquiv, Category.id_comp]

private def rightMappingSpaceTowerCone {G : NatTower.{v} ⥤ SSet.{v}} (c : Cone G)
    (x y : c.pt _⦋0⦌) : Cone (rightMappingSpaceTower c x y) where
  pt := rightMappingSpace x y
  π :=
    { app j := rightMappingSpaceMap (c.π.app j) x y
      naturality j k f := by
        apply (rightMappingSpaceHomEquiv _ _ _).injective
        apply Subtype.ext
        change (rightMappingSpaceHomEquiv _ _ _ (𝟙 _ ≫ rightMappingSpaceMap (c.π.app k) x y)).val =
          (rightMappingSpaceHomEquiv _ _ _
            (rightMappingSpaceMap (c.π.app j) x y ≫ rightMappingSpaceTowerMap c x y f)).val
        rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceTowerMap_homEquiv,
          ← Category.id_comp (rightMappingSpaceMap (c.π.app j) x y),
          rightMappingSpaceMap_homEquiv, Category.assoc, c.w]
        rfl }

private def rightMappingSpaceTowerLift {G : NatTower.{v} ⥤ SSet.{v}} {c : Cone G}
    (hc : IsLimit c) (x y : c.pt _⦋0⦌) (s : Cone (rightMappingSpaceTower c x y)) :
    s.pt ⟶ rightMappingSpace x y :=
  let jCone : Cone G :=
    { pt := simplicialJoin s.pt (Δ[0] : SSet.{v})
      π :=
        { app j := (rightMappingSpaceHomEquiv s.pt _ _ (s.π.app j)).val
          naturality j k f := by
            change 𝟙 _ ≫ (rightMappingSpaceHomEquiv s.pt _ _ (s.π.app k)).val =
              (rightMappingSpaceHomEquiv s.pt _ _ (s.π.app j)).val ≫ G.map f
            rw [Category.id_comp, ← s.w f]
            exact rightMappingSpaceTowerMap_homEquiv c x y f s.pt (s.π.app j) } }
  (rightMappingSpaceHomEquiv s.pt x y).symm
    ⟨hc.lift jCone,
      hc.hom_ext fun j ↦ by
        rw [Category.assoc, hc.fac, SSet.const_comp]
        exact (rightMappingSpaceHomEquiv s.pt _ _ (s.π.app j)).property.1,
      hc.hom_ext fun j ↦ by
        rw [Category.assoc, hc.fac, SSet.const_comp]
        exact (rightMappingSpaceHomEquiv s.pt _ _ (s.π.app j)).property.2⟩

private def isLimit_rightMappingSpaceTowerCone {G : NatTower.{v} ⥤ SSet.{v}} {c : Cone G}
    (hc : IsLimit c) (x y : c.pt _⦋0⦌) :
    IsLimit (rightMappingSpaceTowerCone c x y) where
  lift s := rightMappingSpaceTowerLift hc x y s
  fac s j := by
    apply (rightMappingSpaceHomEquiv s.pt _ _).injective
    apply Subtype.ext
    have h1 := rightMappingSpaceMap_homEquiv (c.π.app j) x y (rightMappingSpaceTowerLift hc x y s)
    refine h1.trans ?_
    dsimp only [rightMappingSpaceTowerLift]
    exact (congrArg (· ≫ c.π.app j)
      (congrArg Subtype.val (Equiv.apply_symm_apply (rightMappingSpaceHomEquiv s.pt x y) _))).trans
      (hc.fac _ j)
  uniq s m hm := by
    apply (rightMappingSpaceHomEquiv s.pt x y).injective
    apply Subtype.ext
    dsimp only [rightMappingSpaceTowerLift]
    rw [Equiv.apply_symm_apply]
    apply hc.hom_ext
    intro j
    rw [hc.fac, ← rightMappingSpaceMap_homEquiv]
    exact congrArg (fun u ↦ (rightMappingSpaceHomEquiv s.pt _ _ u).val) (hm j)

/-- Stagewise finality detection on a strict limit of a tower of quasicategories with
inner-fibration transitions. -/
private theorem isFinal_of_forall_isFinal_tower (G : NatTower.{v} ⥤ SSet.{v})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hInner : ∀ n : ℕ, InnerFibration (G.map (natTowerStep n)))
    {c : Cone G} (hc : IsLimit c) (hPtQ : c.pt.Quasicategory)
    {y : c.pt _⦋0⦌}
    (hy : ∀ n : ℕ, IsFinal (G.obj (towerStage n)) ((c.π.app (towerStage n)).app (op ⦋0⦌) y)) :
    IsFinal c.pt y := by
  let : c.pt.Quasicategory := hPtQ
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  intro x
  let F := rightMappingSpaceTower c x y
  let hcF := isLimit_rightMappingSpaceTowerCone hc x y
  have hTrivStage (n : ℕ) : trivialKanFibrations (terminal.from (F.obj (towerStage n))) := by
    let : (G.obj (towerStage n)).Quasicategory := hQ n
    exact (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace _).1
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 (hy n)) _
  have hStepTriv (n : ℕ) : trivialKanFibrations (F.map (natTowerStep n)) := by
    let : (G.obj (towerStage n)).Quasicategory := hQ n
    let : InnerFibration (G.map (natTowerStep n)) := hInner n
    have hFib1 : Fibration (rightMappingSpaceMap (G.map (natTowerStep n))
        ((c.π.app (towerStage (n + 1))).app (op ⦋0⦌) x)
        ((c.π.app (towerStage (n + 1))).app (op ⦋0⦌) y)) :=
      fibration_rightMappingSpaceMap (G.map (natTowerStep n)) _ _
    have hFib : Fibration (F.map (natTowerStep n)) := by
      let : Fibration (rightMappingSpaceMap (G.map (natTowerStep n))
          ((c.π.app (towerStage (n + 1))).app (op ⦋0⦌) x)
          ((c.π.app (towerStage (n + 1))).app (op ⦋0⦌) y)) := hFib1
      change Fibration (rightMappingSpaceMap _ _ _ ≫ eqToHom _)
      exact inferInstance
    exact trivialKanFibrations_of_fibration_of_trivialKan_to_terminal _ hFib
      (hTrivStage (n + 1)) (hTrivStage n)
  have hProj0 : trivialKanFibrations ((rightMappingSpaceTowerCone c x y).π.app (towerStage 0)) :=
    trivialKanFibrations_limit_π_of_trivialFibration_tail F hcF 0 fun r _ ↦ hStepTriv r
  have hComp : (rightMappingSpaceTowerCone c x y).π.app (towerStage 0) ≫
      terminal.from (F.obj (towerStage 0)) = terminal.from (rightMappingSpace x y) :=
    terminal.hom_ext _ _
  rw [← hComp, trivialKanFibrations_eq_rlp_monomorphisms]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hProj0
  have hT0 := hTrivStage 0
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hT0
  exact (MorphismProperty.rlp (MorphismProperty.monomorphisms SSet.{v})).comp_mem _ _ hProj0 hT0

private theorem simplicialOvercategoryHomEquiv_eqToHom {K X : SSet.{v}} {p₁ p₂ : K ⟶ X}
    (hp : p₁ = p₂) (T : SSet.{v}) (u : T ⟶ simplicialOvercategory p₁) :
    (simplicialOvercategoryHomEquiv p₂ T (u ≫ eqToHom (congrArg simplicialOvercategory hp))).val =
      (simplicialOvercategoryHomEquiv p₁ T u).val := by
  subst hp; simp

private def overcategoryTowerMap {K : SSet.{v}} {E : NatTower.{v} ⥤ SSet.{v}} (c : Cone E)
    (p : K ⟶ c.pt) {j k : NatTower.{v}} (f : j ⟶ k) :
    simplicialOvercategory (p ≫ c.π.app j) ⟶ simplicialOvercategory (p ≫ c.π.app k) :=
  simplicialOvercategoryPostcomp (p ≫ c.π.app j) (E.map f) ≫
    eqToHom (congrArg simplicialOvercategory (by rw [Category.assoc, c.w f]))

private theorem overcategoryTowerMap_homEquiv {K : SSet.{v}} {E : NatTower.{v} ⥤ SSet.{v}}
    (c : Cone E) (p : K ⟶ c.pt) {j k : NatTower.{v}} (f : j ⟶ k) (T : SSet.{v})
    (u : T ⟶ simplicialOvercategory (p ≫ c.π.app j)) :
    (simplicialOvercategoryHomEquiv (p ≫ c.π.app k) T (u ≫ overcategoryTowerMap c p f)).val =
      (simplicialOvercategoryHomEquiv (p ≫ c.π.app j) T u).val ≫ E.map f := by
  dsimp only [overcategoryTowerMap]
  rw [← Category.assoc, simplicialOvercategoryHomEquiv_eqToHom (by rw [Category.assoc, c.w f]),
    simplicialOvercategoryHomEquiv_postcomp]

/-- Tower of simplicial overcategories associated to a cone `c : Cone E` and a diagram
`p : K ⟶ c.pt`. -/
private def overcategoryTower {K : SSet.{v}} {E : NatTower.{v} ⥤ SSet.{v}} (c : Cone E)
    (p : K ⟶ c.pt) : NatTower.{v} ⥤ SSet.{v} where
  obj j := simplicialOvercategory (p ≫ c.π.app j)
  map f := overcategoryTowerMap c p f
  map_id j := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (overcategoryTowerMap c p (𝟙 j)),
      overcategoryTowerMap_homEquiv, E.map_id, Category.comp_id]
  map_comp {j k l} f g := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (overcategoryTowerMap c p (f ≫ g)),
      overcategoryTowerMap_homEquiv, E.map_comp, ← Category.assoc,
      ← overcategoryTowerMap_homEquiv, ← Category.id_comp (overcategoryTowerMap c p f),
      overcategoryTowerMap_homEquiv, Category.id_comp]

private def overcategoryTowerCone {K : SSet.{v}} {E : NatTower.{v} ⥤ SSet.{v}} (c : Cone E)
    (p : K ⟶ c.pt) : Cone (overcategoryTower c p) where
  pt := simplicialOvercategory p
  π :=
    { app j := simplicialOvercategoryPostcomp p (c.π.app j)
      naturality j k f := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        change (simplicialOvercategoryHomEquiv _ _
            (𝟙 _ ≫ simplicialOvercategoryPostcomp p (c.π.app k))).val =
          (simplicialOvercategoryHomEquiv _ _
            (simplicialOvercategoryPostcomp p (c.π.app j) ≫ overcategoryTowerMap c p f)).val
        rw [simplicialOvercategoryHomEquiv_postcomp, overcategoryTowerMap_homEquiv,
          ← Category.id_comp (simplicialOvercategoryPostcomp p (c.π.app j)),
          simplicialOvercategoryHomEquiv_postcomp, Category.assoc, c.w] }

private def isLimit_overcategoryTowerCone {K : SSet.{v}} {E : NatTower.{v} ⥤ SSet.{v}}
    {c : Cone E} (hc : IsLimit c) (p : K ⟶ c.pt) :
    IsLimit (overcategoryTowerCone c p) where
  lift s :=
    let jCone : Cone E :=
      { pt := simplicialJoin s.pt K
        π :=
          { app j := (simplicialOvercategoryHomEquiv (p ≫ c.π.app j) s.pt (s.π.app j)).val
            naturality j k f := by
              change 𝟙 _ ≫ (simplicialOvercategoryHomEquiv _ s.pt (s.π.app k)).val =
                (simplicialOvercategoryHomEquiv _ s.pt (s.π.app j)).val ≫ E.map f
              rw [Category.id_comp, ← s.w f]
              exact overcategoryTowerMap_homEquiv c p f s.pt (s.π.app j) } }
    (simplicialOvercategoryHomEquiv p s.pt).symm
      ⟨hc.lift jCone,
        hc.hom_ext fun j ↦ by
          rw [Category.assoc, hc.fac]
          exact (simplicialOvercategoryHomEquiv (p ≫ c.π.app j) s.pt (s.π.app j)).property⟩
  fac s j := by
    apply (simplicialOvercategoryHomEquiv _ s.pt).injective
    apply Subtype.ext
    dsimp only [overcategoryTowerCone]
    rw [simplicialOvercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
    exact hc.fac _ j
  uniq s m hm := by
    apply (simplicialOvercategoryHomEquiv p s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply hc.hom_ext
    intro j
    dsimp only [overcategoryTowerCone] at hm
    rw [hc.fac, ← simplicialOvercategoryHomEquiv_postcomp, hm j]

/-- **Stagewise limit-diagram detection** on a strict limit of a categorical-fibration tower of
quasicategories: a cone `q : Δ[0] ⋆ K ⟶ c.pt` is a limit diagram as soon as `q ≫ c.π.app n` is a
limit diagram in `E(n)` for every `n : ℕ`. -/
private theorem isLimitDiagram_of_forall_isLimitDiagram_tower {K : SSet.{v}}
    (E : NatTower.{v} ⥤ SSet.{v})
    (hQ : ∀ n : ℕ, (E.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (E.map (natTowerStep n)))
    {c : Cone E} (hc : IsLimit c)
    (q : simplicialLeftCone K ⟶ c.pt)
    (hq : ∀ n : ℕ, IsLimitDiagram (q ≫ c.π.app (towerStage n))) :
    IsLimitDiagram q := by
  let : c.pt.Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib hc
  let p : K ⟶ c.pt := simplicialLeftConeDiagram.app K ≫ q
  let y : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hLim_iff : IsLimitDiagram q ↔ IsFinal (simplicialOvercategory p) y := by
    have h1 := isInfinityLimit_iff_isLimitDiagram p y
    dsimp only [y] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  rw [hLim_iff]
  have hOverQ (n : ℕ) : ((overcategoryTower c p).obj (towerStage n)).Quasicategory := by
    let : (E.obj (towerStage n)).Quasicategory := hQ n
    exact quasicategory_simplicialOvercategory _
  have hOverInner (n : ℕ) : InnerFibration ((overcategoryTower c p).map (natTowerStep n)) := by
    let : (E.obj (towerStage n)).Quasicategory := hQ n
    let : (E.obj (towerStage (n + 1))).Quasicategory := hQ (n + 1)
    let : InnerFibration (E.map (natTowerStep n)) :=
      ((quasicategoryIsofibrations_iff _).1
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib n))).1
    change InnerFibration (simplicialOvercategoryPostcomp _ (E.map (natTowerStep n)) ≫ eqToHom _)
    rw [innerFibration_iff]
    exact innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 inferInstance)
      (innerFibrations.of_isIso _)
  refine isFinal_of_forall_isFinal_tower (overcategoryTower c p) hOverQ hOverInner
    (isLimit_overcategoryTowerCone hc p) (quasicategory_simplicialOvercategory p) fun n ↦ ?_
  have hStage : IsInfinityLimit (p ≫ c.π.app (towerStage n))
      (((overcategoryTowerCone c p).π.app (towerStage n)).app (op ⦋0⦌) y) := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    have hVal : (simplicialOvercategoryVertexEquiv (p ≫ c.π.app (towerStage n))
        (((overcategoryTowerCone c p).π.app (towerStage n)).app (op ⦋0⦌) y)).val =
        q ≫ c.π.app (towerStage n) := by
      have h1 := simplicialOvercategoryHomEquiv_postcomp p (c.π.app (towerStage n))
        (SSet.yonedaEquiv.symm y)
      rw [SSet.yonedaEquiv_symm_comp] at h1
      change (simplicialOvercategoryVertexEquiv (p ≫ c.π.app (towerStage n))
          (((overcategoryTowerCone c p).π.app (towerStage n)).app (op ⦋0⦌) y)).val =
        (simplicialOvercategoryVertexEquiv p y).val ≫ c.π.app (towerStage n) at h1
      exact h1.trans (congrArg (· ≫ c.π.app (towerStage n))
        (congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv p) ⟨q, rfl⟩)))
    rw [hVal]
    exact hq n
  exact hStage

end TowerLimitDetection

/-! ### Section 4b.1: Strict categorical-fibration sheaf tower and stagewise right-adjoint objects -/

section StrictSheafFibrationTower

private theorem simplicialGeometricWeakEquivalences_iff_isIso_Q_map {A B : SSet.{v}} (f : A ⟶ B) :
    simplicialGeometricWeakEquivalences f ↔ IsIso (toSimplicialGeometricHomotopyCategory.map f) := by
  constructor
  · intro hf
    exact Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences f hf
  · intro hIso
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    let E := Localization.uniq toSimplicialGeometricHomotopyCategory
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
      simplicialGeometricWeakEquivalences
    have hNat : E.functor.map (toSimplicialGeometricHomotopyCategory.map f) =
        (Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
          simplicialGeometricWeakEquivalences).hom.app A ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f ≫
        (Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
          simplicialGeometricWeakEquivalences).inv.app B := by
      let α := Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
        simplicialGeometricWeakEquivalences
      have hsq : E.functor.map (toSimplicialGeometricHomotopyCategory.map f) ≫ α.hom.app B =
          α.hom.app A ≫ LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f :=
        α.hom.naturality f
      calc
        E.functor.map (toSimplicialGeometricHomotopyCategory.map f)
          = E.functor.map (toSimplicialGeometricHomotopyCategory.map f) ≫ 𝟙 _ :=
              (Category.comp_id _).symm
        _ = E.functor.map (toSimplicialGeometricHomotopyCategory.map f) ≫
              (α.hom.app B ≫ α.inv.app B) :=
              congrArg (_ ≫ ·) (α.app B).hom_inv_id.symm
        _ = (E.functor.map (toSimplicialGeometricHomotopyCategory.map f) ≫ α.hom.app B) ≫
              α.inv.app B := (Category.assoc _ _ _).symm
        _ = (α.hom.app A ≫ LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f) ≫
              α.inv.app B := congrArg (· ≫ _) hsq
        _ = α.hom.app A ≫ LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f ≫
              α.inv.app B := Category.assoc _ _ _
    have hMapIso : IsIso (E.functor.map (toSimplicialGeometricHomotopyCategory.map f)) :=
      E.functor.map_isIso _
    rw [hNat] at hMapIso
    have h1 := IsIso.of_isIso_comp_left
      ((Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
        simplicialGeometricWeakEquivalences).hom.app A)
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f ≫
        (Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
          LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
          simplicialGeometricWeakEquivalences).inv.app B)
    exact IsIso.of_isIso_comp_right
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f)
      ((Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.{v}
        simplicialGeometricWeakEquivalences).inv.app B)

private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_iff_isIso_homotopyHomMap
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) (x y : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap p x y) ↔
      IsIso (homotopyHomMap p (x := x) (y := y) rfl rfl) := by
  have hArrow : simplicialGeometricWeakEquivalences (rightMappingSpaceMap p x y) ↔
      simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y) :=
    (MorphismProperty.arrow_mk_iso_iff simplicialGeometricWeakEquivalences
      (rightMappingSpaceMapArrowIso p x y))
  rw [hArrow, simplicialGeometricWeakEquivalences_iff_isIso_Q_map]
  have hNat := rightMappingSpaceHomotopyIso_naturality p x y
  rw [← isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso (p.app (op ⦋0⦌) x)
      (p.app (op ⦋0⦌) y)).hom, hNat, isIso_comp_left_iff]

/-- Enriched postcomposition naturality of `homotopyHomMap`. -/
private theorem postHom_map_local {C D : SSet.{v}} (f : C ⟶ D) (z : C _⦋0⦌)
    {x y : C _⦋0⦌} (e : Edge x y) :
    eHomWhiskerLeft SimplicialGeometricHomotopyCategory (eVertex C z) (eEdge e) ≫
      homotopyHomMap f (x := z) (y := y) rfl rfl =
    homotopyHomMap f (x := z) (y := x) rfl rfl ≫
      eHomWhiskerLeft SimplicialGeometricHomotopyCategory
        (eVertex D (f.app (op ⦋0⦌) z)) (eEdge (e.map f)) := by
  let H := SimplicialGeometricHomotopyCategory.{v}
  unfold eEdge eVertex
  rw [← homotopyEnrichmentEdge_map]
  simp only [homotopyHomMap_normalize]
  let F := SimplicialMap.homotopyEnrichedFunctor f
  have aux {a b c : SimplicialMap.homotopyEnrichment C}
      {a' b' c' : SimplicialMap.homotopyEnrichment D}
      (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c')
      (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
      eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫
        (F.map a c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hc)) =
      (F.map a b ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hb)) ≫
        eHomWhiskerLeft H (ForgetEnrichment.of H a')
          (ForgetEnrichment.homOf H
            (p ≫ (F.map b c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) hb hc)))) := by
    subst a' b' c'
    have h := LeanFormalizations.Quasicategories.EnrichedEquivalence.map_postcomp F
      (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p)
    change eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫ F.map a c =
      F.map a b ≫ eHomWhiskerLeft H (ForgetEnrichment.of H (F.obj a))
        (ForgetEnrichment.homOf H (p ≫ F.map b c)) at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  exact aux (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
      coherentRealization coherentRealizationObjectsIso f z)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
      coherentRealization coherentRealizationObjectsIso f x)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
      coherentRealization coherentRealizationObjectsIso f y)
    (homotopyEnrichmentEdge e)

/-- Invariance of `simplicialGeometricWeakEquivalences (rightMappingSpaceMap p a b)` under
replacing `a` and `b` by isomorphic objects in `Ho(C)`. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    {a a' b b' : C _⦋0⦌}
    (ea : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (eb : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (h : simplicialGeometricWeakEquivalences (rightMappingSpaceMap p a b)) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap p a' b') := by
  rw [simplicialGeometricWeakEquivalences_rightMappingSpaceMap_iff_isIso_homotopyHomMap] at h ⊢
  obtain ⟨fa₀, hfa⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ea.hom
  obtain ⟨fb₀, hfb⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom eb.hom
  let fa : Edge a a' := fa₀
  let fb : Edge b b' := fb₀
  have hfaIso : IsIso (homMk fa) := by rw [hfa]; exact inferInstance
  have hfbIso : IsIso (homMk fb) := by rw [hfb]; exact inferInstance
  have hfaPIso : IsIso (homMk (fa.map p)) := by
    rw [← mapHomotopyCategory_map_homMk]; exact (mapHomotopyCategory p).map_isIso (homMk fa)
  have hfbPIso : IsIso (homMk (fb.map p)) := by
    rw [← mapHomotopyCategory_map_homMk]; exact (mapHomotopyCategory p).map_isIso (homMk fb)
  let H := SimplicialGeometricHomotopyCategory.{v}
  have hPreA : IsIso (eHomWhiskerRight H (eEdge fa) (eVertex C b)) := by
    have : IsIso (eEdge fa) := (isIso_eEdge_iff fa).2 hfaIso
    exact isIso_preHom _ _
  have hPrePA : IsIso (eHomWhiskerRight H (eEdge (fa.map p)) (eVertex D (p.app (op ⦋0⦌) b))) := by
    have : IsIso (eEdge (fa.map p)) := (isIso_eEdge_iff (fa.map p)).2 hfaPIso
    exact isIso_preHom _ _
  have hPostB : IsIso (eHomWhiskerLeft H (eVertex C a') (eEdge fb)) := by
    have : IsIso (eEdge fb) := (isIso_eEdge_iff fb).2 hfbIso
    exact isIso_postHom _ _
  have hPostPB : IsIso (eHomWhiskerLeft H (eVertex D (p.app (op ⦋0⦌) a')) (eEdge (fb.map p))) := by
    have : IsIso (eEdge (fb.map p)) := (isIso_eEdge_iff (fb.map p)).2 hfbPIso
    exact isIso_postHom _ _
  have hNatA := preHom_map p fa b
  have ha'b : IsIso (homotopyHomMap p (x := a') (y := b) rfl rfl) := by
    have hComp : IsIso (eHomWhiskerRight H (eEdge fa) (eVertex C b) ≫
        homotopyHomMap p (x := a) (y := b) rfl rfl) := inferInstance
    have hComp' : IsIso (homotopyHomMap p (x := a') (y := b) rfl rfl ≫
        eHomWhiskerRight H (eEdge (fa.map p)) (eVertex D (p.app (op ⦋0⦌) b))) :=
      isIso_of_eq hNatA.symm hComp
    exact IsIso.of_isIso_comp_right (homotopyHomMap p (x := a') (y := b) rfl rfl)
      (eHomWhiskerRight H (eEdge (fa.map p)) (eVertex D (p.app (op ⦋0⦌) b)))
  have hNatB := postHom_map_local p a' fb
  have hCompB : IsIso (homotopyHomMap p (x := a') (y := b) rfl rfl ≫
      eHomWhiskerLeft H (eVertex D (p.app (op ⦋0⦌) a')) (eEdge (fb.map p))) := inferInstance
  have hCompB' : IsIso (eHomWhiskerLeft H (eVertex C a') (eEdge fb) ≫
      homotopyHomMap p (x := a') (y := b') rfl rfl) :=
    isIso_of_eq hNatB hCompB
  exact IsIso.of_isIso_comp_left
    (eHomWhiskerLeft H (eVertex C a') (eEdge fb))
    (homotopyHomMap p (x := a') (y := b') rfl rfl)

/-- If `L ⊣ R` is an adjunction of quasicategories and the unit component `η_{R z}` is an
isomorphism in `Ho(C)` (in particular when the counit `ε_z : L (R z) ⟶ z` is an iso), then `L`
induces a geometric weak equivalence `Hom^R(a, R z) ⟶ Hom^R(L a, L (R z))` for every `a`. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_isIso_unit
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    {b : C _⦋0⦌} (hb : IsIso (homMk (η.component b))) (a : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap L a b) := by
  rw [simplicialGeometricWeakEquivalences_rightMappingSpaceMap_iff_isIso_homotopyHomMap]
  have h1 : IsIso (η.geometricHomMap a (L.app (op ⦋0⦌) b)) :=
    η.isIso_geometricHomMap hη a (L.app (op ⦋0⦌) b)
  have h2 : IsIso (eHomWhiskerLeft SimplicialGeometricHomotopyCategory
      (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
        (SimplicialMap.homotopyEnrichmentVertex C a))
      (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
        (homotopyEnrichmentEdge (η.component b)))) := by
    have : IsIso (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
        (homotopyEnrichmentEdge (η.component b))) :=
      (isIso_eEdge_iff (η.component b)).2 hb
    exact isIso_postHom _ _
  have hEq := postHom_component η a b
  have hComp : IsIso (homotopyHomMap L (x := a) (y := b) rfl rfl ≫
      η.geometricHomMap a (L.app (op ⦋0⦌) b)) := by
    rw [← hEq]; exact h2
  exact IsIso.of_isIso_comp_right (homotopyHomMap L (x := a) (y := b) rfl rfl)
    (η.geometricHomMap a (L.app (op ⦋0⦌) b))

private theorem isIso_unitTransformation_iff_adjunctionUnit {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit) (W : C _⦋0⦌)
    (u : Edge W (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) W)))
    (hu : homMk u = adj.unit.app (HomotopyCategory.mk W)) :
    IsIso (homMk (η.component W)) ↔ IsIso (homMk u) := by
  have hηU := η.bijective_component_comp hη W
  have hAdjU (H : D _⦋0⦌) : Function.Bijective
      (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory R).map g) := by
    have hEq : (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory R).map g) =
        adj.homEquiv (HomotopyCategory.mk W) (HomotopyCategory.mk H) := by
      funext g; rw [hu]
      exact (adj.homEquiv_unit (HomotopyCategory.mk W) (HomotopyCategory.mk H) g).symm
    rw [hEq]
    exact (adj.homEquiv _ _).bijective
  obtain ⟨g1, hg1⟩ := (hηU (L.app (op ⦋0⦌) W)).2 (homMk u)
  obtain ⟨g2, hg2⟩ := (hAdjU (L.app (op ⦋0⦌) W)).2 (homMk (η.component W))
  dsimp only at hg1 hg2
  have hgIso : IsIso g1 := by
    refine ⟨g2, ?_, ?_⟩
    · apply (hηU _).1
      dsimp only
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg1, hg2,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    · apply (hAdjU _).1
      dsimp only
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg2, hg1,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
  have : IsIso ((mapHomotopyCategory R).map g1) := (mapHomotopyCategory R).map_isIso g1
  constructor
  · intro _; exact isIso_of_eq hg1.symm inferInstance
  · intro h2
    have : IsIso (homMk (η.component W) ≫ (mapHomotopyCategory R).map g1) :=
      isIso_of_eq hg1 h2
    exact IsIso.of_isIso_comp_right (homMk (η.component W)) ((mapHomotopyCategory R).map g1)

/-- If `L ⊣ R` is an adjunction of quasicategories and the counit of the induced homotopy-category
adjunction at `z` is an isomorphism in `Ho(D)`, then `L` induces a geometric weak equivalence
`Hom^R(a, R z) ⟶ Hom^R(L a, L (R z))` for every `a : C _⦋0⦌`. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_isIso_counit
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R)
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    {z : D _⦋0⦌} (hz : IsIso (adj.counit.app (HomotopyCategory.mk z)))
    (a : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap L a (R.app (op ⦋0⦌) z)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
  have hTri := adj.right_triangle_components (HomotopyCategory.mk z)
  have hIsoRc : IsIso ((mapHomotopyCategory R).map (adj.counit.app (HomotopyCategory.mk z))) :=
    (mapHomotopyCategory R).map_isIso _
  have hUnitAdjIso : IsIso (adj.unit.app (HomotopyCategory.mk (R.app (op ⦋0⦌) z))) := by
    have hComp : IsIso (adj.unit.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk z)) ≫
        (mapHomotopyCategory R).map (adj.counit.app (HomotopyCategory.mk z))) := by
      rw [hTri]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right
      (adj.unit.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk z)))
      ((mapHomotopyCategory R).map (adj.counit.app (HomotopyCategory.mk z)))
  obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk (R.app (op ⦋0⦌) z)))
  have huIso : IsIso (homMk u) := by rw [hu]; exact hUnitAdjIso
  have hηIso : IsIso (homMk (η.component (R.app (op ⦋0⦌) z))) :=
    (isIso_unitTransformation_iff_adjunctionUnit adj η hη (R.app (op ⦋0⦌) z) u hu).2 huIso
  exact simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_isIso_unit η hη hηIso a

/-- Lifting an invertible edge `e : p(a) ⟶ b` strictly along a categorical fibration `p : A ⟶ B`
between quasicategories to an invertible 1-simplex `k : Δ[1] ⟶ A` starting strictly at `a` and
projecting strictly to `SSet.yonedaEquiv.symm e.edge`. -/
private theorem exists_strict_isIso_edge_lift_of_categoricalFibrations {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) (hp : SSet.categoricalFibrations p)
    (a : A _⦋0⦌) (b : B _⦋0⦌)
    (e : Edge (p.app (op ⦋0⦌) a) b) (heIso : IsIso (homMk e)) :
    ∃ k : (Δ[1] : SSet.{v}) ⟶ A,
      k ≫ p = SSet.yonedaEquiv.symm e.edge ∧
      stdSimplex.δ (1 : Fin 2) ≫ k = SSet.yonedaEquiv.symm a ∧
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k))) := by
  have hFibCore : Fibration (equivalenceCoreMap p) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p
      ((categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp)
  have hMemE : e.edge ∈ (equivalenceCore B).obj (op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk e).2 heIso
  let eCore : (Δ[1] : SSet.{v}) ⟶ (equivalenceCore B : SSet.{v}) :=
    Subcomplex.lift (SSet.yonedaEquiv.symm e.edge) (by
      rintro ⟨k⟩ x ⟨σ, rfl⟩
      have h1 := (equivalenceCore B).map (SSet.stdSimplex.objEquiv σ).op hMemE
      have hApp : (SSet.yonedaEquiv.symm e.edge).app (op k) σ =
          B.map (SSet.stdSimplex.objEquiv σ).op e.edge := by
        simp [SSet.yonedaEquiv_symm_app]
      rwa [hApp])
  have hCoreLift_ι : eCore ≫ (equivalenceCore B).ι = SSet.yonedaEquiv.symm e.edge :=
    Subcomplex.lift_ι _ _
  let aCore : (equivalenceCore A : SSet.{v}) _⦋0⦌ := ⟨a, vertex_mem_equivalenceCore a⟩
  let fHorn : (Λ[1, 0] : SSet.{v}) ⟶ (equivalenceCore A : SSet.{v}) := SSet.const aCore
  have hSq : CommSq fHorn (Λ[1, 0].ι : (Λ[1, 0] : SSet.{v}) ⟶ Δ[1])
      (equivalenceCoreMap p) eCore := by
    refine ⟨?_⟩
    apply (cancel_mono (equivalenceCore B).ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, Category.assoc, hCoreLift_ι]
    ext ⟨⟨n⟩⟩ ⟨σ, hσ⟩
    have hσ0 : σ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) := by
      apply SSet.stdSimplex.ext
      intro i
      change σ i = 0
      rcases Fin.eq_zero_or_eq_succ (σ i) with h0 | ⟨k, hk⟩
      · exact h0
      · exfalso
        have hk1 : σ i = 1 := by
          have := Fin.eq_zero k; rw [this] at hk; exact hk
        have hRange : Set.range σ ∪ {(0 : Fin 2)} = Set.univ := by
          ext j; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          fin_cases j
          · exact Or.inr rfl
          · exact Or.inl ⟨i, hk1⟩
        exact hσ hRange
    have hLHS : ((fHorn ≫ (equivalenceCore A).ι ≫ p).app (op ⦋n⦌)) ⟨σ, hσ⟩ =
        B.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (p.app (op ⦋0⦌) a) := by
      change (p.app (op ⦋n⦌)) (A.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op a) = _
      exact NatTrans.naturality_apply p (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op a
    have hRHS : ((Λ[1, 0].ι ≫ SSet.yonedaEquiv.symm e.edge).app (op ⦋n⦌)) ⟨σ, hσ⟩ =
        B.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (p.app (op ⦋0⦌) a) := by
      change (SSet.yonedaEquiv.symm e.edge).app (op ⦋n⦌) σ = _
      rw [hσ0, SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply]
      have hFac : SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 =
          SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext k; rfl
      rw [hFac, op_comp, CategoryTheory.Functor.map_comp]
      change B.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (B.δ (1 : Fin 2) e.edge) = _
      rw [e.src_eq]
    exact hLHS.trans hRHS.symm
  have hLiftProp : HasLiftingProperty (Λ[1, 0].ι : (Λ[1, 0] : SSet.{v}) ⟶ Δ[1])
      (equivalenceCoreMap p) := by
    have hRlp : SSet.anodyneExtensions.rlp (equivalenceCoreMap p) := by
      rw [SSet.anodyneExtensions_eq_llp_rlp, MorphismProperty.rlp_llp_rlp]
      exact (SSet.modelCategoryQuillen.fibration_iff _).1 hFibCore
    exact hRlp _ (SSet.anodyneExtensions.horn_ι (n := 1) (0 : Fin 2))
  obtain ⟨hl⟩ := (hLiftProp.sq_hasLift hSq).exists_lift
  let k : (Δ[1] : SSet.{v}) ⟶ A := hl.l ≫ (equivalenceCore A).ι
  have hMap : k ≫ p = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [k]
    rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc, hl.fac_right, hCoreLift_ι]
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ k = SSet.yonedaEquiv.symm a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hδ1 : stdSimplex.δ (1 : Fin 2) =
        horn.ι (0 : Fin 2) (1 : Fin 2) (by decide) ≫ Λ[1, 0].ι := (horn.ι_ι 0 1 (by decide)).symm
    dsimp only [k]
    rw [← Category.assoc, hδ1, Category.assoc (horn.ι _ _ _), hl.fac_left]
    change SSet.yonedaEquiv (SSet.const a) = a
    exact SSet.yonedaEquiv_const a
  have hIsoG : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k))) := by
    refine (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' (SSet.yonedaEquiv k))).1 ?_
    change SSet.yonedaEquiv (hl.l ≫ (equivalenceCore A).ι) ∈ (equivalenceCore A).obj (op ⦋1⦌)
    rw [SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv hl.l).property
  exact ⟨k, hMap, hSrc, hIsoG⟩

/-- Lifting an isomorphism in `Ho(B)` along a categorical fibration `p : A ⟶ B` between
quasicategories to an isomorphism in `Ho(A)` with strictly prescribed target vertex. -/
private theorem exists_isIso_lift_of_categoricalFibrations {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) (hp : SSet.categoricalFibrations p)
    (a : A _⦋0⦌) (b : B _⦋0⦌)
    (α : HomotopyCategory.mk (p.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk b) :
    ∃ (a' : A _⦋0⦌), p.app (op ⦋0⦌) a' = b ∧
      Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk a') := by
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom α.hom
  have heIso : IsIso (homMk e) := by rw [he]; exact inferInstance
  obtain ⟨k, hMap, hSrc, hIsoG⟩ :=
    exists_strict_isIso_edge_lift_of_categoricalFibrations p hp a b e heIso
  have hSrcV : A.δ (1 : Fin 2) (SSet.yonedaEquiv k) = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hSrc, Equiv.apply_symm_apply]
  let a' : A _⦋0⦌ := A.δ (0 : Fin 2) (SSet.yonedaEquiv k)
  have hPa' : p.app (op ⦋0⦌) a' = b := by
    have h0 := congrArg (fun u ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u)) hMap
    rw [← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq] at h0
    exact h0
  exact ⟨a', hPa', ⟨eqToIso (congrArg HomotopyCategory.mk hSrcV.symm) ≪≫
    asIso (homMk (Edge.mk' (SSet.yonedaEquiv k)))⟩⟩

set_option maxHeartbeats 400000 in
/-- Strict edge lift along a map whose right-mapping-space map is a trivial Kan fibration. -/
private theorem exists_edge_lift_of_trivialKanFibrations_rightMappingSpaceMap {C D : SSet.{v}}
    (P : C ⟶ D) {a z : C _⦋0⦌}
    (hTriv : trivialKanFibrations (rightMappingSpaceMap P a z))
    (g : Edge (P.app (op ⦋0⦌) a) (P.app (op ⦋0⦌) z)) :
    ∃ f : Edge a z, (f.map P).edge = g.edge := by
  have hInl00 : simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    congr 1; ext i; fin_cases i; rfl
  have hInr00 : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    congr 1; ext i; fin_cases i; rfl
  let gJoin : simplicialJoin (Δ[0] : SSet.{v}) Δ[0] ⟶ D :=
    (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm g.edge
  have hgL : simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫ gJoin =
      SSet.const (P.app (op ⦋0⦌) a) := by
    dsimp only [gJoin]
    rw [← Category.assoc, hInl00, g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hgR : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫ gJoin =
      SSet.const (P.app (op ⦋0⦌) z) := by
    dsimp only [gJoin]
    rw [← Category.assoc, hInr00, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let vg : (Δ[0] : SSet.{v}) ⟶ rightMappingSpace (P.app (op ⦋0⦌) a) (P.app (op ⦋0⦌) z) :=
    (rightMappingSpaceHomEquiv Δ[0] _ _).symm ⟨gJoin, hgL, hgR⟩
  let botIncl : ((⊥ : Subcomplex (Δ[0] : SSet.{v})) : SSet.{v}) ⟶ Δ[0] :=
    (⊥ : Subcomplex (Δ[0] : SSet.{v})).ι
  have hLiftProp : HasLiftingProperty botIncl (rightMappingSpaceMap P a z) :=
    hasLiftingProperty_of_trivialKanFibrations botIncl hTriv
  let fBot : ((⊥ : Subcomplex (Δ[0] : SSet.{v})) : SSet.{v}) ⟶ rightMappingSpace a z :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.2
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro x; exact False.elim x.2 }
  let sq : CommSq fBot botIncl (rightMappingSpaceMap P a z) vg :=
    ⟨by apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x; exact False.elim x.2⟩
  obtain ⟨hl⟩ := (hLiftProp.sq_hasLift sq).exists_lift
  let fJoin := (rightMappingSpaceHomEquiv Δ[0] a z hl.l)
  let fMap : (Δ[1] : SSet.{v}) ⟶ C := (simplicialJoinStdIso 0 0).inv ≫ fJoin.val
  let fEdge : Edge a z := Edge.mk (SSet.yonedaEquiv fMap)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq]; exact hInl00.symm
      rw [h1, fJoin.property.1, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq]; exact hInr00.symm
      rw [h0, fJoin.property.2, SSet.yonedaEquiv_const])
  refine ⟨fEdge, ?_⟩
  have hVal : fJoin.val ≫ P = gJoin := by
    have h1 := rightMappingSpaceMap_homEquiv P a z hl.l
    rw [hl.fac_right] at h1
    rw [← h1]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (rightMappingSpaceHomEquiv Δ[0] _ _) _)
  change (P.app (op ⦋1⦌)) (SSet.yonedaEquiv fMap) = g.edge
  rw [← SSet.yonedaEquiv_comp]
  have hMapEq : fMap ≫ P = SSet.yonedaEquiv.symm g.edge := by
    dsimp only [fMap]
    rw [Category.assoc, hVal]
    dsimp only [gJoin]
    rw [Iso.inv_hom_id_assoc]
  rw [hMapEq]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv g.edge

/-- Bijectivity on homotopy-category Hom-sets from a trivial Kan fibration on right mapping
spaces. -/
private theorem bijective_mapHomotopyCategory_of_trivialKanFibrations_rightMappingSpaceMap
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (P : C ⟶ D) {a z : C _⦋0⦌}
    (hTriv : trivialKanFibrations (rightMappingSpaceMap P a z)) :
    Function.Bijective (fun φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk z ↦
      (mapHomotopyCategory P).map φ) := by
  have hWeq : simplicialGeometricWeakEquivalences (rightMappingSpaceMap P a z) :=
    ((trivialKanFibrations_iff_fibration_and_weakEquivalence _).1 hTriv).2
  have hIso : IsIso (homotopyHomMap P (x := a) (y := z) rfl rfl) :=
    (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_iff_isIso_homotopyHomMap P a z).1 hWeq
  constructor
  · intro φ₁ φ₂ hEq
    dsimp only at hEq
    have h1 := homEnrichedEquiv_map P φ₁
    have h2 := homEnrichedEquiv_map P φ₂
    rw [hEq] at h1
    have hEqTo : ForgetEnrichment.homTo SimplicialGeometricHomotopyCategory (homEnrichedEquiv a z φ₁) ≫
        homotopyHomMap P (x := a) (y := z) rfl rfl =
      ForgetEnrichment.homTo SimplicialGeometricHomotopyCategory (homEnrichedEquiv a z φ₂) ≫
        homotopyHomMap P (x := a) (y := z) rfl rfl := h1.trans h2.symm
    have hCancel := (cancel_mono (homotopyHomMap P (x := a) (y := z) rfl rfl)).1 hEqTo
    have hOf := congrArg (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory) hCancel
    rw [ForgetEnrichment.homOf_homTo, ForgetEnrichment.homOf_homTo] at hOf
    exact (homEnrichedEquiv a z).injective hOf
  · intro ψ
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨f, hf⟩ := exists_edge_lift_of_trivialKanFibrations_rightMappingSpaceMap P hTriv g
    refine ⟨homMk f, ?_⟩
    dsimp only
    rw [mapHomotopyCategory_map_homMk, ← hg]
    exact congrArg homMk (Edge.ext hf)

/-- Recursive stage data for the strict categorical-fibration replacement of the closed-exhaustion
sheaf pullback tower `n ↦ Shv(ULift (A n))`. -/
private structure StrictSheafStage {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) (n : ℕ) where
  obj : SSet.{u + 1}
  quasicategory : obj.Quasicategory
  equiv : (sheavesOfSpace (ULift.{u + 1} (A n)) spaces.{u} : SSet.{u + 1}) ⟶ obj
  isEquiv : SSet.categoricalEquivalences equiv

private def strictSheafStageRec {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) (n : ℕ) : StrictSheafStage A n :=
  match n with
  | 0 =>
    { obj := (sheavesOfSpace (ULift.{u + 1} (A 0)) spaces.{u} : SSet.{u + 1})
      quasicategory := fullSubcategory_quasicategory _
      equiv := 𝟙 _
      isEquiv := SSet.categoricalEquivalences.id_mem _ }
  | n + 1 =>
    let prev := strictSheafStageRec A hA n
    let : prev.obj.Quasicategory := prev.quasicategory
    let fac := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations
      (sheafPullback (stageStepIncl hA n) ≫ prev.equiv)
    let : InnerFibration fac.p := ((quasicategoryIsofibrations_iff fac.p).1 fac.hp).1
    { obj := fac.Z
      quasicategory := quasicategory_of_innerFibration fac.p
      equiv := fac.i
      isEquiv := (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions fac.i fac.hi).2 }

private def strictSheafStepMap {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) (n : ℕ) :
    (strictSheafStageRec A hA (n + 1)).obj ⟶ (strictSheafStageRec A hA n).obj :=
  let prev := strictSheafStageRec A hA n
  let fac := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations
    (sheafPullback (stageStepIncl hA n) ≫ prev.equiv)
  fac.p

private theorem strictSheafStepMap_fac {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) (n : ℕ) :
    (strictSheafStageRec A hA (n + 1)).equiv ≫ strictSheafStepMap A hA n =
      sheafPullback (stageStepIncl hA n) ≫ (strictSheafStageRec A hA n).equiv :=
  (factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations
    (sheafPullback (stageStepIncl hA n) ≫ (strictSheafStageRec A hA n).equiv)).fac

private theorem strictSheafStepMap_categoricalFibrations {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    SSet.categoricalFibrations (strictSheafStepMap A hA n) := by
  let prev := strictSheafStageRec A hA n
  let : prev.obj.Quasicategory := prev.quasicategory
  let : (strictSheafStageRec A hA (n + 1)).obj.Quasicategory :=
    (strictSheafStageRec A hA (n + 1)).quasicategory
  exact (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations
      (sheafPullback (stageStepIncl hA n) ≫ prev.equiv)).hp

private def strictSheafTowerStepComp {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) (n k : ℕ) :
    (strictSheafStageRec A hA (n + k)).obj ⟶ (strictSheafStageRec A hA n).obj :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => strictSheafStepMap A hA (n + k) ≫ strictSheafTowerStepComp A hA n k

private def strictSheafTowerMapRec {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) {m n : ℕ} (h : n ≤ m) :
    (strictSheafStageRec A hA m).obj ⟶ (strictSheafStageRec A hA n).obj :=
  eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) (Nat.add_sub_cancel' h).symm) ≫
    strictSheafTowerStepComp A hA n (m - n)

private theorem strictSheafTowerStepComp_add {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) (n a b : ℕ) :
    eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) (Nat.add_assoc n a b).symm) ≫
      strictSheafTowerStepComp A hA (n + a) b ≫ strictSheafTowerStepComp A hA n a =
      strictSheafTowerStepComp A hA n (a + b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, strictSheafTowerStepComp, eqToHom_refl, Category.id_comp]
  | succ b ih =>
    change eqToHom _ ≫ (strictSheafStepMap A hA (n + a + b) ≫
        strictSheafTowerStepComp A hA (n + a) b) ≫ strictSheafTowerStepComp A hA n a =
      strictSheafStepMap A hA (n + (a + b)) ≫ strictSheafTowerStepComp A hA n (a + b)
    have hShift : ∀ {p q : ℕ} (h : p = q),
        eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) (congrArg (· + 1) h)) ≫
          strictSheafStepMap A hA q =
        strictSheafStepMap A hA p ≫
          eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) h) := by
      rintro _ _ rfl; simp
    rw [Category.assoc, ← Category.assoc (eqToHom _), hShift (Nat.add_assoc n a b).symm,
      Category.assoc, ih]

private theorem strictSheafTowerMapRec_comp {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) {k m n : ℕ} (h1 : m ≤ k) (h2 : n ≤ m) :
    strictSheafTowerMapRec A hA h1 ≫ strictSheafTowerMapRec A hA h2 =
      strictSheafTowerMapRec A hA (h2.trans h1) := by
  dsimp only [strictSheafTowerMapRec]
  have hAdd : n + (m - n) + (k - m) = n + (k - n) := by omega
  have hCast : ∀ {a b : ℕ} (hab : a = b) (p : ℕ),
      eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) (by rw [hab])) ≫
        strictSheafTowerStepComp A hA b p =
      strictSheafTowerStepComp A hA a p ≫
        eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) hab) := by
    rintro _ _ rfl _; simp
  have h1' : eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
        (Nat.add_sub_cancel' h1).symm) ≫
      strictSheafTowerStepComp A hA m (k - m) ≫
        eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
          (Nat.add_sub_cancel' h2).symm) =
      eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
        (by rw [Nat.add_sub_cancel' h2, Nat.add_sub_cancel' h1])) ≫
        strictSheafTowerStepComp A hA (n + (m - n)) (k - m) := by
    have hEq := hCast (Nat.add_sub_cancel' h2).symm (k - m)
    rw [← hEq, ← Category.assoc, eqToHom_trans]
  rw [Category.assoc, ← Category.assoc (strictSheafTowerStepComp A hA m (k - m)),
    ← Category.assoc (eqToHom _), h1', Category.assoc]
  have hStep := strictSheafTowerStepComp_add A hA n (m - n) (k - m)
  have hSubEq : (m - n) + (k - m) = k - n := by omega
  have hFinal : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (hEq1 : k = n + d₁) (hEq2 : k = n + d₂),
      eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) hEq1) ≫
        strictSheafTowerStepComp A hA n d₁ =
      eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) hEq2) ≫
        strictSheafTowerStepComp A hA n d₂ := by
    rintro _ _ rfl _ _; rfl
  have hEq0 := congrArg (eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
      (by omega : k = n + ((m - n) + (k - m)))) ≫ ·) hStep
  simp only [← Category.assoc, eqToHom_trans] at hEq0
  have hEq1 : eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
        (by rw [Nat.add_sub_cancel' h2, Nat.add_sub_cancel' h1])) ≫
      strictSheafTowerStepComp A hA (n + (m - n)) (k - m) ≫
      strictSheafTowerStepComp A hA n (m - n) =
      eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
        (by omega : k = n + ((m - n) + (k - m)))) ≫
        strictSheafTowerStepComp A hA n ((m - n) + (k - m)) := by
    simpa only [Category.assoc] using hEq0
  exact hEq1.trans (hFinal _ _ hSubEq (by omega) (by omega))

/-- The strict categorical-fibration tower `E : NatTower.{u + 1} ⥤ SSet.{u + 1}` replacing
`n ↦ Shv(ULift (A n))` along `sheafPullback (stageStepIncl hA n)`. -/
private def strictSheafTower {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) : NatTower.{u + 1} ⥤ SSet.{u + 1} where
  obj j := (strictSheafStageRec A hA j.unop.down).obj
  map {j k} f := strictSheafTowerMapRec A hA (ULift.up_le.1 (leOfHom f.unop))
  map_id j := by
    dsimp only [strictSheafTowerMapRec]
    have h0 : j.unop.down - j.unop.down = 0 := Nat.sub_self _
    generalize_proofs hp
    revert hp
    rw [h0]
    intro hp
    simp [strictSheafTowerStepComp]
  map_comp {j k l} f g := (strictSheafTowerMapRec_comp A hA _ _).symm

private theorem strictSheafTower_map_step {X : Type u} [TopologicalSpace X] (A : ℕ → Set X)
    (hA : Monotone A) (n : ℕ) :
    (strictSheafTower A hA).map (natTowerStep n) = strictSheafStepMap A hA n := by
  change strictSheafTowerMapRec A hA (Nat.le_succ n) = _
  dsimp only [strictSheafTowerMapRec]
  have h1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
  generalize_proofs hp
  revert hp
  rw [h1]
  intro hp
  simp [strictSheafTowerStepComp]

private def stageSpanIncl {X : Type u} [TopologicalSpace X] {A : ℕ → Set X} (hA : Monotone A)
    {m r : ℕ} (hmr : m ≤ r) : C(ULift.{u + 1} (A m), ULift.{u + 1} (A r)) :=
  uliftContinuousMap.{u, u + 1} ⟨Set.inclusion (hA hmr), continuous_inclusion (hA hmr)⟩

/-- Inductive builder for the stagewise right-adjoint object `z_Y` in `limit (strictSheafTower A hA)`
above a sheaf `Y` on `A m` (using closedness of `A (m + t)` in paracompact Hausdorff `A (m + t + 1)`
and isofibration lifting along `strictSheafStepMap`). -/
private structure TowerRightAdjointStep {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hA : Monotone A) (m : ℕ)
    (Y : (sheavesOfSpace (ULift.{u + 1} (A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) (t : ℕ) where
  pt : (strictSheafStageRec A hA (m + t)).obj _⦋0⦌
  iso :
    let : (strictSheafStageRec A hA (m + t)).obj.Quasicategory :=
      (strictSheafStageRec A hA (m + t)).quasicategory
    HomotopyCategory.mk pt ≅
      HomotopyCategory.mk ((strictSheafStageRec A hA (m + t)).equiv.app (op ⦋0⦌)
        ((sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m t)) spaces.{u}).app (op ⦋0⦌) Y))

/-- Closed-subspace counit isomorphism specialized to the step inclusion `A k ↪ A (k + 1)`. -/
private theorem isIso_counit_stageStep {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X} (hA : Monotone A)
    (hClosed : ∀ n, IsClosed (A n)) (k : ℕ)
    (H : (sheavesOfSpace (ULift.{u + 1} (A k)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso ((sheafPullback_isLeftAdjoint (stageStepIncl hA k)).nonempty_adjunction.some.counit.app
      (HomotopyCategory.mk H)) := by
  let : ParacompactSpace (A (k + 1)) := (hClosed (k + 1)).isClosedEmbedding_subtypeVal.paracompactSpace
  let : T2Space (A (k + 1)) := inferInstance
  let Yk : Set (A (k + 1)) := (Subtype.val : A (k + 1) → X) ⁻¹' A k
  have hYk : IsClosed Yk := (hClosed k).preimage continuous_subtype_val
  let eHomeo : ULift.{u + 1} (A k) ≃ₜ ULift.{u + 1} Yk :=
    { toFun x := ULift.up ⟨⟨x.down.1, hA (Nat.le_succ k) x.down.2⟩, x.down.2⟩
      invFun y := ULift.up ⟨y.down.1.1, y.down.2⟩
      left_inv x := rfl
      right_inv y := rfl
      continuous_toFun := continuous_uliftUp.comp
        (Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_uliftDown) _) _)
      continuous_invFun := continuous_uliftUp.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_uliftDown)) _) }
  let jSub : C(ULift.{u + 1} Yk, ULift.{u + 1} (A (k + 1))) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  let eHom : C(ULift.{u + 1} (A k), ULift.{u + 1} Yk) := ⟨eHomeo, eHomeo.continuous⟩
  let eInv : C(ULift.{u + 1} Yk, ULift.{u + 1} (A k)) := ⟨eHomeo.symm, eHomeo.symm.continuous⟩
  have hFac : jSub.comp eHom = stageStepIncl hA k :=
    ContinuousMap.ext fun _ ↦ rfl
  let dirE : (sheavesOfSpace (ULift.{u + 1} (A k)) spaces.{u} : SSet.{u + 1}) ≅
      (sheavesOfSpace (ULift.{u + 1} Yk) spaces.{u} : SSet.{u + 1}) :=
    { hom := sheafDirectImage eHom spaces.{u}
      inv := sheafDirectImage eInv spaces.{u}
      hom_inv_id := by
        rw [← sheafDirectImage_comp]
        have h : eInv.comp eHom = ContinuousMap.id _ :=
          ContinuousMap.ext fun x ↦ eHomeo.left_inv x
        rw [h, sheafDirectImage_id]
      inv_hom_id := by
        rw [← sheafDirectImage_comp]
        have h : eHom.comp eInv = ContinuousMap.id _ :=
          ContinuousMap.ext fun x ↦ eHomeo.right_inv x
        rw [h, sheafDirectImage_id] }
  have hDirFac : dirE.hom ≫ sheafDirectImage jSub spaces.{u} =
      sheafDirectImage (stageStepIncl hA k) spaces.{u} := by
    dsimp only [dirE]
    rw [← sheafDirectImage_comp, hFac]
  let adjStep := (sheafPullback_isLeftAdjoint (stageStepIncl hA k)).nonempty_adjunction.some
  let adjSub := (sheafPullback_isLeftAdjoint jSub).nonempty_adjunction.some
  have hMapComp {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) :
      mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)
  have hMapId (A : SSet.{u + 1}) : mapHomotopyCategory (𝟙 A) = 𝟭 A.HomotopyCategory :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id A)
  let eCat : (sheavesOfSpace (ULift.{u + 1} (A k)) spaces.{u} : SSet.{u + 1}).HomotopyCategory ≌
      (sheavesOfSpace (ULift.{u + 1} Yk) spaces.{u} : SSet.{u + 1}).HomotopyCategory :=
    CategoryTheory.Equivalence.mk (mapHomotopyCategory dirE.hom) (mapHomotopyCategory dirE.inv)
      (eqToIso (by rw [← hMapComp, dirE.hom_inv_id, hMapId])).symm
      (eqToIso (by rw [← hMapComp, dirE.inv_hom_id, hMapId]))
  let adjComp := adjSub.comp eCat.symm.toAdjunction
  let adjLeft := adjComp.ofNatIsoLeft (eqToIso (hMapComp _ _).symm)
  let adjEquiv : mapHomotopyCategory (sheafPullback jSub ≫ dirE.inv) ⊣
      mapHomotopyCategory (dirE.hom ≫ sheafDirectImage jSub spaces.{u}) :=
    adjLeft.ofNatIsoRight (eqToIso (hMapComp _ _).symm)
  let adjStep' : mapHomotopyCategory (sheafPullback jSub ≫ dirE.inv) ⊣
      mapHomotopyCategory (sheafDirectImage (stageStepIncl hA k) spaces.{u}) :=
    adjEquiv.ofNatIsoRight (eqToIso (congrArg mapHomotopyCategory hDirFac))
  let natL : mapHomotopyCategory (sheafPullback (stageStepIncl hA k)) ≅
      mapHomotopyCategory (sheafPullback jSub ≫ dirE.inv) :=
    adjStep.leftAdjointUniq adjStep'
  have hIsoSub : IsIso (adjSub.counit.app ((mapHomotopyCategory dirE.hom).obj (HomotopyCategory.mk H))) :=
    isIso_homMk_counit_sheafPullback_closed hYk (dirE.hom.app (op ⦋0⦌) H)
  have hIsoComp : IsIso (adjComp.counit.app (HomotopyCategory.mk H)) := by
    have hIsoSub' : IsIso (adjSub.counit.app (eCat.symm.inverse.obj (HomotopyCategory.mk H))) :=
      hIsoSub
    have h1 : IsIso (eCat.symm.functor.map
        (adjSub.counit.app (eCat.symm.inverse.obj (HomotopyCategory.mk H)))) :=
      eCat.symm.functor.map_isIso _
    have h2 : IsIso (eCat.symm.toAdjunction.counit.app (HomotopyCategory.mk H)) :=
      inferInstanceAs (IsIso (eCat.symm.counitIso.hom.app (HomotopyCategory.mk H)))
    dsimp only [adjComp]
    rw [CategoryTheory.Adjunction.comp_counit_app]
    exact inferInstance
  have hIsoLeft : IsIso (adjLeft.counit.app (HomotopyCategory.mk H)) := by
    dsimp only [adjLeft, CategoryTheory.Adjunction.ofNatIsoLeft]
    rw [NatTrans.comp_app, Functor.whiskerLeft_app]
    exact inferInstance
  have hIsoEquiv : IsIso (adjEquiv.counit.app (HomotopyCategory.mk H)) := by
    dsimp only [adjEquiv, CategoryTheory.Adjunction.ofNatIsoRight]
    rw [NatTrans.comp_app, Functor.whiskerRight_app]
    have : IsIso ((mapHomotopyCategory (sheafPullback jSub ≫ dirE.inv)).map
        ((eqToIso (hMapComp dirE.hom (sheafDirectImage jSub spaces.{u})).symm).inv.app
          (HomotopyCategory.mk H))) :=
      (mapHomotopyCategory _).map_isIso _
    exact inferInstance
  have hIsoStep' : IsIso (adjStep'.counit.app (HomotopyCategory.mk H)) := by
    dsimp only [adjStep', CategoryTheory.Adjunction.ofNatIsoRight]
    rw [NatTrans.comp_app, Functor.whiskerRight_app]
    have : IsIso ((mapHomotopyCategory (sheafPullback jSub ≫ dirE.inv)).map
        ((eqToIso (congrArg mapHomotopyCategory hDirFac)).inv.app (HomotopyCategory.mk H))) :=
      (mapHomotopyCategory _).map_isIso _
    exact inferInstance
  -- Transfer `IsIso (adjStep'.counit.app H)` to `adjStep.counit.app H` via `leftAdjointUniq`!
  have hEqCounit : adjStep.counit.app (HomotopyCategory.mk H) =
      natL.hom.app ((mapHomotopyCategory (sheafDirectImage (stageStepIncl hA k) spaces.{u})).obj
        (HomotopyCategory.mk H)) ≫ adjStep'.counit.app (HomotopyCategory.mk H) := by
    have := CategoryTheory.Adjunction.leftAdjointUniq_hom_app_counit adjStep adjStep'
      (HomotopyCategory.mk H)
    exact this.symm
  rw [hEqCounit]
  infer_instance

private theorem exists_next_towerRightAdjointStep {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X} (hA : Monotone A)
    (hClosed : ∀ n, IsClosed (A n)) (m : ℕ)
    (Y : (sheavesOfSpace (ULift.{u + 1} (A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) (t : ℕ)
    (cur : TowerRightAdjointStep hA m Y t) :
    ∃ nxt : TowerRightAdjointStep hA m Y (t + 1),
      (strictSheafStepMap A hA (m + t)).app (op ⦋0⦌) nxt.pt = cur.pt := by
  let : (strictSheafStageRec A hA (m + t)).obj.Quasicategory :=
    (strictSheafStageRec A hA (m + t)).quasicategory
  let : (strictSheafStageRec A hA (m + t + 1)).obj.Quasicategory :=
    (strictSheafStageRec A hA (m + t + 1)).quasicategory
  let H : (sheavesOfSpace (ULift.{u + 1} (A (m + t))) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m t)) spaces.{u}).app (op ⦋0⦌) Y
  have hCompIncl : (stageStepIncl hA (m + t)).comp (stageSpanIncl hA (Nat.le_add_right m t)) =
      stageSpanIncl hA (Nat.le_add_right m (t + 1)) := ContinuousMap.ext fun _ ↦ rfl
  have hDirEq :
      (sheafDirectImage (stageStepIncl hA (m + t)) spaces.{u}).app (op ⦋0⦌) H =
      (sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m (t + 1))) spaces.{u}).app (op ⦋0⦌) Y := by
    change (sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m t)) spaces.{u} ≫
        sheafDirectImage (stageStepIncl hA (m + t)) spaces.{u}).app (op ⦋0⦌) Y = _
    rw [← sheafDirectImage_comp, hCompIncl]
    rfl
  have hCounitIso : IsIso ((sheafPullback_isLeftAdjoint (stageStepIncl hA (m + t))).nonempty_adjunction.some.counit.app
      (HomotopyCategory.mk H)) :=
    isIso_counit_stageStep hA hClosed (m + t) H
  let a0 : (strictSheafStageRec A hA (m + t + 1)).obj _⦋0⦌ :=
    (strictSheafStageRec A hA (m + t + 1)).equiv.app (op ⦋0⦌)
      ((sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m (t + 1))) spaces.{u}).app (op ⦋0⦌) Y)
  have hPa0 : (strictSheafStepMap A hA (m + t)).app (op ⦋0⦌) a0 =
      (strictSheafStageRec A hA (m + t)).equiv.app (op ⦋0⦌)
        ((sheafPullback (stageStepIncl hA (m + t))).app (op ⦋0⦌)
          ((sheafDirectImage (stageStepIncl hA (m + t)) spaces.{u}).app (op ⦋0⦌) H)) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (strictSheafStepMap_fac A hA (m + t)) (op ⦋0⦌))
      ((sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m (t + 1))) spaces.{u}).app (op ⦋0⦌) Y)
    change (strictSheafStepMap A hA (m + t)).app (op ⦋0⦌) a0 =
      (strictSheafStageRec A hA (m + t)).equiv.app (op ⦋0⦌)
        ((sheafPullback (stageStepIncl hA (m + t))).app (op ⦋0⦌)
          ((sheafDirectImage (stageSpanIncl hA (Nat.le_add_right m (t + 1))) spaces.{u}).app (op ⦋0⦌) Y)) at h1
    rw [h1, ← hDirEq]
  let α : HomotopyCategory.mk ((strictSheafStepMap A hA (m + t)).app (op ⦋0⦌) a0) ≅
      HomotopyCategory.mk cur.pt :=
    eqToIso (congrArg HomotopyCategory.mk hPa0) ≪≫
      (mapHomotopyCategory (strictSheafStageRec A hA (m + t)).equiv).mapIso
        (asIso ((sheafPullback_isLeftAdjoint (stageStepIncl hA (m + t))).nonempty_adjunction.some.counit.app
          (HomotopyCategory.mk H))) ≪≫
      cur.iso.symm
  obtain ⟨pt', hpt', ⟨β⟩⟩ := exists_isIso_lift_of_categoricalFibrations
    (strictSheafStepMap A hA (m + t)) (strictSheafStepMap_categoricalFibrations A hA (m + t))
    a0 cur.pt α
  exact ⟨⟨pt', β.symm⟩, hpt'⟩

set_option maxHeartbeats 600000 in
/-- **Stagewise right-adjoint object in `limit (strictSheafTower A hA)`.**
For any `m : ℕ` and `Y ∈ Shv(ULift (A m))`, there exists `z ∈ limit (strictSheafTower A hA)`
such that `P_m(z) = w_m(Y)` strictly and `rightMappingSpaceMap P_m a z` is a trivial Kan
fibration for every `a ∈ limit (strictSheafTower A hA)`. -/
private theorem exists_towerRightAdjointObj {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X} (hA : Monotone A)
    (hClosed : ∀ n, IsClosed (A n)) (m : ℕ)
    (Y : (sheavesOfSpace (ULift.{u + 1} (A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ z : (limit (strictSheafTower A hA)) _⦋0⦌,
      (limit.π (strictSheafTower A hA) (towerStage m)).app (op ⦋0⦌) z =
        (strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) Y ∧
      ∀ a : (limit (strictSheafTower A hA)) _⦋0⦌,
        trivialKanFibrations
          (rightMappingSpaceMap (limit.π (strictSheafTower A hA) (towerStage m)) a z) := by
  let E := strictSheafTower A hA
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory := (strictSheafStageRec A hA n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hA n
  let step0 : TowerRightAdjointStep hA m Y 0 :=
    let : (strictSheafStageRec A hA (m + 0)).obj.Quasicategory :=
      (strictSheafStageRec A hA (m + 0)).quasicategory
    { pt := (strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) Y
      iso := eqToIso (congrArg HomotopyCategory.mk (by
        have hId : stageSpanIncl hA (Nat.le_add_right m 0) = ContinuousMap.id _ :=
          ContinuousMap.ext fun _ ↦ rfl
        rw [hId, sheafDirectImage_id]; rfl)) }
  let build : (t : ℕ) → TowerRightAdjointStep hA m Y t := fun t ↦
    Nat.rec step0 (fun k cur ↦ (exists_next_towerRightAdjointStep hA hClosed m Y k cur).choose) t
  have hBuildStep (t : ℕ) :
      (strictSheafStepMap A hA (m + t)).app (op ⦋0⦌) (build (t + 1)).pt = (build t).pt :=
    (exists_next_towerRightAdjointStep hA hClosed m Y t (build t)).choose_spec
  let zApp (n : ℕ) : (Δ[0] : SSet.{u + 1}) ⟶ E.obj (towerStage n) :=
    if h : m ≤ n then
      SSet.const (build (n - m)).pt ≫
        eqToHom (congrArg (fun t ↦ E.obj (towerStage t)) (Nat.add_sub_cancel' h))
    else
      SSet.const ((strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) Y) ≫
        E.map ((homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (Nat.le_of_not_ge h))).op)
  have hzStep (n : ℕ) : zApp (n + 1) ≫ E.map (natTowerStep n) = zApp n := by
    by_cases hmn : m ≤ n
    · have hmn1 : m ≤ n + 1 := Nat.le_succ_of_le hmn
      have hSub : n + 1 - m = (n - m) + 1 := Nat.succ_sub hmn
      dsimp only [zApp]
      rw [dite_eq_left hmn1, dite_eq_left hmn]
      have hAux : ∀ (a b : ℕ) (hab : m + a = b) (hba : m + (a + 1) = b + 1),
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (build (a + 1)).pt) ≫
            eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) hba) ≫
              E.map (natTowerStep b) =
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (build a).pt) ≫
            eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) hab) := by
        intro a b hab hba; subst hab
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [strictSheafTower_map_step, SSet.const_comp]
        exact congrArg (SSet.const (X := (Δ[0] : SSet.{u + 1}))) (hBuildStep a)
      have hCast : (SSet.const (X := (Δ[0] : SSet.{u + 1})) (build (n + 1 - m)).pt) ≫
          eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) (Nat.add_sub_cancel' hmn1)) =
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (build ((n - m) + 1)).pt) ≫
            eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
              (by rw [← Nat.add_assoc, Nat.add_sub_cancel' hmn])) := by
        generalize_proofs hp1 hp2
        clear hAux
        revert hp1 hp2
        rw [hSub]
        intro hp1 hp2; rfl
      rw [Category.assoc, ← Category.assoc _ (eqToHom _), hCast, Category.assoc]
      exact hAux (n - m) n (Nat.add_sub_cancel' hmn) (by rw [← Nat.add_assoc, Nat.add_sub_cancel' hmn])
    · by_cases hmn1 : m ≤ n + 1
      · have hEq : n + 1 = m := Nat.le_antisymm (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn)) hmn1
        dsimp only [zApp]
        rw [dite_eq_left hmn1, dite_eq_right hmn]
        subst hEq
        have hSub0 : (n + 1) - (n + 1) = 0 := Nat.sub_self _
        have hG0 : (SSet.const (X := (Δ[0] : SSet.{u + 1})) (build ((n + 1) - (n + 1))).pt) ≫
            eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj) (Nat.add_sub_cancel' hmn1)) =
            (SSet.const (X := (Δ[0] : SSet.{u + 1})) ((strictSheafStageRec A hA (n + 1)).equiv.app (op ⦋0⦌) Y)) := by
          generalize_proofs hp1
          revert hp1
          rw [hSub0]
          intro hp1
          simp [build, step0]
        rw [Category.assoc]
        calc
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (build ((n + 1) - (n + 1))).pt) ≫
              eqToHom _ ≫ E.map (natTowerStep n)
            = ((SSet.const (X := (Δ[0] : SSet.{u + 1})) (build ((n + 1) - (n + 1))).pt) ≫ eqToHom _) ≫
                E.map (natTowerStep n) := (Category.assoc _ _ _).symm
          _ = (SSet.const (X := (Δ[0] : SSet.{u + 1})) ((strictSheafStageRec A hA (n + 1)).equiv.app (op ⦋0⦌) Y)) ≫
                E.map (natTowerStep n) := congrArg (· ≫ _) hG0
          _ = _ := congrArg (fun e ↦ (SSet.const (X := (Δ[0] : SSet.{u + 1})) _) ≫ E.map e)
              (Subsingleton.elim _ _)
      · dsimp only [zApp]
        rw [dite_eq_right hmn1, dite_eq_right hmn, Category.assoc, ← E.map_comp]
        exact congrArg (fun e ↦ SSet.const _ ≫ E.map e) (Subsingleton.elim _ _)
  let zCone : Cone E :=
    { pt := Δ[0]
      π :=
        { app j := zApp j.unop.down
          naturality j k u := by
            have hNat := natTowerStep_naturality (A := (Functor.const NatTower.{u + 1}).obj Δ[0])
              (B := E) zApp (fun n ↦ by
                change 𝟙 Δ[0] ≫ zApp n = zApp (n + 1) ≫ E.map (natTowerStep n)
                rw [Category.id_comp, hzStep n]) u
            simpa only [Functor.const_obj_map, Category.id_comp] using hNat } }
  let zMap : (Δ[0] : SSet.{u + 1}) ⟶ limit E := limit.lift E zCone
  let z : (limit E) _⦋0⦌ := SSet.yonedaEquiv zMap
  have hzProj (n : ℕ) : SSet.const ((limit.π E (towerStage n)).app (op ⦋0⦌) z) = zApp n := by
    have h1 := limit.lift_π zCone (towerStage n)
    change zMap ≫ limit.π E (towerStage n) = zApp n at h1
    rw [← h1]
    have hZ : zMap = SSet.const z := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hZ, SSet.const_comp]
  have hzM : (limit.π E (towerStage m)).app (op ⦋0⦌) z =
      (strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) Y := by
    have h1 := congrArg SSet.yonedaEquiv (hzProj m)
    rw [SSet.yonedaEquiv_const] at h1
    rw [h1]
    dsimp only [zApp]
    rw [dite_eq_left (le_refl m)]
    have hSub0 : m - m = 0 := Nat.sub_self m
    generalize_proofs hp
    revert hp
    rw [hSub0]
    intro hp
    simp [build, step0, SSet.yonedaEquiv_const]
  refine ⟨z, hzM, fun a ↦ ?_⟩
  let F := rightMappingSpaceTower (limit.cone E) a z
  let hcF := isLimit_rightMappingSpaceTowerCone (limit.isLimit E) a z
  refine trivialKanFibrations_limit_π_of_trivialFibration_tail F hcF m fun r hmr ↦ ?_
  let : (E.obj (towerStage r)).Quasicategory := hQ r
  let : (E.obj (towerStage (r + 1))).Quasicategory := hQ (r + 1)
  have hInnerR : InnerFibration (E.map (natTowerStep r)) :=
    ((quasicategoryIsofibrations_iff _).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib r))).1
  have hFibR : Fibration (F.map (natTowerStep r)) := by
    let : InnerFibration (E.map (natTowerStep r)) := hInnerR
    have : Fibration (rightMappingSpaceMap (E.map (natTowerStep r))
        (((limit.cone E).π.app (towerStage (r + 1))).app (op ⦋0⦌) a)
        (((limit.cone E).π.app (towerStage (r + 1))).app (op ⦋0⦌) z)) :=
      fibration_rightMappingSpaceMap (E.map (natTowerStep r)) _ _
    change Fibration (rightMappingSpaceMap (E.map (natTowerStep r))
        (((limit.cone E).π.app (towerStage (r + 1))).app (op ⦋0⦌) a)
        (((limit.cone E).π.app (towerStage (r + 1))).app (op ⦋0⦌) z) ≫ eqToHom _)
    exact inferInstance
  refine (trivialKanFibrations_iff_fibration_and_weakEquivalence _).2 ⟨hFibR, ?_⟩
  -- Show `rightMappingSpaceMap (strictSheafStepMap A hA r) a_{r+1} z_{r+1}` is a weak equivalence!
  have hWeqEq : simplicialGeometricWeakEquivalences (F.map (natTowerStep r)) ↔
      simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (strictSheafStepMap A hA r)
          ((limit.π E (towerStage (r + 1))).app (op ⦋0⦌) a)
          ((limit.π E (towerStage (r + 1))).app (op ⦋0⦌) z)) := by
    change simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (E.map (natTowerStep r)) _ _ ≫ eqToHom _) ↔ _
    rw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact iff_of_eq (congrArg (fun p ↦ simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap p _ _)) (strictSheafTower_map_step A hA r))
  rw [hWeqEq]
  -- Pick `a' : Shv(ULift (A (r + 1)))` with `w_{r+1}(a') ≅ a_{r+1}`!
  have hEquivR1 := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (strictSheafStageRec A hA (r + 1)).isEquiv)
  obtain ⟨a'₀, ⟨ha'⟩⟩ := hEquivR1.2.mem_essImage
    (HomotopyCategory.mk ((limit.π E (towerStage (r + 1))).app (op ⦋0⦌) a))
  obtain ⟨a', rfl⟩ : ∃ a', HomotopyCategory.mk a' = a'₀ :=
    ⟨HomotopyCategory.objEquiv a'₀, HomotopyCategory.objEquiv.symm_apply_apply a'₀⟩
  -- Identify `z_{r+1}` with `w_{r+1} ((k_r)_* H_r)` in `Ho(E_{r+1})`!
  let H_r : (sheavesOfSpace (ULift.{u + 1} (A r)) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (sheafDirectImage (stageSpanIncl hA hmr) spaces.{u}).app (op ⦋0⦌) Y
  have hCompR : (stageStepIncl hA r).comp (stageSpanIncl hA hmr) =
      stageSpanIncl hA (Nat.le_succ_of_le hmr) := ContinuousMap.ext fun _ ↦ rfl
  have hDirR :
      (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r =
      (sheafDirectImage (stageSpanIncl hA (Nat.le_succ_of_le hmr)) spaces.{u}).app (op ⦋0⦌) Y := by
    change (sheafDirectImage (stageSpanIncl hA hmr) spaces.{u} ≫
        sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) Y = _
    rw [← sheafDirectImage_comp, hCompR]
  let : (strictSheafStageRec A hA (r + 1)).obj.Quasicategory :=
    (strictSheafStageRec A hA (r + 1)).quasicategory
  let : (strictSheafStageRec A hA r).obj.Quasicategory :=
    (strictSheafStageRec A hA r).quasicategory
  have hZeq : (limit.π E (towerStage (r + 1))).app (op ⦋0⦌) z =
      (eqToHom (congrArg (fun t ↦ (strictSheafStageRec A hA t).obj)
        (Nat.add_sub_cancel' (Nat.le_succ_of_le hmr)))).app (op ⦋0⦌)
        (build (r + 1 - m)).pt := by
    have h1 := congrArg SSet.yonedaEquiv (hzProj (r + 1))
    rw [SSet.yonedaEquiv_const] at h1
    rw [h1]
    dsimp only [zApp]
    rw [dite_eq_left (Nat.le_succ_of_le hmr), SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have hzIsoR1 : HomotopyCategory.mk ((limit.π E (towerStage (r + 1))).app (op ⦋0⦌) z) ≅
      HomotopyCategory.mk ((strictSheafStageRec A hA (r + 1)).equiv.app (op ⦋0⦌)
        ((sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r)) := by
    have hBuildIso : ∀ (s t : ℕ) (ht : m + t = s) (hms : m ≤ s),
        HomotopyCategory.mk ((eqToHom (congrArg (fun u ↦ (strictSheafStageRec A hA u).obj) ht)).app (op ⦋0⦌)
          (build t).pt) ≅
        HomotopyCategory.mk ((strictSheafStageRec A hA s).equiv.app (op ⦋0⦌)
          ((sheafDirectImage (stageSpanIncl hA hms) spaces.{u}).app (op ⦋0⦌) Y)) := by
      intro s t ht hms; subst ht
      simpa only [eqToHom_refl, NatTrans.id_app, types_id_apply] using (build t).iso
    exact eqToIso (congrArg HomotopyCategory.mk hZeq) ≪≫
      hBuildIso (r + 1) (r + 1 - m) (Nat.add_sub_cancel' (Nat.le_succ_of_le hmr))
        (Nat.le_succ_of_le hmr) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (congrArg _ hDirR.symm))
  -- Reduce via `simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso` to `w_{r+1}(a')` and `w_{r+1}((k_r)_* H_r)`!
  refine simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_iso
    (strictSheafStepMap A hA r) ha' hzIsoR1.symm ?_
  -- Use `w_{r+1} ≫ p_r = k_r^* ≫ w_r` and full faithfulness of `w_{r+1}`, `w_r`!
  rw [simplicialGeometricWeakEquivalences_rightMappingSpaceMap_iff_isIso_homotopyHomMap]
  have hFF1 : IsIso (homotopyHomMap (strictSheafStageRec A hA (r + 1)).equiv
      (x := a') (y := (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff _ _).1 hEquivR1.1 _ _
  have hEquivR0 := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (strictSheafStageRec A hA r).isEquiv)
  have hFF0 : IsIso (homotopyHomMap (strictSheafStageRec A hA r).equiv
      (x := (sheafPullback (stageStepIncl hA r)).app (op ⦋0⦌) a')
      (y := (sheafPullback (stageStepIncl hA r)).app (op ⦋0⦌)
        ((sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r)) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff _ _).1 hEquivR0.1 _ _
  -- Closed-subspace counit iso at `H_r` gives `IsIso (homotopyHomMap (sheafPullback (stageStepIncl hA r)) ...)`!
  have hCounitIsoR : IsIso ((sheafPullback_isLeftAdjoint (stageStepIncl hA r)).nonempty_adjunction.some.counit.app
      (HomotopyCategory.mk H_r)) :=
    isIso_counit_stageStep hA hClosed r H_r
  have hPullWeq : IsIso (homotopyHomMap (sheafPullback (stageStepIncl hA r))
      (x := a') (y := (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r) rfl rfl) :=
    (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_iff_isIso_homotopyHomMap _ _ _).1
      (simplicialGeometricWeakEquivalences_rightMappingSpaceMap_of_isIso_counit
        (sheafPullback_isLeftAdjoint (stageStepIncl hA r))
        (sheafPullback_isLeftAdjoint (stageStepIncl hA r)).nonempty_adjunction.some hCounitIsoR a')
  -- Combine via `w_{r+1} ≫ p_r = k_r^* ≫ w_r`!
  have hCompLHS := mapHom_comp (strictSheafStageRec A hA (r + 1)).equiv
    (strictSheafStepMap A hA r) a' ((sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r)
  have hCompRHS := mapHom_comp (sheafPullback (stageStepIncl hA r))
    (strictSheafStageRec A hA r).equiv a'
    ((sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r)
  have hHomEq : ∀ {P Q : SSet.{u + 1}} {f g : P ⟶ Q} (hfg : f = g) (x y : P _⦋0⦌),
      IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) ↔
      IsIso (homotopyHomMap g (x := x) (y := y) rfl rfl) := by
    rintro _ _ _ _ rfl _ _; exact Iff.rfl
  have hRHS_iso : IsIso (homotopyHomMap
      (sheafPullback (stageStepIncl hA r) ≫ (strictSheafStageRec A hA r).equiv)
      (x := a') (y := (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r) rfl rfl) :=
    isIso_of_eq hCompRHS.symm inferInstance
  have hLHS_iso : IsIso (homotopyHomMap
      ((strictSheafStageRec A hA (r + 1)).equiv ≫ strictSheafStepMap A hA r)
      (x := a') (y := (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r) rfl rfl) :=
    (hHomEq (strictSheafStepMap_fac A hA r) _ _).2 hRHS_iso
  have hLHS_comp : IsIso (homotopyHomMap (strictSheafStageRec A hA (r + 1)).equiv
        (x := a') (y := (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r) rfl rfl ≫
      homotopyHomMap (strictSheafStepMap A hA r) rfl rfl) :=
    isIso_of_eq hCompLHS hLHS_iso
  exact IsIso.of_isIso_comp_left
    (homotopyHomMap (strictSheafStageRec A hA (r + 1)).equiv
      (x := a') (y := (sheafDirectImage (stageStepIncl hA r) spaces.{u}).app (op ⦋0⦌) H_r) rfl rfl)
    (homotopyHomMap (strictSheafStepMap A hA r) rfl rfl)

end StrictSheafFibrationTower

/-! ### Section 4b.2: Canonical limit cone in `limit (strictSheafTower A hA)` for every object `x` -/

section TowerLimitCone

private theorem stdSimplex_delta1_σ0_map {C : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⟶ C) (j : Fin 2) :
    g.app (op ⦋1⦌) ((Δ[1] : SSet.{v}).σ (0 : Fin 1) (stdSimplex.obj₀Equiv.symm j)) =
      (Edge.id (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).edge :=
  NatTrans.naturality_apply g (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.obj₀Equiv.symm j)

private theorem stdSimplex_delta1_σ0 {j : Fin 2} (w' : (Δ[1] : SSet.{v}) _⦋1⦌)
    (h0 : (SSet.stdSimplex.objEquiv w').toOrderHom 0 = j)
    (h1 : (SSet.stdSimplex.objEquiv w').toOrderHom 1 = j) :
    w' = (Δ[1] : SSet.{v}).σ (0 : Fin 1) (stdSimplex.obj₀Equiv.symm j) := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

private theorem isIso_homMk_delta1_map_of_isIso_id {C : SSet.{v}} [C.Quasicategory]
    (g : (Δ[1] : SSet.{v}) ⟶ C) (w' : (Δ[1] : SSet.{v}) _⦋1⦌)
    (hId : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv g)))) :
    IsIso (homMk (Edge.mk' (g.app (op ⦋1⦌) w'))) := by
  have hDegCase (j : Fin 2) (hw' : w' = (Δ[1] : SSet.{v}).σ (0 : Fin 1) (stdSimplex.obj₀Equiv.symm j)) :
      IsIso (homMk (Edge.mk' (g.app (op ⦋1⦌) w'))) := by
    rw [hw']
    refine isIso_homMk_of_edge_eq' (Edge.id (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
      (Edge.mk' (g.app (op ⦋1⦌) ((Δ[1] : SSet.{v}).σ (0 : Fin 1) (stdSimplex.obj₀Equiv.symm j))))
      (stdSimplex_delta1_σ0_map g j).symm ?_
    rw [HomotopyCategory.homMk_id]; exact IsIso.id _
  let f1 : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv w'
  have h01 : f1.toOrderHom 0 ≤ f1.toOrderHom 1 := f1.toOrderHom.monotone (by decide)
  have hFin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hFin2 (f1.toOrderHom 0) with h0 | h0 <;>
    rcases hFin2 (f1.toOrderHom 1) with h1 | h1
  · exact hDegCase 0 (stdSimplex_delta1_σ0 w' h0 h1)
  · have hf1 : f1 = 𝟙 ⦋1⦌ := by
      apply SimplexCategory.Hom.ext; refine DFunLike.ext _ _ fun i ↦ ?_
      fin_cases i
      · exact h0
      · exact h1
    have hw'Id : w' = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      rw [← hf1]; exact (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv w').symm
    rw [hw'Id]
    exact hId
  · exfalso; rw [h0, h1] at h01; exact absurd h01 (by decide)
  · exact hDegCase 1 (stdSimplex_delta1_σ0 w' h0 h1)

/-- A 1-simplex of `simplicialLeftCone K` whose edges in `K` and cone legs all map to equivalences
under `pBar : simplicialLeftCone K ⟶ C` maps to an equivalence in `C`. -/
private theorem isIso_homMk_of_forall_isIso_leftCone_edges {K C : SSet.{v}} [C.Quasicategory]
    (pBar : simplicialLeftCone K ⟶ C)
    (hBase : ∀ e : K _⦋1⦌,
      IsIso (homMk (Edge.mk' ((simplicialLeftConeDiagram.app K ≫ pBar).app (op ⦋1⦌) e))))
    (hLeg : ∀ k : K _⦋0⦌, IsIso (homMk (leftConeLegEdge pBar k)))
    (e : (simplicialLeftCone K) _⦋1⦌) :
    IsIso (homMk (Edge.mk' (pBar.app (op ⦋1⦌) e))) := by
  rcases simplicialJoin_edge_mem_range_cases e with ⟨e_left, rfl⟩ | ⟨e_right, rfl⟩ | ⟨x0, y0, w, rfl⟩
  · have hEq : (simplicialJoinInl (Δ[0] : SSet.{v}) K).app (op ⦋1⦌) e_left =
        (simplicialLeftCone K).σ (0 : Fin 1) (simplicialLeftConeVertex K) := by
      have he0 : e_left = (Δ[0] : SSet.{v}).σ (0 : Fin 1) (SSet.yonedaEquiv (𝟙 Δ[0])) := by
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        have h1 := ((SSet.stdSimplex.objEquiv e_left).toOrderHom i).isLt
        have h2 := ((SSet.stdSimplex.objEquiv ((Δ[0] : SSet.{v}).σ (0 : Fin 1)
          (SSet.yonedaEquiv (𝟙 Δ[0])))).toOrderHom i).isLt
        change _ < 1 at h1 h2; omega
      rw [he0]
      exact NatTrans.naturality_apply (simplicialJoinInl (Δ[0] : SSet.{v}) K)
        (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv (𝟙 Δ[0]))
    have hDeg : pBar.app (op ⦋1⦌) ((simplicialJoinInl (Δ[0] : SSet.{v}) K).app (op ⦋1⦌) e_left) =
        (Edge.id (pBar.app (op ⦋0⦌) (simplicialLeftConeVertex K))).edge := by
      rw [hEq]
      exact NatTrans.naturality_apply pBar (SimplexCategory.σ (0 : Fin 1)).op
        (simplicialLeftConeVertex K)
    refine isIso_homMk_of_edge_eq' (Edge.id _) (Edge.mk' _) hDeg.symm ?_
    rw [HomotopyCategory.homMk_id]; exact IsIso.id _
  · exact hBase e_right
  · have hx0 : (SSet.const x0 : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 Δ[0] := by ext
    have hy0 : (SSet.const y0 : (Δ[0] : SSet.{v}) ⟶ K) = SSet.yonedaEquiv.symm y0 := by
      rw [SSet.yonedaEquiv_symm_zero]
    let w' : (Δ[1] : SSet.{v}) _⦋1⦌ := (simplicialJoinStdIso 0 0).hom.app (op ⦋1⦌) w
    have hw : w = (simplicialJoinStdIso 0 0).inv.app (op ⦋1⦌) w' := by
      dsimp only [w']
      exact (ConcreteCategory.congr_hom (congr_app (simplicialJoinStdIso 0 0).hom_inv_id (op ⦋1⦌)) w).symm
    let g : (Δ[1] : SSet.{v}) ⟶ C :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((SSet.const x0 : (Δ[0] : SSet.{v}) ⟶ Δ[0]) ×ₘ
          (SSet.const y0 : (Δ[0] : SSet.{v}) ⟶ K)) ≫ pBar
    have hgApp : pBar.app (op ⦋1⦌)
        ((simplicialJoinBifunctor.map ((SSet.const x0 : (Δ[0] : SSet.{v}) ⟶ Δ[0]) ×ₘ
          (SSet.const y0 : (Δ[0] : SSet.{v}) ⟶ K))).app (op ⦋1⦌) w) = g.app (op ⦋1⦌) w' := by
      rw [hw]; rfl
    refine isIso_homMk_of_edge_eq' (Edge.mk' (g.app (op ⦋1⦌) w')) _ hgApp.symm ?_
    refine isIso_homMk_delta1_map_of_isIso_id g w' ?_
    have hgEq : g = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm y0) ≫ pBar := by
      dsimp only [g]; rw [hx0, hy0]
    exact isIso_homMk_of_edge_eq' (leftConeLegEdge pBar y0) (Edge.mk' (SSet.yonedaEquiv g))
      (congrArg SSet.yonedaEquiv hgEq.symm) (hLeg y0)

/-- Every 1-simplex of `nerve NatTower.{v}` maps to an isomorphism in `C` as soon as every
successor step `natTowerStep n` maps to an isomorphism in `C`. -/
private theorem isIso_homMk_nerve_natTower_of_steps {C : SSet.{v}} [C.Quasicategory]
    (p : nerve NatTower.{v} ⟶ C)
    (hStep : ∀ n : ℕ, IsIso (homMk (Edge.mk' (p.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (natTowerStep.{v} n))))))
    (e : (nerve NatTower.{v}) _⦋1⦌) :
    IsIso (homMk (Edge.mk' (p.app (op ⦋1⦌) e))) := by
  let m : ℕ := (e.obj 0).unop.down
  let n : ℕ := (e.obj 1).unop.down
  have hnm : n ≤ m := ULift.up_le.1 (leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).unop)
  have heEq : e = ComposableArrows.mk₁ ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 hnm)).op) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  rw [heEq]
  suffices ∀ (k : ℕ), IsIso (homMk (Edge.mk' (p.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_add_right n k))).op))))) by
    have hAux : ∀ (m' : ℕ) (hm' : n + (m - n) = m') (hle : n ≤ m'),
        IsIso (homMk (Edge.mk' (p.app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 hle)).op))))) := by
      intro m' hm' hle; subst hm'; exact this (m - n)
    exact hAux m (Nat.add_sub_cancel' hnm) hnm
  intro k
  induction k with
  | zero =>
    have hId : ComposableArrows.mk₁ ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_add_right n 0))).op) =
        (nerve NatTower.{v}).σ (0 : Fin 1) (nerveEquiv.symm (towerStage n)) :=
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    have hDeg : p.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_add_right n 0))).op)) =
        (Edge.id (p.app (op ⦋0⦌) (nerveEquiv.symm (towerStage n)))).edge := by
      rw [hId]
      exact NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op _
    refine isIso_homMk_of_edge_eq' (Edge.id _) (Edge.mk' _) hDeg.symm ?_
    rw [HomotopyCategory.homMk_id]; exact IsIso.id _
  | succ k ih =>
    let f1 : towerStage.{v} (n + k + 1) ⟶ towerStage.{v} (n + k) := natTowerStep (n + k)
    let f2 : towerStage.{v} (n + k) ⟶ towerStage.{v} n :=
      (homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_add_right n k))).op
    obtain ⟨cs⟩ := (nerve.nonempty_compStruct_iff f1 f2 (f1 ≫ f2)).2 rfl
    have hComp := HomotopyCategory.homMk_comp_homMk (cs.map p)
    have h1 : IsIso (homMk ((nerve.edgeMk f1).map p)) :=
      isIso_homMk_of_edge_eq' (Edge.mk' (p.app (op ⦋1⦌) (ComposableArrows.mk₁ f1))) _ rfl (hStep (n + k))
    have h2 : IsIso (homMk ((nerve.edgeMk f2).map p)) :=
      isIso_homMk_of_edge_eq' (Edge.mk' (p.app (op ⦋1⦌) (ComposableArrows.mk₁ f2))) _ rfl ih
    have h12 : IsIso (homMk ((nerve.edgeMk (f1 ≫ f2)).map p)) :=
      isIso_of_eq hComp.symm inferInstance
    have hEqEdge : ((nerve.edgeMk (f1 ≫ f2)).map p).edge =
        p.app (op ⦋1⦌) (ComposableArrows.mk₁ ((homOfLE (X := ULift.{v} ℕ)
          (ULift.up_le.2 (Nat.le_add_right n (k + 1)))).op)) :=
      congrArg (p.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
    exact isIso_homMk_of_edge_eq' _ _ hEqEdge h12

/-- `nerve NatTower.{v}` is weakly contractible (dual of `ULift ℕ` which has initial object `0`). -/
private theorem isWeaklyContractible_nerve_natTower :
    IsWeaklyContractible (nerve NatTower.{v}) := by
  have hInit : IsInitial (ULift.up 0 : ULift.{v} ℕ) :=
    IsInitial.ofUniqueHom (fun n ↦ homOfLE (ULift.up_le.2 (Nat.zero_le n.down)))
      (fun _ _ ↦ Subsingleton.elim _ _)
  exact (isWeaklyContractible_nerve_op_iff (ULift.{v} ℕ)).2
    (isWeaklyContractible_nerve_of_isInitial hInit)

private theorem isCofinal_op_nerveMap_op (F : ULift.{v} ℕ ⥤ ULift.{v} ℕ)
    (hF : IsCofinal (nerveMap F)) :
    IsCofinal (SSet.opFunctor.map (nerveMap F.op)) := by
  let eOp : SSet.opFunctor.obj (nerve (ULift.{v} ℕ)ᵒᵖ) ≅ nerve (ULift.{v} ℕ) :=
    SSet.opFunctor.mapIso (nerveOpIso (ULift.{v} ℕ)) ≪≫
      SSet.opFunctorCompOpFunctorIso.app (nerve (ULift.{v} ℕ))
  have hNat : SSet.opFunctor.map (nerveMap F.op) ≫ eOp.hom = eOp.hom ≫ nerveMap F := by
    dsimp only [eOp]
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp,
      nerveMap_op_comp_nerveOpIso_hom, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (SSet.opFunctorCompOpFunctorIso.hom.naturality (nerveMap F))
  have hIso : SSet.opFunctor.map (nerveMap F.op) = eOp.hom ≫ nerveMap F ≫ eOp.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact hNat
  rw [hIso]
  exact (isCofinal_of_isIso _).comp (hF.comp (isCofinal_of_isIso _))

private theorem stdSimplex_opIso_inv_yonedaEquiv {n : ℕ} :
    opObjEquiv (SSet.yonedaEquiv (SSet.stdSimplex.opIso.{v} ⦋n⦌).inv) =
      SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{v})) := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  change i.rev.rev = i
  exact Fin.rev_rev _

private theorem natTowerStep_comp_nerveOpIso (m : ℕ) :
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep.{v} m) :
        (nerve NatTower.{v}) _⦋1⦌) ≫
      (nerveOpIso (ULift.{v} ℕ)).hom =
    (stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      opFunctor.map (SSet.yonedaEquiv.symm (natSuccEdge.{v} m)) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change opObjEquiv (((nerveOpIso (ULift.{v} ℕ)).hom.app (op ⦋1⦌))
      (ComposableArrows.mk₁ (natTowerStep.{v} m))) =
    (SSet.yonedaEquiv.symm (natSuccEdge.{v} m)).app (op ⦋1⦌)
      (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{v} ⦋1⦌).inv))
  rw [stdSimplex_opIso_inv_yonedaEquiv, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem opEdge_comp_opFunctorCompOpFunctorIso {U : SSet.{v}} {a b : U _⦋0⦌}
    (e : Edge a b) :
    (stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      opFunctor.map (SSet.yonedaEquiv.symm (opEdge e).edge) ≫
      opFunctorCompOpFunctorIso.hom.app U =
    SSet.yonedaEquiv.symm e.edge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change opObjEquiv ((SSet.yonedaEquiv.symm (opEdge e).edge).app (op ⦋1⦌)
      (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{v} ⦋1⦌).inv))) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)
  rw [stdSimplex_opIso_inv_yonedaEquiv, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply opObjEquiv e.edge

private theorem simplicialJoinStdIso_id_δ1 :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
  have h := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg (_ ≫ ·) (congrArg SSet.stdSimplex.map ?_))
  ext i; fin_cases i <;> rfl

private theorem simplicialJoinStdIso_id_δ0 :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
  have h := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg (_ ≫ ·) (congrArg SSet.stdSimplex.map ?_))
  ext i; fin_cases i <;> rfl

private theorem leftConeLegEdge_comp_shift {K L C D : SSet.{v}}
    (φ : K ⟶ L) (c : simplicialLeftCone L ⟶ C) (P : C ⟶ D) (v : K _⦋0⦌) :
    ((leftConeLegEdge c (φ.app (op ⦋0⦌) v)).map P).edge =
      (leftConeLegEdge (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ φ) ≫ c ≫ P) v).edge := by
  have hVtx : SSet.yonedaEquiv.symm v ≫ φ = SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hMap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm v) ≫
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ φ) =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v)) := by
    rw [← Functor.map_comp]
    congr 1
    apply Prod.ext
    · exact Category.id_comp _
    · exact hVtx
  change (P.app (op ⦋1⦌)) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v)) ≫ c)) =
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm v) ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ φ) ≫ c ≫ P)
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm v)), hMap]

private theorem isLimitDiagram_of_isLimitCone_shared {K C : SSet.{v}} [C.Quasicategory]
    (pBase : K ⟶ C) (cShift : simplicialLeftCone K ⟶ C)
    (hExt : simplicialLeftConeDiagram.app K ≫ cShift = pBase)
    (hLimCone : LeanFormalizations.Quasicategories.IsLimitCone pBase
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv pBase ⦋0⦌).symm
        ⟨cShift, hExt⟩)) :
    IsLimitDiagram cShift := by
  have hLimInf : IsInfinityLimit pBase
      ((simplicialOvercategoryVertexEquiv pBase).symm ⟨cShift, hExt⟩) := by
    rw [isInfinityLimit_iff_isLimitCone]
    have hEqSh : (simplicialOvercategoryIsoShared pBase).hom.app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv pBase).symm ⟨cShift, hExt⟩) =
        (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv pBase ⦋0⦌).symm
          ⟨cShift, hExt⟩ := by
      apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv pBase ⦋0⦌).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change ((simplicialOvercategoryIsoShared pBase).hom.app (op ⦋0⦌) _).right = cShift
      rw [sharedOvercategoryVertex_right, Equiv.apply_symm_apply]
    rwa [hEqSh]
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply] at hLimInf
  exact hLimInf

set_option maxHeartbeats 400000 in
/-- A cone `cD : (N NatTower)◁ ⟶ limit E` in a categorical-fibration tower is a limit diagram
whenever at every stage `m`, both its `m`-th leg and its `m`-th step become equivalences in `E m`. -/
private theorem isLimitDiagram_towerCone_of_stage_isos (E : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (E.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (E.map (natTowerStep n)))
    (cD : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ limit E)
    (hLeg : ∀ m : ℕ,
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk ((leftConeLegEdge cD (nerveEquiv.symm (towerStage m))).map
        (limit.π E (towerStage m)))))
    (hStep : ∀ m : ℕ,
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk ((natTowerStepEdge cD m).map (limit.π E (towerStage m))))) :
    IsLimitDiagram cD := by
  let P (m : ℕ) : limit E ⟶ E.obj (towerStage m) := limit.π E (towerStage m)
  let : (limit E).Quasicategory :=
    quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  refine isLimitDiagram_of_forall_isLimitDiagram_tower E hQ hFib (limit.isLimit E) cD fun k ↦ ?_
  let : (E.obj (towerStage k)).Quasicategory := hQ k
  let shiftFun : ULift.{u + 1} ℕ ⥤ ULift.{u + 1} ℕ :=
    uliftMonotoneFunctor.{u + 1} (f := fun r ↦ k + r) (fun _ _ h ↦ Nat.add_le_add_left h k)
  have hShiftCof : IsCofinal (nerveMap shiftFun) :=
    isCofinal_nerveMap_of_isDirected (f := fun r : ULift.{u + 1} ℕ ↦ ULift.up (k + r.down))
      (fun _ _ h ↦ ULift.up_le.2 (Nat.add_le_add_left (ULift.up_le.1 h) k))
      fun b ↦ ⟨b, ULift.up_le.2 (Nat.le_add_left b.down k)⟩
  let shiftOp : nerve NatTower.{u + 1} ⟶ nerve NatTower.{u + 1} := nerveMap shiftFun.op
  have hShiftOpCof : IsCofinal (opFunctor.map shiftOp) :=
    isCofinal_op_nerveMap_op shiftFun hShiftCof
  refine (isLimitDiagram_restrict_iff_of_op_cofinal hShiftOpCof (cD ≫ P k)).2 ?_
  let cShift : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ E.obj (towerStage k) :=
    simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ shiftOp) ≫ cD ≫ P k
  have hShiftStep (r : ℕ) : IsIso (homMk (Edge.mk' ((simplicialLeftConeDiagram.app
      (nerve NatTower.{u + 1}) ≫ cShift).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (natTowerStep.{u + 1} r))))) := by
    let : (E.obj (towerStage (k + r))).Quasicategory := hQ (k + r)
    let τ : towerStage.{u + 1} (k + r) ⟶ towerStage.{u + 1} k :=
      (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (Nat.le_add_right k r))).op
    have h1 : IsIso (homMk (((natTowerStepEdge cD (k + r)).map (P (k + r))).map (E.map τ))) := by
      have := hStep (k + r)
      rw [← mapHomotopyCategory_map_homMk]
      exact (mapHomotopyCategory (E.map τ)).map_isIso _
    have hEq : (((natTowerStepEdge cD (k + r)).map (P (k + r))).map (E.map τ)).edge =
        (simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cShift).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (natTowerStep.{u + 1} r)) := by
      have hW := limit.w E τ
      change ((P (k + r) ≫ E.map τ).app (op ⦋1⦌)) (natTowerStepEdge cD (k + r)).edge = _
      rw [hW]
      dsimp only [cShift]
      have hInr : simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ shiftOp) =
          shiftOp ≫ simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) :=
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) shiftOp
      rw [← Category.assoc, hInr, Category.assoc]
      have hShiftEdge : shiftOp.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (natTowerStep.{u + 1} r) : (nerve NatTower.{u + 1}) _⦋1⦌) =
          (ComposableArrows.mk₁ (natTowerStep.{u + 1} (k + r)) : (nerve NatTower.{u + 1}) _⦋1⦌) :=
        ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      change ((simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cD ≫ P k).app (op ⦋1⦌))
          (ComposableArrows.mk₁ (natTowerStep.{u + 1} (k + r)) : (nerve NatTower.{u + 1}) _⦋1⦌) =
        ((simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cD ≫ P k).app (op ⦋1⦌))
          (shiftOp.app (op ⦋1⦌)
            (ComposableArrows.mk₁ (natTowerStep.{u + 1} r) : (nerve NatTower.{u + 1}) _⦋1⦌))
      rw [hShiftEdge]
    exact isIso_homMk_of_edge_eq' _ _ hEq h1
  have hShiftBase (e : (nerve NatTower.{u + 1}) _⦋1⦌) :
      IsIso (homMk (Edge.mk' ((simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫
        cShift).app (op ⦋1⦌) e))) :=
    isIso_homMk_nerve_natTower_of_steps (simplicialLeftConeDiagram.app _ ≫ cShift) hShiftStep e
  have hShiftLeg (v : (nerve NatTower.{u + 1}) _⦋0⦌) :
      IsIso (homMk (leftConeLegEdge cShift v)) := by
    let r : ℕ := (v.obj 0).unop.down
    have hv : v = nerveEquiv.symm (towerStage r) := ComposableArrows.ext₀ rfl
    rw [hv]
    let : (E.obj (towerStage (k + r))).Quasicategory := hQ (k + r)
    let τ : towerStage.{u + 1} (k + r) ⟶ towerStage.{u + 1} k :=
      (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (Nat.le_add_right k r))).op
    have h1 : IsIso (homMk (((leftConeLegEdge cD (nerveEquiv.symm (towerStage (k + r)))).map
        (P (k + r))).map (E.map τ))) := by
      have := hLeg (k + r)
      rw [← mapHomotopyCategory_map_homMk]
      exact (mapHomotopyCategory (E.map τ)).map_isIso _
    have hEq : (((leftConeLegEdge cD (nerveEquiv.symm (towerStage (k + r)))).map
        (P (k + r))).map (E.map τ)).edge =
        (leftConeLegEdge cShift (nerveEquiv.symm (towerStage r))).edge := by
      have hW := limit.w E τ
      change ((P (k + r) ≫ E.map τ).app (op ⦋1⦌))
        (leftConeLegEdge cD (nerveEquiv.symm (towerStage (k + r)))).edge = _
      rw [hW]
      have hShiftV : shiftOp.app (op ⦋0⦌)
          (nerveEquiv.symm (towerStage r) : (nerve NatTower.{u + 1}) _⦋0⦌) =
          (nerveEquiv.symm (towerStage (k + r)) : (nerve NatTower.{u + 1}) _⦋0⦌) :=
        ComposableArrows.ext₀ rfl
      have hLegShift := leftConeLegEdge_comp_shift shiftOp cD (P k)
        (nerveEquiv.symm (towerStage r) : (nerve NatTower.{u + 1}) _⦋0⦌)
      exact (congrArg (fun u ↦ ((leftConeLegEdge cD u).map (P k)).edge) hShiftV.symm).trans
        hLegShift
    exact isIso_homMk_of_edge_eq' _ _ hEq h1
  have hAllIso : ∀ e : (simplicialLeftCone (nerve NatTower.{u + 1})) _⦋1⦌,
      IsIso (homMk (Edge.mk' (cShift.app (op ⦋1⦌) e))) :=
    isIso_homMk_of_forall_isIso_leftCone_edges cShift hShiftBase hShiftLeg
  let pBase := simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cShift
  have hLimCone := (isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_nerve_natTower pBase hShiftBase cShift rfl).2 hAllIso
  exact isLimitDiagram_of_isLimitCone_shared pBase cShift rfl hLimCone

set_option maxHeartbeats 600000 in
/-- **Canonical limit cone `c_D : (N NatTower)◁ ⟶ limit (strictSheafTower A hA)`** for any object
`x` of `limit (strictSheafTower A hA)`: stage `m` is a stagewise right-adjoint object `y m` above
`F m ∈ Shv(ULift (A m))`, and both cone legs and tower steps become equivalences at stage `m`. -/
private theorem exists_towerLimitCone_of_vertex {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X} (hA : Monotone A)
    (hClosed : ∀ n, IsClosed (A n))
    (x : (limit (strictSheafTower A hA)) _⦋0⦌) :
    ∃ (F : ∀ m : ℕ, (sheavesOfSpace (ULift.{u + 1} (A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (cD : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ limit (strictSheafTower A hA)),
      IsLimitDiagram cD ∧
      cD.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})) = x ∧
      (∀ m : ℕ,
        (limit.π (strictSheafTower A hA) (towerStage m)).app (op ⦋0⦌)
          (cD.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m)))) =
          (strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) (F m)) ∧
      (∀ (m : ℕ) (a : (limit (strictSheafTower A hA)) _⦋0⦌),
        trivialKanFibrations (rightMappingSpaceMap (limit.π (strictSheafTower A hA) (towerStage m))
          a (cD.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m)))))) ∧
      (∀ m : ℕ, IsIso (homMk ((leftConeLegEdge cD (nerveEquiv.symm (towerStage m))).map
        (limit.π (strictSheafTower A hA) (towerStage m))))) ∧
      (∀ m : ℕ, IsIso (homMk ((natTowerStepEdge cD m).map
        (limit.π (strictSheafTower A hA) (towerStage m))))) := by
  let E := strictSheafTower A hA
  let D := limit E
  let P (m : ℕ) : D ⟶ E.obj (towerStage m) := limit.π E (towerStage m)
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory := (strictSheafStageRec A hA n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hA n
  let : D.Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  -- Step 1: For each `m`, choose `F m ∈ Shv(ULift (A m))` with `w_m(F m) ≅ P_m(x)`,
  -- and choose `y m ∈ D` from `exists_towerRightAdjointObj` with `P_m(y m) = w_m(F m)`.
  have hF_exists (m : ℕ) : ∃ F0 : (sheavesOfSpace (ULift.{u + 1} (A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      Nonempty (HomotopyCategory.mk ((P m).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk ((strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) F0)) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    have hEq := (SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (strictSheafStageRec A hA m).isEquiv)
    obtain ⟨F0, ⟨iso0⟩⟩ := hEq.2.mem_essImage (HomotopyCategory.mk ((P m).app (op ⦋0⦌) x))
    obtain ⟨F0, rfl⟩ : ∃ v, HomotopyCategory.mk v = F0 :=
      ⟨HomotopyCategory.objEquiv F0, HomotopyCategory.objEquiv.symm_apply_apply F0⟩
    exact ⟨F0, ⟨iso0.symm⟩⟩
  let F (m : ℕ) := (hF_exists m).choose
  let α (m : ℕ) := (hF_exists m).choose_spec.some
  have hy_exists (m : ℕ) := exists_towerRightAdjointObj hA hClosed m (F m)
  let y (m : ℕ) : D _⦋0⦌ := (hy_exists m).choose
  have hyProj (m : ℕ) : (P m).app (op ⦋0⦌) (y m) = (strictSheafStageRec A hA m).equiv.app (op ⦋0⦌) (F m) :=
    (hy_exists m).choose_spec.1
  have hyTriv (m : ℕ) (a : D _⦋0⦌) : trivialKanFibrations (rightMappingSpaceMap (P m) a (y m)) :=
    (hy_exists m).choose_spec.2 a
  -- Step 2: Lift `α m` to an edge `η m : Edge x (y m)` with `P_m(η m)` an iso!
  have hη_exists (m : ℕ) : ∃ e : Edge x (y m),
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk (e.map (P m))) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    let α' : HomotopyCategory.mk ((P m).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk ((P m).app (op ⦋0⦌) (y m)) :=
      α m ≪≫ eqToIso (congrArg HomotopyCategory.mk (hyProj m).symm)
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom α'.hom
    obtain ⟨e, he⟩ := exists_edge_lift_of_trivialKanFibrations_rightMappingSpaceMap (P m) (hyTriv m x) g
    refine ⟨e, ?_⟩
    have hgIso : IsIso (homMk g) := by rw [hg]; exact inferInstance
    exact isIso_homMk_of_edge_eq' g (e.map (P m)) he.symm hgIso
  let η (m : ℕ) : Edge x (y m) := (hη_exists m).choose
  have hηIso (m : ℕ) :
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk ((η m).map (P m))) := (hη_exists m).choose_spec
  -- Step 3: Lift `P_m(η_{m+1})⁻¹ ≫ P_m(η_m)` to an edge `s m : Edge (y (m + 1)) (y m)`!
  have hs_exists (m : ℕ) : ∃ s0 : Edge (y (m + 1)) (y m),
      (let : (E.obj (towerStage m)).Quasicategory := hQ m
       IsIso (homMk (s0.map (P m)))) ∧
      homMk (η (m + 1)) ≫ homMk s0 = homMk (η m) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    let : (E.obj (towerStage (m + 1))).Quasicategory := hQ (m + 1)
    have hη1_m_iso : IsIso (homMk ((η (m + 1)).map (P m))) := by
      have h1 : IsIso (homMk (((η (m + 1)).map (P (m + 1))).map (E.map (natTowerStep m)))) := by
        have := hηIso (m + 1)
        rw [← mapHomotopyCategory_map_homMk]
        exact (mapHomotopyCategory (E.map (natTowerStep m))).map_isIso _
      have hEq : (((η (m + 1)).map (P (m + 1))).map (E.map (natTowerStep m))).edge =
          ((η (m + 1)).map (P m)).edge := by
        change ((P (m + 1) ≫ E.map (natTowerStep m)).app (op ⦋1⦌)) (η (m + 1)).edge = _
        rw [limit.w E (natTowerStep m)]
        rfl
      exact isIso_homMk_of_edge_eq' _ _ hEq h1
    have := hηIso m
    let φm : HomotopyCategory.mk ((P m).app (op ⦋0⦌) (y (m + 1))) ⟶
        HomotopyCategory.mk ((P m).app (op ⦋0⦌) (y m)) :=
      (asIso (homMk ((η (m + 1)).map (P m)))).inv ≫ homMk ((η m).map (P m))
    have hφIso : IsIso φm := inferInstance
    obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φm
    obtain ⟨s0, hs0⟩ := exists_edge_lift_of_trivialKanFibrations_rightMappingSpaceMap (P m)
      (hyTriv m (y (m + 1))) g
    refine ⟨s0, ?_, ?_⟩
    · have hgIso : IsIso (homMk g) := by rw [hg]; exact hφIso
      exact isIso_homMk_of_edge_eq' g (s0.map (P m)) hs0.symm hgIso
    · apply (bijective_mapHomotopyCategory_of_trivialKanFibrations_rightMappingSpaceMap (P m)
        (hyTriv m x)).1
      dsimp only
      rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk,
        mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      have hs0Hom : homMk (s0.map (P m)) = φm :=
        (congrArg homMk (Edge.ext hs0)).trans hg
      rw [hs0Hom]
      change (asIso (homMk ((η (m + 1)).map (P m)))).hom ≫
        (asIso (homMk ((η (m + 1)).map (P m)))).inv ≫ homMk ((η m).map (P m)) = _
      rw [Iso.hom_inv_id_assoc]
  let s (m : ℕ) : Edge (y (m + 1)) (y m) := (hs_exists m).choose
  have hsIso (m : ℕ) :
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk ((s m).map (P m))) := (hs_exists m).choose_spec.1
  have hTri (m : ℕ) : homMk (η (m + 1)) ≫ homMk (s m) = homMk (η m) :=
    (hs_exists m).choose_spec.2
  -- Step 4: Build `cD : simplicialLeftCone (nerve NatTower) ⟶ D` via `simplicialUndercategory (const x)`!
  let U := simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D)
  let : U.Quasicategory := quasicategory_simplicialUndercategory _
  let : U.op.Quasicategory := quasicategory_op
  have hInl00 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]; congr 1; ext i; fin_cases i; rfl
  have hInl01 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    rw [simplicialJoinStdIso_inl]
    change SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
    rw [← SSet.stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
  let uVtx (m : ℕ) : U _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv (SSet.const x) Δ[0]).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (η m).edge, by
        rw [← Category.assoc, hInl00, (η m).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩)
  have huEdge (m : ℕ) : ∃ eU : Edge (uVtx (m + 1)) (uVtx m),
      (simplicialUndercategoryHomEquiv (SSet.const x) Δ[1] (SSet.yonedaEquiv.symm eU.edge)).val =
        (simplicialJoinStdIso 0 1).hom ≫
          SSet.yonedaEquiv.symm (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hTri m)).some.simplex := by
    let cs := (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hTri m)).some
    let f2 : (Δ[1] : SSet.{u + 1}) ⟶ U :=
      (simplicialUndercategoryHomEquiv (SSet.const x) Δ[1]).symm
        ⟨(simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm cs.simplex, by
          rw [← Category.assoc, hInl01, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
            cs.d₂, (η (m + 1)).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩
    have hSrc : U.δ (1 : Fin 2) (SSet.yonedaEquiv f2) = uVtx (m + 1) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      apply (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← Category.assoc]
      rw [simplicialJoinStdIso_id_δ1, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₂]
    have hTgt : U.δ (0 : Fin 2) (SSet.yonedaEquiv f2) = uVtx m := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      apply (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← Category.assoc]
      rw [simplicialJoinStdIso_id_δ0, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₁]
    refine ⟨Edge.mk (SSet.yonedaEquiv f2) hSrc hTgt, ?_⟩
    change ((simplicialUndercategoryHomEquiv (SSet.const x) Δ[1])
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f2))).val = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  let eU (m : ℕ) := (huEdge m).choose
  have heU_val (m : ℕ) := (huEdge m).choose_spec
  let eUop (m : ℕ) : Edge (opObjEquiv.symm (uVtx m)) (opObjEquiv.symm (uVtx (m + 1))) :=
    opEdge (eU m)
  obtain ⟨Φ, hΦ⟩ := exists_sequentialDiagram_of_edges (fun m ↦ opObjEquiv.symm (uVtx m)) eUop
  let Ψ : nerve NatTower.{u + 1} ⟶ U :=
    (nerveOpIso (ULift.{u + 1} ℕ)).hom ≫ opFunctor.map Φ ≫ opFunctorCompOpFunctorIso.hom.app U
  let cD_pair := simplicialUndercategoryHomEquiv (SSet.const x) (nerve NatTower.{u + 1}) Ψ
  let cD : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ D := cD_pair.val
  have hcD_apex : cD.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})) = x := by
    have h1 := congrArg SSet.yonedaEquiv cD_pair.property
    rw [SSet.yonedaEquiv_const] at h1
    exact h1
  -- Identify `SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep m)) ≫ Ψ = SSet.yonedaEquiv.symm (eU m).edge`!
  have hΨ_step (m : ℕ) :
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep.{u + 1} m) :
          (nerve NatTower.{u + 1}) _⦋1⦌) ≫ Ψ =
        SSet.yonedaEquiv.symm (eU m).edge := by
    have h1 : SSet.yonedaEquiv.symm (natSuccEdge.{u + 1} m) ≫ Φ =
        SSet.yonedaEquiv.symm (eUop m).edge := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hΦ m
    dsimp only [Ψ]
    rw [← Category.assoc, natTowerStep_comp_nerveOpIso, Category.assoc,
      ← opFunctor.map_comp_assoc, h1, opEdge_comp_opFunctorCompOpFunctorIso]
  -- Extract the exact 2-simplex, cone leg, and step edge of `cD`!
  have hcD_leg (m : ℕ) : (leftConeLegEdge cD (nerveEquiv.symm (towerStage m))).edge = (η m).edge := by
    let vtxM : (nerve NatTower.{u + 1}) _⦋0⦌ := nerveEquiv.symm (towerStage m)
    have hVtx : SSet.yonedaEquiv.symm vtxM ≫ Ψ = SSet.yonedaEquiv.symm (uVtx m) := by
      have h0 : stdSimplex.δ (0 : Fin 2) ≫
          SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep.{u + 1} m) :
            (nerve NatTower.{u + 1}) _⦋1⦌) =
          SSet.yonedaEquiv.symm vtxM := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      rw [← h0, Category.assoc, hΨ_step m, stdSimplex.δ_comp_yonedaEquiv_symm, (eU m).tgt_eq]
    have hNat := simplicialUndercategoryHomEquiv_naturality (SSet.const x)
      (SSet.yonedaEquiv.symm vtxM) Ψ
    rw [hVtx] at hNat
    have hValU : (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0]
        (SSet.yonedaEquiv.symm (uVtx m))).val =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (η m).edge := by
      dsimp only [uVtx]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hValU] at hNat
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm vtxM) ≫
          cD_pair.val) = (η m).edge
    rw [← hNat, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hcD_stage (m : ℕ) :
      cD.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m))) = y m := by
    have h1 := (leftConeLegEdge cD (nerveEquiv.symm (towerStage m))).tgt_eq
    rw [hcD_leg m, (η m).tgt_eq] at h1
    exact h1.symm
  have hcD_step (m : ℕ) : (natTowerStepEdge cD m).edge = (s m).edge := by
    let stepM : (nerve NatTower.{u + 1}) _⦋1⦌ := ComposableArrows.mk₁ (natTowerStep.{u + 1} m)
    have hNat := simplicialUndercategoryHomEquiv_naturality (SSet.const x)
      (SSet.yonedaEquiv.symm stepM) Ψ
    rw [hΨ_step m, heU_val m] at hNat
    have hInr01 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
        stdSimplex.δ (0 : Fin 3) := by
      rw [simplicialJoinStdIso_inr]; congr 1; ext i; fin_cases i <;> rfl
    have hMap : SSet.yonedaEquiv.symm stepM ≫
        simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cD_pair.val =
        SSet.yonedaEquiv.symm (s m).edge := by
      have hInr : SSet.yonedaEquiv.symm stepM ≫
          simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] ≫
            simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm stepM) :=
        (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 Δ[0]) _).symm
      rw [← Category.assoc, hInr, Category.assoc, ← hNat, ← Category.assoc, hInr01,
        stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm
        (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hTri m)).some.d₀
    change (simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cD_pair.val).app (op ⦋1⦌)
      stepM = (s m).edge
    have h2 := congrArg SSet.yonedaEquiv hMap
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  -- Step 5: Prove `IsLimitDiagram cD` via the opaque helper `isLimitDiagram_towerCone_of_stage_isos`!
  have hcD_leg_iso (m : ℕ) :
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk ((leftConeLegEdge cD (nerveEquiv.symm (towerStage m))).map (P m))) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    exact isIso_homMk_of_edge_eq' ((η m).map (P m)) _ (congrArg ((P m).app (op ⦋1⦌)) (hcD_leg m).symm)
      (hηIso m)
  have hcD_step_iso (m : ℕ) :
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso (homMk ((natTowerStepEdge cD m).map (P m))) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    exact isIso_homMk_of_edge_eq' ((s m).map (P m)) _ (congrArg ((P m).app (op ⦋1⦌)) (hcD_step m).symm)
      (hsIso m)
  have hcD_lim : IsLimitDiagram cD :=
    isLimitDiagram_towerCone_of_stage_isos E hQ hFib cD hcD_leg_iso hcD_step_iso
  refine ⟨F, cD, hcD_lim, hcD_apex, fun m ↦ ?_, fun m a ↦ ?_, hcD_leg_iso, hcD_step_iso⟩
  · rw [hcD_stage m]; exact hyProj m
  · rw [hcD_stage m]; exact hyTriv m a

end TowerLimitCone

/-! ### Section 4b.3: Unconditional counit equivalence and `∞`-connective unit -/

section UnconditionalCounitAndUnit

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

set_option maxHeartbeats 600000 in
/-- **Unconditional counit equivalence for strict closed-exhaustion tower comparisons.**
For any weak closed exhaustion `A` of a paracompact Hausdorff space `X` (`IsSequentialDirectLimit A`,
`∀ n, IsClosed (A n)`) and any adjunction `L ⊣ R` between `Shv(ULift X)` and
`D = limit (strictSheafTower A hSeq.mono)` whose composite `L ≫ P_m` is homotopic to
`j_m^* ≫ w_m` at every stage `m`, the counit `ε : L ∘ R ⟹ 𝟙 D` is an equivalence at every
object `x ∈ D`. -/
private theorem isIso_counit_of_strictTowerComparison {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (L : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      limit (strictSheafTower A hSeq.mono))
    (R : limit (strictSheafTower A hSeq.mono) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (hLR : IsQuasicategoryLeftAdjoint L R)
    (hComp : ∀ m : ℕ, AreHomotopic
      (L ≫ limit.π (strictSheafTower A hSeq.mono) (towerStage m))
      (sheafPullback (stageIncl A m) ≫ (strictSheafStageRec A hSeq.mono m).equiv))
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (x : (limit (strictSheafTower A hSeq.mono)) _⦋0⦌) :
    IsIso (adj.counit.app (HomotopyCategory.mk x)) := by
  let E := strictSheafTower A hSeq.mono
  let D := limit E
  let P (m : ℕ) : D ⟶ E.obj (towerStage m) := limit.π E (towerStage m)
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hSeq.mono n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hSeq.mono n
  let : D.Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  -- Step 1: Extract the canonical limit cone `cD` over `x` in `D` with stage objects `y m`.
  obtain ⟨F, cD, hcD_lim, hcD_apex, hcD_proj, hcD_triv, hcD_leg_iso, hcD_step_iso⟩ :=
    exists_towerLimitCone_of_vertex hSeq.mono hClosed x
  let y (m : ℕ) : D _⦋0⦌ :=
    cD.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m)))
  -- Step 2: For each `m`, extract homotopy-category equivalence for `w_m` and natural iso
  -- `α m : mapHomotopyCategory L ⋙ mapHomotopyCategory (P m) ≅
  --        mapHomotopyCategory (j_m^*) ⋙ mapHomotopyCategory (w_m)`.
  let w (m : ℕ) := (strictSheafStageRec A hSeq.mono m).equiv
  have hwEquiv (m : ℕ) :
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      (mapHomotopyCategory (w m)).IsEquivalence := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    exact SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (strictSheafStageRec A hSeq.mono m).isEquiv)
  have hα_exists (m : ℕ) :
      Nonempty (mapHomotopyCategory L ⋙ mapHomotopyCategory (P m) ≅
        mapHomotopyCategory (sheafPullback (stageIncl A m)) ⋙ mapHomotopyCategory (w m)) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    obtain ⟨θ⟩ := AreHomotopic.nonempty_mapHomotopyCategory_iso (hComp m)
    exact ⟨eqToIso (mapHomotopyCategory_comp_eq L (P m)).symm ≪≫ θ ≪≫
      eqToIso (mapHomotopyCategory_comp_eq (sheafPullback (stageIncl A m)) (w m))⟩
  let α (m : ℕ) := (hα_exists m).some
  -- Step 3: 1-category Yoneda on `Ho(Shv(ULift X))` identifies `R(y m) ≅ (j_m)_*(F m)` and yields
  -- both `hStageUnitIso m` and `IsIso ((mapHomotopyCategory (P m)).map (adj.counit.app (y m)))`!
  have hStageData (m : ℕ) :
      IsIso (homMk (sheafPullbackUnitEdge (stageIncl A m) (R.app (op ⦋0⦌) (y m)))) ∧
      (let : (E.obj (towerStage m)).Quasicategory := hQ m
       IsIso ((mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m))))) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    let : (mapHomotopyCategory (w m)).IsEquivalence := hwEquiv m
    let adj_m := (sheafPullback_isLeftAdjoint (stageIncl A m)).nonempty_adjunction.some
    let eObj : (mapHomotopyCategory (P m)).obj (HomotopyCategory.mk (y m)) ≅
        (mapHomotopyCategory (w m)).obj (HomotopyCategory.mk (F m)) :=
      eqToIso (congrArg HomotopyCategory.mk (hcD_proj m))
    have hAppInv (b) : ((α m).app b).inv = (α m).inv.app b := rfl
    -- Build the natural equivalence of Hom-sets `Ho(a, R(y m)) ≃ Ho(a, (j_m)_*(F m))`!
    let homEquivStage (a : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
        (a ⟶ (mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≃
        (a ⟶ (mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).obj
          (HomotopyCategory.mk (F m))) := by
      -- Map `f : a ⟶ R(y m)` -> `adj.homEquiv.symm f : L a ⟶ y m`
      -- -> `P_m (adj.homEquiv.symm f) : P_m (L a) ⟶ P_m (y m)`
      -- -> `(α m).hom.app a ≫ P_m(...) ≫ eObj.hom : w_m(j_m^* a) ⟶ w_m(F m)`
      -- -> `(mapHomotopyCategory (w m)).preimage (...) : j_m^* a ⟶ F m`
      -- -> `adj_m.homEquiv (...) : a ⟶ (j_m)_*(F m)`!
      let a0 : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
        HomotopyCategory.objEquiv a
      have ha0 : HomotopyCategory.mk a0 = a := HomotopyCategory.objEquiv.symm_apply_apply a
      let eP : ((mapHomotopyCategory L).obj a ⟶ HomotopyCategory.mk (y m)) ≃
          ((mapHomotopyCategory (P m)).obj ((mapHomotopyCategory L).obj a) ⟶
            (mapHomotopyCategory (P m)).obj (HomotopyCategory.mk (y m))) :=
        Equiv.ofBijective (mapHomotopyCategory (P m)).map (by
          rw [← ha0]
          exact bijective_mapHomotopyCategory_of_trivialKanFibrations_rightMappingSpaceMap (P m)
            (hcD_triv m (L.app (op ⦋0⦌) a0)))
      let eMid : ((mapHomotopyCategory (P m)).obj ((mapHomotopyCategory L).obj a) ⟶
            (mapHomotopyCategory (P m)).obj (HomotopyCategory.mk (y m))) ≃
          ((mapHomotopyCategory (w m)).obj
              ((mapHomotopyCategory (sheafPullback (stageIncl A m))).obj a) ⟶
            (mapHomotopyCategory (w m)).obj (HomotopyCategory.mk (F m))) :=
        Iso.homCongr ((α m).app a) eObj
      let eW : ((mapHomotopyCategory (w m)).obj
              ((mapHomotopyCategory (sheafPullback (stageIncl A m))).obj a) ⟶
            (mapHomotopyCategory (w m)).obj (HomotopyCategory.mk (F m))) ≃
          ((mapHomotopyCategory (sheafPullback (stageIncl A m))).obj a ⟶
            HomotopyCategory.mk (F m)) :=
        (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.symm
      exact (adj.homEquiv a (HomotopyCategory.mk (y m))).symm.trans
        (eP.trans (eMid.trans (eW.trans (adj_m.homEquiv a (HomotopyCategory.mk (F m))))))
    have hNatStage {a b : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory}
        (g : a ⟶ b) (f : b ⟶ (mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) :
        homEquivStage a (g ≫ f) = g ≫ homEquivStage b f := by
      dsimp only [homEquivStage, Equiv.trans_apply, Equiv.ofBijective_apply]
      simp only [Iso.homCongr_apply, hAppInv]
      rw [adj.homEquiv_naturality_left_symm, CategoryTheory.Functor.map_comp]
      have hNatαInv : (α m).inv.app a ≫
          (mapHomotopyCategory (P m)).map ((mapHomotopyCategory L).map g) =
          (mapHomotopyCategory (w m)).map ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map g) ≫
            (α m).inv.app b := ((α m).inv.naturality g).symm
      rw [← Category.assoc ((α m).inv.app a), ← Category.assoc ((α m).inv.app a), hNatαInv,
        Category.assoc, Category.assoc]
      have hPre : (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.symm
          ((mapHomotopyCategory (w m)).map ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map g) ≫
            ((α m).inv.app b ≫ (mapHomotopyCategory (P m)).map ((adj.homEquiv b (HomotopyCategory.mk (y m))).symm f) ≫ eObj.hom)) =
          (mapHomotopyCategory (sheafPullback (stageIncl A m))).map g ≫
            (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.symm
              ((α m).inv.app b ≫ (mapHomotopyCategory (P m)).map ((adj.homEquiv b (HomotopyCategory.mk (y m))).symm f) ≫ eObj.hom) := by
        apply (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.injective
        rw [Equiv.apply_symm_apply]
        change _ = (mapHomotopyCategory (w m)).map _
        rw [CategoryTheory.Functor.map_comp]
        congr 1
        exact (Equiv.apply_symm_apply
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv _).symm
      change adj_m.homEquiv a (HomotopyCategory.mk (F m))
        ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.symm
          ((mapHomotopyCategory (w m)).map ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map g) ≫
            ((α m).inv.app b ≫ (mapHomotopyCategory (P m)).map ((adj.homEquiv b (HomotopyCategory.mk (y m))).symm f) ≫ eObj.hom))) = _
      rw [hPre, adj_m.homEquiv_naturality_left]
    -- Construct the Yoneda isomorphism `θ : R(y m) ≅ (j_m)_*(F m)`!
    let ηYon : yoneda.obj ((mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≅
        yoneda.obj ((mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).obj
          (HomotopyCategory.mk (F m))) :=
      NatIso.ofComponents (fun a ↦ (homEquivStage a.unop).toIso) (fun {b a} g ↦ by
        ext f; exact hNatStage g.unop f)
    let θ : (mapHomotopyCategory R).obj (HomotopyCategory.mk (y m)) ≅
        (mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).obj
          (HomotopyCategory.mk (F m)) :=
      Yoneda.fullyFaithful.preimageIso ηYon
    have hθ_hom : θ.hom = homEquivStage _ (𝟙 _) := rfl
    -- Consequence (i): `sheafPullbackUnitEdge (stageIncl A m) (R(y m))` is an iso!
    have hUnitIso : IsIso (homMk (sheafPullbackUnitEdge (stageIncl A m) (R.app (op ⦋0⦌) (y m)))) := by
      have hCounitFm : IsIso (adj_m.counit.app (HomotopyCategory.mk (F m))) :=
        isIso_homMk_counit_sheafPullback_closed (hClosed m) (F m)
      have hUnitFm : IsIso (adj_m.unit.app
          ((mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).obj
            (HomotopyCategory.mk (F m)))) := by
        have hTri := adj_m.right_triangle_components (HomotopyCategory.mk (F m))
        have hMapCounit : IsIso ((mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).map
            (adj_m.counit.app (HomotopyCategory.mk (F m)))) :=
          (mapHomotopyCategory _).map_isIso _
        have hCompTri : IsIso (adj_m.unit.app
            ((mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).obj
              (HomotopyCategory.mk (F m))) ≫
            (mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).map
              (adj_m.counit.app (HomotopyCategory.mk (F m)))) := by
          rw [hTri]; exact IsIso.id _
        exact IsIso.of_isIso_comp_right (adj_m.unit.app _)
          ((mapHomotopyCategory _).map (adj_m.counit.app (HomotopyCategory.mk (F m))))
      have hNatU := adj_m.unit.naturality θ.hom
      have hCompIso : IsIso (adj_m.unit.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≫
          (mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).map
            ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map θ.hom)) := by
        rw [show (mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).map
            ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map θ.hom) =
            (mapHomotopyCategory (sheafPullback (stageIncl A m)) ⋙
              mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).map θ.hom from rfl,
          ← hNatU]
        exact inferInstance
      have hRhsIso : IsIso ((mapHomotopyCategory (sheafDirectImage (stageIncl A m) spaces.{u})).map
          ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map θ.hom)) :=
        (mapHomotopyCategory _).map_isIso _
      have hAdjUnit : IsIso (adj_m.unit.app (HomotopyCategory.mk (R.app (op ⦋0⦌) (y m)))) :=
        @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hRhsIso hCompIso
      rwa [homMk_sheafPullbackUnitEdge]
    -- Consequence (ii): `P_m(adj.counit.app (y m))` is an iso!
    have hCounitPm : IsIso ((mapHomotopyCategory (P m)).map
        (adj.counit.app (HomotopyCategory.mk (y m)))) := by
      have hCounitFm : IsIso (adj_m.counit.app (HomotopyCategory.mk (F m))) :=
        isIso_homMk_counit_sheafPullback_closed (hClosed m) (F m)
      have hMateIso : IsIso ((adj_m.homEquiv _ _).symm θ.hom) := by
        rw [CategoryTheory.Adjunction.homEquiv_counit]
        exact inferInstance
      have hEq1 : (adj_m.homEquiv _ _).symm θ.hom =
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.symm
            ((α m).inv.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≫
              (mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m))) ≫
              eObj.hom) := by
        rw [hθ_hom]
        dsimp only [homEquivStage, Equiv.trans_apply, Equiv.ofBijective_apply]
        simp only [Iso.homCongr_apply, hAppInv, Equiv.symm_apply_apply]
        congr 3
        rw [CategoryTheory.Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
      have hMapEq := congrArg (mapHomotopyCategory (w m)).map hEq1
      have hAppSymm : (mapHomotopyCategory (w m)).map
          ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv.symm
            ((α m).inv.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≫
              (mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m))) ≫
              eObj.hom)) =
          (α m).inv.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≫
            (mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m))) ≫
            eObj.hom :=
        Equiv.apply_symm_apply
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (w m))).homEquiv _
      rw [hAppSymm] at hMapEq
      have hCompIso : IsIso ((α m).inv.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk (y m))) ≫
          (mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m))) ≫
          eObj.hom) := by
        rw [← hMapEq]; exact (mapHomotopyCategory (w m)).map_isIso _
      have hMidIso : IsIso ((mapHomotopyCategory (P m)).map
          (adj.counit.app (HomotopyCategory.mk (y m))) ≫ eObj.hom) :=
        IsIso.of_isIso_comp_left ((α m).inv.app _) _
      exact IsIso.of_isIso_comp_right _ eObj.hom
    exact ⟨hUnitIso, hCounitPm⟩
  -- Step 4: Form the cone `q := cD ≫ R` in `Shv(ULift X)` and verify all `ClosedTowerCounitDatum` fields!
  let q : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) := cD ≫ R
  have hqLimit : IsLimitDiagram q := hLR.isLimitDiagram_comp cD hcD_lim
  have hqStage (m : ℕ) : qStage q m = R.app (op ⦋0⦌) (y m) := rfl
  have hStageUnitIso (m : ℕ) :
      IsIso (homMk (sheafPullbackUnitEdge (stageIncl A m) (qStage q m))) :=
    (hStageData m).1
  have hStepPullbackIso (m : ℕ) :
      IsIso (homMk ((qStepEdge q m).map (sheafPullback (stageIncl A m)))) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    let : (E.obj (towerStage (m + 1))).Quasicategory := hQ (m + 1)
    let : (mapHomotopyCategory (w m)).IsEquivalence := hwEquiv m
    let sEdge := natTowerStepEdge cD m
    have hNatCounit := congrArg (mapHomotopyCategory (P m)).map (adj.counit.naturality (homMk sEdge))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hNatCounit
    have hPm1 : IsIso ((mapHomotopyCategory (P m)).map
        (adj.counit.app (HomotopyCategory.mk (y (m + 1))))) := by
      obtain ⟨e1, he1⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
        (adj.counit.app (HomotopyCategory.mk (y (m + 1))))
      rw [← he1, mapHomotopyCategory_map_homMk]
      have hC1 : IsIso (homMk ((e1.map (P (m + 1))).map (E.map (natTowerStep m)))) := by
        have h0 : IsIso (homMk (e1.map (P (m + 1)))) := by
          rw [← mapHomotopyCategory_map_homMk, he1]; exact (hStageData (m + 1)).2
        rw [← mapHomotopyCategory_map_homMk]
        exact (mapHomotopyCategory (E.map (natTowerStep m))).map_isIso _
      have hEq : ((e1.map (P (m + 1))).map (E.map (natTowerStep m))).edge = (e1.map (P m)).edge := by
        change ((P (m + 1) ≫ E.map (natTowerStep m)).app (op ⦋1⦌)) e1.edge = _
        rw [limit.w E (natTowerStep m)]; rfl
      exact isIso_homMk_of_edge_eq' _ _ hEq hC1
    have hPm0 : IsIso ((mapHomotopyCategory (P m)).map
        (adj.counit.app (HomotopyCategory.mk (y m)))) := (hStageData m).2
    have hStepM : IsIso ((mapHomotopyCategory (P m)).map (homMk sEdge)) := by
      rw [mapHomotopyCategory_map_homMk]; exact hcD_step_iso m
    have hPmLR : IsIso ((mapHomotopyCategory (P m)).map
        ((mapHomotopyCategory L).map ((mapHomotopyCategory R).map (homMk sEdge)))) := by
      have hRhsIso : IsIso ((mapHomotopyCategory (P m)).map
          (adj.counit.app (HomotopyCategory.mk (y (m + 1)))) ≫
          (mapHomotopyCategory (P m)).map (homMk sEdge)) := inferInstance
      have hCompIso : IsIso ((mapHomotopyCategory (P m)).map
          ((mapHomotopyCategory L).map ((mapHomotopyCategory R).map (homMk sEdge))) ≫
          (mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m)))) :=
        isIso_of_eq hNatCounit hRhsIso
      exact IsIso.of_isIso_comp_right _ ((mapHomotopyCategory (P m)).map (adj.counit.app _))
    -- Transfer `IsIso` along `α m : P_m ∘ L ≅ w_m ∘ j_m^*`, then reflect along equivalence `w_m`!
    have hNatα := (α m).hom.naturality ((mapHomotopyCategory R).map (homMk sEdge))
    have hWmIso : IsIso ((mapHomotopyCategory (w m)).map
        ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map
          ((mapHomotopyCategory R).map (homMk sEdge)))) := by
      have hLhs : IsIso ((mapHomotopyCategory L ⋙ mapHomotopyCategory (P m)).map
          ((mapHomotopyCategory R).map (homMk sEdge)) ≫ (α m).hom.app _) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ hPmLR inferInstance
      have hRhs : IsIso ((α m).hom.app _ ≫ (mapHomotopyCategory (w m)).map
          ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map
            ((mapHomotopyCategory R).map (homMk sEdge)))) :=
        isIso_of_eq hNatα.symm hLhs
      exact IsIso.of_isIso_comp_left ((α m).hom.app _) _
    have hJmIso : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map
        ((mapHomotopyCategory R).map (homMk sEdge))) :=
      isIso_of_reflects_iso _ (mapHomotopyCategory (w m))
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hJmIso
    exact isIso_homMk_of_edge_eq' _ _ rfl hJmIso
  -- Step 5: Apply `ClosedTowerCounitDatum.isIso_leg_pullback` at every stage `m` to get
  -- `IsIso (P_m(adj.counit.app x))`, then conclude by joint conservativity of `P_m`!
  have hCounitPm_x (m : ℕ) :
      let : (E.obj (towerStage m)).Quasicategory := hQ m
      IsIso ((mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk x))) := by
    let : (E.obj (towerStage m)).Quasicategory := hQ m
    let : (mapHomotopyCategory (w m)).IsEquivalence := hwEquiv m
    let d_m : ClosedTowerCounitDatum.{u} :=
      { X := X, A := A, hSeq := hSeq, hClosed := hClosed, n := m, q := q,
        hLimit := hqLimit, hStageUnitIso := hStageUnitIso, hStepPullbackIso := hStepPullbackIso }
    have hLegJm : IsIso (homMk ((qLegEdge q m).map (sheafPullback (stageIncl A m)))) :=
      d_m.isIso_leg_pullback
    let legEdge := leftConeLegEdge cD (nerveEquiv.symm (towerStage m))
    have hLegJm' : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map
        ((mapHomotopyCategory R).map (homMk legEdge))) := by
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq' _ _ rfl hLegJm
    have hWmIso : IsIso ((mapHomotopyCategory (w m)).map
        ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map
          ((mapHomotopyCategory R).map (homMk legEdge)))) :=
      (mapHomotopyCategory (w m)).map_isIso _
    have hNatα := (α m).hom.naturality ((mapHomotopyCategory R).map (homMk legEdge))
    have hPmLR : IsIso ((mapHomotopyCategory (P m)).map
        ((mapHomotopyCategory L).map ((mapHomotopyCategory R).map (homMk legEdge)))) := by
      have hRhs : IsIso ((α m).hom.app _ ≫ (mapHomotopyCategory (sheafPullback (stageIncl A m)) ⋙
          mapHomotopyCategory (w m)).map ((mapHomotopyCategory R).map (homMk legEdge))) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hWmIso
      have hLhs : IsIso ((mapHomotopyCategory (P m)).map
          ((mapHomotopyCategory L).map ((mapHomotopyCategory R).map (homMk legEdge))) ≫
          (α m).hom.app _) := isIso_of_eq hNatα hRhs
      exact IsIso.of_isIso_comp_right _ ((α m).hom.app _)
    have hNatCounit := congrArg (mapHomotopyCategory (P m)).map (adj.counit.naturality (homMk legEdge))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hNatCounit
    have hPmY : IsIso ((mapHomotopyCategory (P m)).map
        (adj.counit.app (HomotopyCategory.mk (y m)))) := (hStageData m).2
    have hLegPm : IsIso ((mapHomotopyCategory (P m)).map (homMk legEdge)) := by
      rw [mapHomotopyCategory_map_homMk]; exact hcD_leg_iso m
    have hLhsCounit : IsIso ((mapHomotopyCategory (P m)).map
        ((mapHomotopyCategory R ⋙ mapHomotopyCategory L).map (homMk legEdge)) ≫
        (mapHomotopyCategory (P m)).map (adj.counit.app (HomotopyCategory.mk (y m)))) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hPmLR hPmY
    have hCompIso : IsIso ((mapHomotopyCategory (P m)).map
        (adj.counit.app (HomotopyCategory.mk (cD.app (op ⦋0⦌)
          (simplicialLeftConeVertex (nerve NatTower.{u + 1}))))) ≫
        (mapHomotopyCategory (P m)).map (homMk legEdge)) :=
      isIso_of_eq hNatCounit.symm hLhsCounit
    have hApexIso : IsIso ((mapHomotopyCategory (P m)).map
        (adj.counit.app (HomotopyCategory.mk (cD.app (op ⦋0⦌)
          (simplicialLeftConeVertex (nerve NatTower.{u + 1})))))) :=
      IsIso.of_isIso_comp_right _ ((mapHomotopyCategory (P m)).map (homMk legEdge))
    rwa [hcD_apex] at hApexIso
  obtain ⟨eCounit, heCounit⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (adj.counit.app (HomotopyCategory.mk x))
  rw [← heCounit]
  refine isIso_homMk_of_forall_tower_proj E hQ hFib (limit.isLimit E) eCounit fun m ↦ ?_
  let : (E.obj (towerStage m)).Quasicategory := hQ m
  rw [← mapHomotopyCategory_map_homMk, heCounit]
  exact hCounitPm_x m

/-- If an edge `f` in `Shv(ULift X)` becomes an equivalence after `sheafPullback (stageIncl A m)`
and `x.down ∈ A m`, then `f` becomes an equivalence on the stalk at `x`. -/
private theorem isIso_map_pointOfSpace_of_isIso_sheafPullback {X : Type u} [TopologicalSpace X]
    {A : ℕ → Set X} (m : ℕ) {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (hf : IsIso (homMk (f.map (sheafPullback (stageIncl A m)))))
    {x : ULift.{u + 1} X} (hx : x.down ∈ A m) :
    IsIso (homMk (f.map (pointOfSpace x).inverseImage)) := by
  let j := stageIncl A m
  let x' : ULift.{u + 1} (A m) := ULift.up ⟨x.down, hx⟩
  have hAdjComp : IsQuasicategoryLeftAdjoint
      (sheafPullback j ≫ (pointOfSpace x').inverseImage)
      ((pointOfSpace x').pushforward ≫ sheafDirectImage j spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (sheafPullback_isLeftAdjoint j) (pointOfSpace x').adjunction
  have hMapComp : IsIso (homMk (f.map (sheafPullback j ≫ (pointOfSpace x').inverseImage))) := by
    have h1 : IsIso (homMk ((f.map (sheafPullback j)).map (pointOfSpace x').inverseImage)) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact (mapHomotopyCategory (pointOfSpace x').inverseImage).map_isIso _
    exact isIso_homMk_of_edge_eq' _ _ rfl h1
  -- Compare `(pointOfSpace x').pushforward ≫ sheafDirectImage j` with `(pointOfSpace x).pushforward`
  -- objectwise via `exists_stalkFunctor`!
  have hPushIso (K : spaces.{u} _⦋0⦌) :
      Nonempty (HomotopyCategory.mk (((pointOfSpace x').pushforward ≫
          sheafDirectImage j spaces.{u}).app (op ⦋0⦌) K) ≅
        HomotopyCategory.mk ((pointOfSpace x).pushforward.app (op ⦋0⦌) K)) := by
    obtain ⟨P, hP, hPtop, hPfin⟩ := pointOfSpace_pushforward x' K
    have hDiag : sheafDiagram (((pointOfSpace x').pushforward ≫
        sheafDirectImage j spaces.{u}).app (op ⦋0⦌) K) =
        nerveMap (memOrderHom x).monotone.functor.op ≫ P := by
      change sheafDiagram ((sheafDirectImage j spaces.{u}).app (op ⦋0⦌)
          ((pointOfSpace x').pushforward.app (op ⦋0⦌) K)) = _
      rw [sheafDiagram_sheafDirectImage, hP, ← Category.assoc]
      congr 1
    have hUniq := (exists_stalkFunctor x).choose_spec.choose_spec.2.2.2.2
      (((pointOfSpace x').pushforward ≫ sheafDirectImage j spaces.{u}).app (op ⦋0⦌) K)
      P hDiag hPfin
    rwa [hPtop] at hUniq
  -- Transfer `IsIso (homMk (f.map _))` via `isIso_map_edge_iff_preHom_rightAdjoint`!
  rw [LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint (pointOfSpace x).adjunction]
  have hPreComp := (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdjComp f).1
    hMapComp
  intro K
  obtain ⟨isoK⟩ := hPushIso K
  have h1 := hPreComp K
  -- Conjugate `eHomWhiskerRight _ (eEdge f)` by the isomorphism `isoK` in `Ho(Shv(ULift X))`!
  obtain ⟨eK, heK⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom isoK.hom
  have heKIso : IsIso (homMk eK) := by rw [heK]; exact inferInstance
  let eK' := eEdge eK
  have heK'Iso : IsIso eK' := (isIso_eEdge_iff eK).2 heKIso
  let H := SimplicialGeometricHomotopyCategory.{u + 1}
  have hSq : eHomWhiskerRight H (eEdge f)
        (eVertex (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
          (((pointOfSpace x').pushforward ≫ sheafDirectImage j spaces.{u}).app (op ⦋0⦌) K)) ≫
      eHomWhiskerLeft H (eVertex _ F) eK' =
      eHomWhiskerLeft H (eVertex _ G) eK' ≫
        eHomWhiskerRight H (eEdge f)
          (eVertex (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
            ((pointOfSpace x).pushforward.app (op ⦋0⦌) K)) :=
    (eHom_whisker_exchange H (eEdge f) eK').symm
  have hLeftF : IsIso (eHomWhiskerLeft H (eVertex _ F) eK') :=
    ((eHomFunctor H _).obj (op (eVertex _ F))).map_isIso eK'
  have hLeftG : IsIso (eHomWhiskerLeft H (eVertex _ G) eK') :=
    ((eHomFunctor H _).obj (op (eVertex _ G))).map_isIso eK'
  have hCompIso : IsIso (eHomWhiskerLeft H (eVertex _ G) eK' ≫
      eHomWhiskerRight H (eEdge f)
        (eVertex (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
          ((pointOfSpace x).pushforward.app (op ⦋0⦌) K))) := by
    rw [← hSq]; exact inferInstance
  exact IsIso.of_isIso_comp_left (eHomWhiskerLeft H (eVertex _ G) eK') _

/-- **Unconditional `∞`-connectivity of the unit** `η_F : F ⟶ R(L(F))` for every sheaf
`F ∈ Shv(ULift X)` under any weak closed exhaustion `A` of a paracompact Hausdorff space `X`. -/
private theorem isNConnective_top_unit_of_strictTowerComparison {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (L : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      limit (strictSheafTower A hSeq.mono))
    (R : limit (strictSheafTower A hSeq.mono) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (hLR : IsQuasicategoryLeftAdjoint L R)
    (hComp : ∀ m : ℕ, AreHomotopic
      (L ≫ limit.π (strictSheafTower A hSeq.mono) (towerStage m))
      (sheafPullback (stageIncl A m) ≫ (strictSheafStageRec A hSeq.mono m).equiv))
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : Edge F (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) F)))
    (hu : homMk u = adj.unit.app (HomotopyCategory.mk F)) :
    IsNConnective ⊤ u := by
  let E := strictSheafTower A hSeq.mono
  let D := limit E
  let P (m : ℕ) : D ⟶ E.obj (towerStage m) := limit.π E (towerStage m)
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hSeq.mono n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hSeq.mono n
  let : D.Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  -- By the triangle identity and unconditional counit iso, `L(u)` is an iso in `D`!
  have hCounitLF : IsIso (adj.counit.app ((mapHomotopyCategory L).obj (HomotopyCategory.mk F))) :=
    isIso_counit_of_strictTowerComparison hSeq hClosed L R hLR hComp adj (L.app (op ⦋0⦌) F)
  have hLuIso : IsIso ((mapHomotopyCategory L).map (homMk u)) := by
    have hTri := adj.left_triangle_components (HomotopyCategory.mk F)
    rw [← hu] at hTri
    have hCompTri : IsIso ((mapHomotopyCategory L).map (homMk u) ≫
        adj.counit.app ((mapHomotopyCategory L).obj (HomotopyCategory.mk F))) := by
      rw [hTri]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right ((mapHomotopyCategory L).map (homMk u))
      (adj.counit.app ((mapHomotopyCategory L).obj (HomotopyCategory.mk F)))
  -- Check stalkwise equivalence at every point `x : ULift X` using `hSeq.iUnion_eq`!
  refine isNConnective_top_iff_forall_isIso_map.2 fun x ↦ ?_
  obtain ⟨m, hxm⟩ := Set.mem_iUnion.1 (hSeq.iUnion_eq.symm ▸ Set.mem_univ x.down)
  let : (E.obj (towerStage m)).Quasicategory := hQ m
  let w := (strictSheafStageRec A hSeq.mono m).equiv
  let : (mapHomotopyCategory w).IsEquivalence :=
    SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (strictSheafStageRec A hSeq.mono m).isEquiv)
  obtain ⟨θ⟩ := AreHomotopic.nonempty_mapHomotopyCategory_iso (hComp m)
  have hLP : IsIso ((mapHomotopyCategory (L ≫ P m)).map (homMk u)) := by
    rw [mapHomotopyCategory_comp_eq]
    change IsIso ((mapHomotopyCategory (P m)).map ((mapHomotopyCategory L).map (homMk u)))
    exact (mapHomotopyCategory (P m)).map_isIso _
  have hNatθ := θ.hom.naturality (homMk u)
  have hJw : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl A m) ≫ w)).map (homMk u)) := by
    have h1 : IsIso ((mapHomotopyCategory (L ≫ P m)).map (homMk u) ≫ θ.hom.app _) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hLP inferInstance
    have h2 : IsIso (θ.hom.app _ ≫
        (mapHomotopyCategory (sheafPullback (stageIncl A m) ≫ w)).map (homMk u)) :=
      isIso_of_eq hNatθ.symm h1
    exact IsIso.of_isIso_comp_left (θ.hom.app _) _
  have hJw' : IsIso ((mapHomotopyCategory w).map
      ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map (homMk u))) := by
    rw [mapHomotopyCategory_comp_eq] at hJw
    exact hJw
  have hJm : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl A m))).map (homMk u)) :=
    isIso_of_reflects_iso _ (mapHomotopyCategory w)
  rw [mapHomotopyCategory_map_homMk] at hJm
  exact isIso_map_pointOfSpace_of_isIso_sheafPullback m u hJm hxm

/-- **Unit equivalence on all `k`-truncated objects** (`∀ k : ℤ`): whenever `L` is left exact
(in particular for the inverse image of a geometric morphism), the unit `η_F : F ⟶ R(L(F))` is
an equivalence at every `k`-truncated sheaf `F ∈ Shv(ULift X)`. -/
private theorem isIso_unit_of_isTruncatedObject_of_strictTowerComparison {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (L : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      limit (strictSheafTower A hSeq.mono))
    (R : limit (strictSheafTower A hSeq.mono) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (hLR : IsQuasicategoryLeftAdjoint L R)
    (hLex : IsLeftExact L)
    (hTopD : IsInfinityTopos.{u, u + 1} (limit (strictSheafTower A hSeq.mono)))
    (hComp : ∀ m : ℕ, AreHomotopic
      (L ≫ limit.π (strictSheafTower A hSeq.mono) (towerStage m))
      (sheafPullback (stageIncl A m) ≫ (strictSheafStageRec A hSeq.mono m).equiv))
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (k : ℤ) {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : IsTruncatedObject k F) :
    IsIso (adj.unit.app (HomotopyCategory.mk F)) := by
  let E := strictSheafTower A hSeq.mono
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hSeq.mono n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hSeq.mono n
  let : (limit E).Quasicategory :=
    quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  let φ : GeometricMorphism.{u, u + 1} (limit E)
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
    { sourceTopos := hTopD
      targetTopos := isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)
      pushforward := R
      inverseImage := L
      adjunction := hLR
      leftExact := hLex }
  obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk F))
  rw [← hu]
  have hConn : IsNConnective ⊤ u :=
    isNConnective_top_unit_of_strictTowerComparison hSeq hClosed L R hLR hComp adj F u hu
  have hRLF : IsTruncatedObject k (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) F)) :=
    φ.isTruncatedObject_pushforward k (L.app (op ⦋0⦌) F)
      (φ.isTruncatedObject_inverseImage k F hF)
  let k' : ℤ := max (-1 : ℤ) k
  have hF' : IsTruncatedObject k' F := hF.mono (le_max_right (-1) k)
  have hRLF' : IsTruncatedObject (k' + 1) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) F)) :=
    hRLF.mono (by omega)
  have hTruncU : IsTruncatedMorphism k' u :=
    GerbeCohomologyClassification.isTruncatedMorphism_of_isTruncatedObject_succ
      (le_max_left (-1) k) hF' hRLF' u
  have hHypU : IsHypercompleteMorphism u :=
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)).connectivityAmbient.isHypercompleteMorphism_of_isTruncatedMorphism
      hTruncU
  exact isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism hConn hHypU

end UnconditionalCounitAndUnit

/-! ### Section 4c: Canonical `LTop` cone, `rTop` duality, and strict-tower geometric morphism -/

section StrictTowerGeometricMorphism

/-- Lift a monotone sequence `A : ℕ → Set X` along `ULift.down : ULift.{u + 1} X → X`. -/
@[expose] def uliftSubset {X : Type u} (A : ℕ → Set X) (n : ℕ) : Set (ULift.{u + 1} X) :=
  ULift.down ⁻¹' A n

theorem monotone_uliftSubset {X : Type u} {A : ℕ → Set X} (hA : Monotone A) :
    Monotone (uliftSubset A) :=
  fun _ _ h ↦ Set.preimage_mono (hA h)

/-- **The canonical `LTop.{u}` left cone** for any monotone sequence `A : ℕ → Set X`, obtained by
applying the global antiequivalence `rTopOpToLTop.{u} : (rTop.{u}).op ⟶ LTop.{u}` (HTT
Proposition 6.3.1.8) to the opposite of the strict direct-image cocone
`sheafDirectImageTowerCocone` in `rTop.{u}`. -/
@[expose] def closedExhaustionLTopCone {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) :
    simplicialLeftCone (nerve (ULift.{u + 2} ℕ)).op ⟶ LTop.{u} :=
  oppositeCoconeDiagram
      (sheafDirectImageTowerCocone (uliftSubset A) (monotone_uliftSubset hA)) ≫
    rTopOpToLTop.{u}

/-- `sheafDirectImageTowerCocone` is a colimit diagram in `rTop.{u}` if and only if
`closedExhaustionLTopCone` is a limit diagram in `LTop.{u}`. -/
theorem isColimitDiagram_sheafDirectImageTowerCocone_iff_isLimitDiagram_closedExhaustionLTopCone
    {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) (hA : Monotone A) :
    IsColimitDiagram (sheafDirectImageTowerCocone (uliftSubset A) (monotone_uliftSubset hA)) ↔
      IsLimitDiagram (closedExhaustionLTopCone A hA) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (isColimitDiagram_iff_isLimitDiagram_opposite _).trans
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      isCategoricalEquivalence_rTopOpToLTop.categoricalEquivalences _).symm

private instance small_nerve_uliftNat_op :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 2} ℕ)).op := by
  intro d
  cases d with | op d =>
  let : Small.{u} (ULift.{u + 2} ℕ) :=
    small_of_injective (f := ULift.down) ULift.down_injective
  have : Small.{u} ((nerve (ULift.{u + 2} ℕ)).obj (op (SimplexCategory.rev.obj d))) := by
    refine small_of_injective (f := fun f : ComposableArrows (ULift.{u + 2} ℕ) _ ↦ f.obj) ?_
    intro f g hfg
    exact CategoryTheory.Functor.ext (fun i ↦ congrFun hfg i) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact small_of_injective (β := (nerve (ULift.{u + 2} ℕ)).obj (op (SimplexCategory.rev.obj d)))
    opObjEquiv.injective

/-- Two cones over the same base `p` with `q` a limit diagram: `c` is a limit diagram if and only
if the apex edge of any cone morphism `e : c ⟶ q` in `simplicialOvercategory p` is an equivalence. -/
private theorem isLimitDiagram_iff_isIso_coneEdge_local {K D : SSet.{v}} [D.Quasicategory]
    {p : K ⟶ D} {c q : simplicialLeftCone K ⟶ D}
    (hc : simplicialLeftConeDiagram.app K ≫ c = p)
    (hq : simplicialLeftConeDiagram.app K ≫ q = p)
    (hqLim : IsLimitDiagram q)
    (e : (simplicialOvercategory p).Edge
      ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩)) :
    IsLimitDiagram c ↔
      IsIso (homMk (e.map (simplicialOvercategoryProjection p))) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let vc := (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩
  let vq := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  have hcFin_iff : IsLimitDiagram c ↔ IsFinal (simplicialOvercategory p) vc := by
    have h := isInfinityLimit_iff_isLimitDiagram p vc
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hqFin : IsFinal (simplicialOvercategory p) vq :=
    (isInfinityLimit_iff_isLimitDiagram p vq).2 (by rwa [Equiv.apply_symm_apply])
  have hProj : IsIso (homMk e) ↔
      IsIso (homMk (e.map (simplicialOvercategoryProjection p))) := by
    rw [← isTruncatedMorphism_neg_two_iff_isIso, ← isTruncatedMorphism_neg_two_iff_isIso]
    exact (isRightFibration_simplicialOvercategoryProjection p).isTruncatedMorphism_map_iff (-2) e
  rw [hcFin_iff, ← hProj]
  constructor
  · intro hcFin
    obtain ⟨hcTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hcFin).isTerminal_homotopyCategory
    obtain ⟨hqTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hqFin).isTerminal_homotopyCategory
    exact isIso_of_isTerminal hcTerm hqTerm (homMk e)
  · intro heIso
    exact (isTruncatedObject_neg_two_iff_isFinal vc).1
      ((isTruncatedObject_iff_of_iso (asIso (homMk e)) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal vq).2 hqFin))

private theorem simplicialOvercategoryProjection_vertex {K D : SSet.{v}}
    {p : K ⟶ D} {c : simplicialLeftCone K ⟶ D} (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) =
      c.app (op ⦋0⦌) (simplicialLeftConeVertex K) := by
  have h1 := simplicialOvercategoryProjection_homEquiv p
    (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩))
  have hVal : (simplicialOvercategoryHomEquiv p Δ[0]
      (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩))).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv p) ⟨c, hc⟩)
  rw [hVal] at h1
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h2
  exact h2

private theorem simplicialJoinStdIso_1_0_δ2 :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0] := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
  change SSet.stdSimplex.map _ = SSet.stdSimplex.map _
  congr 1; apply SimplexCategory.Hom.ext; refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

private theorem simplicialJoinStdIso_1_0_δ0 :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have h := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  have h' : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
    refine h.trans (congrArg (_ ≫ ·) (congrArg SSet.stdSimplex.map ?_))
    apply SimplexCategory.Hom.ext; refine DFunLike.ext _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  rw [h', Iso.inv_hom_id_assoc]

private theorem simplicialJoinStdIso_1_0_δ1 :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have h := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  have h' : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
    refine h.trans (congrArg (_ ≫ ·) (congrArg SSet.stdSimplex.map ?_))
    apply SimplexCategory.Hom.ext; refine DFunLike.ext _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  rw [h', Iso.inv_hom_id_assoc]

private theorem simplicialJoinBifunctor_δ_swap {K : SSet.{v}} (j : Fin 2) (k : K _⦋0⦌) :
    simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ SSet.yonedaEquiv.symm k) =
    simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.yonedaEquiv.symm k) ≫
      simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 K) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem overcategory_simplex_face_leg {K D : SSet.{v}}
    (f : simplicialJoin (Δ[1] : SSet.{v}) K ⟶ D) (c : simplicialLeftCone K ⟶ D)
    (j : Fin 2) (i : Fin 3) (k : K _⦋0⦌)
    (hi : stdSimplex.δ i ≫ (simplicialJoinStdIso.{v} 1 0).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 Δ[0]))
    (hRest : simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 K) ≫ f = c) :
    D.δ i (SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ SSet.yonedaEquiv.symm k) ≫ f)) =
      (leftConeLegEdge c k).edge := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hi, Category.assoc,
    ← Category.assoc (simplicialJoinBifunctor.map _), simplicialJoinBifunctor_δ_swap j k,
    Category.assoc, hRest]
  rfl

/-- In `simplicialOvercategory p`, any cone morphism `e : c₁ ⟶ c₂` makes the triangle
`(apex edge of e) ≫ (leg_k of c₂) = (leg_k of c₁)` commute in `Ho(D)` for every vertex `k ∈ K`. -/
private theorem overcategory_edge_leg_triangle {K D : SSet.{v}} [D.Quasicategory]
    {p : K ⟶ D} {c₁ c₂ : simplicialLeftCone K ⟶ D}
    (hc₁ : simplicialLeftConeDiagram.app K ≫ c₁ = p)
    (hc₂ : simplicialLeftConeDiagram.app K ≫ c₂ = p)
    (e : (simplicialOvercategory p).Edge
      ((simplicialOvercategoryVertexEquiv p).symm ⟨c₁, hc₁⟩)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨c₂, hc₂⟩))
    (k : K _⦋0⦌) :
    let eApex : Edge (c₁.app (op ⦋0⦌) (simplicialLeftConeVertex K))
        (c₂.app (op ⦋0⦌) (simplicialLeftConeVertex K)) :=
      Edge.mk (e.map (simplicialOvercategoryProjection p)).edge
        ((e.map (simplicialOvercategoryProjection p)).src_eq.trans
          (simplicialOvercategoryProjection_vertex hc₁))
        ((e.map (simplicialOvercategoryProjection p)).tgt_eq.trans
          (simplicialOvercategoryProjection_vertex hc₂))
    let leg₁ : Edge (c₁.app (op ⦋0⦌) (simplicialLeftConeVertex K)) (p.app (op ⦋0⦌) k) :=
      Edge.mk (leftConeLegEdge c₁ k).edge (leftConeLegEdge c₁ k).src_eq
        ((leftConeLegEdge c₁ k).tgt_eq.trans
          (ConcreteCategory.congr_hom (congr_app hc₁ (op ⦋0⦌)) k))
    let leg₂ : Edge (c₂.app (op ⦋0⦌) (simplicialLeftConeVertex K)) (p.app (op ⦋0⦌) k) :=
      Edge.mk (leftConeLegEdge c₂ k).edge (leftConeLegEdge c₂ k).src_eq
        ((leftConeLegEdge c₂ k).tgt_eq.trans
          (ConcreteCategory.congr_hom (congr_app hc₂ (op ⦋0⦌)) k))
    homMk eApex ≫ homMk leg₂ = homMk leg₁ := by
  intro eApex leg₁ leg₂
  let f : simplicialJoin (Δ[1] : SSet.{v}) K ⟶ D :=
    (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  let σ : (Δ[2] : SSet.{v}) ⟶ D :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ SSet.yonedaEquiv.symm k) ≫ f
  have hProj : simplicialJoinInl (Δ[1] : SSet.{v}) K ≫ f =
      SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection p)).edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm e.edge)).symm
  have hd₂ : D.δ (2 : Fin 3) (SSet.yonedaEquiv σ) = eApex.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ SSet.yonedaEquiv.symm k) ≫ f) = _
    rw [← Category.assoc, simplicialJoinStdIso_1_0_δ2, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, hProj, Equiv.apply_symm_apply]
    rfl
  have hRest0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ f = c₂ := by
    have hNat := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm e.edge)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq] at hNat
    have hVal : (simplicialOvercategoryHomEquiv p Δ[0]
        (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨c₂, hc₂⟩))).val = c₂ :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv p) ⟨c₂, hc₂⟩)
    exact hNat.symm.trans hVal
  have hRest1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ f = c₁ := by
    have hNat := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm e.edge)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq] at hNat
    have hVal : (simplicialOvercategoryHomEquiv p Δ[0]
        (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨c₁, hc₁⟩))).val = c₁ :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv p) ⟨c₁, hc₁⟩)
    exact hNat.symm.trans hVal
  have hd₀ : D.δ (0 : Fin 3) (SSet.yonedaEquiv σ) = leg₂.edge :=
    overcategory_simplex_face_leg f c₂ 0 0 k simplicialJoinStdIso_1_0_δ0 hRest0
  have hd₁ : D.δ (1 : Fin 3) (SSet.yonedaEquiv σ) = leg₁.edge :=
    overcategory_simplex_face_leg f c₁ 1 1 k simplicialJoinStdIso_1_0_δ1 hRest1
  exact HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv σ) hd₂ hd₀ hd₁)

private theorem simplicialOvercategoryPostcomp_vertex {K C D : SSet.{v}}
    {p : K ⟶ C} (f : C ⟶ D) {c : simplicialLeftCone K ⟶ C}
    (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategoryPostcomp p f).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) =
      (simplicialOvercategoryVertexEquiv (p ≫ f)).symm
        ⟨c ≫ f, by
          change (simplicialLeftConeDiagram.app K ≫ c) ≫ f = p ≫ f
          rw [hc]⟩ := by
  apply (simplicialOvercategoryVertexEquiv (p ≫ f)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have h1 := simplicialOvercategoryHomEquiv_postcomp p f
    (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩))
  rw [SSet.yonedaEquiv_symm_comp] at h1
  change (simplicialOvercategoryVertexEquiv (p ≫ f) _).val =
    (simplicialOvercategoryVertexEquiv p ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩)).val ≫ f at h1
  rw [Equiv.apply_symm_apply] at h1
  exact h1

private theorem simplicialOvercategoryPostcomp_comp_projection {K C D : SSet.{v}}
    (p : K ⟶ C) (f : C ⟶ D) :
    simplicialOvercategoryPostcomp p f ≫ simplicialOvercategoryProjection (p ≫ f) =
      simplicialOvercategoryProjection p ≫ f := by
  rw [simplicialOvercategoryProjection_homEquiv]
  have h1 := simplicialOvercategoryHomEquiv_postcomp p f (𝟙 (simplicialOvercategory p))
  rw [Category.id_comp] at h1
  rw [h1, ← Category.assoc]
  exact congrArg (· ≫ f) (by
    have h2 := simplicialOvercategoryProjection_homEquiv p (𝟙 (simplicialOvercategory p))
    rw [Category.id_comp] at h2; exact h2.symm)

private theorem areHomotopic_sheafPullback_comp
    {Y Z W : Type (u + 1)} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [Small.{u} Y] [Small.{u} Z] [Small.{u} W] (f : C(Y, Z)) (g : C(Z, W)) :
    AreHomotopic (sheafPullback (g.comp f)) (sheafPullback g ≫ sheafPullback f) := by
  have hComp : IsQuasicategoryLeftAdjoint (sheafPullback g ≫ sheafPullback f)
      (sheafDirectImage f spaces.{u} ≫ sheafDirectImage g spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint g)
      (sheafPullback_isLeftAdjoint f)
  rw [← sheafDirectImage_comp] at hComp
  exact IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint_of_universe
    (sheafPullback_isLeftAdjoint (g.comp f)) hComp

private instance small_nerve_natTower :
    FunctorToTypes.Small.{u} (nerve NatTower.{u + 2}) := by
  intro d
  cases d with | op d =>
  let : Small.{u} NatTower.{u + 2} :=
    small_of_injective (f := fun x : NatTower.{u + 2} ↦ x.unop.down) fun x y h ↦
      Opposite.unop_injective (ULift.down_injective h)
  refine small_of_injective (f := fun f : ComposableArrows NatTower.{u + 2} d.len ↦ f.obj) ?_
  intro f g hfg
  exact CategoryTheory.Functor.ext (fun i ↦ congrFun hfg i) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem isLTopMorphism_sheafPullback {Y Z : Type (u + 1)} [TopologicalSpace Y]
    [TopologicalSpace Z] [Small.{u} Y] [Small.{u} Z] (f : C(Y, Z)) :
    IsLTopMorphism.{u} (sheafPullback f) :=
  ⟨fun {_} _ q hq ↦ (sheafPullback_isLeftAdjoint f).isColimitDiagram_comp q hq,
    (isLeftExact_sheafPullback f).preservesFiniteLimits⟩

private theorem isInfinityTopos_strictSheafTower_obj {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    IsInfinityTopos.{u, u + 1} ((strictSheafTower A hA).obj (towerStage n)) := by
  let : ((strictSheafTower A hA).obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hA n).quasicategory
  exact isInfinityTopos_of_categoricalEquivalence (strictSheafStageRec A hA n).isEquiv
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (A n)))

private theorem isLTopMorphism_strictSheafTower_step {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    IsLTopMorphism.{u} ((strictSheafTower A hA).map (natTowerStep n)) := by
  rw [strictSheafTower_map_step]
  have : ((strictSheafTower A hA).obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hA n).quasicategory
  have : (strictSheafStageRec A hA n).obj.Quasicategory :=
    (strictSheafStageRec A hA n).quasicategory
  have : (strictSheafStageRec A hA (n + 1)).obj.Quasicategory :=
    (strictSheafStageRec A hA (n + 1)).quasicategory
  refine (isLTopMorphism_comp_iff_of_categoricalEquivalence_left
    (strictSheafStageRec A hA (n + 1)).isEquiv (strictSheafStepMap A hA n)).1 ?_
  rw [strictSheafStepMap_fac A hA n]
  exact (isLTopMorphism_sheafPullback (stageStepIncl hA n)).comp
    (isLTopMorphism_of_categoricalEquivalence (strictSheafStageRec A hA n).isEquiv)

private theorem isLTopMorphism_strictSheafTower_map {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) {a b : NatTower.{u + 1}} (f : a ⟶ b) :
    IsLTopMorphism.{u} ((strictSheafTower A hA).map f) := by
  have hle : b.unop.down ≤ a.unop.down := ULift.up_le.1 (leOfHom f.unop)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  revert a f
  induction k with
  | zero =>
    intro a f _ hk
    have ha : a = b := Opposite.unop_injective (ULift.ext (by omega))
    subst ha
    have hf : f = 𝟙 a := Subsingleton.elim _ _
    rw [hf, CategoryTheory.Functor.map_id]
    exact isLTopMorphism_id _
  | succ k ih =>
    intro a f hle hk
    let mid : NatTower.{u + 1} := towerStage (b.unop.down + k)
    have hstep : a = towerStage (b.unop.down + k + 1) :=
      Opposite.unop_injective (ULift.ext (by omega))
    subst hstep
    let g1 : towerStage (b.unop.down + k + 1) ⟶ mid := natTowerStep (b.unop.down + k)
    let g2 : mid ⟶ b := (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (Nat.le_add_right _ _))).op
    have hcomp : f = g1 ≫ g2 := Subsingleton.elim _ _
    rw [hcomp, CategoryTheory.Functor.map_comp]
    exact (isLTopMorphism_strictSheafTower_step A hA (b.unop.down + k)).comp
      (ih (a := mid) g2 (Nat.le_add_right _ _) rfl)

/-- Base functor `NatTower.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}`
for a tower of quasicategories `G : NatTower.{u + 1} ⥤ SSet.{u + 1}` and any cone `c`. -/
private def strictTowerBaseFunctor (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) :
    NatTower.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
  towerConeIncl.{u + 2} ⋙ strictTowerPosetFunctor G hQ c hPtQ

private theorem strictTowerBaseFunctor_eq (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c₁ c₂ : Cone G) (hPtQ₁ : c₁.pt.Quasicategory) (hPtQ₂ : c₂.pt.Quasicategory) :
    strictTowerBaseFunctor G hQ c₁ hPtQ₁ = strictTowerBaseFunctor G hQ c₂ hPtQ₂ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    simp [strictTowerBaseFunctor, towerConeIncl, strictTowerPosetFunctor, strictTowerPosetMap,
      strictTowerPosetObj])

private theorem strictTowerCone_base_eq (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) :
    simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫ strictTowerCone G hQ c hPtQ =
      nerveMap (strictTowerBaseFunctor G hQ c hPtQ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
  rw [strictTowerCone, ← Category.assoc, ← Category.assoc,
    simplicialLeftConeDiagram_nerveLeftCone]
  refine congrArg
    (· ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) ?_
  apply SSet.hom_ext; intro _; rfl

private theorem strictTowerCone_apex_eq (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) :
    (strictTowerCone G hQ c hPtQ).app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 2})) =
      catInfinity.vertexEquiv.symm ⟨c.pt, hPtQ⟩ := by
  have hPt := congrArg (fun u ↦ SSet.yonedaEquiv (u ≫
      nerveMap (strictTowerPosetFunctor G hQ c hPtQ) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})))
    (simplicialLeftConePoint_nerveLeftCone towerConeInPoset.{u + 2})
  rw [Category.assoc, SSet.yonedaEquiv_comp] at hPt
  refine hPt.trans ?_
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (coherentNerveVertexEquiv_eval _).trans
    (ordinaryChainSimplex_obj ((nerveMap (strictTowerPosetFunctor G hQ c hPtQ)).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)

private theorem strictTowerCone_leg_eq (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) (m : ℕ) :
    (leftConeLegEdge (strictTowerCone G hQ c hPtQ) (nerveEquiv.symm (towerStage m))).edge =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv ⟨c.pt, hPtQ⟩
        ⟨G.obj (towerStage m), hQ m⟩).symm (c.π.app (towerStage m))).val := by
  let f : (TowerConePoset.apex : TowerConePoset.{u + 2}) ⟶
      TowerConePoset.stage (ULift.up m) := homOfLE trivial
  have hLeg : SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage m))) ≫
      nerveLeftCone towerConeInPoset.{u + 2}) = ComposableArrows.mk₁ f := by
    apply nerve.ext_of_isThin
    funext i; fin_cases i
    · have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        change SSet.stdSimplex.map _ = SSet.stdSimplex.map _
        congr 1; apply SimplexCategory.Hom.ext; refine DFunLike.ext _ _ fun j ↦ by fin_cases j; rfl
      have hEval : (nerve TowerConePoset.{u + 2}).δ (1 : Fin 2)
          (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage m))) ≫
            nerveLeftCone towerConeInPoset.{u + 2})) =
          ComposableArrows.mk₀ TowerConePoset.apex := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ1, ← Category.assoc,
          simplicialJoinInl_naturality, Category.id_comp]
        have hPt := simplicialLeftConePoint_nerveLeftCone towerConeInPoset.{u + 2}
        exact congrArg SSet.yonedaEquiv hPt
      exact congrArg (fun a : ComposableArrows TowerConePoset.{u + 2} 0 ↦ a.obj 0) hEval
    · have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        change SSet.stdSimplex.map _ = SSet.stdSimplex.map _
        congr 1; apply SimplexCategory.Hom.ext; refine DFunLike.ext _ _ fun j ↦ by fin_cases j; rfl
      have hEval : (nerve TowerConePoset.{u + 2}).δ (0 : Fin 2)
          (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage m))) ≫
            nerveLeftCone towerConeInPoset.{u + 2})) =
          ComposableArrows.mk₀ (TowerConePoset.stage (ULift.up m)) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ0, ← Category.assoc,
          simplicialJoinInr_naturality, Category.assoc]
        have hDiag := simplicialLeftConeDiagram_nerveLeftCone towerConeInPoset.{u + 2}
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage m)) ≫
            simplicialLeftConeDiagram.app _ ≫ nerveLeftCone towerConeInPoset.{u + 2}) = _
        rw [hDiag, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply nerve.ext_of_isThin; funext j; fin_cases j; rfl
      exact congrArg (fun a : ComposableArrows TowerConePoset.{u + 2} 0 ↦ a.obj 0) hEval
  change SSet.yonedaEquiv (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage m))) ≫
      nerveLeftCone towerConeInPoset.{u + 2}) ≫
      nerveMap (strictTowerPosetFunctor G hQ c hPtQ) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) = _
  rw [SSet.yonedaEquiv_comp, hLeg]
  exact ordinaryToSimplicialNerve_catInfinity_edge (strictTowerPosetFunctor G hQ c hPtQ) f
    (c.π.app (towerStage m)) rfl

private theorem range_nerveMap_le_LTop {D : Type (u + 2)} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    (hObj : ∀ d : D, IsInfinityTopos.{u, u + 1} (F.obj d).1)
    (hMap : ∀ {a b : D} (f : a ⟶ b), ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
      F.map f = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
      IsLTopMorphism.{u} k) :
    Subcomplex.range (nerveMap F ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) ≤
      LTop.{u} := by
  let N : nerve D ⟶ largeCatInfinity.{u} := nerveMap F ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  rintro ⟨d⟩ _ ⟨σ, rfl⟩
  induction d using SimplexCategory.rec with | _ d
  refine isVertexEdgeDetermined_LTop _ (fun i ↦ ?_) (fun α ↦ ?_)
  · have hNat : N.app (op ⦋0⦌) ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ) =
        (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op (N.app (op ⦋d⦌) σ) :=
      ConcreteCategory.congr_hom (N.naturality (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op) σ
    refine Eq.mp (congrArg (· ∈ LTop.{u}.obj (op ⦋0⦌)) hNat) ?_
    rw [mem_LTop_vertex_iff]
    have hV : catInfinity.vertexEquiv (N.app (op ⦋0⦌)
        ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ)) = F.obj (σ.obj i) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hV]
    exact hObj (σ.obj i)
  · have hNat : N.app (op ⦋1⦌) ((nerve D).map α.op σ) =
        (largeCatInfinity.{u}).map α.op (N.app (op ⦋d⦌) σ) :=
      ConcreteCategory.congr_hom (N.naturality α.op) σ
    refine Eq.mp (congrArg (· ∈ LTop.{u}.obj (op ⦋1⦌)) hNat) ?_
    let arr : ComposableArrows D 1 := (nerve D).map α.op σ
    let a := arr.obj 0
    let b := arr.obj 1
    let f : a ⟶ b := arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have hArr : arr = ComposableArrows.mk₁ f :=
      ComposableArrows.ext₁ rfl rfl (by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    obtain ⟨k, hkEq, hkLTop⟩ := hMap f
    have hEdge : N.app (op ⦋1⦌) arr = SSet.yonedaEquiv (catInfinityEdgeOf k) := by
      rw [hArr]
      exact ordinaryToSimplicialNerve_catInfinity_edge F f k hkEq
    rw [hEdge]
    exact (mem_LTop_catInfinityEdgeOf_iff k).2 ⟨hObj a, hObj b, hkLTop⟩

private theorem yonedaEquiv_edgeEquiv_symm_edgeFunctor {x y : (largeCatInfinity.{u}) _⦋0⦌}
    (e : Edge x y) :
    SSet.yonedaEquiv
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm
        (LeftExactInfinityCategories.edgeFunctor e)).val = e.edge := by
  rcases e with ⟨e, rfl, rfl⟩
  change SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm
    (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex e))).val = e
  rw [Equiv.symm_apply_apply]
  exact Equiv.apply_symm_apply _ _

private theorem eqToHom_edgeFunctor_eqToHom {x y : (largeCatInfinity.{u}) _⦋0⦌}
    (e : Edge x y) {A₀ B₀ : SmallQuasicategory.{u + 1}}
    (hx : catInfinity.vertexEquiv x = A₀) (hy : catInfinity.vertexEquiv y = B₀)
    (k : A₀.1 ⟶ B₀.1)
    (he : e.edge = SSet.yonedaEquiv ((catInfinity.edgeEquiv A₀ B₀).symm k).val) :
    eqToHom (congrArg Subtype.val hx.symm) ≫
      LeftExactInfinityCategories.edgeFunctor e ≫
      eqToHom (congrArg Subtype.val hy) = k := by
  have hSymm := (yonedaEquiv_edgeEquiv_symm_edgeFunctor e).trans he
  have hGen : ∀ (A' B' : SmallQuasicategory.{u + 1}) (hA' : A' = A₀) (hB' : B' = B₀)
      (f : A'.1 ⟶ B'.1),
      SSet.yonedaEquiv ((catInfinity.edgeEquiv A' B').symm f).val =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv A₀ B₀).symm k).val →
      eqToHom (congrArg Subtype.val hA'.symm) ≫ f ≫
        eqToHom (congrArg Subtype.val hB') = k := by
    rintro A' B' rfl rfl f hf
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (catInfinity.edgeEquiv A' B').symm.injective
      (Subtype.ext (SSet.yonedaEquiv.injective hf))
  exact hGen _ _ hx hy (LeftExactInfinityCategories.edgeFunctor e) hSymm

set_option maxHeartbeats 400000 in
/-- The strict categorical-fibration sheaf tower `strictSheafTower A hA` has an ∞-topos strict
limit `limit (strictSheafTower A hA)`, and every stage projection `limit.π` is an `LTop`-morphism. -/
private theorem isInfinityTopos_and_isLTopMorphism_limit_strictSheafTower
    {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) (hA : Monotone A) :
    let E := strictSheafTower A hA
    IsInfinityTopos.{u, u + 1} (limit E) ∧
      ∀ m : ℕ, IsLTopMorphism.{u} (limit.π E (towerStage m)) := by
  let E := strictSheafTower A hA
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hA n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hA n
  let hLimQ : (limit E).Quasicategory :=
    quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  let : (limit E).Quasicategory := hLimQ
  let baseF := strictTowerBaseFunctor E hQ (limit.cone E) hLimQ
  have hBaseLe : Subcomplex.range (nerveMap baseF ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) ≤
      LTop.{u} :=
    range_nerveMap_le_LTop baseF (fun d ↦ isInfinityTopos_strictSheafTower_obj A hA d.unop.down)
      (fun f ↦ ⟨_, rfl, isLTopMorphism_strictSheafTower_map A hA _⟩)
  let pLTop : nerve NatTower.{u + 2} ⟶ LTop.{u} :=
    Subcomplex.lift (nerveMap baseF ≫ ordinaryToSimplicialNerve _) hBaseLe
  obtain ⟨cLim, hcLimBase, hcLim⟩ := admitsSmallLimitsOfSize_LTop.{u} pLTop
  have hcLimCat : IsLimitDiagram (cLim ≫ LTop.{u}.ι) :=
    preservesSmallLimitsOfSize_LTop_ι.{u} cLim hcLim
  let cStrict : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ largeCatInfinity.{u} :=
    strictTowerCone E hQ (limit.cone E) hLimQ
  have hcStrictLim : IsLimitDiagram cStrict :=
    isLimitDiagram_strictTower_largeCatInfinity E hQ hFib (limit.isLimit E)
  have hBaseEq : simplicialLeftConeDiagram.app _ ≫ (cLim ≫ LTop.{u}.ι) =
      pLTop ≫ LTop.{u}.ι := by
    rw [← Category.assoc, hcLimBase]
  have hStrictBase : simplicialLeftConeDiagram.app _ ≫ cStrict = pLTop ≫ LTop.{u}.ι :=
    (strictTowerCone_base_eq E hQ (limit.cone E) hLimQ).trans (Subcomplex.lift_ι _ _).symm
  let pCat := pLTop ≫ LTop.{u}.ι
  let : (simplicialOvercategory pCat).Quasicategory := quasicategory_simplicialOvercategory pCat
  let vLim := (simplicialOvercategoryVertexEquiv pCat).symm ⟨cLim ≫ LTop.{u}.ι, hBaseEq⟩
  let vStrict := (simplicialOvercategoryVertexEquiv pCat).symm ⟨cStrict, hStrictBase⟩
  have hStrictFin : IsFinal (simplicialOvercategory pCat) vStrict :=
    (isInfinityLimit_iff_isLimitDiagram pCat vStrict).2 (by
      dsimp only [vStrict]; rw [Equiv.apply_symm_apply]; exact hcStrictLim)
  obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hStrictFin).isTerminal_homotopyCategory
  obtain ⟨eCone, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (hTerm.from (HomotopyCategory.mk vLim))
  have heIsoApex : IsIso (homMk (eCone.map (simplicialOvercategoryProjection pCat))) :=
    (isLimitDiagram_iff_isIso_coneEdge_local hBaseEq hStrictBase hcStrictLim eCone).1 hcLimCat
  let eApex : Edge ((cLim ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _))
      (cStrict.app (op ⦋0⦌) (simplicialLeftConeVertex _)) :=
    Edge.mk (eCone.map (simplicialOvercategoryProjection pCat)).edge
      ((eCone.map (simplicialOvercategoryProjection pCat)).src_eq.trans
        (simplicialOvercategoryProjection_vertex hBaseEq))
      ((eCone.map (simplicialOvercategoryProjection pCat)).tgt_eq.trans
        (simplicialOvercategoryProjection_vertex hStrictBase))
  have heApexIso : IsIso (homMk eApex) :=
    isIso_homMk_of_edge_eq' (eCone.map (simplicialOvercategoryProjection pCat)) eApex rfl heIsoApex
  let DLim : SmallQuasicategory.{u + 1} :=
    catInfinity.vertexEquiv ((cLim ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _))
  let : DLim.1.Quasicategory := DLim.2
  have hDLimTop : IsInfinityTopos.{u, u + 1} DLim.1 :=
    (mem_LTop_vertex_iff _).1 (cLim.app (op ⦋0⦌) (simplicialLeftConeVertex _)).property
  have hTgtEq : catInfinity.vertexEquiv (cStrict.app (op ⦋0⦌) (simplicialLeftConeVertex _)) =
      ⟨limit E, hLimQ⟩ := by
    rw [strictTowerCone_apex_eq, Equiv.apply_symm_apply]; rfl
  let u : DLim.1 ⟶ limit E :=
    LeftExactInfinityCategories.edgeFunctor eApex ≫ eqToHom (congrArg Subtype.val hTgtEq)
  have huCat : SSet.categoricalEquivalences u := by
    have heF : SSet.categoricalEquivalences (LeftExactInfinityCategories.edgeFunctor eApex) := by
      refine (isIso_homMk_catInfinity_iff_categoricalEquivalences
        (LeftExactInfinityCategories.edgeFunctor eApex)).1 ?_
      exact isIso_homMk_of_edge_eq' eApex _ (yonedaEquiv_edgeEquiv_symm_edgeFunctor eApex).symm
        heApexIso
    exact SSet.categoricalEquivalences.comp_mem _ _ heF (SSet.categoricalEquivalences.of_isIso _)
  have hTopLim : IsInfinityTopos.{u, u + 1} (limit E) :=
    isInfinityTopos_of_categoricalEquivalence huCat hDLimTop
  refine ⟨hTopLim, fun m ↦ ?_⟩
  let km : (nerve NatTower.{u + 2}) _⦋0⦌ := nerveEquiv.symm (towerStage m)
  have hTri := overcategory_edge_leg_triangle hBaseEq hStrictBase eCone km
  dsimp only at hTri
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hTri
  have hHom := LeftExactInfinityCategories.areHomotopic_edgeFunctor_of_compStruct t
  -- Identify the leg of `cStrict` at `km` with `limit.π E (towerStage m)` up to `eqToHom`
  have hStageEq : catInfinity.vertexEquiv (pCat.app (op ⦋0⦌) km) =
      ⟨E.obj (towerStage m), hQ m⟩ := by
    have h1 : pCat.app (op ⦋0⦌) km =
        (nerveMap baseF ≫ ordinaryToSimplicialNerve _).app (op ⦋0⦌) km :=
      ConcreteCategory.congr_hom (congr_app (Subcomplex.lift_ι _ _) (op ⦋0⦌)) km
    rw [h1]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap baseF).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  let legLim : Edge ((cLim ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _))
      (pCat.app (op ⦋0⦌) km) :=
    Edge.mk (leftConeLegEdge (cLim ≫ LTop.{u}.ι) km).edge (leftConeLegEdge _ km).src_eq
      ((leftConeLegEdge _ km).tgt_eq.trans
        (ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) km))
  let legStrict : Edge (cStrict.app (op ⦋0⦌) (simplicialLeftConeVertex _)) (pCat.app (op ⦋0⦌) km) :=
    Edge.mk (leftConeLegEdge cStrict km).edge (leftConeLegEdge _ km).src_eq
      ((leftConeLegEdge _ km).tgt_eq.trans
        (ConcreteCategory.congr_hom (congr_app hStrictBase (op ⦋0⦌)) km))
  have hLegLimLTop : IsLTopMorphism.{u} (LeftExactInfinityCategories.edgeFunctor legLim) := by
    have hMem : legLim.edge ∈ LTop.{u}.obj (op ⦋1⦌) := by
      change (leftConeLegEdge (cLim ≫ LTop.{u}.ι) km).edge ∈ LTop.{u}.obj (op ⦋1⦌)
      have hEq : (leftConeLegEdge (cLim ≫ LTop.{u}.ι) km).edge =
          LTop.{u}.ι.app (op ⦋1⦌) (leftConeLegEdge cLim km).edge := rfl
      rw [hEq]
      exact (leftConeLegEdge cLim km).edge.property
    have hLTop := ((mem_LTop_edge_iff legLim.edge).1 hMem).2.2
    have hAux : ∀ {x y : (largeCatInfinity.{u}) _⦋0⦌} (e : Edge x y),
        IsLTopMorphism.{u} (catInfinityOneSimplexFunctor e.edge) →
        IsLTopMorphism.{u} (LeftExactInfinityCategories.edgeFunctor e) := by
      rintro x y ⟨e, rfl, rfl⟩ h; exact h
    exact hAux legLim hLTop
  have hLegStrictEq : eqToHom (congrArg Subtype.val hTgtEq.symm) ≫
      LeftExactInfinityCategories.edgeFunctor legStrict ≫
      eqToHom (congrArg Subtype.val hStageEq) = limit.π E (towerStage m) :=
    eqToHom_edgeFunctor_eqToHom legStrict hTgtEq hStageEq (limit.π E (towerStage m))
      (strictTowerCone_leg_eq E hQ (limit.cone E) hLimQ m)
  have hUComp : AreHomotopic (u ≫ limit.π E (towerStage m))
      (LeftExactInfinityCategories.edgeFunctor legLim ≫ eqToHom (congrArg Subtype.val hStageEq)) := by
    have h1 : u ≫ limit.π E (towerStage m) =
        (LeftExactInfinityCategories.edgeFunctor eApex ≫
          LeftExactInfinityCategories.edgeFunctor legStrict) ≫
          eqToHom (congrArg Subtype.val hStageEq) := by
      dsimp only [u]
      rw [← hLegStrictEq, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [h1]
    exact hHom.symm.comp_right (eqToHom (congrArg Subtype.val hStageEq))
  let : (E.obj (towerStage m)).Quasicategory := hQ m
  refine (isLTopMorphism_comp_iff_of_categoricalEquivalence_left huCat _).1 ?_
  exact (isLTopMorphism_iff_of_areHomotopic hUComp).2
    (hLegLimLTop.comp (isLTopMorphism_of_categoricalEquivalence
      (SSet.categoricalEquivalences.of_isIso _)))

/-- Recursive rectification of the stagewise pullbacks `sheafPullback (stageIncl A m) ≫ w m`
into a strict cone over `strictSheafTower A hA`. -/
private structure RectifiedPullbackStage {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (m : ℕ) where
  leg : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
    (strictSheafTower A hA).obj (towerStage m)
  homotopic : AreHomotopic leg
    (sheafPullback (stageIncl A m) ≫ (strictSheafStageRec A hA m).equiv)

private theorem exists_rectifiedPullbackStep {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (m : ℕ)
    (prev : RectifiedPullbackStage A hA m) :
    ∃ next : RectifiedPullbackStage A hA (m + 1),
      next.leg ≫ (strictSheafTower A hA).map (natTowerStep m) = prev.leg := by
  let E := strictSheafTower A hA
  let ShX : SSet.{u + 1} := (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
  let : (E.obj (towerStage m)).Quasicategory := (strictSheafStageRec A hA m).quasicategory
  let : (E.obj (towerStage (m + 1))).Quasicategory := (strictSheafStageRec A hA (m + 1)).quasicategory
  let : ((ihom ShX).obj (E.obj (towerStage m))).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom ShX).obj (E.obj (towerStage (m + 1)))).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let p : E.obj (towerStage (m + 1)) ⟶ E.obj (towerStage m) := E.map (natTowerStep m)
  have hpFib : SSet.categoricalFibrations p := by
    dsimp only [p, E]; rw [strictSheafTower_map_step]
    exact strictSheafStepMap_categoricalFibrations A hA m
  have hpIso : quasicategoryIsofibrations p :=
    (categoricalFibrations_iff_quasicategoryIsofibrations p).1 hpFib
  have hIhomFib : SSet.categoricalFibrations ((ihom ShX).map p) :=
    categoricalFibrations_of_quasicategoryIsofibrations (isofibration_ihomMap hpIso ShX)
  let raw : ShX ⟶ E.obj (towerStage (m + 1)) :=
    sheafPullback (stageIncl A (m + 1)) ≫ (strictSheafStageRec A hA (m + 1)).equiv
  have hCompRaw : AreHomotopic (raw ≫ p) prev.leg := by
    have h1 : AreHomotopic (raw ≫ p)
        (sheafPullback (stageIncl A (m + 1)) ≫ sheafPullback (stageStepIncl hA m) ≫
          (strictSheafStageRec A hA m).equiv) := by
      dsimp only [raw, p, E]
      rw [strictSheafTower_map_step, Category.assoc, strictSheafStepMap_fac A hA m]
      exact .refl _
    have h2 : AreHomotopic
        (sheafPullback (stageIncl A (m + 1)) ≫ sheafPullback (stageStepIncl hA m))
        (sheafPullback (stageIncl A m)) := by
      have hEq : (stageIncl A (m + 1)).comp (stageStepIncl hA m) = stageIncl A m := rfl
      exact hEq ▸ (areHomotopic_sheafPullback_comp (stageStepIncl hA m)
        (stageIncl A (m + 1))).symm
    have h3 : AreHomotopic
        (sheafPullback (stageIncl A (m + 1)) ≫ sheafPullback (stageStepIncl hA m) ≫
          (strictSheafStageRec A hA m).equiv)
        (sheafPullback (stageIncl A m) ≫ (strictSheafStageRec A hA m).equiv) := by
      rw [← Category.assoc]
      exact h2.comp_right _
    exact h1.trans (h3.trans prev.homotopic.symm)
  obtain ⟨α⟩ := hCompRaw
  have hPost (f : ShX ⟶ E.obj (towerStage (m + 1))) :
      ((ihom ShX).map p).app (op ⦋0⦌) (functionSpaceVertexEquiv ShX _ f) =
        functionSpaceVertexEquiv ShX _ (f ≫ p) := by
    apply (functionSpaceVertexEquiv ShX _).symm.injective
    rw [Equiv.symm_apply_apply]
    have hY : SSet.yonedaEquiv.symm (((ihom ShX).map p).app (op ⦋0⦌)
          (functionSpaceVertexEquiv ShX _ f)) =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv ShX _ f) ≫ (ihom ShX).map p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change CartesianMonoidalCategory.lift (𝟙 ShX) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        uncurry (SSet.yonedaEquiv.symm (((ihom ShX).map p).app (op ⦋0⦌)
          (functionSpaceVertexEquiv ShX _ f))) = f ≫ p
    rw [hY, uncurry_natural_right, ← Category.assoc]
    exact congrArg (· ≫ p) (Equiv.symm_apply_apply (functionSpaceVertexEquiv ShX _) f)
  have hα' : HomotopyCategory.mk (((ihom ShX).map p).app (op ⦋0⦌)
      (functionSpaceVertexEquiv ShX _ raw)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv ShX _ prev.leg) :=
    eqToIso (congrArg HomotopyCategory.mk (hPost raw)) ≪≫ α
  obtain ⟨vNext, hvProj, ⟨β⟩⟩ := exists_isIso_lift_of_categoricalFibrations ((ihom ShX).map p)
    hIhomFib (functionSpaceVertexEquiv ShX _ raw) (functionSpaceVertexEquiv ShX _ prev.leg) hα'
  let nextLeg : ShX ⟶ E.obj (towerStage (m + 1)) := (functionSpaceVertexEquiv ShX _).symm vNext
  have hvEq : functionSpaceVertexEquiv ShX _ nextLeg = vNext := Equiv.apply_symm_apply _ _
  have hHomNext : AreHomotopic nextLeg raw := ⟨(eqToIso (congrArg HomotopyCategory.mk hvEq) ≪≫ β.symm)⟩
  have hStrict : nextLeg ≫ p = prev.leg := by
    apply (functionSpaceVertexEquiv ShX _).injective
    exact (hPost nextLeg).symm.trans (by rw [hvEq]; exact hvProj)
  exact ⟨⟨nextLeg, hHomNext⟩, hStrict⟩

private noncomputable def rectifiedStage {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) : (m : ℕ) → RectifiedPullbackStage A hA m :=
  fun m ↦ Nat.rec
    ⟨sheafPullback (stageIncl A 0) ≫ (strictSheafStageRec A hA 0).equiv, .refl _⟩
    (fun k prev ↦ (exists_rectifiedPullbackStep A hA k prev).choose) m

private theorem rectifiedStage_step {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (m : ℕ) :
    (rectifiedStage A hA (m + 1)).leg ≫ (strictSheafTower A hA).map (natTowerStep m) =
      (rectifiedStage A hA m).leg :=
  (exists_rectifiedPullbackStep A hA m (rectifiedStage A hA m)).choose_spec

/-- The strict cone in `SSet.{u + 1}` with apex `Shv(ULift X)` over `strictSheafTower A hA`
whose `m`-th leg is homotopic to `sheafPullback (stageIncl A m) ≫ w m`. -/
private noncomputable def rectifiedExhaustionCone {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) : Cone (strictSheafTower A hA) where
  pt := (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
  π :=
    { app a := (rectifiedStage A hA a.unop.down).leg
      naturality {a b} f := by
        change 𝟙 _ ≫ (rectifiedStage A hA b.unop.down).leg =
          (rectifiedStage A hA a.unop.down).leg ≫ (strictSheafTower A hA).map f
        rw [Category.id_comp]
        have hle : b.unop.down ≤ a.unop.down := ULift.up_le.1 (leOfHom f.unop)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        revert a f
        induction k with
        | zero =>
          intro a f _ hk
          have ha : a = b := Opposite.unop_injective (ULift.ext (by omega))
          subst ha
          have hf : f = 𝟙 a := Subsingleton.elim _ _
          rw [hf, CategoryTheory.Functor.map_id, Category.comp_id]
        | succ k ih =>
          intro a f _ hk
          have ha : a = towerStage (b.unop.down + k + 1) :=
            Opposite.unop_injective (ULift.ext (by omega))
          subst ha
          let mid : NatTower.{u + 1} := towerStage (b.unop.down + k)
          let g1 : towerStage (b.unop.down + k + 1) ⟶ mid := natTowerStep (b.unop.down + k)
          let g2 : mid ⟶ b :=
            (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (Nat.le_add_right _ _))).op
          have hcomp : f = g1 ≫ g2 := Subsingleton.elim _ _
          rw [hcomp, CategoryTheory.Functor.map_comp, ← Category.assoc,
            rectifiedStage_step A hA (b.unop.down + k)]
          exact ih g2 (Nat.le_add_right _ _) rfl }

/-- **The strict `LTop.{u}` left cone** for any monotone sequence `A : ℕ → Set X`, with apex
`Shv(ULift X)`, stages `E_m ≃ Shv(ULift (A m))` forming the categorical-fibration tower
`strictSheafTower A hA`, and cone legs homotopic to `sheafPullback (stageIncl A m) ≫ w m`. -/
def strictClosedExhaustionLTopCone {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) :
    simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u} :=
  let E := strictSheafTower A hA
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hA n).quasicategory
  let hPtQ : (rectifiedExhaustionCone A hA).pt.Quasicategory :=
    fullSubcategory_quasicategory _
  nerveLeftCone towerConeInPoset.{u + 2} ≫
    Subcomplex.lift
      (nerveMap (strictTowerPosetFunctor E hQ (rectifiedExhaustionCone A hA) hPtQ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
      (range_nerveMap_le_LTop _
        (fun x ↦ match x with
          | .apex => isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)
          | .stage n => isInfinityTopos_strictSheafTower_obj A hA n.down)
        (fun {a b} f ↦ by
          refine ⟨strictTowerPosetMap E hQ (rectifiedExhaustionCone A hA) hPtQ (leOfHom f),
            rfl, ?_⟩
          cases a with
          | apex =>
            cases b with
            | apex => exact isLTopMorphism_id _
            | stage n =>
              let : (E.obj (towerStage n.down)).Quasicategory := hQ n.down
              exact (isLTopMorphism_iff_of_areHomotopic (rectifiedStage A hA n.down).homotopic).2
                ((isLTopMorphism_sheafPullback (stageIncl A n.down)).comp
                  (isLTopMorphism_of_categoricalEquivalence (strictSheafStageRec A hA n.down).isEquiv))
          | stage m =>
            cases b with
            | apex => exact False.elim (leOfHom f)
            | stage n => exact isLTopMorphism_strictSheafTower_map A hA _))

/-- **The dual `rTop.{u}` right cocone** obtained by transporting `strictClosedExhaustionLTopCone`
along the global antiequivalence `lTopToRTopOp.{u} : LTop.{u} ⟶ (rTop.{u}).op` (HTT 6.3.1.8). -/
def strictClosedExhaustionRTopCocone {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) :
    simplicialRightCone (nerve NatTower.{u + 2}).op ⟶ rTop.{u} :=
  oppositeLimitConeDiagram (strictClosedExhaustionLTopCone A hA ≫ lTopToRTopOp.{u}) ≫
    opFunctorCompOpFunctorIso.hom.app rTop.{u}

theorem isColimitDiagram_strictClosedExhaustionRTopCocone_iff
    {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) (hA : Monotone A) :
    IsColimitDiagram (strictClosedExhaustionRTopCocone A hA) ↔
      IsLimitDiagram (strictClosedExhaustionLTopCone A hA) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj (rTop.{u} : SSet.{u + 2})).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 2}).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    inferInstanceAs (rTop.{u} : SSet.{u + 2}).Quasicategory
  rw [strictClosedExhaustionRTopCocone,
    isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (opFunctorCompOpFunctorIso.hom.app rTop.{u})),
    ← isLimitDiagram_iff_isColimitDiagram_opposite,
    isLimitDiagram_comp_iff_of_categoricalEquivalences
      isCategoricalEquivalence_lTopToRTopOp.categoricalEquivalences]

/-- Helper: an `LTop`-cone over `pLTop` whose image in `largeCatInfinity.{u}` is a limit diagram
is already a limit diagram in `LTop.{u}`. -/
private theorem isLimitDiagram_LTop_of_isLimitDiagram_ι {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u} K] (c : simplicialLeftCone K ⟶ LTop.{u})
    (hcCat : IsLimitDiagram (c ≫ LTop.{u}.ι)) :
    IsLimitDiagram c := by
  let pLTop : K ⟶ LTop.{u} := simplicialLeftConeDiagram.app K ≫ c
  obtain ⟨q0, hq0Base, hq0Lim⟩ := admitsSmallLimitsOfSize_LTop.{u} pLTop
  have hq0Cat : IsLimitDiagram (q0 ≫ LTop.{u}.ι) :=
    preservesSmallLimitsOfSize_LTop_ι.{u} q0 hq0Lim
  let : (simplicialOvercategory pLTop).Quasicategory := quasicategory_simplicialOvercategory pLTop
  let v0 := (simplicialOvercategoryVertexEquiv pLTop).symm ⟨q0, hq0Base⟩
  let vLim := (simplicialOvercategoryVertexEquiv pLTop).symm ⟨c, rfl⟩
  have hv0Fin : IsFinal (simplicialOvercategory pLTop) v0 :=
    (isInfinityLimit_iff_isLimitDiagram pLTop v0).2 (by
      dsimp only [v0]; rw [Equiv.apply_symm_apply]; exact hq0Lim)
  obtain ⟨hTerm0⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv0Fin).isTerminal_homotopyCategory
  obtain ⟨e0, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (hTerm0.from (HomotopyCategory.mk vLim))
  let pCat := pLTop ≫ LTop.{u}.ι
  have hBase0Cat : simplicialLeftConeDiagram.app K ≫ (q0 ≫ LTop.{u}.ι) = pCat := by
    rw [← Category.assoc, hq0Base]
  have hBaseLCat : simplicialLeftConeDiagram.app K ≫ (c ≫ LTop.{u}.ι) = pCat := by
    rw [← Category.assoc]
  let e0Cat := e0.map (simplicialOvercategoryPostcomp pLTop LTop.{u}.ι)
  let e0Cat' : (simplicialOvercategory pCat).Edge
      ((simplicialOvercategoryVertexEquiv pCat).symm ⟨c ≫ LTop.{u}.ι, hBaseLCat⟩)
      ((simplicialOvercategoryVertexEquiv pCat).symm ⟨q0 ≫ LTop.{u}.ι, hBase0Cat⟩) :=
    Edge.mk e0Cat.edge
      (e0Cat.src_eq.trans (simplicialOvercategoryPostcomp_vertex LTop.{u}.ι rfl))
      (e0Cat.tgt_eq.trans (simplicialOvercategoryPostcomp_vertex LTop.{u}.ι hq0Base))
  have hIsoCat := (isLimitDiagram_iff_isIso_coneEdge_local hBaseLCat hBase0Cat hq0Cat e0Cat').1 hcCat
  have hEdgeEq : (e0Cat'.map (simplicialOvercategoryProjection pCat)).edge =
      ((e0.map (simplicialOvercategoryProjection pLTop)).map LTop.{u}.ι).edge :=
    ConcreteCategory.congr_hom
      (congr_app (simplicialOvercategoryPostcomp_comp_projection pLTop LTop.{u}.ι) (op ⦋1⦌)) e0.edge
  have hPost0 : IsIso (homMk ((e0.map (simplicialOvercategoryProjection pLTop)).map LTop.{u}.ι)) :=
    isIso_homMk_of_edge_eq' _ _ hEdgeEq hIsoCat
  have hLTopIso : IsIso (homMk (e0.map (simplicialOvercategoryProjection pLTop))) := by
    let eRaw := (e0.map (simplicialOvercategoryProjection pLTop)).edge
    obtain ⟨hSrcTop, hTgtTop, _⟩ := (mem_LTop_edge_iff eRaw.val).1 eRaw.property
    let C0 := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eRaw.val)
    let D0 := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eRaw.val)
    let f0 := catInfinityOneSimplexFunctor eRaw.val
    have hf0Eq : LTop.{u}.ι.app (op ⦋1⦌) eRaw =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv C0 D0).symm f0).val := by
      change eRaw.val = SSet.yonedaEquiv ((catInfinity.edgeEquiv C0 D0).symm
        (catInfinity.edgeEquiv C0 D0 (coherentEdgeOfSimplex eRaw.val))).val
      rw [Equiv.symm_apply_apply]; exact (Equiv.apply_symm_apply _ _).symm
    have hf0Cat : SSet.categoricalEquivalences f0 :=
      (isIso_homMk_catInfinity_iff_categoricalEquivalences f0).1
        (isIso_homMk_of_edge_eq' ((e0.map (simplicialOvercategoryProjection pLTop)).map LTop.{u}.ι)
          _ hf0Eq hPost0)
    have hIso' := isIso_LTop_edge_of_categoricalEquivalence hSrcTop hTgtTop hf0Cat eRaw hf0Eq
    exact isIso_homMk_of_edge_eq' (Edge.mk' eRaw) (e0.map (simplicialOvercategoryProjection pLTop)) rfl hIso'
  exact (isLimitDiagram_iff_isIso_coneEdge_local rfl hq0Base hq0Lim e0).2 hLTopIso

set_option maxHeartbeats 400000 in
/-- **Existence of the strict-tower comparison geometric morphism.**
For any monotone sequence `A : ℕ → Set X` in a small topological space `X`, the strict categorical-
fibration tower `E := strictSheafTower A hA` has an ∞-topos strict limit `limit E` equipped with
a geometric morphism `φ : limit E → Shv(ULift X)` whose inverse image `φ^*` commutes up to
homotopy with the stage projections `limit.π E (towerStage m)` and detects limit/colimit descent
of `strictClosedExhaustionLTopCone A hA` in `LTop.{u}`, `largeCatInfinity.{u}`, and `rTop.{u}`. -/
private theorem exists_strictTowerGeometricMorphism {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) :
    let E := strictSheafTower A hA
    letI : (limit E).Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower E
      (fun n ↦ (strictSheafStageRec A hA n).quasicategory)
      (fun n ↦ by rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hA n)
      (limit.isLimit E)
    ∃ (φ : GeometricMorphism.{u, u + 1} (limit E)
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ limit.π E (towerStage m))
        (sheafPullback (stageIncl A m) ≫ (strictSheafStageRec A hA m).equiv)) ∧
      (IsLimitDiagram (strictClosedExhaustionLTopCone A hA) ↔
        SSet.categoricalEquivalences φ.inverseImage) ∧
      (IsLimitDiagram (strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι) ↔
        SSet.categoricalEquivalences φ.inverseImage) ∧
      (IsColimitDiagram (strictClosedExhaustionRTopCocone A hA) ↔
        SSet.categoricalEquivalences φ.inverseImage) := by
  let E := strictSheafTower A hA
  have hQ (n : ℕ) : (E.obj (towerStage n)).Quasicategory :=
    (strictSheafStageRec A hA n).quasicategory
  have hFib (n : ℕ) : SSet.categoricalFibrations (E.map (natTowerStep n)) := by
    rw [strictSheafTower_map_step]; exact strictSheafStepMap_categoricalFibrations A hA n
  let hLimQ : (limit E).Quasicategory :=
    quasicategory_of_isLimit_categoricalFibrationTower E hQ hFib (limit.isLimit E)
  let : (limit E).Quasicategory := hLimQ
  let hPtXQ : (rectifiedExhaustionCone A hA).pt.Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨hTopLim, hPiLTop⟩ := isInfinityTopos_and_isLTopMorphism_limit_strictSheafTower A hA
  -- Lift the strict limit cone `strictTowerCone E hQ (limit.cone E) _` into `LTop.{u}`!
  let cLimLTop : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u} :=
    nerveLeftCone towerConeInPoset.{u + 2} ≫
      Subcomplex.lift
        (nerveMap (strictTowerPosetFunctor E hQ (limit.cone E) hLimQ) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (range_nerveMap_le_LTop _
          (fun x ↦ match x with
            | .apex => hTopLim
            | .stage n => isInfinityTopos_strictSheafTower_obj A hA n.down)
          (fun {a b} f ↦ by
            refine ⟨strictTowerPosetMap E hQ (limit.cone E) hLimQ (leOfHom f), rfl, ?_⟩
            cases a with
            | apex =>
              cases b with
              | apex => exact isLTopMorphism_id _
              | stage n => exact hPiLTop n.down
            | stage m =>
              cases b with
              | apex => exact False.elim (leOfHom f)
              | stage n => exact isLTopMorphism_strictSheafTower_map A hA _))
  have hcLimLTop_ι : cLimLTop ≫ LTop.{u}.ι = strictTowerCone E hQ (limit.cone E) hLimQ := by
    dsimp only [cLimLTop]; rw [Category.assoc, Subcomplex.lift_ι]; rfl
  have hcStrictX_ι : strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι =
      strictTowerCone E hQ (rectifiedExhaustionCone A hA) hPtXQ := by
    dsimp only [strictClosedExhaustionLTopCone]; rw [Category.assoc, Subcomplex.lift_ι]; rfl
  let pLTop : nerve NatTower.{u + 2} ⟶ LTop.{u} :=
    simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫ cLimLTop
  have hBaseX : simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫
      strictClosedExhaustionLTopCone A hA = pLTop := by
    apply (cancel_mono LTop.{u}.ι).1
    dsimp only [pLTop]
    rw [Category.assoc, hcStrictX_ι, strictTowerCone_base_eq, Category.assoc, hcLimLTop_ι,
      strictTowerCone_base_eq, strictTowerBaseFunctor_eq E hQ _ _ hPtXQ hLimQ]
  have hcLimCat : IsLimitDiagram (cLimLTop ≫ LTop.{u}.ι) := by
    rw [hcLimLTop_ι]
    exact isLimitDiagram_strictTower_largeCatInfinity E hQ hFib (limit.isLimit E)
  have hcLimLTop : IsLimitDiagram cLimLTop :=
    isLimitDiagram_LTop_of_isLimitDiagram_ι cLimLTop hcLimCat
  -- Extract the universal cone morphism `eCone : strictClosedExhaustionLTopCone ⟶ cLimLTop` in `LTop.{u}`!
  let : (simplicialOvercategory pLTop).Quasicategory := quasicategory_simplicialOvercategory pLTop
  let vX := (simplicialOvercategoryVertexEquiv pLTop).symm
    ⟨strictClosedExhaustionLTopCone A hA, hBaseX⟩
  let vLim := (simplicialOvercategoryVertexEquiv pLTop).symm ⟨cLimLTop, rfl⟩
  have hvLimFin : IsFinal (simplicialOvercategory pLTop) vLim :=
    (isInfinityLimit_iff_isLimitDiagram pLTop vLim).2 (by
      dsimp only [vLim]; rw [Equiv.apply_symm_apply]; exact hcLimLTop)
  obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hvLimFin).isTerminal_homotopyCategory
  obtain ⟨eCone, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (hTerm.from (HomotopyCategory.mk vX))
  let eLTop := eCone.map (simplicialOvercategoryProjection pLTop)
  let pCat := pLTop ≫ LTop.{u}.ι
  have hBaseXCat : simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫
      (strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι) = pCat := by
    rw [← Category.assoc, hBaseX]
  have hBaseLCat : simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫
      (cLimLTop ≫ LTop.{u}.ι) = pCat := by
    rw [← Category.assoc]
  let eConeCat := eCone.map (simplicialOvercategoryPostcomp pLTop LTop.{u}.ι)
  let eConeCat' : (simplicialOvercategory pCat).Edge
      ((simplicialOvercategoryVertexEquiv pCat).symm
        ⟨strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι, hBaseXCat⟩)
      ((simplicialOvercategoryVertexEquiv pCat).symm ⟨cLimLTop ≫ LTop.{u}.ι, hBaseLCat⟩) :=
    Edge.mk eConeCat.edge
      (eConeCat.src_eq.trans (simplicialOvercategoryPostcomp_vertex LTop.{u}.ι hBaseX))
      (eConeCat.tgt_eq.trans (simplicialOvercategoryPostcomp_vertex LTop.{u}.ι rfl))
  have hProjEdgeEq : (eConeCat'.map (simplicialOvercategoryProjection pCat)).edge =
      (eLTop.map LTop.{u}.ι).edge :=
    ConcreteCategory.congr_hom
      (congr_app (simplicialOvercategoryPostcomp_comp_projection pLTop LTop.{u}.ι) (op ⦋1⦌)) eCone.edge
  let eApex : Edge ((strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι).app (op ⦋0⦌)
        (simplicialLeftConeVertex _))
      ((cLimLTop ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _)) :=
    Edge.mk (eConeCat'.map (simplicialOvercategoryProjection pCat)).edge
      ((eConeCat'.map (simplicialOvercategoryProjection pCat)).src_eq.trans
        (simplicialOvercategoryProjection_vertex hBaseXCat))
      ((eConeCat'.map (simplicialOvercategoryProjection pCat)).tgt_eq.trans
        (simplicialOvercategoryProjection_vertex hBaseLCat))
  have hSrcV : catInfinity.vertexEquiv
      ((strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _)) =
      ⟨(sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}), hPtXQ⟩ := by
    rw [hcStrictX_ι, strictTowerCone_apex_eq, Equiv.apply_symm_apply]; rfl
  have hTgtV : catInfinity.vertexEquiv
      ((cLimLTop ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _)) =
      ⟨limit E, hLimQ⟩ := by
    rw [hcLimLTop_ι, strictTowerCone_apex_eq, Equiv.apply_symm_apply]; rfl
  let L : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶ limit E :=
    eqToHom (congrArg Subtype.val hSrcV.symm) ≫ LeftExactInfinityCategories.edgeFunctor eApex ≫
      eqToHom (congrArg Subtype.val hTgtV)
  have hLTop_eApex : IsLTopMorphism.{u} (LeftExactInfinityCategories.edgeFunctor eApex) := by
    have hMem : eApex.edge ∈ LTop.{u}.obj (op ⦋1⦌) := by
      change (eConeCat'.map (simplicialOvercategoryProjection pCat)).edge ∈ LTop.{u}.obj (op ⦋1⦌)
      rw [hProjEdgeEq]; exact eLTop.edge.property
    have hAux : ∀ {x y : (largeCatInfinity.{u}) _⦋0⦌} (e : Edge x y),
        IsLTopMorphism.{u} (catInfinityOneSimplexFunctor e.edge) →
        IsLTopMorphism.{u} (LeftExactInfinityCategories.edgeFunctor e) := by
      rintro x y ⟨e, rfl, rfl⟩ h; exact h
    exact hAux eApex ((mem_LTop_edge_iff eApex.edge).1 hMem).2.2
  have hLLTop : IsLTopMorphism.{u} L :=
    (isLTopMorphism_of_categoricalEquivalence (SSet.categoricalEquivalences.of_isIso _)).comp
      (hLTop_eApex.comp
        (isLTopMorphism_of_categoricalEquivalence (SSet.categoricalEquivalences.of_isIso _)))
  have hTopX : IsInfinityTopos.{u, u + 1} (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
    isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)
  obtain ⟨R, hLR⟩ := PresentableAdjointFunctor.exists_rightAdjoint_of_preservesSmallColimits_inAmbient.{u, u + 1}
    L (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hTopX)
    (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hTopLim) hLLTop.1
  have hLex : IsLeftExact L :=
    (isLeftExact_iff_preservesFiniteLimits hTopX.exists_finiteLimitDiagram L).2
      fun K _ c hc ↦ hLLTop.2 K c hc
  let φ : GeometricMorphism.{u, u + 1} (limit E)
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
    { sourceTopos := hTopLim
      targetTopos := hTopX
      pushforward := R
      inverseImage := L
      adjunction := hLR
      leftExact := hLex }
  have hCatIff : IsIso (homMk (eLTop.map LTop.{u}.ι)) ↔ SSet.categoricalEquivalences L := by
    have hEApexEq : SSet.yonedaEquiv
        ((catInfinity.edgeEquiv _ _).symm (LeftExactInfinityCategories.edgeFunctor eApex)).val =
        (eLTop.map LTop.{u}.ι).edge :=
      (yonedaEquiv_edgeEquiv_symm_edgeFunctor eApex).trans hProjEdgeEq
    have hIsoApex : IsIso (homMk (eLTop.map LTop.{u}.ι)) ↔
        SSet.categoricalEquivalences (LeftExactInfinityCategories.edgeFunctor eApex) := by
      rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences
        (LeftExactInfinityCategories.edgeFunctor eApex)]
      exact ⟨fun h ↦ isIso_homMk_of_edge_eq' (eLTop.map LTop.{u}.ι) _ hEApexEq.symm h,
        fun h ↦ isIso_homMk_of_edge_eq'
          (Edge.mk' (SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm
            (LeftExactInfinityCategories.edgeFunctor eApex)).val))
          (eLTop.map LTop.{u}.ι) hEApexEq h⟩
    rw [hIsoApex]
    constructor
    · intro h
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
    · intro h
      have hBack : LeftExactInfinityCategories.edgeFunctor eApex =
          eqToHom (congrArg Subtype.val hSrcV) ≫ L ≫ eqToHom (congrArg Subtype.val hTgtV.symm) := by
        dsimp only [L]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      rw [hBack]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
  have hLTopIff : IsIso (homMk eLTop) ↔ SSet.categoricalEquivalences L := by
    constructor
    · intro h
      refine hCatIff.1 ?_
      have hMap := (mapHomotopyCategory LTop.{u}.ι).map_isIso (homMk eLTop)
      rwa [mapHomotopyCategory_map_homMk] at hMap
    · intro h
      have hPost := hCatIff.2 h
      have hMem := eLTop.edge.property
      obtain ⟨hSrcTop, hTgtTop, _⟩ := (mem_LTop_edge_iff eLTop.edge.val).1 hMem
      let C0 := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eLTop.edge.val)
      let D0 := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eLTop.edge.val)
      let f0 := catInfinityOneSimplexFunctor eLTop.edge.val
      have hf0Eq : LTop.{u}.ι.app (op ⦋1⦌) eLTop.edge =
          SSet.yonedaEquiv ((catInfinity.edgeEquiv C0 D0).symm f0).val := by
        change eLTop.edge.val = SSet.yonedaEquiv ((catInfinity.edgeEquiv C0 D0).symm
          (catInfinity.edgeEquiv C0 D0 (coherentEdgeOfSimplex eLTop.edge.val))).val
        rw [Equiv.symm_apply_apply]; exact (Equiv.apply_symm_apply _ _).symm
      have hf0Cat : SSet.categoricalEquivalences f0 :=
        (isIso_homMk_catInfinity_iff_categoricalEquivalences f0).1
          (isIso_homMk_of_edge_eq' (eLTop.map LTop.{u}.ι) _ hf0Eq hPost)
      have hIso' := isIso_LTop_edge_of_categoricalEquivalence hSrcTop hTgtTop hf0Cat eLTop.edge hf0Eq
      exact isIso_homMk_of_edge_eq' (Edge.mk' eLTop.edge) eLTop rfl hIso'
  have hLimLTop_iff : IsLimitDiagram (strictClosedExhaustionLTopCone A hA) ↔
      SSet.categoricalEquivalences L :=
    (isLimitDiagram_iff_isIso_coneEdge_local hBaseX rfl hcLimLTop eCone).trans hLTopIff
  have hLimCat_iff : IsLimitDiagram (strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι) ↔
      SSet.categoricalEquivalences L := by
    refine (isLimitDiagram_iff_isIso_coneEdge_local hBaseXCat hBaseLCat hcLimCat eConeCat').trans ?_
    exact ⟨fun h ↦ hCatIff.1 (isIso_homMk_of_edge_eq' _ _ hProjEdgeEq h),
      fun h ↦ isIso_homMk_of_edge_eq' _ _ hProjEdgeEq.symm (hCatIff.2 h)⟩
  refine ⟨φ, fun m ↦ ?_, hLimLTop_iff, hLimCat_iff,
    (isColimitDiagram_strictClosedExhaustionRTopCocone_iff A hA).trans hLimLTop_iff⟩
  -- Leg commutativity `L ≫ limit.π E (towerStage m) ≃ sheafPullback (stageIncl A m) ≫ w m`!
  let km : (nerve NatTower.{u + 2}) _⦋0⦌ := nerveEquiv.symm (towerStage m)
  have hTri := overcategory_edge_leg_triangle hBaseXCat hBaseLCat eConeCat' km
  dsimp only at hTri
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hTri
  have hHom := LeftExactInfinityCategories.areHomotopic_edgeFunctor_of_compStruct t
  have hStageEq : catInfinity.vertexEquiv (pCat.app (op ⦋0⦌) km) =
      ⟨E.obj (towerStage m), hQ m⟩ := by
    have h1 : pCat.app (op ⦋0⦌) km =
        (nerveMap (strictTowerBaseFunctor E hQ (limit.cone E) hLimQ) ≫
          ordinaryToSimplicialNerve _).app (op ⦋0⦌) km := by
      have hB : pCat = simplicialLeftConeDiagram.app _ ≫
          strictTowerCone E hQ (limit.cone E) hLimQ := by
        dsimp only [pCat, pLTop]; rw [Category.assoc, hcLimLTop_ι]
      rw [hB, strictTowerCone_base_eq]; rfl
    rw [h1]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj
        ((nerveMap (strictTowerBaseFunctor E hQ (limit.cone E) hLimQ)).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  let legX : Edge ((strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι).app (op ⦋0⦌)
        (simplicialLeftConeVertex _)) (pCat.app (op ⦋0⦌) km) :=
    Edge.mk (leftConeLegEdge (strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι) km).edge
      (leftConeLegEdge _ km).src_eq
      ((leftConeLegEdge _ km).tgt_eq.trans
        (ConcreteCategory.congr_hom (congr_app hBaseXCat (op ⦋0⦌)) km))
  let legL : Edge ((cLimLTop ≫ LTop.{u}.ι).app (op ⦋0⦌) (simplicialLeftConeVertex _))
      (pCat.app (op ⦋0⦌) km) :=
    Edge.mk (leftConeLegEdge (cLimLTop ≫ LTop.{u}.ι) km).edge (leftConeLegEdge _ km).src_eq
      ((leftConeLegEdge _ km).tgt_eq.trans
        (ConcreteCategory.congr_hom (congr_app hBaseLCat (op ⦋0⦌)) km))
  have hLegXEq : eqToHom (congrArg Subtype.val hSrcV.symm) ≫
      LeftExactInfinityCategories.edgeFunctor legX ≫
      eqToHom (congrArg Subtype.val hStageEq) = (rectifiedStage A hA m).leg :=
    eqToHom_edgeFunctor_eqToHom legX hSrcV hStageEq (rectifiedStage A hA m).leg
      (by
        change (leftConeLegEdge (strictClosedExhaustionLTopCone A hA ≫ LTop.{u}.ι) km).edge = _
        rw [hcStrictX_ι]
        exact strictTowerCone_leg_eq E hQ (rectifiedExhaustionCone A hA) hPtXQ m)
  have hLegLEq : eqToHom (congrArg Subtype.val hTgtV.symm) ≫
      LeftExactInfinityCategories.edgeFunctor legL ≫
      eqToHom (congrArg Subtype.val hStageEq) = limit.π E (towerStage m) :=
    eqToHom_edgeFunctor_eqToHom legL hTgtV hStageEq (limit.π E (towerStage m))
      (by
        change (leftConeLegEdge (cLimLTop ≫ LTop.{u}.ι) km).edge = _
        rw [hcLimLTop_ι]
        exact strictTowerCone_leg_eq E hQ (limit.cone E) hLimQ m)
  have hLComp : L ≫ limit.π E (towerStage m) =
      eqToHom (congrArg Subtype.val hSrcV.symm) ≫
        (LeftExactInfinityCategories.edgeFunctor eApex ≫
          LeftExactInfinityCategories.edgeFunctor legL) ≫
        eqToHom (congrArg Subtype.val hStageEq) := by
    have hEqId : eqToHom (congrArg Subtype.val hTgtV) ≫
        eqToHom (congrArg Subtype.val hTgtV.symm) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    dsimp only [L]
    rw [← hLegLEq]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg Subtype.val hTgtV)), hEqId, Category.id_comp]
  have hHomRect : AreHomotopic (L ≫ limit.π E (towerStage m)) (rectifiedStage A hA m).leg := by
    rw [hLComp, ← hLegXEq]
    exact (hHom.symm.comp_right _).comp_left _
  exact hHomRect.trans (rectifiedStage A hA m).homotopic

end StrictTowerGeometricMorphism

/-! ### Section 5b: Public strict-tower API and all-finite-truncation weak closed-exhaustion descent -/

section TruncatedDescent

/-- The strict categorical-fibration sheaf tower `NatTower.{u + 1} ⥤ SSet.{u + 1}` associated to
a monotone sequence `A : ℕ → Set X`: its `n`-th stage is categorically equivalent to
`Shv(ULift (A n))` and every transition `n + 1 → n` is a categorical fibration modeling
`sheafPullback (A n ↪ A (n + 1))`. -/
def strictClosedExhaustionTower {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) : NatTower.{u + 1} ⥤ SSet.{u + 1} :=
  strictSheafTower A hA

/-- The stagewise categorical equivalence `Shv(ULift (A n)) ⟶ (strictClosedExhaustionTower A hA)(n)`. -/
def strictClosedExhaustionStageEquiv {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} (A n)) spaces.{u} : SSet.{u + 1}) ⟶
      (strictClosedExhaustionTower A hA).obj (towerStage n) :=
  (strictSheafStageRec A hA n).equiv

theorem categoricalEquivalences_strictClosedExhaustionStageEquiv {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    SSet.categoricalEquivalences (strictClosedExhaustionStageEquiv A hA n) :=
  (strictSheafStageRec A hA n).isEquiv

theorem quasicategory_strictClosedExhaustionTower_obj {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    ((strictClosedExhaustionTower A hA).obj (towerStage n)).Quasicategory :=
  (strictSheafStageRec A hA n).quasicategory

theorem categoricalFibrations_strictClosedExhaustionTower_step {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) :
    SSet.categoricalFibrations ((strictClosedExhaustionTower A hA).map (natTowerStep n)) := by
  change SSet.categoricalFibrations ((strictSheafTower A hA).map (natTowerStep n))
  rw [strictSheafTower_map_step]
  exact strictSheafStepMap_categoricalFibrations A hA n

theorem quasicategory_limit_strictClosedExhaustionTower {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) :
    (limit (strictClosedExhaustionTower A hA)).Quasicategory :=
  quasicategory_of_isLimit_categoricalFibrationTower (strictClosedExhaustionTower A hA)
    (quasicategory_strictClosedExhaustionTower_obj A hA)
    (categoricalFibrations_strictClosedExhaustionTower_step A hA)
    (limit.isLimit _)

/-- The strict limit `limit (strictClosedExhaustionTower A hA)` is unconditionally an ∞-topos
(via HTT Proposition 6.3.2.3). -/
theorem isInfinityTopos_limit_strictClosedExhaustionTower {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) :
    IsInfinityTopos.{u, u + 1} (limit (strictClosedExhaustionTower A hA)) :=
  (isInfinityTopos_and_isLTopMorphism_limit_strictSheafTower A hA).1

/-- Every stage projection `limit.π` out of `limit (strictClosedExhaustionTower A hA)` is an
`LTop`-morphism. -/
theorem isLTopMorphism_limit_π_strictClosedExhaustionTower {X : Type u} [TopologicalSpace X]
    (A : ℕ → Set X) (hA : Monotone A) (m : ℕ) :
    IsLTopMorphism.{u} (limit.π (strictClosedExhaustionTower A hA) (towerStage m)) :=
  (isInfinityTopos_and_isLTopMorphism_limit_strictSheafTower A hA).2 m

/-- Helper: if `L ⊣ R` is an adjunction of quasicategories whose homotopy-category adjunction
`adj` has every unit component and every counit component invertible, then both `L` and `R` are
categorical equivalences. -/
private theorem categoricalEquivalences_of_adjunction_isIso_unit_counit
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R)
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (hUnit : ∀ x : C _⦋0⦌, IsIso (adj.unit.app (HomotopyCategory.mk x)))
    (hCounit : ∀ y : D _⦋0⦌, IsIso (adj.counit.app (HomotopyCategory.mk y))) :
    SSet.categoricalEquivalences L ∧ SSet.categoricalEquivalences R := by
  have : ∀ x : C.HomotopyCategory, IsIso (adj.unit.app x) := fun x ↦ by
    obtain ⟨x₀, rfl⟩ : ∃ x₀, HomotopyCategory.mk x₀ = x := ⟨HomotopyCategory.objEquiv x, rfl⟩
    exact hUnit x₀
  have : ∀ y : D.HomotopyCategory, IsIso (adj.counit.app y) := fun y ↦ by
    obtain ⟨y₀, rfl⟩ : ∃ y₀, HomotopyCategory.mk y₀ = y := ⟨HomotopyCategory.objEquiv y, rfl⟩
    exact hCounit y₀
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app adj.counit
  let eHo : C.HomotopyCategory ≌ D.HomotopyCategory := adj.toEquivalence
  let : (mapHomotopyCategory L).IsEquivalence := eHo.isEquivalence_functor
  have hLCat : SSet.categoricalEquivalences L := hLR.categoricalEquivalences_left
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse L).1 hLCat
  have hs₁' : AreHomotopic (L ≫ s) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁
  have hs₂' : AreHomotopic (s ≫ L) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hAdjS : IsQuasicategoryLeftAdjoint L s := isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁' hs₂'
  have hRS : AreHomotopic R s := hLR.areHomotopic_rightAdjoint hAdjS
  have hRCat : SSet.categoricalEquivalences R :=
    (categoricalEquivalences_iff_exists_inverse R).2
      ⟨L, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hRS.comp_right L).trans hs₂'),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hRS.comp_left L).trans hs₁')⟩
  exact ⟨hLCat, hRCat⟩

set_option maxHeartbeats 400000 in
/-- Helper: if `L ⊣ R` restricts to `L' ⊣ R'` on full subcategories `P ⊆ C` and `Q ⊆ D`, and the
ambient homotopy-category adjunction `adj : Ho(L) ⊣ Ho(R)` has invertible unit on `P` and
invertible counit on `Q`, then both `L'` and `R'` are categorical equivalences. -/
private theorem categoricalEquivalences_restrict_fullSubcategories_of_isIso_unit_counit
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R)
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    {P : ObjectProperty C.HomotopyCategory} {Q : ObjectProperty D.HomotopyCategory}
    {L' : (fullSubcategory C P : SSet.{v}) ⟶ (fullSubcategory D Q : SSet.{v})}
    {R' : (fullSubcategory D Q : SSet.{v}) ⟶ (fullSubcategory C P : SSet.{v})}
    (hL' : L' ≫ (fullSubcategory D Q).ι = (fullSubcategory C P).ι ≫ L)
    (hR' : R' ≫ (fullSubcategory C P).ι = (fullSubcategory D Q).ι ≫ R)
    (hUnit : ∀ x : (fullSubcategory C P : SSet.{v}) _⦋0⦌,
      IsIso (adj.unit.app (HomotopyCategory.mk x.1)))
    (hCounit : ∀ y : (fullSubcategory D Q : SSet.{v}) _⦋0⦌,
      IsIso (adj.counit.app (HomotopyCategory.mk y.1))) :
    SSet.categoricalEquivalences L' ∧ SSet.categoricalEquivalences R' := by
  let : (fullSubcategory C P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let : (fullSubcategory D Q : SSet.{v}).Quasicategory := fullSubcategory_quasicategory Q
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' := hLR.restrict_fullSubcategories hL' hR'
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L' R').1 hAdj'
  let adj' : mapHomotopyCategory L' ⊣ mapHomotopyCategory R' := ordinaryAdjunction η' hη'
  let iP := mapHomotopyCategory (fullSubcategory C P).ι
  let iQ := mapHomotopyCategory (fullSubcategory D Q).ι
  obtain ⟨ffP⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  obtain ⟨ffQ⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  have hLComp : mapHomotopyCategory L' ⋙ iQ = iP ⋙ mapHomotopyCategory L := by
    rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hL']
  have hRComp : mapHomotopyCategory R' ⋙ iP = iQ ⋙ mapHomotopyCategory R := by
    rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hR']
  have hMapEq (x y : (fullSubcategory C P : SSet.{v}) _⦋0⦌)
      (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
      iQ.map ((mapHomotopyCategory L').map f) =
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) x)) ≫
        (mapHomotopyCategory L).map (iP.map f) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) y).symm) := by
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    have hEdge : ((e.map L').map (fullSubcategory D Q).ι).edge =
        ((e.map (fullSubcategory C P).ι).map L).edge :=
      ConcreteCategory.congr_hom (congr_app hL' (op ⦋1⦌)) e.edge
    have hGen : ∀ {a₁ b₁ a₂ b₂ : D _⦋0⦌} (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂)
        (ha : a₁ = a₂) (hb : b₁ = b₂), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro a₁ b₁ _ _ e₁ e₂ rfl rfl he
      have : e₁ = e₂ := Edge.ext he
      subst this; simp
    exact hGen ((e.map L').map (fullSubcategory D Q).ι) ((e.map (fullSubcategory C P).ι).map L)
      (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) x)
      (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) y) hEdge
  have hL_bij (x y : (fullSubcategory C P : SSet.{v}) _⦋0⦌) :
      Function.Bijective
        (fun g : iP.obj (HomotopyCategory.mk x) ⟶ iP.obj (HomotopyCategory.mk y) ↦
          (mapHomotopyCategory L).map g) := by
    have : IsIso (adj.unit.app (iP.obj (HomotopyCategory.mk y))) := hUnit y
    have hEq : (fun g : iP.obj (HomotopyCategory.mk x) ⟶ iP.obj (HomotopyCategory.mk y) ↦
        adj.homEquiv (iP.obj (HomotopyCategory.mk x))
          ((mapHomotopyCategory L).obj (iP.obj (HomotopyCategory.mk y)))
          ((mapHomotopyCategory L).map g)) =
        (fun g ↦ g ≫ adj.unit.app (iP.obj (HomotopyCategory.mk y))) := by
      funext g
      rw [Adjunction.homEquiv_unit]
      exact (adj.unit.naturality g).symm
    have hCompBij : Function.Bijective
        (fun g : iP.obj (HomotopyCategory.mk x) ⟶ iP.obj (HomotopyCategory.mk y) ↦
          g ≫ adj.unit.app (iP.obj (HomotopyCategory.mk y))) :=
      ⟨fun g₁ g₂ hg ↦ (cancel_mono (adj.unit.app (iP.obj (HomotopyCategory.mk y)))).1 hg,
       fun k ↦ ⟨k ≫ inv (adj.unit.app (iP.obj (HomotopyCategory.mk y))), by simp⟩⟩
    have hBij' : Function.Bijective
        ((adj.homEquiv (iP.obj (HomotopyCategory.mk x))
          ((mapHomotopyCategory L).obj (iP.obj (HomotopyCategory.mk y)))) ∘
          (fun g : iP.obj (HomotopyCategory.mk x) ⟶ iP.obj (HomotopyCategory.mk y) ↦
            (mapHomotopyCategory L).map g)) := by
      change Function.Bijective (fun g ↦ adj.homEquiv _ _ ((mapHomotopyCategory L).map g))
      rw [hEq]; exact hCompBij
    exact (Function.Bijective.of_comp_iff'
      (adj.homEquiv (iP.obj (HomotopyCategory.mk x))
        ((mapHomotopyCategory L).obj (iP.obj (HomotopyCategory.mk y)))).bijective
      _).1 hBij'
  have : (mapHomotopyCategory L').Full := by
    refine ⟨fun {a b} g ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, HomotopyCategory.mk x = a := ⟨HomotopyCategory.objEquiv a, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk y = b := ⟨HomotopyCategory.objEquiv b, rfl⟩
    let gAmb : (mapHomotopyCategory L).obj (iP.obj (HomotopyCategory.mk x)) ⟶
        (mapHomotopyCategory L).obj (iP.obj (HomotopyCategory.mk y)) :=
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) x).symm) ≫
      iQ.map g ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) y))
    obtain ⟨fAmb, hfAmb⟩ := (hL_bij x y).2 gAmb
    let f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y := ffP.preimage fAmb
    refine ⟨f, ffQ.map_injective ?_⟩
    rw [hMapEq x y f]
    have hPre : iP.map f = fAmb := ffP.map_preimage fAmb
    rw [hPre]
    change eqToHom _ ≫ (fun g ↦ (mapHomotopyCategory L).map g) fAmb ≫ eqToHom _ = _
    rw [hfAmb]
    dsimp only [gAmb]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  have : (mapHomotopyCategory L').Faithful := by
    refine ⟨fun {a b} f₁ f₂ hf ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, HomotopyCategory.mk x = a := ⟨HomotopyCategory.objEquiv a, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk y = b := ⟨HomotopyCategory.objEquiv b, rfl⟩
    have h1 := congrArg iQ.map hf
    rw [hMapEq x y f₁, hMapEq x y f₂] at h1
    have h2 : (mapHomotopyCategory L).map (iP.map f₁) = (mapHomotopyCategory L).map (iP.map f₂) := by
      have := (cancel_epi (eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) x)))).1 h1
      exact (cancel_mono (eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) y).symm))).1 this
    exact ffP.map_injective ((hL_bij x y).1 h2)
  have : (mapHomotopyCategory L').EssSurj := by
    refine ⟨fun b ↦ ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk y = b := ⟨HomotopyCategory.objEquiv b, rfl⟩
    have : IsIso (adj.counit.app (iQ.obj (HomotopyCategory.mk y))) := hCounit y
    let ry := R'.app (op ⦋0⦌) y
    have hry : ry.1 = R.app (op ⦋0⦌) y.1 := by
      simpa [ry] using ConcreteCategory.congr_hom (congr_app hR' (op ⦋0⦌)) y
    have hlry : (L'.app (op ⦋0⦌) ry).1 = L.app (op ⦋0⦌) (R.app (op ⦋0⦌) y.1) := by
      have h1 : (L'.app (op ⦋0⦌) ry).1 = L.app (op ⦋0⦌) ry.1 := by
        simpa using ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌)) ry
      exact h1.trans (congrArg (L.app (op ⦋0⦌)) hry)
    let isoAmb : iQ.obj ((mapHomotopyCategory L').obj (HomotopyCategory.mk ry)) ≅
        iQ.obj (HomotopyCategory.mk y) :=
      eqToIso (congrArg HomotopyCategory.mk hlry) ≪≫
        asIso (adj.counit.app (iQ.obj (HomotopyCategory.mk y)))
    exact ⟨HomotopyCategory.mk ry, ⟨ffQ.preimageIso isoAmb⟩⟩
  have : (mapHomotopyCategory L').IsEquivalence := {}
  have hL'Cat : SSet.categoricalEquivalences L' := hAdj'.categoricalEquivalences_left
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse L').1 hL'Cat
  have hs₁' : AreHomotopic (L' ≫ s) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁
  have hs₂' : AreHomotopic (s ≫ L') (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hAdjS : IsQuasicategoryLeftAdjoint L' s := isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁' hs₂'
  have hR'S : AreHomotopic R' s := hAdj'.areHomotopic_rightAdjoint hAdjS
  have hR'Cat : SSet.categoricalEquivalences R' :=
    (categoricalEquivalences_iff_exists_inverse R').2
      ⟨L', (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hR'S.comp_right L').trans hs₂'),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hR'S.comp_left L').trans hs₁')⟩
  exact ⟨hL'Cat, hR'Cat⟩

/-- **Main unconditional comparison theorem (All-finite-truncation weak closed-exhaustion descent;
toward HTT Proposition 7.1.5.8).**
Let `X` be a paracompact Hausdorff space and let `A : ℕ → Set X` be a weak closed exhaustion
(`IsSequentialDirectLimit A`, `∀ n, IsClosed (A n)` — with **no** interior-cover hypothesis
`A n ⊆ interior (A (n + 1))`). Then there exists a geometric morphism
`φ : GeometricMorphism.{u, u + 1} (limit (strictClosedExhaustionTower A hSeq.mono)) (Shv(ULift X))`
such that:
1. `φ.inverseImage ≫ limit.π E (towerStage m)` is homotopic to
   `sheafPullback (stageIncl A m) ≫ strictClosedExhaustionStageEquiv A hSeq.mono m` for every `m`,
2. the counit `φ^* ∘ φ_* ⟶ id` is **unconditionally an equivalence** on all objects of `limit E`,
3. the unit `id ⟶ φ_* ∘ φ^*` is **unconditionally `∞`-connective** at every sheaf in `Shv(ULift X)`,
4. for **every integer `k : ℤ`**, the restricted `k`-truncated functors
   `truncatedObjectsMap φ.inverseImage k _` and `truncatedObjectsMap φ.pushforward k _` are
   **categorical equivalences** `Shv(ULift X)_{≤k} ≃ (limit E)_{≤k}`, and
5. `strictClosedExhaustionLTopCone A hSeq.mono` is a limit diagram in `LTop.{u}` (equivalently in
   `largeCatInfinity.{u}`, equivalently `strictClosedExhaustionRTopCocone A hSeq.mono` is a colimit
   diagram in `rTop.{u}`) if and only if `φ.inverseImage` is a categorical equivalence. -/
theorem exists_closedExhaustionComparison_geometricMorphism {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n)) :
    let E := strictClosedExhaustionTower A hSeq.mono
    letI : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
    ∃ (φ : GeometricMorphism.{u, u + 1} (limit E)
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ limit.π E (towerStage m))
        (sheafPullback (stageIncl A m) ≫ strictClosedExhaustionStageEquiv A hSeq.mono m)) ∧
      (∀ (adj : mapHomotopyCategory φ.inverseImage ⊣ mapHomotopyCategory φ.pushforward)
        (x : (limit E) _⦋0⦌), IsIso (adj.counit.app (HomotopyCategory.mk x))) ∧
      (∀ (adj : mapHomotopyCategory φ.inverseImage ⊣ mapHomotopyCategory φ.pushforward)
        (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
        (u : Edge F (φ.pushforward.app (op ⦋0⦌) (φ.inverseImage.app (op ⦋0⦌) F))),
        homMk u = adj.unit.app (HomotopyCategory.mk F) → IsNConnective ⊤ u) ∧
      (∀ k : ℤ,
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.inverseImage k (φ.isTruncatedObject_inverseImage k)) ∧
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.pushforward k (φ.isTruncatedObject_pushforward k))) ∧
      (IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ↔
        SSet.categoricalEquivalences φ.inverseImage) ∧
      (IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ↔
        SSet.categoricalEquivalences φ.inverseImage) ∧
      (IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) ↔
        SSet.categoricalEquivalences φ.inverseImage) := by
  let E := strictClosedExhaustionTower A hSeq.mono
  have hQlim : (limit (strictSheafTower A hSeq.mono)).Quasicategory :=
    quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
  have : (limit E).Quasicategory := hQlim
  obtain ⟨φ, hComp, hLimLTop, hLimCat, hColRTop⟩ :=
    exists_strictTowerGeometricMorphism A hSeq.mono
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation φ.inverseImage φ.pushforward).1
      φ.adjunction
  let adj0 : mapHomotopyCategory φ.inverseImage ⊣ mapHomotopyCategory φ.pushforward :=
    ordinaryAdjunction η hη
  refine ⟨φ, hComp,
    fun adj x ↦ isIso_counit_of_strictTowerComparison hSeq hClosed φ.inverseImage φ.pushforward
      φ.adjunction hComp adj x,
    fun adj F u hu ↦ isNConnective_top_unit_of_strictTowerComparison hSeq hClosed φ.inverseImage
      φ.pushforward φ.adjunction hComp adj F u hu,
    fun k ↦ categoricalEquivalences_restrict_fullSubcategories_of_isIso_unit_counit
      φ.adjunction adj0
      (truncatedObjectsMap_ι φ.inverseImage k (φ.isTruncatedObject_inverseImage k))
      (truncatedObjectsMap_ι φ.pushforward k (φ.isTruncatedObject_pushforward k))
      (fun x ↦ isIso_unit_of_isTruncatedObject_of_strictTowerComparison hSeq hClosed
        φ.inverseImage φ.pushforward φ.adjunction φ.leftExact φ.sourceTopos hComp adj0 k
        ((mem_fullSubcategory_obj_zero _ x.1).1 x.2))
      (fun y ↦ isIso_counit_of_strictTowerComparison hSeq hClosed φ.inverseImage φ.pushforward
        φ.adjunction hComp adj0 y.1),
    hLimLTop, hLimCat, hColRTop⟩

end TruncatedDescent

/-! ### Section 5c: Postnikov-completion comparison and convergent Postnikov towers -/

section PostnikovCompletionDescent

set_option maxHeartbeats 400000 in
/-- Any natural transformation `H : SSet.Homotopy f g` between endofunctors `f g : Y ⟶ Y` of a
quasicategory whose components `H_y` are isomorphisms on every vertex in the image of every diagram
in a full subcategory `P ⊆ Fun(K, Y)` induces a homotopy `AreHomotopic f' g'` between lifts
`f' g' : P ⟶ P` of `(ihom K).map f` and `(ihom K).map g`. -/
private theorem areHomotopic_fullSubcategory_ihom_of_homotopy {K Y : SSet.{v}} [Y.Quasicategory]
    {f g : Y ⟶ Y} (H : SSet.Homotopy f g)
    {P : ObjectProperty ((ihom K).obj Y).HomotopyCategory}
    {f' g' : (fullSubcategory ((ihom K).obj Y) P : SSet.{v}) ⟶
      (fullSubcategory ((ihom K).obj Y) P : SSet.{v})}
    (hf' : f' ≫ (fullSubcategory ((ihom K).obj Y) P).ι =
      (fullSubcategory ((ihom K).obj Y) P).ι ≫ (ihom K).map f)
    (hg' : g' ≫ (fullSubcategory ((ihom K).obj Y) P).ι =
      (fullSubcategory ((ihom K).obj Y) P).ι ≫ (ihom K).map g)
    (hIso : ∀ (v : (fullSubcategory ((ihom K).obj Y) P : SSet.{v}) _⦋0⦌) (k : K _⦋0⦌),
      IsIso (homMk (SliceClassification.homEdge H
        (((functionSpaceVertexEquiv K Y).symm v.1).app (op ⦋0⦌) k)))) :
    AreHomotopic f' g' := by
  let S := (fullSubcategory ((ihom K).obj Y) P : SSet.{v})
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory K Y
  let : S.Quasicategory := fullSubcategory_quasicategory P
  let ev := (ihom.ev K).app Y
  let Hcyl : S ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom K).obj Y :=
    curry (CartesianMonoidalCategory.lift
      ((K ◁ (fst S (Δ[1] : SSet.{v}) ≫ (fullSubcategory ((ihom K).obj Y) P).ι)) ≫ ev)
      (snd K (S ⊗ Δ[1]) ≫ snd S Δ[1]) ≫ H.h)
  have hCyl0 : SSet.ι₀ ≫ Hcyl = f' ≫ (fullSubcategory ((ihom K).obj Y) P).ι := by
    rw [hf']
    apply uncurry_injective
    dsimp only [Hcyl]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have hComp : (K ◁ SSet.ι₀) ≫ CartesianMonoidalCategory.lift
          ((K ◁ (fst S (Δ[1] : SSet.{v}) ≫ (fullSubcategory ((ihom K).obj Y) P).ι)) ≫ ev)
          (snd K (S ⊗ Δ[1]) ≫ snd S Δ[1]) =
        ((K ◁ (fullSubcategory ((ihom K).obj Y) P).ι) ≫ ev) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, SSet.ι₀_fst,
          Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc, SSet.ι₀_fst_assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc, SSet.ι₀_snd,
          ← Category.assoc, whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const,
          SSet.comp_const]
    rw [hComp, Category.assoc, H.h₀, uncurry_natural_left, Category.assoc,
      ← Category.id_comp ((ihom K).map f), uncurry_natural_right, uncurry_id_eq_ev]
  have hCyl1 : SSet.ι₁ ≫ Hcyl = g' ≫ (fullSubcategory ((ihom K).obj Y) P).ι := by
    rw [hg']
    apply uncurry_injective
    dsimp only [Hcyl]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have hComp : (K ◁ SSet.ι₁) ≫ CartesianMonoidalCategory.lift
          ((K ◁ (fst S (Δ[1] : SSet.{v}) ≫ (fullSubcategory ((ihom K).obj Y) P).ι)) ≫ ev)
          (snd K (S ⊗ Δ[1]) ≫ snd S Δ[1]) =
        ((K ◁ (fullSubcategory ((ihom K).obj Y) P).ι) ≫ ev) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, SSet.ι₁_fst,
          Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc, SSet.ι₁_fst_assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc, SSet.ι₁_snd,
          ← Category.assoc, whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, SSet.comp_const,
          SSet.comp_const]
    rw [hComp, Category.assoc, H.h₁, uncurry_natural_left, Category.assoc,
      ← Category.id_comp ((ihom K).map g), uncurry_natural_right, uncurry_id_eq_ev]
  have hRange : Subcomplex.range Hcyl ≤ fullSubcategory ((ihom K).obj Y) P := by
    apply range_le_fullSubcategory_of_vertices
    intro p
    rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv p.2) with h0 | ⟨j, hj⟩
    · have hp : p = (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) p.1 :=
        Prod.ext rfl (stdSimplex.obj₀Equiv.injective (h0.trans (Equiv.apply_symm_apply _ 0).symm))
      rw [hp]
      have hApp : Hcyl.app (op ⦋0⦌) ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) p.1) =
          (SSet.ι₀ ≫ Hcyl).app (op ⦋0⦌) p.1 := rfl
      rw [hApp, hCyl0]
      exact (mem_fullSubcategory_obj_zero P _).1 (f'.app (op ⦋0⦌) p.1).property
    · have hj1 : stdSimplex.obj₀Equiv p.2 = 1 := by
        have := Fin.eq_zero j; rw [this] at hj; exact hj
      have hp : p = (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) p.1 :=
        Prod.ext rfl (stdSimplex.obj₀Equiv.injective (hj1.trans (Equiv.apply_symm_apply _ 1).symm))
      rw [hp]
      have hApp : Hcyl.app (op ⦋0⦌) ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) p.1) =
          (SSet.ι₁ ≫ Hcyl).app (op ⦋0⦌) p.1 := rfl
      rw [hApp, hCyl1]
      exact (mem_fullSubcategory_obj_zero P _).1 (g'.app (op ⦋0⦌) p.1).property
  let Hcyl' : S ⊗ (Δ[1] : SSet.{v}) ⟶ S := Subcomplex.lift Hcyl hRange
  have h0' : SSet.ι₀ ≫ Hcyl' = f' :=
    (cancel_mono (fullSubcategory ((ihom K).obj Y) P).ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, hCyl0])
  have h1' : SSet.ι₁ ≫ Hcyl' = g' :=
    (cancel_mono (fullSubcategory ((ihom K).obj Y) P).ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, hCyl1])
  rw [← h0', ← h1', areHomotopic_iff_functionSpaceIsoClass_eq]
  refine functionSpaceIsoClass_eq_of_cylinder Hcyl' fun v ↦ ?_
  refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
  obtain ⟨ffP⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  have hMapEdge : ((Edge.mk' (cylinderEdge Hcyl' v)).map (fullSubcategory ((ihom K).obj Y) P).ι).edge =
      cylinderEdge Hcyl v := by
    change ((fullSubcategory ((ihom K).obj Y) P).ι.app (op ⦋1⦌))
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ Hcyl')) =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ Hcyl)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι]
  have hIsoAmb : IsIso (homMk (Edge.mk' (cylinderEdge Hcyl v))) := by
    refine (PointwiseIsomorphisms.isIso_homMk_iff (Edge.mk' (cylinderEdge Hcyl v))).2 fun k ↦ ?_
    have hEvalEq : ((Edge.mk' (cylinderEdge Hcyl v)).map (evalAtVertex k Y)).edge =
        (SliceClassification.homEdge H (((functionSpaceVertexEquiv K Y).symm v.1).app (op ⦋0⦌) k)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SliceClassification.homEdge_yoneda]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v)
          (𝟙 (Δ[1] : SSet.{v})) ≫ Hcyl) |> (evalAtVertex k Y).app (op ⦋1⦌)) = _
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc]
      have hEv : Hcyl ≫ evalAtVertex k Y =
          CartesianMonoidalCategory.lift
            (fst S (Δ[1] : SSet.{v}) ≫ (fullSubcategory ((ihom K).obj Y) P).ι ≫ evalAtVertex k Y)
            (snd S (Δ[1] : SSet.{v})) ≫ H.h := by
        dsimp only [Hcyl]
        rw [comp_evalAtVertex k (curry _), uncurry_curry, ← Category.assoc]
        refine congrArg (· ≫ H.h) ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_fst,
            ← Category.id_comp (evalAtVertex k Y), comp_evalAtVertex k (𝟙 _), uncurry_id_eq_ev,
            ← Category.assoc, ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ ev) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        · simp [Category.assoc]
      rw [hEv, ← Category.assoc]
      refine congrArg (· ≫ H.h) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
        congr 1
        have hApp : (evalAtVertex k Y).app (op ⦋0⦌) v.1 =
            ((functionSpaceVertexEquiv K Y).symm v.1).app (op ⦋0⦌) k := by
          have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (SSet.yonedaEquiv.symm v.1 ≫ u))
            (comp_evalAtVertex k (𝟙 ((ihom K).obj Y)))
          have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v.1 ≫ evalAtVertex k Y) =
              (evalAtVertex k Y).app (op ⦋0⦌) v.1 := by
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [Category.id_comp, h2] at h1
          refine h1.trans ?_
          rw [uncurry_id_eq_ev]
          have h3 : SSet.yonedaEquiv.symm v.1 ≫
              CartesianMonoidalCategory.lift (SSet.const k) (𝟙 ((ihom K).obj Y)) ≫ ev =
              SSet.yonedaEquiv.symm k ≫ (functionSpaceVertexEquiv K Y).symm v.1 := by
            change _ = SSet.yonedaEquiv.symm k ≫
              CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                (K ◁ SSet.yonedaEquiv.symm v.1) ≫ ev
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ ev) ?_
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.comp_const, SSet.yonedaEquiv_symm_zero]
            · simp [SSet.comp_const]
          rw [h3, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hApp
      · simp
    exact isIso_homMk_of_edge_eq' _ _ hEvalEq.symm (hIso v k)
  have hMapIso : IsIso ((mapHomotopyCategory (fullSubcategory ((ihom K).obj Y) P).ι).map
      (homMk (Edge.mk' (cylinderEdge Hcyl' v)))) := by
    rw [mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq' (Edge.mk' (cylinderEdge Hcyl v)) _ hMapEdge.symm hIsoAmb
  exact ffP.isIso_of_isIso_map _

private theorem pretowerVertexDiagram_ihom_map_local {X Y : SSet.{u + 1}} (f : X ⟶ Y)
    (v : (PostnikovTowers.pretowerCategory X) _⦋0⦌) :
    PostnikovTowers.pretowerVertexDiagram
        (((ihom PostnikovTowers.pretowerIndex.{u + 1}).map f).app (op ⦋0⦌) v) =
      PostnikovTowers.pretowerVertexDiagram v ≫ f := by
  unfold PostnikovTowers.pretowerVertexDiagram
  have hv : SSet.yonedaEquiv.symm
      (((ihom PostnikovTowers.pretowerIndex.{u + 1}).map f).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ (ihom PostnikovTowers.pretowerIndex.{u + 1}).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hv, uncurry_natural_right, ← Category.assoc]

set_option maxHeartbeats 400000 in
/-- **Unconditional Postnikov-completion comparison** (`Post(Shv(ULift X)) ≃ Post(limit E)`).
For any weak closed exhaustion `A` of a paracompact Hausdorff space `X`, the comparison geometric
morphism `φ : limit E → Shv(ULift X)` induces categorical equivalences between the ∞-categories
of Postnikov pretowers `postnikovPretowers (Shv(ULift X))` and `postnikovPretowers (limit E)`. -/
theorem exists_closedExhaustion_postnikovPretowers_equivalence {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n)) :
    let E := strictClosedExhaustionTower A hSeq.mono
    letI : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
    ∃ (φ : GeometricMorphism.{u, u + 1} (limit E)
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
      (postL : (PostnikovTowers.postnikovPretowers
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶
        (PostnikovTowers.postnikovPretowers (limit E) : SSet.{u + 1}))
      (postR : (PostnikovTowers.postnikovPretowers (limit E) : SSet.{u + 1}) ⟶
        (PostnikovTowers.postnikovPretowers
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})),
      postL ≫ (PostnikovTowers.postnikovPretowers (limit E)).ι =
        (PostnikovTowers.postnikovPretowers _).ι ≫
          (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.inverseImage ∧
      postR ≫ (PostnikovTowers.postnikovPretowers _).ι =
        (PostnikovTowers.postnikovPretowers (limit E)).ι ≫
          (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.pushforward ∧
      SSet.categoricalEquivalences postL ∧
      SSet.categoricalEquivalences postR := by
  let E := strictClosedExhaustionTower A hSeq.mono
  let ShX : SSet.{u + 1} := (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
  let : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
  let : (PostnikovTowers.pretowerCategory ShX).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PostnikovTowers.pretowerCategory (limit E)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (PostnikovTowers.postnikovPretowers ShX : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (PostnikovTowers.postnikovPretowers (limit E) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨φ, hComp, hCounit, _, _, _, _, _⟩ :=
    exists_closedExhaustionComparison_geometricMorphism hSeq hClosed
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation φ.inverseImage φ.pushforward).1
      φ.adjunction
  let adj : mapHomotopyCategory φ.inverseImage ⊣ mapHomotopyCategory φ.pushforward :=
    ordinaryAdjunction η hη
  obtain ⟨ε, _, hBijε⟩ := SliceClassification.exists_counit η hη
  have hUnitTrunc (k : ℤ) (F : ShX _⦋0⦌) (hF : IsTruncatedObject k F) :
      IsIso (homMk (SliceClassification.homEdge η F)) := by
    have hEq := ordinaryAdjunction_unit_app η hη F
    change adj.unit.app (HomotopyCategory.mk F) = homMk (SliceClassification.homEdge η F) at hEq
    rw [← hEq]
    exact isIso_unit_of_isTruncatedObject_of_strictTowerComparison hSeq hClosed
      φ.inverseImage φ.pushforward φ.adjunction φ.leftExact φ.sourceTopos hComp adj k hF
  have hCounitAll (x : (limit E) _⦋0⦌) : IsIso (homMk (SliceClassification.homEdge ε x)) := by
    have : IsIso (adj.counit.app (HomotopyCategory.mk x)) := hCounit adj x
    let L0 := mapHomotopyCategory φ.inverseImage
    let a := φ.pushforward.app (op ⦋0⦌) x
    obtain ⟨g, hg⟩ := (hBijε a x).2 (adj.counit.app (HomotopyCategory.mk x))
    dsimp only at hg
    let h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk a :=
      (adj.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x))
        (homMk (SliceClassification.homEdge ε x))
    have hh : L0.map h ≫ adj.counit.app (HomotopyCategory.mk x) =
        homMk (SliceClassification.homEdge ε x) := by
      have h1 := Adjunction.homEquiv_counit adj (HomotopyCategory.mk a) (HomotopyCategory.mk x) h
      have h2 := (adj.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x)).symm_apply_apply
        (homMk (SliceClassification.homEdge ε x))
      exact h1.symm.trans h2
    have hgh : g ≫ h = 𝟙 (HomotopyCategory.mk a) := by
      apply (adj.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk x)).symm.injective
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
      change L0.map (g ≫ h) ≫ adj.counit.app (HomotopyCategory.mk x) =
        L0.map (𝟙 (HomotopyCategory.mk a)) ≫ adj.counit.app (HomotopyCategory.mk x)
      rw [L0.map_comp, L0.map_id, Category.id_comp, Category.assoc, hh, hg]
    have hhg : h ≫ g = 𝟙 (HomotopyCategory.mk a) := by
      apply (hBijε a x).1
      change L0.map (h ≫ g) ≫ homMk (SliceClassification.homEdge ε x) =
        L0.map (𝟙 (HomotopyCategory.mk a)) ≫ homMk (SliceClassification.homEdge ε x)
      rw [L0.map_comp, L0.map_id, Category.id_comp, Category.assoc, hg, hh]
    have : IsIso g := ⟨⟨h, hgh, hhg⟩⟩
    have hCompIso : IsIso (L0.map g ≫ homMk (SliceClassification.homEdge ε x)) := by
      rw [hg]; infer_instance
    exact IsIso.of_isIso_comp_left (L0.map g) (homMk (SliceClassification.homEdge ε x))
  -- Step 1: `φ.inverseImage` preserves Postnikov pretowers.
  have hPostL : ∀ v ∈ (PostnikovTowers.postnikovPretowers ShX).obj (op ⦋0⦌),
      ((ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.inverseImage).app (op ⦋0⦌) v ∈
        (PostnikovTowers.postnikovPretowers (limit E)).obj (op ⦋0⦌) := by
    intro v hv
    rw [mem_fullSubcategory_obj_zero] at hv ⊢
    change PostnikovTowers.IsPostnikovPretower
      (PostnikovTowers.pretowerVertexDiagram
        (((ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.inverseImage).app (op ⦋0⦌) v))
    rw [pretowerVertexDiagram_ihom_map_local]
    intro n
    rw [← Category.assoc]
    exact isLocalizationMorphism_leftAdjoint φ.adjunction
      (φ.isTruncatedObject_inverseImage (n : ℤ))
      (φ.isTruncatedObject_pushforward (n : ℤ))
      (hv n)
  let postL : (PostnikovTowers.postnikovPretowers ShX : SSet.{u + 1}) ⟶
      (PostnikovTowers.postnikovPretowers (limit E) : SSet.{u + 1}) :=
    Subcomplex.lift ((PostnikovTowers.postnikovPretowers ShX).ι ≫
      (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.inverseImage)
      (range_le_fullSubcategory_of_vertices
        (PostnikovTowers.postnikovPretowerProperty (limit E))
        ((PostnikovTowers.postnikovPretowers ShX).ι ≫
          (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.inverseImage)
        fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 (hPostL x.1 x.2))
  -- Step 2: `φ.pushforward` preserves Postnikov pretowers.
  have hRff : SimplicialMap.IsFullyFaithful φ.pushforward :=
    φ.adjunction.isFullyFaithful_right_iff_areHomotopic_id.2
      (SliceClassification.areHomotopic_of_homotopy ε hCounitAll)
  have hPostR : ∀ v ∈ (PostnikovTowers.postnikovPretowers (limit E)).obj (op ⦋0⦌),
      ((ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.pushforward).app (op ⦋0⦌) v ∈
        (PostnikovTowers.postnikovPretowers ShX).obj (op ⦋0⦌) := by
    intro v hv
    rw [mem_fullSubcategory_obj_zero] at hv ⊢
    change PostnikovTowers.IsPostnikovPretower
      (PostnikovTowers.pretowerVertexDiagram
        (((ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.pushforward).app (op ⦋0⦌) v))
    rw [pretowerVertexDiagram_ihom_map_local]
    intro n
    let G := PostnikovTowers.pretowerVertexDiagram v
    have hGn : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) (limit E))
        (PostnikovTowers.pretowerSuccEdge.{u + 1} n ≫ G) := hv n
    rw [← Category.assoc]
    let e := PostnikovTowers.pretowerSuccEdge.{u + 1} n ≫ G
    let e' := edgeOfSimplicialMap e
    have he_eq : SSet.yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
    have heR_eq : SSet.yonedaEquiv.symm (e'.map φ.pushforward).edge = e ≫ φ.pushforward := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he_eq]
    change IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) (limit E)) e at hGn
    rw [← he_eq, isLocalizationMorphism_iff_isIso_precompose_edge] at hGn
    change IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) ShX) (e ≫ φ.pushforward)
    rw [← heR_eq, isLocalizationMorphism_iff_isIso_precompose_edge]
    refine ⟨φ.isTruncatedObject_pushforward (n : ℤ) _ hGn.1, fun z hz ↦ ?_⟩
    have hηz : IsIso (homMk (SliceClassification.homEdge η z)) := hUnitTrunc (n : ℤ) z hz
    have hRLz : IsTruncatedObject (n : ℤ) (φ.inverseImage.app (op ⦋0⦌) z) :=
      φ.isTruncatedObject_inverseImage (n : ℤ) z hz
    have hPreG : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e')
        (eVertex (limit E) (φ.inverseImage.app (op ⦋0⦌) z))) := hGn.2 _ hRLz
    have hRMap1 : IsIso (homotopyHomMap φ.pushforward
        (x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (y := φ.inverseImage.app (op ⦋0⦌) z) rfl rfl) :=
      (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory φ.pushforward).1
        hRff _ _
    have hRMap2 : IsIso (homotopyHomMap φ.pushforward
        (x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        (y := φ.inverseImage.app (op ⦋0⦌) z) rfl rfl) :=
      (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory φ.pushforward).1
        hRff _ _
    have hNatR := preHom_map φ.pushforward e' (φ.inverseImage.app (op ⦋0⦌) z)
    have hPreRLz : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (eEdge (e'.map φ.pushforward))
        (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (φ.inverseImage.app (op ⦋0⦌) z)))) := by
      have hCompIso : IsIso (homotopyHomMap φ.pushforward
          (x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
          (y := φ.inverseImage.app (op ⦋0⦌) z) rfl rfl ≫
          eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge (e'.map φ.pushforward))
            (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (φ.inverseImage.app (op ⦋0⦌) z)))) := by
        rw [← hNatR]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hPreG hRMap1
      exact IsIso.of_isIso_comp_left (homotopyHomMap φ.pushforward
        (x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        (y := φ.inverseImage.app (op ⦋0⦌) z) rfl rfl) _
    have hPostη1 : IsIso (eHomWhiskerLeft SimplicialGeometricHomotopyCategory
        (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
        (eEdge (SliceClassification.homEdge η z))) := by
      have : IsIso (eEdge (SliceClassification.homEdge η z)) := (isIso_eEdge_iff _).2 hηz
      exact isIso_postHom _ _
    have hPostη0 : IsIso (eHomWhiskerLeft SimplicialGeometricHomotopyCategory
        (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
        (eEdge (SliceClassification.homEdge η z))) := by
      have : IsIso (eEdge (SliceClassification.homEdge η z)) := (isIso_eEdge_iff _).2 hηz
      exact isIso_postHom _ _
    have hSq : eHomWhiskerRight SimplicialGeometricHomotopyCategory
          (eEdge (e'.map φ.pushforward)) (eVertex ShX z) ≫
        eHomWhiskerLeft SimplicialGeometricHomotopyCategory
          (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
          (eEdge (SliceClassification.homEdge η z)) =
        eHomWhiskerLeft SimplicialGeometricHomotopyCategory
          (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
          (eEdge (SliceClassification.homEdge η z)) ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory
          (eEdge (e'.map φ.pushforward))
          (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (φ.inverseImage.app (op ⦋0⦌) z))) :=
      (eHom_whisker_exchange SimplicialGeometricHomotopyCategory
        (eEdge (e'.map φ.pushforward)) (eEdge (SliceClassification.homEdge η z))).symm
    have hCompIso : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
          (eEdge (e'.map φ.pushforward)) (eVertex ShX z) ≫
        eHomWhiskerLeft SimplicialGeometricHomotopyCategory
          (eVertex ShX (φ.pushforward.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
          (eEdge (SliceClassification.homEdge η z))) := by
      rw [hSq]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hPostη1 hPreRLz
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hPostη0 hCompIso
  let postR : (PostnikovTowers.postnikovPretowers (limit E) : SSet.{u + 1}) ⟶
      (PostnikovTowers.postnikovPretowers ShX : SSet.{u + 1}) :=
    Subcomplex.lift ((PostnikovTowers.postnikovPretowers (limit E)).ι ≫
      (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.pushforward)
      (range_le_fullSubcategory_of_vertices
        (PostnikovTowers.postnikovPretowerProperty ShX)
        ((PostnikovTowers.postnikovPretowers (limit E)).ι ≫
          (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.pushforward)
        fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 (hPostR x.1 x.2))
  have hPostL_ι : postL ≫ (PostnikovTowers.postnikovPretowers (limit E)).ι =
      (PostnikovTowers.postnikovPretowers ShX).ι ≫
        (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.inverseImage := Subcomplex.lift_ι _ _
  have hPostR_ι : postR ≫ (PostnikovTowers.postnikovPretowers ShX).ι =
      (PostnikovTowers.postnikovPretowers (limit E)).ι ≫
        (ihom PostnikovTowers.pretowerIndex.{u + 1}).map φ.pushforward := Subcomplex.lift_ι _ _
  -- Step 3: `postL ≫ postR ≃ 𝟙` (via `η`) and `postR ≫ postL ≃ 𝟙` (via `ε`)!
  have hHomLR : AreHomotopic (𝟙 (PostnikovTowers.postnikovPretowers ShX : SSet.{u + 1}))
      (postL ≫ postR) := by
    refine areHomotopic_fullSubcategory_ihom_of_homotopy η
      (by rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id])
      (by rw [Category.assoc, hPostR_ι, ← Category.assoc, hPostL_ι, Category.assoc, ← CategoryTheory.Functor.map_comp])
      fun v k ↦ ?_
    have hv : PostnikovTowers.IsPostnikovPretower (PostnikovTowers.pretowerVertexDiagram v.1) :=
      (mem_fullSubcategory_obj_zero _ v.1).1 v.2
    let n := PostnikovTowers.pretowerIndexVertexVal k
    have hk : k = PostnikovTowers.pretowerIndexVertex.{u + 1} n :=
      (PostnikovTowers.pretowerIndexVertexVal_eq_iff.1 rfl)
    rw [hk]
    exact hUnitTrunc (n : ℤ) _ (hv.isTruncatedObject n)
  have hHomRL : AreHomotopic (postR ≫ postL)
      (𝟙 (PostnikovTowers.postnikovPretowers (limit E) : SSet.{u + 1})) :=
    areHomotopic_fullSubcategory_ihom_of_homotopy ε
      (by rw [Category.assoc, hPostL_ι, ← Category.assoc, hPostR_ι, Category.assoc, ← CategoryTheory.Functor.map_comp])
      (by rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id])
      (fun _ _ ↦ hCounitAll _)
  have hLCat : SSet.categoricalEquivalences postL :=
    (categoricalEquivalences_iff_exists_inverse postL).2
      ⟨postR, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomLR.symm,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomRL⟩
  have hRCat : SSet.categoricalEquivalences postR :=
    (categoricalEquivalences_iff_exists_inverse postR).2
      ⟨postL, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomRL,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomLR.symm⟩
  exact ⟨φ, postL, postR, hPostL_ι, hPostR_ι, hLCat, hRCat⟩

end PostnikovCompletionDescent

/-! ### Section 5d: Hypercomplete, locally-finite-dimensional full HTT 7.1.5.8 & Remark 7.1.5.10 -/

section HypercompleteAndRemark71510

/-- **Hypercomplete weak closed-exhaustion descent (HTT Proposition 7.1.5.8 for hypercomplete
`Shv(X)`).** If `X` is paracompact Hausdorff, `A` is a weak closed exhaustion (with **no**
open-interior exhaustion hypothesis), and `Shv(ULift X)` is hypercomplete, then:
- `strictClosedExhaustionLTopCone A hSeq.mono` is a limit diagram in `LTop.{u}` and in
  `largeCatInfinity.{u}`, and
- `strictClosedExhaustionRTopCocone A hSeq.mono` is a colimit diagram in `rTop.{u}`. -/
theorem isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hypercomplete
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (hHyp : hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤) :
    IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) := by
  let E := strictClosedExhaustionTower A hSeq.mono
  let : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
  obtain ⟨φ, _, hCounit, hUnitConn, _, hLimLTop, hLimCat, hColRTop⟩ :=
    exists_closedExhaustionComparison_geometricMorphism hSeq hClosed
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation φ.inverseImage φ.pushforward).1
      φ.adjunction
  let adj : mapHomotopyCategory φ.inverseImage ⊣ mapHomotopyCategory φ.pushforward :=
    ordinaryAdjunction η hη
  have hUnitIso (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      IsIso (adj.unit.app (HomotopyCategory.mk F)) := by
    obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (adj.unit.app (HomotopyCategory.mk F))
    rw [← hu]
    have hConn : IsNConnective ⊤ u := hUnitConn adj F u hu
    have hEqEdge : IsEquivalenceEdge (SSet.yonedaEquiv.symm u.edge) :=
      hypercompletion_eq_top_iff.1 hHyp _ (by
        change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge)))
        exact (isNConnective_iff_of_edge_eq
          (f := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge))) (f' := u)
          (Equiv.apply_symm_apply SSet.yonedaEquiv u.edge) ⊤).2 hConn)
    exact isIso_homMk_of_edge_eq' (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge))) u
      (Equiv.apply_symm_apply _ _) hEqEdge
  have hEquiv : SSet.categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_of_adjunction_isIso_unit_counit φ.adjunction adj
      hUnitIso (hCounit adj)).1
  exact ⟨hLimLTop.2 hEquiv, hLimCat.2 hEquiv, hColRTop.2 hEquiv⟩

/-- **Nonuniform locally-finite-dimensional weak closed-exhaustion descent (HTT Proposition
7.1.5.8).** If `X` is paracompact Hausdorff, `A` is a weak closed exhaustion (with **no**
open-interior exhaustion hypothesis), and `X` admits an open cover `{U_a}` by paracompact
Hausdorff open subsets each of finite covering dimension (with no uniform dimension bound), then
`strictClosedExhaustionLTopCone A hSeq.mono` is a limit diagram in `LTop.{u}` and
`largeCatInfinity.{u}`, and `strictClosedExhaustionRTopCocone A hSeq.mono` is a colimit diagram
in `rTop.{u}`. -/
theorem isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_locallyFiniteCoveringDim
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    {ι : Type*} (U : ι → Opens X) (hCov : (⋃ a, (U a : Set X)) = Set.univ)
    (hT2U : ∀ a, T2Space (U a)) (hParaU : ∀ a, ParacompactSpace (U a))
    (hDimU : ∀ a, ∃ d : ℕ, HasCoveringDimLE (U a) d) :
    IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) :=
  isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hypercomplete hSeq hClosed
    (hypercompletion_sheavesOfSpace_eq_top_of_locallyFiniteCoveringDim U hCov hT2U hParaU hDimU)

/-- **Finite covering dimension weak closed-exhaustion descent (HTT Proposition 7.1.5.8).**
Global `HasCoveringDimLE X d` specialization of
`isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_locallyFiniteCoveringDim`. -/
theorem isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hasCoveringDimLE
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    {d : ℕ} (hDim : HasCoveringDimLE X d) :
    IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) :=
  isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hypercomplete hSeq hClosed
    hDim.hypercompletion_eq_top_of_paracompactSpace

/-- **HTT Remark 7.1.5.10 (unconditional all-finite-truncation descent for sequential retract
filtrations).** Combines `paracompactSpace_and_t2Space_of_sequential_retract_filtration` with
`exists_closedExhaustionComparison_geometricMorphism`: if `X = colim_n A_n` is a sequential
direct limit of closed paracompact Hausdorff subspaces admitting open neighborhood retractions
`A_n ← Y_n ⊆ A_{n + 1}`, then `X` is paracompact Hausdorff and the comparison geometric morphism
`φ : limit E → Shv(ULift X)` has unconditional counit equivalence, `∞`-connective unit, and
equivalences on `k`-truncated objects for every `k : ℤ`. -/
theorem exists_closedExhaustionComparison_of_sequential_retract_filtration
    {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (hT2 : ∀ n, T2Space (A n)) (hPara : ∀ n, ParacompactSpace (A n))
    (R : HasSequentialRetractions A hSeq.mono) :
    let E := strictClosedExhaustionTower A hSeq.mono
    letI : (limit E).Quasicategory := quasicategory_limit_strictClosedExhaustionTower A hSeq.mono
    ParacompactSpace X ∧ T2Space X ∧
    ∃ (φ : GeometricMorphism.{u, u + 1} (limit E)
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ limit.π E (towerStage m))
        (sheafPullback (stageIncl A m) ≫ strictClosedExhaustionStageEquiv A hSeq.mono m)) ∧
      (∀ k : ℤ,
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.inverseImage k (φ.isTruncatedObject_inverseImage k)) ∧
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.pushforward k (φ.isTruncatedObject_pushforward k))) := by
  obtain ⟨hParaX, hT2X⟩ :=
    paracompactSpace_and_t2Space_of_sequential_retract_filtration hSeq hClosed hT2 hPara R
  let : ParacompactSpace X := hParaX
  let : T2Space X := hT2X
  obtain ⟨φ, hComp, _, _, hTrunc, _, _, _⟩ :=
    exists_closedExhaustionComparison_geometricMorphism hSeq hClosed
  exact ⟨hParaX, hT2X, φ, hComp, hTrunc⟩

/-- **HTT Remark 7.1.5.10 (full `LTop`/`Cat̂∞`/`rTop` descent for locally-finite-dimensional
sequential retract filtrations).** Under the hypotheses of HTT Remark 7.1.5.10 together with a
(not necessarily uniformly bounded) open cover by paracompact Hausdorff finite-covering-dimension
open subsets, `strictClosedExhaustionLTopCone` is a limit diagram in `LTop.{u}` and
`largeCatInfinity.{u}`, and `strictClosedExhaustionRTopCocone` is a colimit diagram in
`rTop.{u}`. -/
theorem isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_locallyFiniteCoveringDim
    {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (hT2 : ∀ n, T2Space (A n)) (hPara : ∀ n, ParacompactSpace (A n))
    (R : HasSequentialRetractions A hSeq.mono)
    {ι : Type*} (U : ι → Opens X) (hCov : (⋃ a, (U a : Set X)) = Set.univ)
    (hT2U : ∀ a, T2Space (U a)) (hParaU : ∀ a, ParacompactSpace (U a))
    (hDimU : ∀ a, ∃ d : ℕ, HasCoveringDimLE (U a) d) :
    IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) := by
  obtain ⟨hParaX, hT2X⟩ :=
    paracompactSpace_and_t2Space_of_sequential_retract_filtration hSeq hClosed hT2 hPara R
  let : ParacompactSpace X := hParaX
  let : T2Space X := hT2X
  exact isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_locallyFiniteCoveringDim
    hSeq hClosed U hCov hT2U hParaU hDimU

/-- **HTT Remark 7.1.5.10 (global finite covering dimension form).** -/
theorem isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_hasCoveringDimLE
    {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hSeq : IsSequentialDirectLimit A) (hClosed : ∀ n, IsClosed (A n))
    (hT2 : ∀ n, T2Space (A n)) (hPara : ∀ n, ParacompactSpace (A n))
    (R : HasSequentialRetractions A hSeq.mono)
    {d : ℕ} (hDim : HasCoveringDimLE X d) :
    IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone A hSeq.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone A hSeq.mono) := by
  obtain ⟨hParaX, hT2X⟩ :=
    paracompactSpace_and_t2Space_of_sequential_retract_filtration hSeq hClosed hT2 hPara R
  let : ParacompactSpace X := hParaX
  let : T2Space X := hT2X
  exact isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hasCoveringDimLE hSeq hClosed hDim

end HypercompleteAndRemark71510

end

end HigherToposTheory.ClosedExhaustionSheafDescent
