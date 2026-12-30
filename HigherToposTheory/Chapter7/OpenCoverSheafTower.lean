module

public import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter7.BasisSheafEquivalence
public import HigherToposTheory.Chapter7.OpenRestriction
public import HigherToposTheory.Chapter7.SheafTopos

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafLimitEquivalence
import all HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopSubcategory
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Strict tower limits in `Cat̂∞` and increasing open-cover sheaf descent in `LTop`

This module establishes two reusable pillars for the corrected **HTT Proposition 7.1.5.8**
(April 9, 2017, [PDF p. 728](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728),
printed p. 710):

1. **Strict limits of fibrational towers**:
   - `isInjectivelyFibrant_of_fibrationTower`: every tower `F : NatTower.{v} ⥤ SSet.{v}` whose
     `0`-th stage is a Kan complex and whose step transitions `F(n + 1) ⟶ F(n)` are Kan fibrations
     is injectively fibrant in the Kan–Quillen model structure.
   - `isHomotopyLimit_of_isLimit_fibrationTower` and
     `isLimitDiagram_strictKanConeNerve_of_fibrationTower`: every strict limit cone of such a Kan
     fibration tower is a homotopy limit and yields a limit diagram in `spaces.{v}`.
   - `quasicategory_of_isLimit_categoricalFibrationTower` and
     `isLimit_equivalenceCore_of_categoricalFibrationTower`: the strict limit of a tower of
     quasicategories with categorical-fibration transitions is a quasicategory, and
     `equivalenceCore` preserves such tower limits.
   - `isLimitDiagram_strictTower_largeCatInfinity` and
     `isLimitDiagram_strictTowerCone_of_categoricalEquivalence`: every strict limit cone (or cone
     categorically equivalent to one) of a tower of quasicategories with categorical-fibration
     transitions is a limit diagram in `largeCatInfinity.{u}`.

2. **Increasing open-cover sheaf descent (`Shv(X) ≃ lim_n Shv(U_n)`)**:
   - For any topological space `X` and any increasing open cover `U : ℕ → Opens X` with
     `⋃ n, (U n : Set X) = Set.univ`, the basis `openCoverBasis U = { V | ∃ n, V ≤ U n }` is a
     basis closed under binary infima.
   - `categoricalFibrations_sheafOpenRestriction`: restriction along any open embedding is a
     categorical fibration on `Shv(-; C)`.
   - `isLimit_basisSheaves_openCoverSheafTower`: `basisSheaves (openCoverBasis U) C` is strictly
     the inverse limit in `SSet` of the tower `n ↦ Shv(U n; C)`.
   - `isLimitDiagram_openCoverSheafCone_largeCatInfinity`: for `Small.{u} X`, the canonical
     restriction cone `Shv(X) ⟶ Shv(U n)` is a limit diagram in `largeCatInfinity.{u}`.
   - `isLTopMorphism_of_openCoverSheafRestriction` and
     `exists_isLimitDiagram_openCoverSheafCone_LTop`: the family `{Shv(X) ⟶ Shv(U n)}` is jointly
     conservative and detects `LTop`-morphisms, so the cone factors through `LTop.{u}` and is a
     **limit diagram in `LTop.{u}`** unconditionally (without `PullbackToposHypothesis` or
     paracompactness).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite Set SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.OpenCoverSheafTower

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Universe-polymorphic inverse tower index and Kan-fibration towers -/

section KanFibrationTowers

/-- The universe-lifted inverse tower index `(ULift.{v} ℕ)ᵒᵖ`. -/
abbrev NatTower : Type v := (ULift.{v} ℕ)ᵒᵖ

/-- Stage `n : ℕ` in `NatTower.{v}`. -/
abbrev towerStage (n : ℕ) : NatTower.{v} := Opposite.op (ULift.up n)

/-- The step morphism `towerStage (n + 1) ⟶ towerStage n` in `NatTower.{v}`. -/
abbrev natTowerStep (n : ℕ) : towerStage.{v} (n + 1) ⟶ towerStage.{v} n :=
  (homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (Nat.le_succ n))).op

/-- Naturality along all morphisms in `NatTower.{v}` follows from naturality along every step
`natTowerStep n`. -/
private theorem natTrans_naturality_of_natTowerStep {C : Type*} [Category C]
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

/-- Recursive builder for inductive tower lifts. -/
private def buildTowerLift {A B F : NatTower.{v} ⥤ SSet.{v}} (i : A ⟶ B) (f : A ⟶ F)
    (h0 : HasLiftingProperty (i.app (towerStage 0)) (terminal.from (F.obj (towerStage 0))))
    (hStep : ∀ n, HasLiftingProperty (i.app (towerStage (n + 1))) (F.map (natTowerStep n)))
    (n : ℕ) : { g : B.obj (towerStage n) ⟶ F.obj (towerStage n) //
      i.app (towerStage n) ≫ g = f.app (towerStage n) } :=
  match n with
  | 0 =>
    let sq : CommSq (f.app (towerStage 0)) (i.app (towerStage 0))
        (terminal.from (F.obj (towerStage 0))) (terminal.from (B.obj (towerStage 0))) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let hl := (h0.sq_hasLift sq).exists_lift.some
    ⟨hl.l, hl.fac_left⟩
  | n + 1 =>
    let prev := buildTowerLift i f h0 hStep n
    let sq : CommSq (f.app (towerStage (n + 1))) (i.app (towerStage (n + 1)))
        (F.map (natTowerStep n)) (B.map (natTowerStep n) ≫ prev.1) :=
      ⟨by rw [← Category.assoc, ← i.naturality, Category.assoc, prev.2, f.naturality]⟩
    let hl := ((hStep n).sq_hasLift sq).exists_lift.some
    ⟨hl.l, hl.fac_left⟩

/-- Lifting a morphism against a tower `F : NatTower.{v} ⥤ SSet.{v}` inductively along stages. -/
private theorem exists_tower_natTrans_lift
    {A B F : NatTower.{v} ⥤ SSet.{v}} (i : A ⟶ B) (f : A ⟶ F)
    (h0 : HasLiftingProperty (i.app (towerStage 0)) (terminal.from (F.obj (towerStage 0))))
    (hStep : ∀ n, HasLiftingProperty (i.app (towerStage (n + 1))) (F.map (natTowerStep n))) :
    ∃ g : B ⟶ F, i ≫ g = f := by
  have hNatStep : ∀ n : ℕ,
      B.map (natTowerStep n) ≫ (buildTowerLift i f h0 hStep n).1 =
        (buildTowerLift i f h0 hStep (n + 1)).1 ≫ F.map (natTowerStep n) := by
    intro n
    dsimp only [buildTowerLift]
    let prev := buildTowerLift i f h0 hStep n
    let sq : CommSq (f.app (towerStage (n + 1))) (i.app (towerStage (n + 1)))
        (F.map (natTowerStep n)) (B.map (natTowerStep n) ≫ prev.1) :=
      ⟨by rw [← Category.assoc, ← i.naturality, Category.assoc, prev.2, f.naturality]⟩
    exact (((hStep n).sq_hasLift sq).exists_lift.some.fac_right).symm
  refine ⟨{ app j := (buildTowerLift i f h0 hStep j.unop.down).1
            naturality _ _ k := natTrans_naturality_of_natTowerStep
              (fun n ↦ (buildTowerLift i f h0 hStep n).1) hNatStep k }, ?_⟩
  exact NatTrans.ext (funext fun j ↦ (buildTowerLift i f h0 hStep j.unop.down).2)

/-- A strict limit of a Kan-fibration tower with Kan `0`-th stage is a Kan complex. -/
theorem kanComplex_of_isLimit_fibrationTower (F : NatTower.{v} ⥤ SSet.{v})
    (h₀ : (F.obj (towerStage 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (natTowerStep n)))
    {c : Cone F} (hc : IsLimit c) :
    c.pt.KanComplex := by
  change IsFibrant c.pt
  rw [isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  refine ⟨fun {f g} sq ↦ ?_⟩
  let fConst : (Functor.const NatTower.{v}).obj A ⟶ F :=
    { app n := f ≫ c.π.app n
      naturality _ _ k := by
        change 𝟙 A ≫ f ≫ c.π.app _ = (f ≫ c.π.app _) ≫ F.map k
        rw [Category.id_comp, Category.assoc, c.w] }
  have hLift0 : HasLiftingProperty j (terminal.from (F.obj (towerStage 0))) := by
    have : Fibration (terminal.from (F.obj (towerStage 0))) := (isFibrant_iff _).1 h₀
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance _ hj
  have hLiftStep (n : ℕ) : HasLiftingProperty j (F.map (natTowerStep n)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 (hFib n) _ hj
  obtain ⟨gNat, hgNat⟩ := exists_tower_natTrans_lift
    ((Functor.const NatTower.{v}).map j) fConst hLift0 hLiftStep
  let sCone : Cone F := { pt := B, π := gNat }
  refine ⟨⟨hc.lift sCone, ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply hc.hom_ext
  intro n
  rw [Category.assoc, hc.fac]
  exact NatTrans.congr_app hgNat n

/-- Every Kan-fibration tower `F : NatTower.{v} ⥤ SSet.{v}` with Kan `0`-th stage is injectively
fibrant in the Kan–Quillen model structure. -/
theorem isInjectivelyFibrant_of_fibrationTower (F : NatTower.{v} ⥤ SSet.{v})
    (h₀ : (F.obj (towerStage 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (natTowerStep n))) :
    @IsInjectivelyFibrant NatTower.{v} _ SSet.{v} _ kanQuillenModelCategory F := by
  let : ModelCategory SSet.{v} := kanQuillenModelCategory
  intro A B i hi
  have hiTriv (n : ℕ) : trivialCofibrations SSet.{v} (i.app (towerStage n)) :=
    ⟨hi.1 (towerStage n), hi.2 (towerStage n)⟩
  have h0 : HasLiftingProperty (i.app (towerStage 0)) (terminal.from (F.obj (towerStage 0))) := by
    have : Fibration (terminal.from (F.obj (towerStage 0))) := (isFibrant_iff _).1 h₀
    have hMem : (trivialCofibrations SSet.{v}).rlp (terminal.from (F.obj (towerStage 0))) := by
      rw [trivialCofibrations_rlp]; exact mem_fibrations _
    exact hMem _ (hiTriv 0)
  have hStep (n : ℕ) : HasLiftingProperty (i.app (towerStage (n + 1))) (F.map (natTowerStep n)) := by
    have : Fibration (F.map (natTowerStep n)) := hFib n
    have hMem : (trivialCofibrations SSet.{v}).rlp (F.map (natTowerStep n)) := by
      rw [trivialCofibrations_rlp]; exact mem_fibrations _
    exact hMem _ (hiTriv (n + 1))
  refine ⟨fun {f _} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_tower_natTrans_lift i f h0 hStep
  exact ⟨⟨g, hg, (Functor.isTerminalConst NatTower.{v} terminalIsTerminal).hom_ext _ _⟩⟩

/-- Every cone of a Kan-fibration tower whose comparison map to a strict limit cone is a weak
homotopy equivalence is a homotopy limit. -/
theorem isHomotopyLimit_of_weakEquivalence_to_fibrationTower (F : NatTower.{v} ⥤ SSet.{v})
    (h₀ : (F.obj (towerStage 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (natTowerStep n)))
    {c c' : Cone F} (hc' : IsLimit c')
    (α : c.pt ⟶ c'.pt) (hα : ∀ n, α ≫ c'.π.app n = c.π.app n)
    (hWeq : simplicialGeometricWeakEquivalences α) :
    @IsHomotopyLimit NatTower.{v} _ SSet.{v} _ kanQuillenModelCategory _ F c := by
  let : ModelCategory SSet.{v} := kanQuillenModelCategory
  let R : InjectiveFibrantReplacement F :=
    { diagram := F
      hom := 𝟙 F
      weakEquivalence := fun _ ↦ (weakEquivalences SSet.{v}).id_mem _
      fibrant := isInjectivelyFibrant_of_fibrationTower F h₀ hFib }
  refine (isHomotopyLimit_kanQuillen_iff c R hc').2 ?_
  have hEq : hc'.lift ((Cone.postcompose (𝟙 F)).obj c) = α := by
    apply hc'.hom_ext
    intro j
    rw [hc'.fac]
    exact (Category.comp_id _).trans (hα j).symm
  rw [hEq]
  exact hWeq

/-- Every strict limit cone of a Kan-fibration tower with Kan `0`-th stage is a homotopy limit
in the Kan–Quillen model structure. -/
theorem isHomotopyLimit_of_isLimit_fibrationTower (F : NatTower.{v} ⥤ SSet.{v})
    (h₀ : (F.obj (towerStage 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (natTowerStep n)))
    {c : Cone F} (hc : IsLimit c) :
    @IsHomotopyLimit NatTower.{v} _ SSet.{v} _ kanQuillenModelCategory _ F c :=
  isHomotopyLimit_of_weakEquivalence_to_fibrationTower F h₀ hFib hc (𝟙 c.pt)
    (fun _ ↦ Category.id_comp _) (simplicialGeometricWeakEquivalences.id_mem _)

/-- Every strict limit cone of a Kan-fibration tower with Kan `0`-th stage yields a limit diagram
in `spaces.{v}`. -/
theorem isLimitDiagram_strictKanConeNerve_of_fibrationTower (F : NatTower.{v} ⥤ SSet.{v})
    (h₀ : (F.obj (towerStage 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (natTowerStep n)))
    {c : Cone F} (hc : IsLimit c) :
    have hF : ∀ j : NatTower.{v}, (F.obj j).KanComplex := fun j ↦ by
      obtain ⟨⟨n⟩⟩ := j
      induction n with
      | zero => exact h₀
      | succ n ih =>
        let : (F.obj (towerStage n)).KanComplex := ih
        let : Fibration (F.map (natTowerStep n)) := hFib n
        exact isFibrant_of_fibration (F.map (natTowerStep n))
    IsLimitDiagram (strictKanConeNerve c hF (kanComplex_of_isLimit_fibrationTower F h₀ hFib hc)) := by
  intro hF
  exact (isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit c hF
    (kanComplex_of_isLimit_fibrationTower F h₀ hFib hc)).2
    (isHomotopyLimit_of_isLimit_fibrationTower F h₀ hFib hc)

end KanFibrationTowers

/-! ### Section 2: Strict limits of categorical-fibration towers in `largeCatInfinity` -/

section CategoricalFibrationTowers

/-- A strict limit of a tower of quasicategories with categorical-fibration transitions is a
quasicategory. -/
theorem quasicategory_of_isLimit_categoricalFibrationTower (G : NatTower.{v} ⥤ SSet.{v})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (G.map (natTowerStep n)))
    {c : Cone G} (hc : IsLimit c) :
    c.pt.Quasicategory := by
  refine ⟨fun n i f h0 hn ↦ ?_⟩
  let fConst : (Functor.const NatTower.{v}).obj (Λ[n + 2, i] : SSet.{v}) ⟶ G :=
    { app k := f ≫ c.π.app k
      naturality _ _ m := by
        change 𝟙 (Λ[n + 2, i] : SSet.{v}) ≫ f ≫ c.π.app _ = (f ≫ c.π.app _) ≫ G.map m
        rw [Category.id_comp, Category.assoc, c.w] }
  have hLift0 : HasLiftingProperty (Λ[n + 2, i].ι : (Λ[n + 2, i] : SSet.{v}) ⟶ Δ[n + 2])
      (terminal.from (G.obj (towerStage 0))) := by
    let : (G.obj (towerStage 0)).Quasicategory := hQ 0
    exact ⟨fun {a b} _ ↦ by
      obtain ⟨l, hl⟩ := Quasicategory.hornFilling h0 hn a
      exact ⟨⟨l, hl.symm, terminalIsTerminal.hom_ext _ _⟩⟩⟩
  have hLiftStep (k : ℕ) :
      HasLiftingProperty (Λ[n + 2, i].ι : (Λ[n + 2, i] : SSet.{v}) ⟶ Δ[n + 2])
        (G.map (natTowerStep k)) := by
    let : (G.obj (towerStage k)).Quasicategory := hQ k
    let : (G.obj (towerStage (k + 1))).Quasicategory := hQ (k + 1)
    have hInner : InnerFibration (G.map (natTowerStep k)) :=
      ((quasicategoryIsofibrations_iff _).1
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib k))).1
    exact hInner.mem _ (innerHornInclusions.intro i h0 hn)
  obtain ⟨gNat, hgNat⟩ := exists_tower_natTrans_lift
    ((Functor.const NatTower.{v}).map (Λ[n + 2, i].ι : (Λ[n + 2, i] : SSet.{v}) ⟶ Δ[n + 2]))
    fConst hLift0 hLiftStep
  let sCone : Cone G := { pt := Δ[n + 2], π := gNat }
  refine ⟨hc.lift sCone, ?_⟩
  symm
  apply hc.hom_ext
  intro k
  rw [Category.assoc, hc.fac]
  exact NatTrans.congr_app hgNat k

/-- The equivalence-core tower `n ↦ equivalenceCore (G.obj n)` of a tower
`G : NatTower.{v} ⥤ SSet.{v}`. -/
@[expose] def equivalenceCoreTower (G : NatTower.{v} ⥤ SSet.{v}) : NatTower.{v} ⥤ SSet.{v} where
  obj n := (equivalenceCore (G.obj n) : SSet.{v})
  map f := equivalenceCoreMap (G.map f)
  map_id n := by
    apply (cancel_mono (equivalenceCore (G.obj n)).ι).1
    rw [equivalenceCoreMap_ι, G.map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply (cancel_mono (equivalenceCore _).ι).1
    rw [equivalenceCoreMap_ι, Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι_assoc,
      G.map_comp]

/-- The cone of equivalence cores induced by a cone `c : Cone G`. -/
@[expose] def equivalenceCoreTowerCone {G : NatTower.{v} ⥤ SSet.{v}} (c : Cone G) :
    Cone (equivalenceCoreTower G) where
  pt := (equivalenceCore c.pt : SSet.{v})
  π :=
    { app n := equivalenceCoreMap (c.π.app n)
      naturality m n f := by
        apply (cancel_mono (equivalenceCore (G.obj n)).ι).1
        change (𝟙 (equivalenceCore c.pt : SSet.{v}) ≫ equivalenceCoreMap (c.π.app n)) ≫
            (equivalenceCore (G.obj n)).ι =
          (equivalenceCoreMap (c.π.app m) ≫ equivalenceCoreMap (G.map f)) ≫
            (equivalenceCore (G.obj n)).ι
        rw [Category.id_comp, Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι,
          equivalenceCoreMap_ι_assoc, c.w]
        rfl }

/-- `equivalenceCore` preserves strict limits of towers of quasicategories with
categorical-fibration transitions. -/
def isLimit_equivalenceCore_of_categoricalFibrationTower (G : NatTower.{v} ⥤ SSet.{v})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (G.map (natTowerStep n)))
    {c : Cone G} (hc : IsLimit c) :
    IsLimit (equivalenceCoreTowerCone c) := by
  let F := equivalenceCoreTower G
  have h0Kan : (F.obj (towerStage 0)).KanComplex := by
    let : (G.obj (towerStage 0)).Quasicategory := hQ 0
    exact kanComplex_equivalenceCore _
  have hStepFib (n : ℕ) : Fibration (F.map (natTowerStep n)) := by
    let : (G.obj (towerStage n)).Quasicategory := hQ n
    let : (G.obj (towerStage (n + 1))).Quasicategory := hQ (n + 1)
    exact fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib n))
  have hLimKan : (limit F).KanComplex :=
    kanComplex_of_isLimit_fibrationTower F h0Kan hStepFib (limit.isLimit F)
  let limConeG : Cone G :=
    { pt := limit F
      π :=
        { app n := limit.π F n ≫ (equivalenceCore (G.obj n)).ι
          naturality m n f := by
            change 𝟙 (limit F) ≫ limit.π F n ≫ (equivalenceCore (G.obj n)).ι =
              (limit.π F m ≫ (equivalenceCore (G.obj m)).ι) ≫ G.map f
            rw [Category.id_comp, Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc]
            exact (congrArg (· ≫ _) (limit.w F f)).symm } }
  let toPt : limit F ⟶ c.pt := hc.lift limConeG
  let toCore : limit F ⟶ (equivalenceCore c.pt : SSet.{v}) :=
    (equivalenceCoreLiftEquiv (limit F) c.pt).symm toPt
  have hToCore_ι : toCore ≫ (equivalenceCore c.pt).ι = toPt :=
    (equivalenceCoreLiftEquiv (limit F) c.pt).apply_symm_apply toPt
  let fromCore : (equivalenceCore c.pt : SSet.{v}) ⟶ limit F :=
    limit.lift F (equivalenceCoreTowerCone c)
  have hFromTo : fromCore ≫ toCore = 𝟙 _ := by
    apply (cancel_mono (equivalenceCore c.pt).ι).1
    rw [Category.assoc, hToCore_ι, Category.id_comp]
    apply hc.hom_ext
    intro n
    rw [Category.assoc, hc.fac]
    change fromCore ≫ limit.π F n ≫ (equivalenceCore (G.obj n)).ι =
      (equivalenceCore c.pt).ι ≫ c.π.app n
    rw [← Category.assoc, limit.lift_π]
    exact equivalenceCoreMap_ι (c.π.app n)
  have hToFrom : toCore ≫ fromCore = 𝟙 _ := by
    apply limit.hom_ext
    intro n
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    apply (cancel_mono (equivalenceCore (G.obj n)).ι).1
    rw [Category.assoc]
    change toCore ≫ equivalenceCoreMap (c.π.app n) ≫ (equivalenceCore (G.obj n)).ι = _
    rw [equivalenceCoreMap_ι, ← Category.assoc, hToCore_ι, hc.fac]
  let e : (equivalenceCore c.pt : SSet.{v}) ≅ limit F :=
    ⟨fromCore, toCore, hFromTo, hToFrom⟩
  refine IsLimit.ofIsoLimit (limit.isLimit F) (Cone.ext e.symm fun n ↦ ?_)
  symm
  change toCore ≫ equivalenceCoreMap (c.π.app n) = limit.π F n
  apply (cancel_mono (equivalenceCore (G.obj n)).ι).1
  rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, hToCore_ι, hc.fac]

/-- The cone poset with a bottom element `apex` and inverse-tower stages `stage n` ordered by
`stage m ≤ stage n ↔ n.down ≤ m.down` (matching `NatTower.{v}`). -/
inductive TowerConePoset : Type v where
  | apex
  | stage (n : ULift.{v} ℕ)

instance : PartialOrder TowerConePoset.{v} where
  le a b := match a, b with
    | .apex, _ => True
    | .stage _, .apex => False
    | .stage m, .stage n => n.down ≤ m.down
  le_refl a := by cases a with | apex => trivial | stage n => exact le_rfl
  le_trans a b c hab hbc := by
    cases a with
    | apex => trivial
    | stage m =>
      cases b with
      | apex => exact False.elim hab
      | stage k =>
        cases c with
        | apex => exact False.elim hbc
        | stage n => exact le_trans hbc hab
  le_antisymm a b hab hba := by
    cases a with
    | apex => cases b with | apex => rfl | stage _ => exact False.elim hba
    | stage m =>
      cases b with
      | apex => exact False.elim hab
      | stage n =>
        have h : m.down = n.down := le_antisymm hba hab
        exact congrArg TowerConePoset.stage (ULift.ext h)

/-- The inclusion `NatTower.{v} ⥤ TowerConePoset.{v}` sending `op m` to `stage m`. -/
@[expose] def towerConeIncl : NatTower.{v} ⥤ TowerConePoset.{v} where
  obj n := .stage n.unop
  map f := homOfLE (X := TowerConePoset.{v}) (ULift.up_le.1 (leOfHom f.unop))

/-- The cone in `TowerConePoset.{v}` with apex `.apex` over `towerConeIncl`. -/
@[expose] def towerConeInPoset : Cone towerConeIncl.{v} where
  pt := (.apex : TowerConePoset.{v})
  π :=
    { app _ := homOfLE (X := TowerConePoset.{v}) trivial
      naturality _ _ _ := Subsingleton.elim _ _ }

/-- Functor `OrdinaryLeftCone NatTower.{v} ⥤ TowerConePoset.{v}` identifying the left cone with
the poset `TowerConePoset.{v}`. -/
private def leftConeToTowerConePoset : OrdinaryLeftCone NatTower.{v} ⥤ TowerConePoset.{v} :=
  Join.mkFunctor ((Functor.const _).obj (.apex : TowerConePoset.{v})) towerConeIncl.{v}
    { app _ := homOfLE (X := TowerConePoset.{v}) trivial
      naturality _ _ _ := Subsingleton.elim _ _ }

private theorem towerConePoset_comp_leftCone :
    nerveLeftCone (OrdinaryLeftCone.cone NatTower.{v}) ≫ nerveMap leftConeToTowerConePoset.{v} =
      nerveLeftCone towerConeInPoset.{v} := by
  rw [nerveLeftCone_nerveMap]
  rfl

/-- Object assignment for `strictTowerPosetFunctor`. -/
@[expose] def strictTowerPosetObj (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory)
    (x : TowerConePoset.{u + 2}) : SmallQuasicategory.{u + 1} :=
  match x with
  | .apex => ⟨c.pt, hPtQ⟩
  | .stage n => ⟨G.obj (towerStage n.down), hQ n.down⟩

/-- Morphism assignment for `strictTowerPosetFunctor`. -/
@[expose] def strictTowerPosetMap (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory)
    {a b : TowerConePoset.{u + 2}} (h : a ≤ b) :
    (strictTowerPosetObj G hQ c hPtQ a).1 ⟶ (strictTowerPosetObj G hQ c hPtQ b).1 :=
  match a, b, h with
  | .apex, .apex, _ => 𝟙 c.pt
  | .apex, .stage n, _ => c.π.app (towerStage n.down)
  | .stage _, .stage _, hmn => G.map (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 hmn)).op
  | .stage _, .apex, h => False.elim h

private theorem strictTowerPosetMap_id (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) (a : TowerConePoset.{u + 2}) :
    strictTowerPosetMap G hQ c hPtQ (le_refl a) = 𝟙 (strictTowerPosetObj G hQ c hPtQ a).1 := by
  cases a with
  | apex => rfl
  | stage n =>
    dsimp only [strictTowerPosetMap, strictTowerPosetObj]
    have hId : (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (le_refl n.down))).op =
        𝟙 (towerStage.{u + 1} n.down) := Subsingleton.elim _ _
    rw [hId, G.map_id]

private theorem strictTowerPosetMap_comp (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory)
    {a b d : TowerConePoset.{u + 2}} (hab : a ≤ b) (hbd : b ≤ d) :
    strictTowerPosetMap G hQ c hPtQ (hab.trans hbd) =
      strictTowerPosetMap G hQ c hPtQ hab ≫ strictTowerPosetMap G hQ c hPtQ hbd := by
  cases a with
  | apex =>
    cases b with
    | apex =>
      cases d with
      | apex => exact (Category.id_comp _).symm
      | stage n => exact (Category.id_comp _).symm
    | stage m =>
      cases d with
      | apex => exact False.elim hbd
      | stage n => exact (c.w (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 hbd)).op).symm
  | stage l =>
    cases b with
    | apex => exact False.elim hab
    | stage m =>
      cases d with
      | apex => exact False.elim hbd
      | stage n =>
        dsimp only [strictTowerPosetMap]
        rw [← G.map_comp]
        congr 1

/-- Lift a tower `G : NatTower.{u + 1} ⥤ SSet.{u + 1}` and cone `c` to an ordinary functor
`TowerConePoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}`. -/
@[expose] def strictTowerPosetFunctor (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) :
    TowerConePoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} where
  obj a := strictTowerPosetObj G hQ c hPtQ a
  map {a b} h :=
    (eHomEquiv SSet.{u + 2}).symm
      (catInfinity.homPointEquiv (strictTowerPosetObj G hQ c hPtQ a)
        (strictTowerPosetObj G hQ c hPtQ b)
        (strictTowerPosetMap G hQ c hPtQ (leOfHom h)))
  map_id a := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, strictTowerPosetMap_id]
    exact catInfinity.homPointEquiv_id _
  map_comp {a b d} f g := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.homPointEquiv _ _
      (strictTowerPosetMap G hQ c hPtQ ((leOfHom f).trans (leOfHom g))) = _
    rw [strictTowerPosetMap_comp]
    exact catInfinity.homPointEquiv_comp _ _

/-- The cone in `largeCatInfinity.{u}` associated to a strict cone `c` of quasicategories over
`G : NatTower.{u + 1} ⥤ SSet.{u + 1}`. -/
@[expose] def strictTowerCone (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (c : Cone G) (hPtQ : c.pt.Quasicategory) :
    simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ largeCatInfinity.{u} :=
  nerveLeftCone towerConeInPoset.{u + 2} ≫
    nerveMap (strictTowerPosetFunctor G hQ c hPtQ) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})

/-- Reindex a functor `NatTower.{u + 1} ⥤ A` to `NatTower.{u + 2} ⥤ A` (changing only the
universe of `ULift ℕ`). -/
private def reindexDown : NatTower.{u + 2} ⥤ NatTower.{u + 1} where
  obj n := towerStage n.unop.down
  map f := (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (ULift.up_le.1 (leOfHom f.unop)))).op

private def reindexUp : NatTower.{u + 1} ⥤ NatTower.{u + 2} where
  obj n := towerStage n.unop.down
  map f := (homOfLE (X := ULift.{u + 2} ℕ) (ULift.up_le.2 (ULift.up_le.1 (leOfHom f.unop)))).op

private theorem strictKanDiagramNerve_congr' {C : Type v} [SmallCategory C]
    {F G : C ⥤ SSet.{v}} (h : F = G)
    (hF : ∀ a, (F.obj a).KanComplex) (hG : ∀ a, (G.obj a).KanComplex) :
    strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
  subst h; rfl

/-- Helper: for a fixed probe `Z`, the represented cone `cH` over `NatTower.{u + 2}` is a
homotopy limit in the Kan–Quillen model structure. -/
private theorem isHomotopyLimit_strictTowerCone_hom
    (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (G.map (natTowerStep n)))
    {c c' : Cone G} (hPtQ : c.pt.Quasicategory) (hc' : IsLimit c')
    (α : c.pt ⟶ c'.pt) (hα : ∀ n, α ≫ c'.π.app n = c.π.app n)
    (hCat : SSet.categoricalEquivalences α)
    (Z : SmallQuasicategory.{u + 1})
    (H : NatTower.{u + 2} ⥤ SSet.{u + 2})
    (hHobj : ∀ a : NatTower.{u + 2}, H.obj a = (Z ⟶[SSet.{u + 2}]
      (⟨G.obj (towerStage a.unop.down), hQ a.unop.down⟩ : SmallQuasicategory.{u + 1})))
    (hHmap : ∀ {a b : NatTower.{u + 2}} (g : a ⟶ b),
      H.map g = eqToHom (hHobj a) ≫
        eHomWhiskerLeft SSet.{u + 2}
          (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
          ((eHomEquiv SSet.{u + 2}).symm
            (catInfinity.homPointEquiv
              ⟨G.obj (towerStage a.unop.down), hQ a.unop.down⟩
              ⟨G.obj (towerStage b.unop.down), hQ b.unop.down⟩
              (G.map (reindexDown.map g)))) ≫
        eqToHom (hHobj b).symm)
    (cH : Cone H)
    (hcHpt : cH.pt = (Z ⟶[SSet.{u + 2}] (⟨c.pt, hPtQ⟩ : SmallQuasicategory.{u + 1})))
    (hcHπ : ∀ a : NatTower.{u + 2},
      cH.π.app a = eqToHom hcHpt ≫
        eHomWhiskerLeft SSet.{u + 2}
          (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Z)
          ((eHomEquiv SSet.{u + 2}).symm
            (catInfinity.homPointEquiv ⟨c.pt, hPtQ⟩
              ⟨G.obj (towerStage a.unop.down), hQ a.unop.down⟩
              (c.π.app (reindexDown.obj a)))) ≫
        eqToHom (hHobj a).symm) :
    @IsHomotopyLimit NatTower.{u + 2} _ SSet.{u + 2} _ kanQuillenModelCategory _ H cH := by
  let : c'.pt.Quasicategory := quasicategory_of_isLimit_categoricalFibrationTower G hQ hFib hc'
  let GZ : NatTower.{u + 1} ⥤ SSet.{u + 1} := G ⋙ ihom Z.1
  have hQ_GZ (n : ℕ) : (GZ.obj (towerStage n)).Quasicategory := by
    let : (G.obj (towerStage n)).Quasicategory := hQ n
    exact functorSimplicialSet_quasicategory Z.1 (G.obj (towerStage n))
  have hFib_GZ (n : ℕ) : SSet.categoricalFibrations (GZ.map (natTowerStep n)) := by
    let : (G.obj (towerStage n)).Quasicategory := hQ n
    let : (G.obj (towerStage (n + 1))).Quasicategory := hQ (n + 1)
    have hpIso : quasicategoryIsofibrations (G.map (natTowerStep n)) :=
      (categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib n)
    exact categoricalFibrations_of_quasicategoryIsofibrations (isofibration_ihomMap hpIso Z.1)
  let c'GZ : Cone GZ := (ihom Z.1).mapCone c'
  have hc'GZ : IsLimit c'GZ := isLimitOfPreserves (ihom Z.1) hc'
  let K0 : NatTower.{u + 1} ⥤ SSet.{u + 2} :=
    equivalenceCoreTower GZ ⋙ SSet.uliftFunctor.{u + 2, u + 1}
  let K : NatTower.{u + 2} ⥤ SSet.{u + 2} := reindexDown.{u} ⋙ K0
  have hK0 : (K.obj (towerStage 0)).KanComplex := by
    let : (GZ.obj (towerStage 0)).Quasicategory := hQ_GZ 0
    exact (kanComplex_ulift_iff _).2 (kanComplex_equivalenceCore _)
  have hKFib (n : ℕ) : Fibration (K.map (natTowerStep n)) := by
    let : (GZ.obj (towerStage n)).Quasicategory := hQ_GZ n
    let : (GZ.obj (towerStage (n + 1))).Quasicategory := hQ_GZ (n + 1)
    let : Fibration ((equivalenceCoreTower GZ).map (reindexDown.map (natTowerStep n))) :=
      fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
        ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (hFib_GZ n))
    exact SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2} _
  let c'K0 : Cone K0 := (SSet.uliftFunctor.{u + 2, u + 1}).mapCone (equivalenceCoreTowerCone c'GZ)
  have hc'K0 : IsLimit c'K0 := by
    let : PreservesLimitsOfShape NatTower.{u + 1} SSet.uliftFunctor.{u + 2, u + 1} := by
      unfold SSet.uliftFunctor; infer_instance
    exact isLimitOfPreserves SSet.uliftFunctor.{u + 2, u + 1}
      (isLimit_equivalenceCore_of_categoricalFibrationTower GZ hQ_GZ hFib_GZ hc'GZ)
  let c'K : Cone K :=
    { pt := c'K0.pt
      π :=
        { app a := c'K0.π.app (reindexDown.obj a)
          naturality _ _ k := (Category.id_comp _).trans (c'K0.w (reindexDown.map k)).symm } }
  have hc'K : IsLimit c'K :=
    { lift s := hc'K0.lift
        { pt := s.pt
          π :=
            { app n := s.π.app (reindexUp.obj n)
              naturality _ _ k := (Category.id_comp _).trans (s.w (reindexUp.map k)).symm } }
      fac s a := hc'K0.fac _ (reindexDown.obj a)
      uniq s m hm := hc'K0.uniq
        { pt := s.pt
          π :=
            { app n := s.π.app (reindexUp.obj n)
              naturality _ _ k := (Category.id_comp _).trans (s.w (reindexUp.map k)).symm } }
        m (fun n ↦ hm (reindexUp.obj n)) }
  let αK : (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom Z.1).obj c.pt) : SSet.{u + 1}) ⟶ c'K.pt :=
    (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map α))
  have hαK (a : NatTower.{u + 2}) : αK ≫ c'K.π.app a =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap ((ihom Z.1).map (c.π.app (reindexDown.obj a)))) := by
    change (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((ihom Z.1).map α)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap ((ihom Z.1).map (c'.π.app (reindexDown.obj a)))) = _
    rw [← Functor.map_comp]
    apply congrArg (SSet.uliftFunctor.{u + 2, u + 1}).map
    apply (cancel_mono (equivalenceCore _).ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι_assoc, equivalenceCoreMap_ι,
      ← Functor.map_comp, hα (reindexDown.obj a)]
    rfl
  have hαKWeq : simplicialGeometricWeakEquivalences αK := by
    let : ((ihom Z.1).obj c.pt).Quasicategory := functorSimplicialSet_quasicategory Z.1 c.pt
    let : ((ihom Z.1).obj c'.pt).Quasicategory := functorSimplicialSet_quasicategory Z.1 c'.pt
    let : (equivalenceCore ((ihom Z.1).obj c.pt) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom Z.1).obj c'.pt) : SSet.{u + 1}).KanComplex :=
      kanComplex_equivalenceCore _
    have hCatIhom : SSet.categoricalEquivalences ((ihom Z.1).map α) := hCat.ihom_map Z.1
    have hCoreWeq : simplicialGeometricWeakEquivalences (equivalenceCoreMap ((ihom Z.1).map α)) :=
      (geometric_iff_homotopyInverse _).2
        (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCatIhom)
    exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} _).2 hCoreWeq
  let eDiag : H ≅ K :=
    NatIso.ofComponents
      (fun a ↦ eqToIso (hHobj a) ≪≫
        catInfinity.homIsoULiftEquivalenceCore Z ⟨G.obj (towerStage a.unop.down), hQ _⟩)
      (fun {a b} g ↦ by
        change H.map g ≫ eqToHom (hHobj b) ≫
            (catInfinity.homIsoULiftEquivalenceCore Z ⟨G.obj (towerStage b.unop.down), hQ _⟩).hom =
          (eqToHom (hHobj a) ≫
            (catInfinity.homIsoULiftEquivalenceCore Z ⟨G.obj (towerStage a.unop.down), hQ _⟩).hom) ≫
            K.map g
        rw [hHmap g, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        congr 1
        exact homIsoULiftEquivalenceCore_naturality (Z := Z)
          (C := ⟨G.obj (towerStage a.unop.down), hQ a.unop.down⟩)
          (D := ⟨G.obj (towerStage b.unop.down), hQ b.unop.down⟩)
          (G.map (reindexDown.map g)))
  let ePt : cH.pt ≅ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom Z.1).obj c.pt) : SSet.{u + 1}) :=
    eqToIso hcHpt ≪≫ catInfinity.homIsoULiftEquivalenceCore Z ⟨c.pt, hPtQ⟩
  let : ModelCategory SSet.{u + 2} := kanQuillenModelCategory
  let RH : InjectiveFibrantReplacement H :=
    { diagram := K
      hom := eDiag.hom
      weakEquivalence := fun a ↦ (weakEquivalences SSet.{u + 2}).of_isIso _
      fibrant := isInjectivelyFibrant_of_fibrationTower K hK0 hKFib }
  refine (isHomotopyLimit_kanQuillen_iff cH RH hc'K).2 ?_
  have hLiftEq : hc'K.lift ((Cone.postcompose RH.hom).obj cH) = ePt.hom ≫ αK := by
    apply hc'K.hom_ext
    intro a
    rw [hc'K.fac, Category.assoc, hαK a]
    change cH.π.app a ≫ eqToHom (hHobj a) ≫
        (catInfinity.homIsoULiftEquivalenceCore Z ⟨G.obj (towerStage a.unop.down), hQ _⟩).hom =
      (eqToHom hcHpt ≫ (catInfinity.homIsoULiftEquivalenceCore Z ⟨c.pt, hPtQ⟩).hom) ≫ _
    rw [hcHπ a, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1
    exact homIsoULiftEquivalenceCore_naturality (Z := Z) (C := ⟨c.pt, hPtQ⟩)
      (D := ⟨G.obj (towerStage a.unop.down), hQ a.unop.down⟩)
      (c.π.app (reindexDown.obj a))
  rw [hLiftEq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance)
    hαKWeq

/-- For any functor `E : TowerConePoset.{v} ⥤ SSet.{v}` of Kan complexes, its `strictKanCone`
along `nerveLeftCone towerConeInPoset` agrees with `strictKanConeNerve` of the induced cone over
`towerConeIncl ⋙ E`. -/
private theorem strictKanCone_towerConeInPoset_eq {E : TowerConePoset.{v} ⥤ SSet.{v}}
    (hE : ∀ d : TowerConePoset.{v}, (E.obj d).KanComplex) :
    let cE : Cone (towerConeIncl.{v} ⋙ E) :=
      { pt := E.obj .apex
        π :=
          { app a := E.map (homOfLE (X := TowerConePoset.{v}) trivial :
              (.apex : TowerConePoset.{v}) ⟶ .stage a.unop)
            naturality _ _ _ := by
              change 𝟙 _ ≫ E.map _ = E.map _ ≫ E.map _
              rw [Category.id_comp, ← E.map_comp]
              exact congrArg E.map (Subsingleton.elim _ _) } }
    strictKanCone (nerveLeftCone towerConeInPoset.{v}) E hE =
      strictKanConeNerve cE (fun a ↦ hE (.stage a.unop)) (hE .apex) := by
  intro cE
  have hConeEq : leftConeToTowerConePoset.{v} ⋙ E = coneExtendToLeftCone cE := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
    · cases x <;> rfl
    · cases x with
      | left a =>
        cases y with
        | left b =>
          have hab : a = b := Subsingleton.elim a b
          subst hab
          have hf : f = 𝟙 (Join.left a) := congrArg ULift.up (Subsingleton.elim _ _)
          subst hf
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, eqToHom_refl]
          change 𝟙 (E.obj .apex) = 𝟙 (E.obj .apex) ≫ 𝟙 (E.obj .apex) ≫ 𝟙 (E.obj .apex)
          rw [Category.id_comp, Category.id_comp]
        | right b =>
          cases a with
          | up a =>
            have ha : a = 0 := Subsingleton.elim a 0
            subst ha
            have hf : f = Join.edge (ULift.up 0) b := Subsingleton.elim f _
            subst hf
            rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
            rfl
      | right a =>
        cases y with
        | left _ => exact PEmpty.elim f
        | right b =>
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
          rfl
  unfold strictKanConeNerve
  rw [← towerConePoset_comp_leftCone]
  unfold strictKanCone
  rw [Functor.map_comp, Category.assoc, strictKanDiagramNerve_restrict]
  exact congrArg ((liftLeftConeIso (nerve NatTower.{v})).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map (nerveLeftCone (OrdinaryLeftCone.cone NatTower.{v})) ≫ ·)
    (strictKanDiagramNerve_congr' hConeEq _ _)

/-- Helper proving the represented strict Kan cone at a single probe `Z : SmallQuasicategory.{u + 1}`
is a limit diagram in `spaces.{u + 1}`. -/
private theorem isLimitDiagram_strictTowerCone_hom
    (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (G.map (natTowerStep n)))
    {c c' : Cone G} (hPtQ : c.pt.Quasicategory) (hc' : IsLimit c')
    (α : c.pt ⟶ c'.pt) (hα : ∀ n, α ≫ c'.π.app n = c.π.app n)
    (hCat : SSet.categoricalEquivalences α)
    (Z : SmallQuasicategory.{u + 1}) :
    let F := strictTowerPosetFunctor G hQ c hPtQ
    IsLimitDiagram (strictKanCone (nerveLeftCone towerConeInPoset.{u + 2})
      (enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} F Z)
      (fun d ↦ catInfinity.kanComplex_hom Z (F.obj d))) := by
  intro F
  let E := enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} F Z
  have hE : ∀ d : TowerConePoset.{u + 2}, (E.obj d).KanComplex :=
    fun d ↦ catInfinity.kanComplex_hom Z (F.obj d)
  rw [strictKanCone_towerConeInPoset_eq hE]
  refine (isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit _ _ _).2 ?_
  exact isHomotopyLimit_strictTowerCone_hom G hQ hFib hPtQ hc' α hα hCat Z
    (towerConeIncl.{u + 2} ⋙ E)
    (fun _ ↦ rfl)
    (fun _ ↦ (Category.id_comp _).symm.trans (Category.comp_id _).symm)
    _ rfl
    (fun _ ↦ (Category.id_comp _).symm.trans (Category.comp_id _).symm)

/-- **Tower limit criterion in `largeCatInfinity.{u}`.** Let `G : NatTower.{u + 1} ⥤ SSet.{u + 1}`
be a tower of quasicategories whose step transitions `G(n + 1) ⟶ G(n)` are categorical fibrations,
and let `c'` be a strict limit cone over `G`. Then any cone `c` of quasicategories over `G`
equipped with a categorical equivalence `α : c.pt ⟶ c'.pt` commuting with all cone projections
yields a limit diagram `strictTowerCone G hQ c hPtQ` in `largeCatInfinity.{u}`. -/
theorem isLimitDiagram_strictTowerCone_of_categoricalEquivalence
    (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (G.map (natTowerStep n)))
    {c c' : Cone G} (hPtQ : c.pt.Quasicategory) (hc' : IsLimit c')
    (α : c.pt ⟶ c'.pt) (hα : ∀ n, α ≫ c'.π.app n = c.π.app n)
    (hCat : SSet.categoricalEquivalences α) :
    IsLimitDiagram (strictTowerCone G hQ c hPtQ) :=
  isLimitDiagram_strictCoherentCone_of_strictKanCone (B := catInfinitySimplicial.{u + 1})
    catInfinity.kanComplex_hom (strictTowerPosetFunctor G hQ c hPtQ)
    (nerveLeftCone towerConeInPoset.{u + 2})
    (isLimitDiagram_strictTowerCone_hom G hQ hFib hPtQ hc' α hα hCat)

/-- **Strict categorical-fibration tower limits in `largeCatInfinity.{u}`.**
Specialization of `isLimitDiagram_strictTowerCone_of_categoricalEquivalence` to `α = 𝟙 c.pt`. -/
theorem isLimitDiagram_strictTower_largeCatInfinity (G : NatTower.{u + 1} ⥤ SSet.{u + 1})
    (hQ : ∀ n : ℕ, (G.obj (towerStage n)).Quasicategory)
    (hFib : ∀ n : ℕ, SSet.categoricalFibrations (G.map (natTowerStep n)))
    {c : Cone G} (hc : IsLimit c) :
    IsLimitDiagram (strictTowerCone G hQ c
      (quasicategory_of_isLimit_categoricalFibrationTower G hQ hFib hc)) :=
  isLimitDiagram_strictTowerCone_of_categoricalEquivalence G hQ hFib _ hc (𝟙 c.pt)
    (fun _ ↦ Category.id_comp _) (SSet.categoricalEquivalences.id_mem _)

end CategoricalFibrationTowers

/-! ### Section 3: Open restriction is a categorical fibration and `LTop`-morphism -/

section OpenRestrictionFibration

/-- Precomposition along a monomorphism of simplicial sets restricts to a categorical fibration
between replete full subcategories of functor quasicategories. -/
theorem categoricalFibrations_fullSubcategoryPre_of_mono {A B C : SSet.{v}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i]
    {P : ObjectProperty ((ihom B).obj C).HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {Q : ObjectProperty ((ihom A).obj C).HomotopyCategory}
    (h : ∀ F : B ⟶ C,
      functionSpaceVertexEquiv B C F ∈ (fullSubcategory _ P).obj (Opposite.op ⦋0⦌) →
        functionSpaceVertexEquiv A C (i ≫ F) ∈ (fullSubcategory _ Q).obj (Opposite.op ⦋0⦌)) :
    SSet.categoricalFibrations (fullSubcategoryPre i h) := by
  let : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory B C
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
  let : (fullSubcategory _ P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let : (fullSubcategory _ Q : SSet.{v}).Quasicategory := fullSubcategory_quasicategory Q
  have hPreIso : quasicategoryIsofibrations ((pre i).app C) :=
    quasicategoryIsofibrations_pre_of_mono i C
  have hPreSplit := (quasicategoryIsofibrations_iff _).1 hPreIso
  apply categoricalFibrations_of_quasicategoryIsofibrations
  rw [quasicategoryIsofibrations_iff]
  refine ⟨⟨fun _ _ j hj ↦ ?_⟩, ⟨fun {f g} sq ↦ ?_⟩⟩
  · cases hj with
    | @intro n k h0 hn =>
      refine ⟨fun {f g} sq ↦ ?_⟩
      have sq' : CommSq (f ≫ (fullSubcategory _ P).ι)
          (Λ[n + 2, k].ι : (Λ[n + 2, k] : SSet.{v}) ⟶ Δ[n + 2])
          ((pre i).app C) (g ≫ (fullSubcategory _ Q).ι) :=
        ⟨by rw [Category.assoc, ← fullSubcategoryPre_ι i h, ← Category.assoc, sq.w, Category.assoc]⟩
      obtain ⟨l, hlLeft, hlRight⟩ :=
        (hPreSplit.1.mem _ (innerHornInclusions.intro k h0 hn)).sq_hasLift sq'
      have hRange : Subcomplex.range l ≤ fullSubcategory _ P := by
        apply range_le_fullSubcategory_of_vertices
        intro v
        have hMemHorn : v ∈ Λ[n + 2, k].obj (Opposite.op ⦋0⦌) := by
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
          have hCard : (Finset.univ.erase k |>.erase j).Nonempty := by
            rw [← Finset.card_pos]
            have h1 : (Finset.univ.erase k).card = n + 2 := by simp
            have h2 : ((Finset.univ.erase k).erase j).card ≥ (Finset.univ.erase k).card - 1 :=
              Finset.pred_card_le_card_erase
            omega
          obtain ⟨m, hm⟩ := hCard
          refine ⟨⟨m, (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1⟩, ?_⟩
          rw [stdSimplex.mem_face_iff]; intro t
          rw [Finset.mem_compl, Finset.mem_singleton]
          exact (Finset.mem_erase.1 hm).1.symm
        have hVal : l.app (Opposite.op ⦋0⦌) v =
            ((fullSubcategory _ P).ι.app (Opposite.op ⦋0⦌))
              (f.app (Opposite.op ⦋0⦌) ⟨v, hMemHorn⟩) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hlLeft (Opposite.op ⦋0⦌)) ⟨v, hMemHorn⟩
        rw [hVal]
        exact (mem_fullSubcategory_obj_zero P _).1 (f.app (Opposite.op ⦋0⦌) ⟨v, hMemHorn⟩).property
      refine ⟨⟨Subcomplex.lift l hRange, ?_, ?_⟩⟩
      · apply (cancel_mono (fullSubcategory _ P).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, hlLeft]
      · apply (cancel_mono (fullSubcategory _ Q).ι).1
        rw [Category.assoc, fullSubcategoryPre_ι i h, ← Category.assoc, Subcomplex.lift_ι, hlRight]
  · -- Lift against `coherentIso.sourceInclusion : Δ[0] ⟶ coherentIso`.
    have sq' : CommSq (f ≫ (fullSubcategory _ P).ι) coherentIso.sourceInclusion
        ((pre i).app C) (g ≫ (fullSubcategory _ Q).ι) :=
      ⟨by rw [Category.assoc, ← fullSubcategoryPre_ι i h, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨l, hlLeft, hlRight⟩ := hPreSplit.2.sq_hasLift sq'
    have hRange : Subcomplex.range l ≤ fullSubcategory _ P := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let x0 : (fullSubcategory _ P : SSet.{v}) _⦋0⦌ :=
        f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have hx0 : l.app (Opposite.op ⦋0⦌) (coherentIso.sourceInclusion.app (Opposite.op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = x0.1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hlLeft (Opposite.op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
      -- Every two vertices of `coherentIso` are isomorphic in `coherentIso.HomotopyCategory`.
      have hIsoV : Nonempty (HomotopyCategory.mk (coherentIso.sourceInclusion.app (Opposite.op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) ≅ HomotopyCategory.mk v) := by
        let J := SSet.coherentIso.{v}
        have htriv : (MorphismProperty.monomorphisms SSet.{v}).rlp
            (stdSimplex.isTerminalObj₀.from J) := by
          let eT : (⊤_ SSet.{v}) ≅ (Δ[0] : SSet.{v}) :=
            terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
          have hfac : stdSimplex.isTerminalObj₀.from J = terminal.from J ≫ eT.hom :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hfac]
          intro U V j hj
          have := SSet.coherentIso.rlp_terminal_from j hj
          infer_instance
        have hTerm : SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from J) :=
          SSet.categoricalEquivalence_of_rlp_monomorphisms htriv
        have hFF : SimplicialMap.IsFullyFaithful (stdSimplex.isTerminalObj₀.from J) :=
          (SimplicialMap.isGeometricEquivalence_iff (stdSimplex.isTerminalObj₀.from J)).1
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hTerm) |>.1
        obtain ⟨ff⟩ := hFF.ordinary
        have heqT : (stdSimplex.isTerminalObj₀.from J).app (Opposite.op ⦋0⦌)
            (coherentIso.sourceInclusion.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
            (stdSimplex.isTerminalObj₀.from J).app (Opposite.op ⦋0⦌) v :=
          stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        exact ⟨ff.preimageIso (eqToIso (congrArg HomotopyCategory.mk heqT))⟩
      obtain ⟨hIsoV⟩ := hIsoV
      have hIsoImg : HomotopyCategory.mk x0.1 ≅ HomotopyCategory.mk (l.app (Opposite.op ⦋0⦌) v) := by
        rw [← hx0]
        exact (SSet.mapHomotopyCategory l).mapIso hIsoV
      exact P.prop_of_iso hIsoImg ((mem_fullSubcategory_obj_zero P x0.1).1 x0.2)
    refine ⟨⟨Subcomplex.lift l hRange, ?_, ?_⟩⟩
    · apply (cancel_mono (fullSubcategory _ P).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, hlLeft]
    · apply (cancel_mono (fullSubcategory _ Q).ι).1
      rw [Category.assoc, fullSubcategoryPre_ι i h, ← Category.assoc, Subcomplex.lift_ι, hlRight]

/-- Being a sheaf with values in a quasicategory `C` is closed under isomorphism in the homotopy
category of presheaves. -/
private theorem isClosedUnderIsomorphisms_sheafObjects (Y : Type v) [TopologicalSpace Y]
    (C : SSet.{v}) [C.Quasicategory] :
    (sheafObjects Y C).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    cases x with | mk x =>
    cases y with | mk y =>
    let F := (functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) C).symm x
    let G := (functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) C).symm y
    have hF : IsSheaf F := hx
    change IsSheaf G
    intro U S hS
    have hF' := hF U S hS
    let coneF := posetCone (· ∈ S) U ≫ F
    let coneG := posetCone (· ∈ S) U ≫ G
    have hcone : HomotopyCategory.mk (functionSpaceVertexEquiv _ C coneF) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ C coneG) := by
      have he' := (SSet.mapHomotopyCategory ((pre (posetCone (· ∈ S) U)).app C)).mapIso e
      have hxEq : functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) C F = x :=
        Equiv.apply_symm_apply _ _
      have hyEq : functionSpaceVertexEquiv (nerve (Opens Y)ᵒᵖ) C G = y :=
        Equiv.apply_symm_apply _ _
      exact eqToIso (congrArg HomotopyCategory.mk
          ((functionSpaceVertexEquiv_pre _ _).symm.trans (congrArg _ hxEq))) ≪≫
        he' ≪≫ eqToIso (congrArg HomotopyCategory.mk
          ((congrArg _ hyEq.symm).trans (functionSpaceVertexEquiv_pre _ _)))
    exact (isLimitDiagram_iff_of_areHomotopic
      ((areHomotopic_iff_functionSpaceIsoClass_eq coneF coneG).2 (Quotient.sound ⟨hcone⟩))).1 hF'

/-- Restriction of sheaves along any open embedding is a categorical fibration. -/
theorem categoricalFibrations_sheafOpenRestriction {V Y : Type v} [TopologicalSpace V]
    [TopologicalSpace Y] {j : C(V, Y)} (hj : IsOpenEmbedding j) (C : SSet.{v}) [C.Quasicategory] :
    SSet.categoricalFibrations (sheafOpenRestriction hj C) := by
  have : Mono (nerveMap (imageOpens hj).monotone.functor.op) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x y hxy
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hk := congrArg (fun z : ComposableArrows (Opens Y)ᵒᵖ d.unop.len ↦ (z.obj k).unop) hxy
    exact congrArg Opposite.op
      (Opens.ext ((Set.image_injective.2 hj.injective) (congrArg SetLike.coe hk)))
  have : (sheafObjects Y C).IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_sheafObjects Y C
  exact categoricalFibrations_fullSubcategoryPre_of_mono
    (i := nerveMap (imageOpens hj).monotone.functor.op) _

/-- Restriction of sheaves of spaces along any open embedding is an `LTop`-morphism. -/
theorem isLTopMorphism_sheafOpenRestriction {V Y : Type (u + 1)} [TopologicalSpace V]
    [TopologicalSpace Y] {j : C(V, Y)} (hj : IsOpenEmbedding j) :
    IsLTopMorphism.{u} (sheafOpenRestriction hj spaces.{u}) := by
  refine ⟨fun {_} _ q hq ↦ (sheafOpenRestriction_isLeftAdjoint hj spaces.{u}).isColimitDiagram_comp q hq,
    fun K _ q hq ↦ ?_⟩
  refine isLimitDiagram_sheavesOfSpace_of_evaluation _ fun O ↦ ?_
  rw [Category.assoc, sheafOpenRestriction_sheafEvaluation]
  exact (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces q).1 hq
    (imageOpens hj O)

end OpenRestrictionFibration

/-! ### Section 4: Increasing open-cover sheaf tower and descent in `Cat̂∞` and `LTop` -/

section OpenCoverDescent

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The basis of opens of `X` contained in some stage `U n` of an increasing open cover `U`. -/
@[expose] def openCoverBasis (U : ℕ → Opens X) : Set (Opens X) :=
  { V | ∃ n, V ≤ U n }

theorem isBasis_openCoverBasis {U : ℕ → Opens X} (hCover : (⋃ n, (U n : Set X)) = Set.univ) :
    Opens.IsBasis (openCoverBasis U) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hxW
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 (hCover.symm ▸ Set.mem_univ x)
  exact ⟨W ⊓ U n, ⟨n, inf_le_right⟩, ⟨hxW, hxn⟩, inf_le_left⟩

theorem inf_mem_openCoverBasis (U : ℕ → Opens X) {V W : Opens X}
    (hV : V ∈ openCoverBasis U) (_ : W ∈ openCoverBasis U) :
    V ⊓ W ∈ openCoverBasis U := by
  obtain ⟨n, hn⟩ := hV
  exact ⟨n, inf_le_left.trans hn⟩

/-- Inclusion of an open subset `W : Opens X` into `X`. -/
@[expose] def openInclusion (W : Opens X) : C(W, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem isOpenEmbedding_openInclusion (W : Opens X) : IsOpenEmbedding (openInclusion W) :=
  W.isOpen.isOpenEmbedding_subtypeVal

/-- Inclusion `U m ↪ U n` for `m ≤ n`. -/
@[expose] def openStepInclusion {U : ℕ → Opens X} (hU : Monotone U) {m n : ℕ} (h : m ≤ n) :
    C(U m, U n) :=
  ⟨Set.inclusion (hU h), continuous_inclusion (hU h)⟩

theorem isOpenEmbedding_openStepInclusion {U : ℕ → Opens X} (hU : Monotone U) {m n : ℕ}
    (h : m ≤ n) : IsOpenEmbedding (openStepInclusion hU h) := by
  refine ⟨⟨IsInducing.of_comp (continuous_inclusion (hU h)) continuous_subtype_val
      (isOpenEmbedding_openInclusion (U m)).isInducing, Set.inclusion_injective (hU h)⟩, ?_⟩
  have hRange : Set.range (openStepInclusion hU h) =
      (Subtype.val : U n → X) ⁻¹' (U m : Set X) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_range, Set.mem_preimage, openStepInclusion, ContinuousMap.coe_mk,
      Set.inclusion]
    exact ⟨by rintro ⟨⟨y, hy⟩, hEq⟩; cases hEq; exact hy,
      fun hxm ↦ ⟨⟨x, hxm⟩, rfl⟩⟩
  rw [hRange]
  exact (U m).isOpen.preimage continuous_subtype_val

/-- The strict inverse tower `n ↦ Shv(U n; C)` of open restrictions along an increasing open
sequence `U : ℕ → Opens X`, indexed by `NatTower.{u + 1}`. -/
@[expose] def openCoverSheafTower (U : ℕ → Opens X) (hU : Monotone U) (C : SSet.{u + 1})
    [C.Quasicategory] : NatTower.{u + 1} ⥤ SSet.{u + 1} where
  obj n := (sheavesOfSpace (U n.unop.down) C : SSet.{u + 1})
  map f := sheafOpenRestriction
    (isOpenEmbedding_openStepInclusion hU (ULift.up_le.1 (leOfHom f.unop))) C
  map_id n := by
    apply (cancel_mono (sheavesOfSpace (U n.unop.down) C).ι).1
    rw [sheafOpenRestriction_ι, Category.id_comp]
    have hFun : (imageOpens (isOpenEmbedding_openStepInclusion hU
          (le_refl n.unop.down))).monotone.functor.op = 𝟭 (Opens (U n.unop.down))ᵒᵖ := by
      refine CategoryTheory.Functor.ext (fun O ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      apply congrArg Opposite.op; apply Opens.ext; ext ⟨x, hx⟩; simp [imageOpens, openStepInclusion]
    have hId : nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU
          (le_refl n.unop.down))).monotone.functor.op = 𝟙 _ := by
      rw [hFun]; rfl
    rw [hId, pre_id, NatTrans.id_app, Category.comp_id]
  map_comp {k l m} f g := by
    apply (cancel_mono (sheavesOfSpace (U m.unop.down) C).ι).1
    rw [sheafOpenRestriction_ι, Category.assoc, sheafOpenRestriction_ι,
      sheafOpenRestriction_ι_assoc, ← NatTrans.comp_app, ← pre_map]
    have hFun : (imageOpens (isOpenEmbedding_openStepInclusion hU
          (ULift.up_le.1 (leOfHom (f ≫ g).unop)))).monotone.functor.op =
        (imageOpens (isOpenEmbedding_openStepInclusion hU
          (ULift.up_le.1 (leOfHom g.unop)))).monotone.functor.op ⋙
        (imageOpens (isOpenEmbedding_openStepInclusion hU
          (ULift.up_le.1 (leOfHom f.unop)))).monotone.functor.op := by
      refine CategoryTheory.Functor.ext (fun O ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      apply congrArg Opposite.op; apply Opens.ext; ext ⟨x, hx⟩
      simp [imageOpens, openStepInclusion]
      exact fun hxm _ ↦ hU (ULift.up_le.1 (leOfHom g.unop)) hxm
    have hComp : nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU
          (ULift.up_le.1 (leOfHom (f ≫ g).unop)))).monotone.functor.op =
        nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU
          (ULift.up_le.1 (leOfHom g.unop)))).monotone.functor.op ≫
        nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU
          (ULift.up_le.1 (leOfHom f.unop)))).monotone.functor.op := by
      rw [hFun]; rfl
    rw [hComp]

/-- The canonical restriction cone with apex `Shv(X; C)` over `openCoverSheafTower U hU C`. -/
@[expose] def openCoverSheafCone (U : ℕ → Opens X) (hU : Monotone U) (C : SSet.{u + 1})
    [C.Quasicategory] : Cone (openCoverSheafTower U hU C) where
  pt := (sheavesOfSpace X C : SSet.{u + 1})
  π :=
    { app n := sheafOpenRestriction (isOpenEmbedding_openInclusion (U n.unop.down)) C
      naturality m n f := by
        apply (cancel_mono (sheavesOfSpace (U n.unop.down) C).ι).1
        change (𝟙 _ ≫ sheafOpenRestriction (isOpenEmbedding_openInclusion (U n.unop.down)) C) ≫
            (sheavesOfSpace (U n.unop.down) C).ι =
          (sheafOpenRestriction (isOpenEmbedding_openInclusion (U m.unop.down)) C ≫
            sheafOpenRestriction _ C) ≫ (sheavesOfSpace (U n.unop.down) C).ι
        rw [Category.id_comp, Category.assoc, sheafOpenRestriction_ι, sheafOpenRestriction_ι,
          sheafOpenRestriction_ι_assoc, ← NatTrans.comp_app, ← pre_map]
        have hFun : (imageOpens (isOpenEmbedding_openInclusion (U n.unop.down))).monotone.functor.op =
            (imageOpens (isOpenEmbedding_openStepInclusion hU
              (ULift.up_le.1 (leOfHom f.unop)))).monotone.functor.op ⋙
            (imageOpens (isOpenEmbedding_openInclusion (U m.unop.down))).monotone.functor.op := by
          refine CategoryTheory.Functor.ext (fun O ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply congrArg Opposite.op; apply Opens.ext; ext x
          simp [imageOpens, openInclusion, openStepInclusion]
          exact fun hxn _ ↦ hU (ULift.up_le.1 (leOfHom f.unop)) hxn
        have hComp : nerveMap (imageOpens (isOpenEmbedding_openInclusion (U n.unop.down))).monotone.functor.op =
            nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU
              (ULift.up_le.1 (leOfHom f.unop)))).monotone.functor.op ≫
            nerveMap (imageOpens (isOpenEmbedding_openInclusion (U m.unop.down))).monotone.functor.op := by
          rw [hFun]; rfl
        rw [hComp] }

/-- Map `Opens (U n)` into `openCoverBasis U` by image under the open inclusion `U n ↪ X`. -/
@[expose] def openToBasis (U : ℕ → Opens X) (n : ℕ) : Opens (U n) →o openCoverBasis U where
  toFun O := ⟨imageOpens (isOpenEmbedding_openInclusion (U n)) O, ⟨n, by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx⟩⟩
  monotone' _ _ h := (imageOpens (isOpenEmbedding_openInclusion (U n))).monotone h

/-- Restriction from `basisSheaves (openCoverBasis U) C` to `sheavesOfSpace (U n) C`. -/
@[expose] def basisToStage (U : ℕ → Opens X) (n : ℕ) (C : SSet.{u + 1}) [C.Quasicategory] :
    (basisSheaves (openCoverBasis U) C : SSet.{u + 1}) ⟶
      (sheavesOfSpace (U n) C : SSet.{u + 1}) :=
  fullSubcategoryPre (nerveMap (openToBasis U n).monotone.functor.op) fun G hG ↦ by
    rw [mem_sheavesOfSpace_vertex]
    intro O S hS
    have hBasis : IsBasisSheaf (openCoverBasis U) G := (mem_fullSubcategory_obj_zero _ _).1 hG
    let OB : openCoverBasis U := openToBasis U n O
    let SB : Set (openCoverBasis U) := { V | ∃ O' ∈ S, V ≤ openToBasis U n O' }
    have hLow : IsLowerSet SB := fun V₁ V₂ hle ⟨O', hO', hV₁⟩ ↦ ⟨O', hO', hle.trans hV₁⟩
    have hLe : ∀ V ∈ SB, V ≤ OB := fun V ⟨O', hO', hV⟩ ↦
      hV.trans ((openToBasis U n).monotone (hS.2.1 O' hO'))
    have hCov : (OB.1 : Set X) ⊆ ⋃ V ∈ SB, (V.1 : Set X) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨O', hO', hzO'⟩ := Set.mem_iUnion₂.1 (hS.2.2 hz)
      exact Set.mem_iUnion₂.2 ⟨openToBasis U n O', ⟨O', hO', le_rfl⟩, z, hzO', rfl⟩
    have hEmb : ∀ {O₁ O₂ : Opens (U n)}, openToBasis U n O₁ ≤ openToBasis U n O₂ → O₁ ≤ O₂ :=
      fun h ↦ (imageOpens_le_imageOpens_iff (isOpenEmbedding_openInclusion (U n))).1 h
    exact (isLimitDiagram_posetCone_comp_iff_of_embedding (openToBasis U n) hEmb G
      (fun O' _ ↦ ⟨fun h ↦ ⟨O', h, le_rfl⟩, fun ⟨_, h, h'⟩ ↦ hS.1 (hEmb h') h⟩)
      fun V hV _ ↦ ⟨preimageOpens (openInclusion (U n)) V.1, Subtype.ext
        (imageOpens_preimageOpens_of_le (isOpenEmbedding_openInclusion (U n)) hV)⟩).2
      (hBasis OB SB hLow hLe hCov)

/-- The cone with apex `basisSheaves (openCoverBasis U) C` over `openCoverSheafTower U hU C`. -/
@[expose] def basisSheavesOpenCoverCone (U : ℕ → Opens X) (hU : Monotone U) (C : SSet.{u + 1})
    [C.Quasicategory] : Cone (openCoverSheafTower U hU C) where
  pt := (basisSheaves (openCoverBasis U) C : SSet.{u + 1})
  π :=
    { app n := basisToStage U n.unop.down C
      naturality m n f := by
        apply (cancel_mono (sheavesOfSpace (U n.unop.down) C).ι).1
        change (𝟙 _ ≫ basisToStage U n.unop.down C) ≫ (sheavesOfSpace (U n.unop.down) C).ι =
          (basisToStage U m.unop.down C ≫ sheafOpenRestriction _ C) ≫
            (sheavesOfSpace (U n.unop.down) C).ι
        rw [Category.id_comp, Category.assoc, sheafOpenRestriction_ι, basisToStage, basisToStage,
          fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app, ← pre_map]
        have hFun : (openToBasis U n.unop.down).monotone.functor.op =
            (imageOpens (isOpenEmbedding_openStepInclusion hU
              (ULift.up_le.1 (leOfHom f.unop)))).monotone.functor.op ⋙
            (openToBasis U m.unop.down).monotone.functor.op := by
          refine CategoryTheory.Functor.ext (fun O ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply congrArg Opposite.op; apply Subtype.ext; apply Opens.ext; ext x
          simp [openToBasis, imageOpens, openInclusion, openStepInclusion]
          exact fun hxn _ ↦ hU (ULift.up_le.1 (leOfHom f.unop)) hxn
        have hComp : nerveMap (openToBasis U n.unop.down).monotone.functor.op =
            nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU
              (ULift.up_le.1 (leOfHom f.unop)))).monotone.functor.op ≫
            nerveMap (openToBasis U m.unop.down).monotone.functor.op := by
          rw [hFun]; rfl
        rw [hComp] }

/-- **Strict tower isomorphism for basis sheaves on an increasing open cover.**
`basisSheaves (openCoverBasis U) C` is strictly the limit in `SSet.{u + 1}` of the open-restriction
tower `n ↦ Shv(U n; C)`. -/
def isLimit_basisSheaves_openCoverSheafTower (U : ℕ → Opens X) (hU : Monotone U)
    (C : SSet.{u + 1}) [C.Quasicategory] :
    IsLimit (basisSheavesOpenCoverCone U hU C) := by
  let stageOf {d : ℕ} (σ : ComposableArrows (openCoverBasis U)ᵒᵖ d) : ℕ :=
    (σ.obj 0).unop.2.choose
  let liftSimplex {d : ℕ} (σ : ComposableArrows (openCoverBasis U)ᵒᵖ d) (n : ℕ)
      (_ : (σ.obj 0).unop.1 ≤ U n) : ComposableArrows (Opens (U n))ᵒᵖ d :=
    { obj j := Opposite.op (preimageOpens (openInclusion (U n)) (σ.obj j).unop.1)
      map f := (homOfLE ((preimageOpens (openInclusion (U n))).monotone
        (leOfHom (σ.map f).unop : (σ.obj _).unop.1 ≤ (σ.obj _).unop.1))).op }
  have hLiftMap {d : ℕ} (σ : ComposableArrows (openCoverBasis U)ᵒᵖ d) (n : ℕ)
      (hn : (σ.obj 0).unop.1 ≤ U n) :
      (nerveMap (openToBasis U n).monotone.functor.op).app (Opposite.op ⦋d⦌)
        (liftSimplex σ n hn) = σ := by
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply congrArg Opposite.op; apply Subtype.ext; apply Opens.ext
    have hj : (σ.obj j).unop.1 ≤ U n :=
      (leOfHom (σ.map (homOfLE (Fin.zero_le j))).unop :
        (σ.obj j).unop.1 ≤ (σ.obj 0).unop.1).trans hn
    ext x
    change x ∈ openInclusion (U n) '' (preimageOpens (openInclusion (U n)) (σ.obj j).unop.1 : Set (U n)) ↔
      x ∈ ((σ.obj j).unop.1 : Set X)
    exact ⟨by rintro ⟨⟨y, _⟩, hy, hEq⟩; exact hEq ▸ hy, fun hx ↦ ⟨⟨x, hj hx⟩, hx, rfl⟩⟩
  have hLiftStep {d : ℕ} (σ : ComposableArrows (openCoverBasis U)ᵒᵖ d) {n m : ℕ} (hnm : n ≤ m)
      (hn : (σ.obj 0).unop.1 ≤ U n) :
      (nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU hnm)).monotone.functor.op).app
        (Opposite.op ⦋d⦌) (liftSimplex σ n hn) = liftSimplex σ m (hn.trans (hU hnm)) := by
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply congrArg Opposite.op; apply Opens.ext
    have hj : (σ.obj j).unop.1 ≤ U n :=
      (leOfHom (σ.map (homOfLE (Fin.zero_le j))).unop :
        (σ.obj j).unop.1 ≤ (σ.obj 0).unop.1).trans hn
    ext ⟨x, hxm⟩
    change (⟨x, hxm⟩ : U m) ∈ openStepInclusion hU hnm ''
        (preimageOpens (openInclusion (U n)) (σ.obj j).unop.1 : Set (U n)) ↔
      x ∈ ((σ.obj j).unop.1 : Set X)
    exact ⟨by
      rintro ⟨⟨y, _⟩, hy, hEq⟩
      have hyx : y = x := congrArg Subtype.val hEq
      exact hyx ▸ hy,
      fun hxσ ↦ ⟨⟨x, hj hxσ⟩, hxσ, rfl⟩⟩
  let stageUn (s : Cone (openCoverSheafTower U hU C)) (n : ℕ) :
      nerve (Opens (U n))ᵒᵖ ⊗ s.pt ⟶ C :=
    uncurry (s.π.app (towerStage n) ≫ (sheavesOfSpace (U n) C).ι)
  have hAgree (s : Cone (openCoverSheafTower U hU C))
      {d' : SimplexCategoryᵒᵖ} (τ : (nerve (openCoverBasis U)ᵒᵖ).obj d')
      (z : s.pt.obj d') {n m' : ℕ} (hnm : n ≤ m') (hn : (τ.obj 0).unop.1 ≤ U n) :
      (stageUn s n).app d' (liftSimplex τ n hn, z) =
      (stageUn s m').app d' (liftSimplex τ m' (hn.trans (hU hnm)), z) := by
    have hw : s.π.app (towerStage m') ≫
        (openCoverSheafTower U hU C).map
          (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 hnm)).op =
        s.π.app (towerStage n) :=
      s.w (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 hnm)).op
    dsimp only [stageUn]
    rw [← hw, Category.assoc]
    change (uncurry (s.π.app (towerStage m') ≫
        sheafOpenRestriction (isOpenEmbedding_openStepInclusion hU hnm) C ≫
          (sheavesOfSpace (U n) C).ι)).app d' (liftSimplex τ n hn, z) = _
    rw [sheafOpenRestriction_ι, ← Category.assoc, uncurry_pre_app]
    change (uncurry (s.π.app (towerStage m') ≫ (sheavesOfSpace (U m') C).ι)).app d'
        ((nerveMap (imageOpens (isOpenEmbedding_openStepInclusion hU hnm)).monotone.functor.op).app d'
          (liftSimplex τ n hn), z) = _
    rw [hLiftStep τ hnm hn]
    rfl
  let mkPre (s : Cone (openCoverSheafTower U hU C)) :
      s.pt ⟶ (ihom (nerve (openCoverBasis U)ᵒᵖ)).obj C :=
    curry
      { app d := ↾fun p ↦
          let n := stageOf p.1
          let hn := (p.1.obj 0).unop.2.choose_spec
          (stageUn s n).app d (liftSimplex p.1 n hn, p.2)
        naturality {d e} k := by
          apply ConcreteCategory.hom_ext
          rintro ⟨σ, y⟩
          let σ' := (nerve (openCoverBasis U)ᵒᵖ).map k σ
          let n₁ := stageOf σ'
          let n₂ := stageOf σ
          let hn₁ : (σ'.obj 0).unop.1 ≤ U n₁ := (σ'.obj 0).unop.2.choose_spec
          let hn₂ : (σ.obj 0).unop.1 ≤ U n₂ := (σ.obj 0).unop.2.choose_spec
          let m := max n₁ n₂
          have hm2 : (σ.obj 0).unop.1 ≤ U m := hn₂.trans (hU (le_max_right n₁ n₂))
          change (stageUn s n₁).app e (liftSimplex σ' n₁ hn₁, s.pt.map k y) =
            C.map k ((stageUn s n₂).app d (liftSimplex σ n₂ hn₂, y))
          rw [hAgree s σ' (s.pt.map k y) (le_max_left n₁ n₂) hn₁,
            hAgree s σ y (le_max_right n₁ n₂) hn₂]
          have hNat : (stageUn s m).app e
              ((nerve (Opens (U m))ᵒᵖ).map k (liftSimplex σ m hm2), s.pt.map k y) =
            C.map k ((stageUn s m).app d (liftSimplex σ m hm2, y)) :=
            congrArg (fun g : (nerve (Opens (U m))ᵒᵖ ⊗ s.pt).obj d ⟶ C.obj e ↦
              g (show (nerve (Opens (U m))ᵒᵖ ⊗ s.pt).obj d from (liftSimplex σ m hm2, y)))
              ((stageUn s m).naturality k)
          exact hNat }
  have hPreComp (s : Cone (openCoverSheafTower U hU C)) (n : ℕ) :
      mkPre s ≫ (pre (nerveMap (openToBasis U n).monotone.functor.op)).app C =
        s.π.app (towerStage n) ≫ (sheavesOfSpace (U n) C).ι := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
    rintro ⟨τ, y⟩
    let σ := (nerveMap (openToBasis U n).monotone.functor.op).app d τ
    let n₀ := stageOf σ
    have hn : (σ.obj 0).unop.1 ≤ U n := by
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have hLiftEq : liftSimplex σ n hn = τ := by
      refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      apply congrArg Opposite.op
      exact preimageOpens_imageOpens (isOpenEmbedding_openInclusion (U n)) _
    change (stageUn s n₀).app d (liftSimplex σ n₀ (σ.obj 0).unop.2.choose_spec, y) =
      (stageUn s n).app d (τ, y)
    rw [hAgree s σ y (le_max_left n₀ n) (σ.obj 0).unop.2.choose_spec, ← hLiftEq,
      hAgree s σ y (le_max_right n₀ n) hn]
  have hPreRange (s : Cone (openCoverSheafTower U hU C)) :
      Subcomplex.range (mkPre s) ≤ basisSheaves (openCoverBasis U) C := by
    apply range_le_fullSubcategory_of_vertices
    intro y
    change IsBasisSheaf (openCoverBasis U)
      ((functionSpaceVertexEquiv _ C).symm ((mkPre s).app (Opposite.op ⦋0⦌) y))
    intro W S hLow hLe hCov
    obtain ⟨n, hn⟩ := W.2
    let F := (functionSpaceVertexEquiv _ C).symm ((mkPre s).app (Opposite.op ⦋0⦌) y)
    have hFn : nerveMap (openToBasis U n).monotone.functor.op ≫ F =
        sheafDiagram ((s.π.app (towerStage n)).app (Opposite.op ⦋0⦌) y) := by
      apply (functionSpaceVertexEquiv _ C).injective
      rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      have hApp := ConcreteCategory.congr_hom
        (NatTrans.congr_app (hPreComp s n) (Opposite.op ⦋0⦌)) y
      exact hApp.trans (Equiv.apply_symm_apply _ _).symm
    have hSheafN : IsSheaf (nerveMap (openToBasis U n).monotone.functor.op ≫ F) := by
      rw [hFn]; exact isSheaf_sheafDiagram _
    let O : Opens (U n) := preimageOpens (openInclusion (U n)) W.1
    let SN : Set (Opens (U n)) := { V | openToBasis U n V ∈ S }
    have hSubRange : (W.1 : Set X) ⊆ Set.range (openInclusion (U n)) :=
      fun x hx ↦ ⟨⟨x, hn hx⟩, rfl⟩
    have hW_eq : openToBasis U n O = W :=
      Subtype.ext (Opens.ext (Set.image_preimage_eq_of_subset hSubRange))
    have hSN : IsCoveringSieve O SN := by
      refine ⟨fun V₁ V₂ hle hV₁ ↦ hLow ((openToBasis U n).monotone hle) hV₁,
        fun V hV ↦ ?_, fun ⟨x, hx⟩ hxO ↦ ?_⟩
      · exact (imageOpens_le_imageOpens_iff (isOpenEmbedding_openInclusion (U n))).1
          ((hLe _ hV).trans (le_of_eq hW_eq.symm))
      · obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hCov hxO)
        have hVleW : V.1 ≤ W.1 := hLe V hVS
        have hVn : (V.1 : Set X) ⊆ Set.range (openInclusion (U n)) :=
          fun y hy ↦ ⟨⟨y, (hVleW.trans hn) hy⟩, rfl⟩
        let V' : Opens (U n) := preimageOpens (openInclusion (U n)) V.1
        have hV'_eq : openToBasis U n V' = V :=
          Subtype.ext (Opens.ext (Set.image_preimage_eq_of_subset hVn))
        have hV'mem : V' ∈ SN := by
          change openToBasis U n V' ∈ S
          rw [hV'_eq]
          exact hVS
        exact Set.mem_iUnion₂.2 ⟨V', hV'mem, hxV⟩
    have hEmb : ∀ {O₁ O₂ : Opens (U n)}, openToBasis U n O₁ ≤ openToBasis U n O₂ → O₁ ≤ O₂ :=
      fun h ↦ (imageOpens_le_imageOpens_iff (isOpenEmbedding_openInclusion (U n))).1 h
    have hLimN := hSheafN O SN hSN
    have hLimW := (isLimitDiagram_posetCone_comp_iff_of_embedding (openToBasis U n) hEmb F
      (fun V _ ↦ Iff.rfl)
      (fun V hV _ ↦ ⟨preimageOpens (openInclusion (U n)) V.1, Subtype.ext (Opens.ext
        (Set.image_preimage_eq_of_subset
          (fun y hy ↦ by
            have hVleW : V.1 ≤ W.1 := hV.trans (le_of_eq hW_eq)
            exact ⟨⟨y, (hVleW.trans hn) hy⟩, rfl⟩)))⟩)).1
      hLimN
    exact hW_eq ▸ hLimW
  refine
    { lift s := Subcomplex.lift (mkPre s) (hPreRange s)
      fac s j := by
        apply (cancel_mono (sheavesOfSpace (U j.unop.down) C).ι).1
        rw [Category.assoc]
        change Subcomplex.lift (mkPre s) (hPreRange s) ≫
            basisToStage U j.unop.down C ≫ (sheavesOfSpace (U j.unop.down) C).ι = _
        rw [basisToStage, fullSubcategoryPre_ι, ← Category.assoc]
        exact (congrArg (· ≫ _) (Subcomplex.lift_ι (mkPre s) (hPreRange s))).trans
          (hPreComp s j.unop.down)
      uniq s m hm := by
        apply (cancel_mono (basisSheaves (openCoverBasis U) C).ι).1
        rw [Subcomplex.lift_ι]
        apply uncurry_injective
        rw [uncurry_curry]
        apply NatTrans.ext; funext d; obtain ⟨⟨k⟩⟩ := d; apply ConcreteCategory.hom_ext
        rintro ⟨σ, y⟩
        let n := stageOf σ
        let hn := (σ.obj 0).unop.2.choose_spec
        have hmn : m ≫ basisToStage U n C = s.π.app (towerStage n) := hm (towerStage n)
        have hcomp : (m ≫ (basisSheaves (openCoverBasis U) C).ι) ≫
            (pre (nerveMap (openToBasis U n).monotone.functor.op)).app C =
            s.π.app (towerStage n) ≫ (sheavesOfSpace (U n) C).ι := by
          rw [Category.assoc]
          exact (congrArg (m ≫ ·) (fullSubcategoryPre_ι _ _).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmn))
        have hUnc : uncurry ((m ≫ (basisSheaves (openCoverBasis U) C).ι) ≫
            (pre (nerveMap (openToBasis U n).monotone.functor.op)).app C) =
            stageUn s n := congrArg uncurry hcomp
        rw [uncurry_pre_app] at hUnc
        have hVal : ((uncurry (m ≫ (basisSheaves (openCoverBasis U) C).ι)).app (Opposite.op ⦋k⦌))
            ((nerveMap (openToBasis U n).monotone.functor.op).app (Opposite.op ⦋k⦌)
              (liftSimplex σ n hn), y) =
            (stageUn s n).app (Opposite.op ⦋k⦌) (liftSimplex σ n hn, y) :=
          congrArg (fun f : nerve (Opens (U n))ᵒᵖ ⊗ s.pt ⟶ C ↦
            f.app (Opposite.op ⦋k⦌)
              (show (nerve (Opens (U n))ᵒᵖ ⊗ s.pt) _⦋k⦌ from (liftSimplex σ n hn, y))) hUnc
        change (uncurry (m ≫ (basisSheaves (openCoverBasis U) C).ι)).app (Opposite.op ⦋k⦌) (σ, y) =
          (stageUn s n).app (Opposite.op ⦋k⦌) (liftSimplex σ n hn, y)
        exact (congrArg (fun τ ↦ (uncurry (m ≫ (basisSheaves (openCoverBasis U) C).ι)).app
            (Opposite.op ⦋k⦌) (τ, y)) (hLiftMap σ n hn).symm).trans hVal }

/-- **Joint conservativity of an increasing open cover on `Shv(X)`.**
A morphism in `Shv(X)` is an equivalence if and only if its restriction to `Shv(U n)` is an
equivalence for every `n : ℕ`. -/
theorem isIso_homMk_of_forall_openCoverSheafRestriction {U : ℕ → Opens X}
    (hCover : (⋃ n, (U n : Set X)) = Set.univ)
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge F G)
    (h : ∀ n : ℕ, IsIso (HomotopyCategory.homMk
      (e.map (sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u})))) :
    IsIso (HomotopyCategory.homMk e) := by
  refine isIso_homMk_of_forall_mem_basis (isBasis_openCoverBasis hCover)
    (fun _ hV _ hW ↦ inf_mem_openCoverBasis U hV hW) fun V hV ↦ ?_
  obtain ⟨n, hn⟩ := hV
  let O : Opens (U n) := preimageOpens (openInclusion (U n)) V
  have hEq : imageOpens (isOpenEmbedding_openInclusion (U n)) O = V :=
    Opens.ext (Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hn hx⟩, rfl⟩)
  have hIso : IsIso (HomotopyCategory.homMk ((e.map (sheafOpenRestriction
      (isOpenEmbedding_openInclusion (U n)) spaces.{u})).map (sheafEvaluation spaces.{u} O))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    have := h n
    infer_instance
  refine isIso_homMk_of_edge_eq _ _ ?_ hIso
  have hMap : ((e.map (sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u})).map
      (sheafEvaluation spaces.{u} O)).edge =
      (e.map (sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u} ≫
        sheafEvaluation spaces.{u} O)).edge := rfl
  rw [hMap, sheafOpenRestriction_sheafEvaluation, hEq]
  rfl

section SpacesLTop

variable [Small.{u} X]

private theorem small_opens_of_small' (Y : Type (u + 1)) [TopologicalSpace Y] [Small.{u} Y] :
    Small.{u} (Opens Y) :=
  small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective

private theorem openCoverBasis_hasLimits (U : ℕ → Opens X) (W : Opens X)
    (d : nerve (posetSubBelow (· ∈ openCoverBasis U) W)ᵒᵖ ⟶ spaces.{u}) :
    ∃ q : simplicialLeftCone _ ⟶ spaces.{u},
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q := by
  have : Small.{u} (Opens X) := small_opens_of_small' X
  have : Small.{u} (posetSubBelow (· ∈ openCoverBasis U) W) :=
    small_of_injective (f := fun w ↦ w.1) fun _ _ h ↦ Subtype.ext h
  let : FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ openCoverBasis U) W)ᵒᵖ) :=
    small_nerve_op
  obtain ⟨q, hq, -, hl⟩ := exists_limitDiagram_spaces d
  exact ⟨q, hq, hl⟩

/-- **Increasing open-cover sheaf descent in `largeCatInfinity.{u}`.**
For any small topological space `X` and any increasing open cover `U : ℕ → Opens X` with
`⋃ n, (U n : Set X) = Set.univ`, the canonical open-restriction cone
`Shv(X) ⟶ Shv(U n)` is a limit diagram in `largeCatInfinity.{u}`. -/
theorem isLimitDiagram_openCoverSheafCone_largeCatInfinity (U : ℕ → Opens X) (hU : Monotone U)
    (hCover : (⋃ n, (U n : Set X)) = Set.univ) :
    IsLimitDiagram (strictTowerCone (openCoverSheafTower U hU spaces.{u})
      (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
      (openCoverSheafCone U hU spaces.{u})
      (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))) := by
  have hB : Opens.IsBasis (openCoverBasis U) := isBasis_openCoverBasis hCover
  have hinf : ∀ V ∈ openCoverBasis U, ∀ W ∈ openCoverBasis U, V ⊓ W ∈ openCoverBasis U :=
    fun _ hV _ hW ↦ inf_mem_openCoverBasis U hV hW
  let α := sheafBasisRestriction hinf spaces.{u}
  have hCat : SSet.categoricalEquivalences α :=
    categoricalEquivalences_sheafBasisRestriction hB hinf spaces.{u}
      (openCoverBasis_hasLimits U)
  refine isLimitDiagram_strictTowerCone_of_categoricalEquivalence
    (openCoverSheafTower U hU spaces.{u})
    (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
    (fun n ↦ categoricalFibrations_sheafOpenRestriction
      (isOpenEmbedding_openStepInclusion hU (Nat.le_succ n)) spaces.{u})
    (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))
    (isLimit_basisSheaves_openCoverSheafTower U hU spaces.{u})
    α (fun n ↦ ?_) hCat
  apply (cancel_mono (sheavesOfSpace (U n.unop.down) spaces.{u}).ι).1
  rw [Category.assoc]
  change α ≫ basisToStage U n.unop.down spaces.{u} ≫ (sheavesOfSpace (U n.unop.down) spaces.{u}).ι =
    sheafOpenRestriction (isOpenEmbedding_openInclusion (U n.unop.down)) spaces.{u} ≫
      (sheavesOfSpace (U n.unop.down) spaces.{u}).ι
  rw [basisToStage, fullSubcategoryPre_ι, ← Category.assoc]
  have h1 : α ≫ (basisSheaves (openCoverBasis U) spaces.{u}).ι =
      (sheavesOfSpace X spaces.{u}).ι ≫ (pre (basisInclusion (openCoverBasis U))).app spaces.{u} :=
    sheafBasisRestriction_ι hinf spaces.{u}
  change (α ≫ (basisSheaves (openCoverBasis U) spaces.{u}).ι) ≫ _ = _
  rw [h1, Category.assoc, ← NatTrans.comp_app, ← pre_map, sheafOpenRestriction_ι]
  have hComp : nerveMap (openToBasis U n.unop.down).monotone.functor.op ≫
      basisInclusion (openCoverBasis U) =
      nerveMap (imageOpens (isOpenEmbedding_openInclusion (U n.unop.down))).monotone.functor.op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [hComp]

/-- An edge in a quasicategory `C` is an equivalence iff its opposite edge in `Cᵒᵖ` is an
equivalence. -/
private theorem isIso_homMk_op_edge_iff {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : C.Edge x y) (eOp : C.op.Edge (opObjEquiv.symm y) (opObjEquiv.symm x))
    (he : eOp.edge = opObjEquiv.symm e.edge) :
    IsIso (HomotopyCategory.homMk e) ↔ IsIso (HomotopyCategory.homMk eOp) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  let hRevEdge {a b : C _⦋0⦌} (f : C.Edge a b) :
      C.op.Edge (opObjEquiv.symm b) (opObjEquiv.symm a) :=
    Edge.mk (opObjEquiv.symm f.edge)
      (by
        change C.op.δ 1 (opObjEquiv.symm f.edge) = opObjEquiv.symm b
        rw [op_δ]; exact congrArg opObjEquiv.symm f.tgt_eq)
      (by
        change C.op.δ 0 (opObjEquiv.symm f.edge) = opObjEquiv.symm a
        rw [op_δ]; exact congrArg opObjEquiv.symm f.src_eq)
  let hResEdge {a b : C.op _⦋0⦌} (f : C.op.Edge a b) :
      C.Edge (opObjEquiv b) (opObjEquiv a) :=
    Edge.mk (opObjEquiv f.edge)
      (by
        change C.δ 1 (opObjEquiv f.edge) = opObjEquiv b
        rw [δ_opObjEquiv]; exact congrArg opObjEquiv f.tgt_eq)
      (by
        change C.δ 0 (opObjEquiv f.edge) = opObjEquiv a
        rw [δ_opObjEquiv]; exact congrArg opObjEquiv f.src_eq)
  have hRevId (a : C _⦋0⦌) : hRevEdge (Edge.id a) = Edge.id (opObjEquiv.symm a) := by
    apply Edge.ext
    change opObjEquiv.symm (C.σ 0 a) = C.op.σ 0 (opObjEquiv.symm a)
    rw [op_σ]; rfl
  have hResId (a : C.op _⦋0⦌) : hResEdge (Edge.id a) = Edge.id (opObjEquiv a) := by
    apply Edge.ext
    change opObjEquiv (C.op.σ 0 a) = C.σ 0 (opObjEquiv a)
    rw [σ_opObjEquiv]; rfl
  constructor
  · rintro ⟨inv⟩
    let hTri {a b c : C _⦋0⦌} {f : C.Edge a b} {g : C.Edge b c} {h : C.Edge a c}
        (s : Edge.CompStruct f g h) : Edge.CompStruct (hRevEdge g) (hRevEdge f) (hRevEdge h) :=
      Edge.CompStruct.mk (opObjEquiv.symm s.simplex)
        (by
          change C.op.δ 2 (opObjEquiv.symm s.simplex) = opObjEquiv.symm g.edge
          rw [op_δ]; exact congrArg opObjEquiv.symm s.d₀)
        (by
          change C.op.δ 0 (opObjEquiv.symm s.simplex) = opObjEquiv.symm f.edge
          rw [op_δ]; exact congrArg opObjEquiv.symm s.d₂)
        (by
          change C.op.δ 1 (opObjEquiv.symm s.simplex) = opObjEquiv.symm h.edge
          rw [op_δ]; exact congrArg opObjEquiv.symm s.d₁)
    have hInvOp : (hRevEdge e).InvStruct :=
      ⟨hRevEdge inv.inv, hRevId y ▸ hTri inv.invHomId, hRevId x ▸ hTri inv.homInvId⟩
    exact ⟨hInvOp.ofEq he.symm⟩
  · rintro ⟨inv⟩
    let hTri {a b c : C.op _⦋0⦌} {f : C.op.Edge a b} {g : C.op.Edge b c} {h : C.op.Edge a c}
        (s : Edge.CompStruct f g h) : Edge.CompStruct (hResEdge g) (hResEdge f) (hResEdge h) :=
      Edge.CompStruct.mk (opObjEquiv s.simplex)
        (by
          change C.δ 2 (opObjEquiv s.simplex) = opObjEquiv g.edge
          rw [δ_opObjEquiv]; exact congrArg opObjEquiv s.d₀)
        (by
          change C.δ 0 (opObjEquiv s.simplex) = opObjEquiv f.edge
          rw [δ_opObjEquiv]; exact congrArg opObjEquiv s.d₂)
        (by
          change C.δ 1 (opObjEquiv s.simplex) = opObjEquiv h.edge
          rw [δ_opObjEquiv]; exact congrArg opObjEquiv s.d₁)
    have hInvRes : (hResEdge eOp).InvStruct :=
      ⟨hResEdge inv.inv, hResId (opObjEquiv.symm x) ▸ hTri inv.invHomId,
        hResId (opObjEquiv.symm y) ▸ hTri inv.homInvId⟩
    have hEqEdge : (hResEdge eOp).edge = e.edge := by
      change opObjEquiv eOp.edge = e.edge
      rw [he, Equiv.apply_symm_apply]
    exact ⟨hInvRes.ofEq hEqEdge⟩

/-- Precomposition with `i : A ⟶ B` intertwines vertex evaluation at `a` and `i(a)`. -/
private theorem evalAtVertex_pre_local {A B C : SSet.{v}} (i : A ⟶ B) (a : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex a C = evalAtVertex (i.app (Opposite.op ⦋0⦌) a) C := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev,
    ← Category.assoc]
  have hLift : CartesianMonoidalCategory.lift (SSet.const a) (𝟙 ((ihom B).obj C)) ≫
      (i ▷ (ihom B).obj C) =
      CartesianMonoidalCategory.lift (SSet.const (i.app (Opposite.op ⦋0⦌) a)) (𝟙 ((ihom B).obj C)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
    · simp
  rw [hLift]
  rfl

/-- Transport a cone-comparison edge in `C_{/p}` along a functor `g : C ⟶ D`, preserving its
projected apex edge. -/
private theorem exists_map_coneComparisonEdge {K C D : SSet.{v}}
    {p : K ⟶ C} {c q : simplicialLeftCone K ⟶ C}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (eCone : (simplicialOvercategory p).Edge (coneVertex c hc) (coneVertex q hq))
    (g : C ⟶ D) :
    have hc' : simplicialLeftConeDiagram.app K ≫ (c ≫ g) = p ≫ g := by
      rw [← Category.assoc, hc]
    have hq' : simplicialLeftConeDiagram.app K ≫ (q ≫ g) = p ≫ g := by
      rw [← Category.assoc, hq]
    ∃ eCone' : (simplicialOvercategory (p ≫ g)).Edge (coneVertex (c ≫ g) hc') (coneVertex (q ≫ g) hq'),
      (coneComparisonApexEdge eCone').edge = ((coneComparisonApexEdge eCone).map g).edge := by
  intro hc' hq'
  let eSimp : simplicialJoin (Δ[1] : SSet.{v}) K ⟶ C :=
    (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eCone.edge)).val
  let eEdge' : (simplicialOvercategory (p ≫ g)) _⦋1⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv (p ≫ g) Δ[1]).symm
      ⟨eSimp ≫ g, by
        rw [← Category.assoc,
          (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eCone.edge)).property]⟩)
  have hYonDelta {S : SSet.{v}} (i : Fin 2) (x : S _⦋1⦌) :
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm (S.δ i x) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← delta_yonedaEquiv, Equiv.apply_symm_apply]
  have hSrc' : (simplicialOvercategory (p ≫ g)).δ (1 : Fin 2) eEdge' = coneVertex (c ≫ g) hc' := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ g)).injective
    apply Subtype.ext
    rw [coneVertex, Equiv.apply_symm_apply]
    have hNat := simplicialOvercategoryHomEquiv_naturality (p ≫ g)
      (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm eEdge')
    have h1 : (simplicialOvercategoryVertexEquiv (p ≫ g)
        ((simplicialOvercategory (p ≫ g)).δ (1 : Fin 2) eEdge')).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ eSimp ≫ g := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← hYonDelta]
      simpa [eEdge', Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hNat
    have h2 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ eSimp = c := by
      have hNat0 := simplicialOvercategoryHomEquiv_naturality p
        (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm eCone.edge)
      rw [hYonDelta, eCone.src_eq] at hNat0
      have hv := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex c hc)
      rw [coneVertex, Equiv.apply_symm_apply] at hv
      exact hNat0.symm.trans hv.symm
    rw [h1, ← Category.assoc, h2]
  have hTgt' : (simplicialOvercategory (p ≫ g)).δ (0 : Fin 2) eEdge' = coneVertex (q ≫ g) hq' := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ g)).injective
    apply Subtype.ext
    rw [coneVertex, Equiv.apply_symm_apply]
    have hNat := simplicialOvercategoryHomEquiv_naturality (p ≫ g)
      (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm eEdge')
    have h1 : (simplicialOvercategoryVertexEquiv (p ≫ g)
        ((simplicialOvercategory (p ≫ g)).δ (0 : Fin 2) eEdge')).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ eSimp ≫ g := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← hYonDelta]
      simpa [eEdge', Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hNat
    have h2 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ eSimp = q := by
      have hNat0 := simplicialOvercategoryHomEquiv_naturality p
        (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm eCone.edge)
      rw [hYonDelta, eCone.tgt_eq] at hNat0
      have hv := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex q hq)
      rw [coneVertex, Equiv.apply_symm_apply] at hv
      exact hNat0.symm.trans hv.symm
    rw [h1, ← Category.assoc, h2]
  refine ⟨⟨eEdge', hSrc', hTgt'⟩, ?_⟩
  have hL : (coneComparisonApexEdge (⟨eEdge', hSrc', hTgt'⟩ :
        (simplicialOvercategory (p ≫ g)).Edge _ _)).edge =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm eEdge' ≫ simplicialOvercategoryProjection (p ≫ g)) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  have hR : ((coneComparisonApexEdge eCone).map g).edge =
      SSet.yonedaEquiv ((SSet.yonedaEquiv.symm eCone.edge ≫ simplicialOvercategoryProjection p) ≫ g) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  rw [hL, hR, simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryProjection_homEquiv]
  congr 1
  have hSymm : (simplicialOvercategoryHomEquiv (p ≫ g) Δ[1] (SSet.yonedaEquiv.symm eEdge')).val =
      eSimp ≫ g := by
    dsimp only [eEdge']
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hSymm, ← Category.assoc]

/-- A functor `f : Z ⟶ Shv(X)` is an `LTop`-morphism whenever its restriction
`f ≫ sheafOpenRestriction (U n)` is an `LTop`-morphism for every stage `U n` of an increasing
open cover. -/
theorem isLTopMorphism_of_openCoverSheafRestriction {U : ℕ → Opens X}
    (hCover : (⋃ n, (U n : Set X)) = Set.univ)
    {Z : SSet.{u + 1}} [Z.Quasicategory]
    (f : Z ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
    (hf : ∀ n : ℕ, IsLTopMorphism.{u}
      (f ≫ sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u})) :
    IsLTopMorphism.{u} f := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  refine ⟨fun {K} _ q hq ↦ ?_, fun K _ q hq ↦ ?_⟩
  · -- Small colimits: compare `q ≫ f` with a colimit cocone `r` in `Shv(X)` and test on `U n`.
    have hAdm := admitsSmallColimitsOfSize_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
    obtain ⟨r, hr, hrColim⟩ := hAdm K (simplicialRightConeDiagram.app K ≫ (q ≫ f))
    let qOp : simplicialLeftCone K.op ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op :=
      oppositeCoconeDiagram (q ≫ f)
    let rOp : simplicialLeftCone K.op ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op :=
      oppositeCoconeDiagram r
    let pOp : K.op ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op :=
      SSet.opFunctor.map (simplicialRightConeDiagram.app K ≫ (q ≫ f))
    have hqOp : simplicialLeftConeDiagram.app K.op ≫ qOp = pOp :=
      oppositeCoconeDiagram_restrict (q ≫ f)
    have hrOp : simplicialLeftConeDiagram.app K.op ≫ rOp = pOp := by
      have hr' : simplicialJoinInl K Δ[0] ≫ r = simplicialJoinInl K Δ[0] ≫ (q ≫ f) := hr
      exact (oppositeCoconeDiagram_restrict r).trans (congrArg SSet.opFunctor.map hr')
    have hrOpLim : IsLimitDiagram rOp := (isColimitDiagram_iff_isLimitDiagram_opposite r).1 hrColim
    obtain ⟨eCone⟩ := exists_coneComparisonEdge (p := pOp) (c := qOp) (q := rOp) hqOp hrOp hrOpLim
    let eOp := coneComparisonApexEdge eCone
    let e : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Edge
        (opObjEquiv (limitConeApex rOp)) (opObjEquiv (limitConeApex qOp)) :=
      Edge.mk (opObjEquiv eOp.edge)
        (by
          change (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ 1 (opObjEquiv eOp.edge) = _
          rw [δ_opObjEquiv]; exact congrArg opObjEquiv eOp.tgt_eq)
        (by
          change (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ 0 (opObjEquiv eOp.edge) = _
          rw [δ_opObjEquiv]; exact congrArg opObjEquiv eOp.src_eq)
    rw [isColimitDiagram_iff_isLimitDiagram_opposite]
    rw [isLimitDiagram_iff_isEquivalence_coneComparison hrOpLim eCone]
    have heIso : IsIso (HomotopyCategory.homMk e) := by
      apply isIso_homMk_of_forall_openCoverSheafRestriction hCover
      intro n
      let rn := sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u}
      let : (sheavesOfSpace (U n) spaces.{u} : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      let : (sheavesOfSpace (U n) spaces.{u} : SSet.{u + 1}).op.Quasicategory := quasicategory_op
      have hrnColim : IsColimitDiagram (r ≫ rn) :=
        (sheafOpenRestriction_isLeftAdjoint (isOpenEmbedding_openInclusion (U n))
          spaces.{u}).isColimitDiagram_comp r hrColim
      have hqnColim : IsColimitDiagram ((q ≫ f) ≫ rn) := by
        rw [Category.assoc]; exact (hf n).1 q hq
      have hrnOpLim : IsLimitDiagram (rOp ≫ SSet.opFunctor.map rn) := by
        rw [← oppositeCoconeDiagram_postcomp r rn]
        exact (isColimitDiagram_iff_isLimitDiagram_opposite _).1 hrnColim
      have hqnOpLim : IsLimitDiagram (qOp ≫ SSet.opFunctor.map rn) := by
        rw [← oppositeCoconeDiagram_postcomp (q ≫ f) rn]
        exact (isColimitDiagram_iff_isLimitDiagram_opposite _).1 hqnColim
      obtain ⟨eConeN', hApexEq⟩ := exists_map_coneComparisonEdge eCone (SSet.opFunctor.map rn)
      have hCompIso : IsIso (HomotopyCategory.homMk (coneComparisonApexEdge eConeN')) :=
        (isLimitDiagram_iff_isEquivalence_coneComparison hrnOpLim eConeN').1 hqnOpLim
      refine (isIso_homMk_op_edge_iff (e.map rn) (coneComparisonApexEdge eConeN') ?_).2 hCompIso
      rw [hApexEq]
      change ((SSet.opFunctor.map rn).app (Opposite.op ⦋1⦌) eOp.edge) =
        opObjEquiv.symm (rn.app (Opposite.op ⦋1⦌) (opObjEquiv eOp.edge))
      rfl
    exact (isIso_homMk_op_edge_iff e eOp (Equiv.symm_apply_apply opObjEquiv eOp.edge).symm).1 heIso
  · -- Finite limits: test on `basisSheaves (openCoverBasis U)` via evaluation on `U n`.
    have hB : Opens.IsBasis (openCoverBasis U) := isBasis_openCoverBasis hCover
    have hinf : ∀ V ∈ openCoverBasis U, ∀ W ∈ openCoverBasis U, V ⊓ W ∈ openCoverBasis U :=
      fun _ hV _ hW ↦ inf_mem_openCoverBasis U hV hW
    have hCat := categoricalEquivalences_sheafBasisRestriction hB hinf spaces.{u}
      (openCoverBasis_hasLimits U)
    refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ hCat) (q ≫ f)).1 ?_
    let : ((ihom (nerve (openCoverBasis U)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) _ ?_
    refine isLimitDiagram_functor_of_pointwise _ fun v ↦ ?_
    obtain ⟨V, rfl⟩ := nerveVertex_surjective v
    obtain ⟨n, hn⟩ := V.unop.2
    let O : Opens (U n) := preimageOpens (openInclusion (U n)) V.unop.1
    have hEq : imageOpens (isOpenEmbedding_openInclusion (U n)) O = V.unop.1 :=
      Opens.ext (Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hn hx⟩, rfl⟩)
    have hStage : IsLimitDiagram
        ((q ≫ f ≫ sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u}) ≫
          sheafEvaluation spaces.{u} O) :=
      (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces _).1
        ((hf n).2 K q hq) O
    have hEvalEq :
        (q ≫ f ≫ sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u}) ≫
          sheafEvaluation spaces.{u} O =
        ((q ≫ f) ≫ sheafBasisRestriction hinf spaces.{u}) ≫
          (basisSheaves (openCoverBasis U) spaces.{u}).ι ≫
          evalAtVertex (nerveVertex V) spaces.{u} := by
      rw [Category.assoc, Category.assoc, sheafOpenRestriction_sheafEvaluation, hEq,
        sheafEvaluation, Category.assoc, sheafBasisRestriction_ι_assoc]
      have hPreEval : (pre (basisInclusion (openCoverBasis U))).app spaces.{u} ≫
          evalAtVertex (nerveVertex V) spaces.{u} =
          evalAtVertex (posetOpVertex V.unop.1) spaces.{u} :=
        (evalAtVertex_pre_local (basisInclusion (openCoverBasis U)) (nerveVertex V)).trans
          (congrArg (fun x ↦ evalAtVertex x spaces.{u}) (ComposableArrows.ext₀ rfl))
      rw [hPreEval, Category.assoc]
    exact hEvalEq ▸ hStage

/-- **Unconditional increasing open-cover sheaf descent in `LTop.{u}`.**
For any small topological space `X` and any increasing open cover `U : ℕ → Opens X` with
`⋃ n, (U n : Set X) = Set.univ`, the canonical open-restriction cone
`Shv(X) ⟶ Shv(U n)` factors through `LTop.{u}` and is a limit diagram in `LTop.{u}`. -/
theorem exists_isLimitDiagram_openCoverSheafCone_LTop (U : ℕ → Opens X) (hU : Monotone U)
    (hCover : (⋃ n, (U n : Set X)) = Set.univ) :
    ∃ q : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u},
      q ≫ LTop.{u}.ι =
        strictTowerCone (openCoverSheafTower U hU spaces.{u})
          (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
          (openCoverSheafCone U hU spaces.{u})
          (fullSubcategory_quasicategory (sheafObjects X spaces.{u})) ∧
      IsLimitDiagram q := by
  let F := strictTowerPosetFunctor (openCoverSheafTower U hU spaces.{u})
    (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
    (openCoverSheafCone U hU spaces.{u})
    (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))
  have hObj : ∀ d : TowerConePoset.{u + 2}, IsInfinityTopos.{u, u + 1} (F.obj d).1 := by
    intro d
    cases d with
    | apex => exact isInfinityTopos_sheavesOfSpace X
    | stage n => exact isInfinityTopos_sheavesOfSpace (U n.down)
  have hMor : ∀ {a b : TowerConePoset.{u + 2}} (h : a ≤ b),
      ∃ k : (F.obj a).1 ⟶ (F.obj b).1,
        F.map (homOfLE h) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) ∧
        IsLTopMorphism.{u} k := by
    intro a b h
    cases a with
    | apex =>
      cases b with
      | apex => exact ⟨𝟙 _, rfl, isLTopMorphism_id _⟩
      | stage n =>
        exact ⟨sheafOpenRestriction (isOpenEmbedding_openInclusion (U n.down)) spaces.{u},
          rfl, isLTopMorphism_sheafOpenRestriction _⟩
    | stage m =>
      cases b with
      | apex => exact False.elim h
      | stage n =>
        exact ⟨sheafOpenRestriction (isOpenEmbedding_openStepInclusion hU h) spaces.{u},
          rfl, isLTopMorphism_sheafOpenRestriction _⟩
  obtain ⟨q, hqι⟩ := ordinaryPosetDiagram_factors_LTop F hObj hMor
    (nerveLeftCone towerConeInPoset.{u + 2})
  refine ⟨q, hqι, ?_⟩
  apply isLimitDiagram_LTop_of_detection q
    (by rw [hqι]; exact isLimitDiagram_openCoverSheafCone_largeCatInfinity U hU hCover)
  intro Z hZ f hf
  let : Z.1.Quasicategory := Z.2
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (nerve NatTower.{u + 2}) ≫ q ≫ LTop.{u}.ι)) =
      ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩ := by
    rw [hqι, ← Category.assoc, ← Category.assoc, simplicialLeftConePoint_nerveLeftCone]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (Opposite.op ⦋0⦌) _) ⟨⟨0⟩⟩)
  apply isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hPt)
  apply isLTopMorphism_of_openCoverSheafRestriction hCover
  intro n
  let k : (nerve NatTower.{u + 2}) _⦋0⦌ := nerveEquiv.symm (towerStage n)
  have hfk := hf k
  have hEdgeVal : SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv
        ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
        ⟨(sheavesOfSpace (U n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩).symm
        (sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u})).val := by
    rw [hqι, leftConeEdge]
    let rawEdge : (Δ[1] : SSet.{u + 2}) ⟶ simplicialLeftCone (nerve NatTower.{u + 2}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm k)
    have hEdgeArr : rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2} =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁
          (homOfLE (X := TowerConePoset.{u + 2}) trivial :
            (.apex : TowerConePoset.{u + 2}) ⟶ .stage (ULift.up n))) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases t
      · have hSrcEdge : stdSimplex.δ (1 : Fin 2) ≫ rawEdge =
            simplicialLeftConePoint.app (nerve NatTower.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv,
            simplicialJoinInl_naturality, Category.id_comp]; rfl
        have hApp0 : (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2})).obj 0 =
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫
              nerveLeftCone towerConeInPoset.{u + 2})).obj 0 := by
          rw [← delta_yonedaEquiv]; rfl
        change (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2})).obj 0 = _
        rw [hApp0, ← Category.assoc, hSrcEdge, simplicialLeftConePoint_nerveLeftCone]; rfl
      · have hTgtEdge : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
            SSet.yonedaEquiv.symm k ≫ simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) := by
          dsimp only [rawEdge]
          rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
            simplicialJoinInr_naturality]; rfl
        have hApp1 : (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2})).obj 1 =
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫
              nerveLeftCone towerConeInPoset.{u + 2})).obj 0 := by
          rw [← delta_yonedaEquiv]; rfl
        change (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2})).obj 1 = _
        rw [hApp1, ← Category.assoc, hTgtEdge, Category.assoc,
          simplicialLeftConeDiagram_nerveLeftCone, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
    change SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2} ≫
        nerveMap F ≫ ordinaryToSimplicialNerve _) = _
    rw [← Category.assoc, hEdgeArr, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ordinaryToSimplicialNerve_catInfinity_edge F
      (homOfLE (X := TowerConePoset.{u + 2}) trivial :
        (.apex : TowerConePoset.{u + 2}) ⟶ .stage (ULift.up n))
      (sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u}) rfl
  have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k))) =
      ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩ := by
    rw [hEdgeVal, delta_yonedaEquiv]
    exact ((catInfinity.edgeEquiv _ _).symm _).property.1
  have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k))) =
      ⟨(sheavesOfSpace (U n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩ := by
    rw [hEdgeVal, delta_yonedaEquiv]
    exact ((catInfinity.edgeEquiv _ _).symm _).property.2
  have hFunEq : catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)) =
      eqToHom (congrArg Subtype.val hSrc) ≫
      sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u} ≫
      eqToHom (congrArg Subtype.val hTgt.symm) := by
    have hEq := catInfinity_edgeEquiv_symm_eqToHom
      (C₀' := ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩)
      (C₁' := ⟨(sheavesOfSpace (U n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩)
      rfl rfl (SSet.yonedaEquiv (leftConeEdge (q ≫ LTop.{u}.ι) k)) hSrc hTgt
    have hApply := congrArg (catInfinity.edgeEquiv _ _)
      (Subtype.ext (hEq.trans (by rw [hEdgeVal, Equiv.symm_apply_apply])) :
        (catInfinity.edgeEquiv _ _).symm _ = (catInfinity.edgeEquiv _ _).symm _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hApply
    have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
      eqToHom (congrArg Subtype.val hTgt.symm)) hApply
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hCancel
  rw [hFunEq] at hfk
  have hfk' : IsLTopMorphism.{u}
      ((f ≫ eqToHom (congrArg Subtype.val hPt)) ≫
        sheafOpenRestriction (isOpenEmbedding_openInclusion (U n)) spaces.{u} ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) := by
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hfk
  rw [← Category.assoc] at hfk'
  exact isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hTgt.symm) hfk'

end SpacesLTop

end OpenCoverDescent

end

end HigherToposTheory.OpenCoverSheafTower
