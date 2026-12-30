module

public import HigherToposTheory.Chapter5.FixedShapeTowerColimits
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.CovariantTowerHomotopyLimits

import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.RelativeNerveCovariantFibrations
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter5.CardinalFilteredColimitLimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Compact objects in towers of quasicategories

[HTT Lemma 5.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=416)
(April 2017, printed pp. 398–399) and the countable-tower case of
[HTT Lemma 5.3.4.8(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=415)
(printed p. 397).

For an uncountable regular cardinal `κ`, the strict inverse limit of a tower
of `κ`-compact left fibrations with left-fibration transitions is again a
`κ`-compact left fibration. Applying this to the undercategory tower of an
object in the strict inverse limit of a tower of quasicategories with
`κ`-continuous categorical-fibration transitions yields HTT Lemma 5.3.4.12(2),
combining with `smallKappaFilteredColimits_limit_categoricalFibrationTower` for
the full statement of HTT Lemma 5.3.4.12.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

private abbrev towerStep (n : ℕ) : (op (n + 1) : ℕᵒᵖ) ⟶ op n :=
  (homOfLE (Nat.le_add_right n 1)).op

private abbrev restrictionGeometric {S T : SSet.{u}} (i : T ⟶ S) (P : Over S) : Prop :=
  simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app P).left

/-! ### Uncountable cardinal bound in the ambient universe -/

private theorem hasCardinalLT_arrow_natOp :
    HasCardinalLT (Arrow ℕᵒᵖ) (Order.succ Cardinal.aleph0.{u}) := by
  rw [hasCardinalLT_arrow_op_iff]
  have hCount : Countable (Arrow ℕ) := by
    refine Function.Injective.countable (f := fun a : Arrow ℕ ↦ (a.left, a.right)) ?_
    intro a b h
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    congr 1
    exact Subsingleton.elim _ _
  have hle : Cardinal.mk (Arrow ℕ) ≤ Cardinal.aleph0.{0} := Cardinal.mk_le_aleph0
  rw [HasCardinalLT]
  calc
    Cardinal.lift.{u} (Cardinal.mk (Arrow ℕ)) ≤ Cardinal.lift.{u} Cardinal.aleph0.{0} :=
      Cardinal.lift_le.2 hle
    _ = Cardinal.aleph0.{u} := Cardinal.lift_aleph0
    _ < Order.succ Cardinal.aleph0.{u} := Order.lt_succ _
    _ = Cardinal.lift.{0} (Order.succ Cardinal.aleph0.{u}) := by simp

private theorem exists_ambient_uncountable_bound {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 < κ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ HasCardinalLT (Arrow ℕᵒᵖ) τ ∧
      Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ := by
  refine ⟨Order.succ Cardinal.aleph0.{u}, Cardinal.isRegular_succ (le_refl _),
    hasCardinalLT_arrow_natOp, ?_⟩
  rw [Cardinal.lift_succ, Cardinal.lift_aleph0]
  have h : Cardinal.lift.{u} Cardinal.aleph0.{v} < Cardinal.lift.{u} κ := Cardinal.lift_lt.2 hκ
  rw [Cardinal.lift_aleph0] at h
  exact Order.succ_le_of_lt h

private theorem isCardinalFiltered_of_poset_condition {J : Type u} [PartialOrder J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (h : ∀ U : Set J, HasCardinalLT U κ → ∃ b : J, ∀ a ∈ U, a ≤ b) :
    IsCardinalFiltered J κ where
  nonempty_cocone F hF := by
    have hs := (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
      (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := h (Set.range F.obj) hs
    exact ⟨Cocone.mk b
      { app := fun j ↦ homOfLE (hb _ ⟨j, rfl⟩)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-! ### Relative-nerve fibrant tower replacement and filtered colimit comparison -/

private theorem lift_to_kanTower_limit {A B : SSet.{u}} (i : A ⟶ B)
    (F : ℕᵒᵖ ⥤ SSet.{u}) (a : A ⟶ limit F)
    (h₀ : HasLiftingProperty i (terminal.from (F.obj (op 0))))
    (hs : ∀ n : ℕ, HasLiftingProperty i (F.map (towerStep n))) :
    ∃ b : B ⟶ limit F, i ≫ b = a := by
  let stage (n : ℕ) := {b : B ⟶ F.obj (op n) // i ≫ b = a ≫ limit.π F (op n)}
  let base : CommSq (a ≫ limit.π F (op 0)) i (terminal.from (F.obj (op 0)))
      (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  let first : stage 0 := ⟨base.lift, base.fac_left⟩
  let step (n : ℕ) (b : stage n) :
      {v : stage (n + 1) // v.val ≫ F.map (towerStep n) = b.val} := by
    let := hs n
    let sq : CommSq (a ≫ limit.π F (op (n + 1))) i (F.map (towerStep n)) b.val :=
      ⟨by rw [Category.assoc, limit.w, b.property]⟩
    exact ⟨⟨sq.lift, sq.fac_left⟩, sq.fac_right⟩
  let choices : ∀ n, stage n := Nat.rec first (fun n b ↦ (step n b).val)
  let legs : (Functor.const ℕᵒᵖ).obj B ⟶ F :=
    NatTrans.ofOpSequence (fun n ↦ (choices n).val) (fun n ↦ by
      change 𝟙 B ≫ _ = _
      rw [Category.id_comp]
      exact (step n (choices n)).property.symm)
  refine ⟨limit.lift F ⟨B, legs⟩, limit.hom_ext fun n ↦ ?_⟩
  rw [Category.assoc, limit.lift_π]
  exact (choices n.unop).property

private theorem kanComplex_limit_of_kanTower (F : ℕᵒᵖ ⥤ SSet.{u})
    (h₀ : (F.obj (op 0)).KanComplex)
    (hs : ∀ n : ℕ, Fibration (F.map (towerStep n))) : (limit F).KanComplex := by
  apply (isFibrant_iff _).2
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  refine ⟨fun {a b} _ ↦ ?_⟩
  have h₀' : HasLiftingProperty i (terminal.from (F.obj (op 0))) := by
    let : Fibration (terminal.from (F.obj (op 0))) := (isFibrant_iff _).1 h₀
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance _ hi
  obtain ⟨l, hl⟩ := lift_to_kanTower_limit i F a h₀' (fun n ↦
    (SSet.modelCategoryQuillen.fibration_iff _).1 (hs n) _ hi)
  exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩

private theorem fibration_app_of_projectiveFibration {J : Type u} [SmallCategory J]
    {A B : J ⥤ SSet.{u}} (p : A ⟶ B)
    (hp : letI := projectiveKanQuillenModelCategory J; fibrations (J ⥤ SSet.{u}) p) (j : J) :
    Fibration (p.app j) := by
  let : ModelCategory (J ⥤ SSet.{u}) := projectiveKanQuillenModelCategory J
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at hp
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 (hp j)

private theorem geometricWeakEquivalence_app_of_projectiveWeakEquivalence {J : Type u}
    [SmallCategory J] {A B : J ⥤ SSet.{u}} (p : A ⟶ B)
    (hp : letI := projectiveKanQuillenModelCategory J; weakEquivalences (J ⥤ SSet.{u}) p) (j : J) :
    simplicialGeometricWeakEquivalences (p.app j) := by
  let : ModelCategory (J ⥤ SSet.{u}) := projectiveKanQuillenModelCategory J
  rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hp
  exact hp j

set_option backward.isDefEq.respectTransparency false in
private theorem exists_relativeNerveTowerReplacement {J : Type u} [SmallCategory J]
    (Q : ℕᵒᵖ ⥤ Over (nerve J)) :
    ∃ (F : ℕᵒᵖ ⥤ (J ⥤ SSet.{u})) (m : Q ⟶ F ⋙ relativeNerveFunctor),
      (∀ n j, ((F.obj (op n)).obj j).KanComplex) ∧
      (∀ n j, Fibration ((F.map (towerStep n)).app j)) ∧
      IsCovariantFibrantTower (F ⋙ relativeNerveFunctor) ∧
      (∀ n, covariantHEquivalences (nerve J) (m.app (op n))) := by
  let A := RelativeNerve.adjunction (C := J)
  let L := RelativeNerve.leftAdjointFunctor (C := J)
  let R := relativeNerveFunctor (C := J)
  let D := J ⥤ SSet.{u}
  let : ModelCategory D := projectiveKanQuillenModelCategory J
  let start := factorizationData (trivialCofibrations D) (fibrations D)
    (terminal.from (L.obj (Q.obj (op 0))))
  let stage (n : ℕ) :=
    Σ G : D, {g : L.obj (Q.obj (op n)) ⟶ G // IsFibrant G ∧ weakEquivalences D g}
  let stageMap {n : ℕ} (G : stage n) : L.obj (Q.obj (op n)) ⟶ G.1 := G.2.val
  let advance (n : ℕ) (Z : stage n) :=
    factorizationData (trivialCofibrations D) (fibrations D)
      (L.map (Q.map (towerStep n)) ≫ stageMap Z)
  have hStartFib : IsFibrant start.Z := by
    let : Fibration start.p := (fibration_iff _).2 start.hp
    let : IsFibrant (⊤_ D) :=
      (isFibrant_iff_of_isTerminal (𝟙 (⊤_ D)) terminalIsTerminal).2 inferInstance
    exact isFibrant_of_fibration start.p
  let Z : ∀ n, stage n := Nat.rec
    ⟨start.Z, ⟨start.i, hStartFib, start.hi.2⟩⟩
    (fun n Z ↦ ⟨(advance n Z).Z, ⟨(advance n Z).i, by
      let : IsFibrant Z.1 := Z.2.property.1
      let : Fibration (advance n Z).p := (fibration_iff _).2 (advance n Z).hp
      exact isFibrant_of_fibration (advance n Z).p, (advance n Z).hi.2⟩⟩)
  let arrow (n : ℕ) : (Z (n + 1)).1 ⟶ (Z n).1 := (advance n (Z n)).p
  let F : ℕᵒᵖ ⥤ D := Functor.ofOpSequence (X := fun n ↦ (Z n).1) arrow
  have hFmap (n : ℕ) : F.map (towerStep n) = (advance n (Z n)).p :=
    @Functor.ofOpSequence_map_homOfLE_succ _ _ (fun n ↦ (Z n).1) arrow n
  have hKan (n : ℕ) (j : J) : ((F.obj (op n)).obj j).KanComplex := by
    let : IsFibrant (Z n).1 := (Z n).2.property.1
    exact RelativeNerve.kanComplex_obj_of_projectiveFibrant (Z n).1 j
  have hFib (n : ℕ) (j : J) : Fibration ((F.map (towerStep n)).app j) := by
    rw [hFmap]
    exact fibration_app_of_projectiveFibration (advance n (Z n)).p (advance n (Z n)).hp j
  let m : Q ⟶ F ⋙ R := NatTrans.ofOpSequence
    (fun n ↦ A.homEquiv (Q.obj (op n)) (Z n).1 (stageMap (Z n))) (by
      intro n
      change Q.map (towerStep n) ≫ A.homEquiv _ _ (stageMap (Z n)) =
        A.homEquiv _ _ (stageMap (Z (n + 1))) ≫ relativeNerveFunctor.map (F.map (towerStep n))
      rw [hFmap, ← A.homEquiv_naturality_left, ← A.homEquiv_naturality_right]
      exact congrArg (A.homEquiv _ _) (advance n (Z n)).fac.symm)
  have hCovFib : IsCovariantFibrantTower (F ⋙ R) := by
    refine ⟨?_, fun n ↦ ?_⟩
    · let : R.IsRightAdjoint := A.isRightAdjoint
      have ht : IsTerminal (R.obj (⊤_ D)) := terminalIsTerminal.isTerminalObj R (⊤_ D)
      let e : R.obj (⊤_ D) ≅ Over.mk (𝟙 (nerve J)) :=
        ht.uniqueUpToIso Over.mkIdTerminal
      have hcomp : Over.mkIdTerminal.from (R.obj (F.obj (op 0))) = R.map start.p ≫ e.hom :=
        Over.mkIdTerminal.hom_ext _ _
      have hRp : covariantHFibrations (nerve J) (R.map start.p) :=
        RelativeNerve.covariantHFibrations_relativeNerveMap start.p
          (fibration_app_of_projectiveFibration start.p start.hp)
      change covariantHFibrations (nerve J) (Over.mkIdTerminal.from (R.obj (F.obj (op 0))))
      rw [hcomp]
      refine (covariantHFibrations_iff _).2 fun A' B' i hi hw ↦ ?_
      let : HasLiftingProperty i (R.map start.p) := (covariantHFibrations_iff _).1 hRp i hi hw
      infer_instance
    · exact RelativeNerve.covariantHFibrations_relativeNerveMap (F.map (towerStep n)) (hFib n)
  have hm (n : ℕ) : covariantHEquivalences (nerve J) (m.app (op n)) := by
    change covariantHEquivalences (nerve J)
      (RelativeNerve.adjunction.homEquiv (Q.obj (op n)) (Z n).1 (stageMap (Z n)))
    refine (RelativeNerve.covariantHEquivalences_iff_geometric_mate (hKan n) _).2 ?_
    change ∀ c, simplicialGeometricWeakEquivalences
      (((RelativeNerve.adjunction.homEquiv (Q.obj (op n)) (Z n).1).symm
        (RelativeNerve.adjunction.homEquiv (Q.obj (op n)) (Z n).1 (stageMap (Z n)))).app c)
    rw [Equiv.symm_apply_apply]
    exact geometricWeakEquivalence_app_of_projectiveWeakEquivalence
      (stageMap (Z n)) (Z n).2.property.2
  exact ⟨F, m, hKan, hFib, hCovFib, hm⟩

set_option backward.isDefEq.respectTransparency false in
private def coconeOfRightCone {J : Type u} [SmallCategory J]
    (F : OrdinaryRightCone J ⥤ SSet.{u}) : Cocone (OrdinaryRightCone.incl J ⋙ F) where
  pt := F.obj (OrdinaryRightCone.apex J)
  ι :=
    { app := fun j ↦ F.map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
      naturality := by
        intro j k f
        change F.map ((OrdinaryRightCone.incl J).map f) ≫
            F.map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left k)) =
          F.map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        exact congrArg F.map ((OrdinaryRightCone.apexIsTerminal J).hom_ext _ _) }

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_relativeNerve_iff_colimit_desc {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] (F : OrdinaryRightCone J ⥤ SSet.{u})
    (hF : ∀ j, (F.obj j).KanComplex) :
    restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (relativeNerveFunctor.obj F) ↔
      simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F)) := by
  let B := OrdinaryRightCone.incl J
  let c := coconeOfRightCone F
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let e := (isPullback_relativeNerveReindex B F).isoPullback
  let i := pullback.fst (relativeNerveProjection F) (nerveMap B)
  let v := RelativeNerve.terminalEvaluation F (OrdinaryRightCone.apexIsTerminal J)
  have he : e.hom ≫ i = relativeNerveReindex B F :=
    (isPullback_relativeNerveReindex B F).isoPullback_hom_fst
  have hv : W v := simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation F hF _
  have hcomp : relativeNerveReindex B F ≫ v = relativeNerveCoconeMap c.ι := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rcases d with ⟨⟨n⟩⟩
    change _ = (relativeNerveCoconeMap c.ι).app (op ⦋n⦌) x
    erw [relativeNerveCoconeMap_app]
    rfl
  have hcol := simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit
    (colimit.isColimit (B ⋙ F))
  change W i ↔ W (colimit.desc _ c)
  calc
    W i ↔ W (e.hom ≫ i) := (W.cancel_left_of_respectsIso e.hom i).symm
    _ ↔ W ((e.hom ≫ i) ≫ v) := (W.postcomp_iff _ _ hv).symm
    _ ↔ W (relativeNerveCoconeMap (colimit.cocone (B ⋙ F)).ι ≫ colimit.desc _ c) := by
      rw [he, hcomp, relativeNerveCoconeMap_colimit_desc]
    _ ↔ W (colimit.desc _ c) := W.precomp_iff _ _ hcol

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_colimit_desc_rightConeTower {J : Type u} [SmallCategory J]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hNat : HasCardinalLT (Arrow ℕᵒᵖ) τ)
    (F : ℕᵒᵖ ⥤ (OrdinaryRightCone J ⥤ SSet.{u}))
    (hKan : ∀ n j, ((F.obj (op n)).obj j).KanComplex)
    (hFib : ∀ n j, Fibration ((F.map (towerStep n)).app j))
    (h : ∀ n, simplicialGeometricWeakEquivalences
      (colimit.desc _ (coconeOfRightCone (F.obj (op n))))) :
    simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (limit F))) := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let V := (Functor.whiskeringLeft J (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.incl J)
  let E := (evaluation (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.apex J)
  let C : (J ⥤ SSet.{u}) ⥤ SSet.{u} := colim
  let : PreservesLimitsOfShape ℕᵒᵖ C :=
    cardinalFilteredSimplicialColim_preservesLimitsOfShape hNat
  let eV : V.obj (limit F) ≅ limit (F ⋙ V) := preservesLimitIso V F
  let eC : C.obj (limit (F ⋙ V)) ≅ limit ((F ⋙ V) ⋙ C) := preservesLimitIso C (F ⋙ V)
  let eE : E.obj (limit F) ≅ limit (F ⋙ E) := preservesLimitIso E F
  let η : (F ⋙ V) ⋙ C ⟶ F ⋙ E :=
    { app := fun n ↦ colimit.desc _ (coconeOfRightCone (F.obj n))
      naturality := by
        intro n m a
        apply colimit.hom_ext
        intro j
        have hL :
            colimit.ι (OrdinaryRightCone.incl J ⋙ F.obj n) j ≫
                colimMap (V.map (F.map a)) ≫
                  colimit.desc (OrdinaryRightCone.incl J ⋙ F.obj m) (coconeOfRightCone (F.obj m)) =
              (F.map a).app (Join.left j) ≫
                (F.obj m).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) := by
          rw [ι_colimMap_assoc]
          change (F.map a).app (Join.left j) ≫
              colimit.ι (OrdinaryRightCone.incl J ⋙ F.obj m) j ≫
                colimit.desc (OrdinaryRightCone.incl J ⋙ F.obj m) (coconeOfRightCone (F.obj m)) = _
          rw [colimit.ι_desc]
          rfl
        have hR :
            (colimit.ι (OrdinaryRightCone.incl J ⋙ F.obj n) j ≫
                colimit.desc (OrdinaryRightCone.incl J ⋙ F.obj n) (coconeOfRightCone (F.obj n))) ≫
                (F.map a).app (OrdinaryRightCone.apex J) =
              (F.obj n).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) ≫
                (F.map a).app (OrdinaryRightCone.apex J) := by
          rw [colimit.ι_desc]
          rfl
        change (colimit.ι (OrdinaryRightCone.incl J ⋙ F.obj n) j ≫ colimMap (V.map (F.map a))) ≫
            colimit.desc _ (coconeOfRightCone (F.obj m)) =
          (colimit.ι (OrdinaryRightCone.incl J ⋙ F.obj n) j ≫
            colimit.desc _ (coconeOfRightCone (F.obj n))) ≫
            (F.map a).app (OrdinaryRightCone.apex J)
        rw [Category.assoc, hL, hR]
        exact ((F.map a).naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))).symm }
  have hcomp :
      colimit.desc _ (coconeOfRightCone (limit F)) ≫ eE.hom =
        (C.map eV.hom ≫ eC.hom) ≫ limMap η := by
    apply colimit.hom_ext
    intro j
    apply limit.hom_ext
    intro n
    have hEπ : eE.hom ≫ limit.π (F ⋙ E) n = E.map (limit.π F n) :=
      preservesLimitIso_hom_π E F n
    have hCπ : eC.hom ≫ limit.π ((F ⋙ V) ⋙ C) n = C.map (limit.π (F ⋙ V) n) :=
      preservesLimitIso_hom_π C (F ⋙ V) n
    have hVπ : eV.hom ≫ limit.π (F ⋙ V) n = V.map (limit.π F n) :=
      preservesLimitIso_hom_π V F n
    have hL :
        (colimit.ι (OrdinaryRightCone.incl J ⋙ limit F) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ limit F) (coconeOfRightCone (limit F)) ≫
              eE.hom) ≫ limit.π (F ⋙ E) n =
          (limit.π F n).app (Join.left j) ≫
            (F.obj n).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) := by
      rw [Category.assoc, Category.assoc, hEπ, colimit.ι_desc_assoc]
      exact (limit.π F n).naturality ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
    have hR :
        (colimit.ι (OrdinaryRightCone.incl J ⋙ limit F) j ≫
            (C.map eV.hom ≫ eC.hom) ≫ limMap η) ≫ limit.π (F ⋙ E) n =
          (limit.π F n).app (Join.left j) ≫
            (F.obj n).map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) := by
      have h1 : (C.map eV.hom ≫ eC.hom) ≫ limMap η ≫ limit.π (F ⋙ E) n =
          C.map (V.map (limit.π F n)) ≫ η.app n := by
        rw [limMap_π, Category.assoc, ← Category.assoc eC.hom, hCπ, ← Category.assoc,
          ← C.map_comp, hVπ]
      rw [Category.assoc, Category.assoc, h1]
      change colimit.ι (OrdinaryRightCone.incl J ⋙ limit F) j ≫
          colimMap (V.map (limit.π F n)) ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ F.obj n) (coconeOfRightCone (F.obj n)) = _
      rw [ι_colimMap_assoc]
      change (limit.π F n).app (Join.left j) ≫
          colimit.ι (OrdinaryRightCone.incl J ⋙ F.obj n) j ≫
            colimit.desc (OrdinaryRightCone.incl J ⋙ F.obj n) (coconeOfRightCone (F.obj n)) = _
      rw [colimit.ι_desc]
      rfl
    simpa only [Category.assoc] using hL.trans hR.symm
  have hKanSrc (n : ℕ) : (((F ⋙ V) ⋙ C).obj (op n)).KanComplex :=
    kanComplex_colimit_of_filtered ((F ⋙ V).obj (op n)) (fun j ↦ hKan n (Join.left j))
  have hKanTgt (n : ℕ) : ((F ⋙ E).obj (op n)).KanComplex :=
    hKan n (OrdinaryRightCone.apex J)
  have hFibSrc (n : ℕ) : Fibration (((F ⋙ V) ⋙ C).map (towerStep n)) :=
    SSet.fibration_colimMap_of_filtered (V.map (F.map (towerStep n)))
      (fun j ↦ hFib n (Join.left j))
  have hFibTgt (n : ℕ) : Fibration ((F ⋙ E).map (towerStep n)) :=
    hFib n (OrdinaryRightCone.apex J)
  have hInv (n : ℕ) : HasSimplicialHomotopyInverse (η.app (op n)) := by
    let := hKanSrc n
    let := hKanTgt n
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (h n))
  have hlim : simplicialGeometricWeakEquivalences (limMap η) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_limMap_of_kanTowers η hKanSrc hKanTgt hFibSrc hFibTgt hInv)
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eE.hom).1
  rw [hcomp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) hlim

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_limit_nerve {J : Type u} [SmallCategory J]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hNat : HasCardinalLT (Arrow ℕᵒᵖ) τ)
    (Q : ℕᵒᵖ ⥤ Over (nerve (OrdinaryRightCone J)))
    (hQ₀ : leftFibrations (Q.obj (op 0)).hom)
    (hQstep : ∀ n : ℕ, leftFibrations (Q.map (towerStep n)).left)
    (h : ∀ n : ℕ, restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (Q.obj (op n))) :
    restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (limit Q) := by
  let a := nerveMap (OrdinaryRightCone.incl J)
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  obtain ⟨F, m, hKan, hFib, hCovFib, hm⟩ := exists_relativeNerveTowerReplacement Q
  let R := relativeNerveFunctor (C := OrdinaryRightCone J)
  have hRKan (n : ℕ) : leftFibrations ((F ⋙ R).obj (op n)).hom :=
    leftFibrations_relativeNerveProjection (F.obj (op n)) (hKan n)
  have hQobj (n : ℕ) : leftFibrations (Q.obj (op n)).hom := by
    induction n with
    | zero => exact hQ₀
    | succ n ih =>
      rw [← Over.w (Q.map (towerStep n))]
      exact leftFibrations.comp_mem _ _ (hQstep n) ih
  have hc (n : ℕ) :
      simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (F.obj (op n)))) :=
    (geometric_restrict_relativeNerve_iff_colimit_desc (F.obj (op n)) (hKan n)).1
      ((geometric_restriction_iff_of_covariantHEquivalences a
        (m.app (op n)) (hQobj n) (hRKan n) (hm n)).1 (h n))
  have hlimMap : covariantHEquivalences (nerve (OrdinaryRightCone J)) (limMap m) :=
    covariantHEquivalences_limMap_of_leftFibrationTower m hQ₀ hQstep hCovFib hm
  have hlimQ : leftFibrations (limit Q).hom :=
    leftFibrations_limit_of_tower Q hQ₀ hQstep
  have hRstep (n : ℕ) : leftFibrations ((F ⋙ R).map (towerStep n)).left :=
    (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_of_covariantHFibrations (hCovFib.succ n))
  have hlimR : leftFibrations (limit (F ⋙ R)).hom :=
    leftFibrations_limit_of_tower (F ⋙ R) (hRKan 0) hRstep
  apply (geometric_restriction_iff_of_covariantHEquivalences a
    (limMap m) hlimQ hlimR hlimMap).2
  let : R.IsRightAdjoint := (RelativeNerve.adjunction (C := OrdinaryRightCone J)).isRightAdjoint
  let e : R.obj (limit F) ≅ limit (F ⋙ R) := preservesLimitIso R F
  have hLimKan (j : OrdinaryRightCone J) : ((limit F).obj j).KanComplex := by
    let ev := (evaluation (OrdinaryRightCone J) SSet.{u}).obj j
    let eEv : ev.obj (limit F) ≅ limit (F ⋙ ev) := preservesLimitIso ev F
    have hK : (limit (F ⋙ ev)).KanComplex :=
      kanComplex_limit_of_kanTower (F ⋙ ev) (hKan 0 j) (fun n ↦ hFib n j)
    let : (limit (F ⋙ ev)).KanComplex := hK
    exact (isFibrant_iff_of_isTerminal (eEv.hom ≫ terminal.from _) terminalIsTerminal).2
      inferInstance
  have he : leftFibrations (R.obj (limit F)).hom :=
    leftFibrations_relativeNerveProjection (limit F) hLimKan
  exact ((LeftFibrationCovariantZigzag.of_iso e.symm he).geometric_restriction_iff a).2
    ((geometric_restrict_relativeNerve_iff_colimit_desc (limit F) hLimKan).2
      (geometric_colimit_desc_rightConeTower hNat F hKan hFib hc))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionGeometric_overMapIso {B S T : SSet.{u}} (e : B ≅ S)
    (i : T ⟶ B) (P : Over S) :
    restrictionGeometric i ((Over.map e.inv).obj P) ↔ restrictionGeometric (i ≫ e.hom) P := by
  let hP : IsPullback (𝟙 P.left) (P.hom ≫ e.inv) P.hom e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  let h := (IsPullback.of_hasPullback (P.hom ≫ e.inv) i).paste_horiz hP
  have h' : IsPullback (pullback.fst (P.hom ≫ e.inv) i)
      (pullback.snd (P.hom ≫ e.inv) i) P.hom (i ≫ e.hom) := by
    simpa only [Category.comp_id] using h
  change simplicialGeometricWeakEquivalences (pullback.fst (P.hom ≫ e.inv) i) ↔
    simplicialGeometricWeakEquivalences (pullback.fst P.hom (i ≫ e.hom))
  rw [← h'.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_limit_ordinaryCone {J : Type u} [SmallCategory J]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hNat : HasCardinalLT (Arrow ℕᵒᵖ) τ)
    (P : ℕᵒᵖ ⥤ Over (simplicialRightCone (nerve J)))
    (hP₀ : leftFibrations (P.obj (op 0)).hom)
    (hPstep : ∀ n : ℕ, leftFibrations (P.map (towerStep n)).left)
    (h : ∀ n : ℕ, restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (P.obj (op n))) :
    restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (limit P) := by
  let e := OrdinaryRightCone.nerveIso J
  let a := nerveMap (OrdinaryRightCone.incl J)
  let V := Over.map e.inv
  let Q := P ⋙ V
  have ha : a ≫ e.hom = simplicialRightConeDiagram.app (nerve J) :=
    OrdinaryRightCone.nerveIso_hom_base J
  have hQ₀ : leftFibrations (Q.obj (op 0)).hom :=
    leftFibrations.comp_mem _ _ hP₀ (leftFibrations.of_isIso e.inv)
  have hQstep (n : ℕ) : leftFibrations (Q.map (towerStep n)).left := hPstep n
  have hq (n : ℕ) : restrictionGeometric a (Q.obj (op n)) :=
    (restrictionGeometric_overMapIso e a (P.obj (op n))).2 (ha ▸ h n)
  have hg := geometric_restrict_limit_nerve hNat Q hQ₀ hQstep hq
  let eEquiv : Over (simplicialRightCone (nerve J)) ≌ Over (nerve (OrdinaryRightCone J)) :=
    CategoryTheory.Equivalence.mk V (Over.map e.hom)
      (NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl X.left) (by simp [V]))
        (fun f ↦ by apply Over.OverMorphism.ext; simp [V]))
      (NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl X.left) (by simp [V]))
        (fun f ↦ by apply Over.OverMorphism.ext; simp [V]))
  let : V.IsEquivalence := eEquiv.isEquivalence_functor
  let eQ : V.obj (limit P) ≅ limit Q := preservesLimitIso V P
  have hz := LeftFibrationCovariantZigzag.of_iso eQ (leftFibrations_limit_of_tower Q hQ₀ hQstep)
  have hw := (hz.geometric_restriction_iff a).2 hg
  simpa only [ha] using (restrictionGeometric_overMapIso e a (limit P)).1 hw

/-! ### Reindexing `compactLeftFibrationTestCone` along a cofinal map -/

set_option backward.isDefEq.respectTransparency false in
private theorem compactLeftFibrationTestCone_reindex {J K C : SSet.{u}} (f : J ⟶ K)
    (P : Over C) (c : simplicialRightCone K ⟶ C) :
    compactLeftFibrationTestCone P (simplicialRightConeFunctor.map f ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        compactLeftFibrationTestCone P c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map f) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (L.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u, u + 1} f (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc,
      show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinIso K Δ[0]).hom = _ from hj,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u, u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map f ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map f ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u, u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map f) =
      simplicialRightConeFunctor.map (L.map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactLeftFibrationTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ smallLeftFibrationDiagram P.hom) hinv

private theorem restrictionGeometric_pullback_reindex_iff {J K C : SSet.{u}}
    {i : J ⟶ K} (hi : IsCofinal i) (P : Over C) (hP : leftFibrations P.hom)
    (c : simplicialRightCone K ⟶ C) :
    restrictionGeometric (simplicialRightConeDiagram.app K) ((Over.pullback c).obj P) ↔
      restrictionGeometric (simplicialRightConeDiagram.app J)
        ((Over.pullback (simplicialRightConeFunctor.map i ≫ c)).obj P) := by
  have hi' : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map i) :=
    (isCofinal_cofinalLift_iff i).2 hi
  change simplicialGeometricWeakEquivalences
      (pullback.fst ((Over.pullback c).obj P).hom (simplicialRightConeDiagram.app K)) ↔
    simplicialGeometricWeakEquivalences
      (pullback.fst ((Over.pullback (simplicialRightConeFunctor.map i ≫ c)).obj P).hom
        (simplicialRightConeDiagram.app J))
  rw [← compactTestCone_iff_geometric P hP c,
    ← compactTestCone_iff_geometric P hP (simplicialRightConeFunctor.map i ≫ c),
    compactLeftFibrationTestCone_reindex]
  exact (hi'.isColimitDiagram_reindex_iff (compactLeftFibrationTestCone P c)).symm

private theorem leftFibrations_pullback_map {S T : SSet.{u}} (b : T ⟶ S)
    {P Q : Over S} (f : P ⟶ Q) (hf : leftFibrations f.left) :
    leftFibrations ((Over.pullback b).map f).left := by
  have hpb : IsPullback ((Over.pullback b).map f).left (pullback.fst P.hom b)
      (pullback.fst Q.hom b) f.left := by
    have h : IsPullback (((Over.pullback b).map f).left ≫ pullback.snd Q.hom b)
        (pullback.fst P.hom b) b (f.left ≫ Q.hom) := by
      simpa [Over.pullback_map_left] using (IsPullback.of_hasPullback P.hom b).flip
    exact h.of_right (by simp [Over.pullback_map_left]) (IsPullback.of_hasPullback Q.hom b).flip
  exact leftFibrations.of_isPullback hpb.flip hf

/-- Countable-tower clause of **HTT Lemma 5.3.4.8(3)**: for an uncountable
regular cardinal `κ`, the strict inverse limit of a tower of `κ`-compact left
fibrations with left-fibration transitions is a `κ`-compact left fibration. -/
theorem isKappaCompactLeftFibration_limit_of_tower
    {C : SSet.{u}} {κ : Cardinal.{v}} (hκ' : Cardinal.aleph0 < κ)
    (P : ℕᵒᵖ ⥤ Over C)
    (hP₀ : leftFibrations (P.obj (op 0)).hom)
    (hPstep : ∀ n : ℕ, leftFibrations (P.map (homOfLE (Nat.le_add_right n 1)).op).left)
    (hP : ∀ n : ℕ, IsKappaCompactLeftFibration.{u, v, w} κ (P.obj (op n))) :
    IsKappaCompactLeftFibration.{u, v, w} κ (limit P) := by
  have hC : HasSmallKappaFilteredColimits.{u, v, w} C κ := (hP 0).1
  have hLimLF : leftFibrations (limit P).hom := leftFibrations_limit_of_tower P hP₀ hPstep
  refine (isKappaCompactLeftFibration_iff_geometric hLimLF).2 ⟨hC, fun {K} _ hK c hc ↦ ?_⟩
  obtain ⟨τ, hτ, hNat, hτκ⟩ := exists_ambient_uncountable_bound.{u, v} hκ'
  have hKτ : IsKappaFiltered K τ := by
    have hLift : IsKappaFiltered K (Cardinal.lift.{u} κ) :=
      (isKappaFiltered_lift_iff K κ).2 hK
    exact (isKappaFiltered_lift_iff K τ).1 (hLift.of_le hτ.lift hτκ)
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, _, i, b, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ := isCardinalFiltered_of_poset_condition b
  let d := simplicialRightConeFunctor.map i ≫ c
  let U := Over.pullback d
  let : U.IsRightAdjoint := (Over.mapPullbackAdj d).isRightAdjoint
  let Q := P ⋙ U
  have hQ₀ : leftFibrations (Q.obj (op 0)).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hP₀
  have hQstep (n : ℕ) : leftFibrations (Q.map (towerStep n)).left :=
    leftFibrations_pullback_map d (P.map (towerStep n)) (hPstep n)
  have hQ (n : ℕ) :
      restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (Q.obj (op n)) := by
    have hn : restrictionGeometric (simplicialRightConeDiagram.app K)
        ((Over.pullback c).obj (P.obj (op n))) :=
      ((isKappaCompactLeftFibration_iff_geometric (hP n).2.1).1 (hP n)).2 hK c hc
    exact (restrictionGeometric_pullback_reindex_iff hi (P.obj (op n)) (hP n).2.1 c).1 hn
  have hlimQ := geometric_restrict_limit_ordinaryCone hNat Q hQ₀ hQstep hQ
  let e : U.obj (limit P) ≅ limit Q := preservesLimitIso U P
  have hz := LeftFibrationCovariantZigzag.of_iso e (leftFibrations_limit_of_tower Q hQ₀ hQstep)
  have hd : restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (U.obj (limit P)) :=
    (hz.geometric_restriction_iff (simplicialRightConeDiagram.app (nerve J))).2 hlimQ
  exact (restrictionGeometric_pullback_reindex_iff hi (limit P) hLimLF c).2 hd

/-! ### Undercategory tower of a vertex in an inverse limit -/

set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrations_undercategory_pullbackLift {K X Y : SSet.{u}}
    (p : K ⟶ X) {r : K ⟶ Y} (f : X ⟶ Y) [InnerFibration f] (hr : p ≫ f = r) :
    leftFibrations (pullback.lift
      (simplicialUndercategoryChange p (𝟙 K) f (by rw [Category.id_comp, hr]))
      (simplicialUndercategoryProjection p)
      (by rw [simplicialUndercategoryChange_projection]) :
        simplicialUndercategory p ⟶ pullback (simplicialUndercategoryProjection r) f) := by
  subst hr
  let k := (⊥ : K.Subcomplex).ι
  let : Mono k := inferInstanceAs (Mono (⊥ : K.Subcomplex).ι)
  let hRel := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryRelativeComparison k p f)
  let : IsIso (simplicialUndercategoryProjection (k ≫ p)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot (k ≫ p)
  let : IsIso (simplicialUndercategoryProjection (k ≫ p ≫ f)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot (k ≫ p ≫ f)
  let π₁ := simplicialUndercategoryProjection (k ≫ p)
  let π₂ := simplicialUndercategoryProjection (k ≫ p ≫ f)
  let a := simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 _) f (by simp)
  let b := simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k (𝟙 Y) (by simp)
  have ha : a ≫ π₂ = π₁ ≫ f := simplicialUndercategoryChange_projection (k ≫ p) (𝟙 _) f (by simp)
  have hb : b ≫ π₂ = simplicialUndercategoryProjection (p ≫ f) := by
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (p ≫ f) k (𝟙 Y) (by simp)
  have hpb : IsPullback (pullback.snd a b) (pullback.fst a b ≫ π₁)
      (simplicialUndercategoryProjection (p ≫ f)) f := by
    apply (IsPullback.of_hasPullback a b).flip.of_iso (Iso.refl _) (Iso.refl _) (asIso π₁) (asIso π₂)
    · simp
    · simp
    · simp [hb]
    · simp [ha]
  have heq :
      simplicialUndercategoryRelativeComparison k p f ≫ hpb.isoPullback.hom =
        pullback.lift
          (simplicialUndercategoryChange (r := p ≫ f) p (𝟙 K) f (by simp))
          (simplicialUndercategoryProjection p)
          (by rw [simplicialUndercategoryChange_projection]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpb.isoPullback_hom_fst, simplicialUndercategoryRelativeComparison_snd,
        pullback.lift_fst]
    · rw [Category.assoc, hpb.isoPullback_hom_snd, ← Category.assoc,
        simplicialUndercategoryRelativeComparison_fst, pullback.lift_snd]
      simpa only [π₁, Category.comp_id] using
        simplicialUndercategoryChange_projection (r := k ≫ p) p k (𝟙 X) (by simp)
  rw [← heq]
  exact leftFibrations.comp_mem _ _ hRel (leftFibrations.of_isIso _)

private abbrev stagePoint (F : ℕᵒᵖ ⥤ SSet.{u}) (x : (limit F) _⦋0⦌) (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ F.obj (op n) :=
  SSet.const x ≫ limit.π F (op n)

private abbrev stageUnderPullback (F : ℕᵒᵖ ⥤ SSet.{u}) (x : (limit F) _⦋0⦌) (n : ℕ) :
    Over (limit F) :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection (stagePoint F x n)) (limit.π F (op n)))

set_option backward.isDefEq.respectTransparency false in
private def stageUnderTransition (F : ℕᵒᵖ ⥤ SSet.{u}) (x : (limit F) _⦋0⦌) (n : ℕ) :
    stageUnderPullback F x (n + 1) ⟶ stageUnderPullback F x n :=
  Over.homMk
    (pullback.lift
      (pullback.fst _ _ ≫ simplicialUndercategoryChange (r := stagePoint F x n)
        (stagePoint F x (n + 1)) (𝟙 Δ[0]) (F.map (towerStep n))
        (by rw [Category.id_comp, stagePoint, Category.assoc, limit.w]))
      (pullback.snd _ _)
      (by
        rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
          pullback.condition, Category.assoc, limit.w]))
    (pullback.lift_snd ..)

private def undercategoryTower (F : ℕᵒᵖ ⥤ SSet.{u}) (x : (limit F) _⦋0⦌) :
    ℕᵒᵖ ⥤ Over (limit F) :=
  Functor.ofOpSequence (X := stageUnderPullback F x) (stageUnderTransition F x)

set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrations_stageUnderTransition (F : ℕᵒᵖ ⥤ SSet.{u}) (x : (limit F) _⦋0⦌)
    (n : ℕ) [InnerFibration (F.map (towerStep n))] :
    leftFibrations (stageUnderTransition F x n).left := by
  let f := F.map (towerStep n)
  let p := stagePoint F x (n + 1)
  let r := stagePoint F x n
  have hr : p ≫ f = r := by rw [Category.assoc, limit.w]
  let πr := simplicialUndercategoryProjection r
  let πp := simplicialUndercategoryProjection p
  let rel : Over.mk πp ⟶ Over.mk (pullback.snd πr f) :=
    Over.homMk
      (pullback.lift
        (simplicialUndercategoryChange p (𝟙 Δ[0]) f (by rw [Category.id_comp, hr]))
        πp
        (by rw [simplicialUndercategoryChange_projection]))
      (pullback.lift_snd ..)
  have hrel : leftFibrations rel.left := leftFibrations_undercategory_pullbackLift p f hr
  have hpbMap := leftFibrations_pullback_map (limit.π F (op (n + 1))) rel hrel
  have hpaste : IsPullback
      (pullback.fst (pullback.snd πr f) (limit.π F (op (n + 1))) ≫ pullback.fst πr f)
      (pullback.snd (pullback.snd πr f) (limit.π F (op (n + 1))))
      πr (limit.π F (op n)) := by
    have h := (IsPullback.of_hasPullback (pullback.snd πr f) (limit.π F (op (n + 1)))).paste_horiz
      (IsPullback.of_hasPullback πr f)
    simpa only [f, limit.w] using h
  let e := hpaste.isoPullback
  have heq :
      ((Over.pullback (limit.π F (op (n + 1)))).map rel).left ≫ e.hom =
        (stageUnderTransition F x n).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpaste.isoPullback_hom_fst]
      change pullback.lift (pullback.fst (Over.mk πp).hom (limit.π F (op (n + 1))) ≫ rel.left)
          (pullback.snd (Over.mk πp).hom (limit.π F (op (n + 1)))) _ ≫
          pullback.fst (pullback.snd πr f) (limit.π F (op (n + 1))) ≫ pullback.fst πr f =
        pullback.lift _ _ _ ≫ pullback.fst πr (limit.π F (op n))
      rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]
      change pullback.fst πp (limit.π F (op (n + 1))) ≫
          pullback.lift _ _ _ ≫ pullback.fst πr f = _
      rw [pullback.lift_fst]
    · rw [Category.assoc, hpaste.isoPullback_hom_snd]
      change pullback.lift _ (pullback.snd (Over.mk πp).hom (limit.π F (op (n + 1)))) _ ≫
          pullback.snd (pullback.snd πr f) (limit.π F (op (n + 1))) =
        pullback.lift _ (pullback.snd πp (limit.π F (op (n + 1)))) _ ≫
          pullback.snd πr (limit.π F (op n))
      rw [pullback.lift_snd, pullback.lift_snd]
      rfl
  rw [← heq]
  exact leftFibrations.comp_mem _ _ hpbMap (leftFibrations.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private def undercategoryTowerIso (F : ℕᵒᵖ ⥤ SSet.{u}) (x : (limit F) _⦋0⦌) :
    Over.mk (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ limit F)) ≅
      limit (undercategoryTower F x) := by
  let P := Over.mk (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ limit F))
  let leg (n : ℕ) : P ⟶ stageUnderPullback F x n :=
    Over.homMk
      (pullback.lift
        (simplicialUndercategoryPostcomp (SSet.const x) (limit.π F (op n)))
        P.hom
        (by
          simpa only [P, CategoryTheory.Over.mk_hom] using
            simplicialUndercategoryChange_projection (r := stagePoint F x n)
              (SSet.const x) (𝟙 Δ[0]) (limit.π F (op n)) (by simp [stagePoint])))
      (pullback.lift_snd ..)
  have hleg (n : ℕ) : leg (n + 1) ≫ stageUnderTransition F x n = leg n := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, leg, stageUnderTransition, Over.homMk_left, Category.assoc,
        pullback.lift_fst]
      rw [pullback.lift_fst_assoc]
      apply (simplicialUndercategoryHomEquiv (stagePoint F x n) P.left).injective
      apply Subtype.ext
      have hpost (k : ℕ) :
          (simplicialUndercategoryHomEquiv (stagePoint F x k) P.left
            (simplicialUndercategoryPostcomp (SSet.const x) (limit.π F (op k)))).val =
          (simplicialUndercategoryHomEquiv (SSet.const x) P.left (𝟙 P.left)).val ≫
            limit.π F (op k) := by
        simpa only [Category.id_comp] using
          simplicialUndercategoryHomEquiv_postcomp (SSet.const x) (limit.π F (op k)) (𝟙 P.left)
      rw [simplicialUndercategoryHomEquiv_change, hpost (n + 1), hpost n,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, limit.w]
    · simp only [Over.comp_left, leg, stageUnderTransition, Over.homMk_left, Category.assoc,
        pullback.lift_snd]
  let c : Cone (undercategoryTower F x) :=
    ⟨P, NatTrans.ofOpSequence leg (fun n ↦ by
      change 𝟙 P ≫ leg n = leg (n + 1) ≫ (undercategoryTower F x).map (towerStep n)
      rw [Category.id_comp]
      have hmap : (undercategoryTower F x).map (towerStep n) = stageUnderTransition F x n :=
        @Functor.ofOpSequence_map_homOfLE_succ _ _ (stageUnderPullback F x)
          (stageUnderTransition F x) n
      rw [hmap]
      exact (hleg n).symm)⟩
  let jFun (s : Cone (undercategoryTower F x)) (n : ℕ) :
      simplicialJoin (Δ[0] : SSet.{u}) s.pt.left ⟶ F.obj (op n) :=
    (simplicialUndercategoryHomEquiv (stagePoint F x n) s.pt.left
      ((s.π.app (op n)).left ≫ pullback.fst _ _)).val
  have hjFun (s : Cone (undercategoryTower F x)) (n : ℕ) :
      jFun s (n + 1) ≫ F.map (towerStep n) = jFun s n := by
    have hmap : (undercategoryTower F x).map (towerStep n) = stageUnderTransition F x n :=
      @Functor.ofOpSequence_map_homOfLE_succ _ _ (stageUnderPullback F x)
        (stageUnderTransition F x) n
    have hw : (s.π.app (op (n + 1))).left ≫ (stageUnderTransition F x n).left =
        (s.π.app (op n)).left := by
      have h := congrArg Over.Hom.left (s.w (towerStep n))
      simpa only [hmap, Over.comp_left] using h
    have hfst : ((s.π.app (op (n + 1))).left ≫ pullback.fst _ _) ≫
        simplicialUndercategoryChange (r := stagePoint F x n)
          (stagePoint F x (n + 1)) (𝟙 Δ[0]) (F.map (towerStep n))
          (by rw [Category.id_comp, stagePoint, Category.assoc, limit.w]) =
        (s.π.app (op n)).left ≫ pullback.fst _ _ := by
      rw [← hw, Category.assoc]
      change ((s.π.app (op (n + 1))).left ≫ pullback.fst _ _) ≫ _ =
        (s.π.app (op (n + 1))).left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.assoc]
    have hEq := congrArg
      (fun g ↦ (simplicialUndercategoryHomEquiv (stagePoint F x n) s.pt.left g).val) hfst
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at hEq
    exact hEq
  let vFun (s : Cone (undercategoryTower F x)) :
      simplicialJoin (Δ[0] : SSet.{u}) s.pt.left ⟶ limit F :=
    limit.lift F ⟨simplicialJoin (Δ[0] : SSet.{u}) s.pt.left,
      NatTrans.ofOpSequence (jFun s) (fun n ↦ by
        change 𝟙 _ ≫ jFun s n = jFun s (n + 1) ≫ F.map (towerStep n)
        rw [Category.id_comp]
        exact (hjFun s n).symm)⟩
  have hvinl (s : Cone (undercategoryTower F x)) :
      simplicialJoinInl (Δ[0] : SSet.{u}) s.pt.left ≫ vFun s = SSet.const x := by
    apply limit.hom_ext
    intro n
    rw [Category.assoc, limit.lift_π]
    exact (simplicialUndercategoryHomEquiv (stagePoint F x n.unop) s.pt.left _).property
  let uFun (s : Cone (undercategoryTower F x)) : s.pt.left ⟶ P.left :=
    (simplicialUndercategoryHomEquiv (SSet.const x) s.pt.left).symm ⟨vFun s, hvinl s⟩
  have huFun (s : Cone (undercategoryTower F x)) : uFun s ≫ P.hom = s.pt.hom := by
    apply limit.hom_ext
    intro n
    change (uFun s ≫ simplicialUndercategoryProjection (SSet.const x)) ≫ limit.π F n = _
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
      Category.assoc, limit.lift_π]
    change simplicialJoinInr Δ[0] s.pt.left ≫ jFun s n.unop = _
    rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc]
    exact congrArg (· ≫ limit.π F n) (s.π.app n).w
  have hlim : IsLimit c := by
    refine {
      lift := fun s ↦ Over.homMk (uFun s) (huFun s)
      fac := fun s n ↦ by
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · change (uFun s ≫ (leg n.unop).left) ≫ pullback.fst _ _ = _
          rw [Category.assoc]
          change uFun s ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
          rw [pullback.lift_fst]
          apply (simplicialUndercategoryHomEquiv (stagePoint F x n.unop) s.pt.left).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply, limit.lift_π]
          rfl
        · have hR : ((s.π.app n).left ≫ pullback.snd _ _) = s.pt.hom := (s.π.app n).w
          rw [hR]
          change (uFun s ≫ (leg n.unop).left) ≫ pullback.snd _ _ = s.pt.hom
          rw [Category.assoc]
          change uFun s ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ = s.pt.hom
          rw [pullback.lift_snd]
          exact huFun s
      uniq := fun s m hm ↦ by
        apply Over.OverMorphism.ext
        apply (simplicialUndercategoryHomEquiv (SSet.const x) s.pt.left).injective
        apply Subtype.ext
        change (simplicialUndercategoryHomEquiv (SSet.const x) s.pt.left m.left).val =
          (simplicialUndercategoryHomEquiv (SSet.const x) s.pt.left (uFun s)).val
        rw [Equiv.apply_symm_apply]
        apply limit.hom_ext
        intro n
        rw [limit.lift_π, ← simplicialUndercategoryHomEquiv_postcomp]
        have h := congrArg (fun g : s.pt ⟶ stageUnderPullback F x n.unop ↦
          g.left ≫ pullback.fst _ _) (hm n)
        have h' : m.left ≫ simplicialUndercategoryPostcomp (SSet.const x) (limit.π F n) =
            (s.π.app n).left ≫ pullback.fst _ _ := by
          have h1 : (m ≫ leg n.unop).left ≫ pullback.fst _ _ =
              m.left ≫ simplicialUndercategoryPostcomp (SSet.const x) (limit.π F n) := by
            change (m.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
            rw [Category.assoc, pullback.lift_fst]
          exact h1.symm.trans h
        exact congrArg
          (fun g ↦ (simplicialUndercategoryHomEquiv (stagePoint F x n.unop) s.pt.left g).val) h' }
  exact hlim.conePointUniqueUpToIso (limit.isLimit (undercategoryTower F x))

/-! ### HTT Lemma 5.3.4.12 -/

/-- **HTT Lemma 5.3.4.12(2).** In the strict inverse limit of a tower of
quasicategories with `κ`-continuous categorical-fibration transitions for an
uncountable regular cardinal `κ`, an object whose projection to every stage is
`κ`-compact is itself `κ`-compact. -/
theorem isKappaCompactObject_limit_categoricalFibrationTower
    (F : ℕᵒᵖ ⥤ SSet.{u}) {κ : Cardinal.{v}} (hκ' : Cardinal.aleph0 < κ)
    (hF : ∀ n : ℕ, HasSmallKappaFilteredColimits.{u, v, w} (F.obj (op n)) κ)
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hpres : ∀ n : ℕ, IsSmallKappaContinuous.{u, v, w} (F.map (homOfLE (Nat.le_add_right n 1)).op) κ)
    (x : (limit F) _⦋0⦌)
    (hx : ∀ n : ℕ, IsKappaCompactObject.{u, v, w} κ ((limit.π F (op n)).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u, v, w} κ x := by
  obtain ⟨hLimColim, hLimCont⟩ :=
    smallKappaFilteredColimits_limit_categoricalFibrationTower F κ hF hfib hpres
  let : (limit F).Quasicategory := hLimColim.quasicategory
  have hCompactStage (n : ℕ) :
      IsKappaCompactLeftFibration.{u, v, w} κ (stageUnderPullback F x n) := by
    have hkn : IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const ((limit.π F (op n)).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ F.obj (op n)))) :=
      (isKappaCompactObject_iff_isKappaCompactLeftFibration _).1 (hx n)
    have hEq : stagePoint F x n =
        SSet.const ((limit.π F (op n)).app (op ⦋0⦌) x) := SSet.const_comp x (limit.π F (op n))
    have hkn' : IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection (stagePoint F x n))) :=
      hEq.symm ▸ hkn
    exact hkn'.baseChange (hLimCont n)
  have hP₀ : leftFibrations ((undercategoryTower F x).obj (op 0)).hom :=
    (hCompactStage 0).2.1
  have hPstep (n : ℕ) : leftFibrations ((undercategoryTower F x).map (towerStep n)).left := by
    have hmap : (undercategoryTower F x).map (towerStep n) = stageUnderTransition F x n :=
      @Functor.ofOpSequence_map_homOfLE_succ _ _ (stageUnderPullback F x)
        (stageUnderTransition F x) n
    rw [hmap]
    let : InnerFibration (F.map (towerStep n)) :=
      ((quasicategoryIsofibrations_iff _).1
        (categoricalFibrations_le_quasicategoryIsofibrations _ (hfib n))).1
    exact leftFibrations_stageUnderTransition F x n
  have hLimCompact :
      IsKappaCompactLeftFibration.{u, v, w} κ (limit (undercategoryTower F x)) :=
    isKappaCompactLeftFibration_limit_of_tower hκ' (undercategoryTower F x) hP₀ hPstep hCompactStage
  have hUndercategoryLF :
      leftFibrations (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ limit F)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hIso := undercategoryTowerIso F x
  have hSelfCompact :
      IsKappaCompactLeftFibration.{u, v, w} κ
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ limit F))) :=
    ((LeftFibrationCovariantZigzag.of_iso hIso hLimCompact.2.1).isKappaCompactLeftFibration_iff
      hUndercategoryLF hLimCompact.2.1).2 hLimCompact
  exact (isKappaCompactObject_iff_isKappaCompactLeftFibration x).2 hSelfCompact

/-- **HTT Lemma 5.3.4.12.** For an uncountable regular cardinal `κ` and a tower
of quasicategories with small `κ`-filtered colimits and `κ`-continuous
categorical-fibration transitions:
1. the strict inverse limit admits small `κ`-filtered colimits and each
   projection is `κ`-continuous;
2. any object of the inverse limit whose image in every stage is `κ`-compact
   is `κ`-compact in the inverse limit. -/
theorem hasSmallKappaFilteredColimits_and_isKappaCompactObject_limit_categoricalFibrationTower
    (F : ℕᵒᵖ ⥤ SSet.{u}) {κ : Cardinal.{v}} (hκ' : Cardinal.aleph0 < κ)
    (hF : ∀ n : ℕ, HasSmallKappaFilteredColimits.{u, v, w} (F.obj (op n)) κ)
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hpres : ∀ n : ℕ, IsSmallKappaContinuous.{u, v, w} (F.map (homOfLE (Nat.le_add_right n 1)).op) κ) :
    (HasSmallKappaFilteredColimits.{u, v, w} (limit F) κ ∧
      ∀ n : ℕ, IsSmallKappaContinuous.{u, v, w} (limit.π F (op n)) κ) ∧
    ∀ x : (limit F) _⦋0⦌,
      (∀ n : ℕ, IsKappaCompactObject.{u, v, w} κ ((limit.π F (op n)).app (op ⦋0⦌) x)) →
      IsKappaCompactObject.{u, v, w} κ x :=
  ⟨smallKappaFilteredColimits_limit_categoricalFibrationTower F κ hF hfib hpres,
    isKappaCompactObject_limit_categoricalFibrationTower F hκ' hF hfib hpres⟩

end

end HigherToposTheory
