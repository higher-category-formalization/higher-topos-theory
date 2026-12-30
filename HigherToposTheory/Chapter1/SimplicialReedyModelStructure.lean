module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.CosimplicialSimplexReedy
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter1.ReedyMatchingOpposite
public import HigherToposTheory.Chapter1.ReedyQuillenEquivalences
public import HigherToposTheory.Chapter1.ReedyStageExtensionEquivalence

import all HigherToposTheory.Chapter1.ReedyStageExtensionEquivalence
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The Reedy model structure on simplicial objects

Support for [HTT Corollary A.2.9.30](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=867)
(April 9, 2017, printed pp. 849–850).

For every complete and cocomplete model category `A`, simplicial objects
`SimplexCategoryᵒᵖ ⥤ A` carry the Reedy model structure of HTT Proposition A.2.9.19 for the
Reedy category `Δᵒᵖ`. Every distinguished endomorphism of `Δᵒᵖ` is an identity, so the
correction of Hub #2852 is automatic. Lifts and factorizations are built degree by degree along
the filtration by `n : ℕ` using `ReedyStageExtensionEquivalence`.
-/

public section

open CategoryTheory Limits Opposite
open HomotopicalAlgebra MorphismProperty
open HigherToposTheory.ReedyCategory
open scoped Simplicial

universe v u

namespace HigherToposTheory.SimplicialHomotopyColimitRealization

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Reedy model structure on simplicial objects -/

section SimplicialReedy

variable {A : Type u} [Category.{v} A]

/-- The Book Reedy structure on `SimplexCategoryᵒᵖ`, opposite to `simplexReedyCategory`. -/
abbrev simplexOpReedy : ReedyCategory SimplexCategoryᵒᵖ :=
  simplexReedyCategory.op

/-- Every distinguished left endomorphism of `simplexOpReedy` is an identity. -/
theorem simplexOpReedy_left_endo (j : SimplexCategoryᵒᵖ) (e : j ⟶ j)
    (he : simplexOpReedy.left e) : e = 𝟙 j := by
  have hmono : Mono e.unop := SimplexCategory.mono_iff_injective.2
    ((simplexReedyCategory_right_iff e.unop).1 he)
  have hiso : IsIso e.unop := (SimplexCategory.isIso_iff_of_mono e.unop).2 rfl
  obtain ⟨_, h⟩ := simplexReedyCategory.iso_eqToHom e.unop
  exact Quiver.Hom.unop_inj (h.trans (by simp))

/-- Every distinguished right endomorphism of `simplexOpReedy` is an identity. -/
theorem simplexOpReedy_right_endo (j : SimplexCategoryᵒᵖ) (e : j ⟶ j)
    (he : simplexOpReedy.right e) : e = 𝟙 j := by
  have hepi : Epi e.unop := SimplexCategory.epi_iff_surjective.2
    ((simplexReedyCategory_left_iff e.unop).1 he)
  have hiso : IsIso e.unop := (SimplexCategory.isIso_iff_of_epi e.unop).2 rfl
  obtain ⟨_, h⟩ := simplexReedyCategory.iso_eqToHom e.unop
  exact Quiver.Hom.unop_inj (h.trans (by simp))

/-- The natural-transformation map on matching limits induced by `g : X ⟶ Y`. -/
@[expose] def matchingLimitMap [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (j : SimplexCategoryᵒᵖ) :
    simplexOpReedy.matchingObject X j ⟶ simplexOpReedy.matchingObject Y j :=
  limMap (Functor.whiskerLeft (simplexOpReedy.matchingIndexToBase j) g)

@[reassoc (attr := simp)]
theorem matchingLimitMap_π [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (j : SimplexCategoryᵒᵖ)
    (a : simplexOpReedy.MatchingIndex j) :
    matchingLimitMap g j ≫ limit.π (simplexOpReedy.matchingDiagram Y j) a =
      limit.π (simplexOpReedy.matchingDiagram X j) a ≫ g.app a.obj.right :=
  limMap_π _ a

theorem matchingSquare [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (j : SimplexCategoryᵒᵖ) :
    g.app j ≫ simplexOpReedy.matchingMap Y j =
      simplexOpReedy.matchingMap X j ≫ matchingLimitMap g j := by
  apply limit.hom_ext
  intro a
  simp only [Category.assoc, ReedyCategory.matchingMap_π, matchingLimitMap_π]
  rw [← Category.assoc, ReedyCategory.matchingMap_π]
  exact (g.naturality a.obj.hom).symm

/-- The relative matching map `X_j ⟶ Y_j ×_{M_j(Y)} M_j(X)` of a simplicial map `g : X ⟶ Y`. -/
@[expose] def relativeMatchingMap [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (j : SimplexCategoryᵒᵖ) :
    X.obj j ⟶ pullback (simplexOpReedy.matchingMap Y j) (matchingLimitMap g j) :=
  pullback.lift (g.app j) (simplexOpReedy.matchingMap X j) (matchingSquare g j)

@[reassoc (attr := simp)]
theorem relativeMatchingMap_fst [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (j : SimplexCategoryᵒᵖ) :
    relativeMatchingMap g j ≫ pullback.fst _ _ = g.app j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeMatchingMap_snd [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (j : SimplexCategoryᵒᵖ) :
    relativeMatchingMap g j ≫ pullback.snd _ _ = simplexOpReedy.matchingMap X j :=
  pullback.lift_snd _ _ _

/-- A simplicial object `X : SimplexCategoryᵒᵖ ⥤ A` is Reedy cofibrant if every latching map
`L_j(X) ⟶ X_j` is a cofibration in `A`. -/
@[expose] def IsReedyCofibrant [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) : Prop :=
  ∀ j : SimplexCategoryᵒᵖ, Cofibration (latchingMap X simplexOpReedy j)

/-- The Reedy cofibrations of simplicial objects in `A`. -/
@[expose] def reedyCofibrations [ModelCategory A] [HasColimitsOfSize.{0, 0} A] :
    MorphismProperty (SimplexCategoryᵒᵖ ⥤ A) :=
  fun _ _ f ↦ ∀ j : SimplexCategoryᵒᵖ, cofibrations A (relativeLatchingMap f simplexOpReedy j)

/-- The Reedy trivial cofibrations of simplicial objects in `A` (defined via relative latching maps). -/
@[expose] def reedyTrivialCofibrations [ModelCategory A] [HasColimitsOfSize.{0, 0} A] :
    MorphismProperty (SimplexCategoryᵒᵖ ⥤ A) :=
  fun _ _ f ↦ ∀ j : SimplexCategoryᵒᵖ,
    trivialCofibrations A (relativeLatchingMap f simplexOpReedy j)

/-- The Reedy fibrations of simplicial objects in `A`. -/
@[expose] def reedyFibrations [ModelCategory A] [HasLimitsOfSize.{0, 0} A] :
    MorphismProperty (SimplexCategoryᵒᵖ ⥤ A) :=
  fun _ _ g ↦ ∀ j : SimplexCategoryᵒᵖ, fibrations A (relativeMatchingMap g j)

/-- The Reedy trivial fibrations of simplicial objects in `A` (defined via relative matching maps). -/
@[expose] def reedyTrivialFibrations [ModelCategory A] [HasLimitsOfSize.{0, 0} A] :
    MorphismProperty (SimplexCategoryᵒᵖ ⥤ A) :=
  fun _ _ g ↦ ∀ j : SimplexCategoryᵒᵖ, trivialFibrations A (relativeMatchingMap g j)

/-- Reedy cofibrancy of `X` is equivalent to the map from the constant initial diagram being a
Reedy cofibration. -/
theorem isReedyCofibrant_iff_reedyCofibrations [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) :
    IsReedyCofibrant X ↔
      reedyCofibrations ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to X) := by
  let I₀ : SimplexCategoryᵒᵖ ⥤ A := (Functor.const SimplexCategoryᵒᵖ).obj (⊥_ A)
  let init := (Functor.isInitialConst SimplexCategoryᵒᵖ (initialIsInitial (C := A))).to X
  have hIso (j : SimplexCategoryᵒᵖ) :
      Arrow.mk (relativeLatchingMap init simplexOpReedy j) ≅
        Arrow.mk (latchingMap X simplexOpReedy j) := by
    have hLInit : IsInitial (colimit (rightSieveDiagram I₀ (simplexOpReedy.latchingObjects j))) := by
      let restrict := (Functor.whiskeringLeft _ _ A).obj
        ((simplexOpReedy.latchingObjects j).ι ⋙ simplexOpReedy.rightSliceDomain j)
      exact ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).isInitialObj restrict).isInitialObj colim
    have : IsIso (latchingMap I₀ simplexOpReedy j) := by
      have eq : latchingMap I₀ simplexOpReedy j =
          (hLInit.uniqueUpToIso initialIsInitial).hom := hLInit.hom_ext _ _
      rw [eq]
      infer_instance
    have : IsIso (pushout.inr (latchingMap I₀ simplexOpReedy j)
        (rightSieveColimitMap init (simplexOpReedy.latchingObjects j))) :=
      (IsPushout.of_hasPushout _ _).isIso_inr_of_isIso
    exact Arrow.isoMk (asIso (pushout.inr _ _)).symm (Iso.refl _) (by
      change (asIso (pushout.inr _ _)).inv ≫ latchingMap X simplexOpReedy j =
        relativeLatchingMap init simplexOpReedy j ≫ 𝟙 _
      rw [Category.comp_id, Iso.inv_comp_eq]
      exact (pushout.inr_desc _ _ _).symm)
  constructor
  · intro h j
    exact ((cofibrations A).arrow_mk_iso_iff (hIso j)).2 ((cofibration_iff _).1 (h j))
  · intro h j
    exact (cofibration_iff _).2 (((cofibrations A).arrow_mk_iso_iff (hIso j)).1 (h j))

/-- Every projectively cofibrant simplicial object is Reedy cofibrant. -/
theorem isReedyCofibrant_of_isProjectivelyCofibrant [ModelCategory A]
    [HasColimitsOfSize.{0, 0} A] [HasProducts.{0} A]
    {X : SimplexCategoryᵒᵖ ⥤ A} (hX : IsProjectivelyCofibrant X) :
    IsReedyCofibrant X :=
  (isReedyCofibrant_iff_reedyCofibrations X).2 fun j ↦
    (cofibration_iff _).1 (simplexOpReedy.cofibration_relativeLatchingMap_of_projective hX j)

/-- A constant simplicial object at a cofibrant object is Reedy cofibrant. -/
theorem isReedyCofibrant_const [ModelCategory A] [HasColimitsOfSize.{0, 0} A]
    (Y : A) [IsCofibrant Y] :
    IsReedyCofibrant ((Functor.const SimplexCategoryᵒᵖ).obj Y) := by
  intro j
  rcases j with ⟨⟨n⟩⟩
  cases n with
  | zero =>
    have : IsEmpty (simplexOpReedy.latchingObjects (op ⦋0⦌)).FullSubcategory := by
      refine ⟨fun a ↦ ?_⟩
      have hlt : a.obj.left.obj.unop.len < (⦋0⦌ : SimplexCategory).len := by
        have hstep : reedyStep simplexReedyCategory.left simplexReedyCategory.right
            a.obj.left.obj.unop ⦋0⦌ :=
          reedyStep_op_iff.1 (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)
        exact SimplexCategory.reedyStructure.deg_lt_of_reedyStep hstep
      exact Nat.not_lt_zero _ hlt
    let hInit := (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun
      (colimit.isColimit (rightSieveDiagram ((Functor.const SimplexCategoryᵒᵖ).obj Y)
        (simplexOpReedy.latchingObjects (op ⦋0⦌))))
    have heq : Arrow.mk (latchingMap ((Functor.const SimplexCategoryᵒᵖ).obj Y) simplexOpReedy (op ⦋0⦌)) ≅
        Arrow.mk (initial.to Y) :=
      Arrow.isoMk (hInit.uniqueUpToIso initialIsInitial) (Iso.refl Y) (hInit.hom_ext _ _)
    exact (cofibration_iff _).2 (((cofibrations A).arrow_mk_iso_iff heq).2 (mem_cofibrations (initial.to Y)))
  | succ n =>
    let J := (simplexOpReedy.latchingObjects (op ⦋n + 1⦌)).FullSubcategory
    let baseArrow : ⦋n + 1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0
    have hbaseSurj : Function.Surjective baseArrow.toOrderHom := fun i ↦
      ⟨0, Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm⟩
    let j₀ : J :=
      ⟨Over.mk ⟨baseArrow.op, (simplexReedyCategory_left_iff baseArrow).2 hbaseSurj⟩,
        fun h ↦ Nat.succ_ne_zero n (congrArg (fun k : SimplexCategoryᵒᵖ ↦ k.unop.len) h).symm⟩
    have hfrom (a : J) : Nonempty (j₀ ⟶ a) := by
      let u : a.obj.left.obj.unop ⟶ ⦋0⦌ := SimplexCategory.const _ ⦋0⦌ 0
      have huSurj : Function.Surjective u.toOrderHom := fun i ↦
        ⟨0, Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm⟩
      have huw : a.obj.hom.hom.unop ≫ u = baseArrow := by
        ext x
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((a.obj.hom.hom.unop ≫ u).toOrderHom x).isLt)).trans
          (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (baseArrow.toOrderHom x).isLt)).symm
      refine ⟨ObjectProperty.homMk (Over.homMk ⟨u.op, (simplexReedyCategory_left_iff u).2 huSurj⟩ ?_)⟩
      apply WideSubcategory.hom_ext
      exact congrArg Quiver.Hom.op huw
    let c : Cocone (rightSieveDiagram ((Functor.const SimplexCategoryᵒᵖ).obj Y)
        (simplexOpReedy.latchingObjects (op ⦋n + 1⦌))) :=
      { pt := Y
        ι := { app := fun _ ↦ 𝟙 Y } }
    have hc : IsColimit c :=
      IsColimit.mk (fun s ↦ s.ι.app j₀)
        (fun s a ↦ by
          have hw := s.w (hfrom a).some
          change 𝟙 Y ≫ s.ι.app a = s.ι.app j₀ at hw
          rw [Category.id_comp] at hw
          exact (Category.id_comp _).trans hw.symm)
        (fun s m hm ↦ by simpa [c] using hm j₀)
    have hMap : latchingMap ((Functor.const SimplexCategoryᵒᵖ).obj Y) simplexOpReedy (op ⦋n + 1⦌) =
        (colimit.isoColimitCocone ⟨c, hc⟩).hom := by
      apply colimit.hom_ext
      intro a
      rw [latchingMap_ι, colimit.isoColimitCocone_ι_hom]
      rfl
    rw [hMap]
    infer_instance

/-! ### Stage filtration of `SimplexCategoryᵒᵖ` by degree `n : ℕ` -/

section StageFiltration

/-- Objects of `SimplexCategoryᵒᵖ` of degree strictly less than `n`. -/
private def stageLt (n : ℕ) : ObjectProperty SimplexCategoryᵒᵖ :=
  fun k ↦ k.unop.len < n

/-- Objects of `SimplexCategoryᵒᵖ` of degree at most `n`. -/
private def stageLe (n : ℕ) : ObjectProperty SimplexCategoryᵒᵖ :=
  fun k ↦ k.unop.len ≤ n

private theorem enlargedStageProperty_stageLt (n : ℕ) :
    enlargedStageProperty (stageLt n) (op ⦋n⦌) = stageLe n := by
  ext ⟨⟨k⟩⟩
  change k < n ∨ op ⦋k⦌ = op ⦋n⦌ ↔ k ≤ n
  constructor
  · rintro (h | h)
    · exact Nat.le_of_lt h
    · exact le_of_eq (congrArg (fun x : SimplexCategoryᵒᵖ ↦ x.unop.len) h)
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr rfl

private theorem simplexOpReedy_stageExtension (n : ℕ) :
    simplexOpReedy.StageExtension (stageLt n) (op ⦋n⦌) :=
  simplexOpReedy.stageExtension_of_filtration (fun k : SimplexCategoryᵒᵖ ↦ k.unop.len)
    (fun _ _ step ↦ SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 step))
    rfl (simplexOpReedy_left_endo (op ⦋n⦌)) (simplexOpReedy_right_endo (op ⦋n⦌))

private def stageInclLe {m n : ℕ} (h : m ≤ n) :
    (stageLe m).FullSubcategory ⥤ (stageLe n).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ hk ↦ le_trans hk h

private def enlargedToStageLe (n : ℕ) :
    (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ (stageLe n).FullSubcategory :=
  ObjectProperty.ιOfLE fun x hk ↦ Eq.mp (congrArg (fun P : ObjectProperty _ ↦ P x)
    (enlargedStageProperty_stageLt n)) hk

private def stageLeToEnlarged (n : ℕ) :
    (stageLe n).FullSubcategory ⥤ (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory :=
  ObjectProperty.ιOfLE fun x hk ↦ Eq.mpr (congrArg (fun P : ObjectProperty _ ↦ P x)
    (enlargedStageProperty_stageLt n)) hk

private theorem simplexOpReedy_filtrationStage (n : ℕ) :
    simplexOpReedy.FiltrationStage (stageLt n) (op ⦋n⦌) :=
  (simplexOpReedy_stageExtension n).toFiltrationStage

private abbrev stageLatchingIndexEquiv (n : ℕ) :
    simplexOpReedy.LatchingIndex (P := stageLt n) (j := op ⦋n⦌) ≌
      (simplexOpReedy.latchingObjects (op ⦋n⦌)).FullSubcategory :=
  (simplexOpReedy.latchingObjectsEquivStageLatchingIndex (simplexOpReedy_filtrationStage n)).symm

private abbrev stageMatchingIndexEquiv (n : ℕ) :
    simplexOpReedy.StageMatchingIndex (P := stageLt n) (j := op ⦋n⦌) ≌
      simplexOpReedy.MatchingIndex (op ⦋n⦌) :=
  (simplexOpReedy.matchingIndexEquivStageMatchingIndex (simplexOpReedy_filtrationStage n)).symm

/-- Restricting a global simplicial object `X` to the enlarged stage at `n` has stage incoming
latching map canonically isomorphic to the global latching map `latchingMap X simplexOpReedy (op ⦋n⦌)`. -/
private def stageIncomingIsoGlobal [HasColimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) (n : ℕ) :
    colimit (simplexOpReedy.latchingDiagram (P := stageLt n) (j := op ⦋n⦌)
        (earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙
          (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι ⋙ X)) ≅
      colimit (rightSieveDiagram X (simplexOpReedy.latchingObjects (op ⦋n⦌))) :=
  HasColimit.isoOfNatIso (G := (stageLatchingIndexEquiv n).functor ⋙
      rightSieveDiagram X (simplexOpReedy.latchingObjects (op ⦋n⦌)))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)) ≪≫
    Functor.Final.colimitIso (stageLatchingIndexEquiv n).functor
      (rightSieveDiagram X (simplexOpReedy.latchingObjects (op ⦋n⦌)))

@[reassoc]
private theorem ι_stageIncomingIsoGlobal_hom [HasColimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) (n : ℕ)
    (a : simplexOpReedy.LatchingIndex (P := stageLt n) (j := op ⦋n⦌)) :
    colimit.ι _ a ≫ (stageIncomingIsoGlobal X n).hom =
      colimit.ι (rightSieveDiagram X (simplexOpReedy.latchingObjects (op ⦋n⦌)))
        ((stageLatchingIndexEquiv n).functor.obj a) := by
  simp only [stageIncomingIsoGlobal, Iso.trans_hom, HasColimit.ι_isoOfNatIso_hom_assoc,
    NatIso.ofComponents_hom_app, Iso.refl_hom, Category.id_comp, Functor.Final.ι_colimitIso_hom]

private theorem stageIncomingIsoGlobal_hom_comp [HasColimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) (n : ℕ) :
    (stageIncomingIsoGlobal X n).hom ≫ latchingMap X simplexOpReedy (op ⦋n⦌) =
      simplexOpReedy.stageIncoming (P := stageLt n) (j := op ⦋n⦌)
        ((enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι ⋙ X) := by
  apply colimit.hom_ext
  intro a
  rw [ι_stageIncomingIsoGlobal_hom_assoc, latchingMap_ι, stageIncoming_ι]
  rfl

private theorem stageIncomingIsoGlobal_natural [HasColimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y) (n : ℕ) :
    simplexOpReedy.latchingColimitMap (P := stageLt n) (j := op ⦋n⦌)
        (Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌))
          (Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f)) ≫
        (stageIncomingIsoGlobal Y n).hom =
      (stageIncomingIsoGlobal X n).hom ≫
        rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌)) := by
  apply colimit.hom_ext
  intro a
  rw [latchingColimitMap_ι_assoc, ι_stageIncomingIsoGlobal_hom, ι_stageIncomingIsoGlobal_hom_assoc,
    rightSieveColimitMap_ι]
  rfl

/-- Arrow isomorphism between the stage relative latching map and the global relative latching map. -/
private def stageRelativeLatchingArrowIso [HasColimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y) (n : ℕ) :
    Arrow.mk (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌)
        (Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f)) ≅
      Arrow.mk (relativeLatchingMap f simplexOpReedy (op ⦋n⦌)) := by
  refine Arrow.isoMk
    (asIso (pushout.map _ _ _ _ (𝟙 _) (stageIncomingIsoGlobal Y n).hom
      (stageIncomingIsoGlobal X n).hom
      (by rw [Category.comp_id]; exact (stageIncomingIsoGlobal_hom_comp X n).symm)
      (stageIncomingIsoGlobal_natural f n)))
    (Iso.refl _) ?_
  apply pushout.hom_ext
  · simp [relativeLatchingMap]
  · simp [relativeLatchingMap, stageIncomingIsoGlobal_hom_comp]

/-- Restricting a global simplicial object `X` to the enlarged stage at `n` has stage outgoing
matching map canonically isomorphic to the global matching map `simplexOpReedy.matchingMap X (op ⦋n⦌)`. -/
private def stageOutgoingIsoGlobal [HasLimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) (n : ℕ) :
    simplexOpReedy.matchingObject X (op ⦋n⦌) ≅
      limit (simplexOpReedy.stageMatchingDiagram (P := stageLt n) (j := op ⦋n⦌)
        (earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙
          (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι ⋙ X)) :=
  (Functor.Initial.limitIso (stageMatchingIndexEquiv n).functor
    (simplexOpReedy.matchingDiagram X (op ⦋n⦌))).symm ≪≫
    HasLimit.isoOfNatIso (F := (stageMatchingIndexEquiv n).functor ⋙
        simplexOpReedy.matchingDiagram X (op ⦋n⦌))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl))

@[reassoc]
private theorem stageOutgoingIsoGlobal_hom_π [HasLimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) (n : ℕ)
    (b : simplexOpReedy.StageMatchingIndex (P := stageLt n) (j := op ⦋n⦌)) :
    (stageOutgoingIsoGlobal X n).hom ≫ limit.π _ b =
      limit.π (simplexOpReedy.matchingDiagram X (op ⦋n⦌))
        ((stageMatchingIndexEquiv n).functor.obj b) := by
  simp only [stageOutgoingIsoGlobal, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, NatIso.ofComponents_hom_app, Iso.refl_hom, Category.comp_id,
    Functor.Initial.limitIso_inv, limit.pre_π]

private theorem stageOutgoingIsoGlobal_comp_hom [HasLimitsOfSize.{0, 0} A]
    (X : SimplexCategoryᵒᵖ ⥤ A) (n : ℕ) :
    simplexOpReedy.matchingMap X (op ⦋n⦌) ≫ (stageOutgoingIsoGlobal X n).hom =
      simplexOpReedy.stageOutgoing (P := stageLt n) (j := op ⦋n⦌)
        ((enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι ⋙ X) := by
  apply limit.hom_ext
  intro b
  rw [Category.assoc, stageOutgoingIsoGlobal_hom_π, ReedyCategory.matchingMap_π, stageOutgoing_π]
  rfl

private theorem stageOutgoingIsoGlobal_natural [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (n : ℕ) :
    matchingLimitMap g (op ⦋n⦌) ≫ (stageOutgoingIsoGlobal Y n).hom =
      (stageOutgoingIsoGlobal X n).hom ≫
        simplexOpReedy.matchingLimitMap (P := stageLt n) (j := op ⦋n⦌)
          (Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌))
            (Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι g)) := by
  apply limit.hom_ext
  intro b
  rw [Category.assoc, stageOutgoingIsoGlobal_hom_π, matchingLimitMap_π, Category.assoc,
    ReedyCategory.matchingLimitMap_π, stageOutgoingIsoGlobal_hom_π_assoc]
  rfl

/-- Arrow isomorphism between the global relative matching map and the stage relative matching map. -/
private def stageRelativeMatchingArrowIso [HasLimitsOfSize.{0, 0} A]
    {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (n : ℕ) :
    Arrow.mk (relativeMatchingMap g (op ⦋n⦌)) ≅
      Arrow.mk (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌)
        (Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι g)) := by
  refine Arrow.isoMk (Iso.refl _)
    (asIso (pullback.map _ _ _ _ (𝟙 _) (stageOutgoingIsoGlobal X n).hom
      (stageOutgoingIsoGlobal Y n).hom
      (by rw [Category.id_comp]; exact stageOutgoingIsoGlobal_comp_hom Y n)
      (stageOutgoingIsoGlobal_natural g n))) ?_
  apply pullback.hom_ext
  · simp [relativeMatchingMap]
  · simp [relativeMatchingMap, stageOutgoingIsoGlobal_comp_hom]


/-! ### Global lifting by induction on `n : ℕ` -/

private structure PartialSimplicialLift {U V X Y : SimplexCategoryᵒᵖ ⥤ A}
    (f : U ⟶ V) (g : X ⟶ Y) (top : U ⟶ X) (bottom : V ⟶ Y) (n : ℕ) where
  lift : (stageLe n).ι ⋙ V ⟶ (stageLe n).ι ⋙ X
  fac_left : Functor.whiskerLeft (stageLe n).ι f ≫ lift = Functor.whiskerLeft (stageLe n).ι top
  fac_right : lift ≫ Functor.whiskerLeft (stageLe n).ι g = Functor.whiskerLeft (stageLe n).ι bottom

private def extendPartialSimplicialLift [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    {U V X Y : SimplexCategoryᵒᵖ ⥤ A} {f : U ⟶ V} {g : X ⟶ Y} {top : U ⟶ X} {bottom : V ⟶ Y}
    (sq : top ≫ g = f ≫ bottom) (n : ℕ)
    (hLift : HasLiftingProperty (relativeLatchingMap f simplexOpReedy (op ⦋n⦌))
      (relativeMatchingMap g (op ⦋n⦌)))
    (prev : (k : ℕ) → k < n → PartialSimplicialLift f g top bottom k)
    (hprev : ∀ {k₁ k₂} (h₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < n),
      Functor.whiskerLeft (stageInclLe h₁₂) (prev k₂ hk₂).lift =
        (prev k₁ (lt_of_le_of_lt h₁₂ hk₂)).lift) :
    { p : PartialSimplicialLift f g top bottom n //
      ∀ (k : ℕ) (hk : k < n),
        Functor.whiskerLeft (stageInclLe (Nat.le_of_lt hk)) p.lift = (prev k hk).lift } := by
  let hExt := simplexOpReedy_stageExtension n
  let incl := (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι
  let fE := Functor.whiskerLeft incl f
  let gE := Functor.whiskerLeft incl g
  let topE := Functor.whiskerLeft incl top
  let botE := Functor.whiskerLeft incl bottom
  have sqE : topE ≫ gE = fE ≫ botE := by
    rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, sq]
  let h_lt : earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ incl ⋙ V ⟶
      earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ incl ⋙ X :=
    { app x := (prev x.obj.unop.len x.property).lift.app ⟨x.obj, le_rfl⟩
      naturality {x y} a := by
        let N := max x.obj.unop.len y.obj.unop.len
        have hN : N < n := max_lt x.property y.property
        have h1 := congrArg (fun τ ↦ τ.app ⟨x.obj, le_rfl⟩)
          (hprev (le_max_left x.obj.unop.len y.obj.unop.len) hN)
        have h2 := congrArg (fun τ ↦ τ.app ⟨y.obj, le_rfl⟩)
          (hprev (le_max_right x.obj.unop.len y.obj.unop.len) hN)
        change V.map a.hom ≫ (prev y.obj.unop.len y.property).lift.app ⟨y.obj, le_rfl⟩ =
          (prev x.obj.unop.len x.property).lift.app ⟨x.obj, le_rfl⟩ ≫ X.map a.hom
        rw [← h1, ← h2]
        exact (prev N hN).lift.naturality
          (ObjectProperty.homMk (X := ⟨x.obj, le_max_left _ _⟩)
            (Y := ⟨y.obj, le_max_right _ _⟩) a.hom) }
  have h_top : Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) fE ≫ h_lt =
      Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) topE := by
    ext x
    exact congrArg (fun τ ↦ τ.app ⟨x.obj, le_rfl⟩) (prev x.obj.unop.len x.property).fac_left
  have h_bot : h_lt ≫ Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) gE =
      Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) botE := by
    ext x
    exact congrArg (fun τ ↦ τ.app ⟨x.obj, le_rfl⟩) (prev x.obj.unop.len x.property).fac_right
  have hStageLift : HasLiftingProperty
      (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) fE)
      (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌) gE) := by
    have : HasLiftingProperty
        (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) fE)
        (relativeMatchingMap g (op ⦋n⦌)) :=
      HasLiftingProperty.of_arrow_iso_left (stageRelativeLatchingArrowIso f n).symm _
    exact HasLiftingProperty.of_arrow_iso_right _ (stageRelativeMatchingArrowIso g n)
  let stageSq := simplexOpReedy.stageLiftSquare (P := stageLt n) (j := op ⦋n⦌)
    fE gE topE botE sqE h_lt h_top h_bot
  let d : stageSq.LiftStruct := Classical.choice (hStageLift.sq_hasLift stageSq).exists_lift
  let lE := (simplexOpReedy.stageLiftEquiv (P := stageLt n) (j := op ⦋n⦌) hExt
    fE gE topE botE sqE h_lt h_top h_bot).symm d
  let p : PartialSimplicialLift f g top bottom n :=
    { lift := Functor.whiskerLeft (stageLeToEnlarged n) lE.1
      fac_left := by
        ext x
        exact congrArg (fun τ ↦ τ.app ((stageLeToEnlarged n).obj x)) lE.2.2.1
      fac_right := by
        ext x
        exact congrArg (fun τ ↦ τ.app ((stageLeToEnlarged n).obj x)) lE.2.2.2 }
  refine ⟨p, fun k hk ↦ ?_⟩
  ext x
  have hx := congrArg (fun τ ↦ τ.app ⟨x.obj, lt_of_le_of_lt x.property hk⟩) lE.2.1
  have hpx := congrArg (fun τ ↦ τ.app ⟨x.obj, le_rfl⟩) (hprev x.property hk)
  exact hx.trans hpx.symm

/-- Global lifting in `SimplexCategoryᵒᵖ ⥤ A` whenever all relative latching maps lift against all
relative matching maps at every degree `n : ℕ`. -/
theorem hasLiftingProperty_of_relativeLatching_matching
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    {U V X Y : SimplexCategoryᵒᵖ ⥤ A} (f : U ⟶ V) (g : X ⟶ Y)
    (hLift : ∀ n : ℕ, HasLiftingProperty (relativeLatchingMap f simplexOpReedy (op ⦋n⦌))
      (relativeMatchingMap g (op ⦋n⦌))) :
    HasLiftingProperty f g := by
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  let seq : ∀ n : ℕ, { p : (k : ℕ) → k ≤ n → PartialSimplicialLift f g top bottom k //
      ∀ {k₁ k₂} (h₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n),
        Functor.whiskerLeft (stageInclLe h₁₂) (p k₂ hk₂).lift =
          (p k₁ (le_trans h₁₂ hk₂)).lift } :=
    Nat.rec
      (by
        let base := extendPartialSimplicialLift sq.w 0 (hLift 0)
          (fun k hk ↦ absurd hk (Nat.not_lt_zero _))
          (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
        refine ⟨fun k hk ↦ ?_, fun {k₁ k₂} h₁₂ hk₂ ↦ ?_⟩
        · cases Nat.eq_zero_of_le_zero hk
          exact base.1
        · cases Nat.eq_zero_of_le_zero hk₂
          cases Nat.eq_zero_of_le_zero h₁₂
          rfl)
      (fun n ih ↦ by
        let ext := extendPartialSimplicialLift sq.w (n + 1) (hLift (n + 1))
          (fun k hk ↦ ih.1 k (Nat.lt_succ_iff.1 hk))
          (fun h₁₂ hk₂ ↦ ih.2 h₁₂ (Nat.lt_succ_iff.1 hk₂))
        refine ⟨fun k hk ↦ if h : k ≤ n then ih.1 k h else ?_, ?_⟩
        · have heq : k = n + 1 := le_antisymm hk (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
          subst heq
          exact ext.1
        · intro k₁ k₂ h₁₂ hk₂
          by_cases h₂ : k₂ ≤ n
          · have h₁ : k₁ ≤ n := le_trans h₁₂ h₂
            simp only [dite_eq_left_of_eq_true (eq_true h₂), dite_eq_left_of_eq_true (eq_true h₁)]
            exact ih.2 h₁₂ h₂
          · have heq₂ : k₂ = n + 1 := le_antisymm hk₂ (Nat.succ_le_of_lt (Nat.lt_of_not_ge h₂))
            subst heq₂
            simp only [dite_eq_right_of_eq_false (eq_false (Nat.not_succ_le_self n))]
            by_cases h₁ : k₁ ≤ n
            · simp only [dite_eq_left_of_eq_true (eq_true h₁)]
              exact ext.2 k₁ (Nat.lt_succ_iff.2 h₁)
            · have heq₁ : k₁ = n + 1 := le_antisymm h₁₂ (Nat.succ_le_of_lt (Nat.lt_of_not_ge h₁))
              subst heq₁
              simp only [dite_eq_right_of_eq_false (eq_false (Nat.not_succ_le_self n))]
              rfl)
  have hSeqEq : ∀ {m n : ℕ} (hmn : m ≤ n), (seq n).1 m hmn = (seq m).1 m le_rfl := by
    intro m n hmn
    induction n with
    | zero =>
      cases Nat.eq_zero_of_le_zero hmn
      rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hm : m ≤ n := Nat.lt_succ_iff.1 hlt
        change (if h : m ≤ n then (seq n).1 m h else _) = _
        rw [dite_eq_left_of_eq_true (eq_true hm)]
        exact ih hm
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      Functor.whiskerLeft (stageInclLe hmn) ((seq n).1 n le_rfl).lift =
        ((seq m).1 m le_rfl).lift := fun {m n} hmn ↦ by
    rw [← hSeqEq hmn]
    exact (seq n).2 hmn le_rfl
  let l : V ⟶ X :=
    { app k := ((seq k.unop.len).1 k.unop.len le_rfl).lift.app ⟨k, le_rfl⟩
      naturality {k k'} a := by
        let N := max k.unop.len k'.unop.len
        have hk : k.unop.len ≤ N := le_max_left _ _
        have hk' : k'.unop.len ≤ N := le_max_right _ _
        have h₁ : ((seq k.unop.len).1 k.unop.len le_rfl).lift.app ⟨k, le_rfl⟩ =
            ((seq N).1 N le_rfl).lift.app ⟨k, hk⟩ :=
          (congrArg (fun τ ↦ τ.app ⟨k, le_rfl⟩) (hcompat hk)).symm
        have h₂ : ((seq k'.unop.len).1 k'.unop.len le_rfl).lift.app ⟨k', le_rfl⟩ =
            ((seq N).1 N le_rfl).lift.app ⟨k', hk'⟩ :=
          (congrArg (fun τ ↦ τ.app ⟨k', le_rfl⟩) (hcompat hk')).symm
        rw [h₁, h₂]
        exact ((seq N).1 N le_rfl).lift.naturality
          (ObjectProperty.homMk (X := ⟨k, hk⟩) (Y := ⟨k', hk'⟩) a) }
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · ext k
    exact congrArg (fun τ ↦ τ.app ⟨k, le_rfl⟩) ((seq k.unop.len).1 k.unop.len le_rfl).fac_left
  · ext k
    exact congrArg (fun τ ↦ τ.app ⟨k, le_rfl⟩) ((seq k.unop.len).1 k.unop.len le_rfl).fac_right

/-! ### Global factorization by induction on `n : ℕ` -/

private structure PartialSimplicialFactorization {X Z : SimplexCategoryᵒᵖ ⥤ A}
    (f : X ⟶ Z) (n : ℕ) where
  mid : (stageLe n).FullSubcategory ⥤ A
  f₁ : (stageLe n).ι ⋙ X ⟶ mid
  f₂ : mid ⟶ (stageLe n).ι ⋙ Z
  fac : f₁ ≫ f₂ = Functor.whiskerLeft (stageLe n).ι f

private def stageLtToStageLePrev (m : ℕ) :
    (stageLt (m + 1)).FullSubcategory ⥤ (stageLe m).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ hk ↦ Nat.lt_succ_iff.1 hk

private def stageLePrevToStageLt (m : ℕ) :
    (stageLe m).FullSubcategory ⥤ (stageLt (m + 1)).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ hk ↦ Nat.lt_succ_iff.2 hk

private def stageLatchingRestrictIso [HasColimitsOfSize.{0, 0} A] {n : ℕ}
    {F : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ A}
    {Y₀ : (stageLt n).FullSubcategory ⥤ A}
    (hF : earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ F = Y₀) :
    colimit (simplexOpReedy.latchingDiagram (P := stageLt n) (j := op ⦋n⦌)
        (earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ F)) ≅
      colimit (simplexOpReedy.latchingDiagram (P := stageLt n) (j := op ⦋n⦌) Y₀) where
  hom := simplexOpReedy.latchingColimitMap (eqToHom hF)
  inv := simplexOpReedy.latchingColimitMap (eqToHom hF.symm)
  hom_inv_id := by
    rw [latchingColimitMap_eqToHom_comp, eqToHom_refl, latchingColimitMap_id]
  inv_hom_id := by
    rw [latchingColimitMap_eqToHom_comp, eqToHom_refl, latchingColimitMap_id]

private def stageMatchingRestrictIso [HasLimitsOfSize.{0, 0} A] {n : ℕ}
    {F : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ A}
    {Y₀ : (stageLt n).FullSubcategory ⥤ A}
    (hF : earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ F = Y₀) :
    limit (simplexOpReedy.stageMatchingDiagram (P := stageLt n) (j := op ⦋n⦌)
        (earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ F)) ≅
      limit (simplexOpReedy.stageMatchingDiagram (P := stageLt n) (j := op ⦋n⦌) Y₀) where
  hom := simplexOpReedy.matchingLimitMap (eqToHom hF)
  inv := simplexOpReedy.matchingLimitMap (eqToHom hF.symm)
  hom_inv_id := by
    rw [matchingLimitMap_eqToHom_comp, eqToHom_refl, matchingLimitMap_id]
  inv_hom_id := by
    rw [matchingLimitMap_eqToHom_comp, eqToHom_refl, matchingLimitMap_id]

/-- The stage relative latching map of the first factor of a stage factorization extension is
isomorphic to the left map of the associated factorization data. -/
private def stageRelativeLatchingArrowIsoOfExtension [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} A] {n : ℕ}
    {X Z : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ A} {f : X ⟶ Z}
    {Y₀ : (stageLt n).FullSubcategory ⥤ A}
    {g₁ : earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ X ⟶ Y₀}
    {g₂ : Y₀ ⟶ earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ Z}
    (hfac : g₁ ≫ g₂ = Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) f)
    (E : StageFactorizationExtension (P := stageLt n) (j := op ⦋n⦌) f g₁ g₂) :
    Arrow.mk (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) E.g₁) ≅
      Arrow.mk (simplexOpReedy.stageFactorizationToData (simplexOpReedy_stageExtension n)
        f g₁ g₂ hfac E).leftMap := by
  let c := stageLatchingRestrictIso (n := n) E.mid_restrict
  have hc : simplexOpReedy.latchingColimitMap (P := stageLt n) (j := op ⦋n⦌)
      (Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) E.g₁) ≫ c.hom =
      simplexOpReedy.latchingColimitMap (P := stageLt n) (j := op ⦋n⦌) g₁ := by
    simp only [c, stageLatchingRestrictIso, E.g₁_restrict, latchingColimitMap_comp,
      Category.assoc, latchingColimitMap_eqToHom_comp, eqToHom_refl, latchingColimitMap_id,
      Category.comp_id]
  have hinc := simplexOpReedy.stageIncoming_eqToHom E.mid_restrict
  refine Arrow.isoMk
    (asIso (pushout.map _ _ _ _ (𝟙 _) c.hom (𝟙 _) (by simp)
      (by rw [Category.id_comp]; exact hc)))
    (eqToIso (simplexOpReedy.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm) ?_
  apply pushout.hom_ext
  · simp only [Arrow.mk_hom, asIso_hom, eqToIso.hom, pushout.map, pushout.inl_desc_assoc,
      Category.id_comp, stageFactorizationToData_inl_leftMap, stageRelativeLatchingMap_inl_assoc]
  · simp only [Arrow.mk_hom, asIso_hom, eqToIso.hom, pushout.map, pushout.inr_desc_assoc,
      Category.assoc, stageFactorizationToData_inr_leftMap, stageRelativeLatchingMap_inr_assoc]
    have hinc' : c.inv ≫ simplexOpReedy.stageIncoming E.mid =
        (simplexOpReedy.enlargedStageExtraction Y₀ ⟨E.mid, E.mid_restrict⟩).incoming ≫
          eqToHom (simplexOpReedy.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩) :=
      hinc
    rw [← cancel_epi c.inv, Iso.inv_hom_id_assoc, ← Category.assoc, hinc', Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The stage relative matching map of the second factor of a stage factorization extension is
isomorphic to the right map of the associated factorization data. -/
private def stageRelativeMatchingArrowIsoOfExtension [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} A] {n : ℕ}
    {X Z : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ A} {f : X ⟶ Z}
    {Y₀ : (stageLt n).FullSubcategory ⥤ A}
    {g₁ : earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ X ⟶ Y₀}
    {g₂ : Y₀ ⟶ earlierToEnlargedStage (stageLt n) (op ⦋n⦌) ⋙ Z}
    (hfac : g₁ ≫ g₂ = Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) f)
    (E : StageFactorizationExtension (P := stageLt n) (j := op ⦋n⦌) f g₁ g₂) :
    Arrow.mk (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌) E.g₂) ≅
      Arrow.mk (simplexOpReedy.stageFactorizationToData (simplexOpReedy_stageExtension n)
        f g₁ g₂ hfac E).rightMap := by
  let c := stageMatchingRestrictIso (n := n) E.mid_restrict
  have hc : simplexOpReedy.matchingLimitMap (P := stageLt n) (j := op ⦋n⦌)
      (Functor.whiskerLeft (earlierToEnlargedStage (stageLt n) (op ⦋n⦌)) E.g₂) =
      c.hom ≫ simplexOpReedy.matchingLimitMap (P := stageLt n) (j := op ⦋n⦌) g₂ := by
    simp only [c, stageMatchingRestrictIso, E.g₂_restrict, matchingLimitMap_comp]
  have hout := simplexOpReedy.stageOutgoing_eqToHom E.mid_restrict
  refine Arrow.isoMk
    (eqToIso (simplexOpReedy.enlargedStageExtraction_obj Y₀ ⟨E.mid, E.mid_restrict⟩).symm)
    (asIso (pullback.map _ _ _ _ (𝟙 _) c.hom (𝟙 _) (by simp)
      (by rw [Category.comp_id]; exact hc))) ?_
  apply pullback.hom_ext
  · simp only [Arrow.mk_hom, asIso_hom, eqToIso.hom, pullback.map, pullback.lift_fst,
      Category.assoc, Category.comp_id, stageFactorizationToData_rightMap_fst,
      stageRelativeMatchingMap_fst, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · simp only [Arrow.mk_hom, asIso_hom, eqToIso.hom, pullback.map, pullback.lift_snd,
      Category.assoc, stageFactorizationToData_rightMap_snd, stageRelativeMatchingMap_snd_assoc]
    exact hout.symm

private def factorStageStep [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    (L R : MorphismProperty A) [HasFactorization L R] [L.RespectsIso] [R.RespectsIso]
    {X Z : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Z) (n : ℕ)
    (Y₀ : (stageLt n).FullSubcategory ⥤ A)
    (g₁ : (stageLt n).ι ⋙ X ⟶ Y₀) (g₂ : Y₀ ⟶ (stageLt n).ι ⋙ Z)
    (hfac : g₁ ≫ g₂ = Functor.whiskerLeft (stageLt n).ι f) :
    { E : StageFactorizationExtension (P := stageLt n) (j := op ⦋n⦌)
        (Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f) g₁ g₂ //
      L (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) E.g₁) ∧
      R (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌) E.g₂) } := by
  let fE := Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f
  let m := simplexOpReedy.stageFactorizationMap (P := stageLt n) (j := op ⦋n⦌) fE g₁ g₂ hfac
  let d := factorizationData L R m
  let K : simplexOpReedy.StageFactorizationData (P := stageLt n) (j := op ⦋n⦌)
      fE g₁ g₂ hfac := ⟨d.Z, d.i, d.p, d.fac⟩
  let e := simplexOpReedy.stageFactorizationEquiv (P := stageLt n) (j := op ⦋n⦌)
    (simplexOpReedy_stageExtension n) fE g₁ g₂ hfac
  let E := e.symm K
  have hKeq : simplexOpReedy.stageFactorizationToData (simplexOpReedy_stageExtension n)
      fE g₁ g₂ hfac E = K :=
    e.apply_symm_apply K
  refine ⟨E, ?_, ?_⟩
  · refine (L.arrow_mk_iso_iff (stageRelativeLatchingArrowIsoOfExtension hfac E)).2 ?_
    rw [hKeq]
    exact d.hi
  · refine (R.arrow_mk_iso_iff (stageRelativeMatchingArrowIsoOfExtension hfac E)).2 ?_
    rw [hKeq]
    exact d.hp

private theorem enlargedToStageLe_comp_stageLeToEnlarged (n : ℕ) :
    enlargedToStageLe n ⋙ stageLeToEnlarged n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    simp only [Functor.comp_obj, Functor.id_obj, eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl)

private theorem stageRelativeLatchingMap_of_eq [HasColimitsOfSize.{0, 0} A]
    (L : MorphismProperty A) {n : ℕ}
    {X B₁ B₂ : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ A}
    (e : B₁ = B₂) (u₁ : X ⟶ B₁) (u₂ : X ⟶ B₂) (hu : u₁ = u₂ ≫ eqToHom e.symm)
    (h : L (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) u₂)) :
    L (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) u₁) := by
  subst e
  simp only [eqToHom_refl, Category.comp_id] at hu
  subst hu
  exact h

private theorem stageRelativeMatchingMap_of_eq [HasLimitsOfSize.{0, 0} A]
    (R : MorphismProperty A) {n : ℕ}
    {Z B₁ B₂ : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).FullSubcategory ⥤ A}
    (e : B₁ = B₂) (u₁ : B₁ ⟶ Z) (u₂ : B₂ ⟶ Z) (hu : u₁ = eqToHom e ≫ u₂)
    (h : R (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌) u₂)) :
    R (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌) u₁) := by
  subst e
  simp only [eqToHom_refl, Category.id_comp] at hu
  subst hu
  exact h

private structure BuiltStageFactorization [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    (L R : MorphismProperty A) {X Z : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Z) (n : ℕ) where
  P : PartialSimplicialFactorization f n
  hL : L (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌)
    (Functor.whiskerLeft (enlargedToStageLe n) P.f₁))
  hR : R (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌)
    (Functor.whiskerLeft (enlargedToStageLe n) P.f₂))

private def builtStageFactorizationOfStep [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    {L R : MorphismProperty A} {X Z : SimplexCategoryᵒᵖ ⥤ A} {f : X ⟶ Z} {n : ℕ}
    {Y₀ : (stageLt n).FullSubcategory ⥤ A}
    {g₁ : (stageLt n).ι ⋙ X ⟶ Y₀} {g₂ : Y₀ ⟶ (stageLt n).ι ⋙ Z}
    (s : { E : StageFactorizationExtension (P := stageLt n) (j := op ⦋n⦌)
        (Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f) g₁ g₂ //
      L (simplexOpReedy.stageRelativeLatchingMap (P := stageLt n) (j := op ⦋n⦌) E.g₁) ∧
      R (simplexOpReedy.stageRelativeMatchingMap (P := stageLt n) (j := op ⦋n⦌) E.g₂) }) :
    BuiltStageFactorization L R f n :=
  let P : PartialSimplicialFactorization f n :=
    { mid := stageLeToEnlarged n ⋙ s.1.mid
      f₁ := Functor.whiskerLeft (stageLeToEnlarged n) s.1.g₁
      f₂ := Functor.whiskerLeft (stageLeToEnlarged n) s.1.g₂
      fac := by rw [← Functor.whiskerLeft_comp, s.1.comp_eq]; rfl }
  have hMid : enlargedToStageLe n ⋙ P.mid = s.1.mid := by
    change (enlargedToStageLe n ⋙ stageLeToEnlarged n) ⋙ s.1.mid = s.1.mid
    rw [enlargedToStageLe_comp_stageLeToEnlarged, Functor.id_comp]
  { P := P
    hL := stageRelativeLatchingMap_of_eq L hMid _ s.1.g₁ (by
      ext x
      simp only [eqToHom_refl, Category.comp_id]
      rfl) s.2.1
    hR := stageRelativeMatchingMap_of_eq R hMid _ s.1.g₂ (by
      ext x
      simp only [eqToHom_refl, Category.id_comp]
      rfl) s.2.2 }

private def builtStageFactorizationZero [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    (L R : MorphismProperty A) [HasFactorization L R] [L.RespectsIso] [R.RespectsIso]
    {X Z : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Z) :
    BuiltStageFactorization L R f 0 :=
  let Y₀ : (stageLt 0).FullSubcategory ⥤ A :=
    { obj x := absurd x.property (Nat.not_lt_zero _)
      map {x} := absurd x.property (Nat.not_lt_zero _)
      map_id x := absurd x.property (Nat.not_lt_zero _)
      map_comp {x} _ _ := absurd x.property (Nat.not_lt_zero _) }
  let g₁ : (stageLt 0).ι ⋙ X ⟶ Y₀ :=
    { app x := absurd x.property (Nat.not_lt_zero _)
      naturality x := absurd x.property (Nat.not_lt_zero _) }
  let g₂ : Y₀ ⟶ (stageLt 0).ι ⋙ Z :=
    { app x := absurd x.property (Nat.not_lt_zero _)
      naturality x := absurd x.property (Nat.not_lt_zero _) }
  have hfac : g₁ ≫ g₂ = Functor.whiskerLeft (stageLt 0).ι f := by
    ext x; exact absurd x.property (Nat.not_lt_zero _)
  builtStageFactorizationOfStep (factorStageStep L R f 0 Y₀ g₁ g₂ hfac)

private structure BuiltStageStep [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    {L R : MorphismProperty A} {X Z : SimplexCategoryᵒᵖ ⥤ A} {f : X ⟶ Z} {n : ℕ}
    (prev : BuiltStageFactorization L R f n) where
  next : BuiltStageFactorization L R f (n + 1)
  mid_restrict : stageInclLe (Nat.le_succ n) ⋙ next.P.mid = prev.P.mid
  f₁_restrict : Functor.whiskerLeft (stageInclLe (Nat.le_succ n)) next.P.f₁ =
    prev.P.f₁ ≫ eqToHom mid_restrict.symm
  f₂_restrict : Functor.whiskerLeft (stageInclLe (Nat.le_succ n)) next.P.f₂ =
    eqToHom mid_restrict ≫ prev.P.f₂

private def builtStageFactorizationStep [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    (L R : MorphismProperty A) [HasFactorization L R] [L.RespectsIso] [R.RespectsIso]
    {X Z : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Z) {n : ℕ}
    (prev : BuiltStageFactorization L R f n) :
    BuiltStageStep prev :=
  let Y₀ : (stageLt (n + 1)).FullSubcategory ⥤ A := stageLtToStageLePrev n ⋙ prev.P.mid
  let g₁ : (stageLt (n + 1)).ι ⋙ X ⟶ Y₀ := Functor.whiskerLeft (stageLtToStageLePrev n) prev.P.f₁
  let g₂ : Y₀ ⟶ (stageLt (n + 1)).ι ⋙ Z := Functor.whiskerLeft (stageLtToStageLePrev n) prev.P.f₂
  have hfac : g₁ ≫ g₂ = Functor.whiskerLeft (stageLt (n + 1)).ι f := by
    rw [← Functor.whiskerLeft_comp, prev.P.fac]; rfl
  let s := factorStageStep L R f (n + 1) Y₀ g₁ g₂ hfac
  let next := builtStageFactorizationOfStep s
  have hmid : stageInclLe (Nat.le_succ n) ⋙ next.P.mid = prev.P.mid := by
    have hcomp : stageInclLe (Nat.le_succ n) ⋙ stageLeToEnlarged (n + 1) =
        stageLePrevToStageLt n ⋙ earlierToEnlargedStage (stageLt (n + 1)) (op ⦋n + 1⦌) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
    have hprevId : stageLePrevToStageLt n ⋙ stageLtToStageLePrev n = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
    change (stageInclLe (Nat.le_succ n) ⋙ stageLeToEnlarged (n + 1)) ⋙ s.1.mid = prev.P.mid
    rw [hcomp, Functor.assoc, s.1.mid_restrict]
    change (stageLePrevToStageLt n ⋙ stageLtToStageLePrev n) ⋙ prev.P.mid = prev.P.mid
    rw [hprevId, Functor.id_comp]
  { next := next
    mid_restrict := hmid
    f₁_restrict := by
      ext x
      have hx := congrArg (fun τ ↦ τ.app ((stageLePrevToStageLt n).obj x)) s.1.g₁_restrict
      simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at hx ⊢
      exact hx
    f₂_restrict := by
      ext x
      have hx := congrArg (fun τ ↦ τ.app ((stageLePrevToStageLt n).obj x)) s.1.g₂_restrict
      simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at hx ⊢
      exact hx }

private def buildPartialSimplicialFactorization [HasColimitsOfSize.{0, 0} A]
    [HasLimitsOfSize.{0, 0} A]
    (L R : MorphismProperty A) [HasFactorization L R] [L.RespectsIso] [R.RespectsIso]
    {X Z : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Z) (n : ℕ) :
    BuiltStageFactorization L R f n :=
  match n with
  | 0 => builtStageFactorizationZero L R f
  | n + 1 => (builtStageFactorizationStep L R f (buildPartialSimplicialFactorization L R f n)).next

private theorem extendPartialSimplicialFactorization_exists
    [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]
    (L R : MorphismProperty A) [HasFactorization L R]
    [L.RespectsIso] [R.RespectsIso]
    {X Z : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Z) :
    ∃ (Y : SimplexCategoryᵒᵖ ⥤ A) (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z),
      f₁ ≫ f₂ = f ∧
      (∀ n : ℕ, L (relativeLatchingMap f₁ simplexOpReedy (op ⦋n⦌))) ∧
      (∀ n : ℕ, R (relativeMatchingMap f₂ (op ⦋n⦌))) := by
  let build := buildPartialSimplicialFactorization L R f
  have hMidStep (n : ℕ) :
      stageInclLe (Nat.le_succ n) ⋙ (build (n + 1)).P.mid = (build n).P.mid :=
    (builtStageFactorizationStep L R f (build n)).mid_restrict
  have hMidLe : ∀ {m n : ℕ} (hmn : m ≤ n),
      stageInclLe hmn ⋙ (build n).P.mid = (build m).P.mid := by
    intro m n hmn
    induction n with
    | zero =>
      cases Nat.eq_zero_of_le_zero hmn
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
    | succ n ih =>
      rcases Nat.of_le_succ hmn with hle | rfl
      · have hcomp : stageInclLe hmn = stageInclLe hle ⋙ stageInclLe (Nat.le_succ n) :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
        rw [hcomp, Functor.assoc, hMidStep n]
        exact ih hle
      · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
  have hF1Step (n : ℕ) :
      Functor.whiskerLeft (stageInclLe (Nat.le_succ n)) (build (n + 1)).P.f₁ =
        (build n).P.f₁ ≫ eqToHom (hMidStep n).symm :=
    (builtStageFactorizationStep L R f (build n)).f₁_restrict
  have hF2Step (n : ℕ) :
      Functor.whiskerLeft (stageInclLe (Nat.le_succ n)) (build (n + 1)).P.f₂ =
        eqToHom (hMidStep n) ≫ (build n).P.f₂ :=
    (builtStageFactorizationStep L R f (build n)).f₂_restrict
  have hF1Le : ∀ {m n : ℕ} (hmn : m ≤ n),
      Functor.whiskerLeft (stageInclLe hmn) (build n).P.f₁ =
        (build m).P.f₁ ≫ eqToHom (hMidLe hmn).symm := by
    intro m n hmn
    induction n with
    | zero =>
      cases Nat.eq_zero_of_le_zero hmn
      ext x
      simp only [Functor.whiskerLeft_app, eqToHom_refl, Category.comp_id]
      rfl
    | succ n ih =>
      rcases Nat.of_le_succ hmn with hle | rfl
      · have h' : Functor.whiskerLeft (stageInclLe hmn) (build (n + 1)).P.f₁ =
            Functor.whiskerLeft (stageInclLe hle) (build n).P.f₁ ≫
              Functor.whiskerLeft (stageInclLe hle) (eqToHom (hMidStep n).symm) := by
          ext x
          exact congrArg (fun τ ↦ τ.app ((stageInclLe hle).obj x)) (hF1Step n)
        rw [h', ih hle, Category.assoc]
        ext x
        simp
      · ext x
        simp only [Functor.whiskerLeft_app, eqToHom_refl, Category.comp_id]
        rfl
  have hF2Le : ∀ {m n : ℕ} (hmn : m ≤ n),
      Functor.whiskerLeft (stageInclLe hmn) (build n).P.f₂ =
        eqToHom (hMidLe hmn) ≫ (build m).P.f₂ := by
    intro m n hmn
    induction n with
    | zero =>
      cases Nat.eq_zero_of_le_zero hmn
      ext x
      simp only [Functor.whiskerLeft_app, eqToHom_refl, Category.id_comp]
      rfl
    | succ n ih =>
      rcases Nat.of_le_succ hmn with hle | rfl
      · have h' : Functor.whiskerLeft (stageInclLe hmn) (build (n + 1)).P.f₂ =
            Functor.whiskerLeft (stageInclLe hle) (eqToHom (hMidStep n)) ≫
              Functor.whiskerLeft (stageInclLe hle) (build n).P.f₂ := by
          ext x
          exact congrArg (fun τ ↦ τ.app ((stageInclLe hle).obj x)) (hF2Step n)
        rw [h', ih hle, ← Category.assoc]
        ext x
        simp
      · ext x
        simp only [Functor.whiskerLeft_app, eqToHom_refl, Category.id_comp]
        rfl
  have hObjEq {m n : ℕ} (hmn : m ≤ n) (x : (stageLe m).FullSubcategory) :
      (build n).P.mid.obj ⟨x.obj, le_trans x.property hmn⟩ = (build m).P.mid.obj x :=
    congrArg (fun F ↦ F.obj x) (hMidLe hmn)
  have hMapEq {m n : ℕ} (hmn : m ≤ n) {x y : (stageLe m).FullSubcategory} (a : x ⟶ y) :
      (build n).P.mid.map (ObjectProperty.homMk
          (X := (⟨x.obj, le_trans x.property hmn⟩ : (stageLe n).FullSubcategory))
          (Y := (⟨y.obj, le_trans y.property hmn⟩ : (stageLe n).FullSubcategory)) a.hom) =
        eqToHom (hObjEq hmn x) ≫ (build m).P.mid.map a ≫ eqToHom (hObjEq hmn y).symm := by
    have h := Functor.congr_hom (hMidLe hmn) a
    simpa [stageInclLe, hObjEq] using h
  let Y : SimplexCategoryᵒᵖ ⥤ A :=
    { obj k := (build k.unop.len).P.mid.obj ⟨k, le_rfl⟩
      map {k k'} a :=
        let N := max k.unop.len k'.unop.len
        eqToHom (hObjEq (le_max_left k.unop.len k'.unop.len) ⟨k, le_rfl⟩).symm ≫
          (build N).P.mid.map (ObjectProperty.homMk
            (X := (⟨k, le_max_left _ _⟩ : (stageLe N).FullSubcategory))
            (Y := (⟨k', le_max_right _ _⟩ : (stageLe N).FullSubcategory)) a) ≫
          eqToHom (hObjEq (le_max_right k.unop.len k'.unop.len) ⟨k', le_rfl⟩)
      map_id k := by
        dsimp only
        have hId : ObjectProperty.homMk
            (X := (⟨k, le_max_left k.unop.len k.unop.len⟩ : (stageLe _).FullSubcategory))
            (Y := (⟨k, le_max_right k.unop.len k.unop.len⟩ : (stageLe _).FullSubcategory))
            (𝟙 k) = 𝟙 _ := rfl
        rw [hId, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      map_comp {k₁ k₂ k₃} a b := by
        let N₁ := max k₁.unop.len k₂.unop.len
        let N₂ := max k₂.unop.len k₃.unop.len
        let N₃ := max k₁.unop.len k₃.unop.len
        let M := max (max N₁ N₂) N₃
        have h1M : N₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2M : N₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        have h3M : N₃ ≤ M := le_max_right _ _
        let p₁₁ : (stageLe N₁).FullSubcategory := ⟨k₁, le_max_left _ _⟩
        let p₁₂ : (stageLe N₁).FullSubcategory := ⟨k₂, le_max_right _ _⟩
        let p₂₂ : (stageLe N₂).FullSubcategory := ⟨k₂, le_max_left _ _⟩
        let p₂₃ : (stageLe N₂).FullSubcategory := ⟨k₃, le_max_right _ _⟩
        let p₃₁ : (stageLe N₃).FullSubcategory := ⟨k₁, le_max_left _ _⟩
        let p₃₃ : (stageLe N₃).FullSubcategory := ⟨k₃, le_max_right _ _⟩
        let q₁ : (stageLe M).FullSubcategory := ⟨k₁, le_trans (le_max_left _ _) h1M⟩
        let q₂ : (stageLe M).FullSubcategory := ⟨k₂, le_trans (le_max_right _ _) h1M⟩
        let q₃ : (stageLe M).FullSubcategory := ⟨k₃, le_trans (le_max_right _ _) h2M⟩
        have hm1 := hMapEq h1M (x := p₁₁) (y := p₁₂) (ObjectProperty.homMk a)
        have hm2 := hMapEq h2M (x := p₂₂) (y := p₂₃) (ObjectProperty.homMk b)
        have hm3 := hMapEq h3M (x := p₃₁) (y := p₃₃) (ObjectProperty.homMk (a ≫ b))
        have hcomp :
            (build M).P.mid.map (ObjectProperty.homMk (X := q₁) (Y := q₂) a) ≫
            (build M).P.mid.map (ObjectProperty.homMk (X := q₂) (Y := q₃) b) =
            (build M).P.mid.map (ObjectProperty.homMk (X := q₁) (Y := q₃) (a ≫ b)) := by
          rw [← CategoryTheory.Functor.map_comp]
          rfl
        have e1 : (build N₁).P.mid.map (ObjectProperty.homMk (X := p₁₁) (Y := p₁₂) a) =
            eqToHom (hObjEq h1M p₁₁).symm ≫
              (build M).P.mid.map (ObjectProperty.homMk (X := q₁) (Y := q₂) a) ≫
              eqToHom (hObjEq h1M p₁₂) := by
          erw [hm1]; simp
        have e2 : (build N₂).P.mid.map (ObjectProperty.homMk (X := p₂₂) (Y := p₂₃) b) =
            eqToHom (hObjEq h2M p₂₂).symm ≫
              (build M).P.mid.map (ObjectProperty.homMk (X := q₂) (Y := q₃) b) ≫
              eqToHom (hObjEq h2M p₂₃) := by
          erw [hm2]; simp
        have e3 : (build N₃).P.mid.map (ObjectProperty.homMk (X := p₃₁) (Y := p₃₃) (a ≫ b)) =
            eqToHom (hObjEq h3M p₃₁).symm ≫
              (build M).P.mid.map (ObjectProperty.homMk (X := q₁) (Y := q₃) (a ≫ b)) ≫
              eqToHom (hObjEq h3M p₃₃) := by
          erw [hm3]; simp
        dsimp only
        rw [e1, e2, e3, ← hcomp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp] }
  have hYrestrict (n : ℕ) : (stageLe n).ι ⋙ Y = (build n).P.mid := by
    refine CategoryTheory.Functor.ext (fun x ↦ (hObjEq x.property ⟨x.obj, le_rfl⟩).symm)
      fun {x y} a ↦ ?_
    let N := max x.obj.unop.len y.obj.unop.len
    have hNn : N ≤ n := max_le x.property y.property
    let px : (stageLe N).FullSubcategory := ⟨x.obj, le_max_left _ _⟩
    let py : (stageLe N).FullSubcategory := ⟨y.obj, le_max_right _ _⟩
    have hm : (build n).P.mid.map a =
        eqToHom (hObjEq hNn px) ≫
          (build N).P.mid.map (ObjectProperty.homMk (X := px) (Y := py) a.hom) ≫
          eqToHom (hObjEq hNn py).symm :=
      hMapEq hNn (x := px) (y := py) (ObjectProperty.homMk a.hom)
    change eqToHom _ ≫ (build N).P.mid.map (ObjectProperty.homMk (X := px) (Y := py) a.hom) ≫
      eqToHom _ = _
    have eN : (build N).P.mid.map (ObjectProperty.homMk (X := px) (Y := py) a.hom) =
        eqToHom (hObjEq hNn px).symm ≫
          (build n).P.mid.map a ≫
          eqToHom (hObjEq hNn py) := by
      rw [hm]; simp
    rw [eN]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  let f₁ : X ⟶ Y :=
    { app k := (build k.unop.len).P.f₁.app ⟨k, le_rfl⟩
      naturality {k k'} a := by
        let N := max k.unop.len k'.unop.len
        have h1 := congrArg (fun τ ↦ τ.app ⟨k, le_rfl⟩) (hF1Le (le_max_left k.unop.len k'.unop.len))
        have h2 := congrArg (fun τ ↦ τ.app ⟨k', le_rfl⟩) (hF1Le (le_max_right k.unop.len k'.unop.len))
        simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h1 h2
        have hnat := (build N).P.f₁.naturality
          (ObjectProperty.homMk (X := (⟨k, le_max_left _ _⟩ : (stageLe N).FullSubcategory))
            (Y := (⟨k', le_max_right _ _⟩ : (stageLe N).FullSubcategory)) a)
        dsimp only [Y]
        change X.map a ≫ (build k'.unop.len).P.f₁.app ⟨k', le_rfl⟩ =
          (build k.unop.len).P.f₁.app ⟨k, le_rfl⟩ ≫ eqToHom _ ≫ (build N).P.mid.map _ ≫ eqToHom _
        have h1' : (build k.unop.len).P.f₁.app ⟨k, le_rfl⟩ ≫
            eqToHom (hObjEq (le_max_left k.unop.len k'.unop.len) ⟨k, le_rfl⟩).symm =
            (build N).P.f₁.app ⟨k, le_max_left _ _⟩ := h1.symm
        have h2' : (build N).P.f₁.app ⟨k', le_max_right _ _⟩ ≫
            eqToHom (hObjEq (le_max_right k.unop.len k'.unop.len) ⟨k', le_rfl⟩) =
            (build k'.unop.len).P.f₁.app ⟨k', le_rfl⟩ := by
          erw [h2]; simp
        rw [← Category.assoc ((build k.unop.len).P.f₁.app _), h1', ← Category.assoc, ← hnat,
          Category.assoc, h2']
        rfl }
  let f₂ : Y ⟶ Z :=
    { app k := (build k.unop.len).P.f₂.app ⟨k, le_rfl⟩
      naturality {k k'} a := by
        let N := max k.unop.len k'.unop.len
        have h1 := congrArg (fun τ ↦ τ.app ⟨k, le_rfl⟩) (hF2Le (le_max_left k.unop.len k'.unop.len))
        have h2 := congrArg (fun τ ↦ τ.app ⟨k', le_rfl⟩) (hF2Le (le_max_right k.unop.len k'.unop.len))
        simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h1 h2
        have hnat := (build N).P.f₂.naturality
          (ObjectProperty.homMk (X := (⟨k, le_max_left _ _⟩ : (stageLe N).FullSubcategory))
            (Y := (⟨k', le_max_right _ _⟩ : (stageLe N).FullSubcategory)) a)
        dsimp only [Y]
        change (eqToHom _ ≫ (build N).P.mid.map _ ≫ eqToHom _) ≫
            (build k'.unop.len).P.f₂.app ⟨k', le_rfl⟩ =
          (build k.unop.len).P.f₂.app ⟨k, le_rfl⟩ ≫ Z.map a
        have h2' : eqToHom (hObjEq (le_max_right k.unop.len k'.unop.len) ⟨k', le_rfl⟩) ≫
            (build k'.unop.len).P.f₂.app ⟨k', le_rfl⟩ =
            (build N).P.f₂.app ⟨k', le_max_right _ _⟩ := h2.symm
        have h1' : eqToHom (hObjEq (le_max_left k.unop.len k'.unop.len) ⟨k, le_rfl⟩).symm ≫
            (build N).P.f₂.app ⟨k, le_max_left _ _⟩ =
            (build k.unop.len).P.f₂.app ⟨k, le_rfl⟩ := by
          erw [h1]; simp
        rw [Category.assoc, Category.assoc, h2', hnat, ← Category.assoc, h1']
        rfl }
  have hcomp : f₁ ≫ f₂ = f := by
    ext k
    exact congrArg (fun τ ↦ τ.app ⟨k, le_rfl⟩) (build k.unop.len).P.fac
  have hF1restrict (n : ℕ) :
      Functor.whiskerLeft (stageLe n).ι f₁ = (build n).P.f₁ ≫ eqToHom (hYrestrict n).symm := by
    ext x
    have h := congrArg (fun τ ↦ τ.app ⟨x.obj, le_rfl⟩) (hF1Le x.property)
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h ⊢
    have h' : (build x.obj.unop.len).P.f₁.app ⟨x.obj, le_rfl⟩ ≫
        eqToHom (hObjEq x.property ⟨x.obj, le_rfl⟩).symm = (build n).P.f₁.app x := h.symm
    change (build x.obj.unop.len).P.f₁.app ⟨x.obj, le_rfl⟩ = _
    rw [← h', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hF2restrict (n : ℕ) :
      Functor.whiskerLeft (stageLe n).ι f₂ = eqToHom (hYrestrict n) ≫ (build n).P.f₂ := by
    ext x
    have h := congrArg (fun τ ↦ τ.app ⟨x.obj, le_rfl⟩) (hF2Le x.property)
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at h ⊢
    have h' : eqToHom (hObjEq x.property ⟨x.obj, le_rfl⟩) ≫
        (build x.obj.unop.len).P.f₂.app ⟨x.obj, le_rfl⟩ = (build n).P.f₂.app x := h.symm
    change (build x.obj.unop.len).P.f₂.app ⟨x.obj, le_rfl⟩ = _
    rw [← h', ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine ⟨Y, f₁, f₂, hcomp, fun n ↦ ?_, fun n ↦ ?_⟩
  · apply (L.arrow_mk_iso_iff (stageRelativeLatchingArrowIso f₁ n)).1
    have hEqF : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι ⋙ Y =
        enlargedToStageLe n ⋙ (build n).P.mid := by
      rw [← hYrestrict n]
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
    have h1 : Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f₁ =
        Functor.whiskerLeft (enlargedToStageLe n) (build n).P.f₁ ≫ eqToHom hEqF.symm := by
      ext x
      have hx := congrArg (fun τ ↦ τ.app ((enlargedToStageLe n).obj x)) (hF1restrict n)
      simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at hx ⊢
      exact hx
    exact stageRelativeLatchingMap_of_eq L hEqF _ _ h1 (build n).hL
  · apply (R.arrow_mk_iso_iff (stageRelativeMatchingArrowIso f₂ n)).2
    have hEqF : (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι ⋙ Y =
        enlargedToStageLe n ⋙ (build n).P.mid := by
      rw [← hYrestrict n]
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
    have h2 : Functor.whiskerLeft (enlargedStageProperty (stageLt n) (op ⦋n⦌)).ι f₂ =
        eqToHom hEqF ≫ Functor.whiskerLeft (enlargedToStageLe n) (build n).P.f₂ := by
      ext x
      have hx := congrArg (fun τ ↦ τ.app ((enlargedToStageLe n).obj x)) (hF2restrict n)
      simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app] at hx ⊢
      exact hx
    exact stageRelativeMatchingMap_of_eq R hEqF _ _ h2 (build n).hR

end StageFiltration

/-! ### Equivalence of Reedy trivial classes and construction of `simplicialReedyModelCategory` -/

section ReedyModel

variable [ModelCategory A] [HasColimitsOfSize.{0, 0} A] [HasLimitsOfSize.{0, 0} A]

private theorem isRightSieve_latchingObjects_op (j : SimplexCategoryᵒᵖ) :
    IsRightSieve (simplexOpReedy.latchingObjects j) := by
  intro a b g hb heq
  have hstep1 : reedyStep simplexOpReedy.left simplexOpReedy.right a.left.obj b.left.obj := by
    by_cases hab : a.left.obj = b.left.obj
    · exact False.elim (hb (hab.symm.trans heq))
    · exact reedyStep_iff.2 ⟨hab, Or.inl ⟨g.left.hom, g.left.property⟩⟩
  have hstep2 : reedyStep simplexOpReedy.left simplexOpReedy.right b.left.obj j :=
    reedyStep_iff.2 ⟨hb, Or.inl ⟨b.hom.hom, b.hom.property⟩⟩
  have h1 := SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 hstep1)
  have h2 := SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 hstep2)
  rw [heq] at h1
  exact lt_asymm h1 h2

omit [HasLimitsOfSize.{0, 0} A] in
private theorem trivialCofibration_latchingColimitMap {X Y : SimplexCategoryᵒᵖ ⥤ A} (f : X ⟶ Y)
    {n : ℕ} (hf : ∀ k < n, trivialCofibrations A (relativeLatchingMap f simplexOpReedy (op ⦋k⦌))) :
    trivialCofibrations A
      (rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌))) := by
  let I₀ : ObjectProperty (simplexOpReedy.RightSlice (op ⦋n⦌)) := ⊥
  have hI₀ : ∀ a, I₀ a → simplexOpReedy.latchingObjects (op ⦋n⦌) a := fun _ h ↦ h.elim
  have : IsEmpty I₀.FullSubcategory := ⟨fun a ↦ a.property⟩
  have hInit (D : SimplexCategoryᵒᵖ ⥤ A) : IsInitial (colimit (rightSieveDiagram D I₀)) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  have : IsIso (rightSieveColimitMap f I₀) := by
    rw [(hInit X).hom_ext (rightSieveColimitMap f I₀) ((hInit X).uniqueUpToIso (hInit Y)).hom]
    infer_instance
  have h := trivialCofibration_rightSieveComparison (fun _ _ _ hb ↦ hb.elim)
    (isRightSieve_latchingObjects_op (op ⦋n⦌)) hI₀ simplexOpReedy_right_endo f fun a ha ↦ by
      have hlt : a.left.obj.unop.len < n :=
        SimplexCategory.reedyStructure.deg_lt_of_reedyStep
          (reedyStep_op_iff.1 (reedyStep_iff.2 ⟨ha, Or.inl ⟨a.hom.hom, a.hom.property⟩⟩))
      exact hf a.left.obj.unop.len hlt
  have hfac : pushout.inl (rightSieveInclusionMap X hI₀) (rightSieveColimitMap f I₀) ≫
      rightSieveComparison f hI₀ = rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌)) :=
    pushout.inl_desc _ _ _
  rw [← hfac]
  exact (trivialCofibrations A).comp_mem _ _
    (isomorphisms_le_of_containsIdentities _ _ inferInstance) h

omit [HasLimitsOfSize.{0, 0} A] in
/-- A map of simplicial objects is a Reedy trivial cofibration (all relative latching maps are
trivial cofibrations) iff it is both a Reedy cofibration and a pointwise weak equivalence. -/
theorem reedyTrivialCofibrations_eq_inf :
    reedyTrivialCofibrations (A := A) =
      reedyCofibrations (A := A) ⊓ diagramWeakEquivalences SimplexCategoryᵒᵖ A := by
  ext X Y f
  constructor
  · intro hf
    refine ⟨fun j ↦ (hf j).1, fun j ↦ ?_⟩
    rcases j with ⟨⟨n⟩⟩
    have hL := trivialCofibration_latchingColimitMap (n := n) f fun k _ ↦ hf (op ⦋k⦌)
    have hInl : trivialCofibrations A
        (pushout.inl (latchingMap X simplexOpReedy (op ⦋n⦌))
          (rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌)))) :=
      (trivialCofibrations A).of_isPushout (IsPushout.of_hasPushout _ _) hL
    have hfac : pushout.inl (latchingMap X simplexOpReedy (op ⦋n⦌))
        (rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌))) ≫
        relativeLatchingMap f simplexOpReedy (op ⦋n⦌) = f.app (op ⦋n⦌) :=
      pushout.inl_desc _ _ _
    rw [← hfac]
    exact (weakEquivalences A).comp_mem _ _ hInl.2 (hf (op ⦋n⦌)).2
  · rintro ⟨hc, hw⟩ ⟨⟨n⟩⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hL := trivialCofibration_latchingColimitMap (n := n) f ih
      have hInl : trivialCofibrations A
          (pushout.inl (latchingMap X simplexOpReedy (op ⦋n⦌))
            (rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌)))) :=
        (trivialCofibrations A).of_isPushout (IsPushout.of_hasPushout _ _) hL
      have hfac : pushout.inl (latchingMap X simplexOpReedy (op ⦋n⦌))
          (rightSieveColimitMap f (simplexOpReedy.latchingObjects (op ⦋n⦌))) ≫
          relativeLatchingMap f simplexOpReedy (op ⦋n⦌) = f.app (op ⦋n⦌) :=
        pushout.inl_desc _ _ _
      exact ⟨hc (op ⦋n⦌), (weakEquivalences A).of_precomp _ _ hInl.2 (hfac.symm ▸ hw (op ⦋n⦌))⟩

/-- Opposite of `relativeMatchingMap` at `j` is isomorphic to `relativeLatchingMap (NatTrans.op g)`
at `j.unop` in `Aᵒᵖ`. -/
private def relativeMatchingMap_op_arrowIso {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y)
    (j : SimplexCategoryᵒᵖ) :
    let : HasColimitsOfSize.{0, 0} Aᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} A)
    Arrow.mk (relativeMatchingMap g j).op ≅
      Arrow.mk (relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op j)) := by
  let : HasColimitsOfSize.{0, 0} Aᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} A)
  let eX := simplexOpReedy.matchingIsoOppositeLatching X j
  let eY := simplexOpReedy.matchingIsoOppositeLatching Y j
  have hNat : matchingLimitMap g j ≫ eY.hom =
      eX.hom ≫ (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op j))).unop := by
    apply (cancel_mono eY.inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply limit.hom_ext
    intro a
    rw [Category.assoc, matchingIsoOppositeLatching_inv_π, matchingLimitMap_π]
    have h : (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op j))).unop ≫
        (colimit.ι (rightSieveDiagram Y.op (simplexOpReedy.op.latchingObjects (op j)))
          (simplexOpReedy.matchingIndexOp j a)).unop =
        (colimit.ι (rightSieveDiagram X.op (simplexOpReedy.op.latchingObjects (op j)))
          (simplexOpReedy.matchingIndexOp j a)).unop ≫ g.app a.obj.right :=
      congrArg Quiver.Hom.unop
        (rightSieveColimitMap_ι (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op j))
          (simplexOpReedy.matchingIndexOp j a))
    have hX' : eX.hom ≫
        (colimit.ι (rightSieveDiagram X.op (simplexOpReedy.op.latchingObjects (op j)))
          (simplexOpReedy.matchingIndexOp j a)).unop =
        limit.π (simplexOpReedy.matchingDiagram X j) a := by
      apply (cancel_epi eX.inv).1
      rw [Iso.inv_hom_id_assoc]
      exact (simplexOpReedy.matchingIsoOppositeLatching_inv_π X j a).symm
    rw [Category.assoc]
    erw [h]
    rw [← Category.assoc, hX']
  have hMapX : simplexOpReedy.matchingMap X j ≫ eX.hom =
      (latchingMap X.op simplexOpReedy.op (op j)).unop :=
    simplexOpReedy.matchingMap_comp_matchingIsoOppositeLatching X j
  have hMapY : simplexOpReedy.matchingMap Y j ≫ eY.hom =
      (latchingMap Y.op simplexOpReedy.op (op j)).unop :=
    simplexOpReedy.matchingMap_comp_matchingIsoOppositeLatching Y j
  let pbIso : op (pullback (simplexOpReedy.matchingMap Y j) (matchingLimitMap g j)) ≅
      pushout (latchingMap Y.op simplexOpReedy.op (op j))
        (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op j))) := by
    let sq : IsPushout
        (simplexOpReedy.matchingMap Y j).op (matchingLimitMap g j).op
        (pullback.fst (simplexOpReedy.matchingMap Y j) (matchingLimitMap g j)).op
        (pullback.snd (simplexOpReedy.matchingMap Y j) (matchingLimitMap g j)).op :=
      (IsPullback.of_hasPullback (simplexOpReedy.matchingMap Y j) (matchingLimitMap g j)).op.flip
    let c : PushoutCocone (latchingMap Y.op simplexOpReedy.op (op j))
        (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op j))) :=
      PushoutCocone.mk (pullback.fst _ _).op (eX.hom.op ≫ (pullback.snd _ _).op) (by
        apply Quiver.Hom.unop_inj
        simp only [unop_comp, Quiver.Hom.unop_op, ← hMapY, Category.assoc]
        rw [← hNat]
        exact pullback.condition_assoc _)
    have hc : IsColimit c := by
      refine PushoutCocone.IsColimit.mk _
        (fun s ↦ sq.desc s.inl (eX.inv.op ≫ s.inr) (by
          apply Quiver.Hom.unop_inj
          simp only [unop_comp, Quiver.Hom.unop_op]
          apply (cancel_mono eY.hom).1
          rw [Category.assoc, hMapY, Category.assoc, Category.assoc, hNat,
            ← Category.assoc eX.inv, Iso.inv_hom_id, Category.id_comp]
          exact congrArg Quiver.Hom.unop s.condition))
        (fun s ↦ sq.inl_desc _ _ _)
        (fun s ↦ by
          rw [Category.assoc, sq.inr_desc, ← Category.assoc, ← op_comp, Iso.inv_hom_id,
            op_id, Category.id_comp])
        (fun s m h₁ h₂ ↦ sq.hom_ext (h₁.trans (sq.inl_desc _ _ _).symm) (by
          rw [sq.inr_desc]
          apply (cancel_epi eX.hom.op).1
          rw [← Category.assoc eX.hom.op eX.inv.op, ← op_comp, Iso.inv_hom_id, op_id,
            Category.id_comp, ← Category.assoc]
          exact h₂))
    exact (colimit.isoColimitCocone ⟨c, hc⟩).symm
  refine Arrow.isoMk pbIso (Iso.refl _) ?_
  dsimp only [Arrow.mk_hom, Iso.refl_hom]
  rw [Category.comp_id, ← Iso.eq_inv_comp]
  apply pushout.hom_ext
  · rw [relativeLatchingMap, pushout.inl_desc]
    have h1 : pushout.inl _ _ ≫ pbIso.inv = (pullback.fst _ _).op := by
      simp [pbIso]
    rw [← Category.assoc, h1, ← op_comp, relativeMatchingMap_fst]
    rfl
  · rw [relativeLatchingMap, pushout.inr_desc]
    have h2 : pushout.inr _ _ ≫ pbIso.inv = eX.hom.op ≫ (pullback.snd _ _).op := by
      simp [pbIso]
    rw [← Category.assoc, h2, Category.assoc, ← op_comp, relativeMatchingMap_snd,
      ← op_comp, hMapX]
    rfl

omit [HasColimitsOfSize.{0, 0} A] in
/-- A map of simplicial objects is a Reedy trivial fibration (all relative matching maps are
trivial fibrations) iff it is both a Reedy fibration and a pointwise weak equivalence. -/
theorem reedyTrivialFibrations_eq_inf :
    reedyTrivialFibrations (A := A) =
      reedyFibrations (A := A) ⊓ diagramWeakEquivalences SimplexCategoryᵒᵖ A := by
  let : HasColimitsOfSize.{0, 0} Aᵒᵖ :=
    hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} A)
  have hCofOp {U V : A} (u : U ⟶ V) : cofibrations Aᵒᵖ u.op ↔ fibrations A u :=
    (cofibration_iff u.op).symm.trans ((cofibration_op_iff u).trans (fibration_iff u))
  have hWeqOp {U V : A} (u : U ⟶ V) : weakEquivalences Aᵒᵖ u.op ↔ weakEquivalences A u :=
    (weakEquivalence_iff u.op).symm.trans ((weakEquivalences_op_iff u).trans (weakEquivalence_iff u))
  have hright_endo (x : SimplexCategoryᵒᵖᵒᵖ) (e : x ⟶ x) (he : simplexOpReedy.op.right e) :
      e = 𝟙 x :=
    Quiver.Hom.unop_inj (simplexOpReedy_left_endo x.unop e.unop he)
  have hSieve (n : ℕ) : IsRightSieve (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌))) := by
    intro a b g hb heq
    have hstep1 : reedyStep simplexOpReedy.op.left simplexOpReedy.op.right a.left.obj b.left.obj := by
      by_cases hab : a.left.obj = b.left.obj
      · exact False.elim (hb (hab.symm.trans heq))
      · exact reedyStep_iff.2 ⟨hab, Or.inl ⟨g.left.hom, g.left.property⟩⟩
    have hstep2 : reedyStep simplexOpReedy.op.left simplexOpReedy.op.right b.left.obj (op (op ⦋n⦌)) :=
      reedyStep_iff.2 ⟨hb, Or.inl ⟨b.hom.hom, b.hom.property⟩⟩
    have h1 := SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 (reedyStep_op_iff.1 hstep1))
    have h2 := SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 (reedyStep_op_iff.1 hstep2))
    rw [heq] at h1
    exact lt_asymm h1 h2
  have hLatchOp {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (n : ℕ)
      (h : ∀ k < n, trivialCofibrations Aᵒᵖ
        (relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op (op ⦋k⦌)))) :
      trivialCofibrations Aᵒᵖ
        (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌)))) := by
    let I₀ : ObjectProperty (simplexOpReedy.op.RightSlice (op (op ⦋n⦌))) := ⊥
    have hI₀ : ∀ a, I₀ a → simplexOpReedy.op.latchingObjects (op (op ⦋n⦌)) a := fun _ h ↦ h.elim
    have : IsEmpty I₀.FullSubcategory := ⟨fun a ↦ a.property⟩
    have hInit (D : SimplexCategoryᵒᵖᵒᵖ ⥤ Aᵒᵖ) : IsInitial (colimit (rightSieveDiagram D I₀)) :=
      (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
    have : IsIso (rightSieveColimitMap (NatTrans.op g) I₀) := by
      rw [(hInit Y.op).hom_ext (rightSieveColimitMap (NatTrans.op g) I₀)
        ((hInit Y.op).uniqueUpToIso (hInit X.op)).hom]
      infer_instance
    have hc := trivialCofibration_rightSieveComparison (fun _ _ _ hb ↦ hb.elim)
      (hSieve n) hI₀ hright_endo (NatTrans.op g) fun a ha ↦ by
        have hlt : a.left.obj.unop.unop.len < n :=
          SimplexCategory.reedyStructure.deg_lt_of_reedyStep
            (reedyStep_op_iff.1 (reedyStep_op_iff.1
              (reedyStep_iff.2 ⟨ha, Or.inl ⟨a.hom.hom, a.hom.property⟩⟩)))
        exact h a.left.obj.unop.unop.len hlt
    have hfac : pushout.inl (rightSieveInclusionMap Y.op hI₀)
        (rightSieveColimitMap (NatTrans.op g) I₀) ≫
        rightSieveComparison (NatTrans.op g) hI₀ =
      rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌))) :=
      pushout.inl_desc _ _ _
    rw [← hfac]
    exact (trivialCofibrations Aᵒᵖ).comp_mem _ _
      (isomorphisms_le_of_containsIdentities _ _ inferInstance) hc
  have hOpTrivFib {X Y : SimplexCategoryᵒᵖ ⥤ A} (g : X ⟶ Y) (n : ℕ) :
      trivialFibrations A (relativeMatchingMap g (op ⦋n⦌)) ↔
        trivialCofibrations Aᵒᵖ
          (relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op (op ⦋n⦌))) := by
    rw [← (trivialCofibrations Aᵒᵖ).arrow_mk_iso_iff (relativeMatchingMap_op_arrowIso g (op ⦋n⦌))]
    exact ⟨fun ⟨hf, hw⟩ ↦ ⟨(hCofOp _).2 hf, (hWeqOp _).2 hw⟩,
      fun ⟨hc, hw⟩ ↦ ⟨(hCofOp _).1 hc, (hWeqOp _).1 hw⟩⟩
  ext X Y g
  constructor
  · intro hg
    refine ⟨fun j ↦ (hg j).1, fun ⟨⟨n⟩⟩ ↦ ?_⟩
    have hL := hLatchOp g n fun k _ ↦ (hOpTrivFib g k).1 (hg (op ⦋k⦌))
    have hInl : trivialCofibrations Aᵒᵖ
        (pushout.inl (latchingMap Y.op simplexOpReedy.op (op (op ⦋n⦌)))
          (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌))))) :=
      (trivialCofibrations Aᵒᵖ).of_isPushout (IsPushout.of_hasPushout _ _) hL
    have hfac : pushout.inl (latchingMap Y.op simplexOpReedy.op (op (op ⦋n⦌)))
        (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌)))) ≫
        relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op (op ⦋n⦌)) = (g.app (op ⦋n⦌)).op :=
      pushout.inl_desc _ _ _
    exact (hWeqOp (g.app (op ⦋n⦌))).1 (hfac ▸
      (weakEquivalences Aᵒᵖ).comp_mem _ _ hInl.2 ((hOpTrivFib g n).1 (hg (op ⦋n⦌))).2)
  · rintro ⟨hf, hw⟩ ⟨⟨n⟩⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hL := hLatchOp g n fun k hk ↦ (hOpTrivFib g k).1 (ih k hk)
      have hInl : trivialCofibrations Aᵒᵖ
          (pushout.inl (latchingMap Y.op simplexOpReedy.op (op (op ⦋n⦌)))
            (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌))))) :=
        (trivialCofibrations Aᵒᵖ).of_isPushout (IsPushout.of_hasPushout _ _) hL
      have hfac : pushout.inl (latchingMap Y.op simplexOpReedy.op (op (op ⦋n⦌)))
          (rightSieveColimitMap (NatTrans.op g) (simplexOpReedy.op.latchingObjects (op (op ⦋n⦌)))) ≫
          relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op (op ⦋n⦌)) = (g.app (op ⦋n⦌)).op :=
        pushout.inl_desc _ _ _
      have hwOp : weakEquivalences Aᵒᵖ
          (relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op (op ⦋n⦌))) :=
        (weakEquivalences Aᵒᵖ).of_precomp _ _ hInl.2
          (hfac.symm ▸ (hWeqOp (g.app (op ⦋n⦌))).2 (hw (op ⦋n⦌)))
      have hcOp : cofibrations Aᵒᵖ
          (relativeLatchingMap (NatTrans.op g) simplexOpReedy.op (op (op ⦋n⦌))) :=
        ((cofibrations Aᵒᵖ).arrow_mk_iso_iff (relativeMatchingMap_op_arrowIso g (op ⦋n⦌))).1
          ((hCofOp _).2 (hf (op ⦋n⦌)))
      exact (hOpTrivFib g n).2 ⟨hcOp, hwOp⟩

omit [HasLimitsOfSize.{0, 0} A] in
private theorem reedyCofibrations_retract :
    (reedyCofibrations (A := A)).IsStableUnderRetracts := by
  refine ⟨fun {X Y X' Y'} {f g} r hg j ↦ ?_⟩
  let iL : X ⟶ X' := r.i.left
  let iR : Y ⟶ Y' := r.i.right
  let rL : X' ⟶ X := r.r.left
  let rR : Y' ⟶ Y := r.r.right
  have hwi : iL ≫ g = f ≫ iR := r.i.w
  have hwr : rL ≫ f = g ≫ rR := r.r.w
  have hretL : iL ≫ rL = 𝟙 X := r.retract_left
  have hretR : iR ≫ rR = 𝟙 Y := r.retract_right
  let rLatch : RetractArrow (relativeLatchingMap f simplexOpReedy j)
      (relativeLatchingMap g simplexOpReedy j) :=
    { i := Arrow.homMk
        (pushout.map _ _ _ _ (iL.app j) (rightSieveColimitMap iR _)
          (rightSieveColimitMap iL _) (latchingSquare iL _ j) (by
            apply colimit.hom_ext; intro a
            have hL : colimit.ι (rightSieveDiagram X (simplexOpReedy.latchingObjects j)) a ≫
                rightSieveColimitMap f (simplexOpReedy.latchingObjects j) ≫
                rightSieveColimitMap iR (simplexOpReedy.latchingObjects j) =
                (f ≫ iR).app a.obj.left.obj ≫
                  colimit.ι (rightSieveDiagram Y' (simplexOpReedy.latchingObjects j)) a := by
              rw [← Category.assoc, rightSieveColimitMap_ι, Category.assoc, rightSieveColimitMap_ι,
                ← Category.assoc]
              rfl
            have hR : colimit.ι (rightSieveDiagram X (simplexOpReedy.latchingObjects j)) a ≫
                rightSieveColimitMap iL (simplexOpReedy.latchingObjects j) ≫
                rightSieveColimitMap g (simplexOpReedy.latchingObjects j) =
                (iL ≫ g).app a.obj.left.obj ≫
                  colimit.ι (rightSieveDiagram Y' (simplexOpReedy.latchingObjects j)) a := by
              rw [← Category.assoc, rightSieveColimitMap_ι, Category.assoc, rightSieveColimitMap_ι,
                ← Category.assoc]
              rfl
            rw [hL, hR, hwi]))
        (iR.app j)
        (by
          dsimp only [Arrow.mk_hom]
          apply pushout.hom_ext
          · simp only [Category.assoc, relativeLatchingMap, pushout.map, pushout.inl_desc_assoc,
              pushout.inl_desc, ← NatTrans.comp_app]
            exact congrArg (fun τ ↦ τ.app j) hwi
          · simp only [Category.assoc, relativeLatchingMap, pushout.map, pushout.inr_desc_assoc,
              pushout.inr_desc]
            exact (latchingSquare iR simplexOpReedy j).symm)
      r := Arrow.homMk
        (pushout.map _ _ _ _ (rL.app j) (rightSieveColimitMap rR _)
          (rightSieveColimitMap rL _) (latchingSquare rL _ j) (by
            apply colimit.hom_ext; intro a
            have hL : colimit.ι (rightSieveDiagram X' (simplexOpReedy.latchingObjects j)) a ≫
                rightSieveColimitMap g (simplexOpReedy.latchingObjects j) ≫
                rightSieveColimitMap rR (simplexOpReedy.latchingObjects j) =
                (g ≫ rR).app a.obj.left.obj ≫
                  colimit.ι (rightSieveDiagram Y (simplexOpReedy.latchingObjects j)) a := by
              rw [← Category.assoc, rightSieveColimitMap_ι, Category.assoc, rightSieveColimitMap_ι,
                ← Category.assoc]
              rfl
            have hR : colimit.ι (rightSieveDiagram X' (simplexOpReedy.latchingObjects j)) a ≫
                rightSieveColimitMap rL (simplexOpReedy.latchingObjects j) ≫
                rightSieveColimitMap f (simplexOpReedy.latchingObjects j) =
                (rL ≫ f).app a.obj.left.obj ≫
                  colimit.ι (rightSieveDiagram Y (simplexOpReedy.latchingObjects j)) a := by
              rw [← Category.assoc, rightSieveColimitMap_ι, Category.assoc, rightSieveColimitMap_ι,
                ← Category.assoc]
              rfl
            rw [hL, hR, hwr]))
        (rR.app j)
        (by
          dsimp only [Arrow.mk_hom]
          apply pushout.hom_ext
          · simp only [Category.assoc, relativeLatchingMap, pushout.map, pushout.inl_desc_assoc,
              pushout.inl_desc, ← NatTrans.comp_app]
            exact congrArg (fun τ ↦ τ.app j) hwr
          · simp only [Category.assoc, relativeLatchingMap, pushout.map, pushout.inr_desc_assoc,
              pushout.inr_desc]
            exact (latchingSquare rR simplexOpReedy j).symm)
      retract := by
        ext
        · dsimp only [Arrow.comp_left, Arrow.id_left, Arrow.homMk_left, Arrow.mk_left]
          apply pushout.hom_ext
          · simp only [Category.assoc, pushout.map, pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
            rw [← Category.assoc, ← NatTrans.comp_app, hretL, NatTrans.id_app, Category.id_comp]
          · simp only [Category.assoc, pushout.map, pushout.inr_desc_assoc, pushout.inr_desc, Category.comp_id]
            rw [← Category.assoc]
            have hId : rightSieveColimitMap iR (simplexOpReedy.latchingObjects j) ≫
                rightSieveColimitMap rR (simplexOpReedy.latchingObjects j) = 𝟙 _ := by
              apply colimit.hom_ext; intro a
              rw [← Category.assoc, rightSieveColimitMap_ι, Category.assoc, rightSieveColimitMap_ι,
                ← Category.assoc, ← NatTrans.comp_app, hretR, NatTrans.id_app]
              erw [Category.id_comp, Category.comp_id]
            rw [hId, Category.id_comp]
        · exact congrArg (fun τ ↦ τ.app j) hretR }
  exact (cofibrations A).of_retract rLatch (hg j)

omit [HasColimitsOfSize.{0, 0} A] in
private theorem reedyFibrations_retract :
    (reedyFibrations (A := A)).IsStableUnderRetracts := by
  refine ⟨fun {X Y X' Y'} {f g} r hg j ↦ ?_⟩
  let iL : X ⟶ X' := r.i.left
  let iR : Y ⟶ Y' := r.i.right
  let rL : X' ⟶ X := r.r.left
  let rR : Y' ⟶ Y := r.r.right
  have hwi : iL ≫ g = f ≫ iR := r.i.w
  have hwr : rL ≫ f = g ≫ rR := r.r.w
  have hretL : iL ≫ rL = 𝟙 X := r.retract_left
  have hretR : iR ≫ rR = 𝟙 Y := r.retract_right
  let rMatch : RetractArrow (relativeMatchingMap f j) (relativeMatchingMap g j) :=
    { i := Arrow.homMk (iL.app j)
        (pullback.map _ _ _ _ (iR.app j) (matchingLimitMap iL j)
          (matchingLimitMap iR j) (matchingSquare iR j).symm (by
            apply limit.hom_ext; intro a
            have hL : (matchingLimitMap f j ≫ matchingLimitMap iR j) ≫
                limit.π (simplexOpReedy.matchingDiagram Y' j) a =
                limit.π (simplexOpReedy.matchingDiagram X j) a ≫
                  (f ≫ iR).app a.obj.right := by
              rw [Category.assoc, matchingLimitMap_π, ← Category.assoc, matchingLimitMap_π,
                Category.assoc]
              rfl
            have hR : (matchingLimitMap iL j ≫ matchingLimitMap g j) ≫
                limit.π (simplexOpReedy.matchingDiagram Y' j) a =
                limit.π (simplexOpReedy.matchingDiagram X j) a ≫
                  (iL ≫ g).app a.obj.right := by
              rw [Category.assoc, matchingLimitMap_π, ← Category.assoc, matchingLimitMap_π,
                Category.assoc]
              rfl
            rw [hL, hR, hwi]))
        (by
          dsimp only [Arrow.mk_hom]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.map, pullback.lift_fst, relativeMatchingMap_fst,
              relativeMatchingMap_fst_assoc, ← NatTrans.comp_app]
            exact congrArg (fun τ ↦ τ.app j) hwi
          · simp only [Category.assoc, pullback.map, pullback.lift_snd, relativeMatchingMap_snd,
              relativeMatchingMap_snd_assoc]
            exact matchingSquare iL j)
      r := Arrow.homMk (rL.app j)
        (pullback.map _ _ _ _ (rR.app j) (matchingLimitMap rL j)
          (matchingLimitMap rR j) (matchingSquare rR j).symm (by
            apply limit.hom_ext; intro a
            have hL : (matchingLimitMap g j ≫ matchingLimitMap rR j) ≫
                limit.π (simplexOpReedy.matchingDiagram Y j) a =
                limit.π (simplexOpReedy.matchingDiagram X' j) a ≫
                  (g ≫ rR).app a.obj.right := by
              rw [Category.assoc, matchingLimitMap_π, ← Category.assoc, matchingLimitMap_π,
                Category.assoc]
              rfl
            have hR : (matchingLimitMap rL j ≫ matchingLimitMap f j) ≫
                limit.π (simplexOpReedy.matchingDiagram Y j) a =
                limit.π (simplexOpReedy.matchingDiagram X' j) a ≫
                  (rL ≫ f).app a.obj.right := by
              rw [Category.assoc, matchingLimitMap_π, ← Category.assoc, matchingLimitMap_π,
                Category.assoc]
              rfl
            rw [hL, hR, hwr]))
        (by
          dsimp only [Arrow.mk_hom]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.map, pullback.lift_fst, relativeMatchingMap_fst,
              relativeMatchingMap_fst_assoc, ← NatTrans.comp_app]
            exact congrArg (fun τ ↦ τ.app j) hwr
          · simp only [Category.assoc, pullback.map, pullback.lift_snd, relativeMatchingMap_snd,
              relativeMatchingMap_snd_assoc]
            exact matchingSquare rL j)
      retract := by
        ext
        · exact congrArg (fun τ ↦ τ.app j) hretL
        · dsimp only [Arrow.comp_right, Arrow.id_right, Arrow.homMk_right, Arrow.mk_right]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.id_comp]
            rw [← NatTrans.comp_app, hretR, NatTrans.id_app, Category.comp_id]
          · simp only [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
              Category.id_comp]
            have hId : matchingLimitMap iL j ≫ matchingLimitMap rL j = 𝟙 _ := by
              apply limit.hom_ext; intro a
              rw [Category.assoc, matchingLimitMap_π, ← Category.assoc, matchingLimitMap_π,
                Category.assoc, ← NatTrans.comp_app, hretL, NatTrans.id_app]
              erw [Category.comp_id, Category.id_comp]
            rw [hId, Category.comp_id] }
  exact (fibrations A).of_retract rMatch (hg j)

/-- **HTT Proposition A.2.9.19** specialized to `J = Δᵒᵖ`: for every complete and cocomplete model
category `A`, simplicial objects `SimplexCategoryᵒᵖ ⥤ A` carry the Reedy model structure with
Reedy cofibrations, Reedy fibrations, and pointwise weak equivalences. -/
@[instance_reducible]
def simplicialReedyModelCategory : ModelCategory (SimplexCategoryᵒᵖ ⥤ A) := by
  let _ : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ A) := ⟨reedyCofibrations⟩
  let _ : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ A) := ⟨reedyFibrations⟩
  let _ : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ A) :=
    ⟨diagramWeakEquivalences SimplexCategoryᵒᵖ A⟩
  have hTC : trivialCofibrations (SimplexCategoryᵒᵖ ⥤ A) = reedyTrivialCofibrations :=
    reedyTrivialCofibrations_eq_inf.symm
  have hTF : trivialFibrations (SimplexCategoryᵒᵖ ⥤ A) = reedyTrivialFibrations :=
    reedyTrivialFibrations_eq_inf.symm
  exact {
    cm2 := by
      change (diagramWeakEquivalences SimplexCategoryᵒᵖ A).HasTwoOutOfThreeProperty
      exact
        { comp_mem f g hf hg j :=
            (weakEquivalences A).comp_mem _ _ (hf j) (hg j)
          of_precomp f g hf h j :=
            (weakEquivalences A).of_precomp _ _ (hf j) (h j)
          of_postcomp f g hg h j :=
            (weakEquivalences A).of_postcomp _ _ (hg j) (h j) }
    cm3a := by
      change (diagramWeakEquivalences SimplexCategoryᵒᵖ A).IsStableUnderRetracts
      exact ⟨fun r hg j ↦ (weakEquivalences A).of_retract
        { i := Arrow.homMk (r.i.left.app j) (r.i.right.app j) (congrArg (fun τ ↦ τ.app j) r.i.w)
          r := Arrow.homMk (r.r.left.app j) (r.r.right.app j) (congrArg (fun τ ↦ τ.app j) r.r.w)
          retract := by ext <;> [exact congrArg (fun τ ↦ τ.app j) r.retract_left;
            exact congrArg (fun τ ↦ τ.app j) r.retract_right] } (hg j)⟩
    cm3b := by
      change (reedyFibrations (A := A)).IsStableUnderRetracts
      exact reedyFibrations_retract
    cm3c := by
      change (reedyCofibrations (A := A)).IsStableUnderRetracts
      exact reedyCofibrations_retract
    cm4a i p hi hw hf := by
      have hi' : reedyTrivialCofibrations i := hTC ▸ (mem_trivialCofibrations_iff i).2 ⟨hi, hw⟩
      exact hasLiftingProperty_of_relativeLatching_matching i p fun n ↦
        hasLiftingProperty_of_wfs _ _ (hi' (op ⦋n⦌)) (mem_fibrations p (op ⦋n⦌))
    cm4b i p hc hf hw := by
      have hp' : reedyTrivialFibrations p := hTF ▸ (mem_trivialFibrations_iff p).2 ⟨hf, hw⟩
      exact hasLiftingProperty_of_relativeLatching_matching i p fun n ↦
        hasLiftingProperty_of_wfs _ _ (mem_cofibrations i (op ⦋n⦌)) (hp' (op ⦋n⦌))
    cm5a := ⟨fun f ↦ by
      obtain ⟨Y, f₁, f₂, hfac, hL, hR⟩ :=
        extendPartialSimplicialFactorization_exists (trivialCofibrations A) (fibrations A) f
      exact ⟨⟨Y, f₁, f₂, hfac, hTC ▸ fun ⟨⟨n⟩⟩ ↦ hL n, fun ⟨⟨n⟩⟩ ↦ hR n⟩⟩⟩
    cm5b := ⟨fun f ↦ by
      obtain ⟨Y, f₁, f₂, hfac, hL, hR⟩ :=
        extendPartialSimplicialFactorization_exists (cofibrations A) (trivialFibrations A) f
      exact ⟨⟨Y, f₁, f₂, hfac, fun ⟨⟨n⟩⟩ ↦ hL n, hTF ▸ fun ⟨⟨n⟩⟩ ↦ hR n⟩⟩⟩ }

/-- The three classes of `simplicialReedyModelCategory` are literally the Reedy fibrations,
pointwise weak equivalences, and Reedy cofibrations. -/
theorem simplicialReedyModelCategory_classes :
    letI := simplicialReedyModelCategory (A := A)
    fibrations (SimplexCategoryᵒᵖ ⥤ A) = reedyFibrations ∧
      weakEquivalences (SimplexCategoryᵒᵖ ⥤ A) = diagramWeakEquivalences SimplexCategoryᵒᵖ A ∧
      cofibrations (SimplexCategoryᵒᵖ ⥤ A) = reedyCofibrations :=
  ⟨rfl, rfl, rfl⟩

/-- In `simplicialReedyModelCategory`, `IsCofibrant X` is equivalent to `IsReedyCofibrant X`. -/
theorem isReedyCofibrant_iff_isCofibrant (X : SimplexCategoryᵒᵖ ⥤ A) :
    letI := simplicialReedyModelCategory (A := A)
    IsReedyCofibrant X ↔ IsCofibrant X := by
  let := simplicialReedyModelCategory (A := A)
  rw [isReedyCofibrant_iff_reedyCofibrations,
    isCofibrant_iff_of_isInitial _ (Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial),
    cofibration_iff]
  rfl

end ReedyModel

end SimplicialReedy

end

end HigherToposTheory.SimplicialHomotopyColimitRealization
