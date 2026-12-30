module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
public import HigherToposTheory.Chapter5.CompactPushouts
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.KappaCofinalImpliesCofinal
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.RightConeAnodyne
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.JoinTriangleEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import HigherToposTheory.Chapter5.RelativeColimitProductCones
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter6.SquareShapeComparison
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import all LeanFormalizations.Quasicategories.TriangleOvercategoryVertices
import all HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates
import HigherToposTheory.Chapter6.LeftExactLocalizations.CospanCylinderGluing
import HigherToposTheory.Chapter6.LeftExactLocalizations.ExactCospanPullback
import all LeanFormalizations.Quasicategories.LeftFibrationStrictCap
public import LeanFormalizations.Quasicategories.PointFatJoinComparison
import all LeanFormalizations.Quasicategories.StandardCylinderPointJoin
import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all HigherToposTheory.Chapter4.FatJoin
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import all LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# Varying-base pullbacks in HTT Proposition 6.2.1.2

The comparison on a compact stage in the proof on pp. 574–575 of the April
2017 edition is the pullback of the diagonal of that stage's pushout leg.
We use the actual cones and comparison square in the ambient quasicategory.
The successor proof retains the given apex comparison in each of the three
filtered colimit presentations. At a limit stage the two outside vertices
are constant and the center cocone is colimiting.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.PullbackStableSaturation

universe u v w

noncomputable section

local notation "P" => Δ[0]
local notation "I" => Δ[1]
local notation "H" => Λ[2, 2]
local notation "L[" K "]" => simplicialLeftCone K
local notation "R[" K "]" => simplicialRightCone K
local notation "base[" K "]" => simplicialLeftConeDiagram.app K
local notation "tip[" K "]" => simplicialJoinInl P K

abbrev firstSlice {A : SSet.{u}} (a : P ⟶ A) (B : SSet.{u}) : B ⟶ A ⊗ B :=
  lift (stdSimplex.isTerminalObj₀.from B ≫ a) (𝟙 B)

abbrev secondSlice {B : SSet.{u}} (A : SSet.{u}) (b : P ⟶ B) : A ⟶ A ⊗ B :=
  lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ b)

private theorem secondSlice_whiskerRight {A B T : SSet.{u}} (e : A ⟶ B) (t : P ⟶ T) :
    secondSlice A t ≫ (e ▷ T) = e ≫ secondSlice B t := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [secondSlice]
  · simp only [Category.assoc, whiskerRight_snd, secondSlice, lift_snd]
    rw [← Category.assoc e]
    exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _).symm

private abbrev oppositePoint {A : SSet.{u}} (a : P ⟶ A) : P ⟶ A.op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map a

private theorem oppositePoint_surjective (A : SSet.{u}) :
    Function.Surjective (oppositePoint (A := A)) := by
  intro a
  refine ⟨SSet.yonedaEquiv.symm (opObjEquiv (SSet.yonedaEquiv a)), ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_map_op, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem opposite_firstSlice {A B C : SSet.{u}} (a : P ⟶ A)
    (f : A ⊗ B ⟶ C) :
    opFunctor.map (firstSlice a B ≫ f) =
      lift (stdSimplex.isTerminalObj₀.from B.op ≫ oppositePoint a) (𝟙 B.op) ≫
        (prodComparisonIso opFunctor A B).inv ≫ opFunctor.map f := by
  rw [Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  apply (cancel_mono (prodComparisonIso opFunctor A B).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst, lift_fst,
      ← Functor.map_comp, firstSlice]
    rw [Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ opFunctor.map a) ((stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm).hom_ext _ _)
  · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      firstSlice, lift_snd]
    exact opFunctor.map_id B

private theorem opposite_secondSlice {A B C : SSet.{u}} (b : P ⟶ B)
    (f : A ⊗ B ⟶ C) :
    opFunctor.map (secondSlice A b ≫ f) =
      lift (𝟙 A.op) (stdSimplex.isTerminalObj₀.from A.op ≫ oppositePoint b) ≫
        (prodComparisonIso opFunctor A B).inv ≫ opFunctor.map f := by
  rw [Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  apply (cancel_mono (prodComparisonIso opFunctor A B).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      secondSlice, lift_fst]
    exact opFunctor.map_id A
  · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd, lift_snd,
      ← Functor.map_comp, secondSlice]
    rw [Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ opFunctor.map b) ((stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm).hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositePoint_tip (K : SSet.{u}) :
    oppositePoint tip[K] = simplicialJoinInr K.op P ≫ (simplicialLeftConeOpIso K).inv := by
  apply (cancel_mono (simplicialLeftConeOpIso K).hom).1
  rw [Category.assoc (simplicialJoinInr K.op P), (simplicialLeftConeOpIso K).inv_hom_id]
  change (_ ≫ opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl P K)) ≫
    (simplicialJoinOpIso P K).hom ≫ _ = simplicialJoinInr K.op P ≫ 𝟙 _
  rw [Category.assoc, ← Category.assoc (opFunctor.map _), simplicialJoinOpIso_inl]
  change (stdSimplex.opIso ⦋0⦌).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{u}).op ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) =
    LeanFormalizations.Quasicategories.simplicialJoinInr K.op P ≫ 𝟙 _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- In a product of two left cones, if all slices along the second cone are
limiting, then pointwise limits on the base of the second cone make the
first cone at its apex limiting. This is the limit form of HTT 5.5.2.3 on
the supplied diagram. -/
theorem isLimitDiagram_productLeftCones {A B C : SSet.{u}} [C.Quasicategory]
    (F : L[A] ⊗ L[B] ⟶ C)
    (hRows : ∀ a : P ⟶ L[A], IsLimitDiagram (firstSlice a L[B] ≫ F))
    (hColumns : ∀ b : P ⟶ B, IsLimitDiagram (secondSlice L[A] (b ≫ base[B]) ≫ F)) :
    IsLimitDiagram (secondSlice L[A] tip[B] ≫ F) := by
  let a := (simplicialLeftConeOpIso A).inv
  let b := (simplicialLeftConeOpIso B).inv
  let G := (a ⊗ₘ b) ≫ (prodComparisonIso opFunctor L[A] L[B]).inv ≫ opFunctor.map F
  have hRow (x : P ⟶ R[A.op]) (y : P ⟶ L[A]) (hy : x ≫ a = oppositePoint y) :
      firstSlice x R[B.op] ≫ G = oppositeLimitConeDiagram (firstSlice y L[B] ≫ F) := by
    rw [oppositeLimitConeDiagram, opposite_firstSlice]
    simp only [G, ← Category.assoc]
    congr 1
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, firstSlice, lift_fst, lift_fst_assoc, hy]
      rw [← Category.assoc b]
      exact congrArg (· ≫ oppositePoint y) (stdSimplex.isTerminalObj₀.hom_ext _ _).symm
    · simp [firstSlice, b]
  have hColumn (x : P ⟶ R[B.op]) (y : P ⟶ L[B]) (hy : x ≫ b = oppositePoint y) :
      secondSlice R[A.op] x ≫ G = oppositeLimitConeDiagram (secondSlice L[A] y ≫ F) := by
    rw [oppositeLimitConeDiagram, opposite_secondSlice]
    simp only [G, ← Category.assoc]
    congr 1
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [secondSlice, a]
    · simp only [Category.assoc, tensorHom_snd, secondSlice, lift_snd, lift_snd_assoc, hy]
      rw [← Category.assoc a]
      exact congrArg (· ≫ oppositePoint y) (stdSimplex.isTerminalObj₀.hom_ext _ _).symm
  let : C.op.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 (⊤_ SSet.{u})) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hG := isRelativeColimitDiagram_productRightCones (terminal.from C.op)
    (SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance))
    G (fun x ↦ by
      obtain ⟨y, hy⟩ := oppositePoint_surjective L[A] (x ≫ a)
      apply (isRelativeColimitDiagram_terminal_iff _).2
      change IsColimitDiagram (firstSlice x R[B.op] ≫ G)
      rw [hRow x y hy.symm]
      exact (isLimitDiagram_iff_isColimitDiagram_opposite _).1 (hRows y))
    (fun x ↦ by
      obtain ⟨y, hy⟩ := oppositePoint_surjective B x
      apply (isRelativeColimitDiagram_terminal_iff _).2
      change IsColimitDiagram (secondSlice R[A.op] (x ≫ simplicialRightConeDiagram.app B.op) ≫ G)
      have he : (x ≫ simplicialRightConeDiagram.app B.op) ≫ b = oppositePoint (y ≫ base[B]) := by
        rw [Category.assoc, show b = (simplicialLeftConeOpIso B).inv from rfl,
          simplicialLeftConeOpIso_inv_diagram, ← hy]
        simp only [oppositePoint, Functor.map_comp, Category.assoc]
      rw [hColumn _ _ he]
      exact (isLimitDiagram_iff_isColimitDiagram_opposite _).1 (hColumns y))
  have h := (isRelativeColimitDiagram_terminal_iff _).1 hG
  change IsColimitDiagram (secondSlice R[A.op] (simplicialJoinInr B.op P) ≫ G) at h
  rw [hColumn _ _ (oppositePoint_tip B).symm] at h
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2 h

/-- The square of apex maps of a coherent square of cospan cones. The first
coordinate is the change of base and the second compares the cospans with the
self-cospans of the base objects. -/
abbrev stageApexSquare {C : SSet.{u}} (F : (I ⊗ I) ⊗ L[H] ⟶ C) : I ⊗ I ⟶ C :=
  secondSlice (I ⊗ I) tip[H] ≫ F

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the two supplied compact-stage pullbacks is the
pullback of the supplied self-cospan comparison. The cospan square is
cartesian at both leaves and at the center, as happens when both maps
factor through the same stage. -/
theorem isPullbackSquare_stageApexSquare {C : SSet.{u}} [C.Quasicategory]
    (F : (I ⊗ I) ⊗ L[H] ⟶ C)
    (hCones : ∀ a : P ⟶ I ⊗ I, IsLimitDiagram (firstSlice a L[H] ≫ F))
    (hCospan : ∀ b : P ⟶ H,
      IsPullbackSquare (secondSlice (I ⊗ I) (b ≫ base[H]) ≫ F)) :
    IsPullbackSquare (stageApexSquare F) := by
  let e : L[H] ⟶ I ⊗ I := horn22LeftConeIsoSquare.{u}.hom
  have h := isLimitDiagram_productLeftCones (A := H) (B := H) ((e ▷ L[H]) ≫ F)
    (fun a ↦ by
      have he : firstSlice a L[H] ≫ (e ▷ L[H]) = firstSlice (a ≫ e) L[H] := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [firstSlice]
      rw [← Category.assoc, he]
      exact hCones (a ≫ e))
    (fun b ↦ by
      let t : P ⟶ L[H] := b ≫ base[H]
      change IsLimitDiagram (secondSlice L[H] t ≫ ((e ▷ L[H]) ≫ F))
      rw [← Category.assoc, secondSlice_whiskerRight e t, Category.assoc]
      exact hCospan b)
  let t : P ⟶ L[H] := tip[H]
  change IsLimitDiagram (secondSlice L[H] t ≫ ((e ▷ L[H]) ≫ F)) at h
  rw [← Category.assoc, secondSlice_whiskerRight e t, Category.assoc] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Apply assertion `(*)` on the literal square of apex maps. In the intended
instance the bottom edge is the diagonal of the compact pushout leg. -/
theorem stageComparison_mem_of_diagonal {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {S : Set (I ⟶ C)}
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ S d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g}) d)
    (F : (I ⊗ I) ⊗ L[H] ⟶ C)
    (hCones : ∀ a : P ⟶ I ⊗ I, IsLimitDiagram (firstSlice a L[H] ≫ F))
    (hCospan : ∀ b : P ⟶ H,
      IsPullbackSquare (secondSlice (I ⊗ I) (b ≫ base[H]) ≫ F))
    (hDiagonal : CompactGenerators.{u,v,w} κ S (SSet.ι₁ ≫ stageApexSquare F)) :
    SSet.ι₀ ≫ stageApexSquare F ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g} := by
  let G := curry (stageApexSquare F)
  have hG : IsLimitDiagram (arrowCoherentSquare G) := by
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, show G = curry (stageApexSquare F) from rfl, uncurry_curry]
    exact isPullbackSquare_stageApexSquare F hCones hCospan
  have h₀ : arrowAt G (stdSimplex.obj₀Equiv.symm 0) = SSet.ι₀ ≫ stageApexSquare F := by
    rw [show G = curry (stageApexSquare F) from rfl, arrowAt_curry, ite_eq_left rfl]
  have h₁ : arrowAt G (stdSimplex.obj₀Equiv.symm 1) = SSet.ι₁ ≫ stageApexSquare F := by
    rw [show G = curry (stageApexSquare F) from rfl, arrowAt_curry, ite_eq_right (by decide)]
  rw [← h₀]
  exact hStar hDiagonal G hG h₁ trivial

set_option backward.isDefEq.respectTransparency false in
private theorem pushoutChart_tip :
    simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) ≫ pushoutChart.hom =
      stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ : I ⟶ I ⊗ I) := by
  let leg := SSet.horn₂₀.ι₀₁.{u}
  let apex : P ⟶ Δ[2] := stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌)
  have h : apex ≫ spanCoconeTriangle leg = simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) := by
    let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
    let j := LeanFormalizations.Quasicategories.simplicialJoinInr I P
    let F := LeanFormalizations.Quasicategories.simplicialJoinUnderRight P ⋙ Under.forget P
    calc
      _ = (j ≫ e.hom) ≫ (e.inv ≫ F.map leg) :=
        congrArg (· ≫ spanCoconeTriangle leg)
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 1 0).symm
      _ = j ≫ F.map leg := (Category.assoc _ _ _).trans
        (congrArg (j ≫ ·) (e.hom_inv_id_assoc (F.map leg)))
      _ = _ := (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality leg
        (𝟙 P)).trans (Category.id_comp _)
  rw [← h, Category.assoc, spanCoconeTriangle_chart_first]
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The compact-pushout provider applied to the actual attachment of a
compact generator to a compact stage. Its conclusion concerns the exact
resulting edge of the given coherent pushout. -/
theorem CompactGenerators.of_compact_attachment {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    {S : Set (I ⟶ C)} {U : I ⟶ (ihom I).obj C}
    (hU : IsColimitDiagram (arrowCoherentPushoutSquare U))
    (hu : CompactGenerators.{u,v,w} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 0)))
    (hStage : IsKappaCompactObject.{u,v,w} κ (endpoint (U ≫ arrowEndpoint C 0) 1)) :
    CompactGenerators.{u,v,w} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 1)) := by
  let K : SSet.{u} := Λ[2, 0]
  let D := simplicialRightConeDiagram.app K ≫ arrowCoherentPushoutSquare U
  let u := arrowAt U (stdSimplex.obj₀Equiv.symm 0)
  let a := U ≫ arrowEndpoint C 0
  let f := arrowAt U (stdSimplex.obj₀Equiv.symm 1)
  have hRow (i : Fin 2) : arrowAt U (stdSimplex.obj₀Equiv.symm i) =
      (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ uncurry U := by
    simpa only [curry_uncurry] using arrowAt_curry (uncurry U) i
  have huD : SSet.horn₂₀.ι₀₁ ≫ D = u := by
    change SSet.horn₂₀.ι₀₁ ≫ simplicialJoinInl K P ≫ arrowCoherentPushoutSquare U = _
    dsimp only [u]
    rw [← pushoutChart_uncurry, ← Category.assoc SSet.horn₂₀.ι₀₁,
      ← Category.assoc, spanBase_chart_first, hRow, ite_eq_left rfl]
  have haD : SSet.horn₂₀.ι₀₂ ≫ D = a := by
    change SSet.horn₂₀.ι₀₂ ≫ simplicialJoinInl K P ≫ arrowCoherentPushoutSquare U = _
    dsimp only [a]
    rw [← pushoutChart_uncurry, ← Category.assoc SSet.horn₂₀.ι₀₂,
      ← Category.assoc, spanBase_chart_second, ← curry_arrowEndpoint, curry_uncurry]
  have ha : HasCompactEndpoints.{u,v,w} κ a := by
    intro i
    fin_cases i
    · have h := arrowAt_endpoint U (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) 0
      change endpoint u 0 = endpoint a 0 at h
      exact h ▸ hu.hasCompactEndpoints 0
    · exact hStage
  have hCorners : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ (D.app (op ⦋0⦌) x) := by
    intro x
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
    obtain (⟨z, rfl⟩ | ⟨z, rfl⟩) := Types.eq_or_eq_of_isPushout (SSet.horn₂₀.isPushout.map ev) x
    · have h := hu.hasCompactEndpoints (stdSimplex.obj₀Equiv z)
      change IsKappaCompactObject.{u,v,w} κ
        (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv z))) at h
      rw [Equiv.symm_apply_apply, ← huD] at h
      exact h
    · have h := ha (stdSimplex.obj₀Equiv z)
      change IsKappaCompactObject.{u,v,w} κ
        (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv z))) at h
      rw [Equiv.symm_apply_apply, ← haD] at h
      exact h
  have hA := hU.isKappaCompactObject_pushout hC hCorners
  have hapex : simplicialRightConePoint.app K ≫ arrowCoherentPushoutSquare U =
      stdSimplex.δ (0 : Fin 2) ≫ f := by
    rw [← pushoutChart_uncurry, ← Category.assoc, pushoutChart_tip, Category.assoc,
      show f = _ from hRow 1, ite_eq_right (by decide)]
  rw [hapex, delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const] at hA
  apply CompactGenerators.ofPushout hU _ hu
  intro i
  fin_cases i
  · exact hu.hasCompactEndpoints
  · intro j
    fin_cases j
    · rw [arrowAt_endpoint]
      exact hStage
    · exact hA

/-- Compactness of the literal pullback of compact endpoints along a map
whose source is compact. This is the pullback specialization of the
finite-limit closure of the compact site. -/
@[expose] def HasCompactPullbackApex (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ F : I ⟶ (ihom I).obj C,
    IsLimitDiagram (arrowCoherentSquare F) →
    HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) →
    IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) →
    IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0)

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the supplied compact-stage attachment belongs to the
compact generating class, using operations (a) and (c) of HTT 6.2.1.2. -/
theorem CompactGenerators.diagonal_of_compact_attachment {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    {S : Set (I ⟶ C)} {U F : I ⟶ (ihom I).obj C} {d : I ⟶ C}
    (hU : IsColimitDiagram (arrowCoherentPushoutSquare U))
    (hu : CompactGenerators.{u,v,w} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 0)))
    (hStage : IsKappaCompactObject.{u,v,w} κ (endpoint (U ≫ arrowEndpoint C 0) 1))
    (hd : IsDiagonal (arrowAt U (stdSimplex.obj₀Equiv.symm 1)) d F) :
    CompactGenerators.{u,v,w} κ S d := by
  have hf := hu.of_compact_attachment hC hU hStage
  have hEnds := hf.hasCompactEndpoints
  have hLast : HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) :=
    hd.2.1.symm ▸ hEnds
  have hFirst : IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) := by
    rw [arrowAt_endpoint, hd.2.2.1]
    exact hEnds 0
  apply CompactGenerators.diagonal hd _ hf
  intro i
  fin_cases i
  · intro j
    fin_cases j
    · exact hCompact F hd.1 hLast hFirst
    · exact hFirst
  · exact hLast

/-- The apex vertex of the original cospan cone. -/
abbrev pullbackConeApex : L[H] _⦋0⦌ := SSet.yonedaEquiv tip[H]

/-- Evaluate a family of cone comparisons on the cone apices. -/
abbrev pullbackComparisonCocone {T C : SSet.{u}} (q : T ⟶ (ihom I).obj ((ihom L[H]).obj C)) :
    T ⟶ (ihom I).obj C :=
  q ≫ (ihom I).map (evalAtVertex pullbackConeApex C)

/-- If the stage edges of an original arrow cocone are in the strong
saturation, so is its original apex edge. -/
theorem mem_strongClosure_of_comparison_colimit {K C : SSet.{u}}
    {S : Set (I ⟶ C)} (hK : FunctorToTypes.Small.{w} K)
    (q : R[K] ⟶ (ihom I).obj C) (hq : IsColimitDiagram q)
    (hStages : ∀ x : K _⦋0⦌, arrowAt (simplicialRightConeDiagram.app K ≫ q) x ∈ strongClosure.{u,w} S) :
    arrowAt q (simplicialRightConeVertex K) ∈ strongClosure.{u,w} S :=
  (isStronglySaturated_strongClosure S).colimit hK hq hStages

/-- In the varying-base limit argument, the fixed-source family is a
colimit because a filtered indexing shape is weakly contractible. -/
theorem isColimitDiagram_constant_at_filtered_limit {C K : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsFiltered K) (x : C _⦋0⦌) :
    IsColimitDiagram (SSet.const x : R[K] ⟶ C) :=
  isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible x

/-- Universal colimits assemble a coherent comparison that varies an
outside object by base change over a fixed target. The two Cartesian
transformations can be the two sides over the source and target base of the
comparison. The conclusion concerns the supplied apex arrow. -/
theorem comparisonColimit_of_universalColimits {C K : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (q q₀ q₁ : R[K] ⟶ (ihom I).obj C)
    (h₀ : q₀ ≫ arrowEndpoint C 0 = q ≫ arrowEndpoint C 0)
    (h₁ : q₁ ≫ arrowEndpoint C 0 = q ≫ arrowEndpoint C 1)
    (hCart₀ : IsCartesianTransformation q₀) (hCart₁ : IsCartesianTransformation q₁)
    (hc₀ : IsColimitDiagram (q₀ ≫ arrowEndpoint C 1))
    (hc₁ : IsColimitDiagram (q₁ ≫ arrowEndpoint C 1)) :
    IsColimitDiagram q := by
  have h := (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU
  apply LocalEquivalences.colimit_of_arrowEndpoints
  intro i
  fin_cases i
  · exact h₀ ▸ h q₀ hCart₀ hc₀
  · exact h₁ ▸ h q₁ hCart₁ hc₁

private theorem isFiltered_of_isKappaFiltered {K : SSet.{u}} {κ : Cardinal.{v}}
    (hK : HigherToposTheory.IsKappaFiltered K κ) : HigherToposTheory.IsFiltered K :=
  (isFiltered_iff K).2 ⟨hK.1, fun {J} hJ p ↦
    letI : J.Finite := hJ
    hK.2.2 (hasCardinalLT_of_finite J.N κ hK.2.1.aleph0_le) p⟩

private theorem small_pointUndercategory {K : SSet.{u}} (a : P ⟶ K)
    (hK : FunctorToTypes.Small.{w} K) : FunctorToTypes.Small.{w} (simplicialUndercategory a) := by
  intro j
  let n := j.unop.len
  let e := simplicialJoinStdIso.{u} 0 n
  let i : (simplicialUndercategory a).obj j → K _⦋0 + n + 1⦌ := fun x ↦
    SSet.yonedaEquiv (e.inv ≫ (simplicialUndercategoryHomEquiv a _ (SSet.yonedaEquiv.symm x)).val)
  let : Small.{w} (K _⦋0 + n + 1⦌) := hK _
  apply small_of_injective (f := i)
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv a _).injective
  apply Subtype.ext
  exact (cancel_epi e.inv).1 (SSet.yonedaEquiv.injective h)

set_option backward.isDefEq.respectTransparency false in
/-- The original filtered cone can be restricted to stages under a fixed
stage. The undercategory is small and κ-filtered, its projection is cofinal,
and the entire reindexed cone extends to the join with the fixed stage.
The extension retains the transitions out of that stage in all dimensions. -/
theorem anchoredCompactPresentation {K C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hK : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsKappaFiltered K κ)
    (a : P ⟶ K) (c : R[K] ⟶ C) (hc : IsColimitDiagram c) :
    let J := simplicialUndercategory a
    let π := simplicialUndercategoryProjection a
    FunctorToTypes.Small.{w} J ∧ HigherToposTheory.IsKappaFiltered J κ ∧ IsCofinal π ∧
      IsColimitDiagram (simplicialRightConeFunctor.map π ≫ c) ∧
      ∃ T : simplicialJoin P R[J] ⟶ C,
        simplicialJoinInr P R[J] ≫ T = simplicialRightConeFunctor.map π ≫ c ∧
        simplicialJoinInl P R[J] ≫ T = a ≫ simplicialRightConeDiagram.app K ≫ c ∧
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 P ×ₘ simplicialRightConePoint.app J) ≫ T = simplicialRightConeFunctor.map a ≫ c := by
  dsimp only
  let J := simplicialUndercategory a
  let π := simplicialUndercategoryProjection a
  have hPoint : HasCardinalLT (P : SSet.{u}).N κ :=
    hasCardinalLT_of_finite _ _ hFiltered.2.1.aleph0_le
  obtain ⟨hJ, hπ⟩ := hFiltered.undercategoryProjection_kappaCofinal hPoint a
  have hcof : IsCofinal π := hπ.isCofinal hFiltered.2.1 (isFiltered_of_isKappaFiltered hJ)
    (isFiltered_of_isKappaFiltered hFiltered)
  refine ⟨small_pointUndercategory a hK, hJ, hcof, (hcof.isColimitDiagram_reindex_iff c).2 hc, ?_⟩
  let e := (simplicialUndercategoryHomEquiv a J (𝟙 J)).val
  have he₀ : simplicialJoinInl P J ≫ e = a :=
    (simplicialUndercategoryHomEquiv a J (𝟙 J)).property
  have he₁ : simplicialJoinInr P J ≫ e = π := by
    rw [← simplicialUndercategoryProjection_homEquiv, Category.id_comp]
  let A := simplicialJoinAssociator P J P
  let T := A.inv ≫ simplicialRightConeFunctor.map e ≫ c
  refine ⟨T, ?_, ?_, ?_⟩
  · have h : simplicialJoinInr P R[J] ≫ A.inv =
        simplicialRightConeFunctor.map (simplicialJoinInr P J) := by
      apply (Iso.comp_inv_eq _).2
      exact (simplicialJoinMapInr_comp_associator P J P).symm
    rw [show T = _ from rfl, ← Category.assoc, h, ← Functor.map_comp_assoc, he₁]
  · have h : simplicialJoinInl P R[J] ≫ A.inv =
        simplicialJoinInl P J ≫ simplicialRightConeDiagram.app (simplicialJoin P J) := by
      apply (Iso.comp_inv_eq _).2
      have h := congrArg (LeanFormalizations.Quasicategories.simplicialJoinInl P J ≫ ·)
        (simplicialJoinInl_comp_associator P J P)
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        Category.id_comp] at h
      exact h.symm
    have hn : simplicialRightConeDiagram.app (simplicialJoin P J) ≫ simplicialRightConeFunctor.map e =
        e ≫ simplicialRightConeDiagram.app K :=
      (simplicialRightConeDiagram.naturality e).symm
    rw [show T = _ from rfl, ← Category.assoc, h, Category.assoc,
      ← Category.assoc (simplicialRightConeDiagram.app _), hn, Category.assoc,
      ← Category.assoc (simplicialJoinInl P J), he₀]
  · have h : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 P ×ₘ simplicialRightConePoint.app J) ≫ A.inv =
          simplicialRightConeFunctor.map (simplicialJoinInl P J) := by
      apply (Iso.comp_inv_eq _).2
      exact (simplicialJoinMapInl_comp_associator P J P).symm
    rw [show T = _ from rfl, ← Category.assoc, h, ← Functor.map_comp_assoc, he₀]


/-- The original leg from the specified vertex of a right cone to its
apex. -/
abbrev presentationLeg {K C : SSet.{u}} (c : R[K] ⟶ C) (k : P ⟶ K) : I ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map k ≫ c

abbrev attachmentSourcePoints : SSet.{u} := (P ⨿ P) ⨿ P

def attachmentSourcePoint (i : Fin 3) : (Δ[0] : SSet.{u}) ⟶ attachmentSourcePoints.{u} :=
  Fin.cases (coprod.inl ≫ coprod.inl) (Fin.cases (coprod.inr ≫ coprod.inl) (fun _ ↦ coprod.inr)) i

private theorem exists_threePointsDiagram {K : SSet.{u}} (k : Fin 3 → (P ⟶ K)) :
    ∃ p : attachmentSourcePoints.{u} ⟶ K, ∀ i, attachmentSourcePoint i ≫ p = k i := by
  refine ⟨coprod.desc (coprod.desc (k 0) (k 1)) (k 2), ?_⟩
  intro i
  fin_cases i
  · change (coprod.inl ≫ coprod.inl) ≫ coprod.desc (coprod.desc (k 0) (k 1)) (k 2) = k 0
    simp
  · change (coprod.inr ≫ coprod.inl) ≫ coprod.desc (coprod.desc (k 0) (k 1)) (k 2) = k 1
    simp
  · change coprod.inr ≫ coprod.desc (coprod.desc (k 0) (k 1)) (k 2) = k 2
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem exists_reassociate_factorization {C : SSet.{u}} [C.Quasicategory]
    {a b c bc abc : I ⟶ C} (hbc : IsCompositeTriangle b c bc)
    (habc : IsCompositeTriangle a bc abc) : ∃ ab, IsCompositeTriangle ab c abc := by
  obtain ⟨f₃, h₃₂, h₃₀⟩ := exists_triangle a b (habc.middle_eq.trans hbc.source_eq.symm)
  obtain ⟨f₀, h₀₂, h₀₀, h₀₁⟩ := hbc
  obtain ⟨f₂, h₂₂, h₂₀, h₂₁⟩ := habc
  let p := horn₃₁.desc f₀ f₂ f₃ (h₀₂.trans h₃₀.symm)
    (h₀₁.trans h₂₀.symm) (h₂₂.trans h₃₂.symm)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := 3) (i := 1) (by decide) (by decide) p
  have e₀ : stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ := by
    rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (0 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₁.ι₀_desc ..
  have e₂ : stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ := by
    rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₁.ι₂_desc ..
  have h (i j : Fin 3) (k : Fin 4)
      (hk : SimplexCategory.δ i ≫ SimplexCategory.δ (1 : Fin 4) =
        SimplexCategory.δ j ≫ SimplexCategory.δ k) :
      stdSimplex.δ i ≫ stdSimplex.δ (1 : Fin 4) = stdSimplex.δ j ≫ stdSimplex.δ k := by
    simpa only [CosimplicialObject.δ, Functor.map_comp] using congrArg stdSimplex.map hk
  let t := stdSimplex.δ (1 : Fin 4) ≫ σ
  refine ⟨stdSimplex.δ (2 : Fin 3) ≫ t, t, rfl, ?_, ?_⟩
  · dsimp only [t]
    rw [← Category.assoc, h 0 0 0 (by decide), Category.assoc, e₀, h₀₀]
  · dsimp only [t]
    rw [← Category.assoc, h 1 1 2 (by decide), Category.assoc, e₂, h₂₁]

set_option backward.isDefEq.respectTransparency false in
private theorem presentationLeg_composite {K C : SSet.{u}} (c : R[K] ⟶ C)
    (e : I ⟶ K) : IsCompositeTriangle (e ≫ simplicialRightConeDiagram.app K ≫ c)
      (presentationLeg c (stdSimplex.δ (0 : Fin 2) ≫ e))
      (presentationLeg c (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
  let F := LeanFormalizations.Quasicategories.simplicialJoinUnderRight (P : SSet.{u}) ⋙ Under.forget P
  let t : (Δ[2] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 1 0).inv ≫ F.map e ≫ c
  have hFace (i : Fin 2) : stdSimplex.δ (Fin.castSucc i) ≫ t =
      presentationLeg c (stdSimplex.δ i ≫ e) := by
    change stdSimplex.δ i.castSucc ≫ ((simplicialJoinStdIso 1 0).inv ≫ F.map e ≫ c) =
      (simplicialJoinStdIso 0 0).inv ≫ F.map (stdSimplex.δ i ≫ e) ≫ c
    rw [← Category.assoc (stdSimplex.δ i.castSucc)]
    erw [joinTriangle_leftCoface i]
    rw [Category.assoc, Functor.map_comp, Category.assoc]
    rfl
  refine ⟨t, ?_, hFace 0, hFace 1⟩
  change stdSimplex.δ (2 : Fin 3) ≫ ((simplicialJoinStdIso 1 0).inv ≫ F.map e ≫ c) = _
  rw [← Category.assoc (stdSimplex.δ (2 : Fin 3))]
  erw [joinTriangle_lastCoface]
  exact (simplicialRightConeDiagram.naturality_assoc e c).symm

set_option backward.isDefEq.respectTransparency false in
/-- The three supplied compact-source arrows factor through a common
vertex of the original κ-filtered compact presentation. Each resulting
triangle has the *same* last edge and the original arrow as its long edge. -/
theorem exists_common_compact_factorization {K C : SSet.{u}} [C.Quasicategory]
    [FunctorToTypes.Small.{w} K] {κ : Cardinal.{v}}
    (hK : HigherToposTheory.IsKappaFiltered K κ) (c : R[K] ⟶ C) (hc : IsColimitDiagram c)
    {y : C _⦋0⦌} (hy : simplicialRightConePoint.app K ≫ c = SSet.const y)
    (x : Fin 3 → C _⦋0⦌) (hCompact : ∀ i, IsKappaCompactObject.{u,v,w} κ (x i))
    (g : ∀ i, C.Edge (x i) y) :
    ∃ k : P ⟶ K, ∀ i, ∃ a : I ⟶ C,
      IsCompositeTriangle a (presentationLeg c k) (SSet.yonedaEquiv.symm (g i).edge) := by
  choose k t ht₀ ht₁ using fun i ↦
    (hCompact i).exists_triangle_along_filteredConeLeg hK c hc hy (g i)
  let v (i : Fin 3) : P ⟶ K := SSet.const (k i)
  obtain ⟨p, hp⟩ := exists_threePointsDiagram v
  have hSmall : HasCardinalLT (attachmentSourcePoints.{u}).N κ :=
    hasCardinalLT_of_finite _ _ hK.2.1.aleph0_le
  obtain ⟨r, hr⟩ := hK.2.2 hSmall p
  refine ⟨simplicialRightConePoint.app attachmentSourcePoints ≫ r, fun i ↦ ?_⟩
  let e := presentationLeg r (attachmentSourcePoint i)
  have he₀ : stdSimplex.δ (1 : Fin 2) ≫ e = v i := by
    dsimp only [e, presentationLeg]
    have h : stdSimplex.δ.{u} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialRightConeDiagram.app (P : SSet.{u}) :=
      (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inl.symm
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), h,
      ← simplicialRightConeDiagram.naturality_assoc]
    change (attachmentSourcePoint i ≫ simplicialRightConeDiagram.app attachmentSourcePoints) ≫ r = v i
    rw [Category.assoc, hr, hp]
  have he₁ : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialRightConePoint.app attachmentSourcePoints ≫ r := by
    dsimp only [e, presentationLeg]
    have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialRightConePoint.app (P : SSet.{u}) :=
      (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inr.symm
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), h,
      ← simplicialRightConePoint.naturality_assoc]
    exact Category.id_comp _
  have hcomp := presentationLeg_composite c e
  rw [he₀, he₁] at hcomp
  let a := stdSimplex.δ (2 : Fin 3) ≫ t i
  have hTriangle : IsCompositeTriangle a (presentationLeg c (v i)) (SSet.yonedaEquiv.symm (g i).edge) :=
    ⟨t i, rfl, ht₀ i, ht₁ i⟩
  exact exists_reassociate_factorization hcomp hTriangle

private theorem exists_pointwiseColimit {K T C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (p : K ⟶ (ihom T).obj C) :
    ∃ q : R[K] ⟶ (ihom T).obj C,
      simplicialRightConeDiagram.app K ≫ q = p ∧
      ∀ y : T _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex y C) := by
  have hEval (y : T _⦋0⦌) : ∃ c : R[K] ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = p ≫ evalAtVertex y C ∧ IsColimitDiagram c := by
    obtain ⟨c, hc⟩ := hColim (p ≫ evalAtVertex y C)
    refine ⟨(simplicialUndercategoryVertexEquiv _ c).val,
      (simplicialUndercategoryVertexEquiv _ c).property, ?_⟩
    exact (isInfinityColimit_iff_isColimitDiagram _ _).1 hc
  obtain ⟨q, hq, hqC⟩ := exists_colimitDiagram_functorSimplicialSet p hEval
  refine ⟨q, hq, (isColimitDiagram_functorSimplicialSet_iff q ?_).1 hqC⟩
  rw [hq]
  exact hEval

/-- For a family of actual pushout cones, colimits at the three incoming
vertices induce a colimit at the pushout vertex. This compares the original
stage pushouts with the supplied pushout at the terminal stage. -/
theorem isColimitDiagram_at_pushoutApex {K C : SSet.{u}} [C.Quasicategory]
    (F : R[K] ⊗ R[(Λ[2, 0] : SSet.{u})] ⟶ C)
    (hPushout : ∀ a : P ⟶ R[K], IsColimitDiagram (firstSlice a R[(Λ[2, 0] : SSet.{u})] ≫ F))
    (hIncoming : ∀ b : P ⟶ (Λ[2, 0] : SSet.{u}),
      IsColimitDiagram (secondSlice R[K] (b ≫ simplicialRightConeDiagram.app _) ≫ F)) :
    IsColimitDiagram (secondSlice R[K] (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u})) ≫ F) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 (⊤_ SSet.{u})) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact (isRelativeColimitDiagram_terminal_iff _).1
    (isRelativeColimitDiagram_productRightCones (terminal.from C)
      (SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
        ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)) F
      (fun a ↦ (isRelativeColimitDiagram_terminal_iff _).2 (hPushout a))
      (fun b ↦ (isRelativeColimitDiagram_terminal_iff _).2 (hIncoming b)))

/-- Membership of the comparison at a compact stage. The bottom edge of
its square of apex maps is the specified diagonal of the actual pushout
leg, with all four cospan cones prescribed by the same diagram. -/
theorem compactStageComparison_mem {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    {S : Set (I ⟶ C)}
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ S d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g}) d)
    {U V : I ⟶ (ihom I).obj C}
    (hU : IsColimitDiagram (arrowCoherentPushoutSquare U))
    (hu : CompactGenerators.{u,v,w} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 0)))
    (hStage : IsKappaCompactObject.{u,v,w} κ (endpoint (U ≫ arrowEndpoint C 0) 1))
    (F : (I ⊗ I) ⊗ L[H] ⟶ C)
    (hCones : ∀ a : P ⟶ I ⊗ I, IsLimitDiagram (firstSlice a L[H] ≫ F))
    (hCospan : ∀ b : P ⟶ H,
      IsPullbackSquare (secondSlice (I ⊗ I) (b ≫ base[H]) ≫ F))
    (hd : IsDiagonal (arrowAt U (stdSimplex.obj₀Equiv.symm 1)) (SSet.ι₁ ≫ stageApexSquare F) V) :
    SSet.ι₀ ≫ stageApexSquare F ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g} :=
  stageComparison_mem_of_diagonal hStar F hCones hCospan
    (CompactGenerators.diagonal_of_compact_attachment hC hCompact hU hu hStage hd)

set_option backward.isDefEq.respectTransparency false in
private theorem leftAnodyneExtensions_joinPoint_map {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    leftAnodyneExtensions (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (P : SSet.{u}) ×ₘ f)) := by
  apply (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).2
  let E (X : SSet.{u}) := simplicialJoinOpIso P X ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      ((Iso.refl X.op).prod (stdSimplex.opIso ⦋0⦌))
  let g := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (opFunctor.map f ×ₘ 𝟙 (P : SSet.{u}))
  have he : opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (P : SSet.{u}) ×ₘ f)) ≫ (E B).hom = (E A).hom ≫ g := by
    dsimp only [E, Iso.trans_hom]
    rw [← Category.assoc, simplicialJoinOpIso_naturality, opFunctor.map_id (P : SSet.{u}), Category.assoc]
    change _ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (opFunctor.map f ×ₘ 𝟙 (P : SSet.{u}).op) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 B.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) =
      (_ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 A.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)) ≫ g
    rw [Category.assoc]
    dsimp only [g]
    simp only [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  let : Mono (opFunctor.map f) := inferInstanceAs (Mono (opEquivalence.functor.map f))
  exact (rightFibrations.llp.arrow_mk_iso_iff (Arrow.isoMk' _ g (E A) (E B) he.symm)).2
    (rightAnodyneExtensions_simplicialJoin_map_point (opFunctor.map f))

/-- Extend a joint factorization over the anchored stages while retaining
its entire originally prescribed triangle diagram at the terminal stage.
Here `p` lists the fixed domains, and `s` includes their maps to the
anchor and the terminal base together with the factorization homotopies.
The base of the extension is the supplied coherent cone of transitions. -/
theorem exists_anchoredFactorization_family {D B C : SSet.{u}} [C.Quasicategory]
    (p : D ⟶ C) (b : P ⟶ B) [Mono b]
    (T : simplicialJoin P B ⟶ C)
    (s : simplicialJoin P P ⟶ simplicialUndercategory p)
    (hs : s ≫ simplicialUndercategoryProjection p =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ b) ≫ T) :
    ∃ G : simplicialJoin P B ⟶ simplicialUndercategory p,
      G ≫ simplicialUndercategoryProjection p = T ∧
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ b) ≫ G = s := by
  have hL := (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p)
  have h := leftAnodyneExtensions_joinPoint_map b _ hL
  let sq : CommSq s (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ b))
      (simplicialUndercategoryProjection p) T := ⟨hs⟩
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_right, l.fac_left⟩

/-- Reindex the compact presentation at its common stage and prolong the
original factorization of the fixed domains along that presentation. The
projection is the literal cofinal restriction of the supplied colimit, and
the new family ends at the original arrows into its apex. -/
theorem exists_anchoredFactorization_cocone {D K C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hK : FunctorToTypes.Small.{w} K)
    (hFiltered : HigherToposTheory.IsKappaFiltered K κ)
    (a : P ⟶ K) (c : R[K] ⟶ C) (hc : IsColimitDiagram c)
    (p : D ⟶ C) (s : simplicialJoin P P ⟶ simplicialUndercategory p)
    (hs : s ≫ simplicialUndercategoryProjection p = simplicialRightConeFunctor.map a ≫ c) :
    let J := simplicialUndercategory a
    let π := simplicialUndercategoryProjection a
    FunctorToTypes.Small.{w} J ∧ HigherToposTheory.IsKappaFiltered J κ ∧ IsCofinal π ∧
      ∃ Q : R[J] ⟶ simplicialUndercategory p,
        Q ≫ simplicialUndercategoryProjection p = simplicialRightConeFunctor.map π ≫ c ∧
        IsColimitDiagram (Q ≫ simplicialUndercategoryProjection p) ∧
        simplicialRightConePoint.app J ≫ Q = simplicialJoinInr P P ≫ s := by
  dsimp only
  let J := simplicialUndercategory a
  let π := simplicialUndercategoryProjection a
  obtain ⟨hJ, hJf, hπ, hColim, T, hT, _, hEnd⟩ := anchoredCompactPresentation hK hFiltered a c hc
  let b : P ⟶ R[J] := simplicialRightConePoint.app J
  let : Mono b := LeanFormalizations.Quasicategories.mono_inr J P
  obtain ⟨G, hG, hGb⟩ := exists_anchoredFactorization_family p b T s (hs.trans hEnd.symm)
  let Q := simplicialJoinInr P R[J] ≫ G
  have hQ : Q ≫ simplicialUndercategoryProjection p = simplicialRightConeFunctor.map π ≫ c := by
    rw [show Q = _ from rfl, Category.assoc, hG, hT]
  refine ⟨hJ, hJf, hπ, Q, hQ, hQ.symm ▸ hColim, ?_⟩
  have h : simplicialJoinInr P P ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ b) =
      b ≫ simplicialJoinInr P R[J] := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality _ _
  change b ≫ Q = _
  calc
    _ = (b ≫ simplicialJoinInr P R[J]) ≫ G := (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ G) h.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (simplicialJoinInr P P ≫ ·) hGb))

open PointwiseKanExtension FullInclusionKanExtension in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lift_colimitCoconeFamily {K C A B : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (i : A ⟶ B) [Mono i]
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (a : A ⟶ (ihom (simplicialRightCone K)).obj C) (b : B ⟶ (ihom K).obj C)
    (ha : ∀ x : A _⦋0⦌, IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (a.app (op ⦋0⦌) x)))
    (hab : a ≫ (pre (simplicialRightConeDiagram.app K)).app C = i ≫ b) :
    ∃ s : B ⟶ (ihom (simplicialRightCone K)).obj C,
      i ≫ s = a ∧ s ≫ (pre (simplicialRightConeDiagram.app K)).app C = b ∧
      ∀ x : B _⦋0⦌, IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (s.app (op ⦋0⦌) x)) := by
  let R := HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u})
  let baseObjects := rightConeBaseObjects K
  let d := (fullSubcategory R baseObjects).ι
  let j := rightConeBaseIso K
  let p := terminal.from C
  let G := terminal.from R
  let e := terminalSectionSpaceIso (D := C) G
  let e₀ := terminalSectionSpaceIso (D := C) (d ≫ G)
  let a' := a ≫ e.inv
  let b' := b ≫ (pre j.inv).app C ≫ e₀.inv
  let L := pointwiseExtensions baseObjects p G
  let M := commaColimitDiagrams baseObjects p G
  have hbase : j.inv ≫ simplicialRightConeDiagram.app K = d := rightConeBaseIso_inv_diagram K
  have he (s : sectionSpace p G _⦋0⦌) :
      (strictSectionVertexEquiv p G s).val =
        (functionSpaceVertexEquiv R C).symm (e.hom.app (op ⦋0⦌) s) := by
    apply (functionSpaceVertexEquiv R C).injective
    rw [Equiv.apply_symm_apply]
    exact strictSectionVertex_projection p G s
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : (HigherToposTheory.simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory :=
    HigherToposTheory.quasicategory_simplicialJoin K Δ[0]
  have hp : categoricalFibrations p := (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  let : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration
    (SimplicialMap.IsCategoricalFibration.of_categoricalFibrations hp)
  have hL (z : sectionSpace p G _⦋0⦌) :
      z ∈ L.obj (op ⦋0⦌) ↔ IsColimitDiagram
        ((functionSpaceVertexEquiv R C).symm (e.hom.app (op ⦋0⦌) z)) := by
    rw [mem_pointwiseExtensions_vertex]
    let q := (strictSectionVertexEquiv p G z).val
    have he' : q = _ := he z
    rw [← he']
    have h := isPointwiseRelativeLeftKanExtension_rightCone_iff (K := K) p
      (simplicialRightConeDiagram.app K ≫ q) G q rfl (strictSectionVertexEquiv p G z).property
    rw [← Category.assoc, hbase, isRelativeColimitDiagram_terminal_iff] at h
    exact h
  have hMa : HasPointwiseExtensions baseObjects p G := by
    intro r _
    obtain ⟨q, hq⟩ := hColim (j.hom ≫ r)
    let Q := (simplicialUndercategoryVertexEquiv _ q).val
    have hQ := (simplicialUndercategoryVertexEquiv _ q).property
    have hh := (isPointwiseRelativeLeftKanExtension_rightCone_iff p (j.hom ≫ r) G Q hQ
      (terminalIsTerminal.hom_ext _ _)).2
      ((isRelativeColimitDiagram_terminal_iff _).2 ((isInfinityColimit_iff_isColimitDiagram _ _).1 hq))
    rw [← Category.assoc, j.inv_hom_id, Category.id_comp] at hh
    exact ⟨Q, hh⟩
  have hLt : SSet.Subcomplex.range a' ≤ L := by
    rintro n v ⟨u, rfl⟩
    rw [mem_fullSubcategory_obj]
    intro f
    have hv : (sectionSpace p G).map f.op (a'.app n u) = a'.app (op ⦋0⦌) (A.map f.op u) :=
      (ConcreteCategory.congr_hom (a'.naturality f.op) u).symm
    apply (mem_fullSubcategory_obj_zero (pointwiseExtensionObjects baseObjects p G) _).1
    change (sectionSpace p G).map f.op (a'.app n u) ∈ L.obj (op ⦋0⦌)
    rw [hv, hL]
    have hs := ConcreteCategory.congr_hom (congr_app (e.inv_hom_id) (op ⦋0⦌))
      (a.app (op ⦋0⦌) (A.map f.op u))
    change e.hom.app _ (a'.app _ (A.map f.op u)) = _ at hs
    rw [hs]
    exact ha _
  have hMt : SSet.Subcomplex.range b' ≤ M := by
    change SSet.Subcomplex.range b' ≤ commaColimitDiagrams baseObjects p G
    rw [commaColimitDiagrams_eq_top _ _ _ hMa]
    exact le_top
  let aL := SSet.Subcomplex.lift a' hLt
  let bM := SSet.Subcomplex.lift b' hMt
  let r := pointwiseRestriction baseObjects p G
  let res := sectionSpaceRestriction d p G
  have hres : res ≫ e₀.hom = e.hom ≫ (pre d).app C := terminalSectionSpaceIso_restriction d G
  have hr : r ≫ M.ι = L.ι ≫ res := pointwiseRestriction_ι baseObjects p G
  have hr' : r ≫ M.ι ≫ e₀.hom = L.ι ≫ e.hom ≫ (pre d).app C :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₀.hom) hr).trans
      ((Category.assoc _ _ _).trans (congrArg (L.ι ≫ ·) hres)))
  have hA : aL ≫ L.ι = a' := SSet.Subcomplex.lift_ι _ _
  have hB : bM ≫ M.ι = b' := SSet.Subcomplex.lift_ι _ _
  have hpre : (pre d).app C = (pre (simplicialRightConeDiagram.app K)).app C ≫ (pre j.inv).app C := by
    rw [← hbase, pre_map, NatTrans.comp_app]
  have hw : aL ≫ r = i ≫ bM := by
    apply (cancel_mono M.ι).1
    apply (cancel_mono e₀.hom).1
    simp only [Category.assoc, hr', ← Category.assoc aL L.ι, hA, a', Category.assoc,
      Iso.inv_hom_id_assoc, hB, b']
    rw [hpre, ← Category.assoc a, hab]
    simp
  let sq : CommSq aL i r bM := ⟨hw⟩
  have htriv := trivialKanFibrations_pointwiseRestriction baseObjects p G hp
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have hl := htriv i (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨s⟩ := (hl.sq_hasLift sq).exists_lift
  refine ⟨s.l ≫ L.ι ≫ e.hom, ?_, ?_, ?_⟩
  · have hs : i ≫ s.l = aL := s.fac_left
    rw [← Category.assoc i s.l, hs, ← Category.assoc aL L.ι, hA]
    simp only [a', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have hInv : (pre j.inv).app C ≫ (pre j.hom).app C = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← pre_map, j.hom_inv_id, pre_id, NatTrans.id_app]
    let : Mono ((pre j.inv).app C) := mono_of_mono_fac hInv
    apply (cancel_mono ((pre j.inv).app C)).1
    simp only [Category.assoc, ← hpre]
    rw [← hr', ← Category.assoc s.l r, s.fac_right]
    simp only [← Category.assoc bM M.ι, hB, b', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro x
    exact (hL (s.l.app (op ⦋0⦌) x).val).1 (s.l.app (op ⦋0⦌) x).property

/-- Extend the coherent diagram of attaching spans to a family of pushout
cones that retains the originally supplied pushout at the terminal stage.
Every vertex of the resulting family is a pushout on its actual span. -/
theorem exists_pushoutCoconeFamily {K C : SSet.{u}} [C.Quasicategory]
    (hPushout : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    (b : R[K] ⟶ (ihom (Λ[2, 0] : SSet.{u})).obj C)
    (c : R[(Λ[2, 0] : SSet.{u})] ⟶ C) (hc : IsColimitDiagram c)
    (hTerminal : simplicialRightConePoint.app K ≫ b =
      functionSpaceDiagramPoint (simplicialRightConeDiagram.app _ ≫ c)) :
    ∃ s : R[K] ⟶ (ihom R[(Λ[2, 0] : SSet.{u})]).obj C,
      simplicialRightConePoint.app K ≫ s = functionSpaceDiagramPoint c ∧
      s ≫ (pre (simplicialRightConeDiagram.app _)).app C = b ∧
      ∀ x : R[K] _⦋0⦌, IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (s.app (op ⦋0⦌) x)) := by
  let J : SSet.{u} := Λ[2, 0]
  let : InnerFibration horn20IsoNerveSpan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : J.Quasicategory := quasicategory_of_innerFibration horn20IsoNerveSpan.{u}.hom
  let i : P ⟶ R[K] := simplicialRightConePoint.app K
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr K P
  apply lift_colimitCoconeFamily i hPushout (functionSpaceDiagramPoint c) b
  · intro x
    have h : (functionSpaceDiagramPoint c).app (op ⦋0⦌) x = functionSpaceVertexEquiv _ _ c := by
      have hx : x = SSet.yonedaEquiv (𝟙 (P : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_of_val_eq (by omega))
      rw [hx, ← SSet.yonedaEquiv_comp, Category.id_comp, functionSpaceDiagramPoint,
        Equiv.apply_symm_apply]
    change IsColimitDiagram ((functionSpaceVertexEquiv R[J] C).symm
      ((functionSpaceDiagramPoint c).app (op ⦋0⦌) x))
    rw [h, Equiv.symm_apply_apply]
    exact hc
  · rw [hTerminal, functionSpaceDiagramPoint_pre]

private abbrev oppositeFamilyEquiv (A B C : SSet.{u}) :
    (A ⊗ B ⟶ C) ≃ (A.op ⊗ B.op ⟶ C.op) :=
  (opEquivalence.fullyFaithfulFunctor.homEquiv).trans
    ((prodComparisonIso opFunctor A B).homCongr (Iso.refl C.op))

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeFamilyEquiv_precomp {A A' B B' C : SSet.{u}}
    (f : A' ⟶ A) (g : B' ⟶ B) (F : A ⊗ B ⟶ C) :
    oppositeFamilyEquiv A' B' C ((f ⊗ₘ g) ≫ F) =
      (opFunctor.map f ⊗ₘ opFunctor.map g) ≫ oppositeFamilyEquiv A B C F := by
  have h : opFunctor.map (f ⊗ₘ g) ≫ (prodComparisonIso opFunctor A B).hom =
      (prodComparisonIso opFunctor A' B').hom ≫ (opFunctor.map f ⊗ₘ opFunctor.map g) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst,
        tensorHom_fst, ← Functor.map_comp]
      rw [← Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp]
    · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd,
        tensorHom_snd, ← Functor.map_comp]
      rw [← Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp]
  have h' : (prodComparisonIso opFunctor A' B').inv ≫ opFunctor.map (f ⊗ₘ g) =
      (opFunctor.map f ⊗ₘ opFunctor.map g) ≫ (prodComparisonIso opFunctor A B).inv := by
    apply (cancel_mono (prodComparisonIso opFunctor A B).hom).1
    rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change (prodComparisonIso opFunctor A' B').inv ≫ opFunctor.map ((f ⊗ₘ g) ≫ F) ≫ 𝟙 C.op =
    (opFunctor.map f ⊗ₘ opFunctor.map g) ≫ (prodComparisonIso opFunctor A B).inv ≫
      opFunctor.map F ≫ 𝟙 C.op
  simp only [Category.comp_id, Functor.map_comp]
  rw [← Category.assoc, h', Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem vertexCone_eq_slice {A K C : SSet.{u}} (a : A ⟶ (ihom K).obj C) (x : P ⟶ A) :
    (functionSpaceVertexEquiv _ _).symm (a.app (op ⦋0⦌) (SSet.yonedaEquiv x)) =
      secondSlice K x ≫ uncurry a := by
  let f := (functionSpaceVertexEquiv K C).symm (a.app (op ⦋0⦌) (SSet.yonedaEquiv x))
  have h : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C f) = x ≫ a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact Equiv.apply_symm_apply _ _
  have hu := uncurry_functionSpaceVertex f
  rw [h, uncurry_natural_left] at hu
  have hs : secondSlice K (𝟙 (P : SSet.{u})) ≫ (K ◁ x) = secondSlice K x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [secondSlice]
  have ht : secondSlice K (𝟙 (P : SSet.{u})) ≫ fst K P = 𝟙 K := lift_fst
    (𝟙 K) (stdSimplex.isTerminalObj₀.from K ≫ 𝟙 P)
  rw [← hs, Category.assoc, hu, ← Category.assoc, ht, Category.id_comp]

private abbrev oppositeConeFamily {A K C : SSet.{u}} (a : L[K] ⊗ A ⟶ C) :
    R[K.op] ⊗ A.op ⟶ C.op :=
  ((simplicialLeftConeOpIso K).inv ▷ A.op) ≫ oppositeFamilyEquiv _ _ _ a

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeConeFamily_slice {A K C : SSet.{u}}
    (a : L[K] ⊗ A ⟶ C) (x : P ⟶ A) :
    secondSlice R[K.op] (oppositePoint x) ≫ oppositeConeFamily a =
      oppositeLimitConeDiagram (secondSlice L[K] x ≫ a) := by
  rw [oppositeLimitConeDiagram, opposite_secondSlice]
  rw [show oppositeConeFamily a = ((simplicialLeftConeOpIso K).inv ▷ A.op) ≫
    oppositeFamilyEquiv _ _ _ a from rfl, ← Category.assoc, secondSlice_whiskerRight]
  simp only [oppositeFamilyEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem lift_limitConeFamily {K C A B : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (hLim : ∀ d : K ⟶ C, ∃ c, IsInfinityLimit d c)
    (a : L[K] ⊗ A ⟶ C) (b : K ⊗ B ⟶ C)
    (ha : ∀ x : P ⟶ A, IsLimitDiagram (secondSlice L[K] x ≫ a))
    (hab : (simplicialLeftConeDiagram.app K ▷ A) ≫ a = (K ◁ i) ≫ b) :
    ∃ s : L[K] ⊗ B ⟶ C,
      (L[K] ◁ i) ≫ s = a ∧ (simplicialLeftConeDiagram.app K ▷ B) ≫ s = b ∧
      ∀ x : P ⟶ B, IsLimitDiagram (secondSlice L[K] x ≫ s) := by
  let E := simplicialLeftConeOpIso K
  let r := simplicialRightConeDiagram.app K.op
  let l := simplicialLeftConeDiagram.app K
  let a' := oppositeConeFamily a
  let b' := oppositeFamilyEquiv K B C b
  have hbase : r ≫ E.inv = opFunctor.map l := simplicialLeftConeOpIso_inv_diagram K
  have hab' : (r ▷ A.op) ≫ a' = (K.op ◁ opFunctor.map i) ≫ b' := by
    rw [show a' = (E.inv ▷ A.op) ≫ oppositeFamilyEquiv _ _ _ a from rfl,
      ← MonoidalCategory.comp_whiskerRight_assoc, hbase]
    have hA := oppositeFamilyEquiv_precomp l (𝟙 A) a
    have hB := oppositeFamilyEquiv_precomp (𝟙 K) i b
    rw [tensorHom_id, opFunctor.map_id, tensorHom_id] at hA
    rw [id_tensorHom, opFunctor.map_id, id_tensorHom] at hB
    exact hA.symm.trans ((congrArg (oppositeFamilyEquiv K A C) hab).trans hB)
  have ha' (x : A.op _⦋0⦌) :
      IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm ((curry a').app (op ⦋0⦌) x)) := by
    obtain ⟨y, hy⟩ := oppositePoint_surjective A (SSet.yonedaEquiv.symm x)
    have hx := vertexCone_eq_slice (curry a') (oppositePoint y)
    rw [hy, Equiv.apply_symm_apply, uncurry_curry] at hx
    change IsColimitDiagram ((functionSpaceVertexEquiv R[K.op] C.op).symm
      ((curry a').app (op ⦋0⦌) x))
    rw [hx, ← hy, oppositeConeFamily_slice]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite _).1 (ha y)
  have habC : curry a' ≫ (pre r).app C.op = opFunctor.map i ≫ curry b' := by
    apply uncurry_injective
    rwa [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry]
  let : K.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : Mono (opFunctor.map i) := inferInstance
  have hColim (d : K.op ⟶ C.op) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨d₀, rfl⟩ := opEquivalence.fullyFaithfulFunctor.homEquiv.surjective d
    obtain ⟨c, hc⟩ := hLim d₀
    let q := (simplicialOvercategoryVertexEquiv d₀ c).val
    have hq := (simplicialOvercategoryVertexEquiv d₀ c).property
    have hq' : r ≫ oppositeLimitConeDiagram q = opFunctor.map d₀ := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, hbase, ← Functor.map_comp]
      exact congrArg opFunctor.map hq
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨_, hq'⟩, ?_⟩
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    simpa only [Equiv.apply_symm_apply] using (isLimitDiagram_iff_isColimitDiagram_opposite q).1
      ((isInfinityLimit_iff_isLimitDiagram _ _).1 hc)
  obtain ⟨s', hsA, hsB, hsC⟩ := lift_colimitCoconeFamily (opFunctor.map i) hColim
    (curry a') (curry b') ha' habC
  obtain ⟨s, hs⟩ := (oppositeFamilyEquiv L[K] B C).surjective ((E.hom ▷ B.op) ≫ uncurry s')
  have hs' : oppositeConeFamily s = uncurry s' := by
    dsimp only [oppositeConeFamily]
    rw [hs, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  refine ⟨s, (oppositeFamilyEquiv L[K] A C).injective ?_,
    (oppositeFamilyEquiv K B C).injective ?_, ?_⟩
  · apply (cancel_epi (E.inv ▷ A.op)).1
    have hsw : (E.inv ▷ A.op) ≫ (L[K].op ◁ opFunctor.map i) =
        (R[K.op] ◁ opFunctor.map i) ≫ (E.inv ▷ B.op) := (whisker_exchange E.inv (opFunctor.map i)).symm
    rw [show (L[K] ◁ i) = (𝟙 L[K] ⊗ₘ i) from (id_tensorHom _ _).symm,
      oppositeFamilyEquiv_precomp, opFunctor.map_id, id_tensorHom, ← Category.assoc, hsw, Category.assoc]
    change (R[K.op] ◁ opFunctor.map i) ≫ oppositeConeFamily s = a'
    rw [hs']
    exact (uncurry_natural_left _ _).symm.trans
      ((congrArg uncurry hsA).trans (uncurry_curry _))
  · rw [show (l ▷ B) = (l ⊗ₘ 𝟙 B) from (tensorHom_id _ _).symm,
      oppositeFamilyEquiv_precomp, opFunctor.map_id, tensorHom_id, ← hbase,
      MonoidalCategory.comp_whiskerRight_assoc]
    change (r ▷ B.op) ≫ oppositeConeFamily s = b'
    rw [hs']
    exact (uncurry_pre_app _ _).symm.trans ((congrArg uncurry hsB).trans (uncurry_curry _))
  · intro x
    apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
    rw [← oppositeConeFamily_slice, hs']
    have h := hsC (SSet.yonedaEquiv (oppositePoint x))
    have hz := vertexCone_eq_slice s' (oppositePoint x)
    exact hz ▸ h

local notation "Bdy" => (boundary 1 : SSet)
local notation "J" => coherentIso

private abbrev bdEnd (e : Fin 2) : (P : SSet.{u}) ⟶ (boundary 1 : SSet.{u}) :=
  Fin.cases boundaryOneInl (fun _ ↦ boundaryOneInr) e

private abbrev coherentEnd (e : Fin 2) : (P : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.const (Fin.cases coherentIso.x₀ (fun _ ↦ coherentIso.x₁) e)

private abbrev bdToCoherent : (boundary 1 : SSet.{u}) ⟶ coherentIso.{u} :=
  (boundary 1).ι ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem mono_bdToCoherent : Mono bdToCoherent.{u} := by
  have : Mono (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge : (I : SSet.{u}) ⟶ J) :=
    anodyneExtensions_le_monomorphisms _ anodyneExtensions_coherentIso_forwardEdge
  exact mono_comp _ _

private theorem bdEnd_toCoherent (e : Fin 2) : bdEnd.{u} e ≫ bdToCoherent = coherentEnd e := by
  fin_cases e
  · change boundaryOneInl ≫ (boundary 1).ι ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
    rw [← Category.assoc, boundaryOneInl_ι, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
    rfl
  · change boundaryOneInr ≫ (boundary 1).ι ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
    rw [← Category.assoc, boundaryOneInr_ι, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
    rfl

private abbrev bdPair {T : SSet.{u}} (t₀ t₁ : (P : SSet.{u}) ⟶ T) : Bdy ⟶ T :=
  isPushout_boundaryOne.desc t₀ t₁ (SSet.Subcomplex.isInitialBot.hom_ext _ _)

private theorem bdPair_end {T : SSet.{u}} (t : Fin 2 → ((P : SSet.{u}) ⟶ T)) (e : Fin 2) :
    bdEnd e ≫ bdPair (t 0) (t 1) = t e := by
  fin_cases e
  · exact isPushout_boundaryOne.inl_desc _ _ _
  · exact isPushout_boundaryOne.inr_desc _ _ _

private theorem bdEnd_ι (e : Fin 2) :
    bdEnd.{u} e ≫ (boundary 1).ι = SSet.const (stdSimplex.obj₀Equiv.symm e) := by
  fin_cases e
  · exact boundaryOneInl_ι.trans stdSimplex.δ_one_eq_const
  · exact boundaryOneInr_ι.trans stdSimplex.δ_zero_eq_const

private theorem bdEnd_jointly_surjective (x : (boundary.{u} 1 : SSet.{u}) _⦋0⦌) :
    ∃ (e : Fin 2) (y : (P : SSet.{u}) _⦋0⦌), (bdEnd e).app (op ⦋0⦌) y = x := by
  let y := SSet.yonedaEquiv (𝟙 (P : SSet.{u}))
  let e := stdSimplex.obj₀Equiv x.val
  refine ⟨e, y, Subtype.ext ?_⟩
  have h : ((bdEnd.{u} e).app (op ⦋0⦌) y).val =
      (SSet.yonedaEquiv (bdEnd e ≫ (boundary 1).ι)) := by
    simp only [y, SSet.yonedaEquiv_comp]
    rfl
  rw [h, bdEnd_ι, SSet.yonedaEquiv_const, Equiv.symm_apply_apply]

private theorem bdPair_eq {T : SSet.{u}} {f g : Bdy ⟶ T}
    (h : ∀ e, bdEnd e ≫ f = bdEnd e ≫ g) : f = g :=
  isPushout_boundaryOne.hom_ext (h 0) (h 1)

private theorem ptDiagram_vertex {T C : SSet.{u}} (d : T ⟶ C) (x : (P : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv T C).symm ((functionSpaceDiagramPoint d).app (op ⦋0⦌) x) = d := by
  have hx : x = SSet.yonedaEquiv (𝟙 (P : SSet.{u})) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_of_val_eq (by omega))
  rw [hx, ← SSet.yonedaEquiv_comp, Category.id_comp, functionSpaceDiagramPoint,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem exists_coherentCylinder_of_colimitDiagrams {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (t : Fin 2 → (R[K] ⟶ C)) (ht : ∀ e, IsColimitDiagram (t e)) (p : K ⟶ C)
    (hp : ∀ e, simplicialRightConeDiagram.app K ≫ t e = p) :
    ∃ F : coherentIso.{u} ⟶ (ihom R[K]).obj C, ∀ e, coherentEnd e ≫ F = functionSpaceDiagramPoint (t e) := by
  let a := bdPair (functionSpaceDiagramPoint (t 0)) (functionSpaceDiagramPoint (t 1))
  let b : coherentIso.{u} ⟶ (ihom K).obj C := stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint p
  let : Mono bdToCoherent.{u} := mono_bdToCoherent
  have hA : ∀ x : Bdy _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv _ _).symm (a.app (op ⦋0⦌) x)) := by
    intro x
    obtain ⟨e, y, rfl⟩ := bdEnd_jointly_surjective x
    change IsColimitDiagram ((functionSpaceVertexEquiv R[K] C).symm ((bdEnd e ≫ a).app _ y))
    rw [bdPair_end (fun e ↦ functionSpaceDiagramPoint (t e)) e, ptDiagram_vertex]
    exact ht e
  have hB : a ≫ (pre (simplicialRightConeDiagram.app K)).app C = bdToCoherent ≫ b := by
    apply bdPair_eq
    intro e
    rw [← Category.assoc, ← Category.assoc, bdPair_end (fun e ↦ functionSpaceDiagramPoint (t e)),
      functionSpaceDiagramPoint_pre, hp, bdEnd_toCoherent]
    have he : coherentEnd e ≫ stdSimplex.isTerminalObj₀.from coherentIso.{u} = 𝟙 (P : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [show b = stdSimplex.isTerminalObj₀.from coherentIso.{u} ≫ functionSpaceDiagramPoint p from rfl,
      ← Category.assoc, he, Category.id_comp]
    rfl
  obtain ⟨s, hs, _, _⟩ := lift_colimitCoconeFamily bdToCoherent hColim a b hA hB
  refine ⟨s, fun e ↦ ?_⟩
  rw [← bdEnd_toCoherent, Category.assoc, hs]
  exact bdPair_end (fun e ↦ functionSpaceDiagramPoint (t e)) e

private theorem secondSlice_whiskerLeft {A B T : SSet.{u}} (e : A ⟶ B) (x : P ⟶ A) :
    secondSlice T x ≫ (T ◁ e) = secondSlice T (x ≫ e) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [secondSlice]

private theorem secondSlice_uncurry_of_point {A T C : SSet.{u}} (f : A ⟶ (ihom T).obj C)
    (x : P ⟶ A) (g : T ⟶ C) (h : x ≫ f = functionSpaceDiagramPoint g) :
    secondSlice T x ≫ uncurry f = g := by
  rw [← vertexCone_eq_slice]
  have he := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 (P : SSet.{u})))
  have hx : x.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (P : SSet.{u}))) = SSet.yonedaEquiv x := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  change f.app _ (x.app _ _) = (functionSpaceDiagramPoint g).app _ _ at he
  rw [hx] at he
  rw [he, ptDiagram_vertex]

private theorem bdEnd_jointly_surjective_point (x : (P : SSet.{u}) ⟶ Bdy) :
    ∃ e, bdEnd e = x := by
  obtain ⟨e, y, hy⟩ := bdEnd_jointly_surjective (SSet.yonedaEquiv x)
  have h : y = SSet.yonedaEquiv (𝟙 (P : SSet.{u})) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_of_val_eq (by omega))
  rw [h, ← SSet.yonedaEquiv_comp, Category.id_comp] at hy
  exact ⟨e, SSet.yonedaEquiv.injective hy⟩

private theorem secondSlice_factor_boundary {T : SSet.{u}} (x : (P : SSet.{u}) ⟶ T ⊗ Bdy) :
    ∃ (e : Fin 2) (y : P ⟶ T), x = y ≫ secondSlice T (bdEnd e) := by
  obtain ⟨e, he⟩ := bdEnd_jointly_surjective_point (x ≫ snd T Bdy)
  refine ⟨e, x ≫ fst _ _, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp [secondSlice]
  · rw [← he]
    simp only [Category.assoc, secondSlice, lift_snd]
    have hx : x ≫ fst T Bdy ≫ stdSimplex.isTerminalObj₀.from T = 𝟙 (P : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, ← Category.assoc, Category.assoc x, hx, Category.id_comp]

private theorem whiskerLeft_mono {A B : SSet.{u}} (T : SSet.{u}) (f : A ⟶ B) [Mono f] :
    Mono (T ◁ f) := by
  constructor
  intro Z g h w
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst T B) w
  · apply (cancel_mono f).1
    simpa only [Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd T B) w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
private theorem areHomotopic_of_limitingConeFamilies {K C T : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hLim : ∀ d : K ⟶ C, ∃ c, IsInfinityLimit d c)
    (p : Fin 2 → (T ⟶ (ihom L[K]).obj C))
    (hp : ∀ (e : Fin 2) (x : P ⟶ T), IsLimitDiagram (secondSlice L[K] x ≫ uncurry (p e)))
    (F : coherentIso.{u} ⟶ (ihom T).obj ((ihom K).obj C))
    (hF : ∀ e, coherentEnd e ≫ F =
      functionSpaceDiagramPoint (p e ≫ (pre (simplicialLeftConeDiagram.app K)).app C)) :
    AreHomotopic (p 0) (p 1) := by
  let a := bdPair (functionSpaceDiagramPoint (p 0)) (functionSpaceDiagramPoint (p 1))
  let i := T ◁ bdToCoherent.{u}
  let d := simplicialLeftConeDiagram.app K
  let : Mono i := @whiskerLeft_mono _ _ T _ mono_bdToCoherent
  have ha' (e : Fin 2) : secondSlice T (bdEnd e) ≫ uncurry a = p e :=
    secondSlice_uncurry_of_point _ _ _ (bdPair_end (fun e ↦ functionSpaceDiagramPoint (p e)) e)
  have ha (x : P ⟶ T ⊗ Bdy) : IsLimitDiagram (secondSlice L[K] x ≫ uncurry (uncurry a)) := by
    obtain ⟨e, y, rfl⟩ := secondSlice_factor_boundary x
    rw [← secondSlice_whiskerLeft, Category.assoc, ← uncurry_natural_left, ha']
    exact hp e y
  have hab' : uncurry a ≫ (pre d).app C = i ≫ uncurry F := by
    have h : a ≫ (ihom T).map ((pre d).app C) = bdToCoherent ≫ F := by
      apply bdPair_eq
      intro e
      rw [← Category.assoc, ← Category.assoc, bdPair_end (fun e ↦ functionSpaceDiagramPoint (p e)),
        bdEnd_toCoherent, hF]
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
        functionSpaceVertexEquiv_post (p e) ((pre d).app C)
    rw [← uncurry_natural_right, h, uncurry_natural_left]
  have hab : (d ▷ (T ⊗ Bdy)) ≫ uncurry (uncurry a) = (K ◁ i) ≫ uncurry (uncurry F) := by
    rw [← uncurry_pre_app, hab', uncurry_natural_left]
    rfl
  obtain ⟨G, hG, _, _⟩ := lift_limitConeFamily i hLim (uncurry (uncurry a)) (uncurry (uncurry F)) ha hab
  have hG' : i ≫ curry G = uncurry a := by
    apply uncurry_injective
    rwa [uncurry_natural_left, uncurry_curry]
  have hEnd (e : Fin 2) : secondSlice T (coherentEnd e) ≫ curry G = p e := by
    rw [← bdEnd_toCoherent, ← secondSlice_whiskerLeft, Category.assoc, show T ◁ bdToCoherent = i from rfl,
      hG', ha']
  let : ((ihom L[K]).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  have hcoh (e : Fin 2) :
      (SSet.const (Fin.cases coherentIso.x₀ (fun _ ↦ coherentIso.x₁) e) : T ⟶ coherentIso.{u}) =
        stdSimplex.isTerminalObj₀.from T ≫ coherentEnd e := (SSet.comp_const _ _).symm
  apply (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
    coherentIso_x₀_ne_x₁ (p 0) (p 1)).2
  exact ⟨curry G, (congrArg (fun v ↦ lift (𝟙 T) v ≫ curry G) (hcoh 0)).trans (hEnd 0),
    (congrArg (fun v ↦ lift (𝟙 T) v ≫ curry G) (hcoh 1)).trans (hEnd 1)⟩

private theorem coneVertex_eq_unit {T C : SSet.{u}} (x : ((ihom T).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv T C).symm x = uncurry' ((SSet.unitHomEquiv _).symm x) := by
  let b : (P : SSet.{u}) ⟶ (ihom T).obj C := SSet.const x
  have hb := vertexCone_eq_slice b (𝟙 (P : SSet.{u}))
  have hx : b.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (P : SSet.{u}))) = x := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
  have he : (SSet.unitHomEquiv _).symm x = stdSimplex.isTerminalObj₀.from _ ≫ b := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change x = ((stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫ SSet.const x).app (op ⦋0⦌) PUnit.unit
    rw [SSet.comp_const]
    change x = ((ihom T).obj C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, Functor.map_id_apply]
  rw [hx] at hb
  rw [hb, he, uncurry', uncurry_natural_left, ← Category.assoc]
  congr 1

private theorem restrict_evalAtVertex {A B C : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (pre f).app C ≫ evalAtVertex x C = evalAtVertex (f.app (op ⦋0⦌) x) C := by
  rw [comp_evalAtVertex, ← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex]
  have h : uncurry ((pre f).app C) = (f ▷ (ihom B).obj C) ≫ uncurry (𝟙 ((ihom B).obj C)) := by
    rw [← uncurry_pre_app, Category.id_comp]
  rw [h, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
  · simp

private theorem exists_functorColimit {K T C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (p : K ⟶ (ihom T).obj C) : ∃ c, IsInfinityColimit p c := by
  obtain ⟨q, hq, hPoint⟩ := exists_pointwiseColimit hColim p
  have hqC := (isColimitDiagram_functorSimplicialSet_iff q
    (fun y ↦ ⟨q ≫ evalAtVertex y C, (Category.assoc _ _ _).symm, hPoint y⟩)).2 hPoint
  have hQ : @IsColimitDiagram K ((ihom T).obj C) q := hqC
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hQ)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- An actual cocone of pullback diagrams is colimiting if its underlying
cospan cocone is pointwise colimiting. This version retains the supplied
limiting cone at the colimit stage. -/
theorem isColimitDiagram_supplied_pullbackFamily {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsFiltered K)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (q : R[K] ⟶ (ihom L[H]).obj C)
    (hPullbacks : ∀ x : R[K] _⦋0⦌,
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm (q.app (op ⦋0⦌) x))))
    (hCospans : ∀ x : (H : SSet.{u}) _⦋0⦌,
      IsColimitDiagram (q ≫ (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex x C)) :
    IsColimitDiagram q := by
  let l := simplicialLeftConeDiagram.app (H : SSet.{u})
  let D := (ihom L[(H : SSet.{u})]).obj C
  let E := (ihom (H : SSet.{u})).obj C
  let d := simplicialRightConeDiagram.app K
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : InnerFibration horn22IsoNerveCospan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : (H : SSet.{u}).Quasicategory := quasicategory_of_innerFibration horn22IsoNerveCospan.{u}.hom
  obtain ⟨r, hr, hR⟩ := exists_pointwiseColimit hColim (d ≫ q)
  have hStage (x : K _⦋0⦌) :
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm ((d ≫ r).app (op ⦋0⦌) x))) := by
    rw [hr]
    exact hPullbacks (d.app (op ⦋0⦌) x)
  have hTip := hComm K hK hFiltered r hR hStage
  have hRPullbacks (x : R[K] _⦋0⦌) :
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm (r.app (op ⦋0⦌) x))) := by
    rcases simplicialJoin_vertex_mem_range K (P : SSet.{u}) x with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact hStage z
    · have hz : z = SSet.yonedaEquiv (𝟙 (P : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_of_val_eq (by omega))
      rw [hz, ← SSet.yonedaEquiv_comp, Category.id_comp]
      exact hTip
  have hRColim : IsColimitDiagram r :=
    (isColimitDiagram_functorSimplicialSet_iff r
      (fun y ↦ ⟨r ≫ evalAtVertex y C, (Category.assoc _ _ _).symm, hR y⟩)).2 hR
  let p : Fin 2 → (R[K] ⟶ D) := Fin.cases q (fun _ ↦ r)
  let t (e : Fin 2) := p e ≫ (pre l).app C
  have hPoints (e : Fin 2) (x : (H : SSet.{u}) _⦋0⦌) :
      IsColimitDiagram (t e ≫ evalAtVertex x C) := by
    fin_cases e
    · exact (Category.assoc q _ _) ▸ hCospans x
    · change IsColimitDiagram ((r ≫ (pre l).app C) ≫ evalAtVertex x C)
      rw [Category.assoc, restrict_evalAtVertex]
      exact hR _
  have hColimT (e : Fin 2) : IsColimitDiagram (t e) :=
    (isColimitDiagram_functorSimplicialSet_iff (t e)
      (fun x ↦ ⟨t e ≫ evalAtVertex x C, (Category.assoc _ _ _).symm, hPoints e x⟩)).2 (hPoints e)
  have hbase (e : Fin 2) : d ≫ t e = d ≫ t 0 := by
    fin_cases e
    · rfl
    · change d ≫ r ≫ (pre l).app C = d ≫ q ≫ (pre l).app C
      rw [← Category.assoc d r, ← Category.assoc d q, hr]
  obtain ⟨F, hF⟩ := exists_coherentCylinder_of_colimitDiagrams
    (exists_functorColimit hColim) t hColimT (d ≫ t 0) hbase
  have hP (e : Fin 2) (x : P ⟶ R[K]) : IsLimitDiagram (secondSlice L[H] x ≫ uncurry (p e)) := by
    let v := (p e).app (op ⦋0⦌) (SSet.yonedaEquiv x)
    have hV : IsLimitDiagram (uncurry' ((SSet.unitHomEquiv D).symm v)) := by
      fin_cases e
      · exact hPullbacks _
      · exact hRPullbacks _
    have he := (coneVertex_eq_unit v).symm.trans (vertexCone_eq_slice (p e) x)
    exact he ▸ hV
  exact (isColimitDiagram_iff_of_areHomotopic (areHomotopic_of_limitingConeFamilies hPullback p hP F hF)).2 hRColim

set_option backward.isDefEq.respectTransparency false in
/-- The literal cocone of varying-base comparisons is colimiting on its
apex arrows. For a limit stage both outside diagrams can be constant.
For a successor stage this applies to the compact-stage comparison
cocone over the anchored presentation. -/
theorem isColimitDiagram_literal_varyingBase {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsFiltered K)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (q : R[K] ⟶ (ihom I).obj ((ihom L[H]).obj C))
    (hPullbacks : ∀ (i : Fin 2) (x : R[K] _⦋0⦌),
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm
        ((q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) x))))
    (hCospans : ∀ (i : Fin 2) (x : (H : SSet.{u}) _⦋0⦌),
      IsColimitDiagram (q ≫ arrowEndpoint ((ihom L[H]).obj C) i ≫
        (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex x C)) :
    IsColimitDiagram (pullbackComparisonCocone q) := by
  apply LocalEquivalences.colimit_of_arrowEndpoints
  intro i
  have h := isColimitDiagram_supplied_pullbackFamily hPullback hComm hK hFiltered hColim
    (q ≫ arrowEndpoint ((ihom L[H]).obj C) i) (hPullbacks i)
    (fun x ↦ by simpa only [Category.assoc] using hCospans i x)
  have hc := (isColimitDiagram_functorSimplicialSet_iff
    (q ≫ arrowEndpoint ((ihom L[H]).obj C) i)
    (fun y ↦ by
      obtain ⟨c, hc⟩ := hColim
        (simplicialRightConeDiagram.app K ≫ (q ≫ arrowEndpoint ((ihom L[H]).obj C) i) ≫ evalAtVertex y C)
      exact ⟨_, (simplicialUndercategoryVertexEquiv _ c).property,
        (isInfinityColimit_iff_isColimitDiagram _ _).1 hc⟩)).1 h pullbackConeApex
  simpa only [pullbackComparisonCocone, Category.assoc, TruncatedCoproductMorphisms.arrowEndpoint_map] using hc

private theorem simplicialJoinStdIso_point_edge_boundary (i : Fin 2) :
    simplicialJoinBifunctor.map (𝟙 (P : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  have hid : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (P : SSet.{u}) := stdSimplex.map_id _
  simpa only [hid, CosimplicialObject.δ, h] using
    simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem exists_joint_factorizationTriangle {C : SSet.{u}} (E : (I : SSet.{u}) ⟶ C)
    (t : Fin 3 → ((Δ[2] : SSet.{u}) ⟶ C))
    (ht : ∀ i, stdSimplex.δ (0 : Fin 3) ≫ t i = E) :
    ∃ (p : attachmentSourcePoints.{u} ⟶ C) (s : (I : SSet.{u}) ⟶ simplicialUndercategory p),
      s ≫ simplicialUndercategoryProjection p = E ∧
      (∀ (i : Fin 3) (j : Fin 2),
        presentationLeg ((simplicialUndercategoryHomEquiv p P (stdSimplex.δ j ≫ s)).val)
            (attachmentSourcePoint i) = stdSimplex.δ j.succ ≫ t i) ∧
      (∀ i, simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 I) ≫
        (simplicialUndercategoryHomEquiv p I s).val = (simplicialJoinStdIso 0 1).hom ≫ t i) := by
  let u (i : Fin 3) := (simplicialJoinStdIso.{u} 0 1).hom ≫ t i
  have hu (i : Fin 3) : simplicialJoinInr P I ≫ u i = E := by
    change (LeanFormalizations.Quasicategories.simplicialJoinInr P I ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom) ≫ t i = E
    rw [join_point_edge_inr, ht]
  let w (i : Fin 3) := (simplicialOvercategoryHomEquiv E P).symm ⟨u i, hu i⟩
  obtain ⟨W, hW⟩ := exists_threePointsDiagram w
  let f := (simplicialOvercategoryHomEquiv E attachmentSourcePoints W).val
  have hf := (simplicialOvercategoryHomEquiv E attachmentSourcePoints W).property
  have hf' (i : Fin 3) :
      simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 I) ≫ f = u i := by
    rw [← simplicialOvercategoryHomEquiv_naturality, hW]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryHomEquiv E P) ⟨u i, hu i⟩)
  let p := simplicialJoinInl attachmentSourcePoints I ≫ f
  let s := (simplicialUndercategoryHomEquiv p I).symm ⟨f, rfl⟩
  have hs : (simplicialUndercategoryHomEquiv p I s).val = f :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv p I) ⟨f, rfl⟩)
  refine ⟨p, s, ?_, ?_, fun i ↦ ?_⟩
  · rw [simplicialUndercategoryProjection_homEquiv, hs]
    exact hf
  · intro i j
    dsimp only [presentationLeg]
    rw [simplicialUndercategoryHomEquiv_naturality, hs]
    change (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 P) ≫
      simplicialJoinBifunctor.map (𝟙 attachmentSourcePoints ×ₘ stdSimplex.δ j) ≫ f = _
    have h : (attachmentSourcePoint i ×ₘ 𝟙 P) ≫ (𝟙 attachmentSourcePoints ×ₘ stdSimplex.δ j) =
        (𝟙 P ×ₘ stdSimplex.δ j) ≫ (attachmentSourcePoint i ×ₘ 𝟙 I) := by simp only [prod_comp, Category.comp_id, Category.id_comp]
    rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, hf']
    dsimp only [u]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), simplicialJoinStdIso_point_edge_boundary]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [hs]
    exact hf' i

set_option backward.isDefEq.respectTransparency false in
/-- The three actual compact-source arrows factor in one undercategory.
The family over the anchored presentation restricts at the apex to the
three original edges. -/
theorem exists_anchored_common_compact_factorization {K C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hSmall : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsKappaFiltered K κ)
    (c : R[K] ⟶ C) (hc : IsColimitDiagram c)
    {y : C _⦋0⦌} (hy : simplicialRightConePoint.app K ≫ c = SSet.const y)
    (x : Fin 3 → C _⦋0⦌) (hCompact : ∀ i, IsKappaCompactObject.{u,v,w} κ (x i))
    (g : ∀ i, C.Edge (x i) y) :
    ∃ (a : P ⟶ K) (p : attachmentSourcePoints.{u} ⟶ C),
      let T := simplicialUndercategory a
      let π := simplicialUndercategoryProjection a
      FunctorToTypes.Small.{w} T ∧ HigherToposTheory.IsKappaFiltered T κ ∧ IsCofinal π ∧
      ∃ Q : R[T] ⟶ simplicialUndercategory p,
        Q ≫ simplicialUndercategoryProjection p = simplicialRightConeFunctor.map π ≫ c ∧
        IsColimitDiagram (Q ≫ simplicialUndercategoryProjection p) ∧
        ∀ i, presentationLeg
          ((simplicialUndercategoryHomEquiv p P (simplicialRightConePoint.app T ≫ Q)).val)
          (attachmentSourcePoint i) = SSet.yonedaEquiv.symm (g i).edge := by
  let := hSmall
  obtain ⟨a, ha⟩ := exists_common_compact_factorization hFiltered c hc hy x hCompact g
  choose s t ht₂ ht₀ ht₁ using ha
  obtain ⟨p, F, hF, hLeg, _⟩ := exists_joint_factorizationTriangle (presentationLeg c a) t ht₀
  let j := simplicialJoinStdIso.{u} 0 0
  let A := j.hom ≫ F
  have hA : A ≫ simplicialUndercategoryProjection p = simplicialRightConeFunctor.map a ≫ c := by
    rw [show A = _ from rfl, Category.assoc, hF]
    exact j.hom_inv_id_assoc _
  obtain ⟨hT, hTf, hπ, Q, hQ, hQc, hTip⟩ :=
    exists_anchoredFactorization_cocone hSmall hFiltered a c hc p A hA
  refine ⟨a, p, hT, hTf, hπ, Q, hQ, hQc, fun i ↦ ?_⟩
  rw [hTip]
  change presentationLeg ((simplicialUndercategoryHomEquiv p P
    (simplicialJoinInr P P ≫ j.hom ≫ F)).val) (attachmentSourcePoint i) = _
  rw [← Category.assoc, show simplicialJoinInr P P ≫ j.hom = stdSimplex.δ (0 : Fin 2) from
    simplicialJoinStdIso_zero_zero_inr]
  exact (hLeg i 0).trans (ht₁ i)

private theorem secondSlice_uncurry_endpoint {A T C : SSet.{u}}
    (u : A ⟶ (ihom I).obj ((ihom T).obj C)) (i : Fin 2) (x : P ⟶ A) :
    secondSlice T x ≫ uncurry (u ≫ arrowEndpoint ((ihom T).obj C) i) =
      secondSlice T (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) x) ≫ uncurry (uncurry u) := by
  rw [← curry_uncurry u, curry_arrowEndpoint, curry_uncurry, uncurry_natural_left,
    ← Category.assoc, secondSlice_whiskerLeft]
  congr 2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A coherent family of cospan comparisons lifts to pullback comparisons
with the comparison at the terminal stage prescribed strictly. -/
theorem exists_literal_pullbackComparisonFamily {K C : SSet.{u}} [C.Quasicategory]
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (b : R[K] ⟶ (ihom I).obj ((ihom (H : SSet.{u})).obj C))
    (q : (I : SSet.{u}) ⟶ (ihom L[H]).obj C)
    (hq : ∀ i : Fin 2, IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q))
    (hTip : simplicialRightConePoint.app K ≫ b =
      functionSpaceDiagramPoint (q ≫ (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C)) :
    ∃ Q : R[K] ⟶ (ihom I).obj ((ihom L[H]).obj C),
      simplicialRightConePoint.app K ≫ Q = functionSpaceDiagramPoint q ∧
      Q ≫ (ihom I).map ((pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C) = b ∧
      ∀ (i : Fin 2) (x : R[K] _⦋0⦌), IsLimitDiagram (uncurry'
        ((SSet.unitHomEquiv _).symm ((Q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) x))) := by
  let D := (ihom L[(H : SSet.{u})]).obj C
  let l : (H : SSet.{u}) ⟶ L[H] := simplicialLeftConeDiagram.app _
  let j : P ⟶ R[K] := simplicialRightConePoint.app K
  let i := I ◁ j
  let : Mono j := LeanFormalizations.Quasicategories.mono_inr K P
  let : Mono i := whiskerLeft_mono I j
  let : InnerFibration horn22IsoNerveCospan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : (H : SSet.{u}).Quasicategory := quasicategory_of_innerFibration horn22IsoNerveCospan.{u}.hom
  let a := uncurry (uncurry (functionSpaceDiagramPoint q))
  have hAeq : a = (L[H] ◁ fst I (P : SSet.{u})) ≫ uncurry q := by
    dsimp only [a]
    have hz : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (P : SSet.{u}) ⟶ P) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h := uncurry_functionSpaceDiagramPoint q P
    rw [hz, Category.id_comp] at h
    rw [h, uncurry_natural_left]
  have ha (x : P ⟶ I ⊗ (P : SSet.{u})) : IsLimitDiagram (secondSlice L[H] x ≫ a) := by
    obtain ⟨e, he⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv (x ≫ fst I P))
    have hX : x ≫ fst I P = SSet.const (stdSimplex.obj₀Equiv.symm e) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, he]
    have hx := secondSlice_whiskerLeft (fst (I : SSet.{u}) P) x (T := L[(H : SSet.{u})])
    rw [hX] at hx
    rw [hAeq, ← Category.assoc]
    exact (congrArg (fun g ↦ IsLimitDiagram (g ≫ uncurry q)) hx).mpr (hq e)
  have hab : (l ▷ (I ⊗ P)) ≫ a = ((H : SSet.{u}) ◁ i) ≫ uncurry (uncurry b) := by
    have h : uncurry (functionSpaceDiagramPoint q) ≫ (pre l).app C = i ≫ uncurry b := by
      have he : functionSpaceDiagramPoint q ≫ (ihom I).map ((pre l).app C) =
          functionSpaceDiagramPoint (q ≫ (pre l).app C) := by
        apply SSet.yonedaEquiv.injective
        simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
          functionSpaceVertexEquiv_post q ((pre l).app C)
      have ht : j ≫ b = functionSpaceDiagramPoint (q ≫ (pre l).app C) := hTip
      rw [← uncurry_natural_right, he, ← ht, uncurry_natural_left]
    change (l ▷ (I ⊗ P)) ≫ uncurry (uncurry (functionSpaceDiagramPoint q)) = _
    rw [← uncurry_pre_app, h, uncurry_natural_left]
  obtain ⟨s, hs₀, hs₁, hs₂⟩ := lift_limitConeFamily i hPullback a (uncurry (uncurry b)) ha hab
  let Q := curry (curry s)
  have hQeq : uncurry (uncurry Q) = s := by rw [show Q = _ from rfl, uncurry_curry, uncurry_curry]
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, hQeq]
    exact hs₀
  · apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_pre_app, hQeq]
    exact hs₁
  · intro e z
    let x : P ⟶ R[K] := SSet.yonedaEquiv.symm z
    have hz : SSet.yonedaEquiv x = z := Equiv.apply_symm_apply _ _
    have h := vertexCone_eq_slice (Q ≫ arrowEndpoint D e) x
    rw [hz, coneVertex_eq_unit, secondSlice_uncurry_endpoint, hQeq] at h
    exact h.symm ▸ hs₂ _

private def legToSelfTime (l t s : Fin 2) : Fin 3 :=
  if l = 0 then s.castSucc else t.succ

private theorem legToSelfTime_mono : ∀ l l' t t' s s' : Fin 2,
    l ≤ l' → t ≤ t' → s ≤ s' → legToSelfTime l t s ≤ legToSelfTime l' t' s' := by decide

private def legToSelfClock : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ Δ[2] where
  app _ := ↾fun z ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun i ↦ legToSelfTime (stdSimplex.asOrderHom z.1.1 i) (stdSimplex.asOrderHom z.1.2 i)
        (stdSimplex.asOrderHom z.2 i),
      fun _ _ h ↦ legToSelfTime_mono _ _ _ _ _ _ ((stdSimplex.asOrderHom z.1.1).monotone h)
        ((stdSimplex.asOrderHom z.1.2).monotone h) ((stdSimplex.asOrderHom z.2).monotone h)⟩)
  naturality {_ _} _ := rfl

private theorem legToSelfClock_first :
    SSet.ι₀ ≫ legToSelfClock.{u} = centerLegTriangleMap := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change legToSelfTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i) 0 = centerTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i)
  rfl

private theorem legToSelfClock_last :
    SSet.ι₁ ≫ legToSelfClock.{u} = HigherToposTheory.minEdge ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change legToSelfTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i) 1 =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom (min (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i))
  generalize stdSimplex.asOrderHom z.1 i = l
  generalize stdSimplex.asOrderHom z.2 i = t
  fin_cases l <;> fin_cases t <;> decide

private theorem legToSelfClock_center :
    ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ legToSelfClock.{u} =
      fst (P ⊗ I) I ≫ snd P I ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  rfl

private abbrev legVertex (e : Fin 2) : (I : SSet.{u}) ⊗ I ⟶ (I ⊗ I) ⊗ I :=
  lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm e)) (fst I I)) (snd I I)

private theorem legToSelfClock_leaf_square :
    legVertex.{u} 0 ≫ legToSelfClock = snd I I ≫ stdSimplex.δ (2 : Fin 3) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change legToSelfTime 0 (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 i)
  generalize stdSimplex.asOrderHom z.2 i = s
  fin_cases s <;> rfl

private theorem legToSelfClock_center_square :
    legVertex.{u} 1 ≫ legToSelfClock = fst I I ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  rfl

private theorem isPullbackSquare_fst {C : SSet.{u}} [C.Quasicategory] (f : (I : SSet.{u}) ⟶ C) :
    IsPullbackSquare (fst I I ≫ f) := by
  let p := arrowEndpoint C 1
  let : InnerFibration p := arrowTarget_innerFibration
  let x := functionSpaceVertexEquiv _ _ f
  have h : uncurry (SSet.const x : (I : SSet.{u}) ⟶ _) = fst I I ≫ f := by
    have he : SSet.const x = stdSimplex.isTerminalObj₀.from I ≫ functionSpaceDiagramPoint f := by
      rw [show functionSpaceDiagramPoint f = SSet.const x from SSet.yonedaEquiv_symm_zero x, SSet.comp_const]
    rw [he]
    exact uncurry_functionSpaceDiagramPoint f I
  have hC : IsCartesianEdge p (SSet.const x : (I : SSet.{u}) ⟶ _) :=
    isPCartesianEdge_const p x
  have hSq := (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hC
  rwa [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, h] at hSq

private theorem isPullbackSquare_snd {C : SSet.{u}} [C.Quasicategory] (f : (I : SSet.{u}) ⟶ C) :
    IsPullbackSquare (snd I I ≫ f) := by
  apply (isPullbackSquare_swap _).1
  have he : (β_ I I).hom ≫ (snd I I ≫ f) = fst I I ≫ f := by
    simp [← Category.assoc]
  rw [he]
  exact isPullbackSquare_fst f

private theorem cospan_point_on_leg (b : (P : SSet.{u}) ⟶ H) :
    (∃ e : Fin 2, b = SSet.const (stdSimplex.obj₀Equiv.symm e) ≫ SSet.horn₂₂.ι₀₂) ∨
    (∃ e : Fin 2, b = SSet.const (stdSimplex.obj₀Equiv.symm e) ≫ SSet.horn₂₂.ι₁₂) := by
  have h := Types.eq_or_eq_of_isPushout (SSet.horn₂₂.isPushout.map (SSet.evaluation.{u}.obj (op ⦋0⦌)))
    (SSet.yonedaEquiv b)
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    left
    refine ⟨e, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact ha.symm
  · obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    right
    refine ⟨e, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact ha.symm

private theorem slice_natural_leg (k : (I : SSet.{u}) ⟶ H) (e : Fin 2) :
    firstSlice (SSet.const (stdSimplex.obj₀Equiv.symm e) ≫ k : P ⟶ H) (I ⊗ I) ≫
      (α_ (H : SSet.{u}) I I).inv = legVertex e ≫ ((k ▷ I) ▷ I) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The actual two triangles over the common base edge supply a square of
cospans. The comparison with the self-cospans is Cartesian at both leaves
and at the center, and retains both original cospan cylinders. -/
private theorem exists_stageCospanSquare {C : SSet.{u}} [C.Quasicategory]
    (f : (I : SSet.{u}) ⟶ C) (t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C)
    (ht₀ : stdSimplex.δ (0 : Fin 3) ≫ t₀ = f) (ht₁ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = f)
    (b : (H : SSet.{u}) ⊗ I ⟶ C)
    (hb₀ : (SSet.horn₂₂.ι₀₂ ▷ I) ≫ b = centerLegTriangleMap ≫ t₀)
    (hb₁ : (SSet.horn₂₂.ι₁₂ ▷ I) ≫ b = centerLegTriangleMap ≫ t₁) :
    ∃ F : (H : SSet.{u}) ⊗ (I ⊗ I) ⟶ C,
      ((H : SSet.{u}) ◁ SSet.ι₀) ≫ F = b ∧
      ((H : SSet.{u}) ◁ SSet.ι₁) ≫ F = DiagonalTransport.originalCospanPrism ≫ f ∧
      ∀ x : P ⟶ (H : SSet.{u}), IsPullbackSquare (firstSlice x (I ⊗ I) ≫ F) := by
  have hw : ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ (legToSelfClock ≫ t₀) =
      ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ (legToSelfClock ≫ t₁) := by
    simp only [← Category.assoc ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I), legToSelfClock_center,
      Category.assoc, ht₀, ht₁]
  obtain ⟨G, hG₀, hG₁⟩ := exists_cospanDoubleCylinder (legToSelfClock ≫ t₀) (legToSelfClock ≫ t₁) hw
  let F := (α_ (H : SSet.{u}) I I).inv ≫ G
  have hlo (k : (I : SSet.{u}) ⟶ H) :
      (k ▷ I) ≫ ((H : SSet.{u}) ◁ SSet.ι₀) ≫ (α_ (H : SSet.{u}) I I).inv =
        SSet.ι₀ ≫ ((k ▷ I) ▷ I) := rfl
  have hhi (k : (I : SSet.{u}) ⟶ H) :
      (k ▷ I) ≫ ((H : SSet.{u}) ◁ SSet.ι₁) ≫ (α_ (H : SSet.{u}) I I).inv =
        SSet.ι₁ ≫ ((k ▷ I) ▷ I) := rfl
  refine ⟨F, ?_, ?_, ?_⟩
  · apply cospanCylinder_hom_ext
    · dsimp only [F]
      simp only [reassoc_of% (hlo SSet.horn₂₂.ι₀₂), hG₀, reassoc_of% legToSelfClock_first, hb₀]
    · dsimp only [F]
      simp only [reassoc_of% (hlo SSet.horn₂₂.ι₁₂), hG₁, reassoc_of% legToSelfClock_first, hb₁]
  · apply cospanCylinder_hom_ext
    · dsimp only [F, DiagonalTransport.originalCospanPrism]
      simp only [Category.assoc, reassoc_of% (hhi SSet.horn₂₂.ι₀₂), hG₀,
        reassoc_of% legToSelfClock_last, ht₀]
      rw [← comp_whiskerRight_assoc, DiagonalTransport.originalCospanChart_first, id_whiskerRight,
        Category.id_comp]
    · dsimp only [F, DiagonalTransport.originalCospanPrism]
      simp only [Category.assoc, reassoc_of% (hhi SSet.horn₂₂.ι₁₂), hG₁,
        reassoc_of% legToSelfClock_last, ht₁]
      rw [← comp_whiskerRight_assoc, DiagonalTransport.originalCospanChart_second, id_whiskerRight,
        Category.id_comp]
  · intro x
    rcases cospan_point_on_leg x with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · dsimp only [F]
      rw [← Category.assoc, slice_natural_leg, Category.assoc, hG₀, ← Category.assoc]
      fin_cases e
      · change IsPullbackSquare ((legVertex 0 ≫ legToSelfClock) ≫ t₀)
        rw [legToSelfClock_leaf_square, Category.assoc]
        exact isPullbackSquare_snd _
      · change IsPullbackSquare ((legVertex 1 ≫ legToSelfClock) ≫ t₀)
        rw [legToSelfClock_center_square, Category.assoc, ht₀]
        exact isPullbackSquare_fst f
    · dsimp only [F]
      rw [← Category.assoc, slice_natural_leg, Category.assoc, hG₁, ← Category.assoc]
      fin_cases e
      · change IsPullbackSquare ((legVertex 0 ≫ legToSelfClock) ≫ t₁)
        rw [legToSelfClock_leaf_square, Category.assoc]
        exact isPullbackSquare_snd _
      · change IsPullbackSquare ((legVertex 1 ≫ legToSelfClock) ≫ t₁)
        rw [legToSelfClock_center_square, Category.assoc, ht₁]
        exact isPullbackSquare_fst f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
private theorem lift_limitConeEndpoints {K C T Z : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hLim : ∀ d : K ⟶ C, ∃ c, IsInfinityLimit d c)
    (j : (boundary 1 : SSet.{u}) ⟶ Z) [Mono j]
    (p : Fin 2 → (T ⟶ (ihom L[K]).obj C))
    (hp : ∀ (e : Fin 2) (x : P ⟶ T), IsLimitDiagram (secondSlice L[K] x ≫ uncurry (p e)))
    (F : Z ⟶ (ihom T).obj ((ihom K).obj C))
    (hF : ∀ e, bdEnd e ≫ j ≫ F =
      functionSpaceDiagramPoint (p e ≫ (pre (simplicialLeftConeDiagram.app K)).app C)) :
    ∃ G : L[K] ⊗ (T ⊗ Z) ⟶ C,
      (simplicialLeftConeDiagram.app K ▷ (T ⊗ Z)) ≫ G = uncurry (uncurry F) ∧
      (∀ e, (L[K] ◁ secondSlice T (bdEnd e ≫ j)) ≫ G = uncurry (p e)) ∧
      ∀ x : P ⟶ T ⊗ Z, IsLimitDiagram (secondSlice L[K] x ≫ G) := by
  let a := bdPair (functionSpaceDiagramPoint (p 0)) (functionSpaceDiagramPoint (p 1))
  let i := T ◁ j
  let d := simplicialLeftConeDiagram.app K
  let : Mono i := whiskerLeft_mono T j
  have ha' (e : Fin 2) : secondSlice T (bdEnd e) ≫ uncurry a = p e :=
    secondSlice_uncurry_of_point _ _ _ (bdPair_end (fun e ↦ functionSpaceDiagramPoint (p e)) e)
  have ha (x : P ⟶ T ⊗ Bdy) : IsLimitDiagram (secondSlice L[K] x ≫ uncurry (uncurry a)) := by
    obtain ⟨e, y, rfl⟩ := secondSlice_factor_boundary x
    rw [← secondSlice_whiskerLeft, Category.assoc, ← uncurry_natural_left, ha']
    exact hp e y
  have hab' : uncurry a ≫ (pre d).app C = i ≫ uncurry F := by
    have h : a ≫ (ihom T).map ((pre d).app C) = j ≫ F := by
      apply bdPair_eq
      intro e
      rw [← Category.assoc, ← Category.assoc, bdPair_end (fun e ↦ functionSpaceDiagramPoint (p e)),
        Category.assoc, hF]
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
        functionSpaceVertexEquiv_post (p e) ((pre d).app C)
    rw [← uncurry_natural_right, h, uncurry_natural_left]
  have hab : (d ▷ (T ⊗ Bdy)) ≫ uncurry (uncurry a) = (K ◁ i) ≫ uncurry (uncurry F) := by
    rw [← uncurry_pre_app, hab', uncurry_natural_left]
    rfl
  obtain ⟨G, hG, hB, hL⟩ := lift_limitConeFamily i hLim (uncurry (uncurry a)) (uncurry (uncurry F)) ha hab
  have hG' : i ≫ curry G = uncurry a := by
    apply uncurry_injective
    rwa [uncurry_natural_left, uncurry_curry]
  refine ⟨G, hB, ?_, hL⟩
  intro e
  have hEnd : secondSlice T (bdEnd e ≫ j) ≫ curry G = p e := by
    rw [← secondSlice_whiskerLeft, Category.assoc, show T ◁ j = i from rfl, hG', ha']
  have h := congrArg uncurry hEnd
  rwa [uncurry_natural_left, uncurry_curry] at h

private theorem endpoint_of_doubleCone {C : SSet.{u}}
    (G : L[H] ⊗ (I ⊗ I) ⟶ C) (j : (I : SSet.{u}) ⟶ I ⊗ I) :
    j ≫ stageApexSquare ((β_ (I ⊗ I) L[H]).hom ≫ G) =
      firstSlice (simplicialJoinInl (P : SSet.{u}) (H : SSet.{u})) I ≫ (L[H] ◁ j) ≫ G := by
  have h : j ≫ secondSlice (I ⊗ I) (simplicialJoinInl (P : SSet.{u}) (H : SSet.{u})) ≫
      (β_ (I ⊗ I) L[H]).hom =
      firstSlice (simplicialJoinInl (P : SSet.{u}) (H : SSet.{u})) I ≫ (L[H] ◁ j) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  rw [stageApexSquare]
  exact (Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) h).trans (Category.assoc _ _ _)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Compare the supplied compact-stage cospans and the self-cospans of
the base edge. The original comparison of pullbacks is literally the
pullback of the specified diagonal. -/
theorem exists_stagePullbackOfDiagonal {C : SSet.{u}} [C.Quasicategory]
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    {f d : (I : SSet.{u}) ⟶ C} {V : (I : SSet.{u}) ⟶ (ihom I).obj C}
    (hd : IsDiagonal f d V)
    (q : L[H] ⊗ I ⟶ C)
    (hq : ∀ x : (P : SSet.{u}) ⟶ I, IsLimitDiagram (secondSlice L[H] x ≫ q))
    (t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C)
    (ht₀ : stdSimplex.δ (0 : Fin 3) ≫ t₀ = f) (ht₁ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = f)
    (hLeg₀ : ((SSet.horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ q = centerLegTriangleMap ≫ t₀)
    (hLeg₁ : ((SSet.horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ q = centerLegTriangleMap ≫ t₁) :
    ∃ F : (I ⊗ I) ⊗ L[H] ⟶ C,
      (∀ x : P ⟶ I ⊗ I, IsLimitDiagram (firstSlice x L[H] ≫ F)) ∧
      (∀ x : P ⟶ (H : SSet.{u}), IsPullbackSquare
        (secondSlice (I ⊗ I) (x ≫ simplicialLeftConeDiagram.app _) ≫ F)) ∧
      SSet.ι₀ ≫ stageApexSquare F = firstSlice (simplicialJoinInl (P : SSet.{u}) (H : SSet.{u})) I ≫ q ∧
      SSet.ι₁ ≫ stageApexSquare F = d := by
  let l : (H : SSet.{u}) ⟶ L[H] := simplicialLeftConeDiagram.app _
  let : InnerFibration horn22IsoNerveCospan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : (H : SSet.{u}).Quasicategory := quasicategory_of_innerFibration horn22IsoNerveCospan.{u}.hom
  obtain ⟨Q, hQ₀, hQ₁, hQBase, hQApex, hQConst⟩ := DiagonalTransport.exists_diagonalConeCylinder hd
  let p : Fin 2 → ((I : SSet.{u}) ⟶ (ihom L[H]).obj C) := Fin.cases (curry q) (fun _ ↦ curry Q)
  have hP (e : Fin 2) (x : P ⟶ I) : IsLimitDiagram (secondSlice L[H] x ≫ uncurry (p e)) := by
    fin_cases e
    · change IsLimitDiagram (secondSlice L[H] x ≫ uncurry (curry q))
      rw [uncurry_curry]
      exact hq _
    · change IsLimitDiagram (secondSlice L[H] x ≫ uncurry (curry Q))
      rw [uncurry_curry]
      obtain ⟨e, he⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv x)
      have hx : x = SSet.const (stdSimplex.obj₀Equiv.symm e) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, he]
      rw [hx]
      fin_cases e
      · exact hQ₀.symm ▸ hQConst
      · exact hQ₁.symm ▸ hd.1
  obtain ⟨b, hb₀, hb₁, hB⟩ := exists_stageCospanSquare f t₀ t₁ ht₀ ht₁ ((l ▷ I) ≫ q)
    (by rwa [← comp_whiskerRight_assoc]) (by rwa [← comp_whiskerRight_assoc])
  let B := curry (curry b)
  let i : (boundary 1 : SSet.{u}) ⟶ I := (boundary 1).ι
  have hBun : uncurry (uncurry B) = b := by
    rw [show B = _ from rfl, uncurry_curry, uncurry_curry]
  have hBEnd (e : Fin 2) :
      bdEnd e ≫ i ≫ B = functionSpaceDiagramPoint (p e ≫ (pre l).app C) := by
    have h : ((H : SSet.{u}) ◁ secondSlice I (bdEnd e ≫ i)) ≫ b =
        uncurry (p e ≫ (pre l).app C) := by
      rw [show bdEnd e ≫ i = _ from bdEnd_ι e]
      fin_cases e
      · change ((H : SSet.{u}) ◁ SSet.ι₀) ≫ b = uncurry (curry q ≫ (pre l).app C)
        rw [uncurry_pre_app, uncurry_curry, hb₀]
      · change ((H : SSet.{u}) ◁ SSet.ι₁) ≫ b = uncurry (curry Q ≫ (pre l).app C)
        rw [uncurry_pre_app, uncurry_curry, hb₁]
        exact hQBase.symm
    have hpt : uncurry (functionSpaceDiagramPoint (p e ≫ (pre l).app C)) =
        fst I (P : SSet.{u}) ≫ (p e ≫ (pre l).app C) :=
      DiagonalTransport.uncurry_diagramPoint _
    have hf : fst I (P : SSet.{u}) ≫ secondSlice I (bdEnd e ≫ i) =
        I ◁ (bdEnd e ≫ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [secondSlice]
      · simp only [Category.assoc, secondSlice, lift_snd, whiskerLeft_snd]
        rw [← Category.assoc (fst I P), stdSimplex.isTerminalObj₀.hom_ext
          (fst I P ≫ stdSimplex.isTerminalObj₀.from I) (snd I P)]
    apply uncurry_injective
    apply uncurry_injective
    rw [← Category.assoc, uncurry_natural_left, hpt, uncurry_natural_left, uncurry_natural_left,
      hBun, ← hf, MonoidalCategory.whiskerLeft_comp, Category.assoc, h]

  obtain ⟨G, hGBase, hGEnd, hG⟩ := lift_limitConeEndpoints hPullback i p hP B hBEnd
  rw [hBun] at hGBase
  let F := (β_ (I ⊗ I) L[H]).hom ≫ G
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro a
    change IsLimitDiagram (firstSlice a L[H] ≫ (β_ (I ⊗ I) L[H]).hom ≫ G)
    rw [← Category.assoc]
    exact hG a
  · intro a
    have he : secondSlice (I ⊗ I) (a ≫ l) ≫ (β_ (I ⊗ I) L[H]).hom =
        firstSlice a (I ⊗ I) ≫ (l ▷ (I ⊗ I)) := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      rfl
    rw [show F = _ from rfl, ← Category.assoc, he, Category.assoc]
    exact (congrArg (fun g ↦ IsPullbackSquare (firstSlice a (I ⊗ I) ≫ g)) hGBase).mpr (hB a)
  · rw [show F = _ from rfl, endpoint_of_doubleCone]
    have h := hGEnd 0
    change (L[H] ◁ SSet.ι₀) ≫ G = uncurry (curry q) at h
    rw [h, uncurry_curry]
  · rw [show F = _ from rfl, endpoint_of_doubleCone]
    have h := hGEnd 1
    change (L[H] ◁ SSet.ι₁) ≫ G = uncurry (curry Q) at h
    rw [h, uncurry_curry]
    have he : firstSlice (simplicialJoinInl (P : SSet.{u}) (H : SSet.{u})) I =
        firstSlice (𝟙 (P : SSet.{u})) I ≫ (simplicialLeftConePoint.app (H : SSet.{u}) ▷ I) := rfl
    rw [he, Category.assoc, hQApex, ← Category.assoc]
    exact (congrArg (· ≫ d) (lift_snd _ _)).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- At a compact stage, the supplied comparison over an actual attachment
belongs to the strong saturation. Both legs can be specified by their
actual triangles over the pushout edge. -/
theorem compactStageComparison_mem_of_triangles {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    {S : Set (I ⟶ C)}
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ S d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g}) d)
    {U : (I : SSet.{u}) ⟶ (ihom I).obj C}
    (hU : IsColimitDiagram (arrowCoherentPushoutSquare U))
    (hu : CompactGenerators.{u,v,w} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 0)))
    (hStage : IsKappaCompactObject.{u,v,w} κ (endpoint (U ≫ arrowEndpoint C 0) 1))
    (q : L[H] ⊗ I ⟶ C)
    (hq : ∀ x : (P : SSet.{u}) ⟶ I, IsLimitDiagram (secondSlice L[H] x ≫ q))
    (t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C)
    (ht₀ : stdSimplex.δ (0 : Fin 3) ≫ t₀ = arrowAt U (stdSimplex.obj₀Equiv.symm 1))
    (ht₁ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = arrowAt U (stdSimplex.obj₀Equiv.symm 1))
    (hLeg₀ : ((SSet.horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ q = centerLegTriangleMap ≫ t₀)
    (hLeg₁ : ((SSet.horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ q = centerLegTriangleMap ≫ t₁) :
    firstSlice (simplicialJoinInl (P : SSet.{u}) (H : SSet.{u})) I ≫ q ∈
      strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g} := by
  let f := arrowAt U (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨square, hP, hRow, hCol⟩ := exists_pullbackSquare_two_legs hPullback f f rfl
  let V := curry square
  have hV : IsLimitDiagram (arrowCoherentSquare V) := by
    rwa [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, show V = _ from rfl, uncurry_curry]
  have hVRow : arrowAt V (stdSimplex.obj₀Equiv.symm 1) = f := by
    simpa only [V, arrowAt_curry, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hRow
  have hVCol : V ≫ arrowEndpoint C 1 = f := by rw [show V = curry square from rfl, curry_arrowEndpoint, hCol]
  obtain ⟨d, hd⟩ := exists_diagonal hV hVRow hVCol
  obtain ⟨F, hCones, hCospan, hCompare, hDiagonal⟩ :=
    exists_stagePullbackOfDiagonal hPullback hd q hq t₀ t₁ ht₀ ht₁ hLeg₀ hLeg₁
  rw [← hCompare]
  exact compactStageComparison_mem hC hCompact hStar hU hu hStage F hCones hCospan (hDiagonal.symm ▸ hd)

private theorem pullbackComparisonCocone_at {K C : SSet.{u}}
    (Q : K ⟶ (ihom I).obj ((ihom L[H]).obj C)) (x : K _⦋0⦌) :
    arrowAt (pullbackComparisonCocone Q) x = firstSlice tip[H] I ≫ uncurry (arrowAt Q x) := by
  let e := evalAtVertex pullbackConeApex C
  have h : arrowAt (pullbackComparisonCocone Q) x = arrowAt Q x ≫ e := by
    have hv := functionSpaceVertexEquiv_post (arrowAt Q x) e
    rw [DiagonalTransport.functionSpaceVertex_arrowVertex, DiagonalTransport.functionSpaceVertex_arrowVertex,
      arrowAt, arrowVertex_edgeOfArrowVertex] at hv
    exact (congrArg edgeOfArrowVertex hv).trans (edgeOfArrowVertex_arrowVertex _)
  rw [h, comp_evalAtVertex]
  have he : (SSet.const pullbackConeApex : (I : SSet.{u}) ⟶ L[H]) =
      stdSimplex.isTerminalObj₀.from I ≫ tip[H] := by
    have hTip : tip[H] = (SSet.const pullbackConeApex : (P : SSet.{u}) ⟶ L[H]) :=
      (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    rw [hTip]
    exact (SSet.comp_const _ _).symm
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a coherent family of attaching pushouts and their varying-base
pullback comparisons, the original comparison at the colimit stage is in
the strong saturation. The stage hypothesis specifies the actual pushout
and its two triangles at each vertex of this same family. -/
theorem mem_literal_varyingBase_of_compactStages {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} {S : Set (I ⟶ C)}
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ S d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g}) d)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsKappaFiltered K κ)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (Q : R[K] ⟶ (ihom I).obj ((ihom L[H]).obj C))
    (hPullbacks : ∀ (i : Fin 2) (x : R[K] _⦋0⦌),
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm
        ((Q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) x))))
    (hCospans : ∀ (i : Fin 2) (x : (H : SSet.{u}) _⦋0⦌),
      IsColimitDiagram (Q ≫ arrowEndpoint ((ihom L[H]).obj C) i ≫
        (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex x C))
    (hAttachments : ∀ x : K _⦋0⦌,
      let q := uncurry (arrowAt (simplicialRightConeDiagram.app K ≫ Q) x)
      ∃ (U : (I : SSet.{u}) ⟶ (ihom I).obj C) (t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C),
        IsColimitDiagram (arrowCoherentPushoutSquare U) ∧
        CompactGenerators.{u,v,w} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 0)) ∧
        IsKappaCompactObject.{u,v,w} κ (endpoint (U ≫ arrowEndpoint C 0) 1) ∧
        stdSimplex.δ (0 : Fin 3) ≫ t₀ = arrowAt U (stdSimplex.obj₀Equiv.symm 1) ∧
        stdSimplex.δ (0 : Fin 3) ≫ t₁ = arrowAt U (stdSimplex.obj₀Equiv.symm 1) ∧
        ((SSet.horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ q = centerLegTriangleMap ≫ t₀ ∧
        ((SSet.horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ q = centerLegTriangleMap ≫ t₁) :
    arrowAt (pullbackComparisonCocone Q) (simplicialRightConeVertex K) ∈
      strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g} := by
  refine mem_strongClosure_of_comparison_colimit hK _
    (isColimitDiagram_literal_varyingBase hPullback hComm hK (isFiltered_of_isKappaFiltered hFiltered)
      hColim Q hPullbacks hCospans) ?_
  intro x
  obtain ⟨U, t₀, t₁, hU, hu, hStage, ht₀, ht₁, hLeg₀, hLeg₁⟩ := hAttachments x
  let y := (simplicialRightConeDiagram.app K).app (op ⦋0⦌) x
  let q := arrowAt Q y
  change arrowAt (pullbackComparisonCocone Q) y ∈ _
  rw [pullbackComparisonCocone_at]
  have hq (z : (P : SSet.{u}) ⟶ I) : IsLimitDiagram (secondSlice L[H] z ≫ uncurry q) := by
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv z)
    have he := vertexCone_eq_slice q z
    rw [← hi, coneVertex_eq_unit] at he
    have hv : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        (Q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) y :=
      arrowAt_endpoint Q y i
    have hc := (congrArg (fun v ↦ uncurry' ((SSet.unitHomEquiv _).symm v)) hv).symm.trans he
    exact hc ▸ hPullbacks i y
  exact compactStageComparison_mem_of_triangles hPullback hC hCompact hStar hU hu hStage
    (uncurry q) hq t₀ t₁ ht₀ ht₁ hLeg₀ hLeg₁

set_option backward.isDefEq.respectTransparency false in
/-- Extend the jointly factored arrows along a coherent family of base
edges, with the original joint lift at the terminal stage prescribed.
The lifting square is the cartesian pushout product of the terminal-stage
inclusion with the initial endpoint, using the strict cap extension
in `LeanFormalizations.Quasicategories.LeftFibrationStrictCap`. -/
theorem exists_anchored_baseEdgeFamily {K A C : SSet.{u}} [C.Quasicategory]
    (p : A ⟶ C) (g : R[K] ⟶ simplicialUndercategory p)
    (B : R[K] ⊗ (I : SSet.{u}) ⟶ C)
    (s : (I : SSet.{u}) ⟶ simplicialUndercategory p)
    (hB : SSet.ι₀ ≫ B = g ≫ simplicialUndercategoryProjection p)
    (hs : stdSimplex.δ (1 : Fin 2) ≫ s = simplicialRightConePoint.app K ≫ g)
    (ht : firstSlice (simplicialRightConePoint.app K) I ≫ B = s ≫ simplicialUndercategoryProjection p) :
    ∃ G : R[K] ⊗ (I : SSet.{u}) ⟶ simplicialUndercategory p,
      SSet.ι₀ ≫ G = g ∧
      firstSlice (simplicialRightConePoint.app K) I ≫ G = s ∧
      G ≫ simplicialUndercategoryProjection p = B := by
  let t : P ⟶ R[K] := simplicialRightConePoint.app K
  let d := stdSimplex.δ (1 : Fin 2)
  let π := simplicialUndercategoryProjection p
  let : Mono t := LeanFormalizations.Quasicategories.mono_inr K P
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) t d
  let start := fst R[K] P ≫ g
  let side := snd (P : SSet.{u}) I ≫ s
  have w : (t ▷ P) ≫ start = (P ◁ d) ≫ side := by
    dsimp only [start, side, d]
    rw [whiskerRight_fst_assoc, whiskerLeft_snd_assoc, hs]
    rw [← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (fst P P) (snd P P)]
  let boundary := pp.isPushout.desc start side w
  have hSide : (t ▷ I) ≫ B = side ≫ π := by
    have h : (t ▷ I) = snd P I ≫ firstSlice t I := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [firstSlice, Category.assoc, whiskerRight_fst, lift_fst]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (snd P I ≫ stdSimplex.isTerminalObj₀.from I) (fst P I)]
      · simp [firstSlice]
    rw [h, Category.assoc, ht, ← Category.assoc]
  have sq : CommSq boundary pp.ι π B := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change start ≫ π = (R[K] ◁ d) ≫ B
      rw [show (R[K] ◁ d) = fst R[K] P ≫ SSet.ι₀ from initialEndpoint_whisker _, Category.assoc, Category.assoc, hB]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      exact hSide.symm⟩
  have hp := (isLeftFibration_iff_leftFibrations π).1 (isLeftFibration_simplicialUndercategoryProjection p)
  have hLift := leftAnodyneExtensions_cartesianPushoutProduct
    leftAnodyneExtensions_initialEndpoint pp π hp
  obtain ⟨fill⟩ := (hLift.sq_hasLift sq).exists_lift
  have hstart : (R[K] ◁ d) ≫ fill.l = start := by
    rw [show (R[K] ◁ d) = _ from pp.inl_ι.symm, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have hside : (t ▷ I) ≫ fill.l = side := by
    rw [show (t ▷ I) = _ from pp.inr_ι.symm, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]
  have h₀ : SSet.ι₀ ≫ fill.l = g := by
    rw [show (R[K] ◁ d) = fst R[K] P ≫ SSet.ι₀ from initialEndpoint_whisker _, Category.assoc] at hstart
    let sectionMap := secondSlice R[K] (𝟙 (P : SSet.{u}))
    have hsection : sectionMap ≫ fst R[K] P = 𝟙 _ := lift_fst _ _
    simpa only [start, ← Category.assoc, hsection, Category.id_comp] using congrArg (sectionMap ≫ ·) hstart
  have hT : firstSlice t I ≫ fill.l = s := by
    have he : firstSlice t I = (firstSlice (𝟙 (P : SSet.{u})) I ≫ (t ▷ I)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [firstSlice]
    rw [he, Category.assoc, hside, show side = _ from rfl, ← Category.assoc, lift_snd, Category.id_comp]
  exact ⟨fill.l, h₀, hT, fill.fac_right⟩

/-- The coherent arrows from a specified vertex in a common source
diagram, parametrized by the actual family of cocones. -/
abbrev jointSourceArrowFamily {A T C : SSet.{u}} {p : A ⟶ C}
    (x : P ⟶ A) (g : T ⟶ simplicialUndercategory p) : (I : SSet.{u}) ⊗ T ⟶ C :=
  cylinderToPrefixJoin T ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (x ×ₘ 𝟙 T) ≫
    (simplicialUndercategoryHomEquiv p T g).val

set_option backward.isDefEq.respectTransparency false in
theorem jointSourceArrowFamily_zero {A T C : SSet.{u}} {p : A ⟶ C}
    (x : P ⟶ A) (g : T ⟶ simplicialUndercategory p) :
    leftCylinderEndpoint 0 T ≫ jointSourceArrowFamily x g =
      stdSimplex.isTerminalObj₀.from T ≫ x ≫ p := by
  simp only [jointSourceArrowFamily, ← Category.assoc (leftCylinderEndpoint 0 T),
    leftCylinderEndpoint_zero_cylinderToPrefixJoin, Category.assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl P T),
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  have h := (simplicialUndercategoryHomEquiv p T g).property
  exact congrArg (fun m ↦ stdSimplex.isTerminalObj₀.from T ≫ x ≫ m) h

set_option backward.isDefEq.respectTransparency false in
theorem jointSourceArrowFamily_one {A T C : SSet.{u}} {p : A ⟶ C}
    (x : P ⟶ A) (g : T ⟶ simplicialUndercategory p) :
    leftCylinderEndpoint 1 T ≫ jointSourceArrowFamily x g = g ≫ simplicialUndercategoryProjection p := by
  simp only [jointSourceArrowFamily, ← Category.assoc (leftCylinderEndpoint 1 T),
    leftCylinderEndpoint_one_cylinderToPrefixJoin]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  exact (simplicialUndercategoryProjection_homEquiv p g).symm

set_option backward.isDefEq.respectTransparency false in
theorem jointSourceArrowFamily_natural {A T U C : SSet.{u}} {p : A ⟶ C}
    (x : P ⟶ A) (g : U ⟶ simplicialUndercategory p) (j : T ⟶ U) :
    (I ◁ j) ≫ jointSourceArrowFamily x g = jointSourceArrowFamily x (j ≫ g) := by
  simp only [jointSourceArrowFamily, ← Category.assoc (I ◁ j),
    cylinderToPrefixJoin_naturality, Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  let join := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  change cylinderToPrefixJoin T ≫ join.map _ ≫ join.map _ ≫ _ =
      cylinderToPrefixJoin T ≫ join.map _ ≫ join.map _ ≫ _
  simp only [← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderToPrefixJoin_interval :
    cylinderToPrefixJoin (I : SSet.{u}) ≫ (simplicialJoinStdIso 0 1).hom = centerLegTriangleMap := by
  change cylinderToPrefixJoin (I : SSet.{u}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom = _
  rw [cylinderToPrefixJoin_stdSimplex]
  simp only [cylinderToPrefixPointJoin, cylinderToJoinBlocks, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change cylinderOrdinalBlocks (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)
      (stdSimplex.asOrderHom z.1 i, stdSimplex.asOrderHom z.2 i) =
    centerTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i)
  generalize stdSimplex.asOrderHom z.1 i = a
  generalize stdSimplex.asOrderHom z.2 i = b
  fin_cases a <;> fin_cases b <;> rfl

/-- Join a fixed outside object to a moving base. The whole section over
the edge parameter supplies the original triangle. -/
theorem jointSourceArrowFamily_triangle {A T C : SSet.{u}} {p : A ⟶ C}
    (x : P ⟶ A) (g : T ⟶ simplicialUndercategory p) (j : (I : SSet.{u}) ⟶ T) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (0 : Fin 3) ≫ t = j ≫ g ≫ simplicialUndercategoryProjection p ∧
      (I ◁ j) ≫ jointSourceArrowFamily x g = centerLegTriangleMap ≫ t := by
  let f := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (x ×ₘ 𝟙 I) ≫ (simplicialUndercategoryHomEquiv p I (j ≫ g)).val
  let triangleChart := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1
  let t := triangleChart.inv ≫ f
  have h : jointSourceArrowFamily x (j ≫ g) = centerLegTriangleMap ≫ t := by
    dsimp only [jointSourceArrowFamily, t]
    rw [← cylinderToPrefixJoin_interval]
    change cylinderToPrefixJoin I ≫ f = (cylinderToPrefixJoin I ≫ triangleChart.hom) ≫ triangleChart.inv ≫ f
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨t, ?_, (jointSourceArrowFamily_natural x g j).trans h⟩
  have hδ : leftCylinderEndpoint 1 I ≫ centerLegTriangleMap = stdSimplex.δ (0 : Fin 3) :=
    centerLegTriangleMap_center
  rw [← hδ, Category.assoc, ← h, jointSourceArrowFamily_one, Category.assoc]

/-- Two arrows into the common base, from the same coherent undercategory
family, assemble into a literal cospan family. -/
theorem exists_jointSourceCospan {A T C : SSet.{u}} {p : A ⟶ C}
    (x y : P ⟶ A) (g : T ⟶ simplicialUndercategory p) :
    ∃ F : (H : SSet.{u}) ⊗ T ⟶ C,
      (SSet.horn₂₂.ι₀₂ ▷ T) ≫ F = jointSourceArrowFamily x g ∧
      (SSet.horn₂₂.ι₁₂ ▷ T) ≫ F = jointSourceArrowFamily y g := by
  let h := SSet.horn₂₂.isPushout.map (tensorRight T)
  have hw : (stdSimplex.δ (0 : Fin 2) ▷ T) ≫ jointSourceArrowFamily x g =
      (stdSimplex.δ (0 : Fin 2) ▷ T) ≫ jointSourceArrowFamily y g := by
    have he : (stdSimplex.δ (0 : Fin 2) ▷ T) = snd P T ≫ leftCylinderEndpoint 1 T := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    rw [he, Category.assoc, Category.assoc, jointSourceArrowFamily_one, jointSourceArrowFamily_one]
  exact ⟨h.desc _ _ hw, h.inl_desc _ _ _, h.inr_desc _ _ _⟩

local notation "S" => Λ[2, 0]

/-- In the original span chart, this is the unaltered lower pushout edge. -/
abbrev attachmentBaseLeg : (I : SSet.{u}) ⟶ R[(S : SSet.{u})] :=
  stdSimplex.δ (0 : Fin 3) ≫ spanCoconeTriangle horn₂₀.ι₀₂

set_option backward.isDefEq.respectTransparency false in
private theorem attachmentBaseLeg_chart :
    attachmentBaseLeg.{u} ≫ pushoutChart.hom = SSet.ι₁ := by
  rw [attachmentBaseLeg, Category.assoc, spanCoconeTriangle_chart_second]
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro e
  fin_cases e <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem attachmentBaseLeg_source :
    stdSimplex.δ (1 : Fin 2) ≫ attachmentBaseLeg.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app (S : SSet.{u}) := by
  apply (cancel_mono pushoutChart.hom).1
  have h : (horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app (S : SSet.{u})) ≫ pushoutChart.hom =
      leftCylinderEndpoint 0 I := spanBase_chart_second
  have hleft : (stdSimplex.δ (1 : Fin 2) ≫ attachmentBaseLeg.{u}) ≫ pushoutChart.hom =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ :=
    (Category.assoc _ _ _).trans (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) attachmentBaseLeg_chart)
  have hright : (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫
      simplicialRightConeDiagram.app (S : SSet.{u})) ≫ pushoutChart.hom =
      stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 0 I :=
    (Category.assoc _ _ _).trans (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) h)
  rw [hleft, hright]
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem attachmentBaseLeg_target :
    stdSimplex.δ (0 : Fin 2) ≫ attachmentBaseLeg.{u} =
      simplicialRightConePoint.app (S : SSet.{u}) := by
  apply (cancel_mono pushoutChart.hom).1
  rw [Category.assoc, attachmentBaseLeg_chart, pushoutChart_tip]

set_option backward.isDefEq.respectTransparency false in
/-- The span family formed by a coherent family of attaching arrows and a
fixed generating edge retains the originally supplied span at the apex. -/
theorem exists_attachmentSpanFamily {K C : SSet.{u}}
    (u : (I : SSet.{u}) ⟶ C) (a : (I : SSet.{u}) ⊗ R[K] ⟶ C) (s : (S : SSet.{u}) ⟶ C)
    (hSource : leftCylinderEndpoint 0 R[K] ≫ a =
      stdSimplex.isTerminalObj₀.from R[K] ≫ stdSimplex.δ (1 : Fin 2) ≫ u)
    (hu : horn₂₀.ι₀₁ ≫ s = u)
    (ha : secondSlice I (simplicialRightConePoint.app K) ≫ a = horn₂₀.ι₀₂ ≫ s) :
    ∃ F : (S : SSet.{u}) ⊗ R[K] ⟶ C,
      (horn₂₀.ι₀₁ ▷ R[K]) ≫ F = fst I R[K] ≫ u ∧
      (horn₂₀.ι₀₂ ▷ R[K]) ≫ F = a ∧
      secondSlice (S : SSet.{u}) (simplicialRightConePoint.app K) ≫ F = s := by
  let p := SSet.horn₂₀.isPushout.map (tensorRight R[K])
  have he : (stdSimplex.δ (1 : Fin 2) ▷ R[K]) = snd P R[K] ≫ leftCylinderEndpoint 0 R[K] := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  have hw : (stdSimplex.δ (1 : Fin 2) ▷ R[K]) ≫ (fst I R[K] ≫ u) =
      (stdSimplex.δ (1 : Fin 2) ▷ R[K]) ≫ a := by
    rw [he, Category.assoc, Category.assoc, hSource]
    have h : snd P R[K] ≫ leftCylinderEndpoint 0 R[K] ≫ fst I R[K] =
        snd P R[K] ≫ stdSimplex.isTerminalObj₀.from R[K] ≫ stdSimplex.δ (1 : Fin 2) := by
      simp only [leftCylinderEndpoint, lift_fst, stdSimplex.δ_one_eq_const, SSet.comp_const]
    simpa only [Category.assoc] using congrArg (· ≫ u) h
  let F := p.desc (fst I R[K] ≫ u) a hw
  have h₀ : (horn₂₀.ι₀₁ ▷ R[K]) ≫ F = fst I R[K] ≫ u := p.inl_desc _ _ hw
  have h₁ : (horn₂₀.ι₀₂ ▷ R[K]) ≫ F = a := p.inr_desc _ _ hw
  refine ⟨F, h₀, h₁, SSet.horn₂₀.isPushout.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, ← secondSlice_whiskerRight, Category.assoc, h₀, hu.symm]
    simp [secondSlice]
  · rw [← Category.assoc, ← secondSlice_whiskerRight, Category.assoc, h₁, ha]

set_option backward.isDefEq.respectTransparency false in
/-- Recast an actual pushout cone as the Book's coherent pushout square,
retaining the original generator and lower edge. -/
theorem exists_pushoutSquare_from_attachmentCocone {C : SSet.{u}}
    (c : R[(S : SSet.{u})] ⟶ C) :
    ∃ U : (I : SSet.{u}) ⟶ (ihom I).obj C,
      arrowCoherentPushoutSquare U = c ∧
      arrowAt U (stdSimplex.obj₀Equiv.symm 0) =
        horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ c ∧
      arrowAt U (stdSimplex.obj₀Equiv.symm 1) = attachmentBaseLeg ≫ c ∧
      endpoint (U ≫ arrowEndpoint C 0) 1 =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _ ≫ c) := by
  let U := curry (pushoutChart.inv ≫ c)
  have hU : arrowCoherentPushoutSquare U = c := by
    rw [← pushoutChart_uncurry, show U = _ from rfl, uncurry_curry, Iso.hom_inv_id_assoc]
  have hGen : arrowAt U (stdSimplex.obj₀Equiv.symm 0) = SSet.ι₀ ≫ pushoutChart.inv ≫ c := by
    rw [show U = _ from rfl, arrowAt_curry, ite_eq_left rfl]
  have hBase : arrowAt U (stdSimplex.obj₀Equiv.symm 1) = SSet.ι₁ ≫ pushoutChart.inv ≫ c := by
    rw [show U = _ from rfl, arrowAt_curry, ite_eq_right (by decide)]
  have hLower : arrowAt U (stdSimplex.obj₀Equiv.symm 1) = attachmentBaseLeg ≫ c := by
    rw [hBase, ← attachmentBaseLeg_chart, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨U, hU, ?_, hLower, ?_⟩
  · rw [hGen, ← spanBase_chart_first, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
    rfl
  · have h : endpoint (arrowAt U (stdSimplex.obj₀Equiv.symm 1)) 0 =
        endpoint (U ≫ arrowEndpoint C 0) 1 :=
      arrowAt_endpoint U (stdSimplex.obj₀Equiv.symm 1) 0
    rw [← h, hLower]
    change (attachmentBaseLeg ≫ c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [← show SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm 0 from
      (yonedaEquiv_endpointFace 1), ← SSet.yonedaEquiv_comp, ← Category.assoc,
      attachmentBaseLeg_source, Category.assoc, Category.assoc]
    rfl

/-- The coherent attaching pushouts over the anchored compact presentation,
including the supplied pushout over the original colimit base. -/
theorem exists_anchoredAttachmentPushoutFamily {K A C : SSet.{u}} [C.Quasicategory]
    (hPushout : ∀ d : (S : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    {p : A ⟶ C} (x : P ⟶ A) (g : R[K] ⟶ simplicialUndercategory p) (u : (I : SSet.{u}) ⟶ C)
    (hu : x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ u)
    (c : R[(S : SSet.{u})] ⟶ C) (hc : IsColimitDiagram c)
    (hGen : horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ c = u)
    (hAttach : secondSlice I (simplicialRightConePoint.app K) ≫ jointSourceArrowFamily x g =
      horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _ ≫ c) :
    ∃ F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C,
      secondSlice R[(S : SSet.{u})] (simplicialRightConePoint.app K) ≫ F = c ∧
      (((horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _) : (I : SSet.{u}) ⟶ R[(S : SSet.{u})]) ▷ R[K]) ≫
        F = fst I R[K] ≫ u ∧
      (((horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _) : (I : SSet.{u}) ⟶ R[(S : SSet.{u})]) ▷ R[K]) ≫
        F = jointSourceArrowFamily x g ∧
      ∀ a : P ⟶ R[K], IsColimitDiagram (secondSlice R[(S : SSet.{u})] a ≫ F) := by
  let l := simplicialRightConeDiagram.app (S : SSet.{u})
  obtain ⟨b, hb₀, hb₁, hbTip⟩ := exists_attachmentSpanFamily u (jointSourceArrowFamily x g) (l ≫ c)
    (by rw [jointSourceArrowFamily_zero, hu]) (show horn₂₀.ι₀₁ ≫ l ≫ c = u from hGen)
    (show secondSlice I (simplicialRightConePoint.app K) ≫ jointSourceArrowFamily x g =
      horn₂₀.ι₀₂ ≫ l ≫ c from hAttach)
  have hTip : simplicialRightConePoint.app K ≫ curry b = functionSpaceDiagramPoint (l ≫ c) := by
    apply uncurry_injective
    have h1 : (S : SSet.{u}) ◁ simplicialRightConePoint.app K =
        fst (S : SSet.{u}) P ≫ secondSlice (S : SSet.{u}) (simplicialRightConePoint.app K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [secondSlice]
      · simp only [secondSlice, Category.assoc, whiskerLeft_snd, lift_snd]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (fst (S : SSet.{u}) P ≫ stdSimplex.isTerminalObj₀.from (S : SSet.{u})) (snd (S : SSet.{u}) P)]
        rfl
    rw [uncurry_natural_left, uncurry_curry, DiagonalTransport.uncurry_diagramPoint, h1, Category.assoc, hbTip]
  obtain ⟨q, hqTip, hqBase, hq⟩ := exists_pushoutCoconeFamily hPushout (curry b) c hc hTip
  have hBase : (l ▷ R[K]) ≫ uncurry q = b := by
    rw [← uncurry_pre_app, hqBase, uncurry_curry]
  refine ⟨uncurry q, secondSlice_uncurry_of_point _ _ _ hqTip, ?_, ?_, fun a ↦ ?_⟩
  · change ((horn₂₀.ι₀₁ ≫ l) ▷ R[K]) ≫ uncurry q = _
    rwa [comp_whiskerRight_assoc, hBase]
  · change ((horn₂₀.ι₀₂ ≫ l) ▷ R[K]) ≫ uncurry q = _
    rwa [comp_whiskerRight_assoc, hBase]
  · exact (vertexCone_eq_slice q a) ▸ hq (SSet.yonedaEquiv a)

private theorem firstSlice_whiskerRight {A B T : SSet.{u}} (k : A ⟶ B) (v : P ⟶ A) :
    firstSlice v T ≫ (k ▷ T) = firstSlice (v ≫ k) T := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [firstSlice]

private theorem firstSlice_comp {A B T C : SSet.{u}} (k : A ⟶ B) (v : P ⟶ A) (F : B ⊗ T ⟶ C) :
    firstSlice (v ≫ k) T ≫ F = firstSlice v T ≫ (k ▷ T) ≫ F :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (firstSlice_whiskerRight k v))).symm

private theorem span_point_on_leg (b : (P : SSet.{u}) ⟶ S) :
    (∃ e : Fin 2, b = SSet.const (stdSimplex.obj₀Equiv.symm e) ≫ SSet.horn₂₀.ι₀₁) ∨
    (∃ e : Fin 2, b = SSet.const (stdSimplex.obj₀Equiv.symm e) ≫ SSet.horn₂₀.ι₀₂) := by
  have h := Types.eq_or_eq_of_isPushout (SSet.horn₂₀.isPushout.map (SSet.evaluation.{u}.obj (op ⦋0⦌)))
    (SSet.yonedaEquiv b)
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    left
    refine ⟨e, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact ha.symm
  · obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    right
    refine ⟨e, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact ha.symm

private theorem isColimitDiagram_constantPoint {K C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsFiltered K) (v : (P : SSet.{u}) ⟶ C) :
    IsColimitDiagram (stdSimplex.isTerminalObj₀.from R[K] ≫ v) := by
  rw [show v = SSet.const (SSet.yonedaEquiv v) from
    (Equiv.symm_apply_apply SSet.yonedaEquiv v).symm.trans (SSet.yonedaEquiv_symm_zero _)]
  exact isColimitDiagram_constant_at_filtered_limit hK (SSet.yonedaEquiv v)

set_option backward.isDefEq.respectTransparency false in
private theorem pointwise_attachmentSpans_colimit {K A C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsFiltered K) {p : A ⟶ C} (x : P ⟶ A)
    (g : R[K] ⟶ simplicialUndercategory p)
    (hg : IsColimitDiagram (g ≫ simplicialUndercategoryProjection p))
    (f : (I : SSet.{u}) ⟶ C) (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C)
    (hF₀ : ((horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _) ▷ R[K]) ≫ F =
      fst I R[K] ≫ f)
    (hF₁ : ((horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _) ▷ R[K]) ≫ F =
      jointSourceArrowFamily x g) (y : P ⟶ (S : SSet.{u})) :
    IsColimitDiagram (firstSlice (y ≫ simplicialRightConeDiagram.app _) R[K] ≫ F) := by
  let l : (S : SSet.{u}) ⟶ R[S] := simplicialRightConeDiagram.app _
  change IsColimitDiagram (firstSlice (y ≫ l) R[K] ≫ F)
  rcases span_point_on_leg y with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · have h : ((horn₂₀.ι₀₁ ≫ l) ▷ R[K]) ≫ F = fst I R[K] ≫ f := hF₀
    have he := firstSlice_comp (horn₂₀.ι₀₁ ≫ l) (SSet.const (stdSimplex.obj₀Equiv.symm e) : P ⟶ I) F
    rw [h] at he
    rw [Category.assoc, he]
    change IsColimitDiagram (leftCylinderEndpoint e R[K] ≫ fst I R[K] ≫ f)
    rw [leftCylinderEndpoint, lift_fst_assoc, SSet.const_comp]
    exact isColimitDiagram_const_of_isWeaklyContractible (C := C) hK.isWeaklyContractible (endpoint f e)
  · have h : ((horn₂₀.ι₀₂ ≫ l) ▷ R[K]) ≫ F = jointSourceArrowFamily x g := hF₁
    have he := firstSlice_comp (horn₂₀.ι₀₂ ≫ l) (SSet.const (stdSimplex.obj₀Equiv.symm e) : P ⟶ I) F
    rw [h] at he
    rw [Category.assoc, he]
    change IsColimitDiagram (leftCylinderEndpoint e R[K] ≫ jointSourceArrowFamily x g)
    fin_cases e
    · change IsColimitDiagram (leftCylinderEndpoint 0 R[K] ≫ jointSourceArrowFamily x g)
      exact (jointSourceArrowFamily_zero x g).symm ▸ isColimitDiagram_constantPoint hK (x ≫ p)
    · change IsColimitDiagram (leftCylinderEndpoint 1 R[K] ≫ jointSourceArrowFamily x g)
      exact (jointSourceArrowFamily_one x g).symm ▸ hg

/-- The edge in each member of the family that changes the base of the
pullback, evaluated at its actual source and target. -/
abbrev attachmentBaseEdgeFamily {K C : SSet.{u}} (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C) :
    R[K] ⊗ (I : SSet.{u}) ⟶ C :=
  (β_ R[K] I).hom ≫ (attachmentBaseLeg ▷ R[K]) ≫ F

private theorem attachmentBaseEdgeFamily_zero {K A C : SSet.{u}} {p : A ⟶ C}
    (x : P ⟶ A) (g : R[K] ⟶ simplicialUndercategory p)
    (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C)
    (hF : ((horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _) ▷ R[K]) ≫ F = jointSourceArrowFamily x g) :
    SSet.ι₀ ≫ attachmentBaseEdgeFamily F = g ≫ simplicialUndercategoryProjection p := by
  have he : leftCylinderEndpoint 0 R[K] = firstSlice (stdSimplex.δ (1 : Fin 2)) R[K] := by
    simp [firstSlice, leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  rw [attachmentBaseEdgeFamily, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
    he, ← firstSlice_comp, attachmentBaseLeg_source, firstSlice_comp]
  have hF' : ((horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app (S : SSet.{u})) ▷ R[K]) ≫ F =
      jointSourceArrowFamily x g := hF
  rw [hF']
  have he' : firstSlice (stdSimplex.δ (0 : Fin 2)) R[K] = leftCylinderEndpoint 1 R[K] := by
    simp [firstSlice, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
  rw [he', jointSourceArrowFamily_one]

private theorem attachmentBaseEdgeFamily_one {K C : SSet.{u}} (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C) :
    SSet.ι₁ ≫ attachmentBaseEdgeFamily F =
      firstSlice (simplicialRightConePoint.app (S : SSet.{u})) R[K] ≫ F := by
  have he : leftCylinderEndpoint 1 R[K] = firstSlice (stdSimplex.δ (0 : Fin 2)) R[K] := by
    simp [firstSlice, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
  rw [attachmentBaseEdgeFamily, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, he,
    ← firstSlice_comp, attachmentBaseLeg_target]

private theorem attachmentBaseEdgeFamily_tip {K C : SSet.{u}}
    (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C) (c : R[(S : SSet.{u})] ⟶ C)
    (hTip : secondSlice R[(S : SSet.{u})] (simplicialRightConePoint.app K) ≫ F = c) :
    firstSlice (simplicialRightConePoint.app K) I ≫ attachmentBaseEdgeFamily F = attachmentBaseLeg ≫ c := by
  have h : firstSlice (simplicialRightConePoint.app K) I ≫ (β_ R[K] I).hom =
      secondSlice I (simplicialRightConePoint.app K) := rfl
  rw [attachmentBaseEdgeFamily, ← Category.assoc, h, ← Category.assoc, secondSlice_whiskerRight,
    Category.assoc, hTip]

set_option backward.isDefEq.respectTransparency false in
private theorem jointSourceCospan_cocone {K A C : SSet.{u}} [C.Quasicategory]
    (hK : HigherToposTheory.IsFiltered K) {p : A ⟶ C} (x y : P ⟶ A)
    (g : R[K] ⊗ I ⟶ simplicialUndercategory p)
    (hg : ∀ e : Fin 2, IsColimitDiagram
      (lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e)) ≫ g ≫ simplicialUndercategoryProjection p))
    (F : (H : SSet.{u}) ⊗ (R[K] ⊗ I) ⟶ C)
    (hF₀ : (horn₂₂.ι₀₂ ▷ (R[K] ⊗ I)) ≫ F = jointSourceArrowFamily x g)
    (hF₁ : (horn₂₂.ι₁₂ ▷ (R[K] ⊗ I)) ≫ F = jointSourceArrowFamily y g) :
    ∀ (e : Fin 2) (w : P ⟶ (H : SSet.{u})), IsColimitDiagram
      (lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e)) ≫ firstSlice w (R[K] ⊗ I) ≫ F) := by
  intro e w
  rcases cospan_point_on_leg w with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [firstSlice_comp, hF₀]
    change IsColimitDiagram (_ ≫ leftCylinderEndpoint i (R[K] ⊗ I) ≫ jointSourceArrowFamily x g)
    fin_cases i
    · change IsColimitDiagram (_ ≫ leftCylinderEndpoint 0 (R[K] ⊗ I) ≫ jointSourceArrowFamily x g)
      rw [jointSourceArrowFamily_zero]
      have hpt : lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e)) ≫
          stdSimplex.isTerminalObj₀.from (R[K] ⊗ I) = stdSimplex.isTerminalObj₀.from R[K] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e))), hpt]
      exact isColimitDiagram_constantPoint hK (x ≫ p)
    · change IsColimitDiagram (_ ≫ leftCylinderEndpoint 1 (R[K] ⊗ I) ≫ jointSourceArrowFamily x g)
      rw [jointSourceArrowFamily_one]
      exact hg e
  · rw [firstSlice_comp, hF₁]
    change IsColimitDiagram (_ ≫ leftCylinderEndpoint i (R[K] ⊗ I) ≫ jointSourceArrowFamily y g)
    fin_cases i
    · change IsColimitDiagram (_ ≫ leftCylinderEndpoint 0 (R[K] ⊗ I) ≫ jointSourceArrowFamily y g)
      rw [jointSourceArrowFamily_zero]
      have hpt : lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e)) ≫
          stdSimplex.isTerminalObj₀.from (R[K] ⊗ I) = stdSimplex.isTerminalObj₀.from R[K] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e))), hpt]
      exact isColimitDiagram_constantPoint hK (y ≫ p)
    · change IsColimitDiagram (_ ≫ leftCylinderEndpoint 1 (R[K] ⊗ I) ≫ jointSourceArrowFamily y g)
      rw [jointSourceArrowFamily_one]
      exact hg e

private abbrev cospanComparisonFamily {T C : SSet.{u}}
    (F : (H : SSet.{u}) ⊗ (T ⊗ I) ⟶ C) : T ⟶ (ihom I).obj ((ihom (H : SSet.{u})).obj C) :=
  curry (curry (((H : SSet.{u}) ◁ (β_ I T).hom) ≫ F))

private theorem cospanComparisonFamily_at {T C : SSet.{u}}
    (F : (H : SSet.{u}) ⊗ (T ⊗ I) ⟶ C) (a : P ⟶ T) :
    uncurry ((functionSpaceVertexEquiv I _).symm
      ((cospanComparisonFamily F).app (op ⦋0⦌) (SSet.yonedaEquiv a))) =
      ((H : SSet.{u}) ◁ firstSlice a I) ≫ F := by
  rw [vertexCone_eq_slice]
  dsimp only [cospanComparisonFamily]
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← whiskerLeft_comp]
  rfl

private theorem cospanComparisonFamily_eval {T C : SSet.{u}}
    (F : (H : SSet.{u}) ⊗ (T ⊗ I) ⟶ C) (i : Fin 2) (a : (H : SSet.{u}) _⦋0⦌) :
    cospanComparisonFamily F ≫ arrowEndpoint ((ihom (H : SSet.{u})).obj C) i ≫ evalAtVertex a C =
      lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ firstSlice (SSet.yonedaEquiv.symm a) (T ⊗ I) ≫ F := by
  dsimp only [cospanComparisonFamily]
  rw [← Category.assoc, curry_arrowEndpoint, comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
  simp only [← Category.assoc]
  congr 1

private theorem arrowAt_map_family {T D E : SSet.{u}}
    (q : T ⟶ (ihom I).obj D) (f : D ⟶ E) (x : T _⦋0⦌) :
    arrowAt (q ≫ (ihom I).map f) x = arrowAt q x ≫ f := by
  have hv := functionSpaceVertexEquiv_post (arrowAt q x) f
  rw [DiagonalTransport.functionSpaceVertex_arrowVertex, DiagonalTransport.functionSpaceVertex_arrowVertex,
    arrowAt, arrowVertex_edgeOfArrowVertex] at hv
  exact (congrArg edgeOfArrowVertex hv).trans (edgeOfArrowVertex_arrowVertex _)

private theorem arrowAt_cospanComparisonFamily {T C : SSet.{u}}
    (F : (H : SSet.{u}) ⊗ (T ⊗ I) ⟶ C) (a : P ⟶ T) :
    uncurry (arrowAt (cospanComparisonFamily F) (SSet.yonedaEquiv a)) =
      ((H : SSet.{u}) ◁ firstSlice a I) ≫ F := by
  have h (v : ((ihom I).obj ((ihom (H : SSet.{u})).obj C)) _⦋0⦌) :
      edgeOfArrowVertex v = (functionSpaceVertexEquiv _ _).symm v := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [DiagonalTransport.functionSpaceVertex_arrowVertex, arrowVertex_edgeOfArrowVertex, Equiv.apply_symm_apply]
  rw [arrowAt, h]
  exact cospanComparisonFamily_at F a

set_option backward.isDefEq.respectTransparency false in
private theorem cospanComparisonFamily_prescribed {T C : SSet.{u}}
    (F : (H : SSet.{u}) ⊗ (T ⊗ I) ⟶ C) (a : P ⟶ T)
    (q : I ⟶ (ihom (H : SSet.{u})).obj C)
    (hq : ((H : SSet.{u}) ◁ firstSlice a I) ≫ F = uncurry q) :
    a ≫ cospanComparisonFamily F = functionSpaceDiagramPoint q := by
  apply SSet.yonedaEquiv.injective
  apply (functionSpaceVertexEquiv I ((ihom (H : SSet.{u})).obj C)).symm.injective
  apply uncurry_injective
  rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (functionSpaceDiagramPoint q) =
    functionSpaceVertexEquiv _ _ q from Equiv.apply_symm_apply _ _, Equiv.symm_apply_apply]
  exact (cospanComparisonFamily_at F a).trans hq

private theorem jointSourceCospan_prescribed {T A C : SSet.{u}} {p : A ⟶ C}
    (x y : P ⟶ A) (g : T ⊗ I ⟶ simplicialUndercategory p)
    (F : (H : SSet.{u}) ⊗ (T ⊗ I) ⟶ C)
    (hF₀ : (horn₂₂.ι₀₂ ▷ (T ⊗ I)) ≫ F = jointSourceArrowFamily x g)
    (hF₁ : (horn₂₂.ι₁₂ ▷ (T ⊗ I)) ≫ F = jointSourceArrowFamily y g)
    (a : P ⟶ T) (s : I ⟶ simplicialUndercategory p) (hs : firstSlice a I ≫ g = s)
    (q : (H : SSet.{u}) ⊗ I ⟶ C) (hq₀ : (horn₂₂.ι₀₂ ▷ I) ≫ q = jointSourceArrowFamily x s)
    (hq₁ : (horn₂₂.ι₁₂ ▷ I) ≫ q = jointSourceArrowFamily y s) :
    ((H : SSet.{u}) ◁ firstSlice a I) ≫ F = q := by
  have h (k : (I : SSet.{u}) ⟶ H) :
      (k ▷ I) ≫ ((H : SSet.{u}) ◁ firstSlice a I) =
      (I ◁ firstSlice a I) ≫ (k ▷ (T ⊗ I)) := (whisker_exchange k (firstSlice a I)).symm
  apply cospanCylinder_hom_ext
  · rw [← Category.assoc, h, Category.assoc, hF₀, jointSourceArrowFamily_natural, hs, hq₀]
  · rw [← Category.assoc, h, Category.assoc, hF₁, jointSourceArrowFamily_natural, hs, hq₁]

private theorem attachmentBaseEdgeFamily_at {K C : SSet.{u}}
    (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C) (a : P ⟶ R[K]) :
    firstSlice a I ≫ attachmentBaseEdgeFamily F =
      attachmentBaseLeg ≫ secondSlice R[(S : SSet.{u})] a ≫ F := by
  have h : firstSlice a I ≫ (β_ R[K] I).hom = secondSlice I a := rfl
  rw [attachmentBaseEdgeFamily, ← Category.assoc, h, ← Category.assoc, secondSlice_whiskerRight,
    Category.assoc]

private theorem attachmentSpan_at_target {K C : SSet.{u}}
    (F : R[(S : SSet.{u})] ⊗ R[K] ⟶ C) (a : P ⟶ R[K]) (l : (I : SSet.{u}) ⟶ R[(S : SSet.{u})]) :
    stdSimplex.δ (0 : Fin 2) ≫ l ≫ secondSlice R[(S : SSet.{u})] a ≫ F =
      a ≫ leftCylinderEndpoint 1 R[K] ≫ (l ▷ R[K]) ≫ F := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ secondSlice I a = a ≫ leftCylinderEndpoint 1 R[K] := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [secondSlice, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    · simp only [Category.assoc, secondSlice, leftCylinderEndpoint, lift_snd, Category.comp_id]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from I) (𝟙 P), Category.id_comp]
  have hl := secondSlice_whiskerRight l a
  calc
    _ = stdSimplex.δ (0 : Fin 2) ≫ (l ≫ secondSlice R[S] a) ≫ F :=
      congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) (Category.assoc _ _ _).symm
    _ = stdSimplex.δ (0 : Fin 2) ≫ (secondSlice I a ≫ l ▷ R[K]) ≫ F :=
      congrArg (fun m ↦ stdSimplex.δ (0 : Fin 2) ≫ m ≫ F) hl.symm
    _ = _ := by simp only [← Category.assoc, h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The literal comparison at the original base edge, with fixed compact
outside objects, is in the strong saturation. The input presentation is
the common anchored presentation of the three arrows into the base.
Every stage pushout and pullback comparison is constructed over that
presentation, with the original pushout and comparison at the apex. -/
theorem mem_varyingBase_of_anchoredPresentation {K A C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} {Gens : Set (I ⟶ C)}
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hPushout : ∀ d : (S : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ Gens d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g}) d)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsKappaFiltered K κ)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    {p : A ⟶ C} (a x y : P ⟶ A) (g : R[K] ⟶ simplicialUndercategory p)
    (hg : IsColimitDiagram (g ≫ simplicialUndercategoryProjection p))
    (hgCompact : ∀ z : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app K ≫ g ≫ simplicialUndercategoryProjection p).app (op ⦋0⦌) z))
    (u : (I : SSet.{u}) ⟶ C) (hu : CompactGenerators.{u,v,w} κ Gens u)
    (haSrc : a ≫ p = stdSimplex.δ (1 : Fin 2) ≫ u)
    (c : R[(S : SSet.{u})] ⟶ C) (hc : IsColimitDiagram c)
    (hGen : horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ c = u)
    (hAttach : secondSlice I (simplicialRightConePoint.app K) ≫ jointSourceArrowFamily a g =
      horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _ ≫ c)
    (s : (I : SSet.{u}) ⟶ simplicialUndercategory p)
    (hs₀ : stdSimplex.δ (1 : Fin 2) ≫ s = simplicialRightConePoint.app K ≫ g)
    (hs : s ≫ simplicialUndercategoryProjection p = attachmentBaseLeg ≫ c)
    (q : (I : SSet.{u}) ⟶ (ihom L[H]).obj C)
    (hq : ∀ i : Fin 2, IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q))
    (hq₀ : ((horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q =
      jointSourceArrowFamily x s)
    (hq₁ : ((horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q =
      jointSourceArrowFamily y s) :
    q ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g} := by
  let l : (H : SSet.{u}) ⟶ L[H] := simplicialLeftConeDiagram.app _
  let j : (P : SSet.{u}) ⟶ R[K] := simplicialRightConePoint.app K
  let t : K ⟶ R[K] := simplicialRightConeDiagram.app K
  let π := simplicialUndercategoryProjection p
  have hFilt := isFiltered_of_isKappaFiltered hFiltered
  obtain ⟨F, hFTip, hF₀, hF₁, hFC⟩ :=
    exists_anchoredAttachmentPushoutFamily hPushout a g u haSrc c hc hGen hAttach
  let B := attachmentBaseEdgeFamily F
  have hB₀ : SSet.ι₀ ≫ B = g ≫ π := attachmentBaseEdgeFamily_zero a g F hF₁
  have hB₁ : IsColimitDiagram (SSet.ι₁ ≫ B) := by
    have h := isColimitDiagram_at_pushoutApex
      ((β_ R[K] R[(S : SSet.{u})]).hom ≫ F)
      (fun v ↦ by exact hFC v)
      (fun v ↦ by exact pointwise_attachmentSpans_colimit hFilt a g hg u F hF₀ hF₁ v)
    rw [show B = attachmentBaseEdgeFamily F from rfl, attachmentBaseEdgeFamily_one]
    exact h
  obtain ⟨g', hg'₀, hg'Tip, hg'⟩ := exists_anchored_baseEdgeFamily p g B s hB₀ hs₀
    ((attachmentBaseEdgeFamily_tip F c hFTip).trans hs.symm)
  obtain ⟨M, hM₀, hM₁⟩ := exists_jointSourceCospan x y g'
  let b := cospanComparisonFamily M
  have hqTip : j ≫ b = functionSpaceDiagramPoint (q ≫ (pre l).app C) := by
    apply cospanComparisonFamily_prescribed
    rw [uncurry_pre_app]
    exact jointSourceCospan_prescribed x y g' M hM₀ hM₁ j s hg'Tip ((l ▷ I) ≫ uncurry q)
      (by rwa [← comp_whiskerRight_assoc]) (by rwa [← comp_whiskerRight_assoc])
  obtain ⟨Q, hQTip, hQBase, hQ⟩ := exists_literal_pullbackComparisonFamily hPullback b q hq hqTip
  have hbC (e : Fin 2) (v : (H : SSet.{u}) _⦋0⦌) :
      IsColimitDiagram (b ≫ arrowEndpoint ((ihom (H : SSet.{u})).obj C) e ≫ evalAtVertex v C) := by
    rw [show b = cospanComparisonFamily M from rfl, cospanComparisonFamily_eval]
    apply jointSourceCospan_cocone hFilt x y g' (F := M) <;> try assumption
    intro i
    rw [hg']
    fin_cases i
    · exact hB₀.symm ▸ hg
    · exact hB₁
  have hQBase' : Q ≫ (ihom I).map ((pre l).app C) = b := hQBase
  have hQColim (e : Fin 2) (v : (H : SSet.{u}) _⦋0⦌) : IsColimitDiagram
      (Q ≫ arrowEndpoint ((ihom L[H]).obj C) e ≫ (pre l).app C ≫ evalAtVertex v C) := by
    have he := LeanFormalizations.Quasicategories.arrowEndpoint_postcomp e ((pre l).app C)
    rw [← Category.assoc (arrowEndpoint ((ihom L[H]).obj C) e), ← he,
      ← Category.assoc Q, ← Category.assoc Q, hQBase', Category.assoc]
    exact hbC e v
  have hQStages (z : K _⦋0⦌) :
      let Pz := uncurry (arrowAt (t ≫ Q) z)
      ∃ (U : (I : SSet.{u}) ⟶ (ihom I).obj C) (t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C),
        IsColimitDiagram (arrowCoherentPushoutSquare U) ∧
        CompactGenerators.{u,v,w} κ Gens (arrowAt U (stdSimplex.obj₀Equiv.symm 0)) ∧
        IsKappaCompactObject.{u,v,w} κ (endpoint (U ≫ arrowEndpoint C 0) 1) ∧
        stdSimplex.δ (0 : Fin 3) ≫ t₀ = arrowAt U (stdSimplex.obj₀Equiv.symm 1) ∧
        stdSimplex.δ (0 : Fin 3) ≫ t₁ = arrowAt U (stdSimplex.obj₀Equiv.symm 1) ∧
        ((horn₂₂.ι₀₂ ≫ l) ▷ I) ≫ Pz = centerLegTriangleMap ≫ t₀ ∧
        ((horn₂₂.ι₁₂ ≫ l) ▷ I) ≫ Pz = centerLegTriangleMap ≫ t₁ := by
    let v := SSet.yonedaEquiv.symm (t.app (op ⦋0⦌) z)
    have hv : SSet.yonedaEquiv v = t.app (op ⦋0⦌) z := Equiv.apply_symm_apply _ _
    let d := secondSlice R[(S : SSet.{u})] v ≫ F
    have hD : IsColimitDiagram d := hFC v
    obtain ⟨U, hU, hU₀, hU₁, hUStage⟩ := exists_pushoutSquare_from_attachmentCocone d
    obtain ⟨t₀, ht₀, h₀⟩ := jointSourceArrowFamily_triangle x g' (firstSlice v I)
    obtain ⟨t₁, ht₁, h₁⟩ := jointSourceArrowFamily_triangle y g' (firstSlice v I)
    refine ⟨U, t₀, t₁, hU.symm ▸ hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · let k : (I : SSet.{u}) ⟶ R[S] := horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (S : SSet.{u})
      have he : k ≫ secondSlice R[S] v = secondSlice I v ≫ (k ▷ R[K]) :=
        (secondSlice_whiskerRight k v).symm
      rw [hU₀]
      change CompactGenerators κ Gens (k ≫ secondSlice R[S] v ≫ F)
      rw [← Category.assoc k, he, Category.assoc]
      have hf : (k ▷ R[K]) ≫ F = fst I R[K] ≫ u := hF₀
      rw [hf]
      simpa only [secondSlice, lift_fst_assoc, Category.id_comp] using hu
    · rw [hUStage]
      have he : stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _ ≫ d =
          v ≫ g ≫ π := by
        rw [show d = _ from rfl, ← Category.assoc horn₂₀.ι₀₂,
          attachmentSpan_at_target, hF₁, jointSourceArrowFamily_one]
      rw [he, SSet.yonedaEquiv_comp, hv]
      exact hgCompact z
    · rw [ht₀, hg', hU₁, attachmentBaseEdgeFamily_at]
    · rw [ht₁, hg', hU₁, attachmentBaseEdgeFamily_at]
    · have he : (l ▷ I) ≫ uncurry (arrowAt (t ≫ Q) z) =
          ((H : SSet.{u}) ◁ firstSlice v I) ≫ M := by
        rw [← uncurry_pre_app, ← arrowAt_map_family, Category.assoc, hQBase']
        change uncurry (arrowAt b (t.app (op ⦋0⦌) z)) = _
        rw [← hv]
        exact arrowAt_cospanComparisonFamily M v
      rw [comp_whiskerRight_assoc, he, ← Category.assoc,
        ← whisker_exchange, Category.assoc, hM₀, h₀]
    · have he : (l ▷ I) ≫ uncurry (arrowAt (t ≫ Q) z) =
          ((H : SSet.{u}) ◁ firstSlice v I) ≫ M := by
        rw [← uncurry_pre_app, ← arrowAt_map_family, Category.assoc, hQBase']
        change uncurry (arrowAt b (t.app (op ⦋0⦌) z)) = _
        rw [← hv]
        exact arrowAt_cospanComparisonFamily M v
      rw [comp_whiskerRight_assoc, he, ← Category.assoc,
        ← whisker_exchange, Category.assoc, hM₁, h₁]
  have hQMem := mem_literal_varyingBase_of_compactStages hPullback hC hCompact hStar hComm hK hFiltered
    hColim Q hQ hQColim hQStages
  have he : arrowAt (pullbackComparisonCocone Q) (simplicialRightConeVertex K) = q ≫ evalAtVertex pullbackConeApex C := by
    change arrowAt (Q ≫ (ihom I).map (evalAtVertex pullbackConeApex C)) (SSet.yonedaEquiv j) = _
    rw [arrowAt_map_family, arrowAt_comp_vertex, hQTip, functionSpaceDiagramPoint, Equiv.apply_symm_apply,
      DiagonalTransport.functionSpaceVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]
  exact he ▸ hQMem

private theorem attachmentSourcePoints_hom_ext {K : SSet.{u}} {p q : attachmentSourcePoints.{u} ⟶ K}
    (h : ∀ i, attachmentSourcePoint i ≫ p = attachmentSourcePoint i ≫ q) : p = q := by
  apply coprod.hom_ext
  · apply coprod.hom_ext
    · exact (Category.assoc _ _ _).symm.trans ((h 0).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans ((h 1).trans (Category.assoc _ _ _))
  · exact h 2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem join_binary_hom_ext {A B T C : SSet.{u}} {f g : simplicialJoin (A ⨿ B) T ⟶ C}
    (hT : simplicialJoinInr (A ⨿ B) T ≫ f = simplicialJoinInr (A ⨿ B) T ≫ g)
    (h₀ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((coprod.inl : A ⟶ A ⨿ B) ×ₘ 𝟙 T) ≫ f = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((coprod.inl : A ⟶ A ⨿ B) ×ₘ 𝟙 T) ≫ g)
    (h₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((coprod.inr : B ⟶ A ⨿ B) ×ₘ 𝟙 T) ≫ f = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((coprod.inr : B ⟶ A ⨿ B) ×ₘ 𝟙 T) ≫ g) : f = g := by
  let R := LeanFormalizations.Quasicategories.simplicialJoinUnderRight T
  let := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_preservesColimitsOfShape T (Discrete WalkingPair)
  let h := mapIsColimitOfPreservesOfIsColimit R (coprod.inl : A ⟶ A ⨿ B) coprod.inr (coprodIsCoprod A B)
  let f' : R.obj (A ⨿ B) ⟶ Under.mk (simplicialJoinInr (A ⨿ B) T ≫ f) := Under.homMk f rfl
  let g' : R.obj (A ⨿ B) ⟶ Under.mk (simplicialJoinInr (A ⨿ B) T ≫ f) := Under.homMk g hT.symm
  have he : f' = g' := BinaryCofan.IsColimit.hom_ext h
    (Under.UnderMorphism.ext h₀) (Under.UnderMorphism.ext h₁)
  exact congrArg Under.Hom.right he

set_option backward.isDefEq.respectTransparency false in
private theorem attachmentSourceJoin_hom_ext {T C : SSet.{u}}
    {f g : simplicialJoin attachmentSourcePoints.{u} T ⟶ C}
    (hT : simplicialJoinInr attachmentSourcePoints T ≫ f = simplicialJoinInr attachmentSourcePoints T ≫ g)
    (h : ∀ i, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 T) ≫ f = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 T) ≫ g) :
    f = g := by
  apply join_binary_hom_ext hT
  · apply join_binary_hom_ext
    · have he := simplicialJoinInr_naturality (coprod.inl : ((P : SSet.{u}) ⨿ P) ⟶ attachmentSourcePoints) (𝟙 T)
      simp only [Category.id_comp] at he
      simp only [← Category.assoc]
      exact (congrArg (· ≫ f) he).trans (hT.trans (congrArg (· ≫ g) he).symm)
    · simp only [← Functor.map_comp_assoc, prod_comp, Category.id_comp]
      exact h 0
    · simp only [← Functor.map_comp_assoc, prod_comp, Category.id_comp]
      exact h 1
  · exact h 2

set_option backward.isDefEq.respectTransparency false in
private theorem presentationLeg_source {K C : SSet.{u}} (c : R[K] ⟶ C) (k : P ⟶ K) :
    stdSimplex.δ (1 : Fin 2) ≫ presentationLeg c k = k ≫ simplicialRightConeDiagram.app K ≫ c := by
  have h : stdSimplex.δ.{u} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialRightConeDiagram.app (P : SSet.{u}) :=
    (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inl.symm
  rw [presentationLeg, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), h, ← simplicialRightConeDiagram.naturality_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem presentationLeg_target {K C : SSet.{u}} (c : R[K] ⟶ C) (k : P ⟶ K) :
    stdSimplex.δ (0 : Fin 2) ≫ presentationLeg c k = simplicialRightConePoint.app K ≫ c := by
  have h : stdSimplex.δ.{u} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialRightConePoint.app (P : SSet.{u}) :=
    (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inr.symm
  rw [presentationLeg, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), h, ← simplicialRightConePoint.naturality_assoc]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Anchor the original jointly specified cocone with compact sources.
The final vertex is the original point of the undercategory itself. -/
theorem exists_anchoredFactorization_of_jointPoint {K C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hSmall : FunctorToTypes.Small.{w} K) (hFiltered : HigherToposTheory.IsKappaFiltered K κ)
    (c : R[K] ⟶ C) (hc : IsColimitDiagram c)
    {p : attachmentSourcePoints.{u} ⟶ C} (z : P ⟶ simplicialUndercategory p)
    (hz : z ≫ simplicialUndercategoryProjection p = simplicialRightConePoint.app K ≫ c)
    (hCompact : ∀ i, IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (attachmentSourcePoint i ≫ p))) :
    ∃ a : P ⟶ K,
      let T := simplicialUndercategory a
      let π := simplicialUndercategoryProjection a
      FunctorToTypes.Small.{w} T ∧ HigherToposTheory.IsKappaFiltered T κ ∧ IsCofinal π ∧
      ∃ Q : R[T] ⟶ simplicialUndercategory p,
        Q ≫ simplicialUndercategoryProjection p = simplicialRightConeFunctor.map π ≫ c ∧
        IsColimitDiagram (Q ≫ simplicialUndercategoryProjection p) ∧
        simplicialRightConePoint.app T ≫ Q = z := by
  let d := (simplicialUndercategoryHomEquiv p P z).val
  let y := SSet.yonedaEquiv (z ≫ simplicialUndercategoryProjection p)
  let x (i : Fin 3) := SSet.yonedaEquiv (attachmentSourcePoint i ≫ p)
  have hC : simplicialRightConePoint.app K ≫ c = SSet.const y := by
    rw [← hz]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hSource (i : Fin 3) : stdSimplex.δ (1 : Fin 2) ≫ presentationLeg d (attachmentSourcePoint i) =
      SSet.const (x i) := by
    rw [presentationLeg_source]
    have h : simplicialRightConeDiagram.app attachmentSourcePoints.{u} ≫ d = p :=
      (simplicialUndercategoryHomEquiv p P z).property
    exact (congrArg (attachmentSourcePoint i ≫ ·) h).trans <| (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hTarget (i : Fin 3) : stdSimplex.δ (0 : Fin 2) ≫ presentationLeg d (attachmentSourcePoint i) =
      SSet.const y := by
    rw [presentationLeg_target]
    exact ((simplicialUndercategoryProjection_homEquiv p z).symm).trans
      ((Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _))
  let g (i : Fin 3) := typedEdgeOfFaces (presentationLeg d (attachmentSourcePoint i)) (hSource i) (hTarget i)
  obtain ⟨a, p', hSmall', hFilt', hCof', Q, hQ, hColim, hEnds⟩ :=
    exists_anchored_common_compact_factorization hSmall hFiltered c hc hC x hCompact g
  let b := simplicialRightConePoint.app (simplicialUndercategory a) ≫ Q
  let d' := (simplicialUndercategoryHomEquiv p' P b).val
  have hLeg (i : Fin 3) : presentationLeg d' (attachmentSourcePoint i) = presentationLeg d (attachmentSourcePoint i) :=
    (hEnds i).trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
  have hp : p' = p := by
    apply attachmentSourcePoints_hom_ext
    intro i
    have h := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) (hLeg i)
    have hD' : simplicialRightConeDiagram.app attachmentSourcePoints.{u} ≫ d' = p' :=
      (simplicialUndercategoryHomEquiv p' P b).property
    have hD : simplicialRightConeDiagram.app attachmentSourcePoints.{u} ≫ d = p :=
      (simplicialUndercategoryHomEquiv p P z).property
    rw [presentationLeg_source, presentationLeg_source] at h
    exact (congrArg (attachmentSourcePoint i ≫ ·) hD').symm.trans
      (h.trans (congrArg (attachmentSourcePoint i ≫ ·) hD))
  subst p'
  refine ⟨a, hSmall', hFilt', hCof', Q, hQ, hColim, ?_⟩
  change b = z
  apply (simplicialUndercategoryHomEquiv p P).injective
  apply Subtype.ext
  change d' = d
  have hrestr (i : Fin 3) :
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 P) ≫ d' = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (attachmentSourcePoint i ×ₘ 𝟙 P) ≫ d := by
    apply (cancel_epi (simplicialJoinStdIso.{u} 0 0).inv).1
    exact hLeg i
  have hRight : simplicialJoinInr attachmentSourcePoints P ≫ d' =
      simplicialJoinInr attachmentSourcePoints P ≫ d := by
    have hb : b ≫ simplicialUndercategoryProjection p = z ≫ simplicialUndercategoryProjection p := by
      dsimp only [b]
      rw [Category.assoc, hQ, hz, ← simplicialRightConePoint.naturality_assoc]
      exact Category.id_comp _
    exact (simplicialUndercategoryProjection_homEquiv p b).symm.trans
      (hb.trans (simplicialUndercategoryProjection_homEquiv p z))
  exact attachmentSourceJoin_hom_ext hRight hrestr

/-- The source vertex of the outside leg specified by a triangle. -/
abbrev outsideTriangleSource {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) : P ⟶ C :=
  simplicialJoinInl P I ≫ (simplicialJoinStdIso 0 1).hom ≫ t

private theorem outsideTriangleSource_face {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    outsideTriangleSource t = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ t := by
  have h : simplicialJoinInl (P : SSet.{u}) I ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    rw [simplicialJoinStdIso_inl]
    change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    rw [← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ = _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) h).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original successor comparison for compact outside objects. The
indexing category of the compact presentation of the old base is replaced
by the undercategory of a single common anchor. Every stage comparison and
the original `qᵢⱼ` occur in the same cocone. -/
theorem mem_varyingBase_successor_of_compactOutside {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} {Gens : Set (I ⟶ C)}
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hPushout : ∀ d : (S : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ Gens d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g}) d)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hColim : ∀ (T : SSet.{u}), FunctorToTypes.Small.{w} T → ∀ d : T ⟶ C, ∃ c, IsInfinityColimit d c)
    (hK : FunctorToTypes.Small.{w} K) (hFilt : HigherToposTheory.IsKappaFiltered K κ)
    (cY : R[K] ⟶ C) (hcY : IsColimitDiagram cY)
    (hYCompact : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app K ≫ cY).app (op ⦋0⦌) x))
    (u : (I : SSet.{u}) ⟶ C) (hu : CompactGenerators.{u,v,w} κ Gens u)
    (c : R[(S : SSet.{u})] ⟶ C) (hc : IsColimitDiagram c)
    (hGen : horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (S : SSet.{u}) ≫ c = u)
    (hY : simplicialRightConePoint.app K ≫ cY = stdSimplex.δ (1 : Fin 2) ≫ attachmentBaseLeg ≫ c)
    (t₀ t₁ : (Δ[2] : SSet.{u}) ⟶ C)
    (ht₀ : stdSimplex.δ (0 : Fin 3) ≫ t₀ = attachmentBaseLeg ≫ c)
    (ht₁ : stdSimplex.δ (0 : Fin 3) ≫ t₁ = attachmentBaseLeg ≫ c)
    (hx : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (outsideTriangleSource t₀)))
    (hy : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (outsideTriangleSource t₁)))
    (q : (I : SSet.{u}) ⟶ (ihom L[H]).obj C)
    (hq : ∀ i : Fin 2, IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q))
    (hLeg₀ : ((horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q = centerLegTriangleMap ≫ t₀)
    (hLeg₁ : ((horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q = centerLegTriangleMap ≫ t₁) :
    q ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g} := by
  let tA := spanCoconeTriangle horn₂₀.ι₀₂ ≫ c
  let t : Fin 3 → ((Δ[2] : SSet.{u}) ⟶ C) := Fin.cases tA (Fin.cases t₀ (fun _ ↦ t₁))
  have ht (i : Fin 3) : stdSimplex.δ (0 : Fin 3) ≫ t i = attachmentBaseLeg ≫ c := by
    fin_cases i
    · exact (Category.assoc _ _ _).symm
    · exact ht₀
    · exact ht₁
  obtain ⟨p, s, hs, _, hTriangles⟩ := exists_joint_factorizationTriangle (attachmentBaseLeg ≫ c) t ht
  have hLeg (i : Fin 3) : jointSourceArrowFamily (attachmentSourcePoint i) s = centerLegTriangleMap ≫ t i := by
    change cylinderToPrefixJoin I ≫ _ = _
    exact (congrArg (cylinderToPrefixJoin I ≫ ·) (hTriangles i)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t i) cylinderToPrefixJoin_interval))
  have hSource (i : Fin 3) : attachmentSourcePoint i ≫ p = outsideTriangleSource (t i) := by
    have h := congrArg (simplicialJoinInl (P : SSet.{u}) I ≫ ·) (hTriangles i)
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      (simplicialUndercategoryHomEquiv p I s).property] at h
    exact h
  have hAttachSource : outsideTriangleSource tA = stdSimplex.δ (1 : Fin 2) ≫ u := by
    rw [outsideTriangleSource_face, show tA = _ from rfl, ← Category.assoc (stdSimplex.δ (2 : Fin 3)),
      spanCoconeTriangle_base, Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 2)),
      ← horn₂₀.isPushout.w, Category.assoc]
    exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hGen
  have hSources (i : Fin 3) : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (attachmentSourcePoint i ≫ p)) := by
    rw [hSource i]
    fin_cases i
    · change IsKappaCompactObject κ (SSet.yonedaEquiv (outsideTriangleSource tA))
      rw [hAttachSource, SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace]
      exact hu.hasCompactEndpoints 0
    · exact hx
    · exact hy
  have hsY : (stdSimplex.δ (1 : Fin 2) ≫ s) ≫ simplicialUndercategoryProjection p =
      simplicialRightConePoint.app K ≫ cY := by
    rw [Category.assoc, hs, hY]
  obtain ⟨a, hSmall, hFilt', _, Q, hQ, hQc, hQTip⟩ :=
    exists_anchoredFactorization_of_jointPoint hK hFilt cY hcY (stdSimplex.δ (1 : Fin 2) ≫ s) hsY hSources
  let T := simplicialUndercategory a
  let j : P ⟶ R[T] := simplicialRightConePoint.app _
  let π := simplicialUndercategoryProjection a
  let : T.Quasicategory := quasicategory_simplicialUndercategory a
  have hQκ (x : T _⦋0⦌) : IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app T ≫ Q ≫ simplicialUndercategoryProjection p).app (op ⦋0⦌) x) := by
    rw [hQ, ← simplicialRightConeDiagram.naturality_assoc]
    exact hYCompact (π.app (op ⦋0⦌) x)
  have hAttach : secondSlice I (simplicialRightConePoint.app T) ≫ jointSourceArrowFamily (attachmentSourcePoint 0) Q =
      horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app (S : SSet.{u}) ≫ c := by
    have htip : secondSlice I j = secondSlice I (𝟙 (P : SSet.{u})) ≫ (I ◁ j) := by
      rw [secondSlice_whiskerLeft, Category.id_comp]
    rw [show simplicialRightConePoint.app T = j from rfl, htip, Category.assoc,
      jointSourceArrowFamily_natural, hQTip, ← jointSourceArrowFamily_natural, ← Category.assoc,
      secondSlice_whiskerLeft, Category.id_comp, hLeg 0]
    change SSet.ι₀ ≫ centerLegTriangleMap ≫ tA = _
    rw [← Category.assoc, centerLegTriangleMap_first, show tA = _ from rfl,
      ← Category.assoc, spanCoconeTriangle_base, Category.assoc]
    rfl
  exact mem_varyingBase_of_anchoredPresentation hPullback hPushout hC hCompact hStar hComm
    hSmall hFilt' (hColim T hSmall) (attachmentSourcePoint 0) (attachmentSourcePoint 1) (attachmentSourcePoint 2)
    Q hQc hQκ u hu ((hSource 0).trans hAttachSource) c hc hGen hAttach s hQTip.symm hs q hq
    (hLeg₀.trans (hLeg 1).symm) (hLeg₁.trans (hLeg 2).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict an original triangle to a family of outside objects,
retaining the triangle itself at the colimit vertex. -/
theorem exists_outerTriangleFamily {K C : SSet.{u}} [C.Quasicategory]
    (f : (I : SSet.{u}) ⟶ C) (t : (Δ[2] : SSet.{u}) ⟶ C) (ht : stdSimplex.δ (0 : Fin 3) ≫ t = f)
    (c : R[K] ⟶ C)
    (hSource : simplicialRightConePoint.app K ≫ c =
      simplicialJoinInl P I ≫ (simplicialJoinStdIso 0 1).hom ≫ t) :
    ∃ T : simplicialJoin R[K] I ⟶ C,
      simplicialJoinInl R[K] I ≫ T = c ∧ simplicialJoinInr R[K] I ≫ T = f ∧
      simplicialJoinBifunctor.map (simplicialRightConePoint.app K ×ₘ 𝟙 I) ≫ T =
        (simplicialJoinStdIso 0 1).hom ≫ t := by
  let G := (simplicialJoinStdIso.{u} 0 1).hom ≫ t
  have hG : simplicialJoinInr P I ≫ G = f := by
    change (LeanFormalizations.Quasicategories.simplicialJoinInr P I ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom) ≫ t = f
    rw [join_point_edge_inr, ht]
  let a := (simplicialOvercategoryHomEquiv f P).symm ⟨G, hG⟩
  let p := simplicialOvercategoryProjection f
  have ha : (simplicialOvercategoryHomEquiv f P a).val = G :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryHomEquiv f P) ⟨G, hG⟩)
  have hw : a ≫ p = simplicialRightConePoint.app K ≫ c := by
    rw [simplicialOvercategoryProjection_homEquiv, ha]
    exact hSource.symm
  have hr : rightFibrations p := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection f)
  have hs : rightAnodyneExtensions (simplicialRightConePoint.app K) :=
    rightAnodyneExtensions_simplicialJoinInr_point K
  obtain ⟨l⟩ := ((hs p hr).sq_hasLift (⟨hw⟩ : CommSq a _ p c)).exists_lift
  let T := (simplicialOvercategoryHomEquiv f R[K] l.l).val
  have hs' : simplicialRightConePoint.app K ≫ l.l = a := l.fac_left
  refine ⟨T, ?_, (simplicialOvercategoryHomEquiv f R[K] l.l).property, ?_⟩
  · exact (simplicialOvercategoryProjection_homEquiv f l.l).symm.trans l.fac_right
  · rw [← simplicialOvercategoryHomEquiv_naturality, hs']
    exact ha

private abbrev outsideArrowCylinder {T C : SSet.{u}} (F : simplicialJoin T I ⟶ C) :
    (I : SSet.{u}) ⊗ (T ⊗ I) ⟶ C :=
  (β_ I (T ⊗ I)).hom ≫ fatJoinCylinderComparison T I ≫ F

private theorem outsideArrowCylinder_zero {T C : SSet.{u}} (F : simplicialJoin T I ⟶ C) :
    leftCylinderEndpoint 0 (T ⊗ I) ≫ outsideArrowCylinder F =
      fst T I ≫ simplicialJoinInl T I ≫ F := by
  rw [outsideArrowCylinder, ← ι₀_braiding_eq_leftCylinderEndpoint]
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc, ι₀_fatJoinCylinderComparison_assoc]

private theorem outsideArrowCylinder_one {T C : SSet.{u}} (F : simplicialJoin T I ⟶ C) :
    leftCylinderEndpoint 1 (T ⊗ I) ≫ outsideArrowCylinder F =
      snd T I ≫ simplicialJoinInr T I ≫ F := by
  rw [outsideArrowCylinder, ← ι₁_braiding_eq_leftCylinderEndpoint]
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc, ι₁_fatJoinCylinderComparison_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem outsideArrowCylinder_naturality {T U C : SSet.{u}} (a : T ⟶ U)
    (F : simplicialJoin U I ⟶ C) :
    (I ◁ (a ▷ I)) ≫ outsideArrowCylinder F =
      outsideArrowCylinder (simplicialJoinBifunctor.map (a ×ₘ 𝟙 I) ≫ F) := by
  have h : (I ◁ (a ▷ I)) ≫ (β_ I (U ⊗ I)).hom =
      (β_ I (T ⊗ I)).hom ≫ ((a ▷ I) ▷ I) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  simp only [outsideArrowCylinder, reassoc_of% h]
  have he := fatJoinCylinderComparison_naturality a (𝟙 (I : SSet.{u}))
  rw [tensorHom_id] at he
  rw [reassoc_of% he]

private abbrev fixedOutsideArrowCylinder (T : SSet.{u}) {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    (I : SSet.{u}) ⊗ (T ⊗ I) ⟶ C :=
  (I ◁ snd T I) ≫ centerLegTriangleMap ≫ t

set_option backward.isDefEq.respectTransparency false in
private theorem outsideArrowCylinder_point {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    outsideArrowCylinder ((simplicialJoinStdIso 0 1).hom ≫ t) = fixedOutsideArrowCylinder P t := by
  rw [outsideArrowCylinder, fixedOutsideArrowCylinder, ← cylinderToPrefixJoin_interval,
    ← pointCylinderSwap_cylinderToPrefixJoin]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem outsideArrowCylinder_at {T C : SSet.{u}} (F : simplicialJoin T I ⟶ C) (a : P ⟶ T) :
    (I ◁ firstSlice a I) ≫ outsideArrowCylinder F =
      centerLegTriangleMap ≫ ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 I) ≫ F) := by
  have he : firstSlice a I = firstSlice (𝟙 (P : SSet.{u})) I ≫ (a ▷ I) := by
    rw [firstSlice_whiskerRight, Category.id_comp]
  rw [he, whiskerLeft_comp_assoc, outsideArrowCylinder_naturality]
  let F₀ := simplicialJoinBifunctor.map (a ×ₘ 𝟙 I) ≫ F
  let e := simplicialJoinStdIso.{u} 0 1
  have hF₀ : F₀ = e.hom ≫ (e.inv ≫ F₀) := (e.hom_inv_id_assoc _).symm
  change (I ◁ firstSlice (𝟙 P) I) ≫ outsideArrowCylinder F₀ =
    centerLegTriangleMap ≫ (e.inv ≫ F₀)
  conv_lhs => rw [hF₀, outsideArrowCylinder_point, fixedOutsideArrowCylinder, ← whiskerLeft_comp_assoc]
  rw [show firstSlice (𝟙 (P : SSet.{u})) I ≫ snd P I = 𝟙 I from lift_snd _ _, whiskerLeft_id, Category.id_comp]

/-- The position of one of the two outside legs in the actual Book cospan. -/
abbrev outsideLeg (i : Fin 2) : (I : SSet.{u}) ⟶ (H : SSet.{u}) :=
  Fin.cases horn₂₂.ι₀₂ (fun _ ↦ horn₂₂.ι₁₂) i

private theorem outsideArrowCylinder_at_target {T C : SSet.{u}} (F : simplicialJoin T I ⟶ C)
    (a : P ⟶ T) :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 I) ≫ F =
      simplicialJoinInr T I ≫ F := by
  have he : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv = simplicialJoinInr P I :=
    (Iso.comp_inv_eq _).2 join_point_edge_inr.symm
  rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), he,
    ← Category.assoc (simplicialJoinInr P I), simplicialJoinInr_naturality, Category.id_comp]

private theorem fixedOutsideArrowCylinder_end {T C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    leftCylinderEndpoint 1 (T ⊗ I) ≫ fixedOutsideArrowCylinder T t =
      snd T I ≫ stdSimplex.δ (0 : Fin 3) ≫ t := by
  rw [fixedOutsideArrowCylinder, ← Category.assoc, leftCylinderEndpoint_natural,
    Category.assoc, reassoc_of% centerLegTriangleMap_center]

private theorem fixedOutsideArrowCylinder_start {T C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    leftCylinderEndpoint 0 (T ⊗ I) ≫ fixedOutsideArrowCylinder T t =
      stdSimplex.isTerminalObj₀.from (T ⊗ I) ≫ outsideTriangleSource t := by
  rw [fixedOutsideArrowCylinder, ← Category.assoc, leftCylinderEndpoint_natural,
    Category.assoc, reassoc_of% centerLegTriangleMap_leaf]
  have h₀ : simplicialJoinInl (P : SSet.{u}) I ≫ (simplicialJoinStdIso 0 1).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [simplicialJoinStdIso_inl]
    have h : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [show stdSimplex.δ.{u} (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ 1) from rfl,
        show stdSimplex.δ.{u} (2 : Fin 3) = stdSimplex.map (SimplexCategory.δ 2) from rfl,
        ← Functor.map_comp]
      exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ = _)
    rw [h, stdSimplex.δ_one_eq_const, SSet.const_comp]
    rfl
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (I : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.isTerminalObj₀.from I ≫ simplicialJoinInl P I ≫ (simplicialJoinStdIso 0 1).hom := by
    rw [h₀, SSet.comp_const]
  rw [h]
  change snd T I ≫ (stdSimplex.isTerminalObj₀.from I ≫
    simplicialJoinInl P I ≫ (simplicialJoinStdIso 0 1).hom) ≫ t =
      stdSimplex.isTerminalObj₀.from (T ⊗ I) ≫ outsideTriangleSource t
  simp only [Category.assoc, outsideTriangleSource]
  have he : snd T I ≫ stdSimplex.isTerminalObj₀.from I = stdSimplex.isTerminalObj₀.from (T ⊗ I) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, he]
  simp only [Category.assoc]

private theorem fixedOutsideArrowCylinder_at {T C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C)
    (a : P ⟶ T) : (I ◁ firstSlice a I) ≫ fixedOutsideArrowCylinder T t = centerLegTriangleMap ≫ t := by
  rw [fixedOutsideArrowCylinder, ← whiskerLeft_comp_assoc,
    show firstSlice a I ≫ snd T I = 𝟙 I from lift_snd _ _, whiskerLeft_id, Category.id_comp]

private theorem outsideTriangleSource_at {T C : SSet.{u}} (F : simplicialJoin T I ⟶ C) (a : P ⟶ T) :
    outsideTriangleSource ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 I) ≫ F) =
      a ≫ simplicialJoinInl T I ≫ F := by
  rw [outsideTriangleSource, Iso.hom_inv_id_assoc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc]

/-- Compare the supplied varying-base pullback over a filtered presentation
of either outside source. The original comparison is the actual colimit
edge, with its original comparison cone retained at the apex. -/
theorem exists_varyingBase_outsideCocone {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFilt : HigherToposTheory.IsFiltered K)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (f : (I : SSet.{u}) ⟶ C)
    (t : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C))
    (ht : ∀ i, stdSimplex.δ (0 : Fin 3) ≫ t i = f)
    (m : Fin 2) (d : R[K] ⟶ C) (hd : IsColimitDiagram d)
    (hdTip : simplicialRightConePoint.app K ≫ d = outsideTriangleSource (t m))
    (q : (I : SSet.{u}) ⟶ (ihom L[H]).obj C)
    (hq : ∀ i : Fin 2, IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q))
    (hLeg : ∀ i, ((outsideLeg i ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q =
      centerLegTriangleMap ≫ t i) :
    ∃ Q : R[K] ⟶ (ihom I).obj ((ihom L[H]).obj C),
      simplicialRightConePoint.app K ≫ Q = functionSpaceDiagramPoint q ∧
      IsColimitDiagram (pullbackComparisonCocone Q) ∧
      (∀ (i : Fin 2) (z : R[K] _⦋0⦌), IsLimitDiagram (uncurry'
        ((SSet.unitHomEquiv _).symm ((Q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) z)))) ∧
      ∀ z : K _⦋0⦌, ∃ r : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C),
        (∀ i, stdSimplex.δ (0 : Fin 3) ≫ r i = f) ∧
        (∀ i, i ≠ m → r i = t i) ∧
        (outsideTriangleSource (r m) = SSet.yonedaEquiv.symm
          ((simplicialRightConeDiagram.app K ≫ d).app (op ⦋0⦌) z)) ∧
        ∀ i, ((outsideLeg i ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫
            uncurry (arrowAt (simplicialRightConeDiagram.app K ≫ Q) z) =
          centerLegTriangleMap ≫ r i := by
  classical
  let l : (H : SSet.{u}) ⟶ L[H] := simplicialLeftConeDiagram.app _
  let j : (P : SSet.{u}) ⟶ R[K] := simplicialRightConePoint.app K
  let bK : K ⟶ R[K] := simplicialRightConeDiagram.app K
  obtain ⟨F, hF₀, hF₁, hFTip⟩ := exists_outerTriangleFamily f (t m) (ht m) d hdTip
  let B (i : Fin 2) := if i = m then outsideArrowCylinder F else fixedOutsideArrowCylinder R[K] (t i)
  have hEnd (i : Fin 2) : leftCylinderEndpoint 1 (R[K] ⊗ I) ≫ B i = snd R[K] I ≫ f := by
    dsimp only [B]
    split
    · rw [outsideArrowCylinder_one, hF₁]
    · rw [fixedOutsideArrowCylinder_end, ht]
  let hp := horn₂₂.isPushout.map (tensorRight (R[K] ⊗ I))
  have hw : (stdSimplex.δ (0 : Fin 2) ▷ (R[K] ⊗ I)) ≫ B 0 =
      (stdSimplex.δ (0 : Fin 2) ▷ (R[K] ⊗ I)) ≫ B 1 := by
    have he : (stdSimplex.δ (0 : Fin 2) ▷ (R[K] ⊗ I)) =
        snd P (R[K] ⊗ I) ≫ leftCylinderEndpoint 1 (R[K] ⊗ I) := by
      rw [stdSimplex.δ_zero_eq_const]
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      rfl
    rw [he, Category.assoc, Category.assoc, hEnd, hEnd]
  let M := hp.desc (B 0) (B 1) hw
  have hM (i : Fin 2) : (outsideLeg i ▷ (R[K] ⊗ I)) ≫ M = B i := by
    fin_cases i
    · exact hp.inl_desc _ _ hw
    · exact hp.inr_desc _ _ hw
  let b := cospanComparisonFamily M
  have hMAt (a : P ⟶ R[K]) (i : Fin 2) :
      (outsideLeg i ▷ I) ≫ ((H : SSet.{u}) ◁ firstSlice a I) ≫ M =
        (I ◁ firstSlice a I) ≫ B i := by
    rw [← Category.assoc, (whisker_exchange (outsideLeg i) (firstSlice a I)).symm,
      Category.assoc, hM]
  have hTip (i : Fin 2) : (I ◁ firstSlice j I) ≫ B i = centerLegTriangleMap ≫ t i := by
    dsimp only [B]
    split
    · next hi =>
      rw [hi, outsideArrowCylinder_at, hFTip]
      simp only [Iso.inv_hom_id_assoc]
    · exact fixedOutsideArrowCylinder_at _ _
  have hbTip : j ≫ b = functionSpaceDiagramPoint (q ≫ (pre l).app C) := by
    apply cospanComparisonFamily_prescribed
    rw [uncurry_pre_app]
    apply cospanCylinder_hom_ext
    · change (outsideLeg 0 ▷ I) ≫ ((H : SSet.{u}) ◁ firstSlice j I) ≫ M = _
      rw [hMAt j 0, hTip]
      have h : ((horn₂₂.ι₀₂ ≫ l) ▷ I) ≫ uncurry q = centerLegTriangleMap ≫ t 0 := hLeg 0
      rw [comp_whiskerRight_assoc] at h
      exact h.symm
    · change (outsideLeg 1 ▷ I) ≫ ((H : SSet.{u}) ◁ firstSlice j I) ≫ M = _
      rw [hMAt j 1, hTip]
      have h : ((horn₂₂.ι₁₂ ≫ l) ▷ I) ≫ uncurry q = centerLegTriangleMap ≫ t 1 := hLeg 1
      rw [comp_whiskerRight_assoc] at h
      exact h.symm
  obtain ⟨Q, hQTip, hQBase, hQ⟩ := exists_literal_pullbackComparisonFamily hPullback b q hq hbTip
  have hbC (e : Fin 2) (v : (H : SSet.{u}) _⦋0⦌) :
      IsColimitDiagram (b ≫ arrowEndpoint ((ihom (H : SSet.{u})).obj C) e ≫ evalAtVertex v C) := by
    let r := lift (𝟙 R[K]) (SSet.const (stdSimplex.obj₀Equiv.symm e))
    have hb : b ≫ arrowEndpoint ((ihom (H : SSet.{u})).obj C) e ≫ evalAtVertex v C =
        r ≫ firstSlice (SSet.yonedaEquiv.symm v) (R[K] ⊗ I) ≫ M :=
      cospanComparisonFamily_eval M e v
    refine Eq.mp (congrArg (fun g : R[K] ⟶ C ↦ IsColimitDiagram g) hb.symm) ?_
    have hp (i k : Fin 2) :
        IsColimitDiagram (r ≫ leftCylinderEndpoint k (R[K] ⊗ I) ≫ B i) := by
      fin_cases k
      · dsimp only [B]
        split
        · change IsColimitDiagram (r ≫ leftCylinderEndpoint 0 (R[K] ⊗ I) ≫ outsideArrowCylinder F)
          rw [outsideArrowCylinder_zero, hF₀]
          have he : r ≫ fst R[K] I = 𝟙 R[K] := lift_fst _ _
          have hEq : r ≫ fst R[K] I ≫ d = d :=
            (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) he).trans (Category.id_comp _))
          exact hEq.symm ▸ hd
        · change IsColimitDiagram (r ≫ leftCylinderEndpoint 0 (R[K] ⊗ I) ≫ fixedOutsideArrowCylinder R[K] (t i))
          rw [fixedOutsideArrowCylinder_start]
          let a := outsideTriangleSource (t i)
          have he : r ≫ stdSimplex.isTerminalObj₀.from (R[K] ⊗ I) = stdSimplex.isTerminalObj₀.from R[K] :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          have hEq : r ≫ stdSimplex.isTerminalObj₀.from (R[K] ⊗ I) ≫ a =
              stdSimplex.isTerminalObj₀.from R[K] ≫ a :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) he)
          exact hEq.symm ▸ isColimitDiagram_constantPoint hFilt a
      · change IsColimitDiagram (r ≫ leftCylinderEndpoint 1 (R[K] ⊗ I) ≫ B i)
        rw [hEnd]
        have he : r ≫ snd R[K] I = SSet.const (stdSimplex.obj₀Equiv.symm e) := lift_snd _ _
        have hEq : r ≫ snd R[K] I ≫ f = SSet.const (endpoint f e) :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) he).trans (SSet.const_comp _ _))
        exact hEq.symm ▸ isColimitDiagram_constant_at_filtered_limit hFilt _
    rcases cospan_point_on_leg (SSet.yonedaEquiv.symm v) with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hi, firstSlice_comp, show horn₂₂.ι₀₂ = outsideLeg 0 from rfl, hM]
      exact hp 0 i
    · rw [hi, firstSlice_comp, show horn₂₂.ι₁₂ = outsideLeg 1 from rfl, hM]
      exact hp 1 i
  have hQBase' : Q ≫ (ihom I).map ((pre l).app C) = b := hQBase
  have hQColim (e : Fin 2) (v : (H : SSet.{u}) _⦋0⦌) : IsColimitDiagram
      (Q ≫ arrowEndpoint ((ihom L[H]).obj C) e ≫ (pre l).app C ≫ evalAtVertex v C) := by
    have he : (Q ≫ (ihom I).map ((pre l).app C)) ≫
        arrowEndpoint ((ihom (H : SSet.{u})).obj C) e ≫ evalAtVertex v C =
        Q ≫ arrowEndpoint ((ihom L[H]).obj C) e ≫ (pre l).app C ≫ evalAtVertex v C := by
      simp only [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp_assoc]
    exact he ▸ (hQBase'.symm ▸ hbC e v)
  refine ⟨Q, hQTip, isColimitDiagram_literal_varyingBase hPullback hComm hK hFilt hColim Q hQ hQColim, hQ, ?_⟩
  intro z
  let a := SSet.yonedaEquiv.symm (bK.app (op ⦋0⦌) z)
  let F' := simplicialJoinBifunctor.map (a ×ₘ 𝟙 I) ≫ F
  let t' := (simplicialJoinStdIso 0 1).inv ≫ F'
  let r (i : Fin 2) := if i = m then t' else t i
  have he : (l ▷ I) ≫ uncurry (arrowAt (bK ≫ Q) z) =
      ((H : SSet.{u}) ◁ firstSlice a I) ≫ M := by
    rw [← uncurry_pre_app, ← arrowAt_map_family, Category.assoc, hQBase']
    change uncurry (arrowAt b (bK.app (op ⦋0⦌) z)) = _
    rw [← show SSet.yonedaEquiv a = bK.app (op ⦋0⦌) z from Equiv.apply_symm_apply _ _]
    exact arrowAt_cospanComparisonFamily M a
  refine ⟨r, ?_, fun i hi ↦ ite_eq_right hi, ?_, ?_⟩
  · intro i
    dsimp only [r]
    split
    · exact (outsideArrowCylinder_at_target F a).trans hF₁
    · exact ht i
  · simp only [r, ite_eq_left rfl, t', F']
    rw [outsideTriangleSource_at, hF₀]
    exact SSet.yonedaEquiv_symm_comp (bK.app (op ⦋0⦌) z) d
  · intro i
    rw [comp_whiskerRight_assoc, he, hMAt]
    dsimp only [B, r]
    split
    · exact outsideArrowCylinder_at F a
    · exact fixedOutsideArrowCylinder_at _ _

private theorem comparisonConeAt_limit {K C : SSet.{u}}
    (Q : K ⟶ (ihom I).obj ((ihom L[H]).obj C)) (z : K _⦋0⦌) (i : Fin 2)
    (h : IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm
      ((Q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) z)))) :
    IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry (arrowAt Q z)) := by
  have hv := vertexCone_eq_slice (arrowAt Q z) (SSet.const (stdSimplex.obj₀Equiv.symm i))
  rw [SSet.yonedaEquiv_const, coneVertex_eq_unit] at hv
  have he := arrowAt_endpoint Q z i
  exact ((congrArg (fun x ↦ uncurry' ((SSet.unitHomEquiv _).symm x)) he).symm.trans hv) ▸ h

set_option backward.isDefEq.respectTransparency false in
private theorem mem_varyingBase_reduce_outside {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} {Gens : Set (I ⟶ C)}
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFilt : HigherToposTheory.IsKappaFiltered K κ)
    (hColim : ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (f : (I : SSet.{u}) ⟶ C) (t : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C))
    (ht : ∀ i, stdSimplex.δ (0 : Fin 3) ≫ t i = f)
    (m : Fin 2) (d : R[K] ⟶ C) (hd : IsColimitDiagram d)
    (hdTip : simplicialRightConePoint.app K ≫ d = outsideTriangleSource (t m))
    (hdCompact : ∀ z : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app K ≫ d).app (op ⦋0⦌) z))
    (q : (I : SSet.{u}) ⟶ (ihom L[H]).obj C)
    (hq : ∀ i : Fin 2, IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q))
    (hLeg : ∀ i, ((outsideLeg i ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q =
      centerLegTriangleMap ≫ t i)
    (hCompactStep : ∀ (r : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C)),
      (∀ i, stdSimplex.δ (0 : Fin 3) ≫ r i = f) →
      (∀ i, i ≠ m → r i = t i) →
      IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (outsideTriangleSource (r m))) →
      ∀ q' : (I : SSet.{u}) ⟶ (ihom L[H]).obj C,
        (∀ i : Fin 2, IsLimitDiagram
          (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q')) →
        (∀ i, ((outsideLeg i ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q' =
          centerLegTriangleMap ≫ r i) →
        q' ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g}) :
    q ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g} := by
  obtain ⟨Q, hQTip, hQColim, hQ, hT⟩ := exists_varyingBase_outsideCocone hPullback hComm
    hK (isFiltered_of_isKappaFiltered hFilt) hColim f t ht m d hd hdTip q hq hLeg
  have hMem := mem_strongClosure_of_comparison_colimit hK _ hQColim (fun z ↦ by
    obtain ⟨r, hr, he, hSource, hLeg'⟩ := hT z
    let b := simplicialRightConeDiagram.app K
    have hS : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (outsideTriangleSource (r m))) := by
      rw [hSource, Equiv.apply_symm_apply]
      exact hdCompact z
    change arrowAt (pullbackComparisonCocone Q) (b.app (op ⦋0⦌) z) ∈ _
    rw [show pullbackComparisonCocone Q = _ from rfl, arrowAt_map_family]
    exact hCompactStep r hr he hS (arrowAt Q (b.app (op ⦋0⦌) z))
      (fun i ↦ comparisonConeAt_limit Q _ i (hQ i _)) hLeg')
  let j : P ⟶ R[K] := simplicialRightConePoint.app K
  have he : arrowAt (pullbackComparisonCocone Q) (simplicialRightConeVertex K) =
      q ≫ evalAtVertex pullbackConeApex C := by
    change arrowAt (Q ≫ (ihom I).map (evalAtVertex pullbackConeApex C)) (SSet.yonedaEquiv j) = _
    rw [arrowAt_map_family, arrowAt_comp_vertex, hQTip, functionSpaceDiagramPoint, Equiv.apply_symm_apply,
      DiagonalTransport.functionSpaceVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]
  exact he ▸ hMem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The varying-base successor comparison in HTT Proposition 6.2.1.2,
pp. 574–575. The three compact presentations are taken at the original
outside objects and old base. The edge in the conclusion is the apex of
the supplied comparison of the original pullback cones. -/
theorem mem_varyingBase_successor {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} {Gens : Set (I ⟶ C)}
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hPushout : ∀ d : (S : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hCompact : HasCompactPullbackApex.{u,v,w} C κ)
    (hStar : ∀ ⦃d⦄, CompactGenerators.{u,v,w} κ Gens d →
      IsClosedUnderPullbacksFrom (fun _ ↦ True)
        (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g}) d)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hColim : ∀ (T : SSet.{u}), FunctorToTypes.Small.{w} T → ∀ d : T ⟶ C, ∃ c, IsInfinityColimit d c)
    (hK : FunctorToTypes.Small.{w} K) (hFilt : HigherToposTheory.IsKappaFiltered K κ)
    (cY : R[K] ⟶ C) (hcY : IsColimitDiagram cY)
    (hYCompact : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app K ≫ cY).app (op ⦋0⦌) x))
    (u : (I : SSet.{u}) ⟶ C) (hu : CompactGenerators.{u,v,w} κ Gens u)
    (c : R[(S : SSet.{u})] ⟶ C) (hc : IsColimitDiagram c)
    (hGen : horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (S : SSet.{u}) ≫ c = u)
    (hY : simplicialRightConePoint.app K ≫ cY = stdSimplex.δ (1 : Fin 2) ≫ attachmentBaseLeg ≫ c)
    (t : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C))
    (ht : ∀ i, stdSimplex.δ (0 : Fin 3) ≫ t i = attachmentBaseLeg ≫ c)
    (hOutside : ∀ i : Fin 2, ∃ T : SSet.{u}, T.Quasicategory ∧ FunctorToTypes.Small.{w} T ∧
      HigherToposTheory.IsKappaFiltered T κ ∧ ∃ d : R[T] ⟶ C, IsColimitDiagram d ∧
        simplicialRightConePoint.app T ≫ d = outsideTriangleSource (t i) ∧
        ∀ x : T _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
          ((simplicialRightConeDiagram.app T ≫ d).app (op ⦋0⦌) x))
    (q : (I : SSet.{u}) ⟶ (ihom L[H]).obj C)
    (hq : ∀ i : Fin 2, IsLimitDiagram
      (secondSlice L[H] (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry q))
    (hLeg : ∀ i, ((outsideLeg i ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q = centerLegTriangleMap ≫ t i) :
    q ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ Gens g} := by
  obtain ⟨T₀, hQ₀, hSmall₀, hFilt₀, d₀, hd₀, hTip₀, hκ₀⟩ := hOutside 0
  obtain ⟨T₁, hQ₁, hSmall₁, hFilt₁, d₁, hd₁, hTip₁, hκ₁⟩ := hOutside 1
  let : T₀.Quasicategory := hQ₀
  let : T₁.Quasicategory := hQ₁
  refine mem_varyingBase_reduce_outside hPullback hComm hSmall₀ hFilt₀ (hColim T₀ hSmall₀)
    (attachmentBaseLeg ≫ c) t ht 0 d₀ hd₀ hTip₀ hκ₀ q hq hLeg ?_
  intro r hr hFixed hLeft q' hq' hLeg'
  have hFix : r 1 = t 1 := hFixed 1 (by decide)
  refine mem_varyingBase_reduce_outside hPullback hComm hSmall₁ hFilt₁ (hColim T₁ hSmall₁)
    (attachmentBaseLeg ≫ c) r hr 1 d₁ hd₁ ?_ hκ₁ q' hq' hLeg' ?_
  · rwa [hFix]
  · intro s hs hFixed' hRight q'' hq'' hLeg''
    have hLeft' : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (outsideTriangleSource (s 0))) := by
      rwa [hFixed' 0 (by decide)]
    exact mem_varyingBase_successor_of_compactOutside hPullback hPushout hC hCompact hStar hComm hColim
      hK hFilt cY hcY hYCompact u hu c hc hGen hY (s 0) (s 1) (hs 0) (hs 1)
      hLeft' hRight q'' hq'' (hLeg'' 0) (hLeg'' 1)

/-- The center vertex of the actual cospan. -/
abbrev cospanCenter : (H : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂)

/-- The two outside vertices of the actual cospan. -/
abbrev cospanOutside (i : Fin 2) : (H : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
    Fin.cases horn₂₂.ι₀₂ (fun _ ↦ horn₂₂.ι₁₂) i)

private theorem cospan_vertex_center_or_outside (x : (H : SSet.{u}) _⦋0⦌) :
    x = cospanCenter ∨ ∃ i, x = cospanOutside i := by
  rcases cospan_point_on_leg (SSet.yonedaEquiv.symm x) with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h := congrArg SSet.yonedaEquiv hi
    rw [Equiv.apply_symm_apply] at h
    fin_cases i
    · right
      refine ⟨0, ?_⟩
      exact h.trans (congrArg (fun a ↦ SSet.yonedaEquiv (a ≫ horn₂₂.ι₀₂)) stdSimplex.δ_one_eq_const.symm)
    · left
      exact h.trans (congrArg (fun a ↦ SSet.yonedaEquiv (a ≫ horn₂₂.ι₀₂)) stdSimplex.δ_zero_eq_const.symm)
  · have h := congrArg SSet.yonedaEquiv hi
    rw [Equiv.apply_symm_apply] at h
    fin_cases i
    · right
      refine ⟨1, ?_⟩
      exact h.trans (congrArg (fun a ↦ SSet.yonedaEquiv (a ≫ horn₂₂.ι₁₂)) stdSimplex.δ_one_eq_const.symm)
    · left
      exact h.trans (congrArg SSet.yonedaEquiv (congrArg (· ≫ horn₂₂.ι₁₂) stdSimplex.δ_zero_eq_const.symm
        |>.trans horn₂₂.isPushout.w.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The varying-base comparison at a filtered limit stage, as on p. 574
of HTT Proposition 6.2.1.2. The initial pullback is fixed, the two outside
objects are fixed, and the moving center cocone is the prescribed
colimit. The original comparison at the apex is the colimit of the
original stage comparisons. -/
theorem isColimitDiagram_varyingBase_limit {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hK : FunctorToTypes.Small.{w} K) (hFilt : HigherToposTheory.IsFiltered K)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (Q : R[K] ⟶ (ihom I).obj ((ihom L[H]).obj C))
    (hPullbacks : ∀ (i : Fin 2) (x : R[K] _⦋0⦌),
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm
        ((Q ≫ arrowEndpoint ((ihom L[H]).obj C) i).app (op ⦋0⦌) x))))
    (hSource : ∃ y, Q ≫ arrowEndpoint ((ihom L[H]).obj C) 0 = SSet.const y)
    (hOutside : ∀ i : Fin 2, ∃ v, Q ≫ arrowEndpoint ((ihom L[H]).obj C) 1 ≫
      (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex (cospanOutside i) C = SSet.const v)
    (hCenter : IsColimitDiagram (Q ≫ arrowEndpoint ((ihom L[H]).obj C) 1 ≫
      (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex cospanCenter C)) :
    IsColimitDiagram (pullbackComparisonCocone Q) := by
  apply isColimitDiagram_literal_varyingBase hPullback hComm hK hFilt hColim Q hPullbacks
  intro i v
  fin_cases i
  · obtain ⟨y, hy⟩ := hSource
    change IsColimitDiagram (Q ≫ arrowEndpoint ((ihom L[H]).obj C) 0 ≫
      (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex v C)
    rw [← Category.assoc Q, hy, SSet.const_comp]
    exact isColimitDiagram_constant_at_filtered_limit hFilt _
  · change IsColimitDiagram (Q ≫ arrowEndpoint ((ihom L[H]).obj C) 1 ≫
      (pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex v C)
    rcases cospan_vertex_center_or_outside v with rfl | ⟨i, rfl⟩
    · exact hCenter
    · obtain ⟨x, hx⟩ := hOutside i
      rw [hx]
      exact isColimitDiagram_constant_at_filtered_limit hFilt x

end

end HigherToposTheory.PullbackStableSaturation
