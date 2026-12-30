module

public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.PresentableSectionLocalization
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter6.FilteredToposEvaluation
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import all HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.CartesianSectionColimits
import all HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Accessible limit-preserving functors and Cartesian sections

Tools for the printed proof of
[HTT Theorem 5.5.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=490)
(April 9, 2017, printed p. 472). The functors in `Pr^R` are the accessible functors which
preserve small limits. This file shows that these two conditions are invariant under homotopy,
categorical equivalences and the one-step universe lift.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Invariance of limit preservation and accessibility -/

/-- Preservation of `u`-small limits transfers across categorical equivalences and homotopies. -/
theorem preservesSmallLimits_iff_of_homotopic_equivalences {A A' B B' : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] [B'.Quasicategory]
    {u₁ : A ⟶ A'} {u₀ : B ⟶ B'} (hu₁ : SSet.categoricalEquivalences u₁)
    (hu₀ : SSet.categoricalEquivalences u₀)
    {F : A ⟶ B} {g : A' ⟶ B'} (h : AreHomotopic (u₁ ≫ g) (F ≫ u₀)) :
    PreservesSmallLimits.{u, v} F ↔ PreservesSmallLimits.{u, v} g := by
  constructor
  · intro hF K _ q hq
    obtain ⟨v₁, _, hv₁u₁⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u₁).1 hu₁
    have hv₁u₁H : AreHomotopic (v₁ ≫ u₁) (𝟙 A') :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁u₁
    have hqv₁ : IsLimitDiagram (q ≫ v₁) := by
      have hComp : AreHomotopic ((q ≫ v₁) ≫ u₁) q := by
        simpa only [Category.assoc, Category.comp_id] using hv₁u₁H.comp_left q
      exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hu₁ (q ≫ v₁)).1
        ((isLimitDiagram_iff_of_areHomotopic hComp).2 hq)
    have hqv₁F : IsLimitDiagram ((q ≫ v₁) ≫ F) := hF (q ≫ v₁) hqv₁
    have hqv₁Fu₀ : IsLimitDiagram (((q ≫ v₁) ≫ F) ≫ u₀) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences hu₀ _).2 hqv₁F
    have hEq1 : AreHomotopic (((q ≫ v₁) ≫ F) ≫ u₀) (q ≫ (v₁ ≫ u₁) ≫ g) := by
      simpa only [Category.assoc] using h.symm.comp_left (q ≫ v₁)
    have hEq2 : AreHomotopic (q ≫ (v₁ ≫ u₁) ≫ g) (q ≫ g) := by
      simpa only [Category.assoc, Category.id_comp] using (hv₁u₁H.comp_right g).comp_left q
    exact (isLimitDiagram_iff_of_areHomotopic (hEq1.trans hEq2)).1 hqv₁Fu₀
  · intro hg K _ q hq
    have hqu₁ : IsLimitDiagram (q ≫ u₁) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences hu₁ q).2 hq
    have hqu₁g : IsLimitDiagram ((q ≫ u₁) ≫ g) := hg (q ≫ u₁) hqu₁
    have hEq : AreHomotopic ((q ≫ u₁) ≫ g) ((q ≫ F) ≫ u₀) := by
      simpa only [Category.assoc] using h.comp_left q
    exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hu₀ (q ≫ F)).1
      ((isLimitDiagram_iff_of_areHomotopic hEq).1 hqu₁g)

/-- `κ`-continuity transfers across categorical equivalences and homotopies. -/
theorem isSmallKappaContinuous_iff_of_homotopic_equivalences {A A' B B' : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] [B'.Quasicategory]
    {u₁ : A ⟶ A'} {u₀ : B ⟶ B'} (hu₁ : SSet.categoricalEquivalences u₁)
    (hu₀ : SSet.categoricalEquivalences u₀)
    {F : A ⟶ B} {g : A' ⟶ B'} (h : AreHomotopic (u₁ ≫ g) (F ≫ u₀)) (κ : Cardinal.{u}) :
    IsSmallKappaContinuous.{v, u, u} F κ ↔ IsSmallKappaContinuous.{v, u, u} g κ := by
  obtain ⟨v₁, hv₁u₁', hv₁u₁⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u₁).1 hu₁
  have hv₁ : SSet.categoricalEquivalences v₁ :=
    (SSet.categoricalEquivalences_iff_exists_inverse v₁).2 ⟨u₁, hv₁u₁, hv₁u₁'⟩
  have hv₁u₁H : AreHomotopic (v₁ ≫ u₁) (𝟙 A') :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁u₁
  constructor
  · intro hF
    refine ⟨hasSmallKappaFilteredColimits_of_categoricalEquivalences hu₁ hF.domain, inferInstance,
      fun {K} _ hK q hq ↦ ?_⟩
    have hqv₁ : IsColimitDiagram (q ≫ v₁) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hv₁ q).2 hq
    have hqv₁F : IsColimitDiagram ((q ≫ v₁) ≫ F) := hF.preserves_colimit hK (q ≫ v₁) hqv₁
    have hqv₁Fu₀ : IsColimitDiagram (((q ≫ v₁) ≫ F) ≫ u₀) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₀ _).2 hqv₁F
    have hEq1 : AreHomotopic (((q ≫ v₁) ≫ F) ≫ u₀) (q ≫ (v₁ ≫ u₁) ≫ g) := by
      simpa only [Category.assoc] using h.symm.comp_left (q ≫ v₁)
    have hEq2 : AreHomotopic (q ≫ (v₁ ≫ u₁) ≫ g) (q ≫ g) := by
      simpa only [Category.assoc, Category.id_comp] using (hv₁u₁H.comp_right g).comp_left q
    exact (isColimitDiagram_iff_of_areHomotopic (hEq1.trans hEq2)).1 hqv₁Fu₀
  · intro hg
    refine ⟨hasSmallKappaFilteredColimits_of_categoricalEquivalences hv₁ hg.domain, inferInstance,
      fun {K} _ hK q hq ↦ ?_⟩
    have hqu₁ : IsColimitDiagram (q ≫ u₁) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₁ q).2 hq
    have hqu₁g : IsColimitDiagram ((q ≫ u₁) ≫ g) := hg.preserves_colimit hK (q ≫ u₁) hqu₁
    have hEq : AreHomotopic ((q ≫ u₁) ≫ g) ((q ≫ F) ≫ u₀) := by
      simpa only [Category.assoc] using h.comp_left q
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hu₀ (q ≫ F)).1
      ((isColimitDiagram_iff_of_areHomotopic hEq).1 hqu₁g)

/-- Accessibility of a functor transfers across categorical equivalences and homotopies. -/
theorem isAccessibleFunctor_iff_of_homotopic_equivalences {A A' B B' : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] [B'.Quasicategory]
    {u₁ : A ⟶ A'} {u₀ : B ⟶ B'} (hu₁ : SSet.categoricalEquivalences u₁)
    (hu₀ : SSet.categoricalEquivalences u₀)
    {F : A ⟶ B} {g : A' ⟶ B'} (h : AreHomotopic (u₁ ≫ g) (F ≫ u₀)) :
    IsAccessibleFunctor.{u, v} F ↔ IsAccessibleFunctor.{u, v} g :=
  exists_congr fun κ ↦ isSmallKappaContinuous_iff_of_homotopic_equivalences hu₁ hu₀ h κ

/-- Preservation of `u`-small limits is preservation of `u`-small colimits by the opposite
functor. -/
theorem preservesSmallLimits_iff_preservesSmallColimits_op {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B) :
    PreservesSmallLimits.{u, v} F ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} (opFunctor.map F) := by
  constructor
  · intro hF K hK c hc
    let εA := opFunctorCompOpFunctorIso.app A
    let εB := opFunctorCompOpFunctorIso.app B
    let : A.op.Quasicategory := quasicategory_op
    let : ((opFunctor ⋙ opFunctor).obj A).Quasicategory := quasicategory_op (X := A.op)
    let : B.op.Quasicategory := quasicategory_op
    let : ((opFunctor ⋙ opFunctor).obj B).Quasicategory := quasicategory_op (X := B.op)
    let : ((𝟭 SSet).obj A).Quasicategory := ‹A.Quasicategory›
    let : ((𝟭 SSet).obj B).Quasicategory := ‹B.Quasicategory›
    have : FunctorToTypes.Small.{u} (SimplexCategory.rev.op ⋙ (𝟭 SSet).obj K) := fun n ↦ hK _
    have hq : IsLimitDiagram (oppositeCoconeDiagram c ≫ εA.hom) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso εA.hom) _).2
        ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc)
    have hqF := hF _ hq
    have hnat : εA.hom ≫ F = opFunctor.map (opFunctor.map F) ≫ εB.hom :=
      (opFunctorCompOpFunctorIso.hom.naturality F).symm
    have hEq : (oppositeCoconeDiagram c ≫ εA.hom) ≫ F =
        oppositeCoconeDiagram (c ≫ opFunctor.map F) ≫ εB.hom := by
      rw [Category.assoc, hnat, ← Category.assoc]
      exact congrArg (· ≫ εB.hom) (oppositeCoconeDiagram_postcomp c (opFunctor.map F)).symm
    have hqF' : IsLimitDiagram (oppositeCoconeDiagram (c ≫ opFunctor.map F) ≫ εB.hom) :=
      hEq ▸ hqF
    exact (isColimitDiagram_iff_isLimitDiagram_opposite _).2
      ((isLimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso εB.hom) _).1 hqF')
  · intro hF K hK q hq
    let : A.op.Quasicategory := quasicategory_op
    let : B.op.Quasicategory := quasicategory_op
    have : FunctorToTypes.Small.{u} K.op := fun n ↦ hK _
    have h := hF _ ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
    have hEq : oppositeLimitConeDiagram q ≫ opFunctor.map F = oppositeLimitConeDiagram (q ≫ F) := by
      dsimp only [oppositeLimitConeDiagram]
      rw [Functor.map_comp, Category.assoc]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2 (hEq ▸ h)

/-- Preservation of `u`-small limits is invariant under the one-step universe lift. -/
theorem preservesSmallLimits_ulift_iff {C D : SSet.{max u v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) :
    PreservesSmallLimits.{u, max u v + 1} ((SSet.uliftFunctor.{max u v + 1, max u v}).map F) ↔
      PreservesSmallLimits.{u, max u v} F := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj C).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  rw [preservesSmallLimits_iff_preservesSmallColimits_op,
    preservesSmallLimits_iff_preservesSmallColimits_op]
  exact preservesSmallColimits_ulift_iff.{u, v} (opFunctor.map F)

/-- `κ`-continuity is invariant under the one-step universe lift. -/
theorem isSmallKappaContinuous_ulift_map_iff {C D : SSet.{max u v}} [D.Quasicategory]
    (F : C ⟶ D) (κ : Cardinal.{u}) :
    IsSmallKappaContinuous.{max u v + 1, u, u}
        ((SSet.uliftFunctor.{max u v + 1, max u v}).map F) κ ↔
      IsSmallKappaContinuous.{max u v, u, u} F κ := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let : (L.obj D).Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  refine (isSmallKappaContinuous_ulift_iff.{max u v, u, u} (C := C) (D := L.obj D) (κ := κ)
    (L.map F)).trans ?_
  have hEq : ∀ {K : SSet.{max u v}} (c : simplicialRightCone K ⟶ C),
      (LeanFormalizations.Quasicategories.uliftJoinStdIso.{max u v, max u v + 1} K ⦋0⦌).inv ≫
        L.map c ≫ L.map F = IndAmbient.liftCone.{max u v, max u v + 1} (c ≫ F) := by
    intro K c
    exact congrArg (_ ≫ ·) (L.map_comp c F).symm
  constructor
  · rintro ⟨hC, h⟩
    refine ⟨hC, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} (c ≫ F)).1
      (hEq c ▸ h hK c hc)
  · intro h
    refine ⟨h.domain, fun {K} _ hK c hc ↦ ?_⟩
    exact (hEq c).symm ▸ (IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1}
      (c ≫ F)).2 (h.preserves_colimit hK c hc)

/-- Accessibility of a functor is invariant under the one-step universe lift. -/
theorem isAccessibleFunctor_ulift_iff {C D : SSet.{max u v}} [D.Quasicategory] (F : C ⟶ D) :
    IsAccessibleFunctor.{u, max u v + 1} ((SSet.uliftFunctor.{max u v + 1, max u v}).map F) ↔
      IsAccessibleFunctor.{u, max u v} F :=
  exists_congr fun κ ↦ isSmallKappaContinuous_ulift_map_iff.{u, v} F κ

/-! ### Evaluation and restriction of Cartesian sections -/

section CartesianSections

open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap

variable {X S : SSet.{v}} (p : X ⟶ S)

/-- Restricting Cartesian sections along `i : S' ⟶ S` and then evaluating at a vertex `s'` of
`S'` is evaluation at `i(s')`, up to the identification of the strict fibers. -/
@[reassoc]
theorem cartesianSectionsRestriction_comp_evaluation {S' : SSet.{v}}
    (hp : IsCartesianFibration p) (i : S' ⟶ S) (s' : S' _⦋0⦌) :
    cartesianSectionsRestriction p hp i ≫
        cartesianSectionsEvaluation (pullback.snd p i) s' ≫ (strictFiberPullbackIso p i s').hom =
      cartesianSectionsEvaluation p (i.app (op ⦋0⦌) s') := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, strictFiberPullbackIso_hom_fst]
    dsimp only [cartesianSectionsEvaluation]
    simp only [Category.assoc]
    rw [comp_strictFiberSectionEvaluation_fst p (i.app (op ⦋0⦌) s') (cartesianSections p).ι,
      comp_strictFiberSectionEvaluation_fst_assoc (pullback.snd p i) s'
        (cartesianSections (pullback.snd p i)).ι]
    have hlift : cartesianSectionsRestriction p hp i ≫
        lift (SSet.const s') (𝟙 (cartesianSections (pullback.snd p i) : SSet.{v})) =
        lift (SSet.const s') (𝟙 (cartesianSections p : SSet.{v})) ≫
          (S' ◁ cartesianSectionsRestriction p hp i) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
          lift_snd_assoc, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, hlift, Category.assoc, Category.assoc,
      ← Category.assoc (S' ◁ cartesianSectionsRestriction p hp i),
      ← sectionSpaceHomEquiv_comp_parameter (pullback.snd p i) (𝟙 S')
        (cartesianSections (pullback.snd p i)).ι (cartesianSectionsRestriction p hp i),
      cartesianSectionsRestriction_ι_family p hp i, ← Category.assoc]
    have hpt : lift (SSet.const s') (𝟙 (cartesianSections p : SSet.{v})) ≫
        (i ▷ (cartesianSections p : SSet.{v})) =
        lift (SSet.const (i.app (op ⦋0⦌) s')) (𝟙 (cartesianSections p : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
    rw [hpt]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem eqToHom_pointSectionSpaceIso_fst' {E B : SSet.{v}} (q : E ⟶ B)
    {v₁ v₂ : (Δ[0] : SSet.{v}) ⟶ B} (h : v₁ = v₂) :
    eqToHom (congrArg (sectionSpace q) h) ≫ (pointSectionSpaceIso q v₂).hom ≫ pullback.fst q v₂ =
      (pointSectionSpaceIso q v₁).hom ≫ pullback.fst q v₁ := by
  subst h; simp

/-- Evaluation of Cartesian sections at a vertex `v` whose inclusion is right anodyne is a
trivial Kan fibration. -/
theorem trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne
    (hp : IsCartesianFibration p) (v : S _⦋0⦌)
    (hv : rightAnodyneExtensions (SSet.const (X := (Δ[0] : SSet.{v})) v)) :
    trivialKanFibrations (cartesianSectionsEvaluation p v) := by
  have hTrivRes : trivialKanFibrations
      (cartesianSectionsRestriction p hp (SSet.const (X := (Δ[0] : SSet.{v})) v)) :=
    trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne p hp hv
  let p₀ := pullback.snd p (SSet.const (X := (Δ[0] : SSet.{v})) v)
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hp
  have htop : cartesianSections p₀ = ⊤ := by
    apply le_antisymm le_top
    have hrange : SSet.Subcomplex.range (𝟙 (sectionSpace p₀ (𝟙 Δ[0]))) = ⊤ := by
      ext d x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    rw [← hrange]
    refine (range_le_cartesianSections_iff p₀ (𝟙 _)).2 fun _ e ↦ ?_
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, SSet.const_comp]
    exact hp₀.isCartesianEdge_const _
  let eSub : (cartesianSections p₀ : SSet.{v}) ≅ sectionSpace p₀ (𝟙 Δ[0]) :=
    Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _
  let eEval : sectionSpace p₀ (𝟙 Δ[0]) ≅ pullback p (SSet.const (X := (Δ[0] : SSet.{v})) v) :=
    pointSectionSpaceIso p₀ (𝟙 Δ[0]) ≪≫
      { hom := pullback.fst p₀ (𝟙 Δ[0])
        inv := pullback.lift (𝟙 _) p₀ (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
  have hfac : cartesianSectionsRestriction p hp (SSet.const v) ≫ eSub.hom ≫ eEval.hom =
      cartesianSectionsEvaluation p v := by
    apply pullback.hom_ext
    · dsimp only [cartesianSectionsEvaluation, eSub, eEval]
      rw [Category.assoc (cartesianSections p).ι,
        comp_strictFiberSectionEvaluation_fst p v (cartesianSections p).ι]
      have hsec : sectionSpaceRestriction (𝟙 Δ[0]) p₀ (𝟙 Δ[0]) =
          eqToHom (congrArg (sectionSpace p₀) (Category.id_comp (𝟙 Δ[0])).symm) := by
        apply (sectionSpaceHomEquiv p₀ _ _).injective
        apply Subtype.ext
        rw [← Category.id_comp (sectionSpaceRestriction _ _ _),
          sectionSpaceHomEquiv_comp_restriction]
        have hcast : ∀ {b₁ b₂ : (Δ[0] : SSet.{v}) ⟶ Δ[0]} (hb : b₁ = b₂)
            (f : sectionSpace p₀ (𝟙 Δ[0]) ⟶ sectionSpace p₀ b₁),
            (sectionSpaceHomEquiv p₀ b₂ _ (f ≫ eqToHom (congrArg (sectionSpace p₀) hb))).val =
              (sectionSpaceHomEquiv p₀ b₁ _ f).val := by
          intro _ _ hb _; subst hb; simp
        rw [← Category.id_comp (eqToHom _), hcast (Category.id_comp (𝟙 Δ[0])).symm,
          id_whiskerRight, Category.id_comp]
      have hEvalFst : (pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom ≫ pullback.fst p₀ (𝟙 Δ[0]) =
          pointSectionEvaluation p₀ (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ pullback.fst p₀ (𝟙 Δ[0] ≫ 𝟙 Δ[0]) := by
        dsimp only [pointSectionEvaluation]
        rw [hsec, Category.assoc,
          eqToHom_pointSectionSpaceIso_fst' p₀ (Category.id_comp (𝟙 Δ[0])).symm]
      change (cartesianSectionsRestriction p hp (SSet.const v) ≫
          ((Subcomplex.eqToIso htop).hom ≫ (Subcomplex.topIso _).hom) ≫
          ((pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom ≫ pullback.fst p₀ (𝟙 Δ[0]))) ≫
          pullback.fst p (SSet.const v) = _
      have hSub : (Subcomplex.eqToIso htop).hom ≫ (Subcomplex.topIso _).hom =
          (cartesianSections p₀).ι := rfl
      rw [hSub, hEvalFst, ← Category.assoc, ← Category.assoc,
        Category.assoc (cartesianSectionsRestriction p hp (SSet.const v) ≫ (cartesianSections p₀).ι),
        pointSectionEvaluation_fst_eq_family p₀ (𝟙 Δ[0]) (𝟙 Δ[0]),
        id_whiskerRight, Category.id_comp, Category.assoc,
        cartesianSectionsRestriction_ι_family p hp (SSet.const v),
        ← Category.assoc]
      congr 1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hfac]
  exact trivialKanFibrations.comp_mem _ _ hTrivRes
    (trivialKanFibrations.of_isIso (eSub.hom ≫ eEval.hom))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of Cartesian sections, as a map of marked section objects. For a Cartesian
fibrant `Z` over `S♯`, the restriction map on Cartesian sections of `Z` along `i` is a
categorical equivalence as soon as the restriction map `markedSectionRestriction i Z` of HTT
§3.3.3 is one. -/
theorem categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction
    {S' : SSet.{v}} (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : IsCartesianFibration Z.hom.hom) (i : S' ⟶ S)
    (h : SSet.categoricalEquivalences (MarkedSSet.markedSectionRestriction i Z).hom) :
    SSet.categoricalEquivalences (cartesianSectionsRestriction Z.hom.hom hp i) := by
  let q := Z.hom.hom
  let Ssharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S)
  let S'sharp := MarkedSSetOver.mk (MarkedSSet.sharp.obj S') i
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural q hp) q
  let f : S'sharp ⟶ Ssharp := Over.homMk (MarkedSSet.sharp.map i) (by
    apply MarkedSSet.Hom.ext
    change i ≫ 𝟙 S = i
    exact Category.comp_id i)
  let eTop := cartesianSectionsIsoFlatMapOver q hp
  let eBot := cartesianSectionsPullbackIsoFlatMapOver q i hp
  have hcomm : cartesianSectionsRestriction q hp i ≫ eBot.hom =
      eTop.hom ≫ MarkedSSet.flatMapOverPrecomp f Xnat := by
    apply (MarkedSSet.flatMapOverEquiv _ S'sharp Xnat).injective
    apply Subtype.ext
    apply MarkedSSet.Hom.ext
    rw [MarkedSSet.flatMapOverEquiv_comp_precomp]
    have hBot := congrArg MarkedSSet.Hom.hom
      (MarkedSSet.flatMapOverEquiv_comp_parameter S'sharp Xnat
        (cartesianSectionsRestriction q hp i) eBot.hom)
    rw [hBot]
    dsimp only [eBot, cartesianSectionsPullbackIsoFlatMapOver, cartesianSectionsPullbackToFlatMapOver,
      eTop, cartesianSectionsIsoFlatMapOver, cartesianSectionsToFlatMapOver]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    change (cartesianSectionsRestriction q hp i ▷ S') ≫ (β_ _ S').hom ≫ _ =
      ((cartesianSections q : SSet.{v}) ◁ i) ≫ (β_ _ S).hom ≫ _
    rw [BraidedCategory.braiding_naturality_left_assoc,
      ← Category.assoc _ _ (pullback.fst q i), ← sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cartesianSectionsRestriction]
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp only
    rw [pullback.lift_fst, ← Category.assoc, ← Category.assoc]
    congr 1
  have h₁ : SSet.categoricalEquivalences (cartesianSectionsRestriction q hp i) ↔
      SSet.categoricalEquivalences (MarkedSSet.flatMapOverPrecomp f Xnat) :=
    SSet.categoricalEquivalences.arrow_mk_iso_iff (Arrow.isoMk eTop eBot hcomm.symm)
  -- The natural marking of `q` is the marking of `Z`.
  obtain ⟨-, hm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ
  let a : Xnat.left ⟶ Z.left :=
    { hom := 𝟙 _
      map_mem := fun {e} he ↦ by exact (hm e).2 he }
  let b : Z.left ⟶ Xnat.left :=
    { hom := 𝟙 _
      map_mem := fun {e} he ↦ by exact (hm e).1 he }
  let e : Xnat ≅ Z :=
    Over.isoMk { hom := a, inv := b, hom_inv_id := rfl, inv_hom_id := rfl } rfl
  have hpost (X : MarkedSSetOver S) :
      IsIso (MarkedSSet.markedMapOverPostcomp X e.hom).hom :=
    ⟨⟨(MarkedSSet.markedMapOverPostcomp X e.inv).hom,
      by rw [← MarkedSSet.comp_hom, ← MarkedSSet.markedMapOverPostcomp_comp, e.hom_inv_id,
        MarkedSSet.markedMapOverPostcomp_id]; rfl,
      by rw [← MarkedSSet.comp_hom, ← MarkedSSet.markedMapOverPostcomp_comp, e.inv_hom_id,
        MarkedSSet.markedMapOverPostcomp_id]; rfl⟩⟩
  have hsq := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.markedMapOverPrecomp_comp_postcomp f e.hom)
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom] at hsq
  have h₂ : SSet.categoricalEquivalences (MarkedSSet.flatMapOverPrecomp f Xnat) ↔
      SSet.categoricalEquivalences (MarkedSSet.flatMapOverPrecomp f Z) :=
    SSet.categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk (asIso (MarkedSSet.markedMapOverPostcomp Ssharp e.hom).hom)
        (asIso (MarkedSSet.markedMapOverPostcomp S'sharp e.hom).hom) hsq.symm)
  have hR : MarkedSSet.markedSectionRestriction i Z =
      MarkedSSet.markedMapOverPrecomp f Z ≫ (MarkedSSet.markedSectionPullbackIso i Z).hom := rfl
  have h₃ : SSet.categoricalEquivalences (MarkedSSet.flatMapOverPrecomp f Z) := by
    let pullbackIso := MarkedSSet.forget.mapIso (MarkedSSet.markedSectionPullbackIso i Z)
    have : IsIso pullbackIso.hom :=
      ⟨⟨pullbackIso.inv, pullbackIso.hom_inv_id, pullbackIso.inv_hom_id⟩⟩
    refine (SSet.categoricalEquivalences.cancel_right_of_respectsIso
      (MarkedSSet.flatMapOverPrecomp f Z) pullbackIso.hom).1 ?_
    rw [hR, MarkedSSet.comp_hom] at h
    exact h
  exact h₁.2 (h₂.2 h₃)

namespace CartesianSections

/-- The naturally marked object of a Cartesian fibration over `S`. -/
abbrev naturalOver {E : SSet.{v}} (q : E ⟶ S) (hq : IsCartesianFibration q) : MarkedSSetOver S :=
  MarkedSSetOver.mk (MarkedSSet.natural q hq) q

theorem rlp_naturalOver {E : SSet.{v}} (q : E ⟶ S) (hq : IsCartesianFibration q) :
    MarkedSSet.markedAnodyne.rlp (naturalOver q hq).hom :=
  (MarkedSSet.rlp_markedAnodyne_toSharp_iff (MarkedSSet.natural q hq) q).2 ⟨hq, fun _ ↦ Iff.rfl⟩

/-- A Cartesian fibrant object over `S♯` is its underlying Cartesian fibration with the natural
marking. -/
def naturalOverIso (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hq : IsCartesianFibration Z.hom.hom) : naturalOver Z.hom.hom hq ≅ Z := by
  have hm := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ).2
  exact Over.isoMk
    { hom := { hom := 𝟙 _, map_mem := fun {e} he ↦ (hm e).2 he }
      inv := { hom := 𝟙 _, map_mem := fun {e} he ↦ (hm e).1 he }
      hom_inv_id := rfl
      inv_hom_id := rfl } rfl

/-- The pullback of a Cartesian fibrant object over `S♯` along `j : S' ⟶ S` is the naturally
marked pullback of its underlying Cartesian fibration. -/
def naturalOverPullbackIso {S' : SSet.{v}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (j : S' ⟶ S)
    (hq : IsCartesianFibration (pullback.snd Z.hom.hom j)) :
    naturalOver (pullback.snd Z.hom.hom j) hq ≅ (Over.pullback (MarkedSSet.sharp.map j)).obj Z := by
  let M := (Over.pullback (MarkedSSet.sharp.map j)).obj Z
  have hM : MarkedSSet.markedAnodyne.rlp M.hom := MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ
  obtain ⟨hMc, hMm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff M.left M.hom.hom).1 hM
  have hpb := (IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map j)).map MarkedSSet.forget
  let φ : M.left.obj ≅ pullback Z.hom.hom j := hpb.isoPullback
  have hφ : φ.hom ≫ pullback.snd Z.hom.hom j = M.hom.hom := hpb.isoPullback_hom_snd
  have hsq : IsPullback φ.hom M.hom.hom (pullback.snd Z.hom.hom j) (𝟙 S') :=
    IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
  have hmark (e : (Δ[1] : SSet.{v}) ⟶ M.left.obj) :
      e ∈ M.left.marked ↔ IsCartesianEdge (pullback.snd Z.hom.hom j) (e ≫ φ.hom) :=
    (hMm e).trans (hq.isCartesianEdge_iff_of_isPullback hsq e)
  let a : MarkedSSet.natural (pullback.snd Z.hom.hom j) hq ⟶ M.left :=
    { hom := φ.inv
      map_mem := fun {e} he ↦ (hmark _).2 (by
        have h' : (e ≫ φ.inv) ≫ φ.hom = e :=
          (Category.assoc e φ.inv φ.hom).trans
            ((congrArg (e ≫ ·) φ.inv_hom_id).trans (Category.comp_id e))
        exact (congrArg (IsCartesianEdge (pullback.snd Z.hom.hom j)) h').mpr he) }
  let b : M.left ⟶ MarkedSSet.natural (pullback.snd Z.hom.hom j) hq :=
    { hom := φ.hom
      map_mem := fun {e} he ↦ (hmark e).1 he }
  refine Over.isoMk
    { hom := a, inv := b
      hom_inv_id := MarkedSSet.Hom.ext φ.inv_hom_id
      inv_hom_id := MarkedSSet.Hom.ext φ.hom_inv_id } ?_
  apply MarkedSSet.Hom.ext
  change φ.inv ≫ M.hom.hom = pullback.snd Z.hom.hom j
  rw [← hφ, Iso.inv_hom_id_assoc]

end CartesianSections

open CartesianSections

/-- The classifier pullback of a composite is the pullback of the classifier pullback. -/
def cartesianClassifierPullbackCompIso {S S' : SSet.{u + 1}} (j : S' ⟶ S)
    (χ : S ⟶ catInfinity.{u}.op) :
    (Over.pullback (MarkedSSet.sharp.map j)).obj (cartesianClassifierPullback χ) ≅
      cartesianClassifierPullback (j ≫ χ) :=
  ((Over.pullbackComp (MarkedSSet.sharp.map j)
      (MarkedSSet.sharp.map (χ ≫ catInfinity.oppositeIso.hom))).app
        ambientMarkedUniversalProjection).symm ≪≫
    eqToIso (congrArg (fun m ↦ (Over.pullback m).obj ambientMarkedUniversalProjection)
      (by rw [← Functor.map_comp, Category.assoc]))

namespace CartesianSections

/-- A Cartesian fibrant object which is isomorphic to the classifier pullback of `χ` remains so
after base change along any `j`, with its natural marking. -/
theorem nonempty_naturalOver_pullback_iso {S S' : SSet.{u + 1}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (χ : S ⟶ catInfinity.{u}.op)
    (hχ : Nonempty (Z ≅ cartesianClassifierPullback χ)) (j : S' ⟶ S)
    (hq : IsCartesianFibration (pullback.snd Z.hom.hom j)) :
    Nonempty (naturalOver (pullback.snd Z.hom.hom j) hq ≅ cartesianClassifierPullback (j ≫ χ)) :=
  ⟨naturalOverPullbackIso Z hZ j hq ≪≫ (Over.pullback (MarkedSSet.sharp.map j)).mapIso hχ.some ≪≫
    cartesianClassifierPullbackCompIso j χ⟩

end CartesianSections

open CartesianSections

theorem cartesianFibrationClassifiedBy_of_iso {S : SSet.{u + 1}} {Z : MarkedSSetOver S}
    {χ : S ⟶ catInfinity.{u}.op} (e : Z ≅ cartesianClassifierPullback χ) :
    CartesianFibrationClassifiedBy Z χ :=
  cartesianFibrationClassifiedBy_of_isCartesianEquivalence e.hom
    (MarkedSSet.isCartesianEquivalence_of_isIso e.hom)

namespace CartesianSections

/-- The map of strict fibers induced by a commutative square `π ≫ q = p ≫ χ`. -/
def fiberMap {Y T : SSet.{v}} {q : Y ⟶ T} {π : X ⟶ Y} {χ : S ⟶ T} (hsq : π ≫ q = p ≫ χ)
    (s : S _⦋0⦌) :
    pullback p (SSet.const s : Δ[0] ⟶ S) ⟶ pullback q (SSet.const (χ.app _ s) : Δ[0] ⟶ T) :=
  pullback.lift (pullback.fst _ _ ≫ π) (pullback.snd _ _) (by
    rw [Category.assoc, hsq, pullback.condition_assoc, SSet.const_comp])

@[reassoc (attr := simp)]
theorem fiberMap_fst {Y T : SSet.{v}} {q : Y ⟶ T} {π : X ⟶ Y} {χ : S ⟶ T} (hsq : π ≫ q = p ≫ χ)
    (s : S _⦋0⦌) : fiberMap p hsq s ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π :=
  pullback.lift_fst _ _ _

/-- For a pullback square, the induced map of strict fibers is an isomorphism. -/
theorem isIso_fiberMap {Y T : SSet.{v}} {q : Y ⟶ T} {π : X ⟶ Y} {χ : S ⟶ T}
    (hsq : IsPullback π p q χ) (s : S _⦋0⦌) : IsIso (fiberMap p hsq.w s) := by
  let P := (IsPullback.of_hasPullback p (SSet.const s : Δ[0] ⟶ S)).paste_horiz hsq
  have hcomp : SSet.const s ≫ χ = (SSet.const (χ.app _ s) : Δ[0] ⟶ T) := SSet.const_comp _ _
  let P' : IsPullback (pullback.fst p (SSet.const s) ≫ π) (pullback.snd p (SSet.const s)) q
      (SSet.const (χ.app _ s)) := hcomp ▸ P
  have : fiberMap p hsq.w s = P'.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [fiberMap_fst, IsPullback.isoPullback_hom_fst]
    · rw [IsPullback.isoPullback_hom_snd]; exact pullback.lift_snd _ _ _
  rw [this]; infer_instance

end CartesianSections

open CartesianSections

set_option backward.isDefEq.respectTransparency false in
/-- **Cartesian sections and edge functors.** Let `p : X ⟶ S` be a Cartesian fibration, mapped
by `π` over `χ : S ⟶ T` to a Cartesian fibration `q : Y ⟶ T` so that `π` preserves Cartesian
edges, and let `a : Δ[1] ⟶ S` be an edge. If `g` is a pullback functor associated to the base
change of `q` along `a ≫ χ`, then evaluation of Cartesian sections of `p` at `a(0)` is homotopic
to evaluation at `a(1)` followed by `g`, after the induced maps of strict fibers. -/
theorem areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight
    {Y T : SSet.{v}} {q : Y ⟶ T} (hq : IsCartesianFibration q) {π : X ⟶ Y} {χ : S ⟶ T}
    (hsq : π ≫ q = p ≫ χ) (hπ : ∀ e, IsCartesianEdge p e → IsCartesianEdge q (e ≫ π))
    (a : (Δ[1] : SSet.{v}) ⟶ S)
    (g : pullback q (SSet.const ((a ≫ χ).app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ T) ⟶
      pullback q (SSet.const ((a ≫ χ).app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ T))
    (hg : (IntervalCorrespondence.ofEdge q (a ≫ χ)).IsAssociatedRight g) :
    AreHomotopic (cartesianSectionsEvaluation p (a.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫
        fiberMap p hsq (a.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫ g)
      (cartesianSectionsEvaluation p (a.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫
        fiberMap p hsq (a.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
  let A : SSet.{v} := (cartesianSections p : SSet.{v})
  let b := a ≫ χ
  let s₀ := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := a.app _ (stdSimplex.obj₀Equiv.symm 1)
  let ev₀ := cartesianSectionsEvaluation p s₀ ≫ fiberMap p hsq s₀
  let ev₁ := cartesianSectionsEvaluation p s₁ ≫ fiberMap p hsq s₁
  let fam : S ⊗ A ⟶ X := (sectionSpaceHomEquiv p (𝟙 S) A (cartesianSections p).ι).val
  have hfam : fam ≫ p = fst S A ≫ 𝟙 S :=
    (sectionSpaceHomEquiv p (𝟙 S) A (cartesianSections p).ι).property
  have hqb : IsCartesianFibration (pullback.snd q b) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q b) hq
  let Φ : A ⊗ (Δ[1] : SSet.{v}) ⟶ X := lift (snd A Δ[1] ≫ a) (fst A Δ[1]) ≫ fam
  have hΦ : (Φ ≫ π) ≫ q = snd A Δ[1] ≫ b := by
    dsimp only [Φ, b]
    rw [Category.assoc, hsq, ← Category.assoc, Category.assoc _ fam, hfam, Category.comp_id,
      lift_fst, Category.assoc]
  let H₁ : A ⊗ (Δ[1] : SSet.{v}) ⟶ pullback q b := pullback.lift (Φ ≫ π) (snd A Δ[1]) hΦ
  obtain ⟨G, hG⟩ := hg
  let H₂ : A ⊗ (Δ[1] : SSet.{v}) ⟶ pullback q b := (ev₁ ▷ (Δ[1] : SSet.{v})) ≫ G.hom
  have hOver₁ : H₁ ≫ pullback.snd q b = snd A Δ[1] := pullback.lift_snd _ _ _
  have hOver₂ : H₂ ≫ pullback.snd q b = snd A Δ[1] :=
    (Category.assoc _ _ _).trans
      ((congrArg ((ev₁ ▷ (Δ[1] : SSet.{v})) ≫ ·) G.over).trans (whiskerRight_snd _ _))
  -- Evaluating the family at a vertex `s` is the first leg of evaluation at `s`.
  have hEvFst (s : S _⦋0⦌) :
      (cartesianSectionsEvaluation p s ≫ fiberMap p hsq s) ≫ pullback.fst q _ =
        lift (SSet.const s) (𝟙 A) ≫ fam ≫ π := by
    rw [Category.assoc, fiberMap_fst]
    exact (Category.assoc _ _ _).trans
      (comp_strictFiberSectionEvaluation_fst_assoc p s (cartesianSections p).ι π)
  have hFaceΦ (i : Fin 2) : IntervalCorrespondence.intervalFace A i ≫ Φ ≫ π =
      lift (SSet.const (a.app _ (stdSimplex.obj₀Equiv.symm i))) (𝟙 A) ≫ fam ≫ π := by
    dsimp only [Φ]
    simp only [← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_snd_assoc, SSet.const_comp, lift_fst]
    · rw [Category.assoc, lift_snd, lift_fst, lift_snd]
  have hFiberFst (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso q b i).inv ≫
          pullback.fst (pullback.snd q b) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
            pullback.fst q b =
        pullback.fst q (SSet.const (b.app _ (stdSimplex.obj₀Equiv.symm i))) := by
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hTgt : IntervalCorrespondence.intervalFace A 1 ≫ H₁ =
      IntervalCorrespondence.intervalFace A 1 ≫ H₂ := by
    have hFace : IntervalCorrespondence.intervalFace A 1 ≫ (ev₁ ▷ (Δ[1] : SSet.{v})) =
        ev₁ ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hR : IntervalCorrespondence.intervalFace A 1 ≫ H₂ =
        ev₁ ≫ (IntervalCorrespondence.ofEdge q b).targetInclusion :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.hom) hFace).trans
          ((Category.assoc _ _ _).trans (congrArg (ev₁ ≫ ·) G.atTarget)))
    rw [hR]
    apply pullback.hom_ext
    · dsimp only [H₁]
      rw [Category.assoc, pullback.lift_fst, hFaceΦ]
      change _ = ev₁ ≫ (SimplicialCorrespondence.edgeEndpointFiberIso q b 1).inv ≫
          pullback.fst (pullback.snd q b) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            pullback.fst q b
      rw [hFiberFst]
      exact (hEvFst s₁).symm
    · dsimp only [H₁]
      rw [Category.assoc, pullback.lift_snd, lift_snd]
      change _ = ev₁ ≫ (SimplicialCorrespondence.edgeEndpointFiberIso q b 1).inv ≫
          pullback.fst (pullback.snd q b) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            pullback.snd q b
      rw [pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hrange : SSet.Subcomplex.range (cartesianSections p).ι ≤ cartesianSections p :=
    le_of_eq (Subfunctor.range_ι _)
  have hCart₁ (x : A _⦋0⦌) :
      IsCartesianEdge (pullback.snd q b) (IntervalCorrespondence.intervalEdge x ≫ H₁) := by
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback q b)
    have hx := (range_le_cartesianSections_iff p (cartesianSections p).ι).1 hrange x a
    rw [PointwiseKanExtension.strictSectionVertexEquiv_parameter,
      PointwiseKanExtension.sectionSpaceParameterFamily_eq] at hx
    have hEq : (IntervalCorrespondence.intervalEdge x ≫ H₁) ≫ pullback.fst q b =
        (a ≫ lift (SSet.const x) (𝟙 S) ≫ (β_ A S).hom ≫ fam) ≫ π := by
      dsimp only [H₁, Φ]
      rw [Category.assoc, pullback.lift_fst]
      simp only [← Category.assoc]
      congr 2
    exact hEq ▸ hπ _ hx
  have hCart₂ (x : A _⦋0⦌) :
      IsCartesianEdge (pullback.snd q b) (IntervalCorrespondence.intervalEdge x ≫ H₂) := by
    dsimp only [H₂]
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (ev₁ ▷ (Δ[1] : SSet.{v})) =
        IntervalCorrespondence.intervalEdge (ev₁.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]; rfl
      · simp
    rw [← Category.assoc, hEdge]
    exact hG (ev₁.app (op ⦋0⦌) x)
  have hHom := areHomotopic_of_cartesian_cylinders hqb H₁ H₂ hOver₁ hOver₂ hTgt hCart₁ hCart₂
  let e0 := SimplicialCorrespondence.edgeEndpointFiberIso q b 0
  have hEq1 : pullback.lift (IntervalCorrespondence.intervalFace A 0 ≫ H₁)
      (stdSimplex.isTerminalObj₀.from A)
      (by rw [Category.assoc, hOver₁, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      ev₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        pullback.lift_fst_assoc]
      dsimp only [H₁]
      rw [Category.assoc, pullback.lift_fst, hFaceΦ]
      exact (hEvFst s₀).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEq2 : pullback.lift (IntervalCorrespondence.intervalFace A 0 ≫ H₂)
      (stdSimplex.isTerminalObj₀.from A)
      (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      ev₁ ≫ g := by
    have hFace0 : IntervalCorrespondence.intervalFace A 0 ≫ H₂ =
        ev₁ ≫ g ≫ (IntervalCorrespondence.ofEdge q b).sourceInclusion := by
      dsimp only [H₂]
      have hFace : IntervalCorrespondence.intervalFace A 0 ≫ (ev₁ ▷ (Δ[1] : SSet.{v})) =
          ev₁ ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.hom) hFace).trans
          ((Category.assoc _ _ _).trans (congrArg (ev₁ ≫ ·) G.atSource)))
    have hL : pullback.lift (IntervalCorrespondence.intervalFace A 0 ≫ H₂)
        (stdSimplex.isTerminalObj₀.from A)
        (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm) =
        ev₁ ≫ g ≫ e0.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hFace0]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL]
    simp only [ev₁, Category.assoc, e0.inv_hom_id]
    erw [Category.comp_id]
  have := hHom.comp_right e0.hom
  rw [hEq1, hEq2] at this
  simpa only [ev₀, ev₁, Category.assoc] using this.symm

end CartesianSections


/-! ### Edge functors of a classified Cartesian fibration -/

section EdgeFunctors

open CartesianSections

open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap

/-- Being accessible and preserving small limits is invariant under homotopy across categorical
equivalences. -/
theorem accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences {A A' B B' : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] [B'.Quasicategory]
    {u₁ : A ⟶ A'} {u₀ : B ⟶ B'} (hu₁ : SSet.categoricalEquivalences u₁)
    (hu₀ : SSet.categoricalEquivalences u₀)
    {F : A ⟶ B} {g : A' ⟶ B'} (h : AreHomotopic (u₁ ≫ g) (F ≫ u₀)) :
    (IsAccessibleFunctor.{u, v} F ∧ PreservesSmallLimits.{u, v} F) ↔
      (IsAccessibleFunctor.{u, v} g ∧ PreservesSmallLimits.{u, v} g) :=
  and_congr (isAccessibleFunctor_iff_of_homotopic_equivalences hu₁ hu₀ h)
    (preservesSmallLimits_iff_of_homotopic_equivalences hu₁ hu₀ h)

/-- Precomposition with a categorical equivalence does not change being accessible and
preserving small limits. -/
theorem accessible_and_preservesSmallLimits_comp_left_iff {A A' B : SSet.{v}}
    [A.Quasicategory] [A'.Quasicategory] [B.Quasicategory] {e : A ⟶ A'}
    (he : SSet.categoricalEquivalences e) (F : A' ⟶ B) :
    (IsAccessibleFunctor.{u, v} (e ≫ F) ∧ PreservesSmallLimits.{u, v} (e ≫ F)) ↔
      (IsAccessibleFunctor.{u, v} F ∧ PreservesSmallLimits.{u, v} F) :=
  accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences he
    (SSet.categoricalEquivalences.id_mem B) (F := e ≫ F) (g := F)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)

/-- Postcomposition with a categorical equivalence does not change being accessible and
preserving small limits. -/
theorem accessible_and_preservesSmallLimits_comp_right_iff {A B B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [B'.Quasicategory] {e : B ⟶ B'}
    (he : SSet.categoricalEquivalences e) (F : A ⟶ B) :
    (IsAccessibleFunctor.{u, v} (F ≫ e) ∧ PreservesSmallLimits.{u, v} (F ≫ e)) ↔
      (IsAccessibleFunctor.{u, v} F ∧ PreservesSmallLimits.{u, v} F) :=
  (accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences
    (SSet.categoricalEquivalences.id_mem A) he (F := F) (g := F ≫ e)
    (by rw [Category.id_comp]; exact AreHomotopic.refl _)).symm

/-- Trivial Kan fibrations are categorical equivalences. -/
theorem categoricalEquivalences_of_trivialKanFibrations' {X Y : SSet.{v}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : SSet.categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hf

private theorem accessible_and_preservesSmallLimits_ambientOppositeEdgeFunctor_iff
    (f : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v})
    (e : (Δ[1] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (he : e = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f ≫ catInfinity.oppositeIso.{v}.hom) :
    (IsAccessibleFunctor.{u, v} (ambientOppositeEdgeFunctor e) ∧
        PreservesSmallLimits.{u, v} (ambientOppositeEdgeFunctor e)) ↔
      (IsAccessibleFunctor.{u, v} (catInfinityEdgeFunctor f) ∧
        PreservesSmallLimits.{u, v} (catInfinityEdgeFunctor f)) := by
  subst he
  obtain ⟨hSrc, hTgt, hF⟩ := oppositeIso_edge_eq f
  rw [hF, isAccessibleFunctor_conj_eqToHom, preservesSmallLimits_conj_eqToHom]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two comparisons behind `accessible_and_preservesSmallLimits_catInfinityEdgeFunctor_iff`:
besides the edge functor, the source `C` of `f` is presentable exactly when the ∞-category of
Cartesian sections is. -/
theorem catInfinityEdgeFunctor_iff_cartesianSectionsEvaluation
    {S : SSet.{max u v + 1}} (χ : S ⟶ catInfinity.{max u v}.op)
    (a : (Δ[1] : SSet.{max u v + 1}) ⟶ S) (f : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (ha : a ≫ χ = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f)
    (h₁ : SSet.categoricalEquivalences (cartesianSectionsEvaluation
      (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 1)))) :
    ((IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor f) ∧
        PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor f)) ↔
      (IsAccessibleFunctor.{u, max u v + 1} (cartesianSectionsEvaluation
          (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 0))) ∧
        PreservesSmallLimits.{u, max u v + 1} (cartesianSectionsEvaluation
          (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 0))))) ∧
      (IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource f).1 ↔
        IsPresentableQuasicategory.{u, max u v + 1}
          (cartesianSections (cartesianClassifierPullback χ).hom.hom : SSet.{max u v + 1})) := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let Z := cartesianClassifierPullback χ
  let p := Z.hom.hom
  let χ' := χ ≫ catInfinity.oppositeIso.hom
  let qAmb := ambientUniversalProjection.{max u v}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection
  have hpb : IsPullback (MarkedSSet.forget.map
      (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))) p qAmb χ' :=
    (IsPullback.of_hasPullback ambientMarkedUniversalProjection.hom
      (MarkedSSet.sharp.map χ')).map MarkedSSet.forget
  let π := MarkedSSet.forget.map
      (pullback.fst ambientMarkedUniversalProjection.hom (MarkedSSet.sharp.map χ'))
  have hp : IsCartesianFibration p := isCartesianFibration_of_isPullback hpb hqAmb
  have hπ (e : (Δ[1] : SSet.{max u v + 1}) ⟶ _) (he : IsCartesianEdge p e) :
      IsCartesianEdge qAmb (e ≫ π) :=
    (hqAmb.isCartesianEdge_iff_of_isPullback hpb e).1 he
  let b := a ≫ χ'
  have hqb : IsCartesianFibration (pullback.snd qAmb b) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb b) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (cartesianSections p : SSet.{max u v + 1}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (pullback qAmb (edgeEndpointPoint b 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  obtain ⟨gU, hgU⟩ := (IntervalCorrespondence.ofEdge qAmb b).exists_isAssociatedRight hqb
  have hT := areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight p hqAmb hpb.w hπ a gU hgU
  obtain ⟨u₁, u₀, hu₁, hu₀, hHom⟩ := ambientUniversalEdgePullback_areHomotopic b gU hgU
  let C := ambientOppositeEdgeSource b
  let D := ambientOppositeEdgeTarget b
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let s₀ := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := a.app _ (stdSimplex.obj₀Equiv.symm 1)
  let : (pullback qAmb (SSet.const (χ'.app _ s₀) : Δ[0] ⟶ _)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (SSet.const (χ'.app _ s₁) : Δ[0] ⟶ _)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  have hφ₀ : SSet.categoricalEquivalences (fiberMap p hpb.w s₀) :=
    have := isIso_fiberMap p hpb s₀
    SSet.categoricalEquivalences.of_isIso _
  have hφ₁ : SSet.categoricalEquivalences (fiberMap p hpb.w s₁) :=
    have := isIso_fiberMap p hpb s₁
    SSet.categoricalEquivalences.of_isIso _
  -- `ev₀` and `ev₀` followed by the fiber isomorphism.
  have hA := accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    (SSet.categoricalEquivalences.id_mem (cartesianSections p : SSet.{max u v + 1})) hφ₀
    (F := cartesianSectionsEvaluation p s₀)
    (g := cartesianSectionsEvaluation p s₀ ≫ fiberMap p hpb.w s₀)
    (by rw [Category.id_comp]; exact AreHomotopic.refl _)
  -- Comparison with the universal pullback functor along `b`.
  have hB := accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u}
    (SSet.categoricalEquivalences.comp_mem _ _ h₁ hφ₁)
    (SSet.categoricalEquivalences.id_mem _)
    (F := cartesianSectionsEvaluation p s₀ ≫ fiberMap p hpb.w s₀) (g := gU)
    (by rw [Category.comp_id, Category.assoc]; exact hT)
  have hC := accessible_and_preservesSmallLimits_iff_of_homotopic_equivalences.{u} hu₁ hu₀ hHom
  have hD : (IsAccessibleFunctor.{u, max u v + 1} (L.map (ambientOppositeEdgeFunctor b)) ∧
        PreservesSmallLimits.{u, max u v + 1} (L.map (ambientOppositeEdgeFunctor b))) ↔
      (IsAccessibleFunctor.{u, max u v} (ambientOppositeEdgeFunctor b) ∧
        PreservesSmallLimits.{u, max u v} (ambientOppositeEdgeFunctor b)) :=
    and_congr (isAccessibleFunctor_ulift_iff.{u, v} _) (preservesSmallLimits_ulift_iff.{u, v} _)
  have hE := accessible_and_preservesSmallLimits_ambientOppositeEdgeFunctor_iff.{u} f b
    (by dsimp only [b, χ']; rw [← Category.assoc, ha, Category.assoc])
  refine ⟨hE.symm.trans (hD.symm.trans (hC.trans (hB.symm.trans hA.symm))), ?_⟩
  have hbe : b = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f ≫
      catInfinity.oppositeIso.{max u v}.hom := by
    dsimp only [b, χ']; rw [← Category.assoc, ha, Category.assoc]
  obtain ⟨hSrc, -, -⟩ := oppositeIso_edge_eq f
  have hDf : D = catInfinityEdgeSource f := by
    dsimp only [D]; rw [hbe]; exact hSrc
  let : (pullback qAmb (edgeEndpointPoint b 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (catInfinityEdgeSource f).1.Quasicategory := (catInfinityEdgeSource f).2
  have h1 := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u}
    (SSet.categoricalEquivalences.comp_mem _ _ h₁ hφ₁)
  have h2 := isPresentableQuasicategory_iff_of_categoricalEquivalences.{u} hu₁
  have h3 : IsPresentableQuasicategory.{u, max u v + 1} (L.obj D.1) ↔
      IsPresentableQuasicategory.{u, max u v} D.1 :=
    IsPresentableQuasicategory.ulift_iff.{u, v} D.1
  have h4 : IsPresentableQuasicategory.{u, max u v} D.1 ↔
      IsPresentableQuasicategory.{u, max u v} (catInfinityEdgeSource f).1 := by
    rw [hDf]
  exact h4.symm.trans (h3.symm.trans (h2.trans h1.symm))

/-- **Edge functors as evaluations of Cartesian sections.** Let `χ : S ⟶ Cat∞ᵒᵖ` classify the
Cartesian fibration `p` of `cartesianClassifierPullback χ`, and let `a` be an edge of `S` whose
image under `χ` is the edge `f : C ⟶ D` of `Cat∞`. If evaluation of Cartesian sections of `p` at
`a(1)` is a categorical equivalence, then `f` is accessible and preserves small limits exactly
when evaluation of Cartesian sections at `a(0)` is. (HTT, proof of Theorem 5.5.3.18, where the
legs of a limit cone are identified with evaluation functors.) -/
theorem accessible_and_preservesSmallLimits_catInfinityEdgeFunctor_iff
    {S : SSet.{max u v + 1}} (χ : S ⟶ catInfinity.{max u v}.op)
    (a : (Δ[1] : SSet.{max u v + 1}) ⟶ S) (f : (Δ[1] : SSet.{max u v + 1}) ⟶ catInfinity.{max u v})
    (ha : a ≫ χ = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f)
    (h₁ : SSet.categoricalEquivalences (cartesianSectionsEvaluation
      (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 1)))) :
    (IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor f) ∧
        PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor f)) ↔
      (IsAccessibleFunctor.{u, max u v + 1} (cartesianSectionsEvaluation
          (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 0))) ∧
        PreservesSmallLimits.{u, max u v + 1} (cartesianSectionsEvaluation
          (cartesianClassifierPullback χ).hom.hom (a.app _ (stdSimplex.obj₀Equiv.symm 0)))) :=
  (catInfinityEdgeFunctor_iff_cartesianSectionsEvaluation.{u, v} χ a f ha h₁).1

end EdgeFunctors


/-! ### Cartesian sections of a presentable fibration -/

section PresentableFibrations

open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap

variable {X S : SSet.{v}} {p : X ⟶ S}

/-- **Evaluation of Cartesian sections of a presentable fibration (HTT, proof of Theorem
5.5.3.18).** Let `p` be a presentable fibration whose fibers admit small limits, with presentable
∞-category of sections, in which the Cartesian sections form a reflective subcategory whose
inclusion `i` is accessible. Then evaluation `C ⊆ Map_S(S, X) → X_s` at any vertex `s` is
accessible and preserves small limits: `i` is a right adjoint, and evaluation preserves small
limits and colimits (HTT Proposition 5.1.2.2). -/
theorem accessible_and_preservesSmallLimits_cartesianSectionsEvaluation
    (hp : PresentableSectionLocalization.IsPresentableFibration.{u, v} p)
    (hfib : ∀ s : S _⦋0⦌,
      PresentableSectionLocalization.AdmitsSmallLimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)))
    (hSect : IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 S)))
    (hRefl : IsReflectiveSubcategory (cartesianSectionsProperty p))
    (hι : IsAccessibleFunctor.{u, v} (cartesianSections p).ι) (s : S _⦋0⦌) :
    IsAccessibleFunctor.{u, v} (cartesianSectionsEvaluation p s) ∧
      PreservesSmallLimits.{u, v} (cartesianSectionsEvaluation p s) := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := hp.quasicategory_sectionSpace
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).Quasicategory :=
    hp.quasicategory_strictFiber s
  obtain ⟨L, hL⟩ := hRefl
  refine ⟨IsAccessibleFunctor.comp hι (IsAccessibleFunctor.of_preservesSmallColimits hSect
    (PresentableSectionLocalization.preservesSmallColimits_strictFiberSectionEvaluation hp.isCartesian
      (fun t ↦ (hp.fiberPresentable t).2) s)), ?_⟩
  have hev : PresentableSectionLocalization.PreservesSmallLimits.{u, v}
      (strictFiberSectionEvaluation p s) :=
    no_implicit_lambda%
      PresentableSectionLocalization.preservesSmallLimits_strictFiberSectionEvaluation
        hp.isCocartesian hfib s
  intro K hK q hq
  have h1 : IsLimitDiagram (q ≫ (cartesianSections p).ι) := hL.isLimitDiagram_comp q hq
  have h2 := @hev K hK (q ≫ (cartesianSections p).ι) h1
  have e : (q ≫ (cartesianSections p).ι) ≫ strictFiberSectionEvaluation p s =
      q ≫ cartesianSectionsEvaluation p s := by
    simp only [cartesianSectionsEvaluation, Category.assoc]
  exact e ▸ h2

/-- **Detection by evaluation (HTT Proposition 5.1.2.2, as used in the proof of Theorem
5.5.3.18).** Let `p` be a presentable fibration over a simplicial set with a small set of
vertices, whose fibers admit small limits. A functor `G : D ⟶ C` from a presentable ∞-category
to the ∞-category of Cartesian sections is accessible and preserves small limits as soon as each
composite `D → C → X_s` with an evaluation functor is so. -/
theorem accessible_and_preservesSmallLimits_of_cartesianSectionsEvaluation
    (hp : PresentableSectionLocalization.IsPresentableFibration.{u, v} p)
    (hfib : ∀ s : S _⦋0⦌,
      PresentableSectionLocalization.AdmitsSmallLimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)))
    (hS : Small.{u} (S _⦋0⦌)) {A : SSet.{v}} [A.Quasicategory]
    (hA : IsPresentableQuasicategory.{u, v} A) (G : A ⟶ (cartesianSections p : SSet.{v}))
    (h : ∀ s : S _⦋0⦌, IsAccessibleFunctor.{u, v} (G ≫ cartesianSectionsEvaluation p s) ∧
      PreservesSmallLimits.{u, v} (G ≫ cartesianSectionsEvaluation p s)) :
    IsAccessibleFunctor.{u, v} G ∧ PreservesSmallLimits.{u, v} G := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := hp.quasicategory_sectionSpace
  let : (cartesianSections p : SSet.{v}).Quasicategory := hp.quasicategory_cartesianSections
  have hff := isFullyFaithful_fullSubcategory_ι (cartesianSectionsProperty p)
  constructor
  · choose κ hκ using fun s ↦ (h s).1
    have hbdd : BddAbove (Set.range κ) := by
      have : Small.{u} (Set.range κ) := small_range κ
      exact Cardinal.bddAbove_of_small
    let τ := Order.succ (max Cardinal.aleph0.{u} (⨆ s, κ s))
    have hτ : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
    have hle (s : S _⦋0⦌) : κ s ≤ τ :=
      (le_ciSup hbdd s).trans ((le_max_right _ _).trans (Order.le_succ _))
    refine ⟨τ, ⟨⟨inferInstance, hτ, fun _ q ↦ hA.2 q⟩, inferInstance, fun {K} hKs hK c hc ↦ ?_⟩⟩
    have : FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := hKs
    apply isColimitDiagram_of_fullSubcategory (cartesianSectionsProperty p)
    have hFibCol (t : S _⦋0⦌) :
        ∃ v : (simplicialUndercategory
          ((simplicialRightConeDiagram.app K ≫ (c ≫ G) ≫ (cartesianSections p).ι) ≫
            strictFiberSectionEvaluation p t)) _⦋0⦌,
          IsInfinityColimit _ v := by
      let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) t)).Quasicategory :=
        hp.quasicategory_strictFiber t
      obtain ⟨c', hcBase, hcCol⟩ := (hp.fiberPresentable t).2
        ((simplicialRightConeDiagram.app K ≫ (c ≫ G) ≫ (cartesianSections p).ι) ≫
          strictFiberSectionEvaluation p t)
      exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c', hcBase⟩,
        (isInfinityColimit_iff_isColimitDiagram _ _).2
          (by simpa only [Equiv.apply_symm_apply] using hcCol)⟩
    refine (IsCartesianFibration.isColimitDiagram_sectionSpace_iff p hp.isCartesian _ hFibCol).2
      fun t ↦ ?_
    have := ((hκ t).of_le hτ (hle t)).preserves_colimit hK c hc
    have e : (c ≫ G ≫ (cartesianSections p).ι) ≫ strictFiberSectionEvaluation p t =
        c ≫ G ≫ cartesianSectionsEvaluation p t := by
      simp only [cartesianSectionsEvaluation, Category.assoc]
    exact e ▸ this
  · intro K hKs c hc
    have : FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := hKs
    apply isLimitDiagram_of_fullyFaithful hff
    have hFibLim (t : S _⦋0⦌) :
        ∃ v : (simplicialOvercategory
          ((simplicialLeftConeDiagram.app K ≫ (c ≫ G) ≫ (cartesianSections p).ι) ≫
            strictFiberSectionEvaluation p t)) _⦋0⦌,
          IsInfinityLimit _ v := by
      obtain ⟨c', hcBase, hcLim⟩ := hfib t
        ((simplicialLeftConeDiagram.app K ≫ (c ≫ G) ≫ (cartesianSections p).ι) ≫
          strictFiberSectionEvaluation p t)
      exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨c', hcBase⟩,
        (isInfinityLimit_iff_isLimitDiagram _ _).2
          (by simpa only [Equiv.apply_symm_apply] using hcLim)⟩
    refine (IsCocartesianFibration.isLimitDiagram_sectionSpace_iff p hp.isCocartesian _
      hFibLim).2 fun t ↦ ?_
    have := (h t).2 c hc
    have e : (c ≫ G ≫ (cartesianSections p).ι) ≫ strictFiberSectionEvaluation p t =
        c ≫ G ≫ cartesianSectionsEvaluation p t := by
      simp only [cartesianSectionsEvaluation, Category.assoc]
    exact e ▸ this

end PresentableFibrations

end

end HigherToposTheory
