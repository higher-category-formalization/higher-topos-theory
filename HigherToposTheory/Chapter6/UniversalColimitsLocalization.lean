module

public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.UniversalColimits

import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter6.UniversalColimits
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Universal colimits in a left exact localization

[HTT Lemma 6.1.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=569)
(April 2017, printed pp. 551–552). A marked lift over the join with
the walking arrow constructs the replacement Cartesian transformation.
Its apex square compares the original and replaced colimit cones.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoint_postcomp
    exists_coherentCylinder_of_functionSpaceIsoClass_eq)
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder
  isEquivalenceCylinder_iff)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The inclusion of the cone over one vertex of the joined interval. -/
abbrev joinIntervalConeInclusion (K : SSet.{u}) (i : Fin 2) :
    simplicialRightCone K ⟶ simplicialJoin K (Δ[1] : SSet.{u}) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i.rev)

private theorem arrowCoherentSquare_postcomp {X Y : SSet.{u}} (f : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    arrowCoherentSquare (e ≫ (ihom Δ[1]).map f) = arrowCoherentSquare e ≫ f := by
  simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]

/-- A pullback-preserving map preserves the actual Cartesian transformation. -/
theorem IsCartesianTransformation.postcomp_of_preservesPullbacks {A X Y : SSet.{u}} {f : X ⟶ Y}
    {α : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X} (hα : IsCartesianTransformation α)
    (hf : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ f)) :
    IsCartesianTransformation (α ≫ (ihom Δ[1]).map f) := by
  intro e
  rw [← Category.assoc, arrowCoherentSquare_postcomp]
  exact hf _ (hα e)

/-- Extend the actual Cartesian transformation at the terminal cone of a
join interval. The target is the supplied cone comparison over the entire
join, and the new transformation is Cartesian on every edge. -/
theorem exists_cartesianTransformation_joinInterval {K X : SSet.{u}} [X.Quasicategory]
    (hX : IsCartesianFibration (arrowEndpoint X 1))
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (hα : IsCartesianTransformation α)
    (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X)
    (hq : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ q =
      α ≫ arrowEndpoint X 1) :
    ∃ θ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ θ = α ∧
      θ ≫ arrowEndpoint X 1 = q ∧ IsCartesianTransformation θ := by
  let p := arrowEndpoint X 1
  let i := joinIntervalConeInclusion K 1
  let top : MarkedSSet.sharp.obj (simplicialRightCone K) ⟶ MarkedSSet.natural p hX :=
    ⟨α, fun {e} _ ↦ (isCartesianTransformation_iff_cartesianEdges α).1 hα e⟩
  let base : MarkedSSet.sharp.obj _ ⟶ MarkedSSet.sharp.obj _ := MarkedSSet.sharp.map q
  have sq : CommSq top (MarkedSSet.sharp.map i) (MarkedSSet.naturalHom p hX) base :=
    ⟨MarkedSSet.hom_ext hq.symm⟩
  have hi : IsRightAnodyne i := by
    apply isRightAnodyne_simplicialJoin_map_id
    change IsRightAnodyne (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    rw [stdSimplex.δ_zero_eq_const]
    exact isRightAnodyne_const_stdSimplex_last 1
  have hMarked := MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 hi)
  obtain ⟨l⟩ := ((MarkedSSet.rlp_markedAnodyne_naturalHom hX) _ hMarked).sq_hasLift sq
    |>.exists_lift
  refine ⟨l.l.hom, congrArg MarkedSSet.Hom.hom l.fac_left, congrArg MarkedSSet.Hom.hom l.fac_right, ?_⟩
  exact (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ l.l.map_mem (by trivial)

/-- Both cones in the joined interval restrict to the original diagram. -/
theorem joinIntervalConeInclusion_base (K : SSet.{u}) (i : Fin 2) :
    simplicialJoinInl K Δ[0] ≫ joinIntervalConeInclusion K i = simplicialJoinInl K Δ[1] := by
  change LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i.rev) = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  rfl

private theorem coneVertex_joinInterval {K C : SSet.{u}} {d : K ⟶ C}
    (z : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory d) (i : Fin 2) :
    (simplicialUndercategoryVertexEquiv d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z))).val =
      joinIntervalConeInclusion K i ≫ (simplicialUndercategoryHomEquiv d Δ[1] z).val := by
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
  exact simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ i.rev) z

/-- A map between colimit cones over the same diagram gives an equivalence
on the actual cone points. -/
theorem apexEquivalence_of_colimitCones {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ q)) (h₁ : IsColimitDiagram (joinIntervalConeInclusion K 1 ≫ q)) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q)))) := by
  let d := simplicialJoinInl K Δ[1] ≫ q
  let z := (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨q, rfl⟩
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let e := Edge.mk' (SSet.yonedaEquiv z)
  have he (i : Fin 2) (h : IsColimitDiagram (joinIntervalConeInclusion K i ≫ q)) :
      IsInfinityColimit d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z)) := by
    apply (isInfinityColimit_iff_isColimitDiagram d _).2
    rw [coneVertex_joinInterval, Equiv.apply_symm_apply]
    exact h
  have hx : LeanFormalizations.Quasicategories.IsInitial _ ((simplicialUndercategory d).δ 1 (SSet.yonedaEquiv z)) := by
    simpa [IsInfinityColimit, stdSimplex.yonedaEquiv_δ_comp] using he 0 h₀
  have hy : LeanFormalizations.Quasicategories.IsInitial _ ((simplicialUndercategory d).δ 0 (SSet.yonedaEquiv z)) := by
    simpa [IsInfinityColimit, stdSimplex.yonedaEquiv_δ_comp] using he 1 h₁
  have hIsInitialX := (SimplicialMap.isHInitial_of_isInitial hx).isInitial_homotopyCategory.some
  have hIsInitialY := (SimplicialMap.isHInitial_of_isInitial hy).isInitial_homotopyCategory.some
  have heIso : IsIso (HomotopyCategory.homMk e) := by
    rw [hIsInitialX.hom_ext (HomotopyCategory.homMk e) (hIsInitialX.to _)]
    exact (hIsInitialX.uniqueUpToIso hIsInitialY).isIso_hom
  have hProj := simplicialUndercategoryProjection_homEquiv d z
  rw [Equiv.apply_symm_apply] at hProj
  have hMap : (e.map (simplicialUndercategoryProjection d)).edge =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q) := by
    change (simplicialUndercategoryProjection d).app _ (SSet.yonedaEquiv z) = _
    rw [← SSet.yonedaEquiv_comp, hProj]
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 heIso
  exact ⟨(inv.map (simplicialUndercategoryProjection d)).ofEq hMap⟩

/-- A comparison over a common diagram with equivalent cone points
transports the colimit property through that specified comparison. -/
theorem colimitCones_iff_of_apexEquivalence {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C)
    (h : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q))))) :
    IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ q) ↔ IsColimitDiagram (joinIntervalConeInclusion K 1 ≫ q) := by
  let d := simplicialJoinInl K Δ[1] ≫ q
  let z := (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨q, rfl⟩
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let e := Edge.mk' (SSet.yonedaEquiv z)
  have hProj := simplicialUndercategoryProjection_homEquiv d z
  rw [Equiv.apply_symm_apply] at hProj
  have hMap : (e.map (simplicialUndercategoryProjection d)).edge =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ q) := by
    change (simplicialUndercategoryProjection d).app _ (SSet.yonedaEquiv z) = _
    rw [← SSet.yonedaEquiv_comp, hProj]
  have he : IsIso (HomotopyCategory.homMk e) := by
    apply isIso_homMk_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection d)
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h
    exact ⟨inv.ofEq hMap.symm⟩
  have hAt (i : Fin 2) :
      IsInfinityColimit d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z)) ↔
        IsColimitDiagram (joinIntervalConeInclusion K i ≫ q) := by
    rw [isInfinityColimit_iff_isColimitDiagram, coneVertex_joinInterval, Equiv.apply_symm_apply]
  refine (hAt 0).symm.trans (Iff.trans ?_ (hAt 1))
  change LeanFormalizations.Quasicategories.IsInitial _ _ ↔
    LeanFormalizations.Quasicategories.IsInitial _ _
  rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
  simpa [e, Edge.mk', stdSimplex.yonedaEquiv_δ_comp] using
    SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (HomotopyCategory.homMk e))

private theorem exists_joinInterval_of_isColimitDiagram {K C : SSet.{u}} {d : K ⟶ C}
    (q₀ q₁ : simplicialRightCone K ⟶ C)
    (h₀ : simplicialJoinInl K Δ[0] ≫ q₀ = d) (h₁ : simplicialJoinInl K Δ[0] ≫ q₁ = d)
    (hq₀ : IsColimitDiagram q₀) :
    ∃ q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C,
      joinIntervalConeInclusion K 0 ≫ q = q₀ ∧ joinIntervalConeInclusion K 1 ≫ q = q₁ := by
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨q₀, h₀⟩
  let y := (simplicialUndercategoryVertexEquiv d).symm ⟨q₁, h₁⟩
  have hx := (isInfinityColimit_iff_isColimitDiagram d x).2 (by simpa [x] using hq₀)
  obtain ⟨e, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hx y
  let z : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory d := SSet.yonedaEquiv.symm e
  refine ⟨(simplicialUndercategoryHomEquiv d Δ[1] z).val, ?_, ?_⟩
  · rw [← coneVertex_joinInterval]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₀, x]
  · rw [← coneVertex_joinInterval]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₁, y]

private theorem colimitDiagram_iff_of_equivalenceCylinder {K C : SSet.{u}} [C.Quasicategory]
    (H : simplicialRightCone K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (hH : IsEquivalenceCylinder H) :
    IsColimitDiagram (SSet.ι₀ ≫ H) ↔ IsColimitDiagram (SSet.ι₁ ≫ H) :=
  isColimitDiagram_iff_of_areHomotopic
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_cylinder H fun t ↦
        (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff H).1 hH t)))

private theorem limitDiagram_iff_of_equivalenceCylinder {K C : SSet.{u}} [C.Quasicategory]
    (H : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (hH : IsEquivalenceCylinder H) :
    IsLimitDiagram (SSet.ι₀ ≫ H) ↔ IsLimitDiagram (SSet.ι₁ ≫ H) := by
  obtain ⟨E, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    (functionSpaceIsoClass_eq_of_cylinder H fun t ↦
      (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff H).1 hH t))
  let J : SSet.{u} := SSet.coherentIso.{u}
  let e : simplicialLeftCone K ⟶ (ihom J).obj C := curry ((β_ J (simplicialLeftCone K)).hom ≫ E)
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom
  have he (x : J _⦋0⦌) :
      e ≫ ev x = lift (𝟙 (simplicialLeftCone K)) (SSet.const x) ≫ E := by
    change curry ((β_ J (simplicialLeftCone K)).hom ≫ E) ≫
      (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIso]
    change lift (stdSimplex.isTerminalObj₀.from (simplicialLeftCone K)) (𝟙 (simplicialLeftCone K)) ≫
      uncurry (curry ((β_ J (simplicialLeftCone K)).hom ≫ E) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have hEv (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_categoricalEquivalence x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  rw [← (he SSet.coherentIso.x₀).trans h₀, ← (he SSet.coherentIso.x₁).trans h₁]
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences (hEv SSet.coherentIso.x₀) e).trans
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (hEv SSet.coherentIso.x₁) e).symm

private theorem cospanLimits_of_leftExactLocalization {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map L))
    (hη : let _ : Y.op.Quasicategory := quasicategory_op; η.IsUnit)
    (hG : SimplicialMap.IsFullyFaithful G) (hL : IsLeftExact L)
    (hX : IsCartesianFibration (arrowEndpoint X 1)) :
    ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ Y, ∃ c, IsInfinityLimit d c := by
  intro d
  let K : SSet.{u} := Λ[2, 2]
  obtain ⟨x, hx⟩ := (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hX) (d ≫ G)
  let c := simplicialOvercategoryVertexEquiv (d ≫ G) x
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  let ε := (d ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hEnd₀ : SSet.ι₀ ≫ ε = i ≫ (c.val ≫ L) := by
    dsimp only [ε]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ L) c.property.symm
  have hε := η.isEquivalenceCylinder_whisker_opCounit hη hG d
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      i (c.val ≫ L) ε hEnd₀ ((isIso_homMk_iff_nonempty_invStruct _).1 hε)
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hImage : IsLimitDiagram (SSet.ι₀ ≫ E) := by
    rw [hE₀]
    exact hL.isLimitDiagram_postcomp (inferInstance : K.Finite)
      ((isInfinityLimit_iff_isLimitDiagram (d ≫ G) x).1 hx)
  have hRestr : i ≫ (SSet.ι₁ ≫ E) = d := by
    rw [← SSet.ι₁_comp_assoc, hEbase]
    dsimp only [ε]
    rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  let v := (simplicialOvercategoryVertexEquiv d).symm ⟨SSet.ι₁ ≫ E, hRestr⟩
  refine ⟨v, (isInfinityLimit_iff_isLimitDiagram d v).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (limitDiagram_iff_of_equivalenceCylinder E hE).1 hImage

/-- The counit of the supplied reflective adjunction transports the colimit
property between the actual cone after `G ≫ L` and the original cone. -/
theorem AdjunctionUnitTransformation.isColimitDiagram_comp_opCounit_iff
    {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map L))
    (hη : let _ : Y.op.Quasicategory := quasicategory_op; η.IsUnit)
    (hG : SimplicialMap.IsFullyFaithful G) (r : simplicialRightCone K ⟶ Y) :
    IsColimitDiagram (r ≫ G ≫ L) ↔ IsColimitDiagram r := by
  let E := (r ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hE := η.isEquivalenceCylinder_whisker_opCounit hη hG r
  have h₀ : SSet.ι₀ ≫ E = r ≫ G ≫ L := by
    dsimp only [E]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀]
  have h₁ : SSet.ι₁ ≫ E = r := by
    dsimp only [E]
    rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  rw [← h₀, ← h₁]
  exact colimitDiagram_iff_of_equivalenceCylinder E hE

/-- The shape-local form of HTT Lemma 6.1.3.15. The source admits colimits
of the given shape and has universal colimits of that shape. The ambient
quasicategories may be larger than the indexing universe. -/
theorem IsQuasicategoryLeftAdjoint.hasUniversalColimitsOfShape_of_leftExact
    {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L) (hColim : ∀ (d : K ⟶ X), ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape K X) :
    HasUniversalColimitsOfShape K Y := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hX := hUniv.1
  have hY : IsCartesianFibration (arrowEndpoint Y 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2
      (cospanLimits_of_leftExactLocalization η hη hG hL hX)
  have hConeX (d : K ⟶ X) :
      ∃ q : simplicialRightCone K ⟶ X, simplicialJoinInl K Δ[0] ≫ q = d ∧ IsColimitDiagram q := by
    obtain ⟨c, hc⟩ := hColim d
    exact ⟨_, (simplicialUndercategoryVertexEquiv d c).property,
      (isInfinityColimit_iff_isColimitDiagram d c).1 hc⟩
  have hConeY (d : K ⟶ Y) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hc⟩ :=
      IsLocalizationFunctor.hasColimitsOfShape ⟨G, hAdj, hG⟩ hConeX d
    let v := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
    refine ⟨v, (isInfinityColimit_iff_isColimitDiagram d v).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hY hConeY).2 ?_
  intro α hα hq
  let αG := α ≫ (ihom Δ[1]).map G
  let q := α ≫ arrowEndpoint Y 1
  let p := α ≫ arrowEndpoint Y 0
  have hαG : IsCartesianTransformation αG :=
    hα.postcomp_of_preservesPullbacks fun c hc ↦ hAdj.isLimitDiagram_comp c hc
  obtain ⟨q₀, hq₀base, hq₀⟩ := hConeX (simplicialJoinInl K Δ[0] ≫ (q ≫ G))
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_joinInterval_of_isColimitDiagram q₀ (q ≫ G) hq₀base rfl hq₀
  have hTarget : αG ≫ arrowEndpoint X 1 = q ≫ G := by
    simp only [αG, q, Category.assoc, arrowEndpoint_postcomp]
  obtain ⟨Θ, hΘ₁, hΘtarget, hΘ⟩ :=
    exists_cartesianTransformation_joinInterval hX αG hαG Q (hQ₁.trans hTarget.symm)
  let p₀ := (joinIntervalConeInclusion K 0 ≫ Θ) ≫ arrowEndpoint X 0
  have hΘ₀cart : IsCartesianTransformation (joinIntervalConeInclusion K 0 ≫ Θ) := fun e ↦ by
    rw [← Category.assoc]
    exact hΘ _
  have hΘ₀ : IsColimitDiagram ((joinIntervalConeInclusion K 0 ≫ Θ) ≫ arrowEndpoint X 1) := by
    rwa [Category.assoc, hΘtarget, hQ₀]
  have hP₀ : IsColimitDiagram p₀ :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hX hColim).1 hUniv _ hΘ₀cart hΘ₀
  have hPres : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ L) :=
    fun _ hc ↦ hL.isLimitDiagram_postcomp inferInstance hc
  let ΘL := Θ ≫ (ihom Δ[1]).map L
  have hΘL : IsCartesianTransformation ΘL := hΘ.postcomp_of_preservesPullbacks hPres
  have hΘLtarget : ΘL ≫ arrowEndpoint Y 1 = Q ≫ L := by
    dsimp only [ΘL]
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, hΘtarget]
  have hQ₀L : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ (Q ≫ L)) := by
    rw [← Category.assoc, hQ₀]
    exact hAdj.isColimitDiagram_comp q₀ hq₀
  have hQ₁L : IsColimitDiagram (joinIntervalConeInclusion K 1 ≫ (Q ≫ L)) := by
    rw [← Category.assoc, hQ₁, Category.assoc]
    exact (η.isColimitDiagram_comp_opCounit_iff hη hG q).2 hq
  have hRight := apexEquivalence_of_colimitCones (Q ≫ L) hQ₀L hQ₁L
  let a := simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ ΘL
  let ea := Edge.mk' (SSet.yonedaEquiv a)
  let : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{u})).obj Y).Quasicategory := quasicategory_of_innerFibration (arrowEndpoint Y 1)
  have hAcart := (isCartesianTransformation_iff_cartesianEdges ΘL).1 hΘL (simplicialJoinInr K Δ[1])
  have hAi : IsIso (HomotopyCategory.homMk ea) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint Y 1) ea).2 ⟨?_, ?_⟩
    · rw [isPCartesianEdge_iff_shared]
      change LeanFormalizations.Quasicategories.IsCartesianEdge (arrowEndpoint Y 1)
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv a))
      rw [Equiv.symm_apply_apply]
      exact (isCartesianEdge_iff_shared _ _).1 hAcart
    · apply (isIso_homMk_iff_nonempty_invStruct _).2
      obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hRight
      refine ⟨inv.ofEq ?_⟩
      change SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ (Q ≫ L)) =
        SSet.yonedaEquiv (a ≫ arrowEndpoint Y 1)
      simp only [a, Category.assoc, hΘLtarget]
  let P := ΘL ≫ arrowEndpoint Y 0
  have hLeft : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ P)))) := by
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hAi
    refine ⟨(inv.map (arrowEndpoint Y 0)).ofEq ?_⟩
    change SSet.yonedaEquiv (a ≫ arrowEndpoint Y 0) =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ P)
    simp only [a, P, Category.assoc]
  have hp₀L : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ P) := by
    simpa only [P, p₀, ΘL, Category.assoc, arrowEndpoint_postcomp] using
      (show IsColimitDiagram (p₀ ≫ L) from hAdj.isColimitDiagram_comp p₀ hP₀)
  have hp₁L := (colimitCones_iff_of_apexEquivalence P hLeft).1 hp₀L
  have hpEq : joinIntervalConeInclusion K 1 ≫ P = p ≫ G ≫ L := by
    dsimp only [P, ΘL]
    have hTerminal : joinIntervalConeInclusion K 1 ≫ Θ = αG := hΘ₁
    rw [← Category.assoc, ← Category.assoc, hTerminal]
    calc
      (αG ≫ (ihom Δ[1]).map L) ≫ arrowEndpoint Y 0 =
          (αG ≫ arrowEndpoint X 0) ≫ L := by
        rw [Category.assoc, arrowEndpoint_postcomp]
        simp only [Category.assoc]
      _ = p ≫ G ≫ L := by
        dsimp only [αG, p]
        rw [Category.assoc α, arrowEndpoint_postcomp]
        simp only [Category.assoc]
  exact (η.isColimitDiagram_comp_opCounit_iff hη hG p).1 (isColimitDiagram_of_eq hpEq hp₁L)

/-- HTT Lemma 6.1.3.15 with the indexing universe independent of the ambient
universe. Each admitted ambient shape is degreewise small in the indexing
universe; the same original ambient shape occurs in the hypothesis and the
conclusion. Source presentability supplies colimits of these admitted shapes. -/
theorem IsQuasicategoryLeftAdjoint.hasUniversalColimits_smallShapes_of_leftExact
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hColim : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{v} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c)
    (hUniv : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{v} K], HasUniversalColimitsOfShape K X) :
    ∀ (K : SSet.{u}) [FunctorToTypes.Small.{v} K], HasUniversalColimitsOfShape K Y := by
  intro K hK
  exact hAdj.hasUniversalColimitsOfShape_of_leftExact hG hL (hColim K) (hUniv K)

/-- The bounded result for the Book's reflective localization predicate. -/
theorem IsLocalizationFunctor.hasUniversalColimits_smallShapes_of_leftExact
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L)
    (hColim : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{v} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c)
    (hUniv : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{v} K], HasUniversalColimitsOfShape K X) :
    ∀ (K : SSet.{u}) [FunctorToTypes.Small.{v} K], HasUniversalColimitsOfShape K Y := by
  obtain ⟨G, hAdj, hG⟩ := hLoc
  exact hAdj.hasUniversalColimits_smallShapes_of_leftExact hG hL hColim hUniv

/-- The common-universe form of HTT Lemma 6.1.3.15. -/
theorem IsQuasicategoryLeftAdjoint.hasUniversalColimits_of_leftExact
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hColim : ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimits X) : HasUniversalColimits Y := by
  intro K
  exact hAdj.hasUniversalColimitsOfShape_of_leftExact hG hL (hColim K) (hUniv K)

/-- The same conclusion phrased using the reflective localization predicate. -/
theorem IsLocalizationFunctor.hasUniversalColimits_of_leftExact
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L)
    (hColim : ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimits X) : HasUniversalColimits Y := by
  obtain ⟨G, hAdj, hG⟩ := hLoc
  exact hAdj.hasUniversalColimits_of_leftExact hG hL hColim hUniv

end

end HigherToposTheory
