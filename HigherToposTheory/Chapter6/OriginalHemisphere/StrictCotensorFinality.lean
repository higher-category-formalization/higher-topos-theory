module

import all HigherToposTheory.Chapter6.OriginalHemisphere.FatConeExtensions
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictCotensorConeComposition
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonSphereRepresented
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-! The actual fat restriction in the chart of the original strict cotensor cone. -/

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open BifibrantSliceNerve SplitUniverseQuillen KanSliceBaseChange

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

variable {E Y : SSet.{u}} (p : E ⟶ Y) [Fibration p]

private abbrev P := (Δ[0] : SSet.{u+1})
private abbrev B := (Δ[1] : SSet.{u+1})
private abbrev shape (K : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj K

private theorem strictCone_shapeCylinder (K : SSet.{u}) {D : SSet.{u+1}}
    (J : KanSliceBaseChange.nerve Y ⟶ D) :
    fatLeftConeCylinder (shape K) ≫ strictCotensorChartFatCone p K J =
      strictCotensorChartCylinder p K J := by
  rw [fatLeftConeCylinder, Category.assoc, strictCotensorChartFatCone_cylinder,
    ← Category.assoc, ← comp_whiskerRight, CartesianMonoidalCategory.lift_snd, id_whiskerRight,
    Category.id_comp]

private theorem strictWitness_inl (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    fatJoinInl T B ≫ strictCotensorFatLimitWitness p K A J f =
      SSet.const (SSet.functionSpaceVertexEquiv (shape K) D (SSet.const (chartVertex J A))) := by
  rw [strictCotensorFatLimitWitness, fatLimitWitnessOfPrism, fatJoin.inl_desc]

private theorem strictWitness_target (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : P ⟶ B) ≫
        fatJoinInr T B ≫ strictCotensorFatLimitWitness p K A J f =
      SSet.const (SSet.functionSpaceVertexEquiv (shape K) D
        (SSet.const (chartVertex J (fibrationObject p)))) := by
  apply uncurry_injective
  rw [uncurry_natural_left, strictCotensorFatLimitWitness_cone,
    const_functionSpaceVertexEquiv_uncurry]
  have h : (shape K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : P ⟶ B)) =
      fst (shape K) P ≫ SSet.ι₁ := rfl
  rw [h, Category.assoc, strictCotensorChartCylinder_one]

private abbrev strictWholeProbe (K : SSet.{u}) (A : KanSlice Y)
    {D T : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (g : T ⟶ fatOvercategoryFiber (strictCotensorChartFatCone p K J)
      (SSet.const (chartVertex J A))) :=
  (fatOvercategoryHomEquiv _ T (g ≫ pullback.fst _ _)).val

private theorem strictWholeProbe_inl (K : SSet.{u}) (A : KanSlice Y)
    {D T : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (g : T ⟶ fatOvercategoryFiber (strictCotensorChartFatCone p K J)
      (SSet.const (chartVertex J A))) :
    fatJoinInl T (fatJoin P (shape K)) ≫ strictWholeProbe p K A J g =
      SSet.const (chartVertex J A) := by
  rw [strictWholeProbe, ← fatOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
    ← Category.assoc, SSet.comp_const]

private theorem strictWholeProbe_inr (K : SSet.{u}) (A : KanSlice Y)
    {D T : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (g : T ⟶ fatOvercategoryFiber (strictCotensorChartFatCone p K J)
      (SSet.const (chartVertex J A))) :
    fatJoinInr T (fatJoin P (shape K)) ≫ strictWholeProbe p K A J g =
      strictCotensorChartFatCone p K J :=
  (fatOvercategoryHomEquiv _ T (g ≫ pullback.fst _ _)).property

/-- The restrictions of extensions of the specified whole fat cone retain
the same probe vertex, both at the apex and on the diagram. -/
def strictWholeProbeRestrict (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) {M : SSet.{u+1}}
    (j : M ⟶ fatJoin P (shape K)) (y : D _⦋0⦌)
    (h : j ≫ strictCotensorChartFatCone p K J = SSet.const y) :
    fatOvercategoryFiber (strictCotensorChartFatCone p K J) (SSet.const (chartVertex J A)) ⟶
      fatOvercategoryFiber (SSet.const y : M ⟶ D) (SSet.const (chartVertex J A)) :=
  kanPullbackMapOver (fatOvercategoryChange _ j (𝟙 D) (by rw [Category.comp_id, h]))
    ((fatOvercategoryChange_projection _ j (𝟙 D) _).trans (Category.comp_id _)) _

private theorem strictWholeProbeRestrict_cylinder (K : SSet.{u}) (A : KanSlice Y)
    {D T : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) {M : SSet.{u+1}}
    (j : M ⟶ fatJoin P (shape K)) (y : D _⦋0⦌)
    (h : j ≫ strictCotensorChartFatCone p K J = SSet.const y)
    (g : T ⟶ fatOvercategoryFiber (strictCotensorChartFatCone p K J)
      (SSet.const (chartVertex J A))) :
    fatJoinCylinder T M ≫ (fatOvercategoryHomEquiv _ T
      (g ≫ strictWholeProbeRestrict p K A J j y h ≫ pullback.fst _ _)).val =
      fatJoinCylinder T M ≫ fatJoin.map (𝟙 T) j ≫ strictWholeProbe p K A J g := by
  rw [strictWholeProbe, strictWholeProbeRestrict, kanPullbackMapOver]
  rw [pullback.lift_fst, ← Category.assoc, fatOvercategoryHomEquiv_change, Category.comp_id]

private abbrev restrictApex (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :=
  strictWholeProbeRestrict p K A J (fatJoinInl P (shape K))
    (chartVertex J (strictCotensor p K)) (strictCotensorChartFatCone_apex p K J)

private abbrev restrictBase (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :=
  strictWholeProbeRestrict p K A J (fatJoinInr P (shape K))
    (chartVertex J (fibrationObject p)) (strictCotensorChartFatCone_base p K J)

/-- Compare the witnesses in the original chart with both short legs fixed. -/
theorem strictCotensorExtension_shortLegs (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K))
    (g : T ⟶ fatOvercategoryFiber (strictCotensorChartFatCone p K J)
      (SSet.const (chartVertex J A)))
    (h : g ≫ restrictApex p K A J = f ≫ strictCotensorProbeApexFamily p K A J) :
    fatLimitCompositionInclusion T ≫ fatConeExtensionWitness (strictWholeProbe p K A J g) =
      fatLimitCompositionInclusion T ≫ strictCotensorFatLimitWitness p K A J f := by
  apply fatLimitWitness_shortLegs
  · rw [strictWitness_inl]
    apply uncurry_injective
    rw [fatConeExtensionWitness_probe, strictWholeProbe_inl, SSet.comp_const,
      const_functionSpaceVertexEquiv_uncurry, SSet.comp_const]
  · apply uncurry_injective
    rw [fatConeExtensionWitness_cone, strictWholeProbe_inr, strictCone_shapeCylinder,
      strictCotensorFatLimitWitness_cone]
  · apply uncurry_injective
    rw [witnessFace, Category.assoc, fatConeExtensionWitness_apex,
      ← strictWholeProbeRestrict_cylinder p K A J (fatJoinInl P (shape K))
        (chartVertex J (strictCotensor p K)) (strictCotensorChartFatCone_apex p K J) g,
      ← Category.assoc g, h, Category.assoc f, strictCotensorProbeApexFamily_cylinder]
    have hs := strictCotensorFatLimitWitness_faces p K A J f 0
    rw [ite_eq_left rfl] at hs
    exact hs.symm.trans rfl

set_option maxHeartbeats 500000 in
/-- Restrict an actual extension of the prescribed fat cone to its base.
When its apex restriction is the given strict-probe family, the base
restriction is homotopic to the strict cotensor family on that same probe. -/
theorem strictCotensorExtension_restriction (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K))
    (g : T ⟶ fatOvercategoryFiber (strictCotensorChartFatCone p K J)
      (SSet.const (chartVertex J A)))
    (h : g ≫ restrictApex p K A J = f ≫ strictCotensorProbeApexFamily p K A J) :
    Nonempty (SSet.Homotopy (g ≫ restrictBase p K A J)
      (f ≫ strictCotensorProbeFatFamily p K A J)) := by
  let e := strictWholeProbe p K A J g
  let w := fatConeExtensionWitness e
  let v := strictCotensorFatLimitWitness p K A J f
  let x := chartVertex J A
  let y := chartVertex J (fibrationObject p)
  have h₀ : fatJoinInl T B ≫ w =
      SSet.const (SSet.functionSpaceVertexEquiv (shape K) D (SSet.const x)) := by
    apply uncurry_injective
    rw [fatConeExtensionWitness_probe, strictWholeProbe_inl, SSet.comp_const,
      const_functionSpaceVertexEquiv_uncurry, SSet.comp_const]
  have hw : fatJoinInr T B ≫ w = fatJoinInr T B ≫ v := by
    apply uncurry_injective
    rw [fatConeExtensionWitness_cone, strictWholeProbe_inr, strictCone_shapeCylinder,
      strictCotensorFatLimitWitness_cone]
  have h₁ : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : P ⟶ B) ≫
      fatJoinInr T B ≫ w = SSet.const (SSet.functionSpaceVertexEquiv (shape K) D (SSet.const y)) := by
    rw [hw, strictWitness_target]
  have hg : fatLimitWitnessFamily w h₀ h₁ = g ≫ restrictBase p K A J := by
    apply fatLimitWitnessFamily_eq_of_cylinder
    change uncurry (witnessFace 1 ≫ fatConeExtensionWitness e) = _
    have hb := fatConeExtensionWitness_base e
    exact hb.trans (congrArg (fun m ↦ witnessFaceReorder (shape K) T ≫ m)
      (strictWholeProbeRestrict_cylinder p K A J (fatJoinInr P (shape K)) y
        (strictCotensorChartFatCone_base p K J) g).symm)
  have hf : fatLimitWitnessFamily v (strictWitness_inl p K A J f)
      (strictWitness_target p K A J f) = f ≫ strictCotensorProbeFatFamily p K A J := by
    apply fatLimitWitnessFamily_eq_of_cylinder
    have hv := strictCotensorFatLimitWitness_faces p K A J f 1
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hv
    exact hv
  rw [← hg, ← hf]
  exact fatLimitWitnessFamily_homotopy h₀ (strictWitness_inl p K A J f) h₁
    (strictWitness_target p K A J f) (strictCotensorExtension_shortLegs p K A J f g h)

/-- The fixed-probe apex restriction has a section and contractible fibers. -/
theorem strictCotensorExtension_apex_rlp (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D) :
    (monomorphisms SSet.{u+1}).rlp (restrictApex p K A J) := by
  let i := fatJoinInl P (shape K)
  let q := strictCotensorChartFatCone p K J
  let a := chartVertex J (strictCotensor p K)
  let x : P ⟶ D := SSet.const (chartVertex J A)
  have : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from i
  have hq : i ≫ q = SSet.const a := strictCotensorChartFatCone_apex p K J
  let m := fatOvercategoryChange (r := SSet.const a) q i (𝟙 D) (by rw [Category.comp_id, hq])
  have liftAlong (b : P ⟶ D) (hb : i ≫ q = b) :
      (monomorphisms SSet.{u+1}).rlp
        (fatOvercategoryChange (r := b) q i (𝟙 D) (by rw [Category.comp_id, hb])) := by
    subst b
    exact rlp_fatOvercategoryRestrict_of_leftAnodyne i
      (leftAnodyneExtensions_fatLeftConeApex (shape K)) q
  have hm : (monomorphisms SSet.{u+1}).rlp m := liftAlong _ hq
  have hproj : m ≫ fatOvercategoryProjection (SSet.const a : P ⟶ D) =
      fatOvercategoryProjection q :=
    (fatOvercategoryChange_projection q i (𝟙 D) _).trans (Category.comp_id _)
  exact (monomorphisms SSet.{u+1}).rlp.of_isPullback
    (isPullback_vertexFiberMap _ _ m hproj x) hm

/-- For an equivalence chart, strict probe maps account for the entire
fixed-probe apex fiber. -/
theorem strictCotensorProbeApexFamily_isIso (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (strictCotensorProbeApexFamily p K A J)) := by
  let a := chartVertex J A
  let b := chartVertex J (strictCotensor p K)
  let m := strictChartMappingCylinder J A (strictCotensor p K)
  let e := pointCotensorNatIso.app (cylinderMappingFiber a b)
  have h : curry (snd P _ ≫ m) = m ≫ e.inv := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change curry (snd P _ ≫ m) ≫ pointCotensorNatIso.hom.app _ = _
    let U := largeHom A (strictCotensor p K)
    let c := curry (snd P U ≫ m)
    let z : P _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hc : c ≫ lift (SSet.const z) (𝟙 _) = lift (SSet.const z) (𝟙 U) ≫ (P ◁ c) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    change c ≫ pointCotensorNatIso.hom.app _ = m
    rw [pointCotensorNatIso_hom_app, ← Category.assoc, hc, Category.assoc, ← uncurry_eq,
      uncurry_curry, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  have hm : IsIso (toKanHomotopyCategory.map m) :=
    strictChartMappingCylinder_isIso J hJ A (strictCotensor p K)
  change IsIso (toKanHomotopyCategory.map (curry (snd P _ ≫ m) ≫
    (constantFatOverFiberIso a b).inv))
  rw [h, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  infer_instance

set_option maxHeartbeats 500000 in
/-- The actual base restriction on whole-cone extensions is a homotopy
equivalence at every strict probe in the equivalence chart. -/
theorem strictCotensorExtension_base_homotopyInverse (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) :
    HasSimplicialHomotopyInverse (restrictBase p K A J) := by
  let R := restrictApex p K A J
  let S := restrictBase p K A J
  let F := strictCotensorProbeApexFamily p K A J
  let G := strictCotensorProbeFatFamily p K A J
  have hR := strictCotensorExtension_apex_rlp p K A J
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hR
  have hFR : (F ≫ s) ≫ R = F := by rw [Category.assoc, hs, Category.comp_id]
  have hhom := strictCotensorExtension_restriction p K A J (𝟙 _) (F ≫ s)
    (by simpa only [Category.id_comp] using hFR)
  simp only [Category.id_comp] at hhom
  have hmap : toKanHomotopyCategory.map ((F ≫ s) ≫ S) = toKanHomotopyCategory.map G :=
    map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) hhom.some
  let x : P ⟶ D := SSet.const (chartVertex J A)
  let : (largeHom A (strictCotensor p K)).KanComplex :=
    KanSliceBaseChange.liftedKan Y A (strictCotensor p K)
  let : (fatOvercategoryFiber (strictCotensorChartFatCone p K J) x).KanComplex :=
    kanComplex_fatOvercategoryFiber _ _
  let : (fatOvercategoryFiber (SSet.const (chartVertex J (strictCotensor p K)) : P ⟶ D) x).KanComplex :=
    kanComplex_fatOvercategoryFiber _ _
  let : (fatOvercategoryFiber (SSet.const (chartVertex J (fibrationObject p)) : shape K ⟶ D) x).KanComplex :=
    kanComplex_fatOvercategoryFiber _ _
  have hS : IsIso (toKanHomotopyCategory.map G) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan G).2
      (strictCotensorProbeFatFamily_homotopyInverse p K A J hJ)
  have hF : IsIso (toKanHomotopyCategory.map F) := strictCotensorProbeApexFamily_isIso p K A J hJ
  have hR' : IsIso (toKanHomotopyCategory.map R) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan R).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms R hR)
  have hsR : IsIso (toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map R) := by
    rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    infer_instance
  have hs' := IsIso.of_isIso_comp_right (toKanHomotopyCategory.map s) (toKanHomotopyCategory.map R)
  have hFs : IsIso (toKanHomotopyCategory.map (F ≫ s)) := by
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  have hcomp : IsIso (toKanHomotopyCategory.map (F ≫ s) ≫ toKanHomotopyCategory.map S) := by
    rw [← CategoryTheory.Functor.map_comp, hmap]
    exact hS
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan S).1
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (F ≫ s)) _)

private abbrev strictChartDiagram (K : SSet.{u}) {D : SSet.{u+1}}
    (J : KanSliceBaseChange.nerve Y ⟶ D) : shape K ⟶ D :=
  SSet.const (chartVertex J (fibrationObject p))

/-- The actual cone point, lifted to the fiber over its prescribed apex. -/
def strictCotensorPointAtApex (K : SSet.{u}) {D : SSet.{u+1}}
    (J : KanSliceBaseChange.nerve Y ⟶ D) :
    P ⟶ fatOvercategoryFiber (strictChartDiagram p K J)
      (SSet.const (chartVertex J (strictCotensor p K))) := by
  refine pullback.lift (SSet.const (strictCotensorChartFatConePoint p K J)) (𝟙 P) ?_
  rw [Category.id_comp, fatOvercategoryProjection_homEquiv, ← SSet.yonedaEquiv_symm_zero]
  change fatJoinInl P (shape K) ≫
    (fatOvercategoryHomEquiv (strictChartDiagram p K J) P
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact strictCotensorChartFatCone_apex p K J

/-- A thin representative can be chosen over the strict apex, with a
coherent path to the prescribed fat cone in that same apex fiber. -/
theorem exists_strictCotensorThinRepresentative (K : SSet.{u})
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D) :
    let b := strictChartDiagram p K J
    let a : P ⟶ D := SSet.const (chartVertex J (strictCotensor p K))
    ∃ (c : P ⟶ simplicialOvercategoryFiber b a)
      (H : SSet.coherentIso.{u+1} ⟶ fatOvercategoryFiber b a),
      (SSet.const SSet.coherentIso.x₀ : P ⟶ _) ≫ H = c ≫ fatOvercategoryFiberComparison b a ∧
      (SSet.const SSet.coherentIso.x₁ : P ⟶ _) ≫ H = strictCotensorPointAtApex p K J := by
  dsimp only
  let b := strictChartDiagram p K J
  let a : P ⟶ D := SSet.const (chartVertex J (strictCotensor p K))
  let z := strictCotensorPointAtApex p K J
  let I := fatOvercategoryFiber b a
  let j := fatOvercategoryFiberComparison b a
  let e : B ⟶ SSet.coherentIso.{u+1} :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  let : I.KanComplex := kanComplex_fatOvercategoryFiber b a
  obtain ⟨r, _, ⟨Hr⟩⟩ := hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison b a
  obtain ⟨H⟩ := KanHomotopyCategory.homotopy_precomp z Hr
  let l : B ⟶ P ⊗ B := lift (SSet.stdSimplex.isTerminalObj₀.from B) (𝟙 B)
  let s : B ⟶ I := l ≫ H.h
  have hLift : HasLiftingProperty e (terminal.from I) :=
    anodyneExtensions_coherentIso_forwardEdge _ (by
      rw [← HomotopicalAlgebra.fibration_iff]
      infer_instance)
  let sq : CommSq s e (terminal.from I) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift := hLift.sq_hasLift sq
  refine ⟨z ≫ r, sq.lift, ?_, ?_⟩
  · have v : (SSet.const SSet.coherentIso.x₀ : P ⟶ _) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : P ⟶ B) ≫ e := rfl
    rw [v, Category.assoc, sq.fac_left]
    change _ ≫ l ≫ H.h = _
    rw [← Category.assoc, show (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : P ⟶ B) ≫
      l = SSet.ι₀ from by
        apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [l, SSet.ι₀], H.h₀, Category.assoc]
  · have v : (SSet.const SSet.coherentIso.x₁ : P ⟶ _) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : P ⟶ B) ≫ e := rfl
    rw [v, Category.assoc, sq.fac_left]
    change _ ≫ l ≫ H.h = _
    rw [← Category.assoc, show (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : P ⟶ B) ≫
      l = SSet.ι₁ from by
        apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [l, SSet.ι₁], H.h₁, Category.comp_id]

/-- The fixed-apex comparison on the actual joins. The two restrictions of
the coherent family are the chosen thin cone pulled to the fat join and the
literal strict cotensor cone. -/
theorem exists_strictCotensorConeHomotopy (K : SSet.{u})
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D) :
    let b := strictChartDiagram p K J
    let a := chartVertex J (strictCotensor p K)
    ∃ (q : simplicialLeftCone (shape K) ⟶ D)
      (H : fatJoin SSet.coherentIso.{u+1} (shape K) ⟶ D),
      fatJoinInl SSet.coherentIso (shape K) ≫ H = SSet.const a ∧
      fatJoinInr SSet.coherentIso (shape K) ≫ H = b ∧
      fatJoin.map (SSet.const SSet.coherentIso.x₀ : P ⟶ _) (𝟙 (shape K)) ≫ H =
        fatJoinComparison P (shape K) ≫ q ∧
      fatJoin.map (SSet.const SSet.coherentIso.x₁ : P ⟶ _) (𝟙 (shape K)) ≫ H =
        strictCotensorChartFatCone p K J := by
  dsimp only
  let b := strictChartDiagram p K J
  obtain ⟨c, F, h₀, h₁⟩ := exists_strictCotensorThinRepresentative p K J
  let q := (simplicialOvercategoryHomEquiv b P (c ≫ pullback.fst _ _)).val
  let H := (fatOvercategoryHomEquiv b SSet.coherentIso (F ≫ pullback.fst _ _)).val
  refine ⟨q, H, ?_, (fatOvercategoryHomEquiv b _ _).property, ?_, ?_⟩
  · change fatJoinInl _ _ ≫ (fatOvercategoryHomEquiv b _ _).val = _
    rw [← fatOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.comp_const]
  · change _ ≫ (fatOvercategoryHomEquiv b _ _).val = _
    rw [← fatOvercategoryHomEquiv_naturality, ← Category.assoc, h₀, Category.assoc,
      fatOvercategoryFiberComparison_fst, ← Category.assoc, fatOvercategoryHomEquiv_comparison]
  · change _ ≫ (fatOvercategoryHomEquiv b _ _).val = _
    rw [← fatOvercategoryHomEquiv_naturality, ← Category.assoc, h₁, strictCotensorPointAtApex,
      pullback.lift_fst, ← SSet.yonedaEquiv_symm_zero]
    change (fatOvercategoryHomEquiv b P (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
/-- The cone chosen in the thin model has the same invertible restriction
on fat extensions at every strict probe. The specified fat cone is connected
to this representative by the join cylinder over the fixed apex and diagram. -/
theorem exists_strictCotensorThinRestriction (K : SSet.{u})
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) :
    ∃ (q : simplicialLeftCone (shape K) ⟶ D)
      (H : fatJoin SSet.coherentIso.{u+1} (shape K) ⟶ D),
      fatJoinInl SSet.coherentIso (shape K) ≫ H = SSet.const (chartVertex J (strictCotensor p K)) ∧
      fatJoinInr SSet.coherentIso (shape K) ≫ H = strictChartDiagram p K J ∧
      fatJoin.map (SSet.const SSet.coherentIso.x₀ : P ⟶ _) (𝟙 (shape K)) ≫ H =
        fatJoinComparison P (shape K) ≫ q ∧
      fatJoin.map (SSet.const SSet.coherentIso.x₁ : P ⟶ _) (𝟙 (shape K)) ≫ H =
        strictCotensorChartFatCone p K J ∧
      ∀ A : KanSlice Y, IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrict (fatJoinComparison P (shape K) ≫ q)
          (fatJoinInr P (shape K)) (SSet.const (chartVertex J A)))) := by
  obtain ⟨q, H, ha, hb, h₀, h₁⟩ := exists_strictCotensorConeHomotopy p K J
  refine ⟨q, H, ha, hb, h₀, h₁, fun A ↦ ?_⟩
  let F := fatConeFamilyProduct (shape K) SSet.coherentIso ≫ H
  let k := fatJoinInr P (shape K)
  let x : P ⟶ D := SSet.const (chartVertex J A)
  have end₀ : lift (𝟙 (fatJoin P (shape K))) (SSet.const SSet.coherentIso.x₀) ≫ F =
      fatJoinComparison P (shape K) ≫ q := by
    dsimp only [F]
    rw [← Category.assoc, fatConeFamilyProduct_at, h₀]
  have end₁ : lift (𝟙 (fatJoin P (shape K))) (SSet.const SSet.coherentIso.x₁) ≫ F =
      strictCotensorChartFatCone p K J := by
    dsimp only [F]
    rw [← Category.assoc, fatConeFamilyProduct_at, h₁]
  have he := fatOvercategoryFiberRestrict_isIso_iff_of_coherentCylinder k F x
  rw [end₀, end₁] at he
  apply he.mpr
  have aux (b : shape K ⟶ D) (h : k ≫ strictCotensorChartFatCone p K J = b)
      (hs : HasSimplicialHomotopyInverse
        (fatOvercategoryFiberRestrictTo (strictCotensorChartFatCone p K J) k b h x)) :
      IsIso (toKanHomotopyCategory.map
        (fatOvercategoryFiberRestrict (strictCotensorChartFatCone p K J) k x)) := by
    subst b
    let : (fatOvercategoryFiber (strictCotensorChartFatCone p K J) x).KanComplex :=
      kanComplex_fatOvercategoryFiber _ _
    let : (fatOvercategoryFiber (k ≫ strictCotensorChartFatCone p K J) x).KanComplex :=
      kanComplex_fatOvercategoryFiber _ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hs
  exact aux _ (strictCotensorChartFatCone_base p K J)
    (strictCotensorExtension_base_homotopyInverse p K A J hJ)

private theorem strictCotensorChartFatCone_naturality (K : SSet.{u})
    {D D' : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) (F : D ⟶ D') :
    strictCotensorChartFatCone p K J ≫ F = strictCotensorChartFatCone p K (J ≫ F) := by
  apply fatJoin.hom_ext
  · rw [← Category.assoc, strictCotensorChartFatCone_apex, strictCotensorChartFatCone_apex,
      SSet.const_comp]
    rfl
  · rw [← Category.assoc, strictCotensorChartFatCone_cylinder, strictCotensorChartFatCone_cylinder]
    simp only [strictCotensorChartCylinder, Category.assoc]
  · rw [← Category.assoc, strictCotensorChartFatCone_base, strictCotensorChartFatCone_base,
      SSet.const_comp]
    rfl

set_option maxHeartbeats 700000 in
/-- The specific charted strict cotensor cone is final in the fat
overcategory of its original constant diagram. -/
theorem strictCotensorChartFatConePoint_isHFinal (K : SSet.{u})
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) :
    SimplicialMap.IsHFinal (strictCotensorChartFatConePoint p K J) := by
  let N := KanSliceBaseChange.nerve Y
  let I := 𝟙 N
  let s := strictCotensorChartFatCone p K I
  obtain ⟨q, H, ha, hb, h₀, h₁, hp⟩ :=
    exists_strictCotensorThinRestriction p K I (SSet.categoricalEquivalences.id_mem N)
  have hq : IsLimitDiagram q := by
    apply isLimitDiagram_of_fatConeFiberRestrict
    intro x
    let A := coherentNerveVertexEquiv (C Y) (SSet.yonedaEquiv x)
    have hx : (SSet.const (chartVertex I A) : P ⟶ N) = x := by
      have hv : chartVertex I A = SSet.yonedaEquiv x :=
        (coherentNerveVertexEquiv (C Y)).symm_apply_apply _
      rw [hv, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact hx ▸ hp A
  have hqJ : IsLimitDiagram (q ≫ J) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hJ
      (show simplicialJoin P (shape K) ⟶ N from q)).2 hq
  have hn : s ≫ J = strictCotensorChartFatCone p K J := by
    change strictCotensorChartFatCone p K (𝟙 N) ≫ J = _
    rw [strictCotensorChartFatCone_naturality, Category.id_comp]
  have hbase : strictChartDiagram p K I ≫ J = strictChartDiagram p K J := by
    rw [strictChartDiagram, strictChartDiagram, SSet.const_comp]
    rfl
  have hqbase : simplicialJoinInr P (shape K) ≫ q ≫ J = strictChartDiagram p K J := by
    have baseq : simplicialJoinInr P (shape K) ≫ q = strictChartDiagram p K I := by
      have hh := congrArg (fatJoinInr P (shape K) ≫ ·) h₀
      simp only [← Category.assoc, fatJoin.inr_map, Category.id_comp, fatJoinInr_comparison] at hh
      exact hh.symm.trans hb
    rw [← Category.assoc, baseq, hbase]
  exact isHFinal_of_fatConeHomotopy (strictChartDiagram p K J) (q ≫ J) hqJ hqbase
    (strictCotensorChartFatCone p K J) (strictCotensorChartFatCone_base p K J) (H ≫ J)
    (by rw [← Category.assoc, hb, hbase])
    (by rw [← Category.assoc, h₀, Category.assoc])
    (by rw [← Category.assoc, h₁]; exact hn)

/-- The actual supplied sphere cone, transported along the universe
identification of its indexing shape. -/
private abbrev suppliedSphereInStrictShape {D : SSet.{u+1}} {b : D _⦋0⦌}
    {i : ℕ} (τ : SphereTruncation b i) :
    simplicialJoin P (shape (Equator.{u} i)) ⟶ D :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 P ×ₘ (equatorUniverseIso i).hom) ≫ τ.cone

set_option maxHeartbeats 500000 in
/-- Compare one original sphere cone to the strict cotensor over the
identified diagram. The coherent family has the actual supplied evaluation
cylinder and the actual strict evaluation cylinder as its two ends. -/
theorem exists_suppliedSphereStrictCylinderComparison
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) {b : D _⦋0⦌} {i : ℕ}
    (τ : SphereTruncation b i) (hb : b = chartVertex J (fibrationObject p)) :
    let K := shape (Equator.{u} i)
    let I := SSet.coherentIso.{u+1}
    ∃ (H : fatJoin I K ⟶ D),
      fatJoinInr I K ≫ H = SSet.const b ∧
      fatLeftConeCylinder K ≫
        fatJoin.map (SSet.const SSet.coherentIso.x₀ : P ⟶ I) (𝟙 K) ≫ H =
        ((equatorUniverseIso i).hom ▷ B) ≫ suppliedSphereCylinder τ ∧
      fatLeftConeCylinder K ≫
        fatJoin.map (SSet.const SSet.coherentIso.x₁ : P ⟶ I) (𝟙 K) ≫ H =
        strictCotensorChartCylinder p (Equator.{u} i) J := by
  dsimp only
  let K := shape (Equator.{u} i)
  let q := suppliedSphereInStrictShape τ
  let r := strictCotensorChartFatCone p (Equator.{u} i) J
  let d : K ⟶ D := SSet.const b
  have hqb : simplicialJoinInr P K ≫ q = d := by
    dsimp only [q, suppliedSphereInStrictShape, d]
    have hh := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
      (𝟙 P) (equatorUniverseIso i).hom
    rw [← Category.assoc]
    erw [hh, Category.assoc, τ.cone_restrict, SSet.comp_const]
  have hq : IsLimitDiagram q := (isLimitDiagram_iff_of_iso_left (equatorUniverseIso i) τ.cone).2 τ.isLimit
  have hr : fatJoinInr P K ≫ r = d := by
    exact (strictCotensorChartFatCone_base p (Equator.{u} i) J).trans (congrArg SSet.const hb.symm)
  have hq' : fatJoinInr P K ≫ (fatJoinComparison P K ≫ q) = d := by
    rw [← Category.assoc, fatJoinInr_comparison, hqb]
  obtain ⟨H, hbase, hleft, hright⟩ := exists_coherentComparison_of_finalFatCones
    d (fatJoinComparison P K ≫ q) r hq' hr
    (isHFinal_fatConeOfLimit d q hq hqb)
    (show SimplicialMap.IsHFinal (SSet.yonedaEquiv ((fatOvercategoryHomEquiv d P).symm ⟨r, hr⟩)) from by
      subst b
      exact strictCotensorChartFatConePoint_isHFinal p (Equator.{u} i) J hJ)
  refine ⟨H, hbase, ?_, ?_⟩
  · rw [hleft, ← Category.assoc]
    have hc : fatLeftConeCylinder K ≫ fatJoinComparison P K = actualConeCylinderCollapse K := by
      rw [fatLeftConeCylinder, Category.assoc, fatJoinCylinder_comparison]
      rfl
    rw [hc, suppliedSphereCylinder_restrict]
  · rw [hright, strictCone_shapeCylinder]

private abbrev liftedSphereLastVertex (i : ℕ) : P ⟶ shape (Equator.{u} i) :=
  (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫
    SSet.uliftFunctor.{u+1,u}.map
      (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} i)

private abbrev fatSphereFamilyAtLast (i : ℕ) (v : SSet.coherentIso.{u+1} _⦋0⦌) :
    B ⟶ fatJoin SSet.coherentIso (shape (Equator.{u} i)) :=
  cylinderAtPoint (liftedSphereLastVertex i) ≫ fatLeftConeCylinder (shape (Equator.{u} i)) ≫
    fatJoin.map (SSet.const v : P ⟶ _) (𝟙 _)

/-- The single-sphere comparison carries the given evaluation edge and the
strict evaluation edge at the literal lifted last vertex. -/
theorem exists_suppliedSphereStrictLastVertexComparison
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) {b : D _⦋0⦌} {i : ℕ}
    (τ : SphereTruncation b i) (hb : b = chartVertex J (fibrationObject p)) :
    ∃ H : fatJoin SSet.coherentIso.{u+1} (shape (Equator.{u} i)) ⟶ D,
      fatJoinInr SSet.coherentIso (shape (Equator.{u} i)) ≫ H = SSet.const b ∧
      fatSphereFamilyAtLast i SSet.coherentIso.x₀ ≫ H = SSet.yonedaEquiv.symm τ.evaluation.edge ∧
      fatSphereFamilyAtLast i SSet.coherentIso.x₁ ≫ H =
        SSet.yonedaEquiv.symm ((strictSliceEdge (strictCotensorEvaluation p
          (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} i))).map J).edge := by
  obtain ⟨H, hbase, h₀, h₁⟩ := exists_suppliedSphereStrictCylinderComparison p J hJ τ hb
  refine ⟨H, hbase, ?_, ?_⟩
  · simp only [fatSphereFamilyAtLast, Category.assoc, h₀]
    exact suppliedSphereCylinder_liftedLastVertex τ
  · simp only [fatSphereFamilyAtLast, Category.assoc, h₁]
    exact strictCotensorChartCylinder_at p (SSet.const (boundaryLastVertex i)) J

attribute [local instance] quasicategory_simplicialOvercategory

/-- In the target chart the supplied end is the cylinder of the original
iterated-slice cone followed by the actual slice projection of the triangle. -/
theorem exists_triangleTargetStrictCylinderComparison {D : SSet.{u+1}} [D.Quasicategory]
    {x y z : D _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) {i : ℕ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (J : KanSliceBaseChange.nerve Y ⟶ pointSlice D y)
    (hJ : SSet.categoricalEquivalences J)
    (hb : overcategoryVertex f = chartVertex J (fibrationObject p)) :
    let K := shape (Equator.{u} i)
    let I := SSet.coherentIso.{u+1}
    ∃ H : fatJoin I K ⟶ pointSlice D y,
      fatJoinInr I K ≫ H = SSet.const (overcategoryVertex f) ∧
      fatLeftConeCylinder K ≫
        fatJoin.map (SSet.const SSet.coherentIso.x₀ : P ⟶ I) (𝟙 K) ≫ H =
        ((equatorUniverseIso i).hom ▷ B) ≫ suppliedSphereCylinder υ ≫ sphereSliceProjection g ∧
      fatLeftConeCylinder K ≫
        fatJoin.map (SSet.const SSet.coherentIso.x₁ : P ⟶ I) (𝟙 K) ≫ H =
        strictCotensorChartCylinder p (Equator.{u} i) J := by
  simpa only [suppliedSphereCylinder_triangleTargetSphere] using
    exists_suppliedSphereStrictCylinderComparison p J hJ (triangleTargetSphere σ υ) hb

private def fatPointCylinder : B ⟶ fatJoin P P :=
  cylinderAtPoint (𝟙 P) ≫ fatLeftConeCylinder P

private theorem fatPointCylinder_detects {D : SSet.{u+1}} {q r : fatJoin P P ⟶ D}
    (h : fatPointCylinder ≫ q = fatPointCylinder ≫ r) : q = r := by
  have hc : snd (P ⊗ P) B ≫ fatPointCylinder = fatJoinCylinder P P := by
    rw [fatPointCylinder, fatLeftConeCylinder, ← Category.assoc, ← Category.assoc]
    have h : (snd (P ⊗ P) B ≫ cylinderAtPoint (𝟙 P)) ≫
        (lift (SSet.stdSimplex.isTerminalObj₀.from P) (𝟙 P) ▷ B) = 𝟙 ((P ⊗ P) ⊗ B) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [cylinderAtPoint]
    rw [h, Category.id_comp]
  have h' : fatJoinCylinder P P ≫ q = fatJoinCylinder P P ≫ r := by
    calc
      fatJoinCylinder P P ≫ q = (snd (P ⊗ P) B ≫ fatPointCylinder) ≫ q :=
        congrArg (· ≫ q) hc.symm
      _ = (snd (P ⊗ P) B ≫ fatPointCylinder) ≫ r :=
        (Category.assoc _ _ _).trans ((congrArg (snd (P ⊗ P) B ≫ ·) h).trans (Category.assoc _ _ _).symm)
      _ = fatJoinCylinder P P ≫ r := congrArg (· ≫ r) hc
  apply fatJoin.hom_ext
  · have e := congrArg ((SSet.ι₀ : P ⊗ P ⟶ _) ≫ ·) h'
    rw [ι₀_fatJoinCylinder_assoc, ι₀_fatJoinCylinder_assoc] at e
    have ee := congrArg (lift (𝟙 P) (𝟙 P) ≫ ·) e
    simpa only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] using ee
  · exact h'
  · have e := congrArg ((SSet.ι₁ : P ⊗ P ⟶ _) ≫ ·) h'
    rw [ι₁_fatJoinCylinder_assoc, ι₁_fatJoinCylinder_assoc] at e
    have ee := congrArg (lift (𝟙 P) (𝟙 P) ≫ ·) e
    simpa only [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] using ee

@[reassoc]
private theorem fatSphereFamilyAtLast_restrict (i : ℕ) (v : SSet.coherentIso.{u+1} _⦋0⦌) :
    fatSphereFamilyAtLast i v = fatPointCylinder ≫
      fatJoin.map (SSet.const v : P ⟶ _) (𝟙 P) ≫
      fatJoin.map (𝟙 SSet.coherentIso) (liftedSphereLastVertex i) := by
  let b := liftedSphereLastVertex i
  have h : cylinderAtPoint b = cylinderAtPoint (𝟙 P) ≫ (b ▷ B) := by
    simpa only [Category.id_comp] using (cylinderAtPoint_precomp (𝟙 P) b).symm
  have hh : (b ▷ B) ≫ fatLeftConeCylinder (shape (Equator.{u} i)) =
      fatLeftConeCylinder P ≫ fatJoin.map (𝟙 P) b := by
    simp only [fatLeftConeCylinder, Category.assoc, fatJoin.cylinder_map, ← comp_whiskerRight_assoc]
    congr 1
  rw [fatSphereFamilyAtLast, h, Category.assoc, reassoc_of% hh, fatPointCylinder, Category.assoc]
  simp only [← Category.assoc, ← fatJoin.map_comp, Category.id_comp, Category.comp_id]
  rfl

private theorem fatPointCylinder_comparison {D : SSet.{u+1}} {x y : D _⦋0⦌} (e : Edge x y) :
    fatPointCylinder ≫ fatJoinComparison P P ≫
        (simplicialOvercategoryVertexEquiv (SSet.const y : P ⟶ D)
          (overcategoryVertex e)).val = SSet.yonedaEquiv.symm e.edge := by
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  have h : fatLeftConeCylinder P ≫ fatJoinComparison P P = actualConeCylinderCollapse P := by
    rw [fatLeftConeCylinder, Category.assoc, fatJoinCylinder_comparison]
    rfl
  rw [fatPointCylinder, Category.assoc, reassoc_of% h, ← Category.assoc,
    actualConeCylinderCollapse_at]
  have hid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 P ×ₘ 𝟙 P) =
      𝟙 (LeanFormalizations.Quasicategories.simplicialJoin P P) := by
    rw [← prod_id]
    exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id (P, P)
  rw [limitEvaluationEdge]
  change (joinPointIso.inv ≫ _ ) ≫ joinPointIso.hom ≫ SSet.yonedaEquiv.symm e.edge = _
  erw [hid, Category.comp_id]
  exact Iso.inv_hom_id_assoc joinPointIso _

set_option maxHeartbeats 600000 in
/-- The single-sphere comparison gives an isomorphism of the literal
evaluations in the original point slice of the chart. -/
theorem suppliedSphereStrictEvaluationIso
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) {i : ℕ}
    (τ : SphereTruncation (chartVertex J (fibrationObject p)) i) :
    Nonempty (SSet.HomotopyCategory.mk (overcategoryVertex τ.evaluation) ≅
      SSet.HomotopyCategory.mk (overcategoryVertex ((strictSliceEdge (strictCotensorEvaluation p
        (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} i))).map J))) := by
  let D₀ : P ⟶ D := SSet.const (chartVertex J (fibrationObject p))
  let c := overcategoryVertex τ.evaluation
  let e := (strictSliceEdge (strictCotensorEvaluation p
      (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} i))).map J
  let d := overcategoryVertex e
  let F := fatOvercategoryComparison D₀
  obtain ⟨H, h, h₀, h₁⟩ := exists_suppliedSphereStrictLastVertexComparison p J hJ τ rfl
  let R := fatJoin.map (𝟙 SSet.coherentIso) (liftedSphereLastVertex i) ≫ H
  have hR : fatJoinInr SSet.coherentIso P ≫ R = D₀ := by
    dsimp only [R, D₀]
    rw [fatJoin.inr_map_assoc, h, SSet.comp_const]
  let m := (fatOvercategoryHomEquiv D₀ SSet.coherentIso).symm ⟨R, hR⟩
  have hm : (fatOvercategoryHomEquiv D₀ _ m).val = R := by
    dsimp only [m]
    rw [Equiv.apply_symm_apply]
  have hv (v : (simplicialOvercategory D₀) _⦋0⦌) :
      (simplicialOvercategoryHomEquiv D₀ P (SSet.const v)).val =
        (simplicialOvercategoryVertexEquiv D₀ v).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
  have left : (SSet.const SSet.coherentIso.x₀ : P ⟶ _) ≫ m = (SSet.const c : P ⟶ _) ≫ F := by
    apply (fatOvercategoryHomEquiv D₀ P).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hm, fatOvercategoryHomEquiv_comparison]
    rw [hv c]
    apply fatPointCylinder_detects
    dsimp only [R, c]
    rw [← fatSphereFamilyAtLast_restrict_assoc]
    change fatSphereFamilyAtLast i SSet.coherentIso.x₀ ≫ H = _
    exact h₀.trans (fatPointCylinder_comparison τ.evaluation).symm
  have right : (SSet.const SSet.coherentIso.x₁ : P ⟶ _) ≫ m = (SSet.const d : P ⟶ _) ≫ F := by
    apply (fatOvercategoryHomEquiv D₀ P).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hm, fatOvercategoryHomEquiv_comparison]
    rw [hv d]
    apply fatPointCylinder_detects
    dsimp only [R, d]
    rw [← fatSphereFamilyAtLast_restrict_assoc]
    change fatSphereFamilyAtLast i SSet.coherentIso.x₁ ≫ H = _
    exact h₁.trans (fatPointCylinder_comparison e).symm
  have eq₀ := congrArg SSet.yonedaEquiv left
  have eq₁ := congrArg SSet.yonedaEquiv right
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at eq₀ eq₁
  let : IsIso (SSet.HomotopyCategory.homMk SSet.coherentIso.hom.{u+1}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
  let G := SSet.mapHomotopyCategory F
  let : G.IsEquivalence := (isCategoricalEquivalence_fatOvercategoryComparison D₀).isEquivalence_mapHomotopyCategory
  let a : SSet.HomotopyCategory.mk (m.app _ SSet.coherentIso.x₀) ≅
      SSet.HomotopyCategory.mk (m.app _ SSet.coherentIso.x₁) :=
    (SSet.mapHomotopyCategory m).mapIso (asIso (SSet.HomotopyCategory.homMk SSet.coherentIso.hom))
  have a' : G.obj (SSet.HomotopyCategory.mk c) ≅ G.obj (SSet.HomotopyCategory.mk d) := by
    change SSet.HomotopyCategory.mk (F.app _ c) ≅ SSet.HomotopyCategory.mk (F.app _ d)
    rw [← eq₀, ← eq₁]
    exact a
  exact ⟨G.preimageIso a'⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
