module

import HigherToposTheory.Chapter1.SingularPointedHomotopyComparison
import HigherToposTheory.Chapter1.SingularKanComplex

/-!
# Witnesses for pointed singular homotopies and the Euclidean `S²` consumer

1. A nonconstant moving family on `Δ[1] → cgSingular.obj ℝ` with a stationary vertex
   track at `v₀`, transposed via `singularPointedHomotopyEquiv.symm`.
2. A free homotopy on `Δ[1] → cgSingular.obj ℝ` with coincident endpoints taking
   `v₀` to `0` whose vertex track moves at `t = 1 / 2`, proved not stationary via
   `singularHomotopyEquiv_symm_stationary_iff`.
3. Two distinct nonconstant pointed sphere maps `∂Δ[3] → cgSingular.obj ℝ³` joined by
   an explicit continuous homotopy of Euclidean `S²` maps stationary at the literal
   `boundaryLastVertexSpherePoint 2`, yielding equality of `sphereClass` in `π₂` via
   `sphereClass_eq_of_euclideanS2Homotopy`.
4. A discriminating separation consumer `∂Δ[1] → cgSingular.obj Bool` whose two
   pointed maps have distinct `sphereClass` in `π₀` via
   `sphereClass_eq_iff_exists_euclideanSphereHomotopy`.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite Simplicial SSet
open HigherToposTheory
open HigherToposTheory.SingularSphereComparison
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped unitInterval SSet.modelCategoryQuillen

namespace SingularPointedHomotopyComparisonExamples
noncomputable section

private theorem cgSingular_kanComplex (Y : CompactlyGeneratedWeakHausdorff.{0}) :
    (cgSingular.obj Y).KanComplex := by
  let e := cgSingularIso.app Y
  have he : HomotopicalAlgebra.Fibration e.hom :=
    (HomotopicalAlgebra.fibration_iff _).2
      ((HomotopicalAlgebra.fibrations SSet.{0}).of_isIso _)
  exact @HomotopicalAlgebra.isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))

/-! ### 1 & 2. Moving family with fixed vertex vs. moving vertex track -/

private abbrev realCG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of ℝ, isWeakHausdorff_of_t2 ℝ⟩

private def intervalChart : |(Δ[1] : SSet.{0})| ≃ₜ I :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

private abbrev v0 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def y0 : (cgSingular.obj realCG) _⦋0⦌ :=
  (TopologicalCategory.singularVertexEquiv realCG).symm (0 : ℝ)

private theorem y0_val : TopologicalCategory.singularVertexEquiv realCG y0 = (0 : ℝ) :=
  Equiv.apply_symm_apply _ _

private theorem intervalChart_v0 : intervalChart (realizedVertex v0) = 0 := by
  have h : toTop.map (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫
      stdSimplex.toTopObjIsoI.hom =
      TopCat.const (X := |(Δ[0] : SSet.{0})|) (ULift.up (0 : I)) := by
    apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{0}) TopCat.I.{0}).injective
    rw [Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
    exact stdSimplex.δ_one_toSSetObjI.{0}
  have hv : realizedVertex v0 = toTop.map (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
      (realizedVertex (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [stdSimplex.δ_one_eq_const, toTop_const_apply]
  rw [hv]
  change ULift.down ((toTop.map (stdSimplex.δ (1 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.hom) _) = 0
  rw [h]
  rfl

private theorem intervalChart_v1 : intervalChart (realizedVertex v1) = 1 := by
  have h : toTop.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫
      stdSimplex.toTopObjIsoI.hom =
      TopCat.const (X := |(Δ[0] : SSet.{0})|) (ULift.up (1 : I)) := by
    apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{0}) TopCat.I.{0}).injective
    rw [Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
    exact stdSimplex.δ_zero_toSSetObjI.{0}
  have hv : realizedVertex v1 = toTop.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
      (realizedVertex (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [stdSimplex.δ_zero_eq_const, toTop_const_apply]
  rw [hv]
  change ULift.down ((toTop.map (stdSimplex.δ (0 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.hom) _) = 1
  rw [h]
  rfl

private def rampMap : C(|(Δ[1] : SSet.{0})|, realCG.obj) :=
  ⟨fun x => ((intervalChart x : I) : ℝ),
    continuous_subtype_val.comp intervalChart.continuous⟩

private def rampSimplicial : (Δ[1] : SSet.{0}) ⟶ cgSingular.obj realCG :=
  (cgGeometricRealizationAdjunction.homEquiv Δ[1] realCG) (cgHom rampMap)

private def constZeroSimplicial : (Δ[1] : SSet.{0}) ⟶ cgSingular.obj realCG :=
  SSet.const y0

private theorem rampSimplicial_adjoint : singularAdjoint rampSimplicial = rampMap := by
  unfold rampSimplicial singularAdjoint
  rw [Equiv.symm_apply_apply]
  rfl

private theorem constZeroSimplicial_adjoint :
    singularAdjoint constZeroSimplicial = ContinuousMap.const _ (0 : ℝ) := by
  rw [constZeroSimplicial, singularAdjoint_const, y0_val]

private theorem rampSimplicial_v0 : rampSimplicial.app (op ⦋0⦌) v0 = y0 := by
  rw [singularAdjoint_realizedVertex_eq_iff, rampSimplicial_adjoint, y0_val]
  change ((intervalChart (realizedVertex v0) : I) : ℝ) = 0
  rw [intervalChart_v0]
  rfl

private theorem constZeroSimplicial_v0 : constZeroSimplicial.app (op ⦋0⦌) v0 = y0 := by
  simp [constZeroSimplicial]

private theorem rampSimplicial_ne_constZero : rampSimplicial ≠ constZeroSimplicial := by
  intro h
  have he := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ cgSingular.obj realCG =>
    singularAdjoint f (realizedVertex v1)) h
  rw [rampSimplicial_adjoint, constZeroSimplicial_adjoint] at he
  change ((intervalChart (realizedVertex v1) : I) : ℝ) = 0 at he
  rw [intervalChart_v1] at he
  exact one_ne_zero he

private def stationaryRampHomotopy :
    (singularAdjoint rampSimplicial).Homotopy (singularAdjoint constZeroSimplicial) where
  toFun z := (1 - (z.1 : ℝ)) * ((intervalChart z.2 : I) : ℝ)
  continuous_toFun :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (intervalChart.continuous.comp continuous_snd))
  map_zero_left x := by
    rw [rampSimplicial_adjoint]
    change (1 - (0 : ℝ)) * ((intervalChart x : I) : ℝ) = ((intervalChart x : I) : ℝ)
    ring
  map_one_left x := by
    rw [constZeroSimplicial_adjoint]
    change (1 - (1 : ℝ)) * ((intervalChart x : I) : ℝ) = 0
    ring

private theorem stationaryRampHomotopy_v0 (t : I) :
    stationaryRampHomotopy (t, realizedVertex v0) =
      TopologicalCategory.singularVertexEquiv realCG y0 := by
  rw [y0_val]
  change (1 - (t : ℝ)) * ((intervalChart (realizedVertex v0) : I) : ℝ) = 0
  rw [intervalChart_v0]
  change (1 - (t : ℝ)) * 0 = 0
  ring

/-- Moving family with a fixed vertex: `rampSimplicial ≠ constZeroSimplicial` are joined by
a simplicial homotopy whose vertex track at `v0` is literally constant at `y0`, while
its value at `v1` moves from `1` to `0`. -/
example :
    rampSimplicial ≠ constZeroSimplicial ∧
      ∃ H : SSet.Homotopy rampSimplicial constZeroSimplicial,
        lift (SSet.const v0) (𝟙 (Δ[1] : SSet.{0})) ≫ H.h = SSet.const y0 ∧
        ((SSet.const v0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ H.h =
          SSet.const y0 ∧
        singularHomotopyEquiv _ _ H (0, realizedVertex v1) = (1 : ℝ) ∧
        singularHomotopyEquiv _ _ H (1, realizedVertex v1) = (0 : ℝ) := by
  let e := singularPointedHomotopyEquiv (f := rampSimplicial) (g := constZeroSimplicial) v0 y0
  let H := e.symm ⟨stationaryRampHomotopy, stationaryRampHomotopy_v0⟩
  refine ⟨rampSimplicial_ne_constZero, H.val, H.prop,
    (cylinder_vertexTrack_const_iff_whiskerRight H.val.h v0 y0).mp H.prop, ?_, ?_⟩
  · have hEq : singularHomotopyEquiv _ _ H.val = stationaryRampHomotopy :=
      congrArg Subtype.val (e.apply_symm_apply ⟨stationaryRampHomotopy, stationaryRampHomotopy_v0⟩)
    rw [hEq]
    change (1 - (0 : ℝ)) * ((intervalChart (realizedVertex v1) : I) : ℝ) = 1
    rw [intervalChart_v1]
    norm_num
  · have hEq : singularHomotopyEquiv _ _ H.val = stationaryRampHomotopy :=
      congrArg Subtype.val (e.apply_symm_apply ⟨stationaryRampHomotopy, stationaryRampHomotopy_v0⟩)
    rw [hEq]
    change (1 - (1 : ℝ)) * ((intervalChart (realizedVertex v1) : I) : ℝ) = 0
    norm_num

private def movingBasepointHomotopy :
    (singularAdjoint constZeroSimplicial).Homotopy (singularAdjoint constZeroSimplicial) where
  toFun z := (z.1 : ℝ) * (1 - (z.1 : ℝ))
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  map_zero_left _ := by
    rw [constZeroSimplicial_adjoint]
    change (0 : ℝ) * (1 - 0) = 0
    ring
  map_one_left _ := by
    rw [constZeroSimplicial_adjoint]
    change (1 : ℝ) * (1 - 1) = 0
    ring

/-- Moving vertex track with coincident endpoints: a free homotopy between identical maps
sending `v0` to `y0` whose vertex track moves at `t = 1 / 2` fails both forms of the
simplicial constant-track equation. -/
example :
    ∃ H : SSet.Homotopy constZeroSimplicial constZeroSimplicial,
      constZeroSimplicial.app (op ⦋0⦌) v0 = y0 ∧
      lift (SSet.const v0) (𝟙 (Δ[1] : SSet.{0})) ≫ H.h ≠ SSet.const y0 ∧
      ((SSet.const v0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ H.h ≠
        SSet.const y0 := by
  let H := (singularHomotopyEquiv constZeroSimplicial constZeroSimplicial).symm
    movingBasepointHomotopy
  have hnot : lift (SSet.const v0) (𝟙 (Δ[1] : SSet.{0})) ≫ H.h ≠ SSet.const y0 := by
    intro h
    have hall := (singularHomotopyEquiv_symm_stationary_iff v0 y0 movingBasepointHomotopy).mp h
    let half : I := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    have hhalf := hall half
    rw [y0_val] at hhalf
    change (1 / 2 : ℝ) * (1 - 1 / 2) = 0 at hhalf
    norm_num at hhalf
  exact ⟨H, constZeroSimplicial_v0, hnot, fun h =>
    hnot ((cylinder_vertexTrack_const_iff_whiskerRight H.h v0 y0).mpr h)⟩

/-! ### 3. Concrete nonconstant `∂Δ[3]` / Euclidean `S²` consumer -/

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : R3) 1

private abbrev r3CG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of R3, isWeakHausdorff_of_t2 R3⟩

private def s2Pole : S2 := boundaryLastVertexSpherePoint.{0} 2

private def s2Antipode : S2 :=
  ⟨-s2Pole.val, by
    have h := s2Pole.prop
    simp only [Metric.mem_sphere, dist_zero_right] at h ⊢
    rw [norm_neg, h]⟩

private theorem s2Pole_val_ne_zero : s2Pole.val ≠ 0 := by
  intro h
  have hn : ‖s2Pole.val‖ = 1 := by
    have hp := s2Pole.prop
    simp only [Metric.mem_sphere, dist_zero_right] at hp
    exact hp
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

private def s2BaseVertex : (cgSingular.obj r3CG) _⦋0⦌ :=
  (TopologicalCategory.singularVertexEquiv r3CG).symm s2Pole.val

private theorem s2BaseVertex_val :
    TopologicalCategory.singularVertexEquiv r3CG s2BaseVertex = s2Pole.val :=
  Equiv.apply_symm_apply _ _

/-- The actual sphere inclusion `S² ↪ ℝ³`. -/
private def s2Inclusion : C(S2, cgForgetToTop.obj r3CG) :=
  ⟨fun x => x.val, continuous_subtype_val⟩

/-- A second nonconstant map `S² → ℝ³`: the half-scaled sphere tangent at `s2Pole`. -/
private def s2HalfSphere : C(S2, cgForgetToTop.obj r3CG) :=
  ⟨fun x => ((1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • s2Pole.val : R3), by
    change Continuous (fun x : S2 => (1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • s2Pole.val)
    fun_prop⟩

private def s2InclusionSimplicial : (∂Δ[3] : SSet.{0}) ⟶ cgSingular.obj r3CG :=
  (singularSphereMapEquiv 2 r3CG).symm s2Inclusion

private def s2HalfSphereSimplicial : (∂Δ[3] : SSet.{0}) ⟶ cgSingular.obj r3CG :=
  (singularSphereMapEquiv 2 r3CG).symm s2HalfSphere

private theorem s2InclusionSimplicial_base :
    s2InclusionSimplicial.app (op ⦋0⦌) (boundaryLastVertex 2) = s2BaseVertex := by
  apply (TopologicalCategory.singularVertexEquiv r3CG).injective
  rw [← singularSphereMapEquiv_boundaryLastVertex 2 s2InclusionSimplicial,
    s2InclusionSimplicial, Equiv.apply_symm_apply, s2BaseVertex_val]
  rfl

private theorem s2HalfSphereSimplicial_base :
    s2HalfSphereSimplicial.app (op ⦋0⦌) (boundaryLastVertex 2) = s2BaseVertex := by
  apply (TopologicalCategory.singularVertexEquiv r3CG).injective
  rw [← singularSphereMapEquiv_boundaryLastVertex 2 s2HalfSphereSimplicial,
    s2HalfSphereSimplicial, Equiv.apply_symm_apply, s2BaseVertex_val]
  change (1 / 2 : ℝ) • s2Pole.val + (1 / 2 : ℝ) • s2Pole.val = s2Pole.val
  rw [← add_smul]
  norm_num

private theorem s2InclusionSimplicial_ne_s2HalfSphereSimplicial :
    s2InclusionSimplicial ≠ s2HalfSphereSimplicial := by
  intro h
  have he := congrArg (fun f => singularSphereMapEquiv 2 r3CG f s2Antipode) h
  rw [s2InclusionSimplicial, s2HalfSphereSimplicial, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at he
  change -s2Pole.val = (1 / 2 : ℝ) • (-s2Pole.val) + (1 / 2 : ℝ) • s2Pole.val at he
  rw [smul_neg, neg_add_cancel, neg_eq_zero] at he
  exact s2Pole_val_ne_zero he

private theorem s2InclusionSimplicial_ne_const :
    s2InclusionSimplicial ≠ SSet.const s2BaseVertex := by
  intro h
  have he := congrArg (fun f => singularSphereMapEquiv 2 r3CG f s2Antipode) h
  rw [s2InclusionSimplicial, Equiv.apply_symm_apply, singularSphereMapEquiv_eq_singularAdjoint,
    singularAdjoint_const, s2BaseVertex_val] at he
  change -s2Pole.val = s2Pole.val at he
  have h2 : (2 : ℝ) • s2Pole.val = 0 := by
    rw [two_smul]
    nth_rw 1 [← he]
    exact neg_add_cancel s2Pole.val
  exact s2Pole_val_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

private def s2ShrinkHomotopy :
    (singularSphereMapEquiv 2 r3CG s2InclusionSimplicial).Homotopy
      (singularSphereMapEquiv 2 r3CG s2HalfSphereSimplicial) where
  toFun z := (1 - (z.1 : ℝ) / (2 : ℝ)) • z.2.val + ((z.1 : ℝ) / (2 : ℝ)) • s2Pole.val
  continuous_toFun := by
    change Continuous (fun z : I × S2 =>
      (1 - (z.1 : ℝ) / (2 : ℝ)) • z.2.val + ((z.1 : ℝ) / (2 : ℝ)) • s2Pole.val)
    fun_prop
  map_zero_left x := by
    rw [s2InclusionSimplicial, Equiv.apply_symm_apply]
    change (1 - (0 : ℝ) / (2 : ℝ)) • x.val + ((0 : ℝ) / (2 : ℝ)) • s2Pole.val = x.val
    simp
  map_one_left x := by
    rw [s2HalfSphereSimplicial, Equiv.apply_symm_apply]
    change (1 - (1 : ℝ) / (2 : ℝ)) • x.val + ((1 : ℝ) / (2 : ℝ)) • s2Pole.val =
      (1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • s2Pole.val
    norm_num

private theorem s2ShrinkHomotopy_stationary (t : I) :
    s2ShrinkHomotopy (t, boundaryLastVertexSpherePoint.{0} 2) =
      TopologicalCategory.singularVertexEquiv r3CG s2BaseVertex := by
  rw [s2BaseVertex_val]
  change (1 - (t : ℝ) / (2 : ℝ)) • s2Pole.val + ((t : ℝ) / (2 : ℝ)) • s2Pole.val = s2Pole.val
  rw [← add_smul]
  simp

/-- Concrete `∂Δ[3]` / Euclidean `S²` consumer on two distinct nonconstant sphere maps:
their classes in `π₂(cgSingular.obj ℝ³, s2BaseVertex)` agree via an actual continuous
homotopy stationary at the literal pole `boundaryLastVertexSpherePoint 2`. -/
example :
    let : (cgSingular.obj r3CG).KanComplex := cgSingular_kanComplex r3CG
    s2InclusionSimplicial ≠ s2HalfSphereSimplicial ∧
      s2InclusionSimplicial ≠ SSet.const s2BaseVertex ∧
      SimplicialHomotopyGroup.sphereClass s2InclusionSimplicial s2InclusionSimplicial_base =
        SimplicialHomotopyGroup.sphereClass s2HalfSphereSimplicial s2HalfSphereSimplicial_base := by
  let : (cgSingular.obj r3CG).KanComplex := cgSingular_kanComplex r3CG
  exact ⟨s2InclusionSimplicial_ne_s2HalfSphereSimplicial, s2InclusionSimplicial_ne_const,
    sphereClass_eq_of_euclideanS2Homotopy s2InclusionSimplicial_base s2HalfSphereSimplicial_base
      s2ShrinkHomotopy s2ShrinkHomotopy_stationary⟩

/-! ### 4. Discriminating separation consumer (`∂Δ[1] → cgSingular.obj Bool`) -/

private abbrev boolCG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of Bool, isWeakHausdorff_of_t2 Bool⟩

private abbrev R1 := EuclideanSpace ℝ (Fin 1)
private abbrev S0 : Type := Metric.sphere (0 : R1) 1

private def s0Pole : S0 := boundaryLastVertexSpherePoint.{0} 0

private def s0Antipode : S0 :=
  ⟨-s0Pole.val, by
    have h := s0Pole.prop
    simp only [Metric.mem_sphere, dist_zero_right] at h ⊢
    rw [norm_neg, h]⟩

private theorem s0_coord_sq (x : S0) : (x.val 0) ^ 2 = 1 := by
  have hn : ‖x.val‖ = 1 := by
    have hp := x.prop
    simp only [Metric.mem_sphere, dist_zero_right] at hp
    exact hp
  have hsq := congrArg (fun r : ℝ => r ^ 2) hn
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa using hsq

private def boolFalseVertex : (cgSingular.obj boolCG) _⦋0⦌ :=
  (TopologicalCategory.singularVertexEquiv boolCG).symm false

private theorem boolFalseVertex_val :
    TopologicalCategory.singularVertexEquiv boolCG boolFalseVertex = false :=
  Equiv.apply_symm_apply _ _

private def s0ConstFalse : C(S0, cgForgetToTop.obj boolCG) :=
  ContinuousMap.const S0 false

private def s0Flip : C(S0, cgForgetToTop.obj boolCG) := by
  let p : S0 → Prop := fun x => x.val 0 * s0Pole.val 0 < 0
  have hcont : Continuous (fun x : S0 => x.val 0 * s0Pole.val 0) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).mul continuous_const
  have hopen_pos : IsOpen (Set.ofPred fun x : S0 => 0 < x.val 0 * s0Pole.val 0) :=
    isOpen_lt continuous_const hcont
  have hopen_neg : IsOpen (Set.ofPred fun x : S0 => x.val 0 * s0Pole.val 0 < 0) :=
    isOpen_lt hcont continuous_const
  have hne (x : S0) : x.val 0 * s0Pole.val 0 ≠ 0 := by
    intro h
    have hsq : (x.val 0 * s0Pole.val 0) ^ 2 = 1 := by
      rw [mul_pow, s0_coord_sq x, s0_coord_sq s0Pole, one_mul]
    rw [h, zero_pow two_ne_zero] at hsq
    exact zero_ne_one hsq
  have hflip : Continuous (fun x : S0 => decide (p x)) := by
    refine continuous_discrete_rng.2 (fun b => ?_)
    cases b
    · have hpre : (fun x : S0 => decide (p x)) ⁻¹' {false} =
          Set.ofPred (fun x : S0 => 0 < x.val 0 * s0Pole.val 0) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
          Set.mem_ofPred_eq, p, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h (hne x).symm, fun h => le_of_lt h⟩
      rw [hpre]
      exact hopen_pos
    · have hpre : (fun x : S0 => decide (p x)) ⁻¹' {true} =
          Set.ofPred (fun x : S0 => x.val 0 * s0Pole.val 0 < 0) := by
        ext x
        simp [p]
      rw [hpre]
      exact hopen_neg
  exact ⟨fun x => decide (p x), hflip⟩

private def s0ConstSimplicial : (∂Δ[1] : SSet.{0}) ⟶ cgSingular.obj boolCG :=
  (singularSphereMapEquiv 0 boolCG).symm s0ConstFalse

private def s0FlipSimplicial : (∂Δ[1] : SSet.{0}) ⟶ cgSingular.obj boolCG :=
  (singularSphereMapEquiv 0 boolCG).symm s0Flip

private theorem s0ConstSimplicial_base :
    s0ConstSimplicial.app (op ⦋0⦌) (boundaryLastVertex 0) = boolFalseVertex := by
  apply (TopologicalCategory.singularVertexEquiv boolCG).injective
  rw [← singularSphereMapEquiv_boundaryLastVertex 0 s0ConstSimplicial,
    s0ConstSimplicial, Equiv.apply_symm_apply, boolFalseVertex_val]
  rfl

private theorem s0FlipSimplicial_base :
    s0FlipSimplicial.app (op ⦋0⦌) (boundaryLastVertex 0) = boolFalseVertex := by
  apply (TopologicalCategory.singularVertexEquiv boolCG).injective
  rw [← singularSphereMapEquiv_boundaryLastVertex 0 s0FlipSimplicial,
    s0FlipSimplicial, Equiv.apply_symm_apply, boolFalseVertex_val]
  change decide (s0Pole.val 0 * s0Pole.val 0 < 0) = false
  have hpos : 0 < s0Pole.val 0 * s0Pole.val 0 := by
    rw [← sq, s0_coord_sq s0Pole]
    norm_num
  exact decide_eq_false (not_lt_of_gt hpos)

/-- Discriminating separation consumer: two pointed maps `∂Δ[1] → cgSingular.obj Bool`
agreeing at `boundaryLastVertex 0` have distinct `sphereClass` in `π₀`, proved via the
forward direction of `sphereClass_eq_iff_exists_euclideanSphereHomotopy`. -/
example :
    let : (cgSingular.obj boolCG).KanComplex := cgSingular_kanComplex boolCG
    SimplicialHomotopyGroup.sphereClass s0ConstSimplicial s0ConstSimplicial_base ≠
      SimplicialHomotopyGroup.sphereClass s0FlipSimplicial s0FlipSimplicial_base := by
  intro hKan hEq
  have : (cgSingular.obj boolCG).KanComplex := hKan
  obtain ⟨F, _⟩ := (sphereClass_eq_iff_exists_euclideanSphereHomotopy
    s0ConstSimplicial_base s0FlipSimplicial_base).mp hEq
  let path : C(I, Bool) :=
    F.toContinuousMap.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I s0Antipode))
  have hconst : path 0 = path 1 :=
    isPreconnected_univ.constant (y := 1) path.continuous.continuousOn
      (Set.mem_univ 0) (Set.mem_univ 1)
  have h0 : path 0 = false := by
    refine (F.map_zero_left s0Antipode).trans ?_
    rw [s0ConstSimplicial, Equiv.apply_symm_apply]
    rfl
  have h1 : path 1 = true := by
    refine (F.map_one_left s0Antipode).trans ?_
    rw [s0FlipSimplicial, Equiv.apply_symm_apply]
    change decide ((-s0Pole.val) 0 * s0Pole.val 0 < 0) = true
    have hneg : (-s0Pole.val) 0 * s0Pole.val 0 < 0 := by
      have hsq := s0_coord_sq s0Pole
      change (-s0Pole.val 0) * s0Pole.val 0 < 0
      nlinarith
    exact decide_eq_true hneg
  rw [h0, h1] at hconst
  exact Bool.false_ne_true hconst

end
end SingularPointedHomotopyComparisonExamples
