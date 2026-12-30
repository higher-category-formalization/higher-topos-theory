module

import HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Witnesses for the pointed-set singular homotopy group receiver

1. On `AddCircle (1 : ℝ)` as a CGWH space, `singularHomotopyGroupEquiv 0` identifies
   `SimplicialHomotopyGroup (cgSingular.obj addCircleCG) 1 y₀` with `π_ 1 (AddCircle 1) 0 ≃* ℤ`,
   giving a concrete non-identity simplicial class whose square pullback via
   `singularHomotopyGroupEquiv_powerPullback 0 2` is distinct from both `1` and the generator.
2. On `PUnit` as a CGWH space, `singularHomotopyGroupEquiv` shows every positive simplicial
   homotopy group of `cgSingular.obj punitCG` is trivial, and `singularHomotopyGroupEquiv_natural`
   shows the unique map `addCircleCG ⟶ punitCG` kills the nontrivial class on `addCircleCG`.
3. On `EuclideanSphere 2` with two distinct poles `o₁ ≠ o₂`, `SpherePower.poleTransferHomeo`
   is a non-identity homeomorphism sending `o₁` to `o₂` and strictly conjugating
   `SpherePower.powerMap o₁ 3` to `SpherePower.powerMap o₂ 3`.
-/

open CategoryTheory Opposite Simplicial SSet HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Topology

namespace HigherToposTheoryExamples.SingularHomotopyGroupComparison

noncomputable section

private abbrev addCircleCG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (AddCircle (1 : ℝ)), isWeakHausdorff_of_t2 (AddCircle (1 : ℝ))⟩

private abbrev punitCG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of PUnit, isWeakHausdorff_of_t2 PUnit⟩

/-- Witness 1: `SimplicialHomotopyGroup (cgSingular.obj addCircleCG) 1 y₀` contains a
non-identity element whose `SpherePower.powerMap` square pullback (via
`singularHomotopyGroupEquiv_powerPullback`) is distinct from both `1` and the generator. -/
example :
    let : (cgSingular.obj addCircleCG).KanComplex := kanComplex_cgSingular addCircleCG
    let y₀ : (cgSingular.obj addCircleCG) _⦋0⦌ :=
      (TopologicalCategory.singularVertexEquiv addCircleCG).symm (0 : AddCircle (1 : ℝ))
    ∃ a b : SimplicialHomotopyGroup (cgSingular.obj addCircleCG) 1 y₀,
      a ≠ 1 ∧ b ≠ 1 ∧ b ≠ a := by
  let : (cgSingular.obj addCircleCG).KanComplex := kanComplex_cgSingular addCircleCG
  let y₀ : (cgSingular.obj addCircleCG) _⦋0⦌ :=
    (TopologicalCategory.singularVertexEquiv addCircleCG).symm (0 : AddCircle (1 : ℝ))
  have hy₀ : TopologicalCategory.singularVertexEquiv addCircleCG y₀ = (0 : AddCircle (1 : ℝ)) :=
    Equiv.apply_symm_apply _ _
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let eTop : π_ 1 (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := AddCircle (1 : ℝ)) (x := 0)).trans
      (AddCircle.windingNumberIso (p := 1) 0)
  let eCast : π_ 1 addCircleCG.obj (TopologicalCategory.singularVertexEquiv addCircleCG y₀) ≃*
      π_ 1 (AddCircle (1 : ℝ)) 0 :=
    hy₀ ▸ MulEquiv.refl _
  let e : SimplicialHomotopyGroup (cgSingular.obj addCircleCG) 1 y₀ ≃
      π_ 1 addCircleCG.obj (TopologicalCategory.singularVertexEquiv addCircleCG y₀) :=
    singularHomotopyGroupEquiv 0 addCircleCG y₀
  let a : SimplicialHomotopyGroup (cgSingular.obj addCircleCG) 1 y₀ :=
    e.symm (eCast.symm (eTop.symm (Multiplicative.ofAdd (1 : ℤ))))
  obtain ⟨f, hf, hfa⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
  obtain ⟨hf2, hpow⟩ := singularHomotopyGroupEquiv_powerPullback 0 2 addCircleCG y₀ f hf
  let b := SimplicialHomotopyGroup.sphereClass _ hf2
  have ha_val : eTop (eCast (e a)) = Multiplicative.ofAdd (1 : ℤ) := by
    simp [a]
  have hb_val : eTop (eCast (e b)) = (Multiplicative.ofAdd (1 : ℤ)) ^ 2 := by
    change eTop (eCast (singularHomotopyGroupEquiv 0 addCircleCG y₀
      (SimplicialHomotopyGroup.sphereClass _ hf2))) = _
    rw [hpow, hfa, map_pow, map_pow]
    exact congrArg (· ^ 2) ha_val
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro ha1
    have h1 : eTop (eCast (e a)) = 1 := by
      rw [ha1, show e 1 = 1 from singularHomotopyGroupEquiv_one 0 addCircleCG y₀, map_one, map_one]
    exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1) (ha_val.symm.trans h1)
  · intro hb1
    have h1 : eTop (eCast (e b)) = 1 := by
      rw [hb1, show e 1 = 1 from singularHomotopyGroupEquiv_one 0 addCircleCG y₀, map_one, map_one]
    exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ 1) (hb_val.symm.trans h1)
  · intro hba
    have hEq := congrArg (fun x => eTop (eCast (e x))) hba
    rw [hb_val, ha_val] at hEq
    exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ Multiplicative.ofAdd (1 : ℤ)) hEq

/-- Witness 2: Every positive simplicial homotopy group of `cgSingular.obj punitCG` is trivial,
and by `singularHomotopyGroupEquiv_natural`, the unique map `addCircleCG ⟶ punitCG` kills every
class in `SimplicialHomotopyGroup (cgSingular.obj addCircleCG) (n + 1) y`. -/
example (n : ℕ) (y : (cgSingular.obj addCircleCG) _⦋0⦌)
    (a : SimplicialHomotopyGroup (cgSingular.obj addCircleCG) (n + 1) y) :
    let : (cgSingular.obj addCircleCG).KanComplex := kanComplex_cgSingular addCircleCG
    let : (cgSingular.obj punitCG).KanComplex := kanComplex_cgSingular punitCG
    let k : addCircleCG ⟶ punitCG := cgHom (ContinuousMap.const _ PUnit.unit)
    SimplicialHomotopyGroup.map (cgSingular.map k) ((cgSingular.map k).app (op ⦋0⦌) y) rfl a = 1 := by
  let : (cgSingular.obj addCircleCG).KanComplex := kanComplex_cgSingular addCircleCG
  let : (cgSingular.obj punitCG).KanComplex := kanComplex_cgSingular punitCG
  let k : addCircleCG ⟶ punitCG := cgHom (ContinuousMap.const _ PUnit.unit)
  let z := (cgSingular.map k).app (op ⦋0⦌) y
  apply (singularHomotopyGroupEquiv n punitCG z).injective
  rw [singularHomotopyGroupEquiv_one, singularHomotopyGroupEquiv_natural n k y z rfl a]
  obtain ⟨f, hf, hfeq⟩ :=
    SpherePower.exists_classAt (boundaryLastVertexSpherePoint.{0} (n + 1))
      (Eq.ndrec (motive := fun p : punitCG.obj => π_ (n + 1) punitCG.obj p)
        (homotopyGroupMap (cgForgetToTop.map k).hom
          (TopologicalCategory.singularVertexEquiv addCircleCG y) n
          (singularHomotopyGroupEquiv n addCircleCG y a))
        ((singularVertexEquiv_map k y).symm.trans rfl))
  rw [← hfeq, ← SpherePower.classAt_const (boundaryLastVertexSpherePoint.{0} (n + 1))
    (TopologicalCategory.singularVertexEquiv punitCG z)]
  have hconst : f = ContinuousMap.const (EuclideanSphere (n + 1))
      (TopologicalCategory.singularVertexEquiv punitCG z) :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  subst hconst
  rfl

/-- Witness 3: Strict pole transfer between two distinct poles `o₁ ≠ o₂` on `EuclideanSphere 2`
sends `o₁` to `o₂`, is not the identity map, and strictly conjugates `SpherePower.powerMap o₁ 3`
to `SpherePower.powerMap o₂ 3`. -/
example :
    ∃ (o₁ o₂ : EuclideanSphere 2),
      o₁ ≠ o₂ ∧
      SpherePower.poleTransferHomeo o₁ o₂ o₁ = o₂ ∧
      (SpherePower.poleTransferHomeo o₁ o₂ : C(EuclideanSphere 2, EuclideanSphere 2)) ≠
        ContinuousMap.id _ ∧
      (SpherePower.poleTransferHomeo o₁ o₂ : C(EuclideanSphere 2, EuclideanSphere 2)).comp
          (SpherePower.powerMap o₁ 3) =
        (SpherePower.powerMap o₂ 3).comp
          (SpherePower.poleTransferHomeo o₁ o₂ : C(EuclideanSphere 2, EuclideanSphere 2)) := by
  let o₁ : EuclideanSphere 2 := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let o₂ : EuclideanSphere 2 := ⟨EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hne : o₁ ≠ o₂ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSphere 2 => x.val 0) h
    simp [o₁, o₂] at h0
  refine ⟨o₁, o₂, hne, SpherePower.poleTransferHomeo_apply o₁ o₂, ?_,
    SpherePower.poleTransferHomeo_comp_powerMap o₁ o₂ 3⟩
  intro hid
  have h1 := congrArg (fun f : C(EuclideanSphere 2, EuclideanSphere 2) => f o₁) hid
  change SpherePower.poleTransferHomeo o₁ o₂ o₁ = o₁ at h1
  rw [SpherePower.poleTransferHomeo_apply] at h1
  exact hne h1.symm

end

end HigherToposTheoryExamples.SingularHomotopyGroupComparison
