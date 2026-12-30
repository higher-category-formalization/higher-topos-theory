module

import HigherToposTheory.Chapter5.KanClassifyingMap
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Concrete witnesses for `KanClassifyingMap`

These witnesses exercise `classifyingMap`, `classifyingMapOfGroupIso`, `classifyingMapEnd`,
`classifyingMapAut`, `bgPi1Equiv`, and `simplicialCover` on concrete non-simply-connected
pointed connected Kan complexes:

1. `BG (Multiplicative (ZMod 2))` (finite cyclic fundamental group of order 2), verifying a
   non-trivial loop and exact `π₁` recovery.
2. `BG (Equiv.Perm (Fin 3))` (non-abelian symmetric group `S₃`), verifying that non-commuting
   loops `γ₁ * γ₂ ≠ γ₂ * γ₁` are faithfully transported in the exact group order without any
   commutativity assumption.
3. `BG (Multiplicative ℤ)` (infinite cyclic fundamental group), verifying a non-torsion loop
   and direct compatibility with `SimplicialCoveringHomology.simplicialCover` and
   `coverChainComplex`.
-/

open CategoryTheory Opposite SSet Simplicial
open HigherToposTheory

namespace HigherToposTheory.Examples.KanClassifyingMap

noncomputable section

/-- Concrete witness 1: on `BG (Multiplicative (ZMod 2))`, the classifying map `classifyingMap`
identifies `π₁` at the basepoint and sends the non-trivial generator loop to a non-trivial loop
whose `bgPi1Equiv` image recovers the exact `π₁` class. -/
theorem witness_zmod2 :
    let G := Multiplicative (ZMod 2)
    let x₀ := bgBasepoint G
    let γ : SimplicialHomotopyGroup (BG G) 1 x₀ :=
      SimplicialHomotopyGroup.mk (bgLoop G (Multiplicative.ofAdd (1 : ZMod 2)))
    γ ≠ 1 ∧
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMap (BG G) x₀)
        (bgBasepoint _) (classifyingMap_basepoint (BG G) x₀) γ ≠ 1 ∧
      bgPi1Equiv (SimplicialHomotopyGroup (BG G) 1 x₀)
        (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMap (BG G) x₀)
          (bgBasepoint _) (classifyingMap_basepoint (BG G) x₀) γ) = γ ∧
      Function.Bijective
        (SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMap (BG G) x₀)
          (bgBasepoint _) (classifyingMap_basepoint (BG G) x₀)) := by
  dsimp only
  let G := Multiplicative (ZMod 2)
  let x₀ := bgBasepoint G
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  let γ : SimplicialHomotopyGroup (BG G) 1 x₀ := SimplicialHomotopyGroup.mk (bgLoop G g₁)
  have hγ_ne : γ ≠ 1 := by
    intro h
    have hval := congrArg (bgPi1Equiv G) h
    rw [bgPi1Equiv_mk_bgLoop, map_one, inv_eq_one] at hval
    have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hval
    exact one_ne_zero h1
  have hrec := bgPi1Equiv_mapMonoidHom_classifyingMap (BG G) x₀ γ
  have himg_ne :
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) (classifyingMap (BG G) x₀)
        (bgBasepoint _) (classifyingMap_basepoint (BG G) x₀) γ ≠ 1 := by
    intro h
    have h1 := congrArg (bgPi1Equiv (SimplicialHomotopyGroup (BG G) 1 x₀)) h
    rw [hrec, map_one] at h1
    exact hγ_ne h1
  exact ⟨hγ_ne, himg_ne, hrec, bijective_mapMonoidHom_classifyingMap (BG G) x₀⟩

/-- Concrete witness 2 (non-abelian `S₃`): on `BG (Equiv.Perm (Fin 3))`, two non-commuting
transposition loops `γ₁, γ₂` satisfy `γ₁ * γ₂ ≠ γ₂ * γ₁`, and `classifyingMapOfGroupIso`
(using `bgPi1Equiv`) constructs an actual map `BG S₃ ⟶ BG S₃` transporting both products
faithfully with exact `π₁` identification. -/
theorem witness_nonabelian_s3 :
    let G := Equiv.Perm (Fin 3)
    let x₀ := bgBasepoint G
    let α : BG G ⟶ BG G := classifyingMapOfGroupIso (BG G) x₀ (bgPi1Equiv G)
    let σ : G := Equiv.swap 0 1
    let τ : G := Equiv.swap 1 2
    let γ₁ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm σ
    let γ₂ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm τ
    γ₁ * γ₂ ≠ γ₂ * γ₁ ∧
      bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₁ * γ₂)) = σ * τ ∧
      bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₂ * γ₁)) = τ * σ ∧
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₁ * γ₂) ≠
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₂ * γ₁) := by
  dsimp only
  let G := Equiv.Perm (Fin 3)
  let x₀ := bgBasepoint G
  let α : BG G ⟶ BG G := classifyingMapOfGroupIso (BG G) x₀ (bgPi1Equiv G)
  let σ : G := Equiv.swap 0 1
  let τ : G := Equiv.swap 1 2
  let γ₁ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm σ
  let γ₂ : SimplicialHomotopyGroup (BG G) 1 x₀ := (bgPi1Equiv G).symm τ
  have hnc : σ * τ ≠ τ * σ := by
    intro h
    have h0 := congrArg (fun p : G ↦ p 0) h
    have hL : (σ * τ) 0 = (1 : Fin 3) := by decide
    have hR : (τ * σ) 0 = (2 : Fin 3) := by decide
    rw [hL, hR] at h0
    exact (by decide : (1 : Fin 3) ≠ 2) h0
  have h12 : bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
      (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₁ * γ₂)) = σ * τ := by
    rw [bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso, map_mul,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have h21 : bgPi1Equiv G (SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
      (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₂ * γ₁)) = τ * σ := by
    rw [bgPi1Equiv_mapMonoidHom_classifyingMapOfGroupIso, map_mul,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hγ_nc : γ₁ * γ₂ ≠ γ₂ * γ₁ := by
    intro h
    have hval := congrArg (bgPi1Equiv G) h
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hval
    exact hnc hval
  have himg_nc :
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₁ * γ₂) ≠
      SimplicialHomotopyGroup.mapMonoidHom (n := 0) α x₀
        (classifyingMapOfGroupIso_basepoint (BG G) x₀ (bgPi1Equiv G)) (γ₂ * γ₁) := by
    intro h
    have hval := congrArg (bgPi1Equiv G) h
    rw [h12, h21] at hval
    exact hnc hval
  exact ⟨hγ_nc, h12, h21, himg_nc⟩

/-- Concrete witness 3 (infinite cyclic group `ℤ` and covering homology compatibility):
on `BG (Multiplicative ℤ)`, `classifyingMap` distinguishes distinct powers of the generator loop,
`classifyingMapAut` and `classifyingMapEnd` induce bijections on `π₁`, and `simplicialCover` /
`coverChainComplex` apply directly to `classifyingMap`. -/
theorem witness_int_and_cover :
    let G := Multiplicative ℤ
    let x₀ := bgBasepoint G
    let γ : SimplicialHomotopyGroup (BG G) 1 x₀ :=
      (bgPi1Equiv G).symm (Multiplicative.ofAdd (1 : ℤ))
    let α := classifyingMap (BG G) x₀
    let _cov : SSet.{0} := simplicialCover α
    let _C := coverChainComplex α
    γ ≠ 1 ∧
      classifyingMapPi1Equiv (BG G) x₀ (γ ^ 2) ≠ classifyingMapPi1Equiv (BG G) x₀ γ ∧
      Function.Bijective (SimplicialHomotopyGroup.mapMonoidHom (n := 0)
        (classifyingMapEnd (BG G) x₀) (bgBasepoint _) (classifyingMapEnd_basepoint (BG G) x₀)) ∧
      Function.Bijective (SimplicialHomotopyGroup.mapMonoidHom (n := 0)
        (classifyingMapAut (BG G) x₀) (bgBasepoint _) (classifyingMapAut_basepoint (BG G) x₀)) := by
  dsimp only
  let G := Multiplicative ℤ
  let x₀ := bgBasepoint G
  let γ : SimplicialHomotopyGroup (BG G) 1 x₀ :=
    (bgPi1Equiv G).symm (Multiplicative.ofAdd (1 : ℤ))
  have hγ_ne : γ ≠ 1 := by
    intro h
    have hval := congrArg (bgPi1Equiv G) h
    rw [MulEquiv.apply_symm_apply, map_one (bgPi1Equiv G)] at hval
    have h1 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hval
    omega
  have hpow_ne :
      classifyingMapPi1Equiv (BG G) x₀ (γ ^ 2) ≠ classifyingMapPi1Equiv (BG G) x₀ γ := by
    intro h
    have heq : γ ^ 2 = γ := (classifyingMapPi1Equiv (BG G) x₀).injective h
    have h1 : γ = 1 := mul_right_cancel (by simpa [pow_two] using heq : γ * γ = 1 * γ)
    exact hγ_ne h1
  exact ⟨hγ_ne, hpow_ne,
    bijective_mapMonoidHom_classifyingMapEnd (BG G) x₀,
    bijective_mapMonoidHom_classifyingMapAut (BG G) x₀⟩

end

end HigherToposTheory.Examples.KanClassifyingMap
