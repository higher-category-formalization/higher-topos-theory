module

public import HigherToposTheory.Chapter5.C23ProjectiveObstruction
public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
public import HigherToposTheory.Chapter5.SimplicialMappingTelescope

import all HigherToposTheory.Chapter5.ReducedProjectiveClassGroup
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.SimplicialHomotopyAction
import all HigherToposTheory.Chapter5.SimplicialMappingTelescope
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import HigherToposTheory.Chapter4.GeometricUniverseLift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# A compact space that is not weakly equivalent to any finite simplicial set

This module proves the non-finiteness clause of
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017,
printed pp. 422–423: although every compact object of the ∞-category of spaces `𝒮` is a retract
in `h𝒮` of a finite simplicial set, one cannot in general take the retraction to be a weak
homotopy equivalence (equivalently, its geometric realization need not be homotopy equivalent to
any finite CW complex).

## Construction

1. `moore23`: a finite 2-dimensional 1-vertex simplicial Moore space for `C₂₃ = ZMod 23`, built
   by attaching 22 triangles `Δ[2]` to a bouquet of 22 loops `bouquet22` so that the generator loop
   `mooreLoop` satisfies `γ^23 = 1` in `π₁` of any Kan complex receiving a map from `moore23`,
   equipped with its classifying map `mooreAlpha : moore23 ⟶ BG C23`.
2. `wallDominator`: the finite 2-dimensional wedge `moore23 ∨ S² ∨ S²` with classifying map
   `wallDominatorAlpha : wallDominator ⟶ BG C23`.
3. Fibrant replacement `wallFact` factors `wallDominatorAlpha = wallEta ≫ wallAlphaZ` into an
   anodyne extension and a Kan fibration (`wallZ.KanComplex`), with a `π₁`-section
   `wallRho : C23 →* π₁(wallZ, wallZBase)`.
4. Using `moduleOfPi1Action wallRho` and the `2 × 2` idempotent matrix `c23Idempotent` over
   `ℤ[C₂₃]`, we construct a pointed homotopy idempotent `wallEndo : wallZ ⟶ wallZ` strictly over
   `wallAlphaZ`, with pointed homotopy `wallEndoHomotopy : wallEndo ≃ wallEndo ≫ wallEndo`
   strictly over `wallAlphaZ`.
5. `wallCounterexample : KanCat.{0}` is the raw mapping telescope `rawTelescope wallEndo`.
   * `isCompactObject_wallCounterexample`: `wallCounterexample` is a retract of `wallDominator`
     in `KanHomotopyCategory`, hence a compact object of `spaces`.
   * `not_exists_finite_weakEquivalence_wallCounterexample`: its equivariant covering chain
     complex `coverChainComplex wallAlpha` is quasi-isomorphic to the bounded finitely generated
     projective complex `wallObstructionComplex` whose Wall Euler characteristic in `K̃₀(ℤ[C₂₃])`
     equals `[c23ProjectiveModule] ≠ 0`, so `wallCounterexample` receives no geometric weak
     equivalence from any finite simplicial set.
   * `not_exists_finiteCW_homotopyEquiv_wallCounterexample`: equivalently, `|wallCounterexample|`
     is not homotopy equivalent to any finite CW complex.
   * `exists_isCompactObject_not_weakEquivalence_finite`: universe-polymorphic statement in every
     universe `u`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial
open HomotopicalAlgebra LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Simplicial helpers -/

section Helpers

/-- If a simplicial set `S` has a unique `0`-simplex, its geometric realization `|S|` is
path-connected. -/
theorem pathConnectedSpace_realization_of_subsingleton_zero {S : SSet.{u}}
    [Nonempty (S _⦋0⦌)] [Subsingleton (S _⦋0⦌)] :
    PathConnectedSpace |S| := by
  let s₀ : S _⦋0⦌ := Classical.arbitrary (S _⦋0⦌)
  have hjoin : ∀ y : |S|, Joined (toTopVertex s₀) y := by
    intro y
    have hcolim := isColimitOfPreserves (toTop ⋙ forget TopCat.{u}) (denseAtUliftYoneda S)
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hcolim y
    let m := j.left.len
    let f : (Δ[m] : SSet.{u}) ⟶ S := j.hom
    let v0 : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))
    have hpc : PathConnectedSpace |(Δ[m] : SSet.{u})| :=
      j.left.toTopHomeo.symm.pathConnectedSpace
    obtain ⟨γ⟩ := PathConnectedSpace.joined (toTopVertex v0) x
    have h0 : toTop.map f (toTopVertex v0) = toTopVertex s₀ := by
      rw [toTop_map_toTopVertex]
      exact congrArg toTopVertex (Subsingleton.elim _ _)
    exact ⟨(γ.map (toTop.map f).hom.continuous).cast h0.symm hx.symm⟩
  exact ⟨⟨toTopVertex s₀⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩

/-- Every `n`-simplex of `BG G` is determined by its consecutive `1`-simplices; in particular,
if a map `β : A ⟶ BG G` sends every `1`-simplex of `A` to the identity edge, then `β` is
constant at `bgVertex G`. -/
private lemma hom_BG_eq_const_of_edges {G : Type u} [Group G] {A : SSet.{u}}
    (β : A ⟶ BG G) (h1 : ∀ e : A _⦋1⦌, (β.app (op ⦋1⦌) e).hom = 1) :
    β = SSet.const (simSphere2.bgVertex G) := by
  ext d x
  let n := d.unop.len
  let c : ComposableArrows (SingleObj G) n := β.app d x
  let c0 : ComposableArrows (SingleObj G) n := (SSet.const (simSphere2.bgVertex G)).app d x
  apply Functor.hext
  · intro i; exact Subsingleton.elim _ _
  · intro i j hij
    have hij' : i ≤ j := leOfHom hij
    have hval : c.map' i.val j.val hij' = (1 : G) := by
      let θ : ⦋1⦌ ⟶ d.unop := SimplexCategory.Hom.mk
        ⟨fun k : Fin 2 ↦ if k = 0 then i else j, by
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · exact hij'
          · exact absurd hab (by decide)
          · exact le_rfl⟩
      have hnat := congrArg (fun φ : A.obj d ⟶ (BG G).obj (op ⦋1⦌) ↦ φ x) (β.naturality θ.op)
      have h1e := h1 (A.map θ.op x)
      have hmap : ((BG G).map θ.op c).hom = c.map' i.val j.val hij' := rfl
      rw [← hmap]
      have hbeta : (BG G).map θ.op c = β.app (op ⦋1⦌) (A.map θ.op x) := hnat.symm
      rw [hbeta]
      exact h1e
    have hval0 : c0.map' i.val j.val hij' = (1 : G) := by
      change ((SSet.const (simSphere2.bgVertex G)).app d x).map' i.val j.val hij' = 1
      rfl
    have heq : c.map hij = c0.map hij := hval.trans hval0.symm
    exact heq_of_eq heq

/-- Every `1`-simplex of `simSphere2` lies in the image of `simSphere2.pt : Δ[0] ⟶ simSphere2`. -/
private lemma simSphere2_obj1_eq_const (e : simSphere2.{u} _⦋1⦌) :
    ∃ y : (Δ[0] : SSet.{u}) _⦋1⦌, simSphere2.pt.app (op ⦋1⦌) y = e := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌)
  have hcolim := isColimitOfPreserves ev
    (colimit.isColimit (span (SSet.boundary.{u} 2).ι
      (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))))
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hcolim e
  rcases j with _ | (_ | _)
  · -- `WalkingSpan.zero`: `z : (∂Δ[2]) _⦋1⦌`
    refine ⟨(stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u})).app (op ⦋1⦌) z, ?_⟩
    have hw := congrArg (fun φ : (∂Δ[2] : SSet.{u}) _⦋1⦌ ⟶ simSphere2.{u} _⦋1⦌ ↦ φ z)
      (NatTrans.congr_app (colimit.w (span (SSet.boundary.{u} 2).ι
        (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))) WalkingSpan.Hom.snd) (op ⦋1⦌))
    exact hw.trans hz
  · -- `WalkingSpan.left`: `z : Δ[2] _⦋1⦌`, which ALWAYS lies in `∂Δ[2]`!
    have hmem : z ∈ (SSet.boundary.{u} 2).obj (op ⦋1⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      -- `Fin 2 → Fin 3` cannot be surjective (`2 < 3`).
      by_contra h
      push Not at h
      have hsurj : Function.Surjective (stdSimplex.asOrderHom z) := h
      have hle := Fintype.card_le_of_surjective _ hsurj
      simp at hle
    let zb : (∂Δ[2] : SSet.{u}) _⦋1⦌ := ⟨z, hmem⟩
    refine ⟨(stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u})).app (op ⦋1⦌) zb, ?_⟩
    have hw := congrArg (fun φ : (∂Δ[2] : SSet.{u}) _⦋1⦌ ⟶ simSphere2.{u} _⦋1⦌ ↦ φ zb)
      (NatTrans.congr_app (pushout.condition (f := (SSet.boundary.{u} 2).ι)
        (g := stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))) (op ⦋1⦌))
    exact hw.symm.trans hz
  · -- `WalkingSpan.right`: `z : Δ[0] _⦋1⦌`
    exact ⟨z, hz⟩

/-- Any map `β : simSphere2 ⊗ Δ[1] ⟶ BG G` whose restriction to `pt ▷ Δ[1]` is constant
equals `SSet.const (bgVertex G)`. -/
theorem simSphere2.prod_hom_BG_eq_const {G : Type u} [Group G]
    (β : simSphere2.{u} ⊗ Δ[1] ⟶ BG G)
    (hpt : (simSphere2.pt ▷ (Δ[1] : SSet.{u})) ≫ β = SSet.const (simSphere2.bgVertex G)) :
    β = SSet.const (simSphere2.bgVertex G) := by
  apply hom_BG_eq_const_of_edges
  rintro ⟨e, t⟩
  obtain ⟨y, rfl⟩ := simSphere2_obj1_eq_const e
  have h1 := congrArg (fun φ : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ ⟶ (BG G) _⦋1⦌ ↦ φ (y, t))
    (NatTrans.congr_app hpt (op ⦋1⦌))
  exact (congrArg ComposableArrows.hom h1).trans rfl

private lemma simplex_hom_to_zero_eq {n : ℕ} (f g : ⦋n⦌ ⟶ ⦋0⦌) : f = g := by
  ext k
  have h1 : (f.toOrderHom k).val < 1 := (f.toOrderHom k).isLt
  have h2 : (g.toOrderHom k).val < 1 := (g.toOrderHom k).isLt
  omega

/-- Relative homotopy between pointed `1`-simplices preserves `edgeLabel` in `BG G` for a
commutative group `G`. -/
lemma edgeLabel_eq_of_relativeHomotopy {G : Type u} [CommGroup G] {Z : SSet.{u}}
    {z : Z _⦋0⦌} (α : Z ⟶ BG G) {γ₁ γ₂ : Z.PtSimplex 1 z}
    (H : RelativeMorphism.Homotopy γ₁ γ₂) :
    edgeLabel α γ₁.map = edgeLabel α γ₂.map := by
  let Hα : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ BG G := H.h ≫ α
  have htri : ∀ σ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌,
      (Hα.app (op ⦋1⦌) (((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 1 σ)).hom =
        (Hα.app (op ⦋1⦌) (((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 2 σ)).hom *
        (Hα.app (op ⦋1⦌) (((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 0 σ)).hom := by
    intro σ
    let c : ComposableArrows (SingleObj G) 2 := Hα.app (op ⦋2⦌) σ
    have hd : ∀ i : Fin 3, Hα.app (op ⦋1⦌) (((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ i σ) = (BG G).δ i c :=
      fun i ↦ SSet.δ_naturality_apply Hα i σ
    rw [hd 1, hd 2, hd 0]
    have hc : c.map' 0 2 = c.map' 0 1 ≫ c.map' 1 2 := c.map'_comp 0 1 2
    exact hc.trans (mul_comm _ _)
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c0 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  let c1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
  let σL : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌ :=
    (stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
     stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
  let σU : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌ :=
    (stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
     stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)))
  have hrel0 : (Hα.app (op ⦋1⦌) (c0, id1)).hom = 1 := by
    have hmem : c0 ∈ (SSet.boundary.{u} 1).obj (op ⦋1⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨1, fun ⟨k, hk⟩ ↦ (by decide : (0 : Fin 2) ≠ 1) hk⟩
    have hr := congrArg (fun φ : ((∂Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ ⟶ Z _⦋1⦌ ↦ φ (⟨c0, hmem⟩, id1))
      (NatTrans.congr_app H.rel (op ⦋1⦌))
    have hconst_σ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      simplex_hom_to_zero_eq _ _
    have hconst_eq : ((fst (∂Δ[1] : SSet.{u}) Δ[1] ≫
        SSet.const (⟨z, SSet.Subcomplex.mem_ofSimplex_obj z⟩ : (SSet.Subcomplex.ofSimplex z) _⦋0⦌) ≫
        (SSet.Subcomplex.ofSimplex z).ι).app (op ⦋1⦌)) (⟨c0, hmem⟩, id1) = Z.σ 0 z := by
      change Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z = Z.map (SimplexCategory.σ (0 : Fin 1)).op z
      rw [hconst_σ]
    have hhr : H.h.app (op ⦋1⦌) (c0, id1) = Z.σ 0 z := hr.trans hconst_eq
    have hdeg : α.app (op ⦋1⦌) (Z.σ 0 z) =
        (BG G).map (SimplexCategory.σ (0 : Fin 1)).op (α.app (op ⦋0⦌) z) :=
      congrArg (fun φ : Z _⦋0⦌ ⟶ (BG G) _⦋1⦌ ↦ φ z)
        (α.naturality (SimplexCategory.σ (0 : Fin 1)).op)
    have hval : Hα.app (op ⦋1⦌) (c0, id1) =
        (BG G).map (SimplexCategory.σ (0 : Fin 1)).op (α.app (op ⦋0⦌) z) :=
      (congrArg (α.app (op ⦋1⦌)) hhr).trans hdeg
    exact (congrArg ComposableArrows.hom hval).trans ((α.app (op ⦋0⦌) z).map_id 0)
  have hrel1 : (Hα.app (op ⦋1⦌) (c1, id1)).hom = 1 := by
    have hmem : c1 ∈ (SSet.boundary.{u} 1).obj (op ⦋1⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨0, fun ⟨k, hk⟩ ↦ (by decide : (1 : Fin 2) ≠ 0) hk⟩
    have hr := congrArg (fun φ : ((∂Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ ⟶ Z _⦋1⦌ ↦ φ (⟨c1, hmem⟩, id1))
      (NatTrans.congr_app H.rel (op ⦋1⦌))
    have hconst_σ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      simplex_hom_to_zero_eq _ _
    have hconst_eq : ((fst (∂Δ[1] : SSet.{u}) Δ[1] ≫
        SSet.const (⟨z, SSet.Subcomplex.mem_ofSimplex_obj z⟩ : (SSet.Subcomplex.ofSimplex z) _⦋0⦌) ≫
        (SSet.Subcomplex.ofSimplex z).ι).app (op ⦋1⦌)) (⟨c1, hmem⟩, id1) = Z.σ 0 z := by
      change Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z = Z.map (SimplexCategory.σ (0 : Fin 1)).op z
      rw [hconst_σ]
    have hhr : H.h.app (op ⦋1⦌) (c1, id1) = Z.σ 0 z := hr.trans hconst_eq
    have hdeg : α.app (op ⦋1⦌) (Z.σ 0 z) =
        (BG G).map (SimplexCategory.σ (0 : Fin 1)).op (α.app (op ⦋0⦌) z) :=
      congrArg (fun φ : Z _⦋0⦌ ⟶ (BG G) _⦋1⦌ ↦ φ z)
        (α.naturality (SimplexCategory.σ (0 : Fin 1)).op)
    have hval : Hα.app (op ⦋1⦌) (c1, id1) =
        (BG G).map (SimplexCategory.σ (0 : Fin 1)).op (α.app (op ⦋0⦌) z) :=
      (congrArg (α.app (op ⦋1⦌)) hhr).trans hdeg
    exact (congrArg ComposableArrows.hom hval).trans ((α.app (op ⦋0⦌) z).map_id 0)
  have hL := htri σL
  have hU := htri σU
  have hL1 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 1 σL = (id1, id1) :=
    Prod.ext (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
      (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
  have hL2 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 2 σL = (id1, c0) :=
    Prod.ext (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
      (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
  have hL0 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 0 σL = (c1, id1) :=
    Prod.ext (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
      (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
  have hU1 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 1 σU = (id1, id1) :=
    Prod.ext (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
      (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
  have hU2 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 2 σU = (c0, id1) :=
    Prod.ext (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
      (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
  have hU0 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 0 σU = (id1, c1) :=
    Prod.ext (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
      (by apply stdSimplex.objEquiv.injective; ext k; fin_cases k <;> rfl)
  rw [hL1, hL2, hL0, hrel1, mul_one] at hL
  rw [hU1, hU2, hU0, hrel0, one_mul] at hU
  have heq : (Hα.app (op ⦋1⦌) (id1, c0)).hom = (Hα.app (op ⦋1⦌) (id1, c1)).hom :=
    hL.symm.trans hU
  have h0 : Hα.app (op ⦋1⦌) (id1, c0) = (γ₁.map ≫ α).app (op ⦋1⦌) id1 :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) _⦋1⦌ ⟶ (BG G) _⦋1⦌ ↦ φ id1)
      (NatTrans.congr_app (by rw [← Category.assoc, H.h₀] : SSet.ι₀ ≫ Hα = γ₁.map ≫ α) (op ⦋1⦌))
  have h1 : Hα.app (op ⦋1⦌) (id1, c1) = (γ₂.map ≫ α).app (op ⦋1⦌) id1 :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) _⦋1⦌ ⟶ (BG G) _⦋1⦌ ↦ φ id1)
      (NatTrans.congr_app (by rw [← Category.assoc, H.h₁] : SSet.ι₁ ≫ Hα = γ₂.map ≫ α) (op ⦋1⦌))
  change ((γ₁.map ≫ α).app (op ⦋1⦌) id1).hom = ((γ₂.map ≫ α).app (op ⦋1⦌) id1).hom
  rw [← h0, ← h1]
  exact heq

/-- `edgeLabel α` is well-defined on `SimplicialHomotopyGroup Z 1 z` and multiplicative. -/
lemma edgeLabel_eq_of_mk_eq {G : Type u} [CommGroup G] {Z : SSet.{u}} [Z.KanComplex]
    {z : Z _⦋0⦌} (α : Z ⟶ BG G) {γ₁ γ₂ : Z.PtSimplex 1 z}
    (h : SimplicialHomotopyGroup.mk γ₁ = SimplicialHomotopyGroup.mk γ₂) :
    edgeLabel α γ₁.map = edgeLabel α γ₂.map := by
  obtain ⟨H⟩ := nonempty_relativeHomotopy_of_mk_eq h
  exact edgeLabel_eq_of_relativeHomotopy α H

lemma edgeLabel_mul_of_mulStruct {G : Type u} [CommGroup G] {Z : SSet.{u}}
    {z : Z _⦋0⦌} (α : Z ⟶ BG G) {γ₁ γ₂ γ₁₂ : Z.PtSimplex 1 z}
    (hmul : PtSimplex.MulStruct γ₁ γ₂ γ₁₂ (Fin.last 0)) :
    edgeLabel α γ₁₂.map = edgeLabel α γ₁.map * edgeLabel α γ₂.map := by
  let c : ComposableArrows (SingleObj G) 2 := SSet.yonedaEquiv (hmul.map ≫ α)
  have hd : ∀ (i : Fin 3) (γ : Z.PtSimplex 1 z), stdSimplex.δ i ≫ hmul.map = γ.map →
      ((BG G).δ i c).hom = edgeLabel α γ.map := by
    intro i γ hγ
    have h1 : (BG G).δ i c = SSet.yonedaEquiv (stdSimplex.δ i ≫ hmul.map ≫ α) :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp (hmul.map ≫ α) i).symm
    rw [h1, ← Category.assoc, hγ]
    rfl
  have h0 := hd 0 γ₂ hmul.δ_castSucc_castSucc_map
  have h1 := hd 1 γ₁₂ hmul.δ_succ_castSucc_map
  have h2 := hd 2 γ₁ hmul.δ_succ_succ_map
  have hcomp : c.map' 0 2 = c.map' 0 1 ≫ c.map' 1 2 := c.map'_comp 0 1 2
  have hcomp' : ((BG G).δ 1 c).hom = ((BG G).δ 2 c).hom * ((BG G).δ 0 c).hom :=
    hcomp.trans (mul_comm _ _)
  rwa [h1, h2, h0] at hcomp'

/-- Relative homotopy extension along an anodyne extension `i : A ⟶ B` over a Kan fibration
`p : Z ⟶ S`, preserving a strict triangle over `S`. -/
lemma exists_homotopy_extend_anodyne_over {A B Z S : SSet.{u}}
    (i : A ⟶ B) (hi : SSet.anodyneExtensions i) (p : Z ⟶ S) [Fibration p]
    {f₀ f₁ : B ⟶ Z} (H₀ : SSet.Homotopy (i ≫ f₀) (i ≫ f₁))
    (hf : f₀ ≫ p = f₁ ≫ p)
    (hH₀p : H₀.h ≫ p = fst A Δ[1] ≫ i ≫ f₀ ≫ p) :
    ∃ H : SSet.Homotopy f₀ f₁,
      (i ▷ (Δ[1] : SSet.{u})) ≫ H.h = H₀.h ∧
      H.h ≫ p = fst B Δ[1] ≫ f₀ ≫ p := by
  let bdryI : (Δ[1] : SSet.{u}).Subcomplex := SSet.boundary.{u} 1
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i bdryI.ι
  have hpp : SSet.anodyneExtensions P.ι :=
    anodyneExtensions_pushoutProduct hi bdryI.ι
  let gB : B ⊗ (bdryI : SSet.{u}) ⟶ Z :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨b, t⟩ ↦
        if stdSimplex.asOrderHom t.1 0 = 0 then f₀.app d b else f₁.app d b
      naturality := fun d e θ ↦ by
        ext ⟨b, t⟩
        have hconst : ∀ k, stdSimplex.asOrderHom t.1 k = stdSimplex.asOrderHom t.1 0 := by
          intro k
          have ht : t.1 ∈ bdryI.obj d := t.2
          rw [SSet.mem_boundary_iff_notMem_range] at ht
          rcases ht with ⟨j, hj⟩
          fin_cases j
          · have h1 : ∀ a, stdSimplex.asOrderHom t.1 a = 1 := fun a ↦
              match ha : stdSimplex.asOrderHom t.1 a with
              | ⟨0, _⟩ => absurd ha (fun h ↦ hj ⟨a, h⟩)
              | ⟨1, _⟩ => rfl
            rw [h1 k, h1 0]
          · have h0 : ∀ a, stdSimplex.asOrderHom t.1 a = 0 := fun a ↦
              match ha : stdSimplex.asOrderHom t.1 a with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => absurd ha (fun h ↦ hj ⟨a, h⟩)
            rw [h0 k, h0 0]
        have hθ : stdSimplex.asOrderHom ((bdryI : SSet.{u}).map θ t).1 0 =
            stdSimplex.asOrderHom t.1 0 := hconst (θ.unop.toOrderHom 0)
        change (if stdSimplex.asOrderHom ((bdryI : SSet.{u}).map θ t).1 0 = 0 then
            f₀.app e (B.map θ b) else f₁.app e (B.map θ b)) =
          Z.map θ (if stdSimplex.asOrderHom t.1 0 = 0 then f₀.app d b else f₁.app d b)
        rw [hθ]
        split_ifs
        · exact congrArg (fun φ : B.obj d ⟶ Z.obj e ↦ φ b) (f₀.naturality θ)
        · exact congrArg (fun φ : B.obj d ⟶ Z.obj e ↦ φ b) (f₁.naturality θ) }
  have hcompat : (i ▷ (bdryI : SSet.{u})) ≫ gB = (A ◁ bdryI.ι) ≫ H₀.h := by
    symm
    ext d ⟨a, t⟩
    have ht : t.1 ∈ bdryI.obj d := t.2
    rw [SSet.mem_boundary_iff_notMem_range] at ht
    rcases ht with ⟨j, hj⟩
    fin_cases j
    · have h1 : ∀ k, stdSimplex.asOrderHom t.1 k = 1 := fun k ↦
        match hk : stdSimplex.asOrderHom t.1 k with
        | ⟨0, _⟩ => absurd hk (fun h ↦ hj ⟨k, h⟩)
        | ⟨1, _⟩ => rfl
      have ht1 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) := by
        apply stdSimplex.objEquiv.injective; ext k; exact congrArg Fin.val (h1 k)
      change H₀.h.app d (a, t.1) =
        if stdSimplex.asOrderHom t.1 0 = 0 then f₀.app d (i.app d a) else f₁.app d (i.app d a)
      rw [h1 0, ht1]
      simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
      exact congrArg (fun φ : A.obj d ⟶ Z.obj d ↦ φ a) (NatTrans.congr_app H₀.h₁ d)
    · have h0 : ∀ k, stdSimplex.asOrderHom t.1 k = 0 := fun k ↦
        match hk : stdSimplex.asOrderHom t.1 k with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => absurd hk (fun h ↦ hj ⟨k, h⟩)
      have ht0 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
        apply stdSimplex.objEquiv.injective; ext k; exact congrArg Fin.val (h0 k)
      change H₀.h.app d (a, t.1) =
        if stdSimplex.asOrderHom t.1 0 = 0 then f₀.app d (i.app d a) else f₁.app d (i.app d a)
      rw [h0 0, ht0]
      simp only [↓reduceIte]
      exact congrArg (fun φ : A.obj d ⟶ Z.obj d ↦ φ a) (NatTrans.congr_app H₀.h₀ d)
  let topMap : P.pt ⟶ Z := P.isPushout.desc gB H₀.h hcompat
  have hPinl : P.inl ≫ P.ι = B ◁ bdryI.ι := P.inl_ι
  have hPinr : P.inr ≫ P.ι = i ▷ (Δ[1] : SSet.{u}) := P.inr_ι
  have hsq : CommSq topMap P.ι p (fst B Δ[1] ≫ f₀ ≫ p) := by
    refine ⟨P.isPushout.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc, hPinl]
      ext d ⟨b, t⟩
      change p.app d (if stdSimplex.asOrderHom t.1 0 = 0 then f₀.app d b else f₁.app d b) =
        p.app d (f₀.app d b)
      split_ifs
      · rfl
      · exact (congrArg (fun φ : B.obj d ⟶ S.obj d ↦ φ b) (NatTrans.congr_app hf d)).symm
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc, hPinr, hH₀p,
        whiskerRight_fst_assoc]
  have hlift := (hpp p (HomotopicalAlgebra.mem_fibrations p)).sq_hasLift hsq
  let Hmap : B ⊗ Δ[1] ⟶ Z := hlift.exists_lift.some.l
  have hfacL : P.ι ≫ Hmap = topMap := hlift.exists_lift.some.fac_left
  have hfacR : Hmap ≫ p = fst B Δ[1] ≫ f₀ ≫ p := hlift.exists_lift.some.fac_right
  have hinr : (i ▷ (Δ[1] : SSet.{u})) ≫ Hmap = H₀.h := by
    calc (i ▷ (Δ[1] : SSet.{u})) ≫ Hmap
        = (P.inr ≫ P.ι) ≫ Hmap := by rw [hPinr]
      _ = P.inr ≫ topMap := by rw [Category.assoc, hfacL]
      _ = H₀.h := P.isPushout.inr_desc _ _ _
  have hinl : (B ◁ bdryI.ι) ≫ Hmap = gB := by
    calc (B ◁ bdryI.ι) ≫ Hmap
        = (P.inl ≫ P.ι) ≫ Hmap := by rw [hPinl]
      _ = P.inl ≫ topMap := by rw [Category.assoc, hfacL]
      _ = gB := P.isPushout.inl_desc _ _ _
  refine ⟨{
    h := Hmap
    h₀ := by
      ext d b
      let c0 : (bdryI : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0), by
          rw [SSet.mem_boundary_iff_notMem_range]
          exact ⟨1, fun ⟨k, hk⟩ ↦ (by decide : (0 : Fin 2) ≠ 1) hk⟩⟩
      exact congrArg (fun φ : (B ⊗ (bdryI : SSet.{u})).obj d ⟶ Z.obj d ↦ φ (b, c0))
        (NatTrans.congr_app hinl d)
    h₁ := by
      ext d b
      let c1 : (bdryI : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1), by
          rw [SSet.mem_boundary_iff_notMem_range]
          exact ⟨0, fun ⟨k, hk⟩ ↦ (by decide : (1 : Fin 2) ≠ 0) hk⟩⟩
      have h := congrArg (fun φ : (B ⊗ (bdryI : SSet.{u})).obj d ⟶ Z.obj d ↦ φ (b, c1))
        (NatTrans.congr_app hinl d)
      exact h
    rel := by ext d ⟨x, _⟩; exact x.2.elim }, hinr, hfacR⟩

/-- `HasDimensionLT d` is preserved by colimits in `SSet`. -/
lemma hasDimensionLT_of_isColimit {J : Type} [SmallCategory J] {F : J ⥤ SSet.{u}}
    {c : Cocone F} (hc : IsColimit c) (d : ℕ) [∀ j, (F.obj j).HasDimensionLT d] :
    c.pt.HasDimensionLT d := by
  rw [SSet.hasDimensionLT_iff]
  intro n hn
  ext x
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves ev hc) x
  have hy : y ∈ (F.obj j).degenerate n := by
    rw [(SSet.hasDimensionLT_iff (F.obj j) d).1 inferInstance n hn]; trivial
  exact SSet.degenerate_iff_of_isIso_or_map (c.ι.app j) hy
where
  SSet.degenerate_iff_of_isIso_or_map {A B : SSet.{u}} (f : A ⟶ B) {n : ℕ} {y : A _⦋n⦌}
      (hy : y ∈ A.degenerate n) : f.app (op ⦋n⦌) y ∈ B.degenerate n := by
    cases n with
    | zero => simp [SSet.degenerate_zero] at hy
    | succ n =>
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hy ⊢
      obtain ⟨i, τ, rfl⟩ := hy
      refine ⟨i, f.app (op ⦋n⦌) τ, ?_⟩
      exact (congrArg (fun φ : A _⦋n⦌ ⟶ B _⦋n + 1⦌ ↦ φ τ) (f.naturality (SimplexCategory.σ i).op)).symm

/-- `Subsingleton (c.pt _⦋0⦌)` when every `0`-simplex of `c.pt` comes from a single `0`-simplex
of a chosen leg. -/
private lemma subsingleton_zero_of_pushout_surj {A B C : SSet.{0}} (f : A ⟶ B) (g : A ⟶ C)
    (hf0 : Function.Surjective (f.app (op ⦋0⦌))) [Subsingleton (C _⦋0⦌)] :
    Subsingleton ((pushout f g) _⦋0⦌) := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  have hcolim := isColimitOfPreserves ev (colimit.isColimit (span f g))
  have hsurj : Function.Surjective ((pushout.inr f g).app (op ⦋0⦌)) := by
    intro x
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hcolim x
    rcases j with _ | (_ | _)
    · refine ⟨g.app (op ⦋0⦌) y, ?_⟩
      have hw := congrArg (fun φ : A _⦋0⦌ ⟶ (pushout f g) _⦋0⦌ ↦ φ y)
        (NatTrans.congr_app (colimit.w (span f g) WalkingSpan.Hom.snd) (op ⦋0⦌))
      exact hw.trans hy
    · obtain ⟨a, rfl⟩ := hf0 y
      refine ⟨g.app (op ⦋0⦌) a, ?_⟩
      have hw := congrArg (fun φ : A _⦋0⦌ ⟶ (pushout f g) _⦋0⦌ ↦ φ a)
        (NatTrans.congr_app (pushout.condition (f := f) (g := g)) (op ⦋0⦌))
      exact hw.symm.trans hy
    · exact ⟨y, hy⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨cx, rfl⟩ := hsurj x
  obtain ⟨cy, rfl⟩ := hsurj y
  exact congrArg _ (Subsingleton.elim cx cy)

/-- Coproduct map on a family of morphisms in `SSet.{0}`. -/
private def sigmaMap {J : Type} {F G : J → SSet.{0}} (f : ∀ j, F j ⟶ G j) :
    (∐ F) ⟶ (∐ G) :=
  Limits.Sigma.desc fun j ↦ f j ≫ Limits.Sigma.ι G j

@[reassoc (attr := simp)]
private lemma sigma_ι_comp_sigmaMap {J : Type} {F G : J → SSet.{0}} (f : ∀ j, F j ⟶ G j)
    (j : J) :
    Limits.Sigma.ι F j ≫ sigmaMap f = f j ≫ Limits.Sigma.ι G j :=
  Limits.Sigma.ι_comp_desc _ j

end Helpers

/-! ### Part 2: Finite 2-dimensional 1-vertex Moore space `moore23` for `C₂₃` -/

section Moore23

/-- Map `∂Δ[2] ⟶ S` built from three pointed `1`-simplices `l₂` (face `δ 2`, `0→1`),
`l₀` (face `δ 0`, `1→2`), and `l₁` (face `δ 1`, `0→2`). -/
private def simplexDrop1_21 {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{0}).obj d) :
    (Δ[1] : SSet.{0}).obj d :=
  stdSimplex.objEquiv.symm <| SimplexCategory.Hom.mk
    ⟨fun k ↦ if stdSimplex.asOrderHom s k = 0 then 0 else 1, by
      intro a b hab
      have h := (stdSimplex.asOrderHom s).monotone hab
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exfalso; exact ha (le_antisymm (hb ▸ h) (Fin.zero_le _))
      · exact le_rfl⟩

private def boundary2Desc {S : SSet.{0}} {s₀ : S _⦋0⦌}
    (l₂ l₀ l₁ : S.PtSimplex 1 s₀) : (∂Δ[2] : SSet.{0}) ⟶ S := by
  classical
  have hconst_pt : ∀ (l : S.PtSimplex 1 s₀) {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj d),
      (∀ k, stdSimplex.asOrderHom t k = 0) ∨ (∀ k, stdSimplex.asOrderHom t k = 1) →
      l.map.app d t = (SSet.const s₀ : (Δ[1] : SSet.{0}) ⟶ S).app d t := by
    intro l d t ht
    have hmem : t ∈ (SSet.boundary.{0} 1).obj d := by
      rw [SSet.mem_boundary_iff_notMem_range]
      rcases ht with h0 | h1
      · exact ⟨1, fun ⟨k, hk⟩ ↦ (by decide : (0 : Fin 2) ≠ 1) ((h0 k).symm.trans hk)⟩
      · exact ⟨0, fun ⟨k, hk⟩ ↦ (by decide : (1 : Fin 2) ≠ 0) ((h1 k).symm.trans hk)⟩
    exact congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨t, hmem⟩)
      (NatTrans.congr_app (simSphere2.ptSimplex_comm l) d)
  have hconst_val : ∀ {d : SimplexCategoryᵒᵖ} (t₁ t₂ : (Δ[1] : SSet.{0}).obj d),
      (SSet.const s₀ : (Δ[1] : SSet.{0}) ⟶ S).app d t₁ =
      (SSet.const s₀ : (Δ[1] : SSet.{0}) ⟶ S).app d t₂ := fun _ _ ↦ rfl
  refine
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        if h2 : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 1 then
          l₂.map.app d (simplexShrink21 x.1 h2)
        else if ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom x.1 k then
          l₀.map.app d (simplexShift21 x.1)
        else
          l₁.map.app d (simplexDrop1_21 x.1)
      naturality := fun d e θ ↦ by
        ext x
        have hx : x.1 ∈ (SSet.boundary.{0} 2).obj d := x.2
        rw [SSet.mem_boundary_iff_notMem_range] at hx
        have hcases : (∀ k, stdSimplex.asOrderHom x.1 k ≤ 1) ∨
            (∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom x.1 k) ∨
            (∀ k, stdSimplex.asOrderHom x.1 k ≠ 1) := by
          rcases hx with ⟨j, hj⟩
          fin_cases j
          · right; left; intro k
            have hne : stdSimplex.asOrderHom x.1 k ≠ 0 := fun h ↦ hj ⟨k, h⟩
            have hval := (stdSimplex.asOrderHom x.1 k).isLt
            have : (stdSimplex.asOrderHom x.1 k).val ≠ 0 := fun h ↦ hne (Fin.ext h)
            change 1 ≤ (stdSimplex.asOrderHom x.1 k).val; omega
          · right; right; intro k h; exact hj ⟨k, h⟩
          · left; intro k
            have hne : stdSimplex.asOrderHom x.1 k ≠ 2 := fun h ↦ hj ⟨k, h⟩
            have hval := (stdSimplex.asOrderHom x.1 k).isLt
            have : (stdSimplex.asOrderHom x.1 k).val ≠ 2 := fun h ↦ hne (Fin.ext h)
            change (stdSimplex.asOrderHom x.1 k).val ≤ 1; omega
        change (if h2 : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k ≤ 1 then
            l₂.map.app e (simplexShrink21 ((Δ[2] : SSet.{0}).map θ x.1) h2)
          else if ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k then
            l₀.map.app e (simplexShift21 ((Δ[2] : SSet.{0}).map θ x.1))
          else l₁.map.app e (simplexDrop1_21 ((Δ[2] : SSet.{0}).map θ x.1))) =
          S.map θ (if h2 : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 1 then
            l₂.map.app d (simplexShrink21 x.1 h2)
          else if ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom x.1 k then
            l₀.map.app d (simplexShift21 x.1)
          else l₁.map.app d (simplexDrop1_21 x.1))
        by_cases h2 : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 1
        · have h2θ : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k ≤ 1 :=
            fun k ↦ h2 (θ.unop.toOrderHom k)
          rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2θ)]
          exact congrArg (fun φ : (Δ[1] : SSet.{0}).obj d ⟶ S.obj e ↦ φ (simplexShrink21 x.1 h2))
            (l₂.map.naturality θ)
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
          by_cases h0 : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom x.1 k
          · have h0θ : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k :=
              fun k ↦ h0 (θ.unop.toOrderHom k)
            rw [ite_eq_left_iff.2 fun h' ↦ absurd h0 h']
            by_cases h2θ : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k ≤ 1
            · rw [dite_eq_left_of_eq_true (eq_true h2θ)]
              have hall1 : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k = 1 :=
                fun k ↦ le_antisymm (h2θ k) (h0θ k)
              have hnat := congrArg (fun φ : (Δ[1] : SSet.{0}).obj d ⟶ S.obj e ↦
                φ (simplexShift21 x.1)) (l₀.map.naturality θ)
              change l₀.map.app e ((Δ[1] : SSet.{0}).map θ (simplexShift21 x.1)) =
                S.map θ (l₀.map.app d (simplexShift21 x.1)) at hnat
              rw [← hnat]
              rw [hconst_pt l₂ _ (Or.inr fun k ↦ Fin.ext (by
                  change (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val = 1
                  exact congrArg Fin.val (hall1 k))),
                hconst_pt l₀ _ (Or.inl fun k ↦ Fin.ext (by
                  change (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val - 1 = 0
                  rw [hall1 k]; rfl))]
              exact hconst_val _ _
            · rw [dite_eq_right_of_eq_false (eq_false h2θ),
                ite_eq_left_iff.2 fun h' ↦ absurd h0θ h']
              exact congrArg (fun φ : (Δ[1] : SSet.{0}).obj d ⟶ S.obj e ↦ φ (simplexShift21 x.1))
                (l₀.map.naturality θ)
          · have h1 : ∀ k, stdSimplex.asOrderHom x.1 k ≠ 1 :=
              (hcases.resolve_left h2).resolve_left h0
            have h1θ : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k ≠ 1 :=
              fun k ↦ h1 (θ.unop.toOrderHom k)
            rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h0]
            have hnat := congrArg (fun φ : (Δ[1] : SSet.{0}).obj d ⟶ S.obj e ↦
              φ (simplexDrop1_21 x.1)) (l₁.map.naturality θ)
            change l₁.map.app e ((Δ[1] : SSet.{0}).map θ (simplexDrop1_21 x.1)) =
              S.map θ (l₁.map.app d (simplexDrop1_21 x.1)) at hnat
            rw [← hnat]
            by_cases h2θ : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k ≤ 1
            · rw [dite_eq_left_of_eq_true (eq_true h2θ)]
              have hall0 : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k = 0 := by
                intro k
                have hle : (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val ≤ 1 := h2θ k
                have hne : (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val ≠ 1 :=
                  fun h ↦ h1θ k (Fin.ext h)
                have hzero : (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val = 0 := by omega
                exact Fin.ext hzero
              rw [hconst_pt l₂ _ (Or.inl fun k ↦ Fin.ext (by
                  change (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val = 0
                  exact congrArg Fin.val (hall0 k))),
                hconst_pt l₁ _ (Or.inl fun k ↦ by
                  change (if stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k = 0 then 0 else 1) = 0
                  rw [hall0 k]; rfl)]
              exact hconst_val _ _
            · rw [dite_eq_right_of_eq_false (eq_false h2θ)]
              by_cases h0θ : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k
              · rw [ite_eq_left_iff.2 fun h' ↦ absurd h0θ h']
                have hall2 : ∀ k, stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k = 2 := by
                  intro k
                  have hge : 1 ≤ (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val := h0θ k
                  have hlt := (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).isLt
                  have hne : (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val ≠ 1 :=
                    fun h ↦ h1θ k (Fin.ext h)
                  have htwo : (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val = 2 := by omega
                  exact Fin.ext htwo
                rw [hconst_pt l₀ _ (Or.inr fun k ↦ Fin.ext (by
                    change (stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k).val - 1 = 1
                    rw [hall2 k]; rfl)),
                  hconst_pt l₁ _ (Or.inr fun k ↦ by
                    change (if stdSimplex.asOrderHom ((Δ[2] : SSet.{0}).map θ x.1) k = 0 then 0 else 1) = 1
                    rw [hall2 k]; rfl)]
                exact hconst_val _ _
              · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h0θ]
                rfl }

private lemma boundaryFace_2_boundary2Desc {S : SSet.{0}} {s₀ : S _⦋0⦌}
    (l₂ l₀ l₁ : S.PtSimplex 1 s₀) :
    simSphere2.boundaryFace 1 2 ≫ boundary2Desc l₂ l₀ l₁ = l₂.map := by
  ext d t
  have h2 : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (2 : Fin 3)).app d t) k ≤ 1 := by
    intro k
    have hne : (2 : Fin 3).succAbove (stdSimplex.asOrderHom t k) ≠ 2 := Fin.succAbove_ne 2 _
    have hlt := ((2 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).isLt
    change ((2 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val ≤ 1
    have : ((2 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val ≠ 2 := fun h ↦ hne (Fin.ext h)
    omega
  change (if h : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (2 : Fin 3)).app d t) k ≤ 1 then
      l₂.map.app d (simplexShrink21 ((stdSimplex.{0}.δ (2 : Fin 3)).app d t) h)
    else _) = l₂.map.app d t
  rw [dite_eq_left_of_eq_true (eq_true h2)]
  congr 1
  apply stdSimplex.objEquiv.injective; ext k
  change ((2 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val = (stdSimplex.asOrderHom t k).val
  rw [Fin.succAbove_of_castSucc_lt _ _ (by
    rw [Fin.lt_def]; have := (stdSimplex.asOrderHom t k).isLt; simp; omega)]
  rfl

private lemma boundaryFace_0_boundary2Desc {S : SSet.{0}} {s₀ : S _⦋0⦌}
    (l₂ l₀ l₁ : S.PtSimplex 1 s₀) :
    simSphere2.boundaryFace 1 0 ≫ boundary2Desc l₂ l₀ l₁ = l₀.map := by
  ext d t
  have h0 : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) k := by
    intro k
    change 1 ≤ ((0 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val
    rw [Fin.succAbove_zero]; simp
  change (if h2 : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) k ≤ 1 then
      l₂.map.app d (simplexShrink21 ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) h2)
    else if ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) k then
      l₀.map.app d (simplexShift21 ((stdSimplex.{0}.δ (0 : Fin 3)).app d t))
    else _) = l₀.map.app d t
  have hshift : simplexShift21 ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) = t := by
    apply stdSimplex.objEquiv.injective; ext k
    change ((0 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val - 1 = (stdSimplex.asOrderHom t k).val
    rw [Fin.succAbove_zero]; simp
  by_cases h2 : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) k ≤ 1
  · rw [dite_eq_left_of_eq_true (eq_true h2)]
    have hall0 : ∀ k, stdSimplex.asOrderHom t k = 0 := by
      intro k
      have hk : (stdSimplex.asOrderHom t k).val + 1 ≤ 1 := by
        have h := h2 k
        change ((0 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val ≤ 1 at h
        rw [Fin.succAbove_zero] at h
        exact h
      exact Fin.ext (by omega : (stdSimplex.asOrderHom t k).val = 0)
    have hmem : t ∈ (SSet.boundary.{0} 1).obj d := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨1, fun ⟨k, hk⟩ ↦ (by decide : (0 : Fin 2) ≠ 1) ((hall0 k).symm.trans hk)⟩
    have hmem2 : simplexShrink21 ((stdSimplex.{0}.δ (0 : Fin 3)).app d t) h2 ∈
        (SSet.boundary.{0} 1).obj d := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨0, fun ⟨k, hk⟩ ↦ by
        have hk' : ((0 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val = 0 :=
          congrArg Fin.val hk
        rw [Fin.succAbove_zero] at hk'; simp at hk'⟩
    have hA := congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨_, hmem2⟩)
      (NatTrans.congr_app (simSphere2.ptSimplex_comm l₂) d)
    have hB := congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨t, hmem⟩)
      (NatTrans.congr_app (simSphere2.ptSimplex_comm l₀) d)
    exact hA.trans hB.symm
  · rw [dite_eq_right_of_eq_false (eq_false h2), ite_eq_left_iff.2 fun h' ↦ absurd h0 h', hshift]

private lemma boundaryFace_1_boundary2Desc {S : SSet.{0}} {s₀ : S _⦋0⦌}
    (l₂ l₀ l₁ : S.PtSimplex 1 s₀) :
    simSphere2.boundaryFace 1 1 ≫ boundary2Desc l₂ l₀ l₁ = l₁.map := by
  ext d t
  have h1 : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) k ≠ 1 :=
    fun k ↦ Fin.succAbove_ne 1 _
  have hdrop : simplexDrop1_21 ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) = t := by
    apply stdSimplex.objEquiv.injective; ext k
    change (if (1 : Fin 3).succAbove (stdSimplex.asOrderHom t k) = 0 then (0 : Fin 2) else 1).val =
      (stdSimplex.asOrderHom t k).val
    generalize stdSimplex.asOrderHom t k = a
    fin_cases a <;> decide
  change (if h2 : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) k ≤ 1 then
      l₂.map.app d (simplexShrink21 ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) h2)
    else if ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) k then
      l₀.map.app d (simplexShift21 ((stdSimplex.{0}.δ (1 : Fin 3)).app d t))
    else l₁.map.app d (simplexDrop1_21 ((stdSimplex.{0}.δ (1 : Fin 3)).app d t))) = l₁.map.app d t
  by_cases h2 : ∀ k, stdSimplex.asOrderHom ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) k ≤ 1
  · rw [dite_eq_left_of_eq_true (eq_true h2)]
    have hall0 : ∀ k, stdSimplex.asOrderHom t k = 0 := by
      intro k
      have hk := h2 k
      match htk : stdSimplex.asOrderHom t k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        exfalso
        change (1 : Fin 3).succAbove (stdSimplex.asOrderHom t k) ≤ 1 at hk
        rw [htk] at hk
        exact (by decide : ¬ ((1 : Fin 3).succAbove 1 ≤ 1)) hk
    have hmem : t ∈ (SSet.boundary.{0} 1).obj d := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨1, fun ⟨k, hk⟩ ↦ (by decide : (0 : Fin 2) ≠ 1) ((hall0 k).symm.trans hk)⟩
    have hmem2 : simplexShrink21 ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) h2 ∈
        (SSet.boundary.{0} 1).obj d := by
      rw [SSet.mem_boundary_iff_notMem_range]
      exact ⟨1, fun ⟨k, hk⟩ ↦ by
        have hk' : ((1 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val = 1 :=
          congrArg Fin.val hk
        rw [hall0 k] at hk'; exact (by decide : ((1 : Fin 3).succAbove 0).val ≠ 1) hk'⟩
    have hA := congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨_, hmem2⟩)
      (NatTrans.congr_app (simSphere2.ptSimplex_comm l₂) d)
    have hB := congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨t, hmem⟩)
      (NatTrans.congr_app (simSphere2.ptSimplex_comm l₁) d)
    exact hA.trans hB.symm
  · rw [dite_eq_right_of_eq_false (eq_false h2)]
    by_cases h0 : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) k
    · rw [ite_eq_left_iff.2 fun h' ↦ absurd h0 h']
      have hall1 : ∀ k, stdSimplex.asOrderHom t k = 1 := by
        intro k
        have hk := h0 k
        match htk : stdSimplex.asOrderHom t k with
        | ⟨0, _⟩ =>
          exfalso
          change (1 : Fin 3) ≤ (1 : Fin 3).succAbove (stdSimplex.asOrderHom t k) at hk
          rw [htk] at hk
          exact (by decide : ¬ ((1 : Fin 3) ≤ (1 : Fin 3).succAbove 0)) hk
        | ⟨1, _⟩ => rfl
      have hmem : t ∈ (SSet.boundary.{0} 1).obj d := by
        rw [SSet.mem_boundary_iff_notMem_range]
        exact ⟨0, fun ⟨k, hk⟩ ↦ (by decide : (1 : Fin 2) ≠ 0) ((hall1 k).symm.trans hk)⟩
      have hmem0 : simplexShift21 ((stdSimplex.{0}.δ (1 : Fin 3)).app d t) ∈
          (SSet.boundary.{0} 1).obj d := by
        rw [SSet.mem_boundary_iff_notMem_range]
        exact ⟨0, fun ⟨k, hk⟩ ↦ by
          have hk' : ((1 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val - 1 = 0 :=
            congrArg Fin.val hk
          rw [hall1 k] at hk'; exact (by decide : ((1 : Fin 3).succAbove 1).val - 1 ≠ 0) hk'⟩
      have hA := congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨_, hmem0⟩)
        (NatTrans.congr_app (simSphere2.ptSimplex_comm l₀) d)
      have hB := congrArg (fun φ : (∂Δ[1] : SSet.{0}).obj d ⟶ S.obj d ↦ φ ⟨t, hmem⟩)
        (NatTrans.congr_app (simSphere2.ptSimplex_comm l₁) d)
      exact hA.trans hB.symm
    · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h0, hdrop]

/-- A bouquet of `22` simplicial circles sharing a single vertex. -/
private abbrev bouquet22 : SSet.{0} :=
  pushout
    (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι)
    (stdSimplex.isTerminalObj₀.from (∐ fun _ : Fin 22 ↦ (∂Δ[1] : SSet.{0})))

/-- The unique `0`-simplex of `bouquet22`. -/
private def bouquetBase : bouquet22 _⦋0⦌ :=
  SSet.yonedaEquiv (pushout.inr _ _)

private lemma bouquet_inr_eq_const :
    pushout.inr (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι)
      (stdSimplex.isTerminalObj₀.from _) = SSet.const bouquetBase := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

/-- The `i`-th loop (`i : Fin 22`, representing `γ^(i+1)`) of `bouquet22`. -/
private def bouquetLoop (i : Fin 22) : bouquet22.PtSimplex 1 bouquetBase where
  map := Sigma.ι (fun _ : Fin 22 ↦ (Δ[1] : SSet.{0})) i ≫ pushout.inl _ _
  comm := by
    rw [← Category.assoc,
      ← sigma_ι_comp_sigmaMap (fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι) i,
      Category.assoc, pushout.condition, ← Category.assoc, bouquet_inr_eq_const, SSet.comp_const]
    ext d x; rfl

private instance bouquet22_finite : bouquet22.Finite := by
  refine finite_of_isColimit (colimit.isColimit (span
    (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι)
    (stdSimplex.isTerminalObj₀.from _))) (fun j ↦ ?_)
  rcases j with _ | (_ | _) <;> dsimp <;> infer_instance

private instance bouquet22_hasDimensionLT : bouquet22.HasDimensionLT 3 := by
  have : ∀ j : Discrete (Fin 22), ((Discrete.functor fun _ : Fin 22 ↦ (∂Δ[1] : SSet.{0})).obj j).HasDimensionLT 3 :=
    fun _ ↦ ((∂Δ[1] : SSet.{0})).hasDimensionLT_of_le 2 3
  have : ∀ j : Discrete (Fin 22), ((Discrete.functor fun _ : Fin 22 ↦ (Δ[1] : SSet.{0})).obj j).HasDimensionLT 3 :=
    fun _ ↦ ((Δ[1] : SSet.{0})).hasDimensionLT_of_le 2 3
  have hcop0 : (∐ fun _ : Fin 22 ↦ (∂Δ[1] : SSet.{0})).HasDimensionLT 3 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) 3
  have hcop1 : (∐ fun _ : Fin 22 ↦ (Δ[1] : SSet.{0})).HasDimensionLT 3 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) 3
  have hpt : (Δ[0] : SSet.{0}).HasDimensionLT 3 := (Δ[0] : SSet.{0}).hasDimensionLT_of_le 1 3
  have : ∀ j, (span (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι)
      (stdSimplex.isTerminalObj₀.from _)).obj j |>.HasDimensionLT 3 := by
    rintro (_ | _ | _) <;> dsimp <;> assumption
  exact hasDimensionLT_of_isColimit (colimit.isColimit _) 3

private instance bouquet22_subsingleton_zero : Subsingleton (bouquet22 _⦋0⦌) := by
  have hsurj : Function.Surjective
      ((sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι).app (op ⦋0⦌)) := by
    intro y
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
    obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (coproductIsCoproduct (fun _ : Fin 22 ↦ (Δ[1] : SSet.{0})))) y
    have hmem : x ∈ (SSet.boundary.{0} 1).obj (op ⦋0⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      by_contra h; push Not at h
      have hle := Fintype.card_le_of_surjective _ h
      simp at hle
    refine ⟨(Sigma.ι (fun _ : Fin 22 ↦ (∂Δ[1] : SSet.{0})) i).app (op ⦋0⦌) ⟨x, hmem⟩, ?_⟩
    have hw := congrArg (fun φ : (∂Δ[1] : SSet.{0}) _⦋0⦌ ⟶ _ ↦ φ ⟨x, hmem⟩)
      (NatTrans.congr_app (sigma_ι_comp_sigmaMap (fun _ : Fin 22 ↦ (SSet.boundary.{0} 1).ι) i) (op ⦋0⦌))
    exact hw.trans hx
  have : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
    ⟨fun a b ↦ stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩
  exact subsingleton_zero_of_pushout_surj _ _ hsurj

/-- The `k`-th attaching map `∂Δ[2] ⟶ bouquet22` (`k : Fin 22`), implementing the relation
`γ^(k+1) * γ = γ^(k+2)` (with `γ^23 = 1` when `k = 21`). -/
private def mooreAttach (k : Fin 22) : (∂Δ[2] : SSet.{0}) ⟶ bouquet22 :=
  boundary2Desc (bouquetLoop k) (bouquetLoop 0)
    (if h : k.val + 1 < 22 then bouquetLoop ⟨k.val + 1, h⟩ else RelativeMorphism.const)

/-- The finite 2-dimensional 1-vertex simplicial Moore space `M(C₂₃, 1)`. -/
def moore23 : SSet.{0} :=
  pushout
    (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 2).ι)
    (Sigma.desc mooreAttach)

/-- Inclusion of `bouquet22` into `moore23`. -/
private def mooreBouquetIncl : bouquet22 ⟶ moore23 := pushout.inr _ _

/-- The `k`-th `2`-cell `Δ[2] ⟶ moore23`. -/
private def mooreCell (k : Fin 22) : (Δ[2] : SSet.{0}) ⟶ moore23 :=
  Sigma.ι (fun _ : Fin 22 ↦ (Δ[2] : SSet.{0})) k ≫ pushout.inl _ _

/-- The unique `0`-simplex of `moore23`. -/
def mooreBase : moore23 _⦋0⦌ :=
  mooreBouquetIncl.app (op ⦋0⦌) bouquetBase

/-- The `i`-th loop (`i : Fin 22`) in `moore23`. -/
private def mooreLoopAt (i : Fin 22) : moore23.PtSimplex 1 mooreBase :=
  (bouquetLoop i).pushforward' mooreBouquetIncl mooreBase rfl

/-- The generator loop (`γ`, i.e., `i = 0`) of `moore23`. -/
def mooreLoop : moore23.PtSimplex 1 mooreBase := mooreLoopAt 0

instance moore23_finite : moore23.Finite := by
  unfold moore23
  refine finite_of_isColimit (colimit.isColimit (span
    (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 2).ι)
    (Sigma.desc mooreAttach))) (fun j ↦ ?_)
  rcases j with _ | (_ | _) <;> dsimp <;> infer_instance

instance moore23_hasDimensionLT : moore23.HasDimensionLT 3 := by
  unfold moore23
  have : ∀ j : Discrete (Fin 22), ((Discrete.functor fun _ : Fin 22 ↦ (∂Δ[2] : SSet.{0})).obj j).HasDimensionLT 3 :=
    fun _ ↦ ((∂Δ[2] : SSet.{0})).hasDimensionLT_of_le 3 3
  have : ∀ j : Discrete (Fin 22), ((Discrete.functor fun _ : Fin 22 ↦ (Δ[2] : SSet.{0})).obj j).HasDimensionLT 3 :=
    fun _ ↦ ((Δ[2] : SSet.{0})).hasDimensionLT_of_le 3 3
  have hcop0 : (∐ fun _ : Fin 22 ↦ (∂Δ[2] : SSet.{0})).HasDimensionLT 3 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) 3
  have hcop1 : (∐ fun _ : Fin 22 ↦ (Δ[2] : SSet.{0})).HasDimensionLT 3 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) 3
  have : ∀ j, (span (sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 2).ι)
      (Sigma.desc mooreAttach)).obj j |>.HasDimensionLT 3 := by
    rintro (_ | _ | _) <;> dsimp <;> infer_instance
  exact hasDimensionLT_of_isColimit (colimit.isColimit _) 3

instance moore23_subsingleton_zero : Subsingleton (moore23 _⦋0⦌) := by
  unfold moore23
  have hsurj : Function.Surjective
      ((sigmaMap fun _ : Fin 22 ↦ (SSet.boundary.{0} 2).ι).app (op ⦋0⦌)) := by
    intro y
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
    obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (coproductIsCoproduct (fun _ : Fin 22 ↦ (Δ[2] : SSet.{0})))) y
    have hmem : x ∈ (SSet.boundary.{0} 2).obj (op ⦋0⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      by_contra h; push Not at h
      have hle := Fintype.card_le_of_surjective _ h
      simp at hle
    refine ⟨(Sigma.ι (fun _ : Fin 22 ↦ (∂Δ[2] : SSet.{0})) i).app (op ⦋0⦌) ⟨x, hmem⟩, ?_⟩
    have hw := congrArg (fun φ : (∂Δ[2] : SSet.{0}) _⦋0⦌ ⟶ _ ↦ φ ⟨x, hmem⟩)
      (NatTrans.congr_app (sigma_ι_comp_sigmaMap (fun _ : Fin 22 ↦ (SSet.boundary.{0} 2).ι) i) (op ⦋0⦌))
    exact hw.trans hx
  exact subsingleton_zero_of_pushout_surj _ _ hsurj

/-- The `k`-th `2`-cell of `moore23` witnesses the multiplication relation `γ^(k+1) * γ = γ^(k+2)`
(and `γ^22 * γ = 1` for `k = 21`). -/
private def mooreCell_mulStruct (k : Fin 22) :
    PtSimplex.MulStruct (mooreLoopAt k) mooreLoop
      (if h : k.val + 1 < 22 then mooreLoopAt ⟨k.val + 1, h⟩ else RelativeMorphism.const)
      (Fin.last 0) := by
  have hbdry : (SSet.boundary.{0} 2).ι ≫ mooreCell k = mooreAttach k ≫ mooreBouquetIncl := by
    dsimp only [mooreCell, mooreBouquetIncl, moore23]
    rw [← Category.assoc,
      ← sigma_ι_comp_sigmaMap (fun _ : Fin 22 ↦ (SSet.boundary.{0} 2).ι) k,
      Category.assoc, pushout.condition, ← Category.assoc, Sigma.ι_comp_desc]
  refine
    { map := mooreCell k
      δ_castSucc_castSucc_map := by
        change stdSimplex.δ (0 : Fin 3) ≫ mooreCell k = (mooreLoopAt 0).map
        rw [← simSphere2.boundaryFace_ι 1 0, Category.assoc, hbdry, ← Category.assoc,
          mooreAttach, boundaryFace_0_boundary2Desc]; rfl
      δ_succ_castSucc_map := by
        change stdSimplex.δ (1 : Fin 3) ≫ mooreCell k = _
        rw [← simSphere2.boundaryFace_ι 1 1, Category.assoc, hbdry, ← Category.assoc,
          mooreAttach, boundaryFace_1_boundary2Desc]
        split_ifs
        · rfl
        · exact SSet.const_comp bouquetBase mooreBouquetIncl
      δ_succ_succ_map := by
        change stdSimplex.δ (2 : Fin 3) ≫ mooreCell k = (mooreLoopAt k).map
        rw [← simSphere2.boundaryFace_ι 1 2, Category.assoc, hbdry, ← Category.assoc,
          mooreAttach, boundaryFace_2_boundary2Desc]; rfl
      δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero j)
      δ_map_of_gt := fun j hj ↦ absurd hj (Nat.not_lt.2 (Nat.le_of_lt_succ j.isLt)) }

/-- For any Kan complex `Z` and map `f : moore23 ⟶ Z`, the pushed-forward generator loop satisfies
`γ^23 = 1` in `π₁(Z, z)`. -/
theorem moore23_loop_pow_23 {Z : SSet.{0}} [Z.KanComplex] (f : moore23 ⟶ Z) :
    let z := f.app (op ⦋0⦌) mooreBase
    (SimplicialHomotopyGroup.mk (mooreLoop.pushforward' f z rfl)) ^ 23 = 1 := by
  intro z
  let γ : SimplicialHomotopyGroup Z 1 z :=
    SimplicialHomotopyGroup.mk (mooreLoop.pushforward' f z rfl)
  have hmul : ∀ k : Fin 22,
      SimplicialHomotopyGroup.mk ((mooreLoopAt k).pushforward' f z rfl) * γ =
        if h : k.val + 1 < 22 then
          SimplicialHomotopyGroup.mk ((mooreLoopAt ⟨k.val + 1, h⟩).pushforward' f z rfl)
        else 1 := by
    intro k
    have hM := mooreCell_mulStruct k
    split_ifs with hk
    · have hM' : PtSimplex.MulStruct ((mooreLoopAt k).pushforward' f z rfl)
          (mooreLoop.pushforward' f z rfl)
          ((mooreLoopAt ⟨k.val + 1, hk⟩).pushforward' f z rfl) (Fin.last 0) :=
        { map := hM.map ≫ f
          δ_castSucc_castSucc_map := by rw [← Category.assoc, hM.δ_castSucc_castSucc_map]; rfl
          δ_succ_castSucc_map := by
            rw [← Category.assoc, hM.δ_succ_castSucc_map]
            simp only [hk, ↓reduceDIte]; rfl
          δ_succ_succ_map := by rw [← Category.assoc, hM.δ_succ_succ_map]; rfl
          δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero j)
          δ_map_of_gt := fun j hj ↦ absurd hj (Nat.not_lt.2 (Nat.le_of_lt_succ j.isLt)) }
      exact SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct hM'
    · have hM' : PtSimplex.MulStruct ((mooreLoopAt k).pushforward' f z rfl)
          (mooreLoop.pushforward' f z rfl)
          (RelativeMorphism.const : Z.PtSimplex 1 z) (Fin.last 0) :=
        { map := hM.map ≫ f
          δ_castSucc_castSucc_map := by rw [← Category.assoc, hM.δ_castSucc_castSucc_map]; rfl
          δ_succ_castSucc_map := by
            rw [← Category.assoc, hM.δ_succ_castSucc_map]
            simp only [hk, ↓reduceDIte]
            exact SSet.const_comp mooreBase f
          δ_succ_succ_map := by rw [← Category.assoc, hM.δ_succ_succ_map]; rfl
          δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero j)
          δ_map_of_gt := fun j hj ↦ absurd hj (Nat.not_lt.2 (Nat.le_of_lt_succ j.isLt)) }
      exact SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct hM'
  have hpow : ∀ n : ℕ, (hn : n < 22) →
      SimplicialHomotopyGroup.mk ((mooreLoopAt ⟨n, hn⟩).pushforward' f z rfl) = γ ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro _; rw [pow_one]; rfl
    | succ n ih =>
      intro hn
      have hprev := hmul ⟨n, by omega⟩
      simp only [hn, ↓reduceDIte] at hprev
      rw [ih (by omega)] at hprev
      rw [← hprev, ← pow_succ]
  have h21 := hmul ⟨21, by decide⟩
  simp only [show ¬ (21 + 1 < 22) by decide, ↓reduceDIte] at h21
  rw [hpow 21 (by decide)] at h21
  simpa [pow_succ] using h21

/-- The `1`-simplex of `BG C23` labelled by `a : ZMod 23`. -/
private def bgEdge (a : ZMod 23) : (Δ[1] : SSet.{0}) ⟶ BG C23 :=
  SSet.yonedaEquiv.symm (show (BG C23) _⦋1⦌ from
    ComposableArrows.mk₁ (X₀ := SingleObj.star C23) (X₁ := SingleObj.star C23)
      ((Multiplicative.ofAdd a : C23) : SingleObj.star C23 ⟶ SingleObj.star C23))

/-- The `2`-simplex of `BG C23` with edges `0→1` labelled `a`, `1→2` labelled `b`. -/
private def bgTri (a b : ZMod 23) : (Δ[2] : SSet.{0}) ⟶ BG C23 :=
  SSet.yonedaEquiv.symm (show (BG C23) _⦋2⦌ from
    ComposableArrows.mk₂ (X₀ := SingleObj.star C23)
      (X₁ := SingleObj.star C23) (X₂ := SingleObj.star C23)
      ((Multiplicative.ofAdd a : C23) : SingleObj.star C23 ⟶ SingleObj.star C23)
      ((Multiplicative.ofAdd b : C23) : SingleObj.star C23 ⟶ SingleObj.star C23))

private lemma yonedaEquiv_bgEdge (a : ZMod 23) :
    SSet.yonedaEquiv (bgEdge a) = (show (BG C23) _⦋1⦌ from
      ComposableArrows.mk₁ (X₀ := SingleObj.star C23) (X₁ := SingleObj.star C23)
        ((Multiplicative.ofAdd a : C23) : SingleObj.star C23 ⟶ SingleObj.star C23)) :=
  Equiv.apply_symm_apply SSet.yonedaEquiv _

private lemma yonedaEquiv_bgTri (a b : ZMod 23) :
    SSet.yonedaEquiv (bgTri a b) = (show (BG C23) _⦋2⦌ from
      ComposableArrows.mk₂ (X₀ := SingleObj.star C23)
        (X₁ := SingleObj.star C23) (X₂ := SingleObj.star C23)
        ((Multiplicative.ofAdd a : C23) : SingleObj.star C23 ⟶ SingleObj.star C23)
        ((Multiplicative.ofAdd b : C23) : SingleObj.star C23 ⟶ SingleObj.star C23)) :=
  Equiv.apply_symm_apply SSet.yonedaEquiv _

private lemma bgEdge_zero : bgEdge 0 = SSet.const (simSphere2.bgVertex C23) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_bgEdge]
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

private lemma bgTri_δ2 (a b : ZMod 23) : stdSimplex.δ (2 : Fin 3) ≫ bgTri a b = bgEdge a := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_bgTri, yonedaEquiv_bgEdge]
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

private lemma bgTri_δ0 (a b : ZMod 23) : stdSimplex.δ (0 : Fin 3) ≫ bgTri a b = bgEdge b := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_bgTri, yonedaEquiv_bgEdge]
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

private lemma bgTri_δ1 (a b : ZMod 23) :
    stdSimplex.δ (1 : Fin 3) ≫ bgTri a b = bgEdge (a + b) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_bgTri, yonedaEquiv_bgEdge]
  exact ComposableArrows.ext₁ rfl rfl (by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change Multiplicative.ofAdd b * Multiplicative.ofAdd a = Multiplicative.ofAdd (a + b)
    rw [← ofAdd_add, add_comm])

/-- Classifying map `bouquet22 ⟶ BG C23` sending loop `i` to `i + 1 ∈ ZMod 23`. -/
private def bouquetAlpha : bouquet22 ⟶ BG C23 :=
  pushout.desc
    (Sigma.desc fun i : Fin 22 ↦ bgEdge ((i.val + 1 : ℕ) : ZMod 23))
    (SSet.const (simSphere2.bgVertex C23))
    (by
      apply Sigma.hom_ext
      intro i
      rw [sigma_ι_comp_sigmaMap_assoc, Sigma.ι_comp_desc, SSet.comp_const]
      apply hom_BG_eq_const_of_edges
      intro e
      have hmem : e.1 ∈ (SSet.boundary.{0} 1).obj (op ⦋1⦌) := e.2
      rw [SSet.mem_boundary_iff_notMem_range] at hmem
      rcases hmem with ⟨j, hj⟩
      have hconst : ∀ k, stdSimplex.asOrderHom e.1 k = stdSimplex.asOrderHom e.1 0 := by
        intro k
        fin_cases j
        · have h1 : ∀ a, stdSimplex.asOrderHom e.1 a = 1 := fun a ↦
            match ha : stdSimplex.asOrderHom e.1 a with
            | ⟨0, _⟩ => absurd ha (fun h ↦ hj ⟨a, h⟩)
            | ⟨1, _⟩ => rfl
          rw [h1 k, h1 0]
        · have h0 : ∀ a, stdSimplex.asOrderHom e.1 a = 0 := fun a ↦
            match ha : stdSimplex.asOrderHom e.1 a with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => absurd ha (fun h ↦ hj ⟨a, h⟩)
          rw [h0 k, h0 0]
      have heq : (stdSimplex.asOrderHom e.1 0) = (stdSimplex.asOrderHom e.1 1) := (hconst 1).symm
      have hnat : (bgEdge ((i.val + 1 : ℕ) : ZMod 23)).app (op ⦋1⦌)
          ((Δ[1] : SSet.{0}).map (stdSimplex.objEquiv e.1).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
          (BG C23).map (stdSimplex.objEquiv e.1).op
            ((bgEdge ((i.val + 1 : ℕ) : ZMod 23)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :=
        congrArg (fun φ : (Δ[1] : SSet.{0}) _⦋1⦌ ⟶ (BG C23) _⦋1⦌ ↦
          φ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
          ((bgEdge ((i.val + 1 : ℕ) : ZMod 23)).naturality (stdSimplex.objEquiv e.1).op)
      have he1 : (Δ[1] : SSet.{0}).map (stdSimplex.objEquiv e.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e.1 := by
        apply stdSimplex.objEquiv.injective; ext k; rfl
      rw [he1] at hnat
      let c : ComposableArrows (SingleObj C23) 1 :=
        (bgEdge ((i.val + 1 : ℕ) : ZMod 23)).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hself : ∀ (a b : Fin 2) (hab : a ≤ b), a = b → c.map (homOfLE hab) = (1 : C23) := by
        rintro a _ _ rfl; exact c.map_id a
      have hle : stdSimplex.asOrderHom e.1 0 ≤ stdSimplex.asOrderHom e.1 1 :=
        (stdSimplex.asOrderHom e.1).monotone (by decide : (0 : Fin 2) ≤ 1)
      exact (congrArg ComposableArrows.hom hnat).trans (hself _ _ hle heq))

private lemma bouquetLoop_comp_alpha (i : Fin 22) :
    (bouquetLoop i).map ≫ bouquetAlpha = bgEdge ((i.val + 1 : ℕ) : ZMod 23) := by
  dsimp only [bouquetLoop, bouquetAlpha]
  rw [Category.assoc, pushout.inl_desc, Sigma.ι_comp_desc]

/-- Classifying map `mooreAlpha : moore23 ⟶ BG C23`. -/
def mooreAlpha : moore23 ⟶ BG C23 :=
  pushout.desc
    (Sigma.desc fun k : Fin 22 ↦ bgTri ((k.val + 1 : ℕ) : ZMod 23) 1)
    bouquetAlpha
    (by
      apply Sigma.hom_ext
      intro k
      rw [sigma_ι_comp_sigmaMap_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
      -- Both sides are maps `∂Δ[2] ⟶ BG C23`; check equality on all `1`-simplices of `∂Δ[2]`,
      -- equivalently on each of the three faces `Δ[1] ⟶ ∂Δ[2]`.
      have hface : ∀ j : Fin 3,
          simSphere2.boundaryFace 1 j ≫ (SSet.boundary.{0} 2).ι ≫
            bgTri ((k.val + 1 : ℕ) : ZMod 23) 1 =
          simSphere2.boundaryFace 1 j ≫ mooreAttach k ≫ bouquetAlpha := by
        intro j
        rw [← Category.assoc, simSphere2.boundaryFace_ι, ← Category.assoc]
        match j with
        | ⟨0, _⟩ =>
          change stdSimplex.δ (0 : Fin 3) ≫ bgTri ((k.val + 1 : ℕ) : ZMod 23) 1 =
            (simSphere2.boundaryFace 1 0 ≫ mooreAttach k) ≫ bouquetAlpha
          rw [bgTri_δ0, mooreAttach, boundaryFace_0_boundary2Desc, bouquetLoop_comp_alpha]
          rfl
        | ⟨1, _⟩ =>
          change stdSimplex.δ (1 : Fin 3) ≫ bgTri ((k.val + 1 : ℕ) : ZMod 23) 1 =
            (simSphere2.boundaryFace 1 1 ≫ mooreAttach k) ≫ bouquetAlpha
          rw [bgTri_δ1, mooreAttach, boundaryFace_1_boundary2Desc]
          split_ifs with hk
          · rw [bouquetLoop_comp_alpha]
            congr 1; push_cast; ring
          · have hk21 : k.val = 21 := by omega
            have h23 : ((k.val + 1 : ℕ) : ZMod 23) + 1 = 0 := by rw [hk21]; decide
            rw [h23, bgEdge_zero]
            have hconst : (RelativeMorphism.const (Y := bouquet22) (y := bouquetBase) :
                bouquet22.PtSimplex 1 bouquetBase).map ≫ bouquetAlpha =
                SSet.const (simSphere2.bgVertex C23) := by
              change SSet.const bouquetBase ≫ bouquetAlpha = SSet.const (simSphere2.bgVertex C23)
              rw [SSet.const_comp]
              have hv : bouquetAlpha.app (op ⦋0⦌) bouquetBase = simSphere2.bgVertex C23 :=
                ComposableArrows.ext₀ rfl
              rw [hv]
            exact hconst.symm
        | ⟨2, _⟩ =>
          change stdSimplex.δ (2 : Fin 3) ≫ bgTri ((k.val + 1 : ℕ) : ZMod 23) 1 =
            (simSphere2.boundaryFace 1 2 ≫ mooreAttach k) ≫ bouquetAlpha
          rw [bgTri_δ2, mooreAttach, boundaryFace_2_boundary2Desc, bouquetLoop_comp_alpha]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      have hx : x.1 ∈ (SSet.boundary.{0} 2).obj d := x.2
      rw [SSet.mem_boundary_iff_notMem_range] at hx
      rcases hx with ⟨j, hj⟩
      -- Factor `x : (∂Δ[2]).obj d` through `boundaryFace 1 j : Δ[1] ⟶ ∂Δ[2]`.
      have hfac : ∃ t : (Δ[1] : SSet.{0}).obj d,
          (simSphere2.boundaryFace 1 j).app d t = x := by
        fin_cases j
        · refine ⟨simplexShift21 x.1, Subtype.ext (by
            apply stdSimplex.objEquiv.injective; ext a
            have hne : stdSimplex.asOrderHom x.1 a ≠ 0 := fun h ↦ hj ⟨a, h⟩
            have hpos : 1 ≤ (stdSimplex.asOrderHom x.1 a).val := by
              have : (stdSimplex.asOrderHom x.1 a).val ≠ 0 := fun h ↦ hne (Fin.ext h); omega
            change ((0 : Fin 3).succAbove (simplexShift21 x.1 |> stdSimplex.asOrderHom <| a)).val =
              (stdSimplex.asOrderHom x.1 a).val
            rw [Fin.succAbove_zero]
            change (stdSimplex.asOrderHom x.1 a).val - 1 + 1 = (stdSimplex.asOrderHom x.1 a).val
            omega)⟩
        · refine ⟨simplexDrop1_21 x.1, Subtype.ext (by
            apply stdSimplex.objEquiv.injective; ext a
            have hne : stdSimplex.asOrderHom x.1 a ≠ 1 := fun h ↦ hj ⟨a, h⟩
            change ((1 : Fin 3).succAbove (if stdSimplex.asOrderHom x.1 a = 0 then (0 : Fin 2) else 1)).val =
              (stdSimplex.asOrderHom x.1 a).val
            match hxa : stdSimplex.asOrderHom x.1 a with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => exact absurd hxa hne
            | ⟨2, _⟩ => rfl)⟩
        · have h2 : ∀ a, stdSimplex.asOrderHom x.1 a ≤ 1 := fun a ↦ by
            have hne : stdSimplex.asOrderHom x.1 a ≠ 2 := fun h ↦ hj ⟨a, h⟩
            have hlt := (stdSimplex.asOrderHom x.1 a).isLt
            have : (stdSimplex.asOrderHom x.1 a).val ≠ 2 := fun h ↦ hne (Fin.ext h)
            change (stdSimplex.asOrderHom x.1 a).val ≤ 1; omega
          refine ⟨simplexShrink21 x.1 h2, Subtype.ext (by
            apply stdSimplex.objEquiv.injective; ext a
            change ((2 : Fin 3).succAbove (stdSimplex.asOrderHom (simplexShrink21 x.1 h2) a)).val =
              (stdSimplex.asOrderHom x.1 a).val
            rw [Fin.succAbove_of_castSucc_lt _ _ (by
              rw [Fin.lt_def]
              have h2a : (stdSimplex.asOrderHom x.1 a).val ≤ 1 := h2 a
              change (stdSimplex.asOrderHom x.1 a).val < 2
              omega)]
            rfl)⟩
      obtain ⟨t, rfl⟩ := hfac
      exact congrArg (fun φ : (Δ[1] : SSet.{0}).obj d ⟶ (BG C23).obj d ↦ φ t)
        (NatTrans.congr_app (hface j) d))

lemma edgeLabel_mooreLoop :
    edgeLabel mooreAlpha mooreLoop.map = Multiplicative.ofAdd (1 : ZMod 23) := by
  have h : mooreLoop.map ≫ mooreAlpha = bgEdge 1 := by
    change ((bouquetLoop 0).map ≫ mooreBouquetIncl) ≫ mooreAlpha = bgEdge 1
    dsimp only [mooreBouquetIncl, mooreAlpha, moore23]
    rw [Category.assoc, pushout.inr_desc, bouquetLoop_comp_alpha]
    rfl
  change (SSet.yonedaEquiv (mooreLoop.map ≫ mooreAlpha)).hom = Multiplicative.ofAdd (1 : ZMod 23)
  rw [h, yonedaEquiv_bgEdge]
  rfl

end Moore23

/-! ### Part 3: The finite 2-dimensional dominator `wallDominator = moore23 ∨ S² ∨ S²` -/

section WallDominator

/-- The finite 2-dimensional dominator `moore23 ∨ S² ∨ S²`. -/
def wallDominator : SSet.{0} :=
  pushout
    (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
    (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)

/-- Inclusion of `moore23` into `wallDominator`. -/
def domInclMoore : moore23 ⟶ wallDominator := pushout.inr _ _

/-- Inclusion of the `i`-th `simSphere2` summand (`i : Fin 2`) into `wallDominator`. -/
def domInclSphere (i : Fin 2) : simSphere2.{0} ⟶ wallDominator :=
  Sigma.ι (fun _ : Fin 2 ↦ simSphere2.{0}) i ≫ pushout.inl _ _

/-- The unique `0`-simplex of `wallDominator`. -/
def domBase : wallDominator _⦋0⦌ :=
  domInclMoore.app (op ⦋0⦌) mooreBase

lemma domInclSphere_pt (i : Fin 2) :
    simSphere2.pt ≫ domInclSphere i = SSet.const domBase := by
  dsimp only [domInclSphere, domBase, domInclMoore, wallDominator]
  rw [← Category.assoc,
    ← sigma_ι_comp_sigmaMap (fun _ : Fin 2 ↦ simSphere2.pt.{0}) i,
    Category.assoc, pushout.condition, ← Category.assoc, Sigma.ι_comp_desc, SSet.const_comp]
  rfl

lemma domInclSphere_baseVertex (i : Fin 2) :
    (domInclSphere i).app (op ⦋0⦌) simSphere2.baseVertex = domBase := by
  have h := congrArg SSet.yonedaEquiv (domInclSphere_pt i)
  rw [simSphere2.pt_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h

/-- Retraction `wallDominator ⟶ moore23` collapsing both `2`-spheres to `mooreBase`. -/
def domProjMoore : wallDominator ⟶ moore23 :=
  pushout.desc (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase) (𝟙 moore23) (by
    apply Sigma.hom_ext; intro i
    rw [sigma_ι_comp_sigmaMap_assoc, Sigma.ι_comp_desc, SSet.comp_const,
      Sigma.ι_comp_desc_assoc, Category.comp_id])

@[reassoc (attr := simp)]
lemma domInclMoore_comp_proj : domInclMoore ≫ domProjMoore = 𝟙 moore23 :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
lemma domInclSphere_comp_proj (i : Fin 2) :
    domInclSphere i ≫ domProjMoore = SSet.const mooreBase := by
  dsimp only [domInclSphere, domProjMoore, wallDominator]
  rw [Category.assoc, pushout.inl_desc, Sigma.ι_comp_desc]

/-- Projection `wallDominator ⟶ simSphere2` onto the `i`-th `2`-sphere (collapsing `moore23`
and the other sphere to `baseVertex`). -/
def domProjSphere (i : Fin 2) : wallDominator ⟶ simSphere2.{0} :=
  pushout.desc
    (Sigma.desc fun j : Fin 2 ↦ if j = i then 𝟙 simSphere2.{0} else SSet.const simSphere2.baseVertex)
    (SSet.const simSphere2.baseVertex)
    (by
      apply Sigma.hom_ext; intro j
      rw [sigma_ι_comp_sigmaMap_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
        SSet.comp_const]
      split_ifs
      · rw [Category.comp_id, simSphere2.pt_eq_const]
      · rw [SSet.comp_const])

@[reassoc (attr := simp)]
lemma domInclMoore_comp_projSphere (i : Fin 2) :
    domInclMoore ≫ domProjSphere i = SSet.const simSphere2.baseVertex :=
  pushout.inr_desc _ _ _

lemma domInclSphere_comp_projSphere (i j : Fin 2) :
    domInclSphere j ≫ domProjSphere i =
      if j = i then 𝟙 simSphere2.{0} else SSet.const simSphere2.baseVertex := by
  dsimp only [domInclSphere, domProjSphere, wallDominator]
  rw [Category.assoc, pushout.inl_desc, Sigma.ι_comp_desc]

/-- The `i`-th sphere cell as a pointed `2`-simplex of `wallDominator`. -/
def domSpherePt (i : Fin 2) : wallDominator.PtSimplex 2 domBase where
  map := simSphere2.cell ≫ domInclSphere i
  comm := by
    rw [← Category.assoc, simSphere2.boundary_cell, SSet.const_comp, domInclSphere_baseVertex]
    ext d x; rfl

/-- Universal property of `wallDominator`: glue a map on `moore23` with two pointed `2`-simplices. -/
def domDesc {X : SSet.{0}} (fM : moore23 ⟶ X)
    (p : Fin 2 → X.PtSimplex 2 (fM.app (op ⦋0⦌) mooreBase)) : wallDominator ⟶ X :=
  pushout.desc
    (Sigma.desc fun i : Fin 2 ↦ simSphere2.desc (p i))
    fM
    (by
      apply Sigma.hom_ext; intro i
      rw [sigma_ι_comp_sigmaMap_assoc, Sigma.ι_comp_desc, simSphere2.pt_desc,
        Sigma.ι_comp_desc_assoc, SSet.const_comp])

@[reassoc (attr := simp)]
lemma domInclMoore_desc {X : SSet.{0}} (fM : moore23 ⟶ X)
    (p : Fin 2 → X.PtSimplex 2 (fM.app (op ⦋0⦌) mooreBase)) :
    domInclMoore ≫ domDesc fM p = fM :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
lemma domInclSphere_desc {X : SSet.{0}} (fM : moore23 ⟶ X)
    (p : Fin 2 → X.PtSimplex 2 (fM.app (op ⦋0⦌) mooreBase)) (i : Fin 2) :
    domInclSphere i ≫ domDesc fM p = simSphere2.desc (p i) := by
  dsimp only [domInclSphere, domDesc, wallDominator]
  rw [Category.assoc, pushout.inl_desc, Sigma.ι_comp_desc]

/-- Glue a constant homotopy on `moore23` with pointed homotopies on the two spheres. -/
def domHomotopyDesc {X : SSet.{0}} (fM : moore23 ⟶ X)
    {p q : Fin 2 → X.PtSimplex 2 (fM.app (op ⦋0⦌) mooreBase)}
    (HS : ∀ i : Fin 2, RelativeMorphism.Homotopy (p i) (q i)) :
    SSet.Homotopy (domDesc fM p) (domDesc fM q) := by
  let z := fM.app (op ⦋0⦌) mooreBase
  let hP := (IsPushout.of_hasPushout
    (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
    (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
  let hCopS := isColimitOfPreserves (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
    (coproductIsCoproduct (fun _ : Fin 2 ↦ simSphere2.{0}))
  let hCop0 := isColimitOfPreserves (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
    (coproductIsCoproduct (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})))
  let HS_map : (∐ fun _ : Fin 2 ↦ simSphere2.{0}) ⊗ Δ[1] ⟶ X :=
    hCopS.desc (Cofan.mk X fun i ↦ (simSphere2.homotopyOfRelative (HS i)).h)
  have hHS_ι : ∀ i : Fin 2, (Sigma.ι (fun _ : Fin 2 ↦ simSphere2.{0}) i ▷ (Δ[1] : SSet.{0})) ≫
      HS_map = (simSphere2.homotopyOfRelative (HS i)).h := fun i ↦
    hCopS.fac (Cofan.mk X fun i ↦ (simSphere2.homotopyOfRelative (HS i)).h) ⟨i⟩
  let Hmap : wallDominator ⊗ Δ[1] ⟶ X :=
    hP.desc HS_map (fst moore23 Δ[1] ≫ fM) (by
      apply hCop0.hom_ext
      rintro ⟨i⟩
      change (Sigma.ι (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})) i ▷ Δ[1]) ≫
          ((sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0}) ▷ Δ[1]) ≫ HS_map =
        (Sigma.ι (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})) i ▷ Δ[1]) ≫
          ((Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase) ▷ Δ[1]) ≫ fst moore23 Δ[1] ≫ fM
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, sigma_ι_comp_sigmaMap,
        MonoidalCategory.comp_whiskerRight, Category.assoc, hHS_ι i,
        simSphere2.homotopyOfRelative_pt, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        Sigma.ι_comp_desc, ← Category.assoc, whiskerRight_fst, Category.assoc, SSet.const_comp,
        SSet.comp_const])
  have hinl : ((pushout.inl _ _) ▷ (Δ[1] : SSet.{0})) ≫ Hmap = HS_map := hP.inl_desc _ _ _
  have hinr : (domInclMoore ▷ (Δ[1] : SSet.{0})) ≫ Hmap = fst moore23 Δ[1] ≫ fM := hP.inr_desc _ _ _
  have hsph : ∀ i : Fin 2, (domInclSphere i ▷ (Δ[1] : SSet.{0})) ≫ Hmap =
      (simSphere2.homotopyOfRelative (HS i)).h := fun i ↦ by
    dsimp only [domInclSphere, wallDominator]
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hinl, hHS_ι i]
  refine
    { h := Hmap
      h₀ := by
        apply pushout.hom_ext
        · apply Sigma.hom_ext; intro i
          change domInclSphere i ≫ SSet.ι₀ ≫ Hmap = domInclSphere i ≫ domDesc fM p
          rw [domInclSphere_desc, ← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hsph i]
          exact (simSphere2.homotopyOfRelative (HS i)).h₀
        · change domInclMoore ≫ SSet.ι₀ ≫ Hmap = domInclMoore ≫ domDesc fM p
          rw [domInclMoore_desc, ← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hinr,
            SSet.ι₀_fst_assoc]
      h₁ := by
        apply pushout.hom_ext
        · apply Sigma.hom_ext; intro i
          change domInclSphere i ≫ SSet.ι₁ ≫ Hmap = domInclSphere i ≫ domDesc fM q
          rw [domInclSphere_desc, ← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hsph i]
          exact (simSphere2.homotopyOfRelative (HS i)).h₁
        · change domInclMoore ≫ SSet.ι₁ ≫ Hmap = domInclMoore ≫ domDesc fM q
          rw [domInclMoore_desc, ← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hinr,
            SSet.ι₁_fst_assoc]
      rel := by ext d ⟨x, _⟩; exact x.2.elim }

lemma domHomotopyDesc_moore {X : SSet.{0}} (fM : moore23 ⟶ X)
    {p q : Fin 2 → X.PtSimplex 2 (fM.app (op ⦋0⦌) mooreBase)}
    (HS : ∀ i : Fin 2, RelativeMorphism.Homotopy (p i) (q i)) :
    (domInclMoore ▷ (Δ[1] : SSet.{0})) ≫ (domHomotopyDesc fM HS).h = fst moore23 Δ[1] ≫ fM := by
  exact ((IsPushout.of_hasPushout
    (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
    (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))).inr_desc _ _ _

lemma domHomotopyDesc_sphere {X : SSet.{0}} (fM : moore23 ⟶ X)
    {p q : Fin 2 → X.PtSimplex 2 (fM.app (op ⦋0⦌) mooreBase)}
    (HS : ∀ i : Fin 2, RelativeMorphism.Homotopy (p i) (q i)) (i : Fin 2) :
    (domInclSphere i ▷ (Δ[1] : SSet.{0})) ≫ (domHomotopyDesc fM HS).h =
      (simSphere2.homotopyOfRelative (HS i)).h := by
  let hP := (IsPushout.of_hasPushout
    (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
    (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
  let hCopS := isColimitOfPreserves (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
    (coproductIsCoproduct (fun _ : Fin 2 ↦ simSphere2.{0}))
  let HS_map : (∐ fun _ : Fin 2 ↦ simSphere2.{0}) ⊗ Δ[1] ⟶ X :=
    hCopS.desc (Cofan.mk X fun j ↦ (simSphere2.homotopyOfRelative (HS j)).h)
  have h1 : (pushout.inl (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
      (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase) ▷ (Δ[1] : SSet.{0})) ≫
      (domHomotopyDesc fM HS).h = HS_map :=
    hP.inl_desc _ _ _
  have h2 : (Sigma.ι (fun _ : Fin 2 ↦ simSphere2.{0}) i ▷ (Δ[1] : SSet.{0})) ≫ HS_map =
      (simSphere2.homotopyOfRelative (HS i)).h :=
    hCopS.fac (Cofan.mk X fun j ↦ (simSphere2.homotopyOfRelative (HS j)).h) ⟨i⟩
  dsimp only [domInclSphere, wallDominator]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, h1, h2]

instance simSphere2_hasDimensionLT : simSphere2.{0}.HasDimensionLT 3 := by
  have : (∂Δ[2] : SSet.{0}).HasDimensionLT 3 := (∂Δ[2] : SSet.{0}).hasDimensionLT_of_le 3 3
  have : (Δ[2] : SSet.{0}).HasDimensionLT 3 := (Δ[2] : SSet.{0}).hasDimensionLT_of_le 3 3
  have : (Δ[0] : SSet.{0}).HasDimensionLT 3 := (Δ[0] : SSet.{0}).hasDimensionLT_of_le 1 3
  have : ∀ j, (span (SSet.boundary.{0} 2).ι
      (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0}))).obj j |>.HasDimensionLT 3 := by
    rintro (_ | _ | _) <;> dsimp <;> infer_instance
  exact hasDimensionLT_of_isColimit (colimit.isColimit _) 3

instance simSphere2_subsingleton_zero : Subsingleton (simSphere2.{0} _⦋0⦌) := by
  have hsurj : Function.Surjective ((SSet.boundary.{0} 2).ι.app (op ⦋0⦌)) := by
    intro x
    have hmem : x ∈ (SSet.boundary.{0} 2).obj (op ⦋0⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      by_contra h; push Not at h
      have hle := Fintype.card_le_of_surjective _ h
      simp at hle
    exact ⟨⟨x, hmem⟩, rfl⟩
  have : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
    ⟨fun a b ↦ stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩
  exact subsingleton_zero_of_pushout_surj _ _ hsurj

instance wallDominator_finite : wallDominator.Finite := by
  unfold wallDominator
  refine finite_of_isColimit (colimit.isColimit (span
    (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
    (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase))) (fun j ↦ ?_)
  rcases j with _ | (_ | _) <;> dsimp <;> infer_instance

instance wallDominator_hasDimensionLT : wallDominator.HasDimensionLT 3 := by
  unfold wallDominator
  have : ∀ j : Discrete (Fin 2), ((Discrete.functor fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})).obj j).HasDimensionLT 3 :=
    fun _ ↦ (Δ[0] : SSet.{0}).hasDimensionLT_of_le 1 3
  have : ∀ j : Discrete (Fin 2), ((Discrete.functor fun _ : Fin 2 ↦ simSphere2.{0}).obj j).HasDimensionLT 3 :=
    fun _ ↦ simSphere2_hasDimensionLT
  have hcop0 : (∐ fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})).HasDimensionLT 3 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) 3
  have hcopS : (∐ fun _ : Fin 2 ↦ simSphere2.{0}).HasDimensionLT 3 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) 3
  have : ∀ j, (span (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
      (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)).obj j |>.HasDimensionLT 3 := by
    rintro (_ | _ | _) <;> dsimp <;> infer_instance
  exact hasDimensionLT_of_isColimit (colimit.isColimit _) 3

instance wallDominator_subsingleton_zero : Subsingleton (wallDominator _⦋0⦌) := by
  unfold wallDominator
  have hsurj : Function.Surjective ((sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0}).app (op ⦋0⦌)) := by
    intro y
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
    obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (coproductIsCoproduct (fun _ : Fin 2 ↦ simSphere2.{0}))) y
    let x0 : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hpt : simSphere2.pt.app (op ⦋0⦌) x0 = x := Subsingleton.elim _ _
    refine ⟨(Sigma.ι (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})) i).app (op ⦋0⦌) x0, ?_⟩
    have hw : (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0}).app (op ⦋0⦌)
        ((Sigma.ι (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})) i).app (op ⦋0⦌) x0) =
        (Sigma.ι (fun _ : Fin 2 ↦ simSphere2.{0}) i).app (op ⦋0⦌) (simSphere2.pt.app (op ⦋0⦌) x0) :=
      congrArg (fun φ : (Δ[0] : SSet.{0}) _⦋0⦌ ⟶ _ ↦ φ x0)
        (NatTrans.congr_app (sigma_ι_comp_sigmaMap (fun _ : Fin 2 ↦ simSphere2.pt.{0}) i) (op ⦋0⦌))
    rw [hpt] at hw
    exact hw.trans hx
  exact subsingleton_zero_of_pushout_surj _ _ hsurj

instance wallDominator_pathConnected : PathConnectedSpace |wallDominator| :=
  have : Nonempty (wallDominator _⦋0⦌) := ⟨domBase⟩
  pathConnectedSpace_realization_of_subsingleton_zero

/-- The classifying map `wallDominatorAlpha : wallDominator ⟶ BG C23`, defined as
`domProjMoore ≫ mooreAlpha`. -/
def wallDominatorAlpha : wallDominator ⟶ BG C23 :=
  domProjMoore ≫ mooreAlpha

@[reassoc (attr := simp)]
lemma domInclMoore_alpha : domInclMoore ≫ wallDominatorAlpha = mooreAlpha := by
  rw [wallDominatorAlpha, domInclMoore_comp_proj_assoc]

@[reassoc (attr := simp)]
lemma domInclSphere_alpha (i : Fin 2) :
    domInclSphere i ≫ wallDominatorAlpha = SSet.const (simSphere2.bgVertex C23) := by
  rw [wallDominatorAlpha, domInclSphere_comp_proj_assoc, SSet.const_comp]
  have hv : mooreAlpha.app (op ⦋0⦌) mooreBase = simSphere2.bgVertex C23 :=
    ComposableArrows.ext₀ rfl
  rw [hv]

/-! #### Direct-sum splitting of `coverNormalizedChainComplex wallDominatorAlpha` -/

/-- Every simplex of `simSphere2` in degree `n ≠ 2` is degenerate unless `n = 0`, and in degree
`2` is either degenerate or `SSet.yonedaEquiv simSphere2.cell`. -/
private lemma simSphere2_simplex_cases {n : ℕ} (σ : simSphere2.{0} _⦋n⦌) :
    (σ ∈ simSphere2.{0}.degenerate n) ∨
    (∃ y : (Δ[0] : SSet.{0}) _⦋n⦌, simSphere2.pt.app (op ⦋n⦌) y = σ) ∨
    (∃ hn : n = 2, σ = hn ▸ SSet.yonedaEquiv simSphere2.cell.{0}) := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋n⦌)
  have hcolim := isColimitOfPreserves ev
    (colimit.isColimit (span (SSet.boundary.{0} 2).ι
      (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0}))))
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hcolim σ
  rcases j with _ | (_ | _)
  · right; left
    refine ⟨(stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0})).app (op ⦋n⦌) z, ?_⟩
    have hw := congrArg (fun φ : (∂Δ[2] : SSet.{0}) _⦋n⦌ ⟶ simSphere2.{0} _⦋n⦌ ↦ φ z)
      (NatTrans.congr_app (colimit.w (span (SSet.boundary.{0} 2).ι
        (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0}))) WalkingSpan.Hom.snd) (op ⦋n⦌))
    exact hw.trans hz
  · by_cases hmem : z ∈ (SSet.boundary.{0} 2).obj (op ⦋n⦌)
    · right; left
      let zb : (∂Δ[2] : SSet.{0}) _⦋n⦌ := ⟨z, hmem⟩
      refine ⟨(stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0})).app (op ⦋n⦌) zb, ?_⟩
      have hw := congrArg (fun φ : (∂Δ[2] : SSet.{0}) _⦋n⦌ ⟶ simSphere2.{0} _⦋n⦌ ↦ φ zb)
        (NatTrans.congr_app (pushout.condition (f := (SSet.boundary.{0} 2).ι)
          (g := stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0}))) (op ⦋n⦌))
      exact hw.symm.trans hz
    · rw [SSet.mem_boundary_iff_notMem_range] at hmem
      push Not at hmem
      have hsurj : Function.Surjective (stdSimplex.asOrderHom z) := hmem
      have hge : 2 ≤ n := by
        have hle := Fintype.card_le_of_surjective _ hsurj
        simp at hle; omega
      by_cases hn2 : n = 2
      · subst hn2
        right; right; refine ⟨rfl, ?_⟩
        -- A surjective monotone map `Fin 3 → Fin 3` is the identity!
        have hbij := (Finite.injective_iff_surjective (f := stdSimplex.asOrderHom z)).2 hsurj
        have hstrict : StrictMono (stdSimplex.asOrderHom z) :=
          (stdSimplex.asOrderHom z).monotone.strictMono_of_injective hbij
        have hzid : z = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
          apply stdSimplex.objEquiv.injective; ext k
          have h0 : (stdSimplex.asOrderHom z 0).val = 0 := by
            have h01 := hstrict (by decide : (0 : Fin 3) < 1)
            have h12 := hstrict (by decide : (1 : Fin 3) < 2)
            have h2lt := (stdSimplex.asOrderHom z 2).isLt
            omega
          have h1 : (stdSimplex.asOrderHom z 1).val = 1 := by
            have h01 := hstrict (by decide : (0 : Fin 3) < 1)
            have h12 := hstrict (by decide : (1 : Fin 3) < 2)
            have h2lt := (stdSimplex.asOrderHom z 2).isLt
            omega
          have h2' : (stdSimplex.asOrderHom z 2).val = 2 := by
            have h01 := hstrict (by decide : (0 : Fin 3) < 1)
            have h12 := hstrict (by decide : (1 : Fin 3) < 2)
            have h2lt := (stdSimplex.asOrderHom z 2).isLt
            omega
          fin_cases k <;> assumption
        rw [← hz, hzid]; rfl
      · left
        have hgt : 3 ≤ n := by omega
        have hdeg : z ∈ (Δ[2] : SSet.{0}).degenerate n := by
          have : (Δ[2] : SSet.{0}).HasDimensionLT 3 := (Δ[2] : SSet.{0}).hasDimensionLT_of_le 3 3
          rw [(SSet.hasDimensionLT_iff (Δ[2] : SSet.{0}) 3).1 inferInstance n hgt]; trivial
        cases n with
        | zero => omega
        | succ m =>
          rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg ⊢
          obtain ⟨i, τ, rfl⟩ := hdeg
          refine ⟨i, simSphere2.cell.app (op ⦋m⦌) τ, ?_⟩
          have hnat := congrArg (fun φ : (Δ[2] : SSet.{0}) _⦋m⦌ ⟶ simSphere2.{0} _⦋m + 1⦌ ↦ φ τ)
            (simSphere2.cell.naturality (SimplexCategory.σ i).op)
          exact hnat.symm.trans hz
  · right; left; exact ⟨z, hz⟩

/-- Every `n`-simplex of `wallDominator` is either degenerate, in the image of `domInclMoore`,
or (when `n = 2`) one of the two sphere cells `SSet.yonedaEquiv (domSpherePt i).map`. -/
private lemma wallDominator_simplex_cases {n : ℕ} (σ : wallDominator _⦋n⦌) :
    (σ ∈ wallDominator.degenerate n) ∨
    (∃ τ : moore23 _⦋n⦌, domInclMoore.app (op ⦋n⦌) τ = σ) ∨
    (∃ (hn : n = 2) (i : Fin 2), σ = hn ▸ SSet.yonedaEquiv (domSpherePt i).map) := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋n⦌)
  have hcolim := isColimitOfPreserves ev
    (colimit.isColimit (span
      (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
      (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)))
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hcolim σ
  rcases j with _ | (_ | _)
  · right; left
    refine ⟨(Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase).app (op ⦋n⦌) z, ?_⟩
    have hw := congrArg (fun φ : _ ⟶ wallDominator _⦋n⦌ ↦ φ z)
      (NatTrans.congr_app (colimit.w (span
        (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
        (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)) WalkingSpan.Hom.snd) (op ⦋n⦌))
    exact hw.trans hz
  · obtain ⟨⟨i⟩, s, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (coproductIsCoproduct (fun _ : Fin 2 ↦ simSphere2.{0}))) z
    rcases simSphere2_simplex_cases s with hdeg | ⟨y, rfl⟩ | ⟨rfl, rfl⟩
    · left
      cases n with
      | zero => simp [SSet.degenerate_zero] at hdeg
      | succ m =>
        rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg ⊢
        obtain ⟨k, τ, rfl⟩ := hdeg
        refine ⟨k, (domInclSphere i).app (op ⦋m⦌) τ, ?_⟩
        have hnat := congrArg (fun φ : simSphere2.{0} _⦋m⦌ ⟶ wallDominator _⦋m + 1⦌ ↦ φ τ)
          ((domInclSphere i).naturality (SimplexCategory.σ k).op)
        exact hnat.symm.trans hz
    · right; left
      refine ⟨(SSet.const mooreBase : (Δ[0] : SSet.{0}) ⟶ moore23).app (op ⦋n⦌) y, ?_⟩
      have h1 := congrArg (fun φ : (Δ[0] : SSet.{0}) _⦋n⦌ ⟶ wallDominator _⦋n⦌ ↦ φ y)
        (NatTrans.congr_app (domInclSphere_pt i) (op ⦋n⦌))
      have h2 : domInclMoore.app (op ⦋n⦌) ((SSet.const mooreBase : (Δ[0] : SSet.{0}) ⟶ moore23).app (op ⦋n⦌) y) =
          (SSet.const domBase : (Δ[0] : SSet.{0}) ⟶ wallDominator).app (op ⦋n⦌) y :=
        congrArg (fun φ : (Δ[0] : SSet.{0}) _⦋n⦌ ⟶ wallDominator _⦋n⦌ ↦ φ y)
          (NatTrans.congr_app (SSet.const_comp mooreBase domInclMoore) (op ⦋n⦌))
      exact h2.trans (h1.symm.trans hz)
    · right; right
      refine ⟨rfl, i, ?_⟩
      rw [← hz]
      exact (SSet.yonedaEquiv_comp simSphere2.cell (domInclSphere i)).symm
  · right; left; exact ⟨z, hz⟩

/-- The `2`-simplex `SSet.yonedaEquiv (domSpherePt i).map` is nondegenerate, distinct from the
image of `domInclMoore`, and distinct for `i = 0` vs `i = 1`. -/
private lemma domSphere_nonDegenerate (i : Fin 2) :
    SSet.yonedaEquiv (domSpherePt i).map ∈ wallDominator.nonDegenerate 2 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  intro hdeg
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg
  obtain ⟨k, τ, hτ⟩ := hdeg
  have h1 := congrArg ((domProjSphere i).app (op ⦋2⦌)) hτ
  have hnat : (domProjSphere i).app (op ⦋2⦌) (wallDominator.σ k τ) =
      simSphere2.{0}.σ k ((domProjSphere i).app (op ⦋1⦌) τ) :=
    congrArg (fun φ : wallDominator _⦋1⦌ ⟶ simSphere2.{0} _⦋2⦌ ↦ φ τ)
      ((domProjSphere i).naturality (SimplexCategory.σ k).op)
  rw [hnat] at h1
  have hL : (domProjSphere i).app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt i).map) =
      SSet.yonedaEquiv simSphere2.cell.{0} := by
    rw [← SSet.yonedaEquiv_comp, domSpherePt, Category.assoc, domInclSphere_comp_projSphere]
    simp only [↓reduceIte, Category.comp_id]
  rw [hL] at h1
  -- `simSphere2.cell` is NOT degenerate because `simSphere2 _⦋1⦌` is a singleton (`pt`)!
  obtain ⟨y, hy⟩ := simSphere2_obj1_eq_const ((domProjSphere i).app (op ⦋1⦌) τ)
  rw [← hy] at h1
  have hpt : simSphere2.pt.app (op ⦋2⦌) ((Δ[0] : SSet.{0}).σ k y) =
      SSet.yonedaEquiv simSphere2.cell.{0} := by
    have hn := congrArg (fun φ : (Δ[0] : SSet.{0}) _⦋1⦌ ⟶ simSphere2.{0} _⦋2⦌ ↦ φ y)
      (simSphere2.pt.naturality (SimplexCategory.σ k).op)
    exact hn.trans h1
  -- Separate `cell` from `pt` using the pushout probe in `Type` at `op ⦋2⦌`!
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋2⦌)
  have hpush := (IsPushout.of_hasPushout (SSet.boundary.{0} 2).ι
    (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0}))).map ev
  let id2 : (Δ[2] : SSet.{0}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
  let probeL : (Δ[2] : SSet.{0}) _⦋2⦌ ⟶ Bool := TypeCat.ofHom fun x ↦ decide (x = id2)
  let probeR : (Δ[0] : SSet.{0}) _⦋2⦌ ⟶ Bool := TypeCat.ofHom fun _ ↦ false
  have hw : ev.map (SSet.boundary.{0} 2).ι ≫ probeL =
      ev.map (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{0})) ≫ probeR := by
    ext ⟨x, hx⟩
    change decide (x = id2) = false
    rw [decide_eq_false_iff_not]
    rintro rfl
    rw [SSet.mem_boundary_iff_notMem_range] at hx
    rcases hx with ⟨j, hj⟩
    exact hj ⟨j, rfl⟩
  let probe : simSphere2.{0} _⦋2⦌ ⟶ Bool := hpush.isColimit.desc (PushoutCocone.mk probeL probeR hw)
  have htrue : probe (SSet.yonedaEquiv simSphere2.cell.{0}) = true := by
    have hfac := congrArg (fun φ : (Δ[2] : SSet.{0}) _⦋2⦌ ⟶ Bool ↦ φ id2)
      (hpush.isColimit.fac (PushoutCocone.mk probeL probeR hw) WalkingSpan.left)
    exact hfac.trans (by change decide (id2 = id2) = true; simp)
  have hfalse : probe (simSphere2.pt.app (op ⦋2⦌) ((Δ[0] : SSet.{0}).σ k y)) = false := by
    exact congrArg (fun φ : (Δ[0] : SSet.{0}) _⦋2⦌ ⟶ Bool ↦ φ ((Δ[0] : SSet.{0}).σ k y))
      (hpush.isColimit.fac (PushoutCocone.mk probeL probeR hw) WalkingSpan.right)
  rw [hpt, htrue] at hfalse
  exact (by decide : true ≠ false) hfalse

private lemma domSphere_ne_moore (i : Fin 2) (τ : moore23 _⦋2⦌) :
    domInclMoore.app (op ⦋2⦌) τ ≠ SSet.yonedaEquiv (domSpherePt i).map := by
  intro h
  have h1 := congrArg ((domProjSphere i).app (op ⦋2⦌)) h
  have hL : (domProjSphere i).app (op ⦋2⦌) (domInclMoore.app (op ⦋2⦌) τ) =
      (SSet.const simSphere2.baseVertex : moore23 ⟶ simSphere2.{0}).app (op ⦋2⦌) τ :=
    congrArg (fun φ : moore23 _⦋2⦌ ⟶ simSphere2.{0} _⦋2⦌ ↦ φ τ)
      (NatTrans.congr_app (domInclMoore_comp_projSphere i) (op ⦋2⦌))
  have hR : (domProjSphere i).app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt i).map) =
      SSet.yonedaEquiv simSphere2.cell.{0} := by
    rw [← SSet.yonedaEquiv_comp, domSpherePt, Category.assoc, domInclSphere_comp_projSphere]
    simp only [↓reduceIte, Category.comp_id]
  rw [hL, hR] at h1
  have hdeg : (SSet.const simSphere2.baseVertex : moore23 ⟶ simSphere2.{0}).app (op ⦋2⦌) τ ∈
      simSphere2.{0}.degenerate 2 := by
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
    refine ⟨0, simSphere2.{0}.σ 0 simSphere2.baseVertex, ?_⟩
    have hσ2 : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.σ (0 : Fin 2)).op =
        (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op :=
      congrArg Quiver.Hom.op (simplex_hom_to_zero_eq _ _)
    change simSphere2.{0}.map (SimplexCategory.σ (0 : Fin 2)).op
        (simSphere2.{0}.map (SimplexCategory.σ (0 : Fin 1)).op simSphere2.baseVertex) =
      simSphere2.{0}.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op simSphere2.baseVertex
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hσ2]
  rw [h1] at hdeg
  have hnd := domSphere_nonDegenerate i
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hnd
  apply hnd
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg ⊢
  obtain ⟨k, s, hs⟩ := hdeg
  refine ⟨k, (domInclSphere i).app (op ⦋1⦌) s, ?_⟩
  have hnat : wallDominator.σ k ((domInclSphere i).app (op ⦋1⦌) s) =
      (domInclSphere i).app (op ⦋2⦌) (simSphere2.{0}.σ k s) :=
    (congrArg (fun φ : simSphere2.{0} _⦋1⦌ ⟶ wallDominator _⦋2⦌ ↦ φ s)
      ((domInclSphere i).naturality (SimplexCategory.σ k).op)).symm
  rw [hnat, hs]
  exact (SSet.yonedaEquiv_comp simSphere2.cell (domInclSphere i)).symm

private lemma domSphere_ne_other {i j : Fin 2} (hij : i ≠ j) :
    SSet.yonedaEquiv (domSpherePt i).map ≠ SSet.yonedaEquiv (domSpherePt j).map := by
  intro h
  have h1 := congrArg ((domProjSphere i).app (op ⦋2⦌)) h
  have hL : (domProjSphere i).app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt i).map) =
      SSet.yonedaEquiv simSphere2.cell.{0} := by
    rw [← SSet.yonedaEquiv_comp, domSpherePt, Category.assoc, domInclSphere_comp_projSphere]
    simp only [↓reduceIte, Category.comp_id]
  have hR : (domProjSphere i).app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt j).map) =
      (SSet.const simSphere2.baseVertex : (Δ[2] : SSet.{0}) ⟶ simSphere2.{0}).app (op ⦋2⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
    rw [← SSet.yonedaEquiv_comp, domSpherePt, Category.assoc, domInclSphere_comp_projSphere]
    simp only [hij.symm, ↓reduceIte, SSet.comp_const]
    rfl
  rw [hL, hR] at h1
  have hdeg : SSet.yonedaEquiv simSphere2.cell.{0} ∈ simSphere2.{0}.degenerate 2 := by
    rw [h1, SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
    refine ⟨0, simSphere2.{0}.σ 0 simSphere2.baseVertex, ?_⟩
    have hσ2 : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.σ (0 : Fin 2)).op =
        (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op :=
      congrArg Quiver.Hom.op (simplex_hom_to_zero_eq _ _)
    change simSphere2.{0}.map (SimplexCategory.σ (0 : Fin 2)).op
        (simSphere2.{0}.map (SimplexCategory.σ (0 : Fin 1)).op simSphere2.baseVertex) =
      simSphere2.{0}.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op simSphere2.baseVertex
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hσ2]
  have hnd := domSphere_nonDegenerate i
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hnd
  apply hnd
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg ⊢
  obtain ⟨k, s, hs⟩ := hdeg
  refine ⟨k, (domInclSphere i).app (op ⦋1⦌) s, ?_⟩
  have hnat : wallDominator.σ k ((domInclSphere i).app (op ⦋1⦌) s) =
      (domInclSphere i).app (op ⦋2⦌) (simSphere2.{0}.σ k s) :=
    (congrArg (fun φ : simSphere2.{0} _⦋1⦌ ⟶ wallDominator _⦋2⦌ ↦ φ s)
      ((domInclSphere i).naturality (SimplexCategory.σ k).op)).symm
  rw [hnat, hs]
  exact (SSet.yonedaEquiv_comp simSphere2.cell (domInclSphere i)).symm

/-- Direct chain map `coverNormalizedChainComplex mooreAlpha ⟶
coverNormalizedChainComplex wallDominatorAlpha` induced by `domInclMoore`. -/
private def domChainInclMoore :
    coverNormalizedChainComplex mooreAlpha ⟶ coverNormalizedChainComplex wallDominatorAlpha :=
  liftChainMap
    (SSet.normalizedChainComplexMap
      (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
      coeffInt.{0})
    (fun x ↦ by
      change ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) =
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

/-- Direct chain map `coverNormalizedChainComplex wallDominatorAlpha ⟶
coverNormalizedChainComplex mooreAlpha` induced by `domProjMoore`. -/
private def domChainProjMoore :
    coverNormalizedChainComplex wallDominatorAlpha ⟶ coverNormalizedChainComplex mooreAlpha :=
  liftChainMap
    (SSet.normalizedChainComplexMap
      (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl)
      coeffInt.{0})
    (fun x ↦ by
      change ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) =
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

private lemma domChainIncl_comp_proj :
    domChainInclMoore ≫ domChainProjMoore = 𝟙 (coverNormalizedChainComplex mooreAlpha) := by
  have hcov : simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha ≫
      simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl =
      𝟙 (simplicialCover mooreAlpha) := by
    ext d ⟨σ, g⟩
    refine Prod.ext ?_ rfl
    exact congrArg (fun φ : moore23.obj d ⟶ moore23.obj d ↦ φ σ)
      (NatTrans.congr_app domInclMoore_comp_proj d)
  have hmap_mor :
      SSet.normalizedChainComplexMap
        (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
        coeffInt.{0} ≫
      SSet.normalizedChainComplexMap
        (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl) coeffInt.{0} =
      𝟙 ((simplicialCover mooreAlpha).normalizedChainComplex coeffInt.{0}) := by
    change (SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _ ≫
      (SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _ = _
    rw [← Functor.map_comp, hcov]
    exact CategoryTheory.Functor.map_id _ _
  ext n x
  exact congrArg (fun ψ : (simplicialCover mooreAlpha).normalizedChainComplex coeffInt.{0} ⟶
      (simplicialCover mooreAlpha).normalizedChainComplex coeffInt.{0} ↦ ψ.f n x) hmap_mor

/-- The `i`-th sphere `2`-chain in `(coverNormalizedChainComplex wallDominatorAlpha).X 2`. -/
private def domSphereChain (i : Fin 2) :
    (coverNormalizedChainComplex wallDominatorAlpha).X 2 :=
  ptSimplexChain wallDominatorAlpha (domSpherePt i)

private lemma domSphereChain_cycle (i : Fin 2) :
    (coverNormalizedChainComplex wallDominatorAlpha).d 2 1 (domSphereChain i) = 0 :=
  ptSimplexChain_d_eq_zero wallDominatorAlpha (domSpherePt i)

private lemma domChainProjMoore_domSphereChain (i : Fin 2) :
    domChainProjMoore.f 2 (domSphereChain i) = 0 := by
  let pt2 : (simplicialCover wallDominatorAlpha) _⦋2⦌ :=
    (SSet.yonedaEquiv (domSpherePt i).map, (1 : C23))
  have hnat := congrArg (fun φ : coeffInt.{0} ⟶
      ((simplicialCover mooreAlpha).normalizedChainComplex coeffInt.{0}).X 2 ↦ φ (ULift.up 1))
    (SSet.ι_normalizedChainComplexMap_f
      (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl) coeffInt.{0} pt2)
  change ((simplicialCover wallDominatorAlpha).ιNormalizedChainComplex
    (R := coeffInt.{0}) pt2 ≫
    (SSet.normalizedChainComplexMap
      (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl) coeffInt.{0}).f 2)
      (ULift.up 1) = 0
  rw [hnat]
  have hdeg : (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl).app (op ⦋2⦌)
      pt2 ∈ (simplicialCover mooreAlpha).degenerate 2 := by
    rw [simplicialCover.mem_degenerate_iff]
    have h1 : domProjMoore.app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt i).map) =
        moore23.σ 0 (moore23.σ 0 mooreBase) := by
      rw [← SSet.yonedaEquiv_comp, domSpherePt, Category.assoc, domInclSphere_comp_proj,
        SSet.comp_const]
      have hσ2 : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.σ (0 : Fin 2)).op =
          (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op :=
        congrArg Quiver.Hom.op (simplex_hom_to_zero_eq _ _)
      change moore23.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op mooreBase =
        moore23.map (SimplexCategory.σ (0 : Fin 2)).op
          (moore23.map (SimplexCategory.σ (0 : Fin 1)).op mooreBase)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hσ2]
    change domProjMoore.app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt i).map) ∈ moore23.degenerate 2
    rw [h1, SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
    exact ⟨0, moore23.σ 0 mooreBase, rfl⟩
  rw [SSet.ιNormalizedChainComplex_eq_zero _ _ hdeg]
  rfl

/-- Evaluation of `coverNormalizedChainComplex_degreeEquiv` on a nondegenerate basis element. -/
private lemma coverNormalizedChainComplex_degreeEquiv_liftedSimplex {S : SSet.{0}} (α : S ⟶ BG C23) (n : ℕ)
    (p : (simplicialCover α).nonDegenerate n) (a : ℤ) :
    coverNormalizedChainComplex_degreeEquiv α n
      (show (coverNormalizedChainComplex α).X n from
        ((simplicialCover α).ιNormalizedChainComplex (R := coeffInt.{0}) p.1) (ULift.up a)) =
      Finsupp.single ⟨p.1.1, (simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2⟩
        (MonoidAlgebra.single p.1.2 a) := by
  exact coverNormalizedChainComplex_degreeEquiv_ι α n
    ⟨p.1.1, (simplicialCover.mem_nonDegenerate_iff α p.1).1 p.2⟩ p.1.2 a

/-- `C23Ring`-linear extraction of the two sphere coordinates from
`(coverNormalizedChainComplex wallDominatorAlpha).X 2`. -/
private def domExtractSpheres :
    (coverNormalizedChainComplex wallDominatorAlpha).X 2 →ₗ[C23Ring] (Fin 2 → C23Ring) :=
  let e := coverNormalizedChainComplex_degreeEquiv wallDominatorAlpha 2
  { toFun := fun x i ↦ e x ⟨SSet.yonedaEquiv (domSpherePt i).map, domSphere_nonDegenerate i⟩
    map_add' := fun x y ↦ by ext i; simp [map_add]
    map_smul' := fun r x ↦ by ext i; simp [map_smul] }

private lemma domExtractSpheres_domSphereChain (i j : Fin 2) :
    domExtractSpheres (domSphereChain i) j = if j = i then 1 else 0 := by
  classical
  dsimp only [domExtractSpheres, domSphereChain, ptSimplexChain]
  let E := simplicialCover wallDominatorAlpha
  let p : E.nonDegenerate 2 :=
    ⟨(SSet.yonedaEquiv (domSpherePt i).map, (1 : C23)),
      (simplicialCover.mem_nonDegenerate_iff _ _).2 (domSphere_nonDegenerate i)⟩
  have heval := coverNormalizedChainComplex_degreeEquiv_liftedSimplex wallDominatorAlpha 2 p 1
  change (coverNormalizedChainComplex_degreeEquiv wallDominatorAlpha 2
    (show (coverNormalizedChainComplex wallDominatorAlpha).X 2 from
      (E.ιNormalizedChainComplex (R := coeffInt.{0}) p.1) (ULift.up 1)))
    ⟨SSet.yonedaEquiv (domSpherePt j).map, domSphere_nonDegenerate j⟩ = if j = i then 1 else 0
  rw [heval, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact domSphere_ne_other (Ne.symm h2) (congrArg Subtype.val h1)
  · exfalso; subst h2; exact h1 rfl
  · rfl

private lemma domExtractSpheres_domChainInclMoore (x : (coverNormalizedChainComplex mooreAlpha).X 2) :
    domExtractSpheres (domChainInclMoore.f 2 x) = 0 := by
  classical
  let E_M := simplicialCover mooreAlpha
  let E_Y := simplicialCover wallDominatorAlpha
  have hcomp :
      (SSet.normalizedChainComplexMap
        (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
        coeffInt.{0}).f 2 ≫
        AddCommGrpCat.ofHom domExtractSpheres.toAddMonoidHom = 0 := by
    apply (E_M.isColimitCofanNormalizedChainComplex coeffInt.{0} 2).hom_ext
    rintro ⟨⟨⟨τ, g⟩, hnd⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a⟩
    have hnat := congrArg (fun φ : coeffInt.{0} ⟶
        (E_Y.normalizedChainComplex coeffInt.{0}).X 2 ↦ φ (ULift.up a))
      (SSet.ι_normalizedChainComplexMap_f
        (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
        coeffInt.{0} (show E_M _⦋2⦌ from (τ, g)))
    change domExtractSpheres
      (((SSet.normalizedChainComplexMap _ coeffInt.{0}).f 2)
        ((E_M.ιNormalizedChainComplex (R := coeffInt.{0}) (τ, g)) (ULift.up a))) = 0
    rw [show ((SSet.normalizedChainComplexMap _ coeffInt.{0}).f 2)
        ((E_M.ιNormalizedChainComplex (R := coeffInt.{0}) (τ, g)) (ULift.up a)) =
        (E_Y.ιNormalizedChainComplex (R := coeffInt.{0})
          (domInclMoore.app (op ⦋2⦌) τ, g)) (ULift.up a) from hnat]
    by_cases hndY : (domInclMoore.app (op ⦋2⦌) τ, g) ∈ E_Y.nonDegenerate 2
    · let p : E_Y.nonDegenerate 2 := ⟨(domInclMoore.app (op ⦋2⦌) τ, g), hndY⟩
      have heval := coverNormalizedChainComplex_degreeEquiv_liftedSimplex wallDominatorAlpha 2 p a
      funext i
      change (coverNormalizedChainComplex_degreeEquiv wallDominatorAlpha 2
        (show (coverNormalizedChainComplex wallDominatorAlpha).X 2 from
          (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) p.1) (ULift.up a)))
        ⟨SSet.yonedaEquiv (domSpherePt i).map, domSphere_nonDegenerate i⟩ = 0
      rw [heval, Finsupp.single_apply]
      exact ite_eq_right_iff.2 fun h ↦
        absurd (congrArg Subtype.val h) (domSphere_ne_moore i τ)
    · have hdegY : (show E_Y _⦋2⦌ from (domInclMoore.app (op ⦋2⦌) τ, g)) ∈ E_Y.degenerate 2 := by
        by_contra hnot
        exact hndY ((SSet.mem_nonDegenerate_iff_notMem_degenerate E_Y _).2 hnot)
      change domExtractSpheres
        ((E_Y.ιNormalizedChainComplex (R := coeffInt.{0})
          (show E_Y _⦋2⦌ from (domInclMoore.app (op ⦋2⦌) τ, g))) (ULift.up a)) = 0
      rw [SSet.ιNormalizedChainComplex_eq_zero _ _ hdegY]
      exact map_zero _
  exact congrArg (fun φ : (E_M.normalizedChainComplex coeffInt.{0}).X 2 ⟶
      AddCommGrpCat.of (Fin 2 → C23Ring) ↦ φ x) hcomp

/-- For `n ≠ 2`, `domChainInclMoore.f n` is bijective (inverse `domChainProjMoore.f n`). -/
private lemma domChain_split_ne_two {n : ℕ} (hn : n ≠ 2)
    (x : (coverNormalizedChainComplex wallDominatorAlpha).X n) :
    domChainInclMoore.f n (domChainProjMoore.f n x) = x := by
  let E_Y := simplicialCover wallDominatorAlpha
  let E_M := simplicialCover mooreAlpha
  have hcomp :
      (SSet.normalizedChainComplexMap
        (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl) coeffInt.{0}).f n ≫
      (SSet.normalizedChainComplexMap
        (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
        coeffInt.{0}).f n = 𝟙 _ := by
    apply (E_Y.isColimitCofanNormalizedChainComplex coeffInt.{0} n).hom_ext
    rintro ⟨⟨⟨σ, g⟩, hnd⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a⟩
    have hndσ : σ ∈ wallDominator.nonDegenerate n :=
      (simplicialCover.mem_nonDegenerate_iff wallDominatorAlpha (σ, g)).1 hnd
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hndσ
    rcases wallDominator_simplex_cases σ with hdeg | ⟨τ, rfl⟩ | ⟨rfl, _⟩
    · exact absurd hdeg hndσ
    · have h1 := congrArg (fun φ : coeffInt.{0} ⟶
          (E_M.normalizedChainComplex coeffInt.{0}).X n ↦ φ (ULift.up a))
        (SSet.ι_normalizedChainComplexMap_f
          (simplicialCoverMapOfEq domProjMoore wallDominatorAlpha mooreAlpha rfl)
          coeffInt.{0} (show E_Y _⦋n⦌ from (domInclMoore.app (op ⦋n⦌) τ, g)))
      have h2 := congrArg (fun φ : coeffInt.{0} ⟶
          (E_Y.normalizedChainComplex coeffInt.{0}).X n ↦ φ (ULift.up a))
        (SSet.ι_normalizedChainComplexMap_f
          (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
          coeffInt.{0} (show E_M _⦋n⦌ from (τ, g)))
      have hret : domProjMoore.app (op ⦋n⦌) (domInclMoore.app (op ⦋n⦌) τ) = τ :=
        congrArg (fun φ : moore23 _⦋n⦌ ⟶ moore23 _⦋n⦌ ↦ φ τ)
          (NatTrans.congr_app domInclMoore_comp_proj (op ⦋n⦌))
      change ((SSet.normalizedChainComplexMap _ coeffInt.{0}).f n)
        (((SSet.normalizedChainComplexMap _ coeffInt.{0}).f n)
          ((E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) (domInclMoore.app (op ⦋n⦌) τ, g))
            (ULift.up a))) =
        (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) (domInclMoore.app (op ⦋n⦌) τ, g))
          (ULift.up a)
      rw [show ((SSet.normalizedChainComplexMap _ coeffInt.{0}).f n)
          ((E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) (domInclMoore.app (op ⦋n⦌) τ, g))
            (ULift.up a)) =
          (E_M.ιNormalizedChainComplex (R := coeffInt.{0})
            (domProjMoore.app (op ⦋n⦌) (domInclMoore.app (op ⦋n⦌) τ), g)) (ULift.up a) from h1,
        hret]
      exact h2
    · exact absurd rfl hn
  exact congrArg (fun φ : (E_Y.normalizedChainComplex coeffInt.{0}).X n ⟶
      (E_Y.normalizedChainComplex coeffInt.{0}).X n ↦ φ x) hcomp

/-- Degree-2 decomposition of `(coverNormalizedChainComplex wallDominatorAlpha).X 2` into
`moore23` chains plus the free `C23Ring`-module on the two sphere chains. -/
private lemma domChain_split_two (x : (coverNormalizedChainComplex wallDominatorAlpha).X 2) :
    x = domChainInclMoore.f 2 (domChainProjMoore.f 2 x) +
      domExtractSpheres x 0 • domSphereChain 0 +
      domExtractSpheres x 1 • domSphereChain 1 := by
  let E_Y := simplicialCover wallDominatorAlpha
  let E_M := simplicialCover mooreAlpha
  let M := (coverNormalizedChainComplex wallDominatorAlpha).X 2
  let lhs : ((E_Y.normalizedChainComplex coeffInt.{0}).X 2) ⟶
      ((E_Y.normalizedChainComplex coeffInt.{0}).X 2) := 𝟙 _
  let rhsFun : M →+ M :=
    { toFun := fun y ↦ domChainInclMoore.f 2 (domChainProjMoore.f 2 y) +
        domExtractSpheres y 0 • domSphereChain 0 +
        domExtractSpheres y 1 • domSphereChain 1
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp only [map_add, Pi.add_apply, add_smul]
        abel }
  let rhs : ((E_Y.normalizedChainComplex coeffInt.{0}).X 2) ⟶
      ((E_Y.normalizedChainComplex coeffInt.{0}).X 2) :=
    AddCommGrpCat.ofHom rhsFun
  have heq : lhs = rhs := by
    apply (E_Y.isColimitCofanNormalizedChainComplex coeffInt.{0} 2).hom_ext
    rintro ⟨⟨⟨σ, g⟩, hnd⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨a⟩
    have hndσ : σ ∈ wallDominator.nonDegenerate 2 :=
      (simplicialCover.mem_nonDegenerate_iff wallDominatorAlpha (σ, g)).1 hnd
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hndσ
    let gen : M :=
      (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) (show E_Y _⦋2⦌ from (σ, g))) (ULift.up a)
    rcases wallDominator_simplex_cases σ with hdeg | ⟨τ, rfl⟩ | ⟨_, i, rfl⟩
    · exact absurd hdeg hndσ
    · -- Generator lies in `moore23`: `domChainInclMoore (domChainProjMoore gen) = gen` and `domExtractSpheres gen = 0`.
      let tg : E_M _⦋2⦌ := (τ, g)
      let xM : (coverNormalizedChainComplex mooreAlpha).X 2 :=
        (E_M.ιNormalizedChainComplex (R := coeffInt.{0}) tg) (ULift.up a)
      have hgen_eq : gen = domChainInclMoore.f 2 xM := by
        have h2 := congrArg (fun φ : coeffInt.{0} ⟶
            (E_Y.normalizedChainComplex coeffInt.{0}).X 2 ↦ φ (ULift.up a))
          (SSet.ι_normalizedChainComplexMap_f
            (simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha)
            coeffInt.{0} tg)
        exact h2.symm
      change gen = domChainInclMoore.f 2 (domChainProjMoore.f 2 gen) +
        domExtractSpheres gen 0 • domSphereChain 0 + domExtractSpheres gen 1 • domSphereChain 1
      rw [hgen_eq, domExtractSpheres_domChainInclMoore]
      have hcomp := congrArg (fun φ : (coverNormalizedChainComplex mooreAlpha).X 2 ⟶
          (coverNormalizedChainComplex mooreAlpha).X 2 ↦ φ xM)
        (HomologicalComplex.congr_hom domChainIncl_comp_proj 2)
      change domChainProjMoore.f 2 (domChainInclMoore.f 2 xM) = xM at hcomp
      rw [hcomp]
      simp
    · -- Generator is `(domSpherePt i, g)` with coefficient `a`: equals `MonoidAlgebra.single g a • domSphereChain i`!
      let sg : E_Y _⦋2⦌ := (SSet.yonedaEquiv (domSpherePt i).map, g)
      have hgen_smul : gen = MonoidAlgebra.single g a • domSphereChain i := by
        have hr : MonoidAlgebra.single g a = a • MonoidAlgebra.of ℤ C23 g := by
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hr, smul_assoc]
        let rhs_el : M := (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) sg) (ULift.up 1)
        have hact : MonoidAlgebra.of ℤ C23 g • domSphereChain i = rhs_el := by
          have h1 : (SSet.normalizedChainComplexMap (simplicialCover.mulLeft wallDominatorAlpha 1)
              coeffInt.{0}).f 2 = 𝟙 _ := by
            have h : simplicialCover.mulLeft wallDominatorAlpha 1 = 𝟙 _ := by
              ext d ⟨σ, h⟩; exact Prod.ext rfl (one_mul h)
            change ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _).f 2 = _
            rw [h, CategoryTheory.Functor.map_id]; rfl
          have hmul : ∀ g₁ g₂ : C23,
              (SSet.normalizedChainComplexMap (simplicialCover.mulLeft wallDominatorAlpha (g₁ * g₂))
                coeffInt.{0}).f 2 =
              (SSet.normalizedChainComplexMap (simplicialCover.mulLeft wallDominatorAlpha g₂)
                coeffInt.{0}).f 2 ≫
              (SSet.normalizedChainComplexMap (simplicialCover.mulLeft wallDominatorAlpha g₁)
                coeffInt.{0}).f 2 := fun g₁ g₂ ↦ by
            have h : simplicialCover.mulLeft wallDominatorAlpha (g₁ * g₂) =
                simplicialCover.mulLeft wallDominatorAlpha g₂ ≫
                simplicialCover.mulLeft wallDominatorAlpha g₁ := by
              ext d ⟨σ, h⟩; exact Prod.ext rfl (mul_assoc g₁ g₂ h)
            change ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _).f 2 = _
            rw [h, Functor.map_comp]; rfl
          erw [moduleOfGroupAction_of_smul (h1 := h1) (hmul := hmul)]
          have hnat := congrArg (fun φ : coeffInt.{0} ⟶
              (E_Y.normalizedChainComplex coeffInt.{0}).X 2 ↦ φ (ULift.up 1))
            (SSet.ι_normalizedChainComplexMap_f (simplicialCover.mulLeft wallDominatorAlpha g)
              coeffInt.{0} (show E_Y _⦋2⦌ from (SSet.yonedaEquiv (domSpherePt i).map, (1 : C23))))
          have hpt : (simplicialCover.mulLeft wallDominatorAlpha g).app (op ⦋2⦌)
              (show E_Y _⦋2⦌ from (SSet.yonedaEquiv (domSpherePt i).map, (1 : C23))) = sg :=
            Prod.ext rfl (mul_one g)
          rw [hpt] at hnat
          exact hnat
        rw [hact]
        have hz : (a • (ULift.up 1 : coeffInt.{0})) = ULift.up a := by
          apply ULift.ext; change a • (1 : ℤ) = a; simp
        change (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) sg) (ULift.up a) =
          a • (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) sg) (ULift.up 1)
        rw [← hz]
        exact map_zsmul (E_Y.ιNormalizedChainComplex (R := coeffInt.{0}) sg).hom a (ULift.up 1)
      change gen = domChainInclMoore.f 2 (domChainProjMoore.f 2 gen) +
        domExtractSpheres gen 0 • domSphereChain 0 + domExtractSpheres gen 1 • domSphereChain 1
      rw [hgen_smul, map_smul, domChainProjMoore_domSphereChain, smul_zero, map_zero, zero_add,
        map_smul, Pi.smul_apply, Pi.smul_apply,
        domExtractSpheres_domSphereChain i 0, domExtractSpheres_domSphereChain i 1]
      fin_cases i <;> simp
  exact congrArg (fun φ : (E_Y.normalizedChainComplex coeffInt.{0}).X 2 ⟶
      (E_Y.normalizedChainComplex coeffInt.{0}).X 2 ↦ φ x) heq

end WallDominator

/-! ### Part 4: Fibrant replacement, strict homotopy idempotent, and `wallCounterexample` -/

section CounterexampleConstruction

/-- Factor `wallDominatorAlpha : wallDominator ⟶ BG C23` into an anodyne extension followed by
a Kan fibration. -/
private def wallFact :=
  MorphismProperty.factorizationData
    SSet.modelCategoryQuillen.J.rlp.llp
    SSet.modelCategoryQuillen.J.rlp
    wallDominatorAlpha

/-- The fibrant replacement `Z` of `wallDominator` over `BG C23`. -/
def wallZ : SSet.{0} := wallFact.Z

/-- The anodyne extension `wallDominator ⟶ wallZ`. -/
def wallEta : wallDominator ⟶ wallZ := wallFact.i

/-- The Kan fibration `wallZ ⟶ BG C23`. -/
def wallAlphaZ : wallZ ⟶ BG C23 := wallFact.p

@[reassoc (attr := simp)]
lemma wallEta_comp_alphaZ : wallEta ≫ wallAlphaZ = wallDominatorAlpha := wallFact.fac

lemma anodyneExtensions_wallEta : SSet.anodyneExtensions wallEta := by
  rw [SSet.anodyneExtensions_eq_llp_rlp]
  exact wallFact.hi

instance fibration_wallAlphaZ : Fibration wallAlphaZ :=
  (HomotopicalAlgebra.fibration_iff wallAlphaZ).2 wallFact.hp

instance kanComplex_wallZ : wallZ.KanComplex :=
  isFibrant_of_fibration wallAlphaZ

instance wallZ_pathConnected : PathConnectedSpace |wallZ| := by
  have hw : IsWeakHomotopyEquivalence (toTop.map wallEta).hom :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions anodyneExtensions_wallEta
  have hjoin : ∀ y : |wallZ|, Joined (toTop.map wallEta (toTopVertex domBase)) y := by
    intro y
    obtain ⟨a, ha⟩ := hw.1.surjective (ZerothHomotopy.mk y)
    induction a with
    | mk x =>
      have hjoin0 : Joined (toTopVertex domBase) x := PathConnectedSpace.joined _ _
      obtain ⟨γ⟩ := hjoin0
      have h1 : Joined (toTop.map wallEta (toTopVertex domBase)) (toTop.map wallEta x) :=
        ⟨γ.map (toTop.map wallEta).hom.continuous⟩
      have h2 : Joined (toTop.map wallEta x) y := Quotient.exact ha
      exact h1.trans h2
  exact ⟨⟨toTop.map wallEta (toTopVertex domBase)⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩

/-- Basepoint of `wallZ`. -/
abbrev wallZBase : wallZ _⦋0⦌ := (domInclMoore ≫ wallEta).app (op ⦋0⦌) mooreBase

/-- Generator loop in `wallZ`. -/
def wallZLoop : wallZ.PtSimplex 1 wallZBase :=
  mooreLoop.pushforward' (domInclMoore ≫ wallEta) wallZBase rfl

/-- The two sphere classes in `wallZ`. -/
def wallZSphere (i : Fin 2) : wallZ.PtSimplex 2 wallZBase :=
  (domSpherePt i).pushforward' wallEta wallZBase rfl

/-- Group homomorphism `wallRho : C23 →* π₁(wallZ, wallZBase)` sending `1 ∈ ZMod 23` to
`mk wallZLoop`. -/
def wallRho : C23 →* SimplicialHomotopyGroup wallZ 1 wallZBase where
  toFun g := (SimplicialHomotopyGroup.mk wallZLoop) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    let a := Multiplicative.toAdd g₁
    let b := Multiplicative.toAdd g₂
    have h23 : (SimplicialHomotopyGroup.mk wallZLoop) ^ 23 = 1 :=
      moore23_loop_pow_23 (domInclMoore ≫ wallEta)
    have hmod : ∀ n : ℕ, (SimplicialHomotopyGroup.mk wallZLoop) ^ (n % 23) =
        (SimplicialHomotopyGroup.mk wallZLoop) ^ n := by
      intro n
      have hdiv := Nat.div_add_mod n 23
      conv_rhs => rw [← hdiv, pow_add, pow_mul, h23, one_pow, one_mul]
    change (SimplicialHomotopyGroup.mk wallZLoop) ^ (a + b).val =
      (SimplicialHomotopyGroup.mk wallZLoop) ^ a.val *
      (SimplicialHomotopyGroup.mk wallZLoop) ^ b.val
    rw [← pow_add, ZMod.val_add, hmod]

lemma wallRho_edgeLabel (g : C23) (γ : wallZ.PtSimplex 1 wallZBase)
    (hγ : SimplicialHomotopyGroup.mk γ = wallRho g) :
    edgeLabel wallAlphaZ γ.map = g := by
  have h1 : edgeLabel wallAlphaZ wallZLoop.map = Multiplicative.ofAdd (1 : ZMod 23) := by
    have hcomp : wallZLoop.map ≫ wallAlphaZ = mooreLoop.map ≫ mooreAlpha := by
      change (mooreLoop.map ≫ domInclMoore ≫ wallEta) ≫ wallAlphaZ = mooreLoop.map ≫ mooreAlpha
      rw [Category.assoc, Category.assoc, wallEta_comp_alphaZ, domInclMoore_alpha]
    unfold edgeLabel
    rw [hcomp]
    exact edgeLabel_mooreLoop
  have hpow : ∀ (n : ℕ) (δ : wallZ.PtSimplex 1 wallZBase),
      SimplicialHomotopyGroup.mk δ = (SimplicialHomotopyGroup.mk wallZLoop) ^ n →
      edgeLabel wallAlphaZ δ.map = (Multiplicative.ofAdd (1 : ZMod 23)) ^ n := by
    intro n
    induction n with
    | zero =>
      intro δ hδ
      rw [pow_zero] at hδ ⊢
      have hconst : SimplicialHomotopyGroup.mk (RelativeMorphism.const : wallZ.PtSimplex 1 wallZBase) =
          1 := rfl
      rw [edgeLabel_eq_of_mk_eq wallAlphaZ (hδ.trans hconst.symm)]
      have hdeg : wallAlphaZ.app (op ⦋1⦌) (wallZ.σ 0 wallZBase) =
          (BG C23).map (SimplexCategory.σ (0 : Fin 1)).op (wallAlphaZ.app (op ⦋0⦌) wallZBase) :=
        congrArg (fun φ : wallZ _⦋0⦌ ⟶ (BG C23) _⦋1⦌ ↦ φ wallZBase)
          (wallAlphaZ.naturality (SimplexCategory.σ (0 : Fin 1)).op)
      have hc1 : (RelativeMorphism.const : wallZ.PtSimplex 1 wallZBase).map.app (op ⦋1⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = wallZ.σ 0 wallZBase := by
        have hconst_σ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
          simplex_hom_to_zero_eq _ _
        change wallZ.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op wallZBase =
          wallZ.map (SimplexCategory.σ (0 : Fin 1)).op wallZBase
        rw [hconst_σ]
      have hval : ((RelativeMorphism.const : wallZ.PtSimplex 1 wallZBase).map ≫ wallAlphaZ).app
          (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (BG C23).map (SimplexCategory.σ (0 : Fin 1)).op (wallAlphaZ.app (op ⦋0⦌) wallZBase) :=
        (congrArg (wallAlphaZ.app (op ⦋1⦌)) hc1).trans hdeg
      exact (congrArg ComposableArrows.hom hval).trans ((wallAlphaZ.app (op ⦋0⦌) wallZBase).map_id 0)
    | succ n ih =>
      intro δ hδ
      obtain ⟨δn, hδn⟩ := SimplicialHomotopyGroup.mk_surjective
        ((SimplicialHomotopyGroup.mk wallZLoop) ^ n)
      have hmul := SimplicialHomotopyGroup.mulStruct δn wallZLoop (Fin.last 0)
      have heq : SimplicialHomotopyGroup.mk δ =
          SimplicialHomotopyGroup.mk (SimplicialHomotopyGroup.mulSimplex δn wallZLoop (Fin.last 0)) := by
        rw [hδ, pow_succ, ← hδn]
        exact (SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct hmul).symm
      rw [edgeLabel_eq_of_mk_eq wallAlphaZ heq, edgeLabel_mul_of_mulStruct wallAlphaZ hmul,
        ih δn hδn, h1, pow_succ]
  rw [hpow (Multiplicative.toAdd g).val γ hγ]
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Target homotopy classes in `π₂(wallZ, wallZBase)` realizing the rows of `c23Idempotent`. -/
private def wallTargetClass (i : Fin 2) : SimplicialHomotopyGroup wallZ 2 wallZBase :=
  letI : Module C23Ring (Additive (SimplicialHomotopyGroup wallZ 2 wallZBase)) :=
    moduleOfPi1Action wallRho
  Additive.toMul
    (c23Idempotent i 0 • Additive.ofMul (SimplicialHomotopyGroup.mk (wallZSphere 0)) +
     c23Idempotent i 1 • Additive.ofMul (SimplicialHomotopyGroup.mk (wallZSphere 1)))

/-- Chosen pointed `2`-simplices representing `wallTargetClass i`. -/
private def wallTargetSimplex (i : Fin 2) : wallZ.PtSimplex 2 wallZBase :=
  (SimplicialHomotopyGroup.mk_surjective (wallTargetClass i)).choose

private lemma wallTargetSimplex_mk (i : Fin 2) :
    SimplicialHomotopyGroup.mk (wallTargetSimplex i) = wallTargetClass i :=
  (SimplicialHomotopyGroup.mk_surjective (wallTargetClass i)).choose_spec

/-- Preliminary map `g₀ : wallDominator ⟶ wallZ` fixing `moore23` and acting by `c23Idempotent`
on the two `2`-spheres. -/
private def wallEndo0 : wallDominator ⟶ wallZ :=
  domDesc (domInclMoore ≫ wallEta) wallTargetSimplex

private lemma wallEndo0_alpha : wallEndo0 ≫ wallAlphaZ = wallDominatorAlpha := by
  dsimp only [wallEndo0]
  apply pushout.hom_ext
  · apply Sigma.hom_ext; intro i
    change domInclSphere i ≫ domDesc _ _ ≫ wallAlphaZ = domInclSphere i ≫ wallDominatorAlpha
    rw [← Category.assoc, domInclSphere_desc, domInclSphere_alpha]
    exact simSphere2.hom_BG_eq_const _
  · change domInclMoore ≫ domDesc _ _ ≫ wallAlphaZ = domInclMoore ≫ wallDominatorAlpha
    rw [← Category.assoc, domInclMoore_desc, Category.assoc, wallEta_comp_alphaZ]

/-- Lifting `wallEndo0` along anodyne `wallEta` against the Kan fibration `wallAlphaZ` yields a
strict endomorphism `wallEndo : wallZ ⟶ wallZ` over `wallAlphaZ`. -/
private def wallEndoLift :=
  ((anodyneExtensions_wallEta wallAlphaZ (HomotopicalAlgebra.mem_fibrations wallAlphaZ)).sq_hasLift
    (CommSq.mk (show wallEndo0 ≫ wallAlphaZ = wallEta ≫ wallAlphaZ by
      rw [wallEndo0_alpha, wallEta_comp_alphaZ]))).exists_lift.some

/-- The pointed homotopy idempotent `wallEndo : wallZ ⟶ wallZ` strictly over `wallAlphaZ`. -/
def wallEndo : wallZ ⟶ wallZ := wallEndoLift.l

@[reassoc (attr := simp)]
private lemma wallEta_comp_wallEndo : wallEta ≫ wallEndo = wallEndo0 := wallEndoLift.fac_left

@[reassoc (attr := simp)]
lemma wallEndo_comp_alphaZ : wallEndo ≫ wallAlphaZ = wallAlphaZ := wallEndoLift.fac_right

lemma wallEndo_base : wallEndo.app (op ⦋0⦌) wallZBase = wallZBase := by
  have h := congrArg (fun φ : wallDominator _⦋0⦌ ⟶ wallZ _⦋0⦌ ↦ φ domBase)
    (NatTrans.congr_app wallEta_comp_wallEndo (op ⦋0⦌))
  change wallEndo.app (op ⦋0⦌) wallZBase = wallEndo0.app (op ⦋0⦌) domBase at h
  rw [h]
  exact congrArg (fun φ : moore23 _⦋0⦌ ⟶ wallZ _⦋0⦌ ↦ φ mooreBase)
    (NatTrans.congr_app (domInclMoore_desc (domInclMoore ≫ wallEta) wallTargetSimplex) (op ⦋0⦌))

/-- `wallEndo` fixes `wallZLoop`, hence induces the identity on `wallRho`. -/
private lemma wallEndo_map_wallRho (x : C23) :
    SimplicialHomotopyGroup.map wallEndo wallZBase wallEndo_base (wallRho x) = wallRho x := by
  have hloop : wallZLoop.pushforward' wallEndo wallZBase wallEndo_base = wallZLoop := by
    apply RelativeMorphism.ext
    change (mooreLoop.map ≫ domInclMoore ≫ wallEta) ≫ wallEndo =
      mooreLoop.map ≫ domInclMoore ≫ wallEta
    rw [Category.assoc, Category.assoc, wallEta_comp_wallEndo, wallEndo0, domInclMoore_desc]
  have hgen : SimplicialHomotopyGroup.mapMonoidHom wallEndo wallZBase wallEndo_base
      (SimplicialHomotopyGroup.mk wallZLoop) = SimplicialHomotopyGroup.mk wallZLoop := by
    change SimplicialHomotopyGroup.map wallEndo wallZBase wallEndo_base
      (SimplicialHomotopyGroup.mk wallZLoop) = SimplicialHomotopyGroup.mk wallZLoop
    rw [SimplicialHomotopyGroup.map_mk, hloop]
  change SimplicialHomotopyGroup.mapMonoidHom wallEndo wallZBase wallEndo_base
      ((SimplicialHomotopyGroup.mk wallZLoop) ^ (Multiplicative.toAdd x).val) =
    (SimplicialHomotopyGroup.mk wallZLoop) ^ (Multiplicative.toAdd x).val
  rw [map_pow, hgen]

/-- `wallEndo` is `C23Ring`-linear on `Additive (π₂(wallZ, wallZBase))` and idempotent on
`wallTargetSimplex i`. -/
private lemma wallEndo_map_targetSimplex (i : Fin 2) :
    SimplicialHomotopyGroup.mk ((wallTargetSimplex i).pushforward' wallEndo wallZBase wallEndo_base) =
      SimplicialHomotopyGroup.mk (wallTargetSimplex i) := by
  let _ : Module C23Ring (Additive (SimplicialHomotopyGroup wallZ 2 wallZBase)) :=
    moduleOfPi1Action wallRho
  let M := Additive (SimplicialHomotopyGroup wallZ 2 wallZBase)
  let endoHom := SimplicialHomotopyGroup.mapMonoidHom (n := 1) wallEndo wallZBase wallEndo_base
  let Φ : M →ₗ[C23Ring] M :=
    { toFun := fun a ↦ Additive.ofMul (endoHom (Additive.toMul a))
      map_add' := fun a b ↦ by
        rw [toMul_add, map_mul, ofMul_mul]
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          have ha : a = Additive.ofMul (Additive.toMul a) := rfl
          conv_lhs => rw [ha, moduleOfPi1Action_of_smul]
          rw [moduleOfPi1Action_of_smul]
          change Additive.ofMul (SimplicialHomotopyGroup.map wallEndo wallZBase wallEndo_base
            (pi1Action (wallRho g) (Additive.toMul a))) = _
          rw [pi1Action_map, wallEndo_map_wallRho]
          rfl
        | add r₁ r₂ ih₁ ih₂ =>
          rw [add_smul, add_smul, toMul_add, map_mul, ofMul_mul]
          exact congrArg₂ (· + ·) ih₁ ih₂
        | smul c r ih =>
          rw [smul_assoc, smul_assoc]
          let fAdd : M →+ M :=
            { toFun := fun b ↦ Additive.ofMul (endoHom (Additive.toMul b))
              map_zero' := by rw [toMul_zero, map_one, ofMul_one]
              map_add' := fun b₁ b₂ ↦ by rw [toMul_add, map_mul, ofMul_mul] }
          exact (map_zsmul fAdd c _).trans (congrArg (c • ·) ih) }
  let s : Fin 2 → M := fun j ↦ Additive.ofMul (SimplicialHomotopyGroup.mk (wallZSphere j))
  have hΦs : ∀ j : Fin 2, Φ (s j) = c23Idempotent j 0 • s 0 + c23Idempotent j 1 • s 1 := by
    intro j
    have hpush : (wallZSphere j).pushforward' wallEndo wallZBase wallEndo_base =
        wallTargetSimplex j := by
      apply RelativeMorphism.ext
      change (simSphere2.cell ≫ domInclSphere j ≫ wallEta) ≫ wallEndo = (wallTargetSimplex j).map
      rw [Category.assoc, Category.assoc, wallEta_comp_wallEndo, wallEndo0, domInclSphere_desc,
        simSphere2.cell_desc]
    change Additive.ofMul (SimplicialHomotopyGroup.map wallEndo wallZBase wallEndo_base
      (SimplicialHomotopyGroup.mk (wallZSphere j))) = _
    rw [SimplicialHomotopyGroup.map_mk, hpush, wallTargetSimplex_mk]
    rfl
  rw [← SimplicialHomotopyGroup.map_mk, wallTargetSimplex_mk]
  change Additive.toMul (Φ (c23Idempotent i 0 • s 0 + c23Idempotent i 1 • s 1)) =
    Additive.toMul (c23Idempotent i 0 • s 0 + c23Idempotent i 1 • s 1)
  congr 1
  rw [map_add, map_smul, map_smul, hΦs 0, hΦs 1, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  have hsq : ∀ j : Fin 2, c23Idempotent i 0 * c23Idempotent 0 j +
      c23Idempotent i 1 * c23Idempotent 1 j = c23Idempotent i j := fun j ↦ by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) C23Ring ↦ A i j) c23Idempotent_sq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  calc (c23Idempotent i 0 * c23Idempotent 0 0) • s 0 + (c23Idempotent i 0 * c23Idempotent 0 1) • s 1 +
        ((c23Idempotent i 1 * c23Idempotent 1 0) • s 0 + (c23Idempotent i 1 * c23Idempotent 1 1) • s 1)
      = (c23Idempotent i 0 * c23Idempotent 0 0 + c23Idempotent i 1 * c23Idempotent 1 0) • s 0 +
        (c23Idempotent i 0 * c23Idempotent 0 1 + c23Idempotent i 1 * c23Idempotent 1 1) • s 1 := by
        rw [add_smul, add_smul]; abel
    _ = c23Idempotent i 0 • s 0 + c23Idempotent i 1 • s 1 := by rw [hsq 0, hsq 1]

/-- Pointed homotopy `wallEndo0 ≃ wallEndo0 ≫ wallEndo` strictly over `wallAlphaZ`. -/
private def wallEndo0Homotopy : SSet.Homotopy wallEndo0 (wallEndo0 ≫ wallEndo) := by
  have hcomp_desc : wallEndo0 ≫ wallEndo =
      domDesc (domInclMoore ≫ wallEta)
        (fun i ↦ (wallTargetSimplex i).pushforward' wallEndo wallZBase wallEndo_base) := by
    dsimp only [wallEndo0]
    apply pushout.hom_ext
    · apply Sigma.hom_ext; intro i
      change domInclSphere i ≫ domDesc _ _ ≫ wallEndo = domInclSphere i ≫ domDesc _ _
      rw [← Category.assoc, domInclSphere_desc, domInclSphere_desc]
      exact simSphere2.desc_comp (wallTargetSimplex i) wallEndo wallEndo_base
    · change domInclMoore ≫ domDesc _ _ ≫ wallEndo = domInclMoore ≫ domDesc _ _
      rw [← Category.assoc, domInclMoore_desc, domInclMoore_desc, Category.assoc,
        wallEta_comp_wallEndo, wallEndo0, domInclMoore_desc]
  have hrel : ∀ i : Fin 2,
      Nonempty (RelativeMorphism.Homotopy (wallTargetSimplex i)
        ((wallTargetSimplex i).pushforward' wallEndo wallZBase wallEndo_base)) := fun i ↦
    nonempty_relativeHomotopy_of_mk_eq (wallEndo_map_targetSimplex i).symm
  let H0 := domHomotopyDesc (domInclMoore ≫ wallEta) (fun i ↦ (hrel i).some)
  exact
    { h := H0.h
      h₀ := H0.h₀
      h₁ := H0.h₁.trans hcomp_desc.symm
      rel := H0.rel }

private lemma wallEndo0Homotopy_alpha :
    wallEndo0Homotopy.h ≫ wallAlphaZ = fst wallDominator Δ[1] ≫ wallEta ≫ wallEndo ≫ wallAlphaZ := by
  let hP := (IsPushout.of_hasPushout
    (sigmaMap fun _ : Fin 2 ↦ simSphere2.pt.{0})
    (Sigma.desc fun _ : Fin 2 ↦ SSet.const mooreBase)).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
  let hCopS := isColimitOfPreserves (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
    (coproductIsCoproduct (fun _ : Fin 2 ↦ simSphere2.{0}))
  rw [wallEndo_comp_alphaZ, wallEta_comp_alphaZ]
  dsimp only [wallEndo0Homotopy]
  apply hP.hom_ext
  · apply hCopS.hom_ext
    rintro ⟨i⟩
    change (domInclSphere i ▷ Δ[1]) ≫ (domHomotopyDesc _ _).h ≫ wallAlphaZ =
      (domInclSphere i ▷ Δ[1]) ≫ fst wallDominator Δ[1] ≫ wallDominatorAlpha
    rw [← Category.assoc, domHomotopyDesc_sphere, ← Category.assoc, whiskerRight_fst,
      Category.assoc, domInclSphere_alpha, SSet.comp_const]
    apply simSphere2.prod_hom_BG_eq_const
    rw [← Category.assoc, simSphere2.homotopyOfRelative_pt, SSet.const_comp]
    have hv : wallAlphaZ.app (op ⦋0⦌) wallZBase = simSphere2.bgVertex C23 :=
      ComposableArrows.ext₀ rfl
    rw [hv]
  · change (domInclMoore ▷ Δ[1]) ≫ (domHomotopyDesc _ _).h ≫ wallAlphaZ =
      (domInclMoore ▷ Δ[1]) ≫ fst wallDominator Δ[1] ≫ wallDominatorAlpha
    rw [← Category.assoc, domHomotopyDesc_moore, Category.assoc, Category.assoc,
      wallEta_comp_alphaZ, domInclMoore_alpha, ← Category.assoc, whiskerRight_fst, Category.assoc,
      domInclMoore_alpha]

/-- Existence of the pointed homotopy `wallEndo ≃ wallEndo ≫ wallEndo` strictly over `wallAlphaZ`. -/
private lemma exists_wallEndoHomotopy :
    ∃ H : SSet.Homotopy wallEndo (wallEndo ≫ wallEndo),
      (wallEta ▷ (Δ[1] : SSet.{0})) ≫ H.h = wallEndo0Homotopy.h ∧
      H.h ≫ wallAlphaZ = fst wallZ Δ[1] ≫ wallAlphaZ := by
  let H0' : SSet.Homotopy (wallEta ≫ wallEndo) (wallEta ≫ wallEndo ≫ wallEndo) :=
    { h := wallEndo0Homotopy.h
      h₀ := wallEndo0Homotopy.h₀.trans wallEta_comp_wallEndo.symm
      h₁ := wallEndo0Homotopy.h₁.trans (by rw [← Category.assoc, wallEta_comp_wallEndo]; rfl)
      rel := wallEndo0Homotopy.rel }
  obtain ⟨H, hH1, hH2⟩ := exists_homotopy_extend_anodyne_over wallEta anodyneExtensions_wallEta
    wallAlphaZ H0' (by rw [Category.assoc, wallEndo_comp_alphaZ, wallEndo_comp_alphaZ])
    wallEndo0Homotopy_alpha
  rw [wallEndo_comp_alphaZ] at hH2
  exact ⟨H, hH1, hH2⟩

/-- Pointed homotopy `wallEndo ≃ wallEndo ≫ wallEndo` strictly over `wallAlphaZ`. -/
def wallEndoHomotopy : SSet.Homotopy wallEndo (wallEndo ≫ wallEndo) :=
  exists_wallEndoHomotopy.choose

private lemma wallEndoHomotopy_eta :
    (wallEta ▷ (Δ[1] : SSet.{0})) ≫ wallEndoHomotopy.h = wallEndo0Homotopy.h :=
  exists_wallEndoHomotopy.choose_spec.1

lemma wallEndoHomotopy_alpha :
    wallEndoHomotopy.h ≫ wallAlphaZ = fst wallZ Δ[1] ≫ wallAlphaZ :=
  exists_wallEndoHomotopy.choose_spec.2

lemma wallEndoHomotopy_base :
    ((SSet.const wallZBase : (Δ[0] : SSet.{0}) ⟶ wallZ) ▷ (Δ[1] : SSet.{0})) ≫
      wallEndoHomotopy.h = SSet.const wallZBase := by
  have hbase : (SSet.const wallZBase : (Δ[0] : SSet.{0}) ⟶ wallZ) =
      SSet.const mooreBase ≫ domInclMoore ≫ wallEta :=
    (SSet.const_comp mooreBase (domInclMoore ≫ wallEta)).symm
  rw [hbase, MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    Category.assoc, Category.assoc, wallEndoHomotopy_eta]
  dsimp only [wallEndo0Homotopy]
  rw [domHomotopyDesc_moore, ← Category.assoc, whiskerRight_fst, Category.assoc, SSet.const_comp,
    SSet.comp_const]

/-- **The compact non-finite Kan complex** `wallCounterexample : KanCat.{0}`: the raw mapping
telescope of `wallEndo : wallZ ⟶ wallZ`. -/
abbrev wallCounterexample : KanCat.{0} :=
  ⟨rawTelescope wallEndo, kanComplex_rawTelescope wallEndo⟩

instance kanComplex_wallCounterexample : wallCounterexample.obj.KanComplex :=
  wallCounterexample.property

/-- The classifying map `wallCounterexample.obj ⟶ BG C23`. -/
abbrev wallAlpha : wallCounterexample.obj ⟶ BG C23 :=
  rawTelescopeAlpha wallEndo wallAlphaZ wallEndo_comp_alphaZ

/-- `wallCounterexample` is a compact object of the ∞-category of spaces. -/
theorem isCompactObject_wallCounterexample :
    IsCompactObject.{1, 0} (spaces.ofKan wallCounterexample) := by
  rw [isCompactObject_spaces_iff]
  refine ⟨wallDominator, inferInstance, ?_⟩
  change Nonempty (Retract (toKanHomotopyCategory.obj (rawTelescope wallEndo))
    (toKanHomotopyCategory.obj wallDominator))
  obtain ⟨rZ⟩ := retract_rawTelescope_of_pointedIdempotent wallEndo wallEndo_base
    wallEndoHomotopy wallEndoHomotopy_base
  have : IsIso (toKanHomotopyCategory.map wallEta) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions anodyneExtensions_wallEta
  let e := asIso (toKanHomotopyCategory.map wallEta)
  exact ⟨{
    i := rZ.i ≫ e.inv
    r := e.hom ≫ rZ.r
    retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact rZ.retract }⟩

end CounterexampleConstruction

/-! ### Part 5: Wall obstruction chain complex, quasi-isomorphism, and non-finiteness -/

section NonFiniteness

/-- Auxiliary degree-wise summand: `c23ProjectiveModule` in degree `2` and `PUnit` elsewhere. -/
private def projSummand (n : ℕ) : ModuleCat.{0} C23Ring :=
  match n with
  | 2 => ModuleCat.of C23Ring c23ProjectiveModule.carrier
  | _ => ModuleCat.of C23Ring PUnit

/-- Degree-`n` module of `wallObstructionComplex`. -/
private abbrev wallObsX (n : ℕ) : ModuleCat.{0} C23Ring :=
  ModuleCat.of C23Ring ((coverNormalizedChainComplex mooreAlpha).X n × projSummand n)

/-- The bounded finitely generated projective `ℤ[C₂₃]`-module chain complex
`coverNormalizedChainComplex mooreAlpha ⊕ singleComplex 2 c23ProjectiveModule`. -/
def wallObstructionComplex : ChainComplex (ModuleCat.{0} C23Ring) ℕ where
  X n := wallObsX n
  d i j := ModuleCat.ofHom (X := wallObsX i) (Y := wallObsX j)
    { toFun := fun p ↦ ((coverNormalizedChainComplex mooreAlpha).d i j p.1, 0)
      map_add' := fun a b ↦ Prod.ext (map_add _ _ _) (add_zero 0).symm
      map_smul' := fun r a ↦ Prod.ext (map_smul _ _ _) (smul_zero r).symm }
  shape i j hij := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Prod.ext ?_ rfl
    exact congrArg (fun f : (coverNormalizedChainComplex mooreAlpha).X i ⟶
      (coverNormalizedChainComplex mooreAlpha).X j ↦ f p.1)
      ((coverNormalizedChainComplex mooreAlpha).shape i j hij)
  d_comp_d' i j k _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Prod.ext ?_ rfl
    exact congrArg (fun f : (coverNormalizedChainComplex mooreAlpha).X i ⟶
      (coverNormalizedChainComplex mooreAlpha).X k ↦ f p.1)
      ((coverNormalizedChainComplex mooreAlpha).d_comp_d i j k)

private instance projSummand_finite (n : ℕ) : Module.Finite C23Ring (projSummand n) := by
  have hpunit : Module.Finite C23Ring PUnit :=
    ⟨⟨∅, Submodule.eq_top_iff'.2 fun x ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _⟩⟩
  match n with
  | 2 => exact c23ProjectiveModule.finite
  | 0 => exact hpunit
  | 1 => exact hpunit
  | _ + 3 => exact hpunit

private instance projSummand_projective (n : ℕ) : Module.Projective C23Ring (projSummand n) := by
  have hpunit : Module.Projective C23Ring PUnit :=
    Module.Projective.of_lifting_property' fun _ g _ ↦
      ⟨0, LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Subsingleton.elim x 0, map_zero]⟩
  match n with
  | 2 => exact c23ProjectiveModule.projective
  | 0 => exact hpunit
  | 1 => exact hpunit
  | _ + 3 => exact hpunit

instance wallObstructionComplex_finite (n : ℕ) :
    Module.Finite C23Ring (wallObstructionComplex.X n) :=
  show Module.Finite C23Ring ((coverNormalizedChainComplex mooreAlpha).X n × projSummand n) from
    inferInstance

instance wallObstructionComplex_projective (n : ℕ) :
    Module.Projective C23Ring (wallObstructionComplex.X n) :=
  show Module.Projective C23Ring ((coverNormalizedChainComplex mooreAlpha).X n × projSummand n) from
    inferInstance

lemma wallObstructionComplex_subsingleton (n : ℕ) (hn : 3 ≤ n) :
    Subsingleton (wallObstructionComplex.X n) := by
  have h1 : Subsingleton ((coverNormalizedChainComplex mooreAlpha).X n) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT mooreAlpha 3 n hn
  have h2 : Subsingleton (projSummand n) := by
    match n, hn with
    | _ + 3, _ => exact inferInstanceAs (Subsingleton PUnit)
  exact @instSubsingletonProd _ _ h1 h2

/-- The Wall Euler characteristic of `wallObstructionComplex` equals
`ReducedK0.mk c23ProjectiveModule ≠ 0` in `K̃₀(ℤ[C₂₃])`. -/
theorem wallEulerChar_wallObstructionComplex_ne_zero :
    wallEulerChar wallObstructionComplex 3 ≠ 0 := by
  have hval : wallEulerChar wallObstructionComplex 3 = ReducedK0.mk c23ProjectiveModule := by
    unfold wallEulerChar
    rw [Fin.sum_univ_three]
    have hfree : ∀ n : ℕ,
        ReducedK0.ofModule C23Ring ((coverNormalizedChainComplex mooreAlpha).X n) = 0 := fun n ↦
      ReducedK0.ofModule_eq_zero_of_free _
    have h0 : ReducedK0.ofModule C23Ring (wallObstructionComplex.X 0) = 0 := by
      change ReducedK0.ofModule C23Ring ((coverNormalizedChainComplex mooreAlpha).X 0 × PUnit) = 0
      rw [ReducedK0.ofModule_prod, hfree 0, ReducedK0.ofModule_eq_zero_of_subsingleton, zero_add]
    have h1 : ReducedK0.ofModule C23Ring (wallObstructionComplex.X 1) = 0 := by
      change ReducedK0.ofModule C23Ring ((coverNormalizedChainComplex mooreAlpha).X 1 × PUnit) = 0
      rw [ReducedK0.ofModule_prod, hfree 1, ReducedK0.ofModule_eq_zero_of_subsingleton, zero_add]
    have h2 : ReducedK0.ofModule C23Ring (wallObstructionComplex.X 2) =
        ReducedK0.mk c23ProjectiveModule := by
      change ReducedK0.ofModule C23Ring
        ((coverNormalizedChainComplex mooreAlpha).X 2 × c23ProjectiveModule.carrier) = _
      rw [ReducedK0.ofModule_prod, hfree 2, zero_add, ReducedK0.mk_eq_ofModule]
    change (-1 : ℤ) ^ 0 • ReducedK0.ofModule C23Ring (wallObstructionComplex.X 0) +
      (-1 : ℤ) ^ 1 • ReducedK0.ofModule C23Ring (wallObstructionComplex.X 1) +
      (-1 : ℤ) ^ 2 • ReducedK0.ofModule C23Ring (wallObstructionComplex.X 2) = _
    rw [h0, h1, h2]
    simp
  rw [hval]
  exact reducedK0_c23_ne_zero

/-- Embedding `wallObstructionComplex ⟶ coverNormalizedChainComplex wallDominatorAlpha`. -/
private def wallObstructionEmbed :
    wallObstructionComplex ⟶ coverNormalizedChainComplex wallDominatorAlpha where
  f n :=
    match n with
    | 0 => ModuleCat.ofHom
        (X := wallObsX 0) (Y := (coverNormalizedChainComplex wallDominatorAlpha).X 0)
        { toFun := fun p ↦ domChainInclMoore.f 0 p.1
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }
    | 1 => ModuleCat.ofHom
        (X := wallObsX 1) (Y := (coverNormalizedChainComplex wallDominatorAlpha).X 1)
        { toFun := fun p ↦ domChainInclMoore.f 1 p.1
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }
    | 2 => ModuleCat.ofHom
        (X := wallObsX 2) (Y := (coverNormalizedChainComplex wallDominatorAlpha).X 2)
        { toFun := fun p ↦ domChainInclMoore.f 2 p.1 +
            p.2.1 0 • domSphereChain 0 + p.2.1 1 • domSphereChain 1
          map_add' := fun a b ↦ by
            change domChainInclMoore.f 2 (a.1 + b.1) +
                (a.2.1 0 + b.2.1 0) • domSphereChain 0 +
                (a.2.1 1 + b.2.1 1) • domSphereChain 1 =
              (domChainInclMoore.f 2 a.1 + a.2.1 0 • domSphereChain 0 + a.2.1 1 • domSphereChain 1) +
              (domChainInclMoore.f 2 b.1 + b.2.1 0 • domSphereChain 0 + b.2.1 1 • domSphereChain 1)
            rw [map_add, add_smul, add_smul]
            abel
          map_smul' := fun r a ↦ by
            change domChainInclMoore.f 2 (r • a.1) +
                (r * a.2.1 0) • domSphereChain 0 +
                (r * a.2.1 1) • domSphereChain 1 =
              r • (domChainInclMoore.f 2 a.1 + a.2.1 0 • domSphereChain 0 + a.2.1 1 • domSphereChain 1)
            rw [map_smul, smul_add, smul_add, mul_smul, mul_smul] }
    | n + 3 => ModuleCat.ofHom
        (X := wallObsX (n + 3))
        (Y := (coverNormalizedChainComplex wallDominatorAlpha).X (n + 3))
        { toFun := fun p ↦ domChainInclMoore.f (n + 3) p.1
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    match j with
    | 0 =>
      apply ConcreteCategory.hom_ext; intro (p : wallObsX 1)
      exact congrArg (fun f : (coverNormalizedChainComplex mooreAlpha).X 1 ⟶
        (coverNormalizedChainComplex wallDominatorAlpha).X 0 ↦ f p.1)
        (domChainInclMoore.comm 1 0)
    | 1 =>
      apply ConcreteCategory.hom_ext; intro (p : wallObsX 2)
      change (coverNormalizedChainComplex wallDominatorAlpha).d 2 1
          (domChainInclMoore.f 2 p.1 + p.2.1 0 • domSphereChain 0 + p.2.1 1 • domSphereChain 1) =
        domChainInclMoore.f 1 ((coverNormalizedChainComplex mooreAlpha).d 2 1 p.1)
      rw [map_add, map_add, map_smul, map_smul, domSphereChain_cycle 0, domSphereChain_cycle 1,
        smul_zero, smul_zero, add_zero, add_zero]
      exact congrArg (fun f : (coverNormalizedChainComplex mooreAlpha).X 2 ⟶
        (coverNormalizedChainComplex wallDominatorAlpha).X 1 ↦ f p.1)
        (domChainInclMoore.comm 2 1)
    | 2 =>
      apply ConcreteCategory.hom_ext; intro (p : wallObsX 3)
      have hsubM : Subsingleton ((coverNormalizedChainComplex mooreAlpha).X 3) :=
        coverNormalizedChainComplex_subsingleton_of_hasDimensionLT mooreAlpha 3 3 (le_refl 3)
      have h0 : p.1 = 0 := Subsingleton.elim _ _
      have hM : (coverNormalizedChainComplex mooreAlpha).d 3 2 p.1 = 0 := by rw [h0, map_zero]
      change (coverNormalizedChainComplex wallDominatorAlpha).d 3 2 (domChainInclMoore.f 3 p.1) =
        domChainInclMoore.f 2 ((coverNormalizedChainComplex mooreAlpha).d 3 2 p.1) +
        (0 : C23Ring) • domSphereChain 0 + (0 : C23Ring) • domSphereChain 1
      rw [hM, h0, map_zero, map_zero, map_zero, zero_smul, zero_smul, add_zero, add_zero]
    | j + 3 =>
      apply ConcreteCategory.hom_ext; intro (p : wallObsX (j + 4))
      exact congrArg (fun f : (coverNormalizedChainComplex mooreAlpha).X (j + 4) ⟶
        (coverNormalizedChainComplex wallDominatorAlpha).X (j + 3) ↦ f p.1)
        (domChainInclMoore.comm (j + 4) (j + 3))

/-- The canonical chain map `wallObstructionComplex ⟶ coverChainComplex wallAlpha`. -/
def wallObstructionMap : wallObstructionComplex ⟶ coverChainComplex wallAlpha :=
  let etaChain : coverChainComplex wallDominatorAlpha ⟶ coverChainComplex wallAlphaZ :=
    liftChainMap (SSet.chainComplexMap
      (simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ) coeffInt.{0})
      (fun _ ↦ by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1)
  wallObstructionEmbed ≫
    coverFromNormalized wallDominatorAlpha ≫
    etaChain ≫
    coverChainComplexLeg wallEndo wallAlphaZ wallEndo_comp_alphaZ 0

/-- Helper: `coverFromNormalized` commutes with `simplicialCoverMapOfEq`. -/
private lemma coverFromNormalized_comp_mapOfEq {G : Type} [CommGroup G] {S T : SSet.{0}}
    (f : S ⟶ T) (αS : S ⟶ BG G) (βT : T ⟶ BG G) (h : f ≫ βT = αS) :
    coverFromNormalized αS ≫
      liftChainMap (SSet.chainComplexMap (simplicialCoverMapOfEq f αS βT h) coeffInt.{0})
        (fun _ ↦ by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1) =
    liftChainMap (SSet.normalizedChainComplexMap (simplicialCoverMapOfEq f αS βT h) coeffInt.{0})
        (fun _ ↦ by
          change ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
            ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) =
            ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
            ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _)
          rw [← Functor.map_comp, ← Functor.map_comp]; congr 1) ≫
      coverFromNormalized βT := by
  let ψ := simplicialCoverMapOfEq f αS βT h
  have hraw : (simplicialCover αS).fromNormalizedChainComplex coeffInt.{0} ≫
      SSet.chainComplexMap ψ coeffInt.{0} =
      SSet.normalizedChainComplexMap ψ coeffInt.{0} ≫
        (simplicialCover βT).fromNormalizedChainComplex coeffInt.{0} := by
    simp only [SSet.normalizedChainComplexMap, Category.assoc,
      SSet.toNormalizedChainComplex_fromNormalizedChainComplex]
    have hP : (simplicialCover αS).fromNormalizedChainComplex coeffInt.{0} ≫
        AlgebraicTopology.DoldKan.PInfty =
        (simplicialCover αS).fromNormalizedChainComplex coeffInt.{0} := by
      rw [← SSet.toNormalizedChainComplex_fromNormalizedChainComplex, ← Category.assoc,
        SSet.fromNormalizedChainComplex_toNormalizedChainComplex, Category.id_comp]
    rw [SSet.chainComplexMap_PInfty, ← Category.assoc, hP]
  ext n x
  exact congrArg (fun φ : (simplicialCover αS).normalizedChainComplex coeffInt.{0} ⟶
      (simplicialCover βT).chainComplex coeffInt.{0} ↦ φ.f n x) hraw

private def wallObsEtaChain :
    coverChainComplex wallDominatorAlpha ⟶ coverChainComplex wallAlphaZ :=
  liftChainMap (SSet.chainComplexMap
    (simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ) coeffInt.{0})
    (fun _ ↦ by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1)

private def wallObsEtaNorm :
    coverNormalizedChainComplex wallDominatorAlpha ⟶ coverNormalizedChainComplex wallAlphaZ :=
  liftChainMap (SSet.normalizedChainComplexMap
    (simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ) coeffInt.{0})
    (fun _ ↦ by
      change ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) =
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map _)
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1)

private def wallObsEndoNorm :
    coverNormalizedChainComplex wallAlphaZ ⟶ coverNormalizedChainComplex wallAlphaZ :=
  coverNormalizedChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ

private instance quasiIso_wallObsEtaChain : QuasiIso wallObsEtaChain := by
  have hq : QuasiIso (coverChainComplexMap wallEta wallAlphaZ) :=
    quasiIso_coverChainComplexMap_of_geometric
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions anodyneExtensions_wallEta)
      wallAlphaZ
  have hq_add : QuasiIso (SSet.chainComplexMap (simplicialCover.map wallEta wallAlphaZ) coeffInt.{0}) :=
    (quasiIso_liftChainMap_iff _ _ _ _ _ _ _ _).1 hq
  have hcov_eq : simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ =
      simplicialCoverMapOfEq (𝟙 wallDominator) wallDominatorAlpha (wallEta ≫ wallAlphaZ)
        (by rw [Category.id_comp, wallEta_comp_alphaZ]) ≫
      simplicialCover.map wallEta wallAlphaZ := by
    ext _ ⟨_, _⟩; rfl
  have he_iso : IsIso (simplicialCoverMapOfEq (𝟙 wallDominator) wallDominatorAlpha
      (wallEta ≫ wallAlphaZ) (by rw [Category.id_comp, wallEta_comp_alphaZ])) :=
    ⟨⟨simplicialCoverMapOfEq (𝟙 wallDominator) (wallEta ≫ wallAlphaZ) wallDominatorAlpha
        (by rw [Category.id_comp, wallEta_comp_alphaZ]),
      by ext _ ⟨_, _⟩; rfl, by ext _ ⟨_, _⟩; rfl⟩⟩
  exact (quasiIso_liftChainMap_iff _ _ _ _ _ _ _ _).2 (by
    rw [hcov_eq]
    change QuasiIso (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj coeffInt.{0}).map _)
    rw [Functor.map_comp]
    have : IsIso (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj coeffInt.{0}).map
      (simplicialCoverMapOfEq (𝟙 wallDominator) wallDominatorAlpha (wallEta ≫ wallAlphaZ)
        (by rw [Category.id_comp, wallEta_comp_alphaZ]))) := Functor.map_isIso _ _
    exact inferInstance)

private def wallObsU :
    coverNormalizedChainComplex wallDominatorAlpha ⟶ coverChainComplex wallAlphaZ :=
  coverFromNormalized wallDominatorAlpha ≫ wallObsEtaChain

private instance quasiIso_wallObsU : QuasiIso wallObsU := by
  dsimp only [wallObsU]; infer_instance

private lemma wallObsU_factor :
    wallObsU = wallObsEtaNorm ≫ coverFromNormalized wallAlphaZ :=
  coverFromNormalized_comp_mapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ

private lemma wallObsFrom_endo :
    coverFromNormalized wallAlphaZ ≫
      coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ =
      wallObsEndoNorm ≫ coverFromNormalized wallAlphaZ :=
  coverFromNormalized_comp_mapOfEq wallEndo wallAlphaZ wallAlphaZ wallEndo_comp_alphaZ

private lemma wallObs_moore_fixed :
    domChainInclMoore ≫ wallObsU ≫
      coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ =
      domChainInclMoore ≫ wallObsU := by
  have hnorm : domChainInclMoore ≫ wallObsEtaNorm ≫ wallObsEndoNorm =
      domChainInclMoore ≫ wallObsEtaNorm := by
    have hcov : simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha ≫
        simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ ≫
        simplicialCoverMapOfEq wallEndo wallAlphaZ wallAlphaZ wallEndo_comp_alphaZ =
        simplicialCoverMapOfEq domInclMoore mooreAlpha wallDominatorAlpha domInclMoore_alpha ≫
        simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ := by
      ext d ⟨σ, g⟩
      refine Prod.ext ?_ rfl
      have h1 : domInclMoore ≫ wallEta ≫ wallEndo = domInclMoore ≫ wallEta := by
        rw [wallEta_comp_wallEndo, wallEndo0, domInclMoore_desc]
      exact congrArg (fun φ : moore23.obj d ⟶ wallZ.obj d ↦ φ σ) (NatTrans.congr_app h1 d)
    ext n x
    have hmap := congrArg (fun ψ : (simplicialCover mooreAlpha).normalizedChainComplex coeffInt.{0} ⟶
        (simplicialCover wallAlphaZ).normalizedChainComplex coeffInt.{0} ↦ ψ.f n x)
      (congrArg ((SSet.normalizedChainComplexFunctorObj coeffInt.{0}).map) hcov)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at hmap
    exact hmap
  rw [wallObsU_factor, Category.assoc, wallObsFrom_endo, ← Category.assoc wallObsEtaNorm,
    ← Category.assoc domChainInclMoore, ← Category.assoc domChainInclMoore]
  rw [Category.assoc domChainInclMoore]
  exact congrArg (· ≫ coverFromNormalized wallAlphaZ) hnorm

private def wallObsInclMoore :
    coverNormalizedChainComplex mooreAlpha ⟶ wallObstructionComplex :=
  { f := fun n ↦ ModuleCat.ofHom (X := (coverNormalizedChainComplex mooreAlpha).X n)
      (Y := wallObsX n)
      { toFun := fun x ↦ (x, 0)
        map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
        map_smul' := fun r _ ↦ Prod.ext rfl (smul_zero r).symm }
    comm' := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro x; exact Prod.ext rfl rfl }

private def wallObsProjMoore :
    wallObstructionComplex ⟶ coverNormalizedChainComplex mooreAlpha :=
  { f := fun n ↦ ModuleCat.ofHom (X := wallObsX n)
      (Y := (coverNormalizedChainComplex mooreAlpha).X n)
      { toFun := fun p ↦ p.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    comm' := fun i _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro (p : wallObsX i); rfl }

private lemma wallObsInclMoore_comp_embed :
    wallObsInclMoore ≫ wallObstructionEmbed = domChainInclMoore := by
  ext n x
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
    change domChainInclMoore.f 2 x + (0 : C23Ring) • domSphereChain 0 +
      (0 : C23Ring) • domSphereChain 1 = domChainInclMoore.f 2 x
    simp
  | n + 3 => rfl

private lemma wallObsEmbed_comp_proj :
    wallObstructionEmbed ≫ domChainProjMoore = wallObsProjMoore := by
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | 0 =>
    apply ConcreteCategory.hom_ext; intro (p : wallObsX 0)
    exact congrArg (fun φ : (coverNormalizedChainComplex mooreAlpha).X 0 ⟶
        (coverNormalizedChainComplex mooreAlpha).X 0 ↦ φ p.1)
      (HomologicalComplex.congr_hom domChainIncl_comp_proj 0)
  | 1 =>
    apply ConcreteCategory.hom_ext; intro (p : wallObsX 1)
    exact congrArg (fun φ : (coverNormalizedChainComplex mooreAlpha).X 1 ⟶
        (coverNormalizedChainComplex mooreAlpha).X 1 ↦ φ p.1)
      (HomologicalComplex.congr_hom domChainIncl_comp_proj 1)
  | 2 =>
    apply ConcreteCategory.hom_ext; intro (p : wallObsX 2)
    have hcomp := congrArg (fun φ : (coverNormalizedChainComplex mooreAlpha).X 2 ⟶
        (coverNormalizedChainComplex mooreAlpha).X 2 ↦ φ p.1)
      (HomologicalComplex.congr_hom domChainIncl_comp_proj 2)
    change domChainProjMoore.f 2 (domChainInclMoore.f 2 p.1 +
      p.2.1 0 • domSphereChain 0 + p.2.1 1 • domSphereChain 1) = p.1
    rw [map_add, map_add, map_smul, map_smul, domChainProjMoore_domSphereChain 0,
      domChainProjMoore_domSphereChain 1, smul_zero, smul_zero, add_zero, add_zero]
    exact hcomp
  | n + 3 =>
    apply ConcreteCategory.hom_ext; intro (p : wallObsX (n + 3))
    exact congrArg (fun φ : (coverNormalizedChainComplex mooreAlpha).X (n + 3) ⟶
        (coverNormalizedChainComplex mooreAlpha).X (n + 3) ↦ φ p.1)
      (HomologicalComplex.congr_hom domChainIncl_comp_proj (n + 3))

private lemma wallDown_prev (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 := by simp

private lemma wallDown_next (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k <;> simp

private def wallMkH (k : ℕ) (C : ChainComplex (ModuleCat.{0} C23Ring) ℕ) (z : C.X k)
    (hz : C.d k (k - 1) z = 0) : C.homology k :=
  (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv
    ((C.sc' (k + 1) k (k - 1)).homologyπ
      ((C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.inv ⟨z, LinearMap.mem_ker.2 hz⟩))

private lemma wallMkH_nat (k : ℕ) {C D : ChainComplex (ModuleCat.{0} C23Ring) ℕ}
    (ψ : C ⟶ D) (z : C.X k) (hz : C.d k (k - 1) z = 0) :
    HomologicalComplex.homologyMap ψ k (wallMkH k C z hz) =
      wallMkH k D (ψ.f k z) (by
        have hcomm := congrArg (fun f : C.X k ⟶ D.X (k - 1) ↦ f z) (ψ.comm k (k - 1))
        change D.d k (k - 1) (ψ.f k z) = ψ.f (k - 1) (C.d k (k - 1) z) at hcomm
        rw [hcomm, hz, map_zero]) := by
  dsimp only [wallMkH]
  have hnat' : (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv ≫
      HomologicalComplex.homologyMap ψ k =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor'
        (ModuleCat.{0} C23Ring) (ComplexShape.down ℕ) (k + 1) k (k - 1)).map ψ) ≫
      (D.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv :=
    ((HomologicalComplex.homologyFunctorIso' (ModuleCat.{0} C23Ring)
      (ComplexShape.down ℕ) (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv.naturality ψ).symm
  rw [← ConcreteCategory.comp_apply, hnat', ConcreteCategory.comp_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (D.sc' (k + 1) k (k - 1)).iCycles).1 inferInstance
  rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  rfl

private lemma wallMkH_surj (k : ℕ) (C : ChainComplex (ModuleCat.{0} C23Ring) ℕ) (y : C.homology k) :
    ∃ (z : C.X k) (hz : C.d k (k - 1) z = 0), wallMkH k C z hz = y := by
  let y' := (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).hom y
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (C.sc' (k + 1) k (k - 1)).homologyπ).1
    inferInstance y'
  let zpair := (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.hom c
  refine ⟨zpair.1, LinearMap.mem_ker.1 zpair.2, ?_⟩
  dsimp only [wallMkH]
  have hinv : (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.inv
      ⟨zpair.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 zpair.2)⟩ = c :=
    congrArg (fun f : (C.sc' (k + 1) k (k - 1)).cycles ⟶ (C.sc' (k + 1) k (k - 1)).cycles ↦ f c)
      (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.hom_inv_id
  rw [hinv, hc]
  exact congrArg (fun f : C.homology k ⟶ C.homology k ↦ f y)
    (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).hom_inv_id

private lemma wallMkH_eq_zero_iff (k : ℕ) (C : ChainComplex (ModuleCat.{0} C23Ring) ℕ)
    (z : C.X k) (hz : C.d k (k - 1) z = 0) :
    wallMkH k C z hz = 0 ↔ ∃ b : C.X (k + 1), C.d (k + 1) k b = z := by
  let SC := C.sc' (k + 1) k (k - 1)
  constructor
  · intro h0
    have hπ0 : SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨z, LinearMap.mem_ker.2 hz⟩) = 0 := by
      apply (ModuleCat.mono_iff_injective
        (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv).1
        inferInstance
      exact h0.trans (map_zero _).symm
    have hexact : (ShortComplex.mk SC.toCycles SC.homologyπ SC.toCycles_comp_homologyπ).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ SC.homologyIsCokernel
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hexact
      (LinearMap.mem_ker.2 hπ0)
    refine ⟨b, ?_⟩
    have hb' := congrArg SC.moduleCatCyclesIso.hom hb
    rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_moduleCatCyclesIso_hom,
      ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply] at hb'
    exact congrArg Subtype.val hb'
  · rintro ⟨b, hb⟩
    dsimp only [wallMkH]
    have h1 : SC.moduleCatCyclesIso.inv ⟨z, LinearMap.mem_ker.2 hz⟩ = SC.toCycles b := by
      apply (ModuleCat.mono_iff_injective SC.moduleCatCyclesIso.hom).1 inferInstance
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply,
        ← ConcreteCategory.comp_apply, ShortComplex.toCycles_moduleCatCyclesIso_hom]
      exact Subtype.ext hb.symm
    rw [h1]
    change (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv
      ((SC.toCycles ≫ SC.homologyπ) b) = 0
    rw [ShortComplex.toCycles_comp_homologyπ]; simp

private lemma wallMkH_add (k : ℕ) (C : ChainComplex (ModuleCat.{0} C23Ring) ℕ)
    (z₁ z₂ : C.X k) (h₁ : C.d k (k - 1) z₁ = 0) (h₂ : C.d k (k - 1) z₂ = 0) :
    wallMkH k C (z₁ + z₂) (by rw [map_add, h₁, h₂, add_zero]) =
      wallMkH k C z₁ h₁ + wallMkH k C z₂ h₂ := by
  dsimp only [wallMkH]
  rw [← map_add (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv.hom]
  congr 1
  rw [← map_add (C.sc' (k + 1) k (k - 1)).homologyπ.hom]
  congr 1
  rw [← map_add (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.inv.hom]
  rfl

private lemma wallMkH_smul (k : ℕ) (C : ChainComplex (ModuleCat.{0} C23Ring) ℕ)
    (r : C23Ring) (z : C.X k) (hz : C.d k (k - 1) z = 0) :
    wallMkH k C (r • z) (by rw [map_smul, hz, smul_zero]) = r • wallMkH k C z hz := by
  dsimp only [wallMkH]
  rw [← map_smul (C.homologyIsoSc' (k + 1) k (k - 1) (wallDown_prev k) (wallDown_next k)).inv.hom]
  congr 1
  rw [← map_smul (C.sc' (k + 1) k (k - 1)).homologyπ.hom]
  congr 1
  rw [← map_smul (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.inv.hom]
  rfl

private lemma wallMkH_congr (k : ℕ) {C : ChainComplex (ModuleCat.{0} C23Ring) ℕ}
    {z₁ z₂ : C.X k} {h₁ : C.d k (k - 1) z₁ = 0} {h₂ : C.d k (k - 1) z₂ = 0}
    (heq : z₁ = z₂) : wallMkH k C z₁ h₁ = wallMkH k C z₂ h₂ := by
  subst heq; rfl

private lemma wallObs_range_eq_two :
    let eZ : (coverChainComplex wallAlphaZ).homology 2 ⟶
        (coverChainComplex wallAlphaZ).homology 2 :=
      HomologicalComplex.homologyMap
        (coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ) 2
    let uH : (coverNormalizedChainComplex wallDominatorAlpha).homology 2 ≅
        (coverChainComplex wallAlphaZ).homology 2 :=
      @asIso _ _ _ _ (HomologicalComplex.homologyMap wallObsU 2)
        ((quasiIsoAt_iff_isIso_homologyMap wallObsU 2).1 ((quasiIso_iff wallObsU).1 inferInstance 2))
    let jH : wallObstructionComplex.homology 2 ⟶
        (coverNormalizedChainComplex wallDominatorAlpha).homology 2 :=
      HomologicalComplex.homologyMap wallObstructionEmbed 2
    Function.Injective jH ∧
      (∀ x : wallObstructionComplex.homology 2, uH.hom (jH x) ∈ LinearMap.range eZ.hom) ∧
      (∀ y : (coverChainComplex wallAlphaZ).homology 2,
        ∃ x : wallObstructionComplex.homology 2, uH.hom (jH x) = eZ y) := by
  intro eZ uH jH
  let C_M := coverNormalizedChainComplex mooreAlpha
  let C_Y := coverNormalizedChainComplex wallDominatorAlpha
  let C_Z := coverChainComplex wallAlphaZ
  let C_ZN := coverNormalizedChainComplex wallAlphaZ
  let etaNorm := wallObsEtaNorm
  let endoNorm := wallObsEndoNorm
  let u := wallObsU
  have hu_factor := wallObsU_factor
  have hfrom_endo := wallObsFrom_endo
  have hmoore_fixed := wallObs_moore_fixed
  let iMD := wallObsInclMoore
  let pMD := wallObsProjMoore
  have hiMD_embed := wallObsInclMoore_comp_embed
  have hembed_proj := wallObsEmbed_comp_proj
  let mkH := wallMkH 2
  have hmkH_nat := @wallMkH_nat 2
  have hmkH_surj := @wallMkH_surj 2
  have hmkH_eq_zero_iff := @wallMkH_eq_zero_iff 2
  have hmkH_add := @wallMkH_add 2
  have hmkH_smul := @wallMkH_smul 2
  have hmkH_congr := @wallMkH_congr 2
  have hY3 : Subsingleton (C_Y.X 3) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT wallDominatorAlpha 3 3 (le_refl 3)
  have hD3 : Subsingleton (wallObstructionComplex.X 3) :=
    wallObstructionComplex_subsingleton 3 (le_refl 3)
  have hY_mkH_inj : ∀ {z₁ z₂ : C_Y.X 2} (h₁ : C_Y.d 2 1 z₁ = 0) (h₂ : C_Y.d 2 1 z₂ = 0),
      mkH C_Y z₁ h₁ = mkH C_Y z₂ h₂ → z₁ = z₂ := by
    intro z₁ z₂ h₁ h₂ heq
    have hsub_d : C_Y.d 2 1 (z₁ - z₂) = 0 := by rw [map_sub, h₁, h₂, sub_self]
    have hneg_d : C_Y.d 2 1 (-z₂) = 0 := by rw [map_neg, h₂, neg_zero]
    have hadd_d : C_Y.d 2 1 (z₁ + -z₂) = 0 := by rw [map_add, h₁, hneg_d, add_zero]
    have hsub : mkH C_Y (z₁ - z₂) hsub_d = 0 := by
      have hneg : mkH C_Y (-z₂) hneg_d = -mkH C_Y z₂ h₂ := by
        have hsm := hmkH_smul C_Y (-1) z₂ h₂
        have h1s : mkH C_Y (-z₂) hneg_d = (-1 : C23Ring) • mkH C_Y z₂ h₂ :=
          Eq.trans (hmkH_congr (h₁ := hneg_d) (h₂ := by rw [map_smul, h₂, smul_zero])
            (by rw [neg_one_smul])) hsm
        rw [h1s, neg_one_smul]
      have h1' : mkH C_Y (z₁ - z₂) hsub_d = mkH C_Y (z₁ + -z₂) hadd_d :=
        hmkH_congr (h₁ := hsub_d) (h₂ := hadd_d) (sub_eq_add_neg z₁ z₂)
      have h2' : mkH C_Y (z₁ + -z₂) hadd_d = mkH C_Y z₁ h₁ + mkH C_Y (-z₂) hneg_d :=
        hmkH_add C_Y z₁ (-z₂) h₁ hneg_d
      rw [h1', h2', hneg, heq, add_neg_cancel]
    obtain ⟨b, hb⟩ := (hmkH_eq_zero_iff C_Y _ _).1 hsub
    have hb0 : b = 0 := Subsingleton.elim _ _
    rw [hb0, map_zero] at hb
    exact sub_eq_zero.1 hb.symm
  -- Compute `eZ (uH.hom (mkH C_Y (domSphereChain i) _))` via `simplicialHurewicz`!
  have hSphere_eZ : ∀ i : Fin 2,
      eZ (uH.hom (mkH C_Y (domSphereChain i) (domSphereChain_cycle i))) =
        c23Idempotent i 0 • uH.hom (mkH C_Y (domSphereChain 0) (domSphereChain_cycle 0)) +
        c23Idempotent i 1 • uH.hom (mkH C_Y (domSphereChain 1) (domSphereChain_cycle 1)) := by
    intro i
    have hmk_eq_cyc : ∀ {S : SSet.{0}} (αS : S ⟶ BG C23) {s₀ : S _⦋0⦌} (p : S.PtSimplex 2 s₀),
        mkH (coverNormalizedChainComplex αS) (ptSimplexChain αS p) (ptSimplexChain_d_eq_zero αS p) =
          simplicialHurewiczRaw αS p := fun _ _ _ ↦ rfl
    have hu_sph : ∀ j : Fin 2,
        uH.hom (mkH C_Y (domSphereChain j) (domSphereChain_cycle j)) =
          HomologicalComplex.homologyMap (coverFromNormalized wallAlphaZ) 2
            (simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallZSphere j))) := by
      intro j
      change HomologicalComplex.homologyMap wallObsU 2 _ = _
      rw [hu_factor, HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply]
      have hj : HomologicalComplex.homologyMap etaNorm 2
          (mkH C_Y (domSphereChain j) (domSphereChain_cycle j)) =
          simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallZSphere j)) := by
        rw [hmkH_nat, simplicialHurewiczMap_mk, ← hmk_eq_cyc]
        exact hmkH_congr (by
          have hnat := congrArg (fun φ : coeffInt.{0} ⟶
              ((simplicialCover wallAlphaZ).normalizedChainComplex coeffInt.{0}).X 2 ↦ φ (ULift.up 1))
            (SSet.ι_normalizedChainComplexMap_f
              (simplicialCoverMapOfEq wallEta wallDominatorAlpha wallAlphaZ wallEta_comp_alphaZ)
              coeffInt.{0} (show (simplicialCover wallDominatorAlpha) _⦋2⦌ from
                (SSet.yonedaEquiv (domSpherePt j).map, (1 : C23))))
          have hσ : wallEta.app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt j).map) =
              SSet.yonedaEquiv (wallZSphere j).map :=
            (SSet.yonedaEquiv_comp (domSpherePt j).map wallEta).symm
          change ((simplicialCover wallDominatorAlpha).ιNormalizedChainComplex (R := coeffInt.{0}) _ ≫
            (SSet.normalizedChainComplexMap _ coeffInt.{0}).f 2) (ULift.up 1) = _
          rw [hnat]
          change ((simplicialCover wallAlphaZ).ιNormalizedChainComplex (R := coeffInt.{0})
            (wallEta.app (op ⦋2⦌) (SSet.yonedaEquiv (domSpherePt j).map), (1 : C23))) (ULift.up 1) = _
          rw [hσ]; rfl)
      rw [hj]
    have hendo_sph : HomologicalComplex.homologyMap endoNorm 2
        (simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallZSphere i))) =
        simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallTargetSimplex i)) := by
      rw [simplicialHurewiczMap_mk, simplicialHurewiczMap_mk, ← hmk_eq_cyc, ← hmk_eq_cyc, hmkH_nat]
      exact hmkH_congr (by
        have hnat := congrArg (fun φ : coeffInt.{0} ⟶
            ((simplicialCover wallAlphaZ).normalizedChainComplex coeffInt.{0}).X 2 ↦ φ (ULift.up 1))
          (SSet.ι_normalizedChainComplexMap_f
            (simplicialCoverMapOfEq wallEndo wallAlphaZ wallAlphaZ wallEndo_comp_alphaZ)
            coeffInt.{0} (show (simplicialCover wallAlphaZ) _⦋2⦌ from
              (SSet.yonedaEquiv (wallZSphere i).map, (1 : C23))))
        have hσ : wallEndo.app (op ⦋2⦌) (SSet.yonedaEquiv (wallZSphere i).map) =
            SSet.yonedaEquiv (wallTargetSimplex i).map := by
          rw [← SSet.yonedaEquiv_comp]
          congr 1
          change (simSphere2.cell ≫ domInclSphere i ≫ wallEta) ≫ wallEndo = (wallTargetSimplex i).map
          rw [Category.assoc, Category.assoc, wallEta_comp_wallEndo, wallEndo0, domInclSphere_desc,
            simSphere2.cell_desc]
        change ((simplicialCover wallAlphaZ).ιNormalizedChainComplex (R := coeffInt.{0}) _ ≫
          (SSet.normalizedChainComplexMap _ coeffInt.{0}).f 2) (ULift.up 1) = _
        rw [hnat]
        change ((simplicialCover wallAlphaZ).ιNormalizedChainComplex (R := coeffInt.{0})
          (wallEndo.app (op ⦋2⦌) (SSet.yonedaEquiv (wallZSphere i).map), (1 : C23))) (ULift.up 1) = _
        rw [hσ]; rfl)
    have hlin : simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallTargetSimplex i)) =
        c23Idempotent i 0 •
          simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallZSphere 0)) +
        c23Idempotent i 1 •
          simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallZSphere 1)) := by
      let _ : Module C23Ring (Additive (SimplicialHomotopyGroup wallZ 2 wallZBase)) :=
        moduleOfPi1Action wallRho
      let hur := simplicialHurewicz wallAlphaZ wallRho wallRho_edgeLabel
      rw [wallTargetSimplex_mk]
      change hur (c23Idempotent i 0 • Additive.ofMul (SimplicialHomotopyGroup.mk (wallZSphere 0)) +
        c23Idempotent i 1 • Additive.ofMul (SimplicialHomotopyGroup.mk (wallZSphere 1))) = _
      rw [map_add, map_smul, map_smul]
      rfl
    rw [hu_sph i, hu_sph 0, hu_sph 1]
    have hcomm := congrArg (fun φ : C_ZN.homology 2 ⟶ C_Z.homology 2 ↦
      φ (simplicialHurewiczMap wallAlphaZ (SimplicialHomotopyGroup.mk (wallZSphere i))))
      (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        hfrom_endo] : HomologicalComplex.homologyMap (coverFromNormalized wallAlphaZ) 2 ≫ eZ =
        HomologicalComplex.homologyMap endoNorm 2 ≫
          HomologicalComplex.homologyMap (coverFromNormalized wallAlphaZ) 2)
    change eZ (HomologicalComplex.homologyMap (coverFromNormalized wallAlphaZ) 2 _) =
      HomologicalComplex.homologyMap (coverFromNormalized wallAlphaZ) 2
        (HomologicalComplex.homologyMap endoNorm 2 _) at hcomm
    rw [hcomm, hendo_sph, hlin, map_add, map_smul, map_smul]
  -- Compute `eZ` on any 2-cycle `z = domChainInclMoore.f 2 x + v 0 • s0 + v 1 • s1`!
  have hCycle_d : ∀ (x : C_M.X 2), C_M.d 2 1 x = 0 → ∀ (v : Fin 2 → C23Ring),
      C_Y.d 2 1 (domChainInclMoore.f 2 x + v 0 • domSphereChain 0 + v 1 • domSphereChain 1) = 0 := by
    intro x hx v
    rw [map_add, map_add, map_smul, map_smul, domSphereChain_cycle 0, domSphereChain_cycle 1,
      smul_zero, smul_zero, add_zero, add_zero]
    have hcomm := congrArg (fun φ : C_M.X 2 ⟶ C_Y.X 1 ↦ φ x) (domChainInclMoore.comm 2 1)
    change C_Y.d 2 1 (domChainInclMoore.f 2 x) = domChainInclMoore.f 1 (C_M.d 2 1 x) at hcomm
    rw [hcomm, hx, map_zero]
  have hCycle_eZ : ∀ (x : C_M.X 2) (hx : C_M.d 2 1 x = 0) (v : Fin 2 → C23Ring),
      eZ (uH.hom (mkH C_Y (domChainInclMoore.f 2 x + v 0 • domSphereChain 0 +
          v 1 • domSphereChain 1) (hCycle_d x hx v))) =
        uH.hom (mkH C_Y (domChainInclMoore.f 2 x +
          (rightMulLinear c23Idempotent v) 0 • domSphereChain 0 +
          (rightMulLinear c23Idempotent v) 1 • domSphereChain 1)
          (hCycle_d x hx (rightMulLinear c23Idempotent v))) := by
    intro x hx v
    have hmx : C_Y.d 2 1 (domChainInclMoore.f 2 x) = 0 := by
      have hcomm := congrArg (fun φ : C_M.X 2 ⟶ C_Y.X 1 ↦ φ x) (domChainInclMoore.comm 2 1)
      change C_Y.d 2 1 (domChainInclMoore.f 2 x) = domChainInclMoore.f 1 (C_M.d 2 1 x) at hcomm
      rw [hcomm, hx, map_zero]
    have hM_fix : eZ (uH.hom (mkH C_Y (domChainInclMoore.f 2 x) hmx)) =
        uH.hom (mkH C_Y (domChainInclMoore.f 2 x) hmx) := by
      have hmor : HomologicalComplex.homologyMap domChainInclMoore 2 ≫ uH.hom ≫ eZ =
          HomologicalComplex.homologyMap domChainInclMoore 2 ≫ uH.hom := by
        change HomologicalComplex.homologyMap domChainInclMoore 2 ≫
            HomologicalComplex.homologyMap u 2 ≫
            HomologicalComplex.homologyMap
              (coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ) 2 =
          HomologicalComplex.homologyMap domChainInclMoore 2 ≫
            HomologicalComplex.homologyMap u 2
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          ← HomologicalComplex.homologyMap_comp, hmoore_fixed]
      have h1 := congrArg (fun ψ : C_M.homology 2 ⟶ C_Z.homology 2 ↦ ψ (mkH C_M x hx)) hmor
      change eZ (uH.hom (HomologicalComplex.homologyMap domChainInclMoore 2 (mkH C_M x hx))) =
        uH.hom (HomologicalComplex.homologyMap domChainInclMoore 2 (mkH C_M x hx)) at h1
      rw [hmkH_nat domChainInclMoore x hx] at h1
      exact h1
    have hsplit : ∀ w : Fin 2 → C23Ring,
        mkH C_Y (domChainInclMoore.f 2 x + w 0 • domSphereChain 0 + w 1 • domSphereChain 1)
          (hCycle_d x hx w) =
        mkH C_Y (domChainInclMoore.f 2 x) hmx +
          w 0 • mkH C_Y (domSphereChain 0) (domSphereChain_cycle 0) +
          w 1 • mkH C_Y (domSphereChain 1) (domSphereChain_cycle 1) := by
      intro w
      have hs0 : C_Y.d 2 1 (w 0 • domSphereChain 0) = 0 := by
        rw [map_smul, domSphereChain_cycle 0, smul_zero]
      have hs1 : C_Y.d 2 1 (w 1 • domSphereChain 1) = 0 := by
        rw [map_smul, domSphereChain_cycle 1, smul_zero]
      have hadd0 : C_Y.d 2 1 (domChainInclMoore.f 2 x + w 0 • domSphereChain 0) = 0 := by
        rw [map_add, hmx, hs0, add_zero]
      refine ((@hmkH_congr C_Y _ _ (hCycle_d x hx w) _ rfl).trans
        (hmkH_add C_Y (domChainInclMoore.f 2 x + w 0 • domSphereChain 0)
          (w 1 • domSphereChain 1) hadd0 hs1)).trans ?_
      refine congrArg₂ (· + ·) ?_
        ((@hmkH_congr C_Y _ _ hs1 _ rfl).trans
          (hmkH_smul C_Y (w 1) (domSphereChain 1) (domSphereChain_cycle 1)))
      refine ((@hmkH_congr C_Y _ _ hadd0 _ rfl).trans
        (hmkH_add C_Y (domChainInclMoore.f 2 x) (w 0 • domSphereChain 0) hmx hs0)).trans ?_
      exact congrArg (mkH C_Y (domChainInclMoore.f 2 x) hmx + ·)
        ((@hmkH_congr C_Y _ _ hs0 _ rfl).trans
          (hmkH_smul C_Y (w 0) (domSphereChain 0) (domSphereChain_cycle 0)))
    rw [hsplit v, hsplit (rightMulLinear c23Idempotent v)]
    simp only [map_add, map_smul, hM_fix, hSphere_eZ 0, hSphere_eZ 1, smul_add, smul_smul,
      rightMulLinear_apply, Fin.sum_univ_two, add_smul]
    abel
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `jH` is injective for `k = 2`.
    intro a b hab
    obtain ⟨pa, hpa, rfl⟩ := hmkH_surj wallObstructionComplex a
    obtain ⟨pb, hpb, rfl⟩ := hmkH_surj wallObstructionComplex b
    change HomologicalComplex.homologyMap wallObstructionEmbed 2 _ =
      HomologicalComplex.homologyMap wallObstructionEmbed 2 _ at hab
    rw [hmkH_nat, hmkH_nat] at hab
    have heqY : wallObstructionEmbed.f 2 pa = wallObstructionEmbed.f 2 pb :=
      hY_mkH_inj _ _ hab
    have h1 : pa.1 = pb.1 := by
      have hproj := congrArg (domChainProjMoore.f 2) heqY
      have ha' := congrArg (fun φ : wallObstructionComplex.X 2 ⟶ C_M.X 2 ↦ φ pa)
        (HomologicalComplex.congr_hom hembed_proj 2)
      have hb' := congrArg (fun φ : wallObstructionComplex.X 2 ⟶ C_M.X 2 ↦ φ pb)
        (HomologicalComplex.congr_hom hembed_proj 2)
      exact ha'.symm.trans (hproj.trans hb')
    have h2 : pa.2 = pb.2 := by
      apply Subtype.ext; funext i
      have hext := congrArg (fun w ↦ domExtractSpheres w i) heqY
      change domExtractSpheres (domChainInclMoore.f 2 pa.1 + pa.2.1 0 • domSphereChain 0 +
        pa.2.1 1 • domSphereChain 1) i =
        domExtractSpheres (domChainInclMoore.f 2 pb.1 + pb.2.1 0 • domSphereChain 0 +
        pb.2.1 1 • domSphereChain 1) i at hext
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        domExtractSpheres_domChainInclMoore, zero_add, domExtractSpheres_domSphereChain] at hext
      fin_cases i
      · simpa only [Fin.zero_eta, ↓reduceIte, show ¬ ((0 : Fin 2) = 1) by decide, mul_one, mul_zero,
          add_zero, zero_add] using hext
      · simpa only [Fin.mk_one, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide, mul_one, mul_zero,
          add_zero, zero_add] using hext
    exact hmkH_congr (Prod.ext h1 h2)
  · -- (2) `uH.hom (jH a) ∈ LinearMap.range eZ.hom`.
    intro a
    obtain ⟨xp, hxp, rfl⟩ := hmkH_surj wallObstructionComplex a
    let x : C_M.X 2 := xp.1
    let p : c23ProjectiveModule.carrier := xp.2
    have hx : C_M.d 2 1 x = 0 := congrArg Prod.fst hxp
    obtain ⟨w, hw⟩ := p.2
    refine ⟨uH.hom (mkH C_Y (domChainInclMoore.f 2 x + w 0 • domSphereChain 0 +
      w 1 • domSphereChain 1) (hCycle_d x hx w)), ?_⟩
    change eZ _ = uH.hom (HomologicalComplex.homologyMap wallObstructionEmbed 2 _)
    rw [hCycle_eZ x hx w, hmkH_nat]
    congr 1
    exact hmkH_congr (by
      change domChainInclMoore.f 2 x + (rightMulLinear c23Idempotent w) 0 • domSphereChain 0 +
        (rightMulLinear c23Idempotent w) 1 • domSphereChain 1 =
        domChainInclMoore.f 2 x + p.1 0 • domSphereChain 0 + p.1 1 • domSphereChain 1
      rw [hw])
  · -- (3) `∀ y, ∃ a, uH.hom (jH a) = eZ y`.
    intro y
    obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso uH.hom).2 y
    obtain ⟨z, hz, rfl⟩ := hmkH_surj C_Y y'
    let x : C_M.X 2 := domChainProjMoore.f 2 z
    have hx : C_M.d 2 1 x = 0 := by
      have hcomm := congrArg (fun φ : C_Y.X 2 ⟶ C_M.X 1 ↦ φ z) (domChainProjMoore.comm 2 1)
      change C_M.d 2 1 (domChainProjMoore.f 2 z) = domChainProjMoore.f 1 (C_Y.d 2 1 z) at hcomm
      rw [hcomm, hz, map_zero]
    let v : Fin 2 → C23Ring := domExtractSpheres z
    let p : c23ProjectiveModule.carrier := ⟨rightMulLinear c23Idempotent v, v, rfl⟩
    let xp : wallObstructionComplex.X 2 := (x, p)
    have hxp : wallObstructionComplex.d 2 1 xp = 0 := Prod.ext hx rfl
    refine ⟨mkH wallObstructionComplex xp hxp, ?_⟩
    have hz_eq : z = domChainInclMoore.f 2 x + v 0 • domSphereChain 0 + v 1 • domSphereChain 1 :=
      domChain_split_two z
    have hmk_z : wallMkH 2 C_Y z hz = mkH C_Y (domChainInclMoore.f 2 x + v 0 • domSphereChain 0 +
        v 1 • domSphereChain 1) (hCycle_d x hx v) := hmkH_congr hz_eq
    rw [hmk_z, hCycle_eZ x hx v]
    change uH.hom (HomologicalComplex.homologyMap wallObstructionEmbed 2 _) = _
    rw [hmkH_nat]
    congr 1
private lemma wallObs_range_eq_ne_two (k : ℕ) (hk2 : k ≠ 2) :
    let eZ : (coverChainComplex wallAlphaZ).homology k ⟶
        (coverChainComplex wallAlphaZ).homology k :=
      HomologicalComplex.homologyMap
        (coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ) k
    let uH : (coverNormalizedChainComplex wallDominatorAlpha).homology k ≅
        (coverChainComplex wallAlphaZ).homology k :=
      @asIso _ _ _ _ (HomologicalComplex.homologyMap wallObsU k)
        ((quasiIsoAt_iff_isIso_homologyMap wallObsU k).1 ((quasiIso_iff wallObsU).1 inferInstance k))
    let jH : wallObstructionComplex.homology k ⟶
        (coverNormalizedChainComplex wallDominatorAlpha).homology k :=
      HomologicalComplex.homologyMap wallObstructionEmbed k
    Function.Injective jH ∧
      (∀ x : wallObstructionComplex.homology k, uH.hom (jH x) ∈ LinearMap.range eZ.hom) ∧
      (∀ y : (coverChainComplex wallAlphaZ).homology k,
        ∃ x : wallObstructionComplex.homology k, uH.hom (jH x) = eZ y) := by
  intro eZ uH jH
  let C_M := coverNormalizedChainComplex mooreAlpha
  let C_Y := coverNormalizedChainComplex wallDominatorAlpha
  let C_Z := coverChainComplex wallAlphaZ
  let iMD := wallObsInclMoore
  let pMD := wallObsProjMoore
  have hiMD_embed := wallObsInclMoore_comp_embed
  have hembed_proj := wallObsEmbed_comp_proj
  have hmoore_fixed := wallObs_moore_fixed
  let mkH := wallMkH k
  have hmkH_nat := @wallMkH_nat k
  have hmkH_surj := @wallMkH_surj k
  have hmkH_congr := @wallMkH_congr k
  have hD_proj : ∀ p : wallObstructionComplex.X k, iMD.f k (pMD.f k p) = p := by
    match k, hk2 with
    | 0, _ => intro p; exact Prod.ext rfl rfl
    | 1, _ => intro p; exact Prod.ext rfl rfl
    | _ + 3, _ => intro p; exact Prod.ext rfl rfl
  have hj_bij : Function.Bijective jH := by
    have hleft : ∀ a : wallObstructionComplex.homology k,
        HomologicalComplex.homologyMap (domChainProjMoore ≫ iMD) k (jH a) = a := by
      intro a
      obtain ⟨p, hp, rfl⟩ := hmkH_surj wallObstructionComplex a
      change HomologicalComplex.homologyMap (domChainProjMoore ≫ iMD) k
        (HomologicalComplex.homologyMap wallObstructionEmbed k (mkH wallObstructionComplex p hp)) = _
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, ← Category.assoc,
        hembed_proj, hmkH_nat]
      exact hmkH_congr (hD_proj p)
    have hright : ∀ b : C_Y.homology k,
        jH (HomologicalComplex.homologyMap (domChainProjMoore ≫ iMD) k b) = b := by
      intro b
      obtain ⟨z, hz, rfl⟩ := hmkH_surj C_Y b
      change HomologicalComplex.homologyMap wallObstructionEmbed k
        (HomologicalComplex.homologyMap (domChainProjMoore ≫ iMD) k (mkH C_Y z hz)) = _
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, Category.assoc,
        hiMD_embed, hmkH_nat]
      exact hmkH_congr (domChain_split_ne_two hk2 z)
    exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  have heZ_id : ∀ y : C_Z.homology k, eZ y = y := by
    intro y
    obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso uH.hom).2 y
    obtain ⟨z, hz, rfl⟩ := hmkH_surj C_Y y'
    have hz' : C_M.d k (k - 1) (domChainProjMoore.f k z) = 0 := by
      have hcomm := congrArg (fun φ : C_Y.X k ⟶ C_M.X (k - 1) ↦ φ z)
        (domChainProjMoore.comm k (k - 1))
      change C_M.d k (k - 1) (domChainProjMoore.f k z) = domChainProjMoore.f (k - 1) (C_Y.d k (k - 1) z) at hcomm
      rw [hcomm, hz, map_zero]
    have hmor : HomologicalComplex.homologyMap domChainInclMoore k ≫ uH.hom ≫ eZ =
        HomologicalComplex.homologyMap domChainInclMoore k ≫ uH.hom := by
      change HomologicalComplex.homologyMap domChainInclMoore k ≫
          HomologicalComplex.homologyMap wallObsU k ≫
          HomologicalComplex.homologyMap
            (coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ) k =
        HomologicalComplex.homologyMap domChainInclMoore k ≫
          HomologicalComplex.homologyMap wallObsU k
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ← HomologicalComplex.homologyMap_comp, hmoore_fixed]
    have h1 := congrArg (fun ψ : C_M.homology k ⟶ C_Z.homology k ↦
      ψ (mkH C_M (domChainProjMoore.f k z) hz')) hmor
    change eZ (uH.hom (HomologicalComplex.homologyMap domChainInclMoore k _)) =
      uH.hom (HomologicalComplex.homologyMap domChainInclMoore k _) at h1
    rw [hmkH_nat domChainInclMoore _ hz'] at h1
    have hz_incl : C_Y.d k (k - 1) (domChainInclMoore.f k (domChainProjMoore.f k z)) = 0 := by
      rw [domChain_split_ne_two hk2 z]; exact hz
    have hmk_eq : wallMkH k C_Y (domChainInclMoore.f k (domChainProjMoore.f k z)) hz_incl =
        wallMkH k C_Y z hz :=
      wallMkH_congr k (h₁ := hz_incl) (h₂ := hz) (domChain_split_ne_two hk2 z)
    rwa [hmk_eq] at h1
  refine ⟨hj_bij.1, fun x ↦ ⟨uH.hom (jH x), heZ_id _⟩, fun y ↦ ?_⟩
  obtain ⟨y', hy'⟩ := (ConcreteCategory.bijective_of_isIso uH.hom).2 y
  obtain ⟨x, hx⟩ := hj_bij.2 y'
  exact ⟨x, by rw [hx, hy', heZ_id]⟩

/-- `wallObstructionMap` is a quasi-isomorphism. -/
instance quasiIso_wallObstructionMap : QuasiIso wallObstructionMap := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmap_eq : wallObstructionMap =
      wallObstructionEmbed ≫ wallObsU ≫
        coverChainComplexLeg wallEndo wallAlphaZ wallEndo_comp_alphaZ 0 := by
    ext n x; rfl
  rw [hmap_eq, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  let eZ : (coverChainComplex wallAlphaZ).homology k ⟶
      (coverChainComplex wallAlphaZ).homology k :=
    HomologicalComplex.homologyMap
      (coverChainComplexEndo wallEndo wallAlphaZ wallEndo_comp_alphaZ) k
  let leg0 : (coverChainComplex wallAlphaZ).homology k ⟶
      (coverChainComplex wallAlpha).homology k :=
    HomologicalComplex.homologyMap
      (coverChainComplexLeg wallEndo wallAlphaZ wallEndo_comp_alphaZ 0) k
  let uH : (coverNormalizedChainComplex wallDominatorAlpha).homology k ≅
      (coverChainComplex wallAlphaZ).homology k :=
    @asIso _ _ _ _ (HomologicalComplex.homologyMap wallObsU k)
      ((quasiIsoAt_iff_isIso_homologyMap wallObsU k).1 ((quasiIso_iff wallObsU).1 inferInstance k))
  let jH : wallObstructionComplex.homology k ⟶
      (coverNormalizedChainComplex wallDominatorAlpha).homology k :=
    HomologicalComplex.homologyMap wallObstructionEmbed k
  have hbij := bijective_coverChainComplexLeg_zero_range wallEndo wallAlphaZ wallEndo_comp_alphaZ
    wallEndoHomotopy wallEndoHomotopy_alpha k
  have hgoal : Function.Injective jH ∧
      (∀ x : wallObstructionComplex.homology k, uH.hom (jH x) ∈ LinearMap.range eZ.hom) ∧
      (∀ y : (coverChainComplex wallAlphaZ).homology k,
        ∃ x : wallObstructionComplex.homology k, uH.hom (jH x) = eZ y) := by
    by_cases hk2 : k = 2
    · subst hk2; exact wallObs_range_eq_two
    · exact wallObs_range_eq_ne_two k hk2
  obtain ⟨hj_inj, himg, hsurj⟩ := hgoal
  have hbij_comp : Function.Bijective (jH ≫ uH.hom ≫ leg0) := by
    constructor
    · intro a b hab
      have ha := himg a
      have hb := himg b
      have heq_sub : (⟨uH.hom (jH a), ha⟩ : LinearMap.range eZ.hom) = ⟨uH.hom (jH b), hb⟩ :=
        hbij.1 hab
      have hu_eq : uH.hom (jH a) = uH.hom (jH b) := congrArg Subtype.val heq_sub
      exact hj_inj ((ConcreteCategory.bijective_of_isIso uH.hom).1 hu_eq)
    · intro w
      obtain ⟨⟨z, y, hy⟩, hzw⟩ := hbij.2 w
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨x, ?_⟩
      change leg0 (uH.hom (jH x)) = w
      rw [hx, hy]
      exact hzw
  exact (ConcreteCategory.isIso_iff_bijective (jH ≫ uH.hom ≫ leg0)).2 hbij_comp

/-- **HTT Remark 5.4.1.6 (non-finiteness obstruction).** The compact Kan complex
`wallCounterexample` receives no geometric weak equivalence from any finite simplicial set. -/
theorem not_exists_finite_weakEquivalence_wallCounterexample :
    ¬ ∃ (K : SSet.{0}), K.Finite ∧ ∃ f : K ⟶ wallCounterexample.obj,
      simplicialGeometricWeakEquivalences f := by
  intro hfin
  have hzero : wallEulerChar wallObstructionComplex 3 = 0 :=
    wallEulerChar_eq_zero_of_finite_weakEquivalence wallAlpha wallObstructionComplex 3
      wallObstructionComplex_subsingleton wallObstructionMap hfin
  exact wallEulerChar_wallObstructionComplex_ne_zero hzero

/-- Equivalently, `|wallCounterexample|` is not homotopy equivalent to any finite CW complex. -/
theorem not_exists_finiteCW_homotopyEquiv_wallCounterexample :
    ¬ ∃ (T : TopCat.{0}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T |wallCounterexample.obj|) := by
  rw [← exists_finite_originalKan_model_iff_finiteCW wallCounterexample.obj]
  exact not_exists_finite_weakEquivalence_wallCounterexample

/-! ### Universe-polymorphic statement -/

/-- `SSet.uliftFunctor` preserves `SSet.Finite`. -/
private lemma finite_uliftFunctor_obj (Y : SSet.{0}) [Y.Finite] :
    (SSet.uliftFunctor.{u, 0}.obj Y).Finite := by
  have hdeg : ∀ (n : ℕ) (x : (SSet.uliftFunctor.{u, 0}.obj Y) _⦋n⦌),
      x ∈ (SSet.uliftFunctor.{u, 0}.obj Y).degenerate n ↔ x.down ∈ Y.degenerate n := by
    intro n x
    cases n with
    | zero => simp [SSet.degenerate_zero]
    | succ n =>
      simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
      constructor
      · rintro ⟨i, τ, hτ⟩; exact ⟨i, τ.down, congrArg ULift.down hτ⟩
      · rintro ⟨i, τ, hτ⟩; exact ⟨i, ULift.up τ, ULift.ext hτ⟩
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := Y)
  have hdim : (SSet.uliftFunctor.{u, 0}.obj Y).HasDimensionLT d := by
    rw [SSet.hasDimensionLT_iff]
    intro n hn
    ext x
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true, hdeg]
    rw [(SSet.hasDimensionLT_iff Y d).1 hd n hn]; trivial
  have hfin : ∀ n : ℕ, Finite ((SSet.uliftFunctor.{u, 0}.obj Y).nonDegenerate n) := by
    intro n
    have : Finite (Y.nonDegenerate n) := inferInstance
    let e : (SSet.uliftFunctor.{u, 0}.obj Y).nonDegenerate n ≃ Y.nonDegenerate n :=
      { toFun := fun p ↦ ⟨p.1.down, by
          have hp := p.2
          rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hp ⊢
          rwa [hdeg] at hp⟩
        invFun := fun q ↦ ⟨ULift.up q.1, by
          let uq : (SSet.uliftFunctor.{u, 0}.obj Y) _⦋n⦌ := ULift.up q.1
          change uq ∈ (SSet.uliftFunctor.{u, 0}.obj Y).nonDegenerate n
          rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, hdeg]
          exact (SSet.mem_nonDegenerate_iff_notMem_degenerate Y q.1).1 q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Finite.of_equiv _ e.symm
  exact SSet.finite_of_hasDimensionLT _ d (fun i _ ↦ hfin i)

/-- **HTT Remark 5.4.1.6 (in every universe `u`).** In the ∞-category of spaces `spaces.{u}`,
there exists a compact Kan complex `X` that receives no geometric weak equivalence from any finite
simplicial set (equivalently, `|X|` is not homotopy equivalent to any finite CW complex). -/
theorem exists_isCompactObject_not_weakEquivalence_finite :
    ∃ X : KanCat.{u},
      IsCompactObject.{u + 1, u} (spaces.ofKan X) ∧
      (¬ ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X.obj, simplicialGeometricWeakEquivalences f) ∧
      (¬ ∃ T : TopCat.{u}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |X.obj|)) := by
  let L := SSet.uliftFunctor.{u, 0}
  have hKan : (L.obj wallCounterexample.obj).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff wallCounterexample.obj).2
      wallCounterexample.property
  let X : KanCat.{u} := ⟨L.obj wallCounterexample.obj, hKan⟩
  have hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X) := by
    rw [isCompactObject_spaces_iff]
    refine ⟨L.obj wallDominator, finite_uliftFunctor_obj wallDominator, ?_⟩
    -- Lift the retract `wallCounterexample ⟶ wallZ ⟶ wallCounterexample` and anodyne `wallEta` along `L`!
    obtain ⟨rZ⟩ := retract_rawTelescope_of_pointedIdempotent wallEndo wallEndo_base
      wallEndoHomotopy wallEndoHomotopy_base
    have hZKan : (L.obj wallZ).KanComplex :=
      (LeanFormalizations.Quasicategories.kanComplex_ulift_iff wallZ).2 inferInstance
    obtain ⟨i0, p0, ⟨H0⟩⟩ :=
      (nonempty_retract_toKanHomotopyCategory_iff wallCounterexample.obj wallZ).1 ⟨rZ⟩
    have hLretract : Nonempty (Retract (toKanHomotopyCategory.obj X.obj)
        (toKanHomotopyCategory.obj (L.obj wallZ))) := by
      rw [nonempty_retract_toKanHomotopyCategory_iff]
      refine ⟨L.map i0, L.map p0, ⟨{
        h :=
          { app := fun d ↦ TypeCat.ofHom fun p ↦
              ULift.up (H0.h.app d (p.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.2)))
            naturality := fun d e θ ↦ by
              ext ⟨a, t⟩
              exact congrArg ULift.up (congrArg (fun φ : (wallCounterexample.obj ⊗ Δ[1]).obj d ⟶
                wallCounterexample.obj.obj e ↦ φ (a.down, stdSimplex.objEquiv.symm
                  (stdSimplex.objEquiv t))) (H0.h.naturality θ)) }
        h₀ := by
          ext d a
          exact congrArg ULift.up (congrArg (fun φ : wallCounterexample.obj.obj d ⟶
            wallCounterexample.obj.obj d ↦ φ a.down) (NatTrans.congr_app H0.h₀ d))
        h₁ := by
          ext d a
          exact congrArg ULift.up (congrArg (fun φ : wallCounterexample.obj.obj d ⟶
            wallCounterexample.obj.obj d ↦ φ a.down) (NatTrans.congr_app H0.h₁ d))
        rel := by ext d ⟨x, _⟩; exact x.2.elim }⟩⟩
    obtain ⟨rLZ⟩ := hLretract
    have hLeta : simplicialGeometricWeakEquivalences (L.map wallEta) :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff wallEta).2
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions anodyneExtensions_wallEta)
    have : IsIso (toKanHomotopyCategory.map (L.map wallEta)) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hLeta
    let e := asIso (toKanHomotopyCategory.map (L.map wallEta))
    exact ⟨{
      i := rLZ.i ≫ e.inv
      r := e.hom ≫ rLZ.r
      retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact rLZ.retract }⟩
  have hNotFin : ¬ ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X.obj,
      simplicialGeometricWeakEquivalences f := by
    rintro ⟨K, hK, f, hf⟩
    have : K.Finite := hK
    have hsmall : ∀ d : SimplexCategoryᵒᵖ, Small.{0} (K.obj d) := fun d ↦ by
      have : Finite (K.obj d) := inferInstance
      let _ := Fintype.ofFinite (K.obj d)
      infer_instance
    let K₀ : SSet.{0} :=
      { obj := fun d ↦ Shrink.{0} (K.obj d)
        map := fun {d e} θ ↦ TypeCat.ofHom fun x ↦
          equivShrink (K.obj e) (K.map θ ((equivShrink (K.obj d)).symm x))
        map_id := fun d ↦ by
          ext x
          simp
        map_comp := fun {d e g} θ₁ θ₂ ↦ by
          ext x
          simp }
    let eK : L.obj K₀ ≅ K :=
      NatIso.ofComponents (fun d ↦ Equiv.toIso (Equiv.ulift.trans (equivShrink (K.obj d)).symm))
        (fun {d e} θ ↦ by
          ext ⟨x⟩
          change (equivShrink (K.obj e)).symm
              (equivShrink (K.obj e) (K.map θ ((equivShrink (K.obj d)).symm x))) =
            K.map θ ((equivShrink (K.obj d)).symm x)
          exact Equiv.symm_apply_apply _ _)
    have hK₀_fin : K₀.Finite := by
      have hdeg : ∀ (n : ℕ) (x : K₀ _⦋n⦌),
          x ∈ K₀.degenerate n ↔ (eK.hom.app (op ⦋n⦌) (ULift.up x)) ∈ K.degenerate n := by
        intro n x
        cases n with
        | zero => simp [SSet.degenerate_zero]
        | succ n =>
          simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
          constructor
          · rintro ⟨i, τ, rfl⟩
            refine ⟨i, eK.hom.app (op ⦋n⦌) (ULift.up τ), ?_⟩
            exact (congrArg (fun φ : (L.obj K₀) _⦋n⦌ ⟶ K _⦋n + 1⦌ ↦ φ (ULift.up τ))
              (eK.hom.naturality (SimplexCategory.σ i).op)).symm
          · rintro ⟨i, τ, hτ⟩
            refine ⟨i, (eK.inv.app (op ⦋n⦌) τ).down, ?_⟩
            have h1 := congrArg (fun φ : K _⦋n⦌ ⟶ (L.obj K₀) _⦋n + 1⦌ ↦ φ τ)
              (eK.inv.naturality (SimplexCategory.σ i).op)
            have h2 : eK.inv.app (op ⦋n + 1⦌) (eK.hom.app (op ⦋n + 1⦌) (ULift.up x)) =
                ULift.up x :=
              congrArg (fun φ : (L.obj K₀) _⦋n + 1⦌ ⟶ (L.obj K₀) _⦋n + 1⦌ ↦ φ (ULift.up x))
                (NatTrans.congr_app eK.hom_inv_id (op ⦋n + 1⦌))
            have h3 := congrArg (eK.inv.app (op ⦋n + 1⦌)) hτ
            rw [h2] at h3
            exact congrArg ULift.down (h1.symm.trans h3)
      obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := K)
      have : K₀.HasDimensionLT d := by
        rw [SSet.hasDimensionLT_iff]; intro n hn; ext x
        simp only [Set.top_eq_univ, Set.mem_univ, iff_true, hdeg]
        rw [(SSet.hasDimensionLT_iff K d).1 hd n hn]; trivial
      have hfin0 : ∀ n : ℕ, Finite (K₀.nonDegenerate n) := by
        intro n
        have : Finite (K.nonDegenerate n) := inferInstance
        let eqv : K₀.nonDegenerate n ≃ K.nonDegenerate n :=
          { toFun := fun p ↦ ⟨eK.hom.app (op ⦋n⦌) (ULift.up p.1), by
              have hp := p.2
              rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hp ⊢
              rwa [hdeg] at hp⟩
            invFun := fun q ↦ ⟨(eK.inv.app (op ⦋n⦌) q.1).down, by
              have hinv : eK.hom.app (op ⦋n⦌) (ULift.up (eK.inv.app (op ⦋n⦌) q.1).down) = q.1 :=
                congrArg (fun φ : K _⦋n⦌ ⟶ K _⦋n⦌ ↦ φ q.1)
                  (NatTrans.congr_app eK.inv_hom_id (op ⦋n⦌))
              have hq := q.2
              rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hq ⊢
              rwa [hdeg, hinv]⟩
            left_inv := fun p ↦ Subtype.ext (congrArg ULift.down
              (congrArg (fun φ : (L.obj K₀) _⦋n⦌ ⟶ (L.obj K₀) _⦋n⦌ ↦ φ (ULift.up p.1))
                (NatTrans.congr_app eK.hom_inv_id (op ⦋n⦌))))
            right_inv := fun q ↦ Subtype.ext
              (congrArg (fun φ : K _⦋n⦌ ⟶ K _⦋n⦌ ↦ φ q.1)
                (NatTrans.congr_app eK.inv_hom_id (op ⦋n⦌))) }
        exact Finite.of_equiv _ eqv.symm
      exact SSet.finite_of_hasDimensionLT _ d (fun i _ ↦ hfin0 i)
    let f₀ : K₀ ⟶ wallCounterexample.obj :=
      { app := fun d ↦ TypeCat.ofHom fun x ↦ ((eK.hom ≫ f).app d (ULift.up x)).down
        naturality := fun d e θ ↦ by
          ext x
          exact congrArg ULift.down
            (congrArg (fun φ : (L.obj K₀).obj d ⟶ X.obj.obj e ↦ φ (ULift.up x))
              ((eK.hom ≫ f).naturality θ)) }
    have hLf₀ : L.map f₀ = eK.hom ≫ f := by ext d ⟨x⟩; rfl
    have hf₀ : simplicialGeometricWeakEquivalences f₀ := by
      rw [← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff, hLf₀]
      have : IsIso eK.hom := Iso.isIso_hom eK
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hf
    exact not_exists_finite_weakEquivalence_wallCounterexample ⟨K₀, hK₀_fin, f₀, hf₀⟩
  refine ⟨X, hCompact, hNotFin, ?_⟩
  rw [← exists_finite_originalKan_model_iff_finiteCW X.obj]
  exact hNotFin

end NonFiniteness

end

end HigherToposTheory