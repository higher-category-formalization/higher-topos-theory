module

public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Simplicial 2-sphere, `π₁`-action on `π₂`, and equivariant Hurewicz homomorphism

This module provides the purely simplicial homotopy-theoretic bridge needed to realize
algebraic idempotents in `M₂(ℤ[G])` as homotopy idempotents on finite complexes and track
their effect on covering homology:

* `simSphere2`: the simplicial 2-sphere `Δ[2] / ∂Δ[2]`, its finiteness, universal property
  for pointed 2-simplices (`simSphere2.desc`), and constancy of all maps `simSphere2 ⟶ BG G`.
* `nonempty_relativeHomotopy_of_mk_eq`: equality in `SimplicialHomotopyGroup X (n + 1) x`
  yields a relative homotopy `SSet.RelativeMorphism.Homotopy p q`.
* `PtSimplex.ActionStruct` and `pi1Action`: the monodromy action of `π₁(Z, z)` on `π₂(Z, z)`
  for a Kan complex `Z`, constructed via anodyne pushout-product horn/prism filling, together
  with multiplicativity, distributivity, and naturality.
* `simplicialHurewicz`: for a commutative group `G` and `α : Z ⟶ BG G`, the `ℤ[G]`-linear
  equivariant Hurewicz homomorphism from `Additive (SimplicialHomotopyGroup Z 2 z)` to
  `(coverNormalizedChainComplex α).homology 2`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Simplicial 2-sphere `Δ[2] / ∂Δ[2]` -/

/-- The simplicial 2-sphere `Δ[2] / ∂Δ[2]`, obtained by collapsing `∂Δ[2]` to `Δ[0]`. -/
abbrev simSphere2 : SSet.{u} :=
  pushout (SSet.boundary.{u} 2).ι (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))

namespace simSphere2

/-- The characteristic 2-simplex `Δ[2] ⟶ simSphere2`. -/
def cell : (Δ[2] : SSet.{u}) ⟶ simSphere2.{u} :=
  pushout.inl _ _

/-- The basepoint inclusion `Δ[0] ⟶ simSphere2`. -/
def pt : (Δ[0] : SSet.{u}) ⟶ simSphere2.{u} :=
  pushout.inr _ _

/-- The basepoint vertex of `simSphere2`. -/
def baseVertex : simSphere2.{u} _⦋0⦌ :=
  SSet.yonedaEquiv pt

lemma pt_eq_const : pt.{u} = SSet.const baseVertex.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

lemma boundary_cell :
    (SSet.boundary.{u} 2).ι ≫ cell.{u} = SSet.const baseVertex.{u} := by
  calc (SSet.boundary.{u} 2).ι ≫ cell.{u}
      = SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}) ≫ pt.{u} := pushout.condition
    _ = SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}) ≫ SSet.const baseVertex.{u} := by
        rw [pt_eq_const]
    _ = SSet.const baseVertex.{u} := SSet.comp_const _ _

/-- `simSphere2` is a finite simplicial set. -/
instance finite : simSphere2.{u}.Finite := by
  refine finite_of_isColimit (colimit.isColimit (span (SSet.boundary.{u} 2).ι
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u})))) (fun j ↦ ?_)
  rcases j with _ | (_ | _) <;> dsimp <;> infer_instance

/-- Helper: boundary condition of a `PtSimplex` written as `const x`. -/
lemma ptSimplex_comm {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} (p : X.PtSimplex n x) :
    (SSet.boundary.{u} n).ι ≫ p.map = SSet.const x := by
  rw [p.comm, SSet.const_comp]
  rfl

/-- The `i`-th face inclusion `Δ[n] ⟶ ∂Δ[n + 1]`. -/
def boundaryFace (n : ℕ) (i : Fin (n + 2)) :
    (Δ[n] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ i) (by
    rw [stdSimplex.range_δ]
    intro d x hx
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨i, fun ⟨k, hk⟩ ↦ ?_⟩
    rw [stdSimplex.mem_face_iff] at hx
    have hxk := hx k
    simp only [Finset.mem_compl, Finset.mem_singleton] at hxk
    exact hxk hk)

@[reassoc (attr := simp)]
lemma boundaryFace_ι (n : ℕ) (i : Fin (n + 2)) :
    boundaryFace.{u} n i ≫ (SSet.boundary.{u} (n + 1)).ι = stdSimplex.δ i :=
  Subcomplex.lift_ι _ _

/-- Helper: every face of a pointed `(n+1)`-simplex is constant at the basepoint. -/
lemma ptSimplex_δ {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} (p : X.PtSimplex (n + 1) x)
    (i : Fin (n + 2)) :
    stdSimplex.δ i ≫ p.map = SSet.const x := by
  rw [← boundaryFace_ι n i, Category.assoc, ptSimplex_comm, SSet.comp_const]

/-- Universal property of `simSphere2`: a pointed 2-simplex `p : X.PtSimplex 2 x` descends
to a simplicial map `simSphere2 ⟶ X`. -/
def desc {X : SSet.{u}} {x : X _⦋0⦌} (p : X.PtSimplex 2 x) : simSphere2.{u} ⟶ X :=
  pushout.desc p.map (SSet.const x) (by
    rw [SSet.comp_const]
    exact ptSimplex_comm p)

@[reassoc (attr := simp)]
lemma cell_desc {X : SSet.{u}} {x : X _⦋0⦌} (p : X.PtSimplex 2 x) :
    cell ≫ desc p = p.map :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma pt_desc {X : SSet.{u}} {x : X _⦋0⦌} (p : X.PtSimplex 2 x) :
    pt ≫ desc p = SSet.const x :=
  pushout.inr_desc _ _ _

lemma desc_baseVertex {X : SSet.{u}} {x : X _⦋0⦌} (p : X.PtSimplex 2 x) :
    (desc p).app (op ⦋0⦌) baseVertex = x := by
  have h := congrArg SSet.yonedaEquiv (pt_desc p)
  rw [SSet.yonedaEquiv_const, pt_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  exact h

@[reassoc]
lemma desc_comp {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (p : X.PtSimplex 2 x) (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x = y) :
    desc p ≫ f = desc (p.pushforward' f y hf) := by
  apply pushout.hom_ext
  · change cell ≫ desc p ≫ f = cell ≫ desc (p.pushforward' f y hf)
    rw [← Category.assoc, cell_desc, cell_desc]
    rfl
  · change pt ≫ desc p ≫ f = pt ≫ desc (p.pushforward' f y hf)
    rw [← Category.assoc, pt_desc, pt_desc, SSet.const_comp, hf]

/-- The canonical vertex of `BG G`. -/
def bgVertex (G : Type u) [Group G] : (BG G) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star G)

/-- Every simplicial map `simSphere2 ⟶ BG G` is constant. -/
theorem hom_BG_eq_const {G : Type u} [Group G] (β : simSphere2.{u} ⟶ BG G) :
    β = SSet.const (bgVertex G) := by
  apply pushout.hom_ext
  · change cell ≫ β = cell ≫ SSet.const (bgVertex G)
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    let c : ComposableArrows (SingleObj G) 2 := SSet.yonedaEquiv (cell ≫ β)
    have hδ : ∀ i : Fin 3, (BG G).δ i c = SSet.yonedaEquiv (SSet.const (bgVertex G)) := by
      intro i
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hfac : stdSimplex.δ i ≫ cell = SSet.const baseVertex.{u} := by
        rw [← boundaryFace_ι 1 i, Category.assoc, boundary_cell, SSet.comp_const]
      rw [hfac, SSet.const_comp]
      apply congrArg SSet.yonedaEquiv
      have h0 : β.app (op ⦋0⦌) baseVertex = bgVertex G :=
        ComposableArrows.ext₀ rfl
      rw [h0]
    have h01 : c.map' 0 1 (by decide) (by decide) = 𝟙 (SingleObj.star G) :=
      congrArg (fun d : ComposableArrows (SingleObj G) 1 ↦ d.hom) (hδ 2)
    have h12 : c.map' 1 2 (by decide) (by decide) = 𝟙 (SingleObj.star G) :=
      congrArg (fun d : ComposableArrows (SingleObj G) 1 ↦ d.hom) (hδ 0)
    have hconst01 : (SSet.yonedaEquiv (SSet.const (bgVertex G) : (Δ[2] : SSet.{u}) ⟶ BG G)).map'
        0 1 (by decide) (by decide) = 𝟙 (SingleObj.star G) := rfl
    have hconst12 : (SSet.yonedaEquiv (SSet.const (bgVertex G) : (Δ[2] : SSet.{u}) ⟶ BG G)).map'
        1 2 (by decide) (by decide) = 𝟙 (SingleObj.star G) := rfl
    exact ComposableArrows.ext₂ rfl rfl rfl (by simpa [c, hconst01] using h01)
      (by simpa [c, hconst12] using h12)
  · change pt ≫ β = pt ≫ SSet.const (bgVertex G)
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl

/-- Descend a map `Φ : Δ[2] ⊗ Δ[1] ⟶ X` whose restriction to `∂Δ[2] ⊗ Δ[1]` factors through
`γ : Δ[1] ⟶ X` to a simplicial homotopy `simSphere2 ⊗ Δ[1] ⟶ X`. -/
def homotopyOfPrism {X : SSet.{u}} {x : X _⦋0⦌} {p q : X.PtSimplex 2 x}
    (γ : X.PtSimplex 1 x) (Φ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h0 : SSet.ι₀ ≫ Φ = p.map) (h1 : SSet.ι₁ ≫ Φ = q.map)
    (hb : ((SSet.boundary.{u} 2).ι ▷ Δ[1]) ≫ Φ = snd _ _ ≫ γ.map) :
    SSet.Homotopy (desc p) (desc q) := by
  let hIso := (IsPushout.of_hasPushout (SSet.boundary.{u} 2).ι
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
  let Hmap : simSphere2.{u} ⊗ Δ[1] ⟶ X :=
    hIso.desc Φ (snd _ _ ≫ γ.map) (by
      change ((SSet.boundary.{u} 2).ι ▷ Δ[1]) ≫ Φ =
        (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}) ▷ Δ[1]) ≫ snd _ _ ≫ γ.map
      rw [hb, ← Category.assoc, whiskerRight_snd])
  have hcell : (cell ▷ (Δ[1] : SSet.{u})) ≫ Hmap = Φ := hIso.inl_desc _ _ _
  have hpt : (pt ▷ (Δ[1] : SSet.{u})) ≫ Hmap = snd _ _ ≫ γ.map := hIso.inr_desc _ _ _
  refine
    { h := Hmap
      h₀ := by
        apply pushout.hom_ext
        · change cell ≫ SSet.ι₀ ≫ Hmap = cell ≫ desc p
          rw [cell_desc, ← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hcell, h0]
        · change pt ≫ SSet.ι₀ ≫ Hmap = pt ≫ desc p
          rw [pt_desc, ← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hpt,
            ← Category.assoc]
          have hι0 : SSet.ι₀ (X := (Δ[0] : SSet.{u})) ≫ snd _ _ = stdSimplex.δ (1 : Fin 2) := by
            apply SSet.yonedaEquiv.injective
            ext i; fin_cases i; rfl
          rw [hι0]
          exact ptSimplex_δ γ 1
      h₁ := by
        apply pushout.hom_ext
        · change cell ≫ SSet.ι₁ ≫ Hmap = cell ≫ desc q
          rw [cell_desc, ← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hcell, h1]
        · change pt ≫ SSet.ι₁ ≫ Hmap = pt ≫ desc q
          rw [pt_desc, ← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hpt,
            ← Category.assoc]
          have hι1 : SSet.ι₁ (X := (Δ[0] : SSet.{u})) ≫ snd _ _ = stdSimplex.δ (0 : Fin 2) := by
            apply SSet.yonedaEquiv.injective
            ext i; fin_cases i; rfl
          rw [hι1]
          exact ptSimplex_δ γ 0
      rel := by
        ext m ⟨⟨_, hx⟩, _⟩
        exact False.elim hx }

lemma homotopyOfPrism_pt {X : SSet.{u}} {x : X _⦋0⦌} {p q : X.PtSimplex 2 x}
    (γ : X.PtSimplex 1 x) (Φ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h0 : SSet.ι₀ ≫ Φ = p.map) (h1 : SSet.ι₁ ≫ Φ = q.map)
    (hb : ((SSet.boundary.{u} 2).ι ▷ Δ[1]) ≫ Φ = snd _ _ ≫ γ.map) :
    (pt ▷ (Δ[1] : SSet.{u})) ≫ (homotopyOfPrism γ Φ h0 h1 hb).h = snd _ _ ≫ γ.map := by
  exact ((IsPushout.of_hasPushout (SSet.boundary.{u} 2).ι
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))).inr_desc _ _ _

/-- Descend a relative homotopy `RelativeMorphism.Homotopy p q` to a pointed homotopy on
`simSphere2`. -/
def homotopyOfRelative {X : SSet.{u}} {x : X _⦋0⦌} {p q : X.PtSimplex 2 x}
    (H : RelativeMorphism.Homotopy p q) :
    SSet.Homotopy (desc p) (desc q) :=
  homotopyOfPrism RelativeMorphism.const H.h H.h₀ H.h₁ (by
    rw [H.rel]
    ext d ⟨_, _⟩
    rfl)

lemma homotopyOfRelative_pt {X : SSet.{u}} {x : X _⦋0⦌} {p q : X.PtSimplex 2 x}
    (H : RelativeMorphism.Homotopy p q) :
    (pt ▷ (Δ[1] : SSet.{u})) ≫ (homotopyOfRelative H).h = SSet.const x := by
  rw [homotopyOfRelative, homotopyOfPrism_pt]
  ext d ⟨_, _⟩
  rfl

end simSphere2

/-! ### Part 2: From equality in `SimplicialHomotopyGroup` to `RelativeMorphism.Homotopy` -/

section RelStructToHomotopy

/-- Collapse the prism `Δ[n] ⊗ Δ[1]` onto `Δ[n+1]` by sending `(i, 0) ↦ i.castSucc` and
`(i, 1) ↦ i.castSucc` except `(n, 1) ↦ n + 1`. -/
private def prismCollapseMap (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app d := TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm <| SimplexCategory.Hom.mk
    ⟨fun k ↦
      if stdSimplex.asOrderHom p.1 k = Fin.last n ∧ stdSimplex.asOrderHom p.2 k = 1 then
        Fin.last (n + 1)
      else (stdSimplex.asOrderHom p.1 k).castSucc, by
      intro a b hab
      have h1 : stdSimplex.asOrderHom p.1 a ≤ stdSimplex.asOrderHom p.1 b :=
        (stdSimplex.asOrderHom p.1).monotone hab
      have h2 : stdSimplex.asOrderHom p.2 a ≤ stdSimplex.asOrderHom p.2 b :=
        (stdSimplex.asOrderHom p.2).monotone hab
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exfalso
        have h1' : stdSimplex.asOrderHom p.1 b = Fin.last n :=
          le_antisymm (Fin.le_last _) (ha.1 ▸ h1)
        have h2' : stdSimplex.asOrderHom p.2 b = 1 :=
          le_antisymm (Fin.le_last _) (ha.2 ▸ h2)
        exact hb ⟨h1', h2'⟩
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.2 h1⟩
  naturality _ _ _ := by
    ext ⟨_, _⟩
    apply stdSimplex.objEquiv.injective
    ext k
    rfl

private lemma ι₀_prismCollapseMap (n : ℕ) :
    SSet.ι₀ ≫ prismCollapseMap.{u} n = stdSimplex.δ (Fin.last (n + 1)) := by
  ext d x
  apply stdSimplex.objEquiv.injective
  ext k
  change ((if stdSimplex.asOrderHom x k = Fin.last n ∧ (0 : Fin 2) = 1 then
    Fin.last (n + 1) else (stdSimplex.asOrderHom x k).castSucc) : Fin (n + 2)).val =
    ((Fin.last (n + 1)).succAbove (stdSimplex.asOrderHom x k)).val
  simp [Fin.succAbove_last]

private lemma ι₁_prismCollapseMap (n : ℕ) :
    SSet.ι₁ ≫ prismCollapseMap.{u} n = stdSimplex.δ (Fin.last n).castSucc := by
  ext d x
  apply stdSimplex.objEquiv.injective
  ext k
  change ((if stdSimplex.asOrderHom x k = Fin.last n ∧ (1 : Fin 2) = 1 then
    Fin.last (n + 1) else (stdSimplex.asOrderHom x k).castSucc) : Fin (n + 2)).val =
    ((Fin.last n).castSucc.succAbove (stdSimplex.asOrderHom x k)).val
  by_cases h : stdSimplex.asOrderHom x k = Fin.last n
  · simp [h, Fin.succAbove]
  · simp only [h, false_and, ↓reduceIte, Fin.succAbove]
    have hlt : (stdSimplex.asOrderHom x k).castSucc < (Fin.last n).castSucc :=
      Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 h)
    simp [hlt]

/-- Any combinatorial `RelStruct p q (Fin.last n)` induces a relative homotopy
`RelativeMorphism.Homotopy q p`. -/
def relativeHomotopyOfRelStruct {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}
    {p q : X.PtSimplex n x} (h : p.RelStruct q (Fin.last n)) :
    RelativeMorphism.Homotopy q p where
  h := prismCollapseMap n ≫ h.map
  h₀ := by
    rw [← Category.assoc, ι₀_prismCollapseMap, ← Fin.succ_last, h.δ_succ_map]
  h₁ := by
    rw [← Category.assoc, ι₁_prismCollapseMap, h.δ_castSucc_map]
  rel := by
    ext ⟨⟨d⟩⟩ ⟨z, t⟩
    change h.map.app (op ⦋d⦌) ((prismCollapseMap n).app (op ⦋d⦌) (z.1, t)) =
      (SSet.const x : Δ[n] ⟶ X).app (op ⦋d⦌) z.1
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range z.1).1 z.2
    by_cases hj' : j = Fin.last n
    · subst hj'
      have hz : (prismCollapseMap n).app (op ⦋d⦌) (z.1, t) =
          (stdSimplex.{u}.δ (Fin.last (n + 1))).app (op ⦋d⦌) z.1 := by
        apply stdSimplex.objEquiv.injective
        ext k
        have hne : stdSimplex.asOrderHom z.1 k ≠ Fin.last n := fun hk ↦ hj ⟨k, hk⟩
        change ((if stdSimplex.asOrderHom z.1 k = Fin.last n ∧ stdSimplex.asOrderHom t k = 1 then
          Fin.last (n + 1) else (stdSimplex.asOrderHom z.1 k).castSucc) : Fin (n + 2)).val =
          ((Fin.last (n + 1)).succAbove (stdSimplex.asOrderHom z.1 k)).val
        simp [hne, Fin.succAbove_last]
      rw [hz, ← Fin.succ_last]
      have h1 : h.map.app (op ⦋d⦌) ((stdSimplex.{u}.δ (Fin.last n).succ).app (op ⦋d⦌) z.1) =
          (stdSimplex.δ (Fin.last n).succ ≫ h.map).app (op ⦋d⦌) z.1 := rfl
      rw [h1, h.δ_succ_map]
      exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ X ↦ φ.app (op ⦋d⦌) z)
        (simSphere2.ptSimplex_comm q)
    · have hnot : j.castSucc ∉ Set.range
          (stdSimplex.asOrderHom ((prismCollapseMap n).app (op ⦋d⦌) (z.1, t))) := by
        rintro ⟨k, hk⟩
        have hk' : (if stdSimplex.asOrderHom z.1 k = Fin.last n ∧ stdSimplex.asOrderHom t k = 1 then
            Fin.last (n + 1) else (stdSimplex.asOrderHom z.1 k).castSucc) = j.castSucc := hk
        split_ifs at hk' with hc
        · exact (Fin.castSucc_ne_last j) (by rw [← Fin.succ_last] at hk'; exact hk'.symm)
        · exact hj ⟨k, Fin.castSucc_injective _ hk'⟩
      have hmem : (prismCollapseMap n).app (op ⦋d⦌) (z.1, t) ∈
          (Subcomplex.range (stdSimplex.{u}.δ j.castSucc)).obj (op ⦋d⦌) := by
        rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
        intro k
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact fun hk ↦ hnot ⟨k, hk⟩
      obtain ⟨w, hw⟩ := hmem
      rw [← hw]
      have h1 : h.map.app (op ⦋d⦌) ((stdSimplex.{u}.δ j.castSucc).app (op ⦋d⦌) w) =
          (stdSimplex.δ j.castSucc ≫ h.map).app (op ⦋d⦌) w := rfl
      rw [h1, h.δ_map_of_lt _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 hj'))]
      rfl

/-- For a Kan complex `X`, equal classes in `SimplicialHomotopyGroup X (n + 1) x` admit a
relative homotopy `RelativeMorphism.Homotopy p q`. -/
theorem nonempty_relativeHomotopy_of_mk_eq {X : SSet.{u}} [X.KanComplex] {n : ℕ} {x : X _⦋0⦌}
    {p q : X.PtSimplex (n + 1) x}
    (h : SimplicialHomotopyGroup.mk p = SimplicialHomotopyGroup.mk q) :
    Nonempty (RelativeMorphism.Homotopy p q) := by
  obtain ⟨m⟩ := (SimplicialHomotopyGroup.mk_eq_mk_iff q p).1 h.symm
  have hr : q.RelStruct p (Fin.last (n + 1)) :=
    (SimplicialHomotopyGroup.nonempty_relStruct_last_iff q p).2 ⟨m⟩ |>.some
  exact ⟨relativeHomotopyOfRelStruct hr⟩

end RelStructToHomotopy

/-! ### Part 3: Pushout-product lifting helper and `π₁`-action on `π₂` -/

section Pi1Action

/-- Lifting helper for a union-product `A.unionProd B ↪ X ⊗ Y` into a Kan complex `Z`,
when `B.ι` is anodyne. -/
theorem exists_lift_unionProd_right {X Y Z : SSet.{u}} [Z.KanComplex]
    (A : X.Subcomplex) (B : Y.Subcomplex) (hB : SSet.anodyneExtensions B.ι)
    (f₁ : (A : SSet.{u}) ⊗ Y ⟶ Z) (f₂ : X ⊗ (B : SSet.{u}) ⟶ Z)
    (hw : (A.ι ▷ (B : SSet.{u})) ≫ f₂ = ((A : SSet.{u}) ◁ B.ι) ≫ f₁) :
    ∃ Φ : X ⊗ Y ⟶ Z, (A.ι ▷ Y) ≫ Φ = f₁ ∧ (X ◁ B.ι) ≫ Φ = f₂ := by
  let sq := Subcomplex.unionProd.pushoutObjObj A B
  have hAnod : SSet.anodyneExtensions sq.ι := anodyneExtensions_pushoutObjObjι sq hB
  let ψ : (A.unionProd B : SSet.{u}) ⟶ Z := sq.isPushout.desc f₂ f₁ hw
  have hsq : CommSq ψ sq.ι (terminal.from Z) (terminal.from (X ⊗ Y)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hlift := (hAnod (terminal.from Z) (mem_fibrations _)).sq_hasLift hsq
  refine ⟨hlift.exists_lift.some.l, ?_, ?_⟩
  · have h1 : sq.inr ≫ sq.ι = A.ι ▷ Y := sq.inr_ι
    rw [← h1, Category.assoc, hlift.exists_lift.some.fac_left]
    exact sq.isPushout.inr_desc _ _ _
  · have h2 : sq.inl ≫ sq.ι = X ◁ B.ι := sq.inl_ι
    rw [← h2, Category.assoc, hlift.exists_lift.some.fac_left]
    exact sq.isPushout.inl_desc _ _ _

/-- Lifting helper for a union-product `A.unionProd B ↪ X ⊗ Y` into a Kan complex `Z`,
when `A.ι` is anodyne. -/
theorem exists_lift_unionProd_left {X Y Z : SSet.{u}} [Z.KanComplex]
    (A : X.Subcomplex) (B : Y.Subcomplex) (hA : SSet.anodyneExtensions A.ι)
    (f₁ : (A : SSet.{u}) ⊗ Y ⟶ Z) (f₂ : X ⊗ (B : SSet.{u}) ⟶ Z)
    (hw : (A.ι ▷ (B : SSet.{u})) ≫ f₂ = ((A : SSet.{u}) ◁ B.ι) ≫ f₁) :
    ∃ Φ : X ⊗ Y ⟶ Z, (A.ι ▷ Y) ≫ Φ = f₁ ∧ (X ◁ B.ι) ≫ Φ = f₂ := by
  let sq := Subcomplex.unionProd.pushoutObjObj A B
  have hAnod : SSet.anodyneExtensions sq.ι := anodyneExtensions_pushoutObjObjι' sq hA
  let ψ : (A.unionProd B : SSet.{u}) ⟶ Z := sq.isPushout.desc f₂ f₁ hw
  have hsq : CommSq ψ sq.ι (terminal.from Z) (terminal.from (X ⊗ Y)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hlift := (hAnod (terminal.from Z) (mem_fibrations _)).sq_hasLift hsq
  refine ⟨hlift.exists_lift.some.l, ?_, ?_⟩
  · have h1 : sq.inr ≫ sq.ι = A.ι ▷ Y := sq.inr_ι
    rw [← h1, Category.assoc, hlift.exists_lift.some.fac_left]
    exact sq.isPushout.inr_desc _ _ _
  · have h2 : sq.inl ≫ sq.ι = X ◁ B.ι := sq.inl_ι
    rw [← h2, Category.assoc, hlift.exists_lift.some.fac_left]
    exact sq.isPushout.inl_desc _ _ _

/-- The vertex `0` as a subcomplex of `Δ[1]`. -/
def subsimplexZero : (Δ[1] : SSet.{u}).Subcomplex :=
  Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

lemma anodyneExtensions_subsimplexZero :
    SSet.anodyneExtensions subsimplexZero.{u}.ι := by
  have heq : subsimplexZero.{u} = SSet.horn.{u} 1 0 := by
    ext ⟨⟨d⟩⟩ x
    simp only [subsimplexZero, Subcomplex.mem_ofSimplex_obj_iff,
      SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion,
      stdSimplex.mem_face_iff]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨1, by decide⟩, fun k ↦ ?_⟩
      simp only [Finset.mem_compl, Finset.mem_singleton]
      have hval : stdSimplex.asOrderHom x k = 0 := by
        rw [← hf]
        rfl
      change stdSimplex.asOrderHom x k ≠ 1
      rw [hval]
      decide
    · rintro ⟨⟨i, hi⟩, hmem⟩
      have hi1 : i = 1 := by
        fin_cases i
        · exact absurd rfl hi
        · rfl
      subst hi1
      refine ⟨SimplexCategory.const ⦋d⦌ ⦋0⦌ 0, ?_⟩
      apply stdSimplex.objEquiv.injective
      ext k
      have hne : stdSimplex.asOrderHom x k ≠ 1 := by
        have hk := hmem k
        simp only [Finset.mem_compl, Finset.mem_singleton] at hk
        exact hk
      have hlt : (stdSimplex.asOrderHom x k).val < 2 := (stdSimplex.asOrderHom x k).isLt
      have hne' : (stdSimplex.asOrderHom x k).val ≠ 1 := fun h ↦ hne (Fin.ext h)
      change (0 : Fin 2).val = (stdSimplex.asOrderHom x k).val
      omega
  rw [heq]
  exact SSet.anodyneExtensions.horn_ι 0

/-- The isomorphism `Δ[0] ≅ subsimplexZero`. -/
def isoSubsimplexZero : (Δ[0] : SSet.{u}) ≅ (subsimplexZero.{u} : SSet.{u}) where
  hom := SSet.const ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), Subcomplex.mem_ofSimplex_obj _⟩
  inv := SSet.stdSimplex.isTerminalObj₀.from _
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    ext d ⟨x, hx⟩
    apply Subtype.ext
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    have h : x = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
      rw [← hf]
      apply stdSimplex.objEquiv.injective; ext k; rfl
    exact h.symm

lemma isoSubsimplexZero_hom_ι :
    isoSubsimplexZero.{u}.hom ≫ subsimplexZero.{u}.ι = stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

lemma ι₀_eq_lift_subsimplexZero (X : SSet.{u}) :
    SSet.ι₀ (X := X) =
      lift (𝟙 X) (SSet.const (X := X) (Y := (subsimplexZero.{u} : SSet.{u}))
        (show (subsimplexZero.{u} : SSet.{u}) _⦋0⦌ from
          ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by
            unfold subsimplexZero
            exact Subcomplex.mem_ofSimplex_obj _⟩)) ≫
        (X ◁ subsimplexZero.{u}.ι) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · ext d x
    apply stdSimplex.objEquiv.injective
    ext k
    rfl

/-- A prism witnessing that the loop `γ` transports the pointed 2-simplex `p` to `q`. -/
structure ActionStruct {Z : SSet.{u}} {z : Z _⦋0⦌}
    (γ : Z.PtSimplex 1 z) (p q : Z.PtSimplex 2 z) where
  /-- The prism `Δ[2] ⊗ Δ[1] ⟶ Z`. -/
  map : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Z
  /-- At `0`, the prism restricts to `p`. -/
  ι₀_map : SSet.ι₀ ≫ map = p.map
  /-- At `1`, the prism restricts to `q`. -/
  ι₁_map : SSet.ι₁ ≫ map = q.map
  /-- On `∂Δ[2] ⊗ Δ[1]`, the prism tracks `γ`. -/
  boundary_map : ((SSet.boundary.{u} 2).ι ▷ Δ[1]) ≫ map = snd _ _ ≫ γ.map

/-- Every loop `γ` and pointed 2-simplex `p` in a Kan complex admit an `ActionStruct`. -/
theorem exists_actionStruct {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (γ : Z.PtSimplex 1 z) (p : Z.PtSimplex 2 z) :
    ∃ q : Z.PtSimplex 2 z, Nonempty (ActionStruct γ p q) := by
  let f₁ : (∂Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Z := snd _ _ ≫ γ.map
  let f₂ : (Δ[2] : SSet.{u}) ⊗ (subsimplexZero.{u} : SSet.{u}) ⟶ Z := fst _ _ ≫ p.map
  have hw : ((SSet.boundary.{u} 2).ι ▷ (subsimplexZero.{u} : SSet.{u})) ≫ f₂ =
      ((∂Δ[2] : SSet.{u}) ◁ subsimplexZero.{u}.ι) ≫ f₁ := by
    dsimp [f₁, f₂]
    rw [whiskerRight_fst_assoc, simSphere2.ptSimplex_comm p, SSet.comp_const, whiskerLeft_snd_assoc]
    have hδ1 : subsimplexZero.{u}.ι ≫ γ.map = SSet.const z := by
      rw [← cancel_epi isoSubsimplexZero.hom, ← Category.assoc, isoSubsimplexZero_hom_ι,
        SSet.comp_const]
      exact simSphere2.ptSimplex_δ γ 1
    rw [hδ1, SSet.comp_const]
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_lift_unionProd_right (SSet.boundary.{u} 2)
    subsimplexZero.{u} anodyneExtensions_subsimplexZero f₁ f₂ hw
  have hι₀ : SSet.ι₀ ≫ Φ = p.map := by
    rw [ι₀_eq_lift_subsimplexZero, Category.assoc, hΦ₂]
    dsimp [f₂]
    rw [← Category.assoc, lift_fst, Category.id_comp]
  let q : Z.PtSimplex 2 z :=
    { map := SSet.ι₁ ≫ Φ
      comm := by
        rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hΦ₁]
        dsimp [f₁]
        rw [← Category.assoc]
        have hι₁ : SSet.ι₁ (X := (∂Δ[2] : SSet.{u})) ≫ snd _ _ =
            SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
          ext d x
          apply stdSimplex.objEquiv.injective
          ext k; rfl
        rw [hι₁, Category.assoc, simSphere2.ptSimplex_δ γ 0, SSet.comp_const]
        rfl }
  exact ⟨q, ⟨⟨Φ, hι₀, rfl, hΦ₁⟩⟩⟩

/-- Well-definedness of `ActionStruct`: homotopic loops and homotopic 2-simplices produce
homotopic transported 2-simplices. -/
theorem mk_eq_of_actionStruct {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    {γ₁ γ₂ : Z.PtSimplex 1 z} {p₁ p₂ q₁ q₂ : Z.PtSimplex 2 z}
    (hγ : SimplicialHomotopyGroup.mk γ₁ = SimplicialHomotopyGroup.mk γ₂)
    (hp : SimplicialHomotopyGroup.mk p₁ = SimplicialHomotopyGroup.mk p₂)
    (Φ₁ : ActionStruct γ₁ p₁ q₁) (Φ₂ : ActionStruct γ₂ p₂ q₂) :
    SimplicialHomotopyGroup.mk q₁ = SimplicialHomotopyGroup.mk q₂ := by
  obtain ⟨Hγ⟩ := nonempty_relativeHomotopy_of_mk_eq hγ
  obtain ⟨Hp⟩ := nonempty_relativeHomotopy_of_mk_eq hp
  let A : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (SSet.boundary.{u} 2).unionProd subsimplexZero.{u}
  have hA : SSet.anodyneExtensions A.ι :=
    anodyneExtensions_unionProd_ι (SSet.boundary.{u} 2) subsimplexZero.{u}
      anodyneExtensions_subsimplexZero
  let B : (Δ[1] : SSet.{u}).Subcomplex := SSet.boundary.{u} 1
  let sqA := Subcomplex.unionProd.pushoutObjObj (SSet.boundary.{u} 2) subsimplexZero.{u}
  let sqA1 := sqA.isPushout.map (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
  -- Map on `A ⊗ Δ[1]` combining `Hγ` on `(∂Δ[2] ⊗ Δ[1]) ⊗ Δ[1]` and `Hp` on `(Δ[2] ⊗ {0}) ⊗ Δ[1]`.
  let f_bdy : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z :=
    (snd (∂Δ[2] : SSet.{u}) Δ[1] ▷ Δ[1]) ≫ Hγ.h
  let f_bot : ((Δ[2] : SSet.{u}) ⊗ (subsimplexZero.{u} : SSet.{u})) ⊗ Δ[1] ⟶ Z :=
    (fst (Δ[2] : SSet.{u}) (subsimplexZero.{u} : SSet.{u}) ▷ Δ[1]) ≫ Hp.h
  have hA1_w : (((SSet.boundary.{u} 2).ι ▷ (subsimplexZero.{u} : SSet.{u})) ▷ Δ[1]) ≫ f_bot =
      (((∂Δ[2] : SSet.{u}) ◁ subsimplexZero.{u}.ι) ▷ Δ[1]) ≫ f_bdy := by
    dsimp [f_bot, f_bdy]
    rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.comp_whiskerRight, whiskerRight_fst, whiskerLeft_snd,
      MonoidalCategory.comp_whiskerRight, Category.assoc, Hp.rel]
    have hsub : subsimplexZero.{u}.ι =
        isoSubsimplexZero.inv ≫ simSphere2.boundaryFace 0 (1 : Fin 2) ≫ (SSet.boundary.{u} 1).ι := by
      rw [simSphere2.boundaryFace_ι, ← isoSubsimplexZero_hom_ι, Iso.inv_hom_id_assoc]
    rw [hsub, MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.comp_whiskerRight_assoc, Hγ.rel]
    ext d ⟨⟨_, _⟩, _⟩
    rfl
  let f₁ : (A : SSet.{u}) ⊗ Δ[1] ⟶ Z := sqA1.desc f_bot f_bdy hA1_w
  -- Map on `(Δ[2] ⊗ Δ[1]) ⊗ ∂Δ[1]` combining `Φ₁` at `0` and `Φ₂` at `1`.
  let f₂ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ (B : SSet.{u}) ⟶ Z :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨p, t⟩ ↦
        if stdSimplex.asOrderHom t.1 0 = 0 then Φ₁.map.app d p else Φ₂.map.app d p
      naturality := fun d e θ ↦ by
        ext ⟨p, t⟩
        have hconst : ∀ k : Fin (d.unop.len + 1),
            stdSimplex.asOrderHom t.1 k = stdSimplex.asOrderHom t.1 0 := by
          intro k
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range t.1).1 t.2
          have hne (a : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 a ≠ j :=
            fun ha ↦ hj ⟨a, ha⟩
          fin_cases j
          · have h1 (a : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 a = 1 := by
              have hlt : (stdSimplex.asOrderHom t.1 a).val < 2 := (stdSimplex.asOrderHom t.1 a).isLt
              have hne' : (stdSimplex.asOrderHom t.1 a).val ≠ 0 := fun h ↦ hne a (Fin.ext h)
              exact Fin.ext (by change (stdSimplex.asOrderHom t.1 a).val = 1; omega)
            rw [h1 k, h1 0]
          · have h0 (a : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 a = 0 := by
              have hlt : (stdSimplex.asOrderHom t.1 a).val < 2 := (stdSimplex.asOrderHom t.1 a).isLt
              have hne' : (stdSimplex.asOrderHom t.1 a).val ≠ 1 := fun h ↦ hne a (Fin.ext h)
              exact Fin.ext (by change (stdSimplex.asOrderHom t.1 a).val = 0; omega)
            rw [h0 k, h0 0]
        have htθ : stdSimplex.asOrderHom ((B : SSet.{u}).map θ t).1 0 =
            stdSimplex.asOrderHom t.1 0 := hconst (θ.unop.toOrderHom 0)
        change (if stdSimplex.asOrderHom ((B : SSet.{u}).map θ t).1 0 = 0 then _ else _) =
          Z.map θ (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _)
        rw [htθ]
        split_ifs
        · exact congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦ φ p)
            (Φ₁.map.naturality θ)
        · exact congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦ φ p)
            (Φ₂.map.naturality θ) }
  have hw : (A.ι ▷ (B : SSet.{u})) ≫ f₂ = ((A : SSet.{u}) ◁ B.ι) ≫ f₁ := by
    let sqAB := sqA.isPushout.map (MonoidalCategory.tensorRight (B : SSet.{u}))
    have hinr_ι : sqA.inr ≫ A.ι = (SSet.boundary.{u} 2).ι ▷ Δ[1] := sqA.inr_ι
    have hinl_ι : sqA.inl ≫ A.ι = (Δ[2] : SSet.{u}) ◁ subsimplexZero.{u}.ι := sqA.inl_ι
    have hright : (sqA.inr ▷ (B : SSet.{u})) ≫ (A.ι ▷ (B : SSet.{u})) ≫ f₂ =
        (sqA.inr ▷ (B : SSet.{u})) ≫ ((A : SSet.{u}) ◁ B.ι) ≫ f₁ := by
      ext d ⟨⟨x, s⟩, t⟩
      have hL : A.ι.app d (sqA.inr.app d (x, s)) = (x.1, s) :=
        congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶
          ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ↦ φ (x, s)) (NatTrans.congr_app hinr_ι d)
      have hR : f₁.app d (sqA.inr.app d (x, s), t.1) = Hγ.h.app d (s, t.1) :=
        congrArg (fun φ : (((∂Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦
          φ ((x, s), t.1)) (NatTrans.congr_app (sqA1.inr_desc f_bot f_bdy hA1_w) d)
      change f₂.app d (A.ι.app d (sqA.inr.app d (x, s)), t) =
        f₁.app d (sqA.inr.app d (x, s), t.1)
      rw [hL, hR]
      obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range t.1).1 t.2
      have hne (a : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 a ≠ k :=
        fun ha ↦ hk ⟨a, ha⟩
      fin_cases k
      · have ht1 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) := by
          apply stdSimplex.objEquiv.injective; ext a
          have hlt := (stdSimplex.asOrderHom t.1 a).isLt
          have hne' : (stdSimplex.asOrderHom t.1 a).val ≠ 0 := fun h ↦ hne a (Fin.ext h)
          change (stdSimplex.asOrderHom t.1 a).val = 1; omega
        change (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _) = Hγ.h.app d (s, t.1)
        have h01 : stdSimplex.asOrderHom t.1 0 = 1 := by rw [ht1]; rfl
        simp only [h01, one_ne_zero, ↓reduceIte]
        have h2 : Φ₂.map.app d (x.1, s) = γ₂.map.app d s :=
          congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (x, s))
            (NatTrans.congr_app Φ₂.boundary_map d)
        rw [h2]
        have hH1 : Hγ.h.app d (s, t.1) = γ₂.map.app d s := by
          rw [ht1]
          exact congrArg (fun φ : (Δ[1] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ s)
            (NatTrans.congr_app Hγ.h₁ d)
        exact hH1.symm
      · have ht0 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
          apply stdSimplex.objEquiv.injective; ext a
          have hlt := (stdSimplex.asOrderHom t.1 a).isLt
          have hne' : (stdSimplex.asOrderHom t.1 a).val ≠ 1 := fun h ↦ hne a (Fin.ext h)
          change (stdSimplex.asOrderHom t.1 a).val = 0; omega
        change (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _) = Hγ.h.app d (s, t.1)
        have h00 : stdSimplex.asOrderHom t.1 0 = 0 := by rw [ht0]; rfl
        simp only [h00, ↓reduceIte]
        have h1 : Φ₁.map.app d (x.1, s) = γ₁.map.app d s :=
          congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (x, s))
            (NatTrans.congr_app Φ₁.boundary_map d)
        rw [h1]
        have hH0 : Hγ.h.app d (s, t.1) = γ₁.map.app d s := by
          rw [ht0]
          exact congrArg (fun φ : (Δ[1] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ s)
            (NatTrans.congr_app Hγ.h₀ d)
        exact hH0.symm
    have hleft : (sqA.inl ▷ (B : SSet.{u})) ≫ (A.ι ▷ (B : SSet.{u})) ≫ f₂ =
        (sqA.inl ▷ (B : SSet.{u})) ≫ ((A : SSet.{u}) ◁ B.ι) ≫ f₁ := by
      ext d ⟨⟨x, s⟩, t⟩
      have hL : A.ι.app d (sqA.inl.app d (x, s)) = (x, s.1) :=
        congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ (subsimplexZero.{u} : SSet.{u})).obj d ⟶
          ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ↦ φ (x, s)) (NatTrans.congr_app hinl_ι d)
      have hR : f₁.app d (sqA.inl.app d (x, s), t.1) = Hp.h.app d (x, t.1) :=
        congrArg (fun φ : (((Δ[2] : SSet.{u}) ⊗ (subsimplexZero.{u} : SSet.{u})) ⊗ Δ[1]).obj d ⟶
          Z.obj d ↦ φ ((x, s), t.1)) (NatTrans.congr_app (sqA1.inl_desc f_bot f_bdy hA1_w) d)
      change f₂.app d (A.ι.app d (sqA.inl.app d (x, s)), t) =
        f₁.app d (sqA.inl.app d (x, s), t.1)
      rw [hL, hR]
      have hs0 : s.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 s.2
        rw [← hφ]
        apply stdSimplex.objEquiv.injective; ext a; rfl
      obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range t.1).1 t.2
      have hne (a : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 a ≠ k :=
        fun ha ↦ hk ⟨a, ha⟩
      fin_cases k
      · have ht1 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) := by
          apply stdSimplex.objEquiv.injective; ext a
          have := (stdSimplex.asOrderHom t.1 a).isLt
          have : (stdSimplex.asOrderHom t.1 a).val ≠ 0 := fun h ↦ hne a (Fin.ext h)
          change (stdSimplex.asOrderHom t.1 a).val = 1; omega
        change (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _) = Hp.h.app d (x, t.1)
        have h01 : stdSimplex.asOrderHom t.1 0 = 1 := by rw [ht1]; rfl
        simp only [h01, one_ne_zero, ↓reduceIte]
        have h2 : Φ₂.map.app d (x, s.1) = p₂.map.app d x := by
          rw [hs0]
          exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
            (NatTrans.congr_app Φ₂.ι₀_map d)
        rw [h2]
        have hH1 : Hp.h.app d (x, t.1) = p₂.map.app d x := by
          rw [ht1]
          exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
            (NatTrans.congr_app Hp.h₁ d)
        exact hH1.symm
      · have ht0 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
          apply stdSimplex.objEquiv.injective; ext a
          have := (stdSimplex.asOrderHom t.1 a).isLt
          have : (stdSimplex.asOrderHom t.1 a).val ≠ 1 := fun h ↦ hne a (Fin.ext h)
          change (stdSimplex.asOrderHom t.1 a).val = 0; omega
        change (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _) = Hp.h.app d (x, t.1)
        have h00 : stdSimplex.asOrderHom t.1 0 = 0 := by rw [ht0]; rfl
        simp only [h00, ↓reduceIte]
        have h1 : Φ₁.map.app d (x, s.1) = p₁.map.app d x := by
          rw [hs0]
          exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
            (NatTrans.congr_app Φ₁.ι₀_map d)
        rw [h1]
        have hH0 : Hp.h.app d (x, t.1) = p₁.map.app d x := by
          rw [ht0]
          exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
            (NatTrans.congr_app Hp.h₀ d)
        exact hH0.symm
    exact sqAB.hom_ext hleft hright
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_lift_unionProd_left A B hA f₁ f₂ hw
  -- Restrict `Ψ` to `(Δ[2] ⊗ {1}) ⊗ Δ[1]` to get a relative homotopy `q₁ ≃ q₂`.
  let Hq : RelativeMorphism.Homotopy q₁ q₂ :=
    { h := (SSet.ι₁ (X := (Δ[2] : SSet.{u})) ▷ Δ[1]) ≫ Ψ
      h₀ := by
        ext d x
        let t0 : (B : SSet.{u}).obj d :=
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0), by
            rw [SSet.mem_boundary_iff_notMem_range]
            exact ⟨1, by rintro ⟨k, hk⟩; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val hk)⟩⟩
        have hΨ2 := congrArg (fun φ : (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ (B : SSet.{u})).obj d ⟶ Z.obj d ↦
          φ ((x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)), t0))
          (NatTrans.congr_app hΨ₂ d)
        change ((((Δ[2] : SSet.{u}) ⊗ Δ[1]) ◁ B.ι) ≫ Ψ).app d
          ((x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)), t0) = q₁.map.app d x
        rw [hΨ2]
        have h00 : stdSimplex.asOrderHom t0.1 0 = 0 := rfl
        have hf2 : f₂.app d
            ((x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)), t0) =
            Φ₁.map.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) := by
          change (if stdSimplex.asOrderHom t0.1 0 = 0 then
            Φ₁.map.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
            else Φ₂.map.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) = _
          simp only [h00, ↓reduceIte]
        rw [hf2]
        exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
          (NatTrans.congr_app Φ₁.ι₁_map d)
      h₁ := by
        ext d x
        let t1 : (B : SSet.{u}).obj d :=
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1), by
            rw [SSet.mem_boundary_iff_notMem_range]
            exact ⟨0, by rintro ⟨k, hk⟩; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val hk)⟩⟩
        have hΨ2 := congrArg (fun φ : (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ (B : SSet.{u})).obj d ⟶ Z.obj d ↦
          φ ((x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)), t1))
          (NatTrans.congr_app hΨ₂ d)
        change ((((Δ[2] : SSet.{u}) ⊗ Δ[1]) ◁ B.ι) ≫ Ψ).app d
          ((x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)), t1) = q₂.map.app d x
        rw [hΨ2]
        have h01 : stdSimplex.asOrderHom t1.1 0 = 1 := rfl
        have hf2 : f₂.app d
            ((x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)), t1) =
            Φ₂.map.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) := by
          change (if stdSimplex.asOrderHom t1.1 0 = 0 then
            Φ₁.map.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
            else Φ₂.map.app d (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) = _
          simp only [h01, one_ne_zero, ↓reduceIte]
        rw [hf2]
        exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
          (NatTrans.congr_app Φ₂.ι₁_map d)
      rel := by
        ext d ⟨x, t⟩
        let s1 : (B : SSet.{u}).obj d :=
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1), by
            rw [SSet.mem_boundary_iff_notMem_range]
            exact ⟨0, by rintro ⟨k, hk⟩; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val hk)⟩⟩
        let a : (A : SSet.{u}).obj d := sqA.inr.app d (x, s1.1)
        have ha : A.ι.app d a = (x.1, s1.1) :=
          congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ↦
            φ (x, s1.1)) (NatTrans.congr_app sqA.inr_ι d)
        change Ψ.app d ((x.1, s1.1), t) = (SSet.const z : (∂Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Z).app d (x, t)
        rw [← ha]
        have hΨ1 := congrArg (fun φ : ((A : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (a, t))
          (NatTrans.congr_app hΨ₁ d)
        change ((A.ι ▷ Δ[1]) ≫ Ψ).app d (a, t) = _
        rw [hΨ1]
        have hf1 : f₁.app d (sqA.inr.app d (x, s1.1), t) = Hγ.h.app d (s1.1, t) :=
          congrArg (fun φ : (((∂Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ ((x, s1.1), t))
            (NatTrans.congr_app (sqA1.inr_desc f_bot f_bdy hA1_w) d)
        change f₁.app d (sqA.inr.app d (x, s1.1), t) = _
        rw [hf1]
        exact congrArg (fun φ : ((B : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (s1, t))
          (NatTrans.congr_app Hγ.rel d) }
  exact SimplicialHomotopyGroup.mk_eq_mk_of_homotopy Hq

/-- Trivial action of the constant loop. -/
def actionStruct_const {Z : SSet.{u}} {z : Z _⦋0⦌} (p : Z.PtSimplex 2 z) :
    ActionStruct (RelativeMorphism.const : Z.PtSimplex 1 z) p p where
  map := fst _ _ ≫ p.map
  ι₀_map := by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  ι₁_map := by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  boundary_map := by
    rw [whiskerRight_fst_assoc, simSphere2.ptSimplex_comm p]
    ext d ⟨_, _⟩
    rfl

private def mkSimplexHom {d : SimplexCategoryᵒᵖ} {m : ℕ}
    (f : Fin (d.unop.len + 1) → Fin (m + 1)) (hf : Monotone f) :
    (Δ[m] : SSet.{u}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨f, hf⟩)

private def simplexShrink21 {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{u}).obj d)
    (hs : ∀ k, stdSimplex.asOrderHom s k ≤ 1) : (Δ[1] : SSet.{u}).obj d :=
  mkSimplexHom (fun k ↦ ⟨(stdSimplex.asOrderHom s k).val, Nat.lt_succ_of_le (hs k)⟩)
    (fun _ _ hab ↦ (stdSimplex.asOrderHom s).monotone hab)

private def simplexShift21 {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{u}).obj d) :
    (Δ[1] : SSet.{u}).obj d :=
  mkSimplexHom (fun k ↦ ⟨(stdSimplex.asOrderHom s k).val - 1, by
      have := (stdSimplex.asOrderHom s k).isLt; omega⟩)
    (fun _ _ hab ↦ Nat.sub_le_sub_right ((stdSimplex.asOrderHom s).monotone hab) 1)

private def simplexShrink32 {d : SimplexCategoryᵒᵖ} (s : (Δ[3] : SSet.{u}).obj d)
    (hs : ∀ k, stdSimplex.asOrderHom s k ≤ 2) : (Δ[2] : SSet.{u}).obj d :=
  mkSimplexHom (fun k ↦ ⟨(stdSimplex.asOrderHom s k).val, Nat.lt_succ_of_le (hs k)⟩)
    (fun _ _ hab ↦ (stdSimplex.asOrderHom s).monotone hab)

private def simplexDrop1_32 {d : SimplexCategoryᵒᵖ} (s : (Δ[3] : SSet.{u}).obj d) :
    (Δ[2] : SSet.{u}).obj d :=
  mkSimplexHom
    (fun k ↦ ⟨if (stdSimplex.asOrderHom s k).val = 0 then 0
              else (stdSimplex.asOrderHom s k).val - 1, by
      have := (stdSimplex.asOrderHom s k).isLt; split_ifs <;> omega⟩)
    (fun a b hab ↦ by
      have hle : (stdSimplex.asOrderHom s a).val ≤ (stdSimplex.asOrderHom s b).val :=
        (stdSimplex.asOrderHom s).monotone hab
      change (if (stdSimplex.asOrderHom s a).val = 0 then 0 else (stdSimplex.asOrderHom s a).val - 1) ≤
        (if (stdSimplex.asOrderHom s b).val = 0 then 0 else (stdSimplex.asOrderHom s b).val - 1)
      split_ifs <;> omega)

private def simplexShift32 {d : SimplexCategoryᵒᵖ} (s : (Δ[3] : SSet.{u}).obj d) :
    (Δ[2] : SSet.{u}).obj d :=
  mkSimplexHom (fun k ↦ ⟨(stdSimplex.asOrderHom s k).val - 1, by
      have := (stdSimplex.asOrderHom s k).isLt; omega⟩)
    (fun _ _ hab ↦ Nat.sub_le_sub_right ((stdSimplex.asOrderHom s).monotone hab) 1)

/-- Action of a product of loops `γ₁ * γ₂` in `π₁(Z, z)` equals iterating the actions of `γ₁`
and `γ₂`. -/
theorem exists_actionStruct_mul_left {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    {γ₁ γ₂ γ₁₂ : Z.PtSimplex 1 z} {p q₁ q₂ : Z.PtSimplex 2 z}
    (hmul : PtSimplex.MulStruct γ₁ γ₂ γ₁₂ (Fin.last 0))
    (Φ₁ : ActionStruct γ₁ p q₁) (Φ₂ : ActionStruct γ₂ q₁ q₂) :
    Nonempty (ActionStruct γ₁₂ p q₂) := by
  let H := SSet.horn.{u} 2 1
  have hH : SSet.anodyneExtensions H.ι := SSet.anodyneExtensions.horn_ι (n := 2) 1
  have hhorn : ∀ {d : SimplexCategoryᵒᵖ} (s : (H : SSet.{u}).obj d),
      (∀ k, stdSimplex.asOrderHom s.1 k ≤ 1) ∨
      (∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom s.1 k) := by
    intro d s
    have hs : s.1 ∈ (SSet.horn.{u} 2 1).obj d := s.2
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
    rcases hs with ⟨⟨j, hj⟩, hmem⟩
    rw [stdSimplex.mem_face_iff] at hmem
    fin_cases j
    · right
      intro k
      have hk := hmem k
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      have hne : stdSimplex.asOrderHom s.1 k ≠ 0 := hk
      have : (stdSimplex.asOrderHom s.1 k).val ≠ 0 := fun h ↦ hne (Fin.ext h)
      change 1 ≤ (stdSimplex.asOrderHom s.1 k).val; omega
    · exact absurd rfl hj
    · left
      intro k
      have hk := hmem k
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      have hne : stdSimplex.asOrderHom s.1 k ≠ 2 := hk
      have := (stdSimplex.asOrderHom s.1 k).isLt
      have : (stdSimplex.asOrderHom s.1 k).val ≠ 2 := fun h ↦ hne (Fin.ext h)
      change (stdSimplex.asOrderHom s.1 k).val ≤ 1; omega
  let f₁ : (∂Δ[2] : SSet.{u}) ⊗ Δ[2] ⟶ Z := snd _ _ ≫ hmul.map
  let f₂ : (Δ[2] : SSet.{u}) ⊗ (H : SSet.{u}) ⟶ Z :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨x, s⟩ ↦
        if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
          Φ₁.map.app d (x, simplexShrink21 s.1 h)
        else
          Φ₂.map.app d (x, simplexShift21 s.1)
      naturality := fun d e θ ↦ by
        ext ⟨x, s⟩
        by_cases h1 : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1
        · have h1θ : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k ≤ 1 :=
            fun k ↦ h1 (θ.unop.toOrderHom k)
          change (if h : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k ≤ 1 then
              Φ₁.map.app e ((Δ[2] : SSet.{u}).map θ x, simplexShrink21 ((H : SSet.{u}).map θ s).1 h)
            else Φ₂.map.app e ((Δ[2] : SSet.{u}).map θ x, simplexShift21 ((H : SSet.{u}).map θ s).1)) =
            Z.map θ (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
              Φ₁.map.app d (x, simplexShrink21 s.1 h) else Φ₂.map.app d (x, simplexShift21 s.1))
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1θ)]
          exact congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦
            φ (x, simplexShrink21 s.1 h1)) (Φ₁.map.naturality θ)
        · have h2 : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom s.1 k := (hhorn s).resolve_left h1
          by_cases h1θ : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k ≤ 1
          · have heq1 : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k = 1 :=
              fun k ↦ le_antisymm (h1θ k) (h2 (θ.unop.toOrderHom k))
            change (if h : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k ≤ 1 then
                Φ₁.map.app e ((Δ[2] : SSet.{u}).map θ x, simplexShrink21 ((H : SSet.{u}).map θ s).1 h)
              else Φ₂.map.app e ((Δ[2] : SSet.{u}).map θ x, simplexShift21 ((H : SSet.{u}).map θ s).1)) =
              Z.map θ (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
                Φ₁.map.app d (x, simplexShrink21 s.1 h) else Φ₂.map.app d (x, simplexShift21 s.1))
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h1θ)]
            have hnat2 : Φ₂.map.app e ((Δ[2] : SSet.{u}).map θ x,
                (Δ[1] : SSet.{u}).map θ (simplexShift21 s.1)) =
                Z.map θ (Φ₂.map.app d (x, simplexShift21 s.1)) :=
              congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦
                φ (x, simplexShift21 s.1)) (Φ₂.map.naturality θ)
            rw [← hnat2]
            have hs1_eq : simplexShrink21 ((H : SSet.{u}).map θ s).1 h1θ =
                stdSimplex.objEquiv.symm (SimplexCategory.const e.unop ⦋1⦌ 1) := by
              apply stdSimplex.objEquiv.injective; ext k
              have hk : (stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k).val = 1 :=
                congrArg Fin.val (heq1 k)
              exact hk
            have hs0_eq : (Δ[1] : SSet.{u}).map θ (simplexShift21 s.1) =
                stdSimplex.objEquiv.symm (SimplexCategory.const e.unop ⦋1⦌ 0) := by
              apply stdSimplex.objEquiv.injective; ext k
              have hk : (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val = 1 :=
                congrArg Fin.val (heq1 k)
              change (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val - 1 = 0
              omega
            rw [hs1_eq, hs0_eq]
            have hq1 := congrArg (fun φ : (Δ[2] : SSet.{u}).obj e ⟶ Z.obj e ↦
              φ ((Δ[2] : SSet.{u}).map θ x)) (NatTrans.congr_app Φ₁.ι₁_map e)
            have hq2 := congrArg (fun φ : (Δ[2] : SSet.{u}).obj e ⟶ Z.obj e ↦
              φ ((Δ[2] : SSet.{u}).map θ x)) (NatTrans.congr_app Φ₂.ι₀_map e)
            exact hq1.trans hq2.symm
          · change (if h : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ s).1 k ≤ 1 then
                Φ₁.map.app e ((Δ[2] : SSet.{u}).map θ x, simplexShrink21 ((H : SSet.{u}).map θ s).1 h)
              else Φ₂.map.app e ((Δ[2] : SSet.{u}).map θ x, simplexShift21 ((H : SSet.{u}).map θ s).1)) =
              Z.map θ (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
                Φ₁.map.app d (x, simplexShrink21 s.1 h) else Φ₂.map.app d (x, simplexShift21 s.1))
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1θ)]
            exact congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦
              φ (x, simplexShift21 s.1)) (Φ₂.map.naturality θ) }
  have hw : ((SSet.boundary.{u} 2).ι ▷ (H : SSet.{u})) ≫ f₂ =
      ((∂Δ[2] : SSet.{u}) ◁ H.ι) ≫ f₁ := by
    ext d ⟨x, s⟩
    change (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
        Φ₁.map.app d (x.1, simplexShrink21 s.1 h)
      else Φ₂.map.app d (x.1, simplexShift21 s.1)) = hmul.map.app d s.1
    by_cases h1 : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      let t := simplexShrink21 s.1 h1
      have hb1 : Φ₁.map.app d (x.1, t) = γ₁.map.app d t :=
        congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (x, t))
          (NatTrans.congr_app Φ₁.boundary_map d)
      rw [hb1]
      have hs_eq : s.1 = (stdSimplex.{u}.δ (2 : Fin 3)).app d t := by
        apply stdSimplex.objEquiv.injective; ext k
        change (stdSimplex.asOrderHom s.1 k).val = ((2 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val
        have hk : (stdSimplex.asOrderHom s.1 k).val < 2 := Nat.lt_succ_of_le (h1 k)
        change (stdSimplex.asOrderHom s.1 k).val =
          ((2 : Fin 3).succAbove ⟨(stdSimplex.asOrderHom s.1 k).val, hk⟩).val
        rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
        rfl
      rw [hs_eq]
      exact (congrArg (fun φ : (Δ[1] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ t)
        (NatTrans.congr_app hmul.δ_succ_succ_map d)).symm
    · have h2 : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom s.1 k := (hhorn s).resolve_left h1
      rw [dite_eq_right_of_eq_false (eq_false h1)]
      let t := simplexShift21 s.1
      have hb2 : Φ₂.map.app d (x.1, t) = γ₂.map.app d t :=
        congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (x, t))
          (NatTrans.congr_app Φ₂.boundary_map d)
      rw [hb2]
      have hs_eq : s.1 = (stdSimplex.{u}.δ (0 : Fin 3)).app d t := by
        apply stdSimplex.objEquiv.injective; ext k
        have hk : 1 ≤ (stdSimplex.asOrderHom s.1 k).val := h2 k
        change (stdSimplex.asOrderHom s.1 k).val =
          ((0 : Fin 3).succAbove (stdSimplex.asOrderHom t k)).val
        rw [Fin.succAbove_zero]
        change (stdSimplex.asOrderHom s.1 k).val = (stdSimplex.asOrderHom s.1 k).val - 1 + 1
        omega
      rw [hs_eq]
      exact (congrArg (fun φ : (Δ[1] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ t)
        (NatTrans.congr_app hmul.δ_castSucc_castSucc_map d)).symm
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_lift_unionProd_right (SSet.boundary.{u} 2) H hH f₁ f₂ hw
  refine ⟨{
    map := ((Δ[2] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ Ψ
    ι₀_map := by
      ext d x
      let v0 : (H : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋2⦌ 0), by
          change _ ∈ (SSet.horn.{u} 2 1).obj d
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨2, by decide⟩, by
            rw [stdSimplex.mem_face_iff]; intro k
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact (by decide : (0 : Fin 3) ≠ 2)⟩⟩
      have hv0 : ((Δ[2] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)).app d
          (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)) = (x, v0.1) := by
        refine Prod.ext rfl ?_
        apply stdSimplex.objEquiv.injective; ext k; rfl
      change Ψ.app d (((Δ[2] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)).app d
        (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0))) = p.map.app d x
      rw [hv0]
      have h2 := congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ (H : SSet.{u})).obj d ⟶ Z.obj d ↦
        φ (x, v0)) (NatTrans.congr_app hΨ₂ d)
      change ((Δ[2] : SSet.{u}) ◁ H.ι ≫ Ψ).app d (x, v0) = _
      rw [h2]
      have h1v : ∀ k, stdSimplex.asOrderHom v0.1 k ≤ 1 := fun _ ↦ (by decide : (0 : Fin 3) ≤ 1)
      change (if h : ∀ k, stdSimplex.asOrderHom v0.1 k ≤ 1 then
        Φ₁.map.app d (x, simplexShrink21 v0.1 h) else Φ₂.map.app d (x, simplexShift21 v0.1)) =
        p.map.app d x
      rw [dite_eq_left_of_eq_true (eq_true h1v)]
      exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
        (NatTrans.congr_app Φ₁.ι₀_map d)
    ι₁_map := by
      ext d x
      let v2 : (H : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋2⦌ 2), by
          change _ ∈ (SSet.horn.{u} 2 1).obj d
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨0, by decide⟩, by
            rw [stdSimplex.mem_face_iff]; intro k
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact (by decide : (2 : Fin 3) ≠ 0)⟩⟩
      have hv2 : ((Δ[2] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)).app d
          (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) = (x, v2.1) := by
        refine Prod.ext rfl ?_
        apply stdSimplex.objEquiv.injective; ext k; rfl
      change Ψ.app d (((Δ[2] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)).app d
        (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) = q₂.map.app d x
      rw [hv2]
      have h2 := congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ (H : SSet.{u})).obj d ⟶ Z.obj d ↦
        φ (x, v2)) (NatTrans.congr_app hΨ₂ d)
      change ((Δ[2] : SSet.{u}) ◁ H.ι ≫ Ψ).app d (x, v2) = _
      rw [h2]
      have hnot : ¬ ∀ k, stdSimplex.asOrderHom v2.1 k ≤ 1 :=
        fun h ↦ (by decide : ¬ ((2 : Fin 3) ≤ 1)) (h 0)
      change (if h : ∀ k, stdSimplex.asOrderHom v2.1 k ≤ 1 then
        Φ₁.map.app d (x, simplexShrink21 v2.1 h) else Φ₂.map.app d (x, simplexShift21 v2.1)) =
        q₂.map.app d x
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ x)
        (NatTrans.congr_app Φ₂.ι₁_map d)
    boundary_map := by
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, hΨ₁]
      dsimp [f₁]
      rw [whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) hmul.δ_succ_castSucc_map }⟩

/-- Action of a loop `γ` distributes over multiplication in `π₂(Z, z)`. -/
theorem exists_actionStruct_mul_right {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    {γ : Z.PtSimplex 1 z} {p₁ p₂ p₁₂ q₁ q₂ : Z.PtSimplex 2 z}
    (hmul : PtSimplex.MulStruct p₁ p₂ p₁₂ (Fin.last 1))
    (Φ₁ : ActionStruct γ p₁ q₁) (Φ₂ : ActionStruct γ p₂ q₂) :
    ∃ q₁₂ : Z.PtSimplex 2 z,
      Nonempty (ActionStruct γ p₁₂ q₁₂) ∧
      Nonempty (PtSimplex.MulStruct q₁ q₂ q₁₂ (Fin.last 1)) := by
  let H := SSet.horn.{u} 3 2
  have hhorn : ∀ {d : SimplexCategoryᵒᵖ} (x : (H : SSet.{u}).obj d),
      (∀ k, stdSimplex.asOrderHom x.1 k ≤ 2) ∨
      (∀ k, stdSimplex.asOrderHom x.1 k ≠ 1) ∨
      (∀ k, stdSimplex.asOrderHom x.1 k ≠ 0) := by
    intro d x
    have hx : x.1 ∈ (SSet.horn.{u} 3 2).obj d := x.2
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    rcases hx with ⟨⟨j, hj⟩, hmem⟩
    rw [stdSimplex.mem_face_iff] at hmem
    fin_cases j
    · right; right; intro k; have hk := hmem k
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk; exact hk
    · right; left; intro k; have hk := hmem k
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk; exact hk
    · exact absurd rfl hj
    · left; intro k
      have hk := hmem k
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      have hne : stdSimplex.asOrderHom x.1 k ≠ 3 := hk
      have := (stdSimplex.asOrderHom x.1 k).isLt
      have : (stdSimplex.asOrderHom x.1 k).val ≠ 3 := fun h ↦ hne (Fin.ext h)
      change (stdSimplex.asOrderHom x.1 k).val ≤ 2; omega
  have hΦ₁_bdy : ∀ {d : SimplexCategoryᵒᵖ} (y : (Δ[2] : SSet.{u}).obj d)
      (hy : y ∈ (SSet.boundary.{u} 2).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      Φ₁.map.app d (y, t) = γ.map.app d t := fun y hy t ↦
    congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj _ ⟶ Z.obj _ ↦ φ (⟨y, hy⟩, t))
      (NatTrans.congr_app Φ₁.boundary_map _)
  have hΦ₂_bdy : ∀ {d : SimplexCategoryᵒᵖ} (y : (Δ[2] : SSet.{u}).obj d)
      (hy : y ∈ (SSet.boundary.{u} 2).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      Φ₂.map.app d (y, t) = γ.map.app d t := fun y hy t ↦
    congrArg (fun φ : ((∂Δ[2] : SSet.{u}) ⊗ Δ[1]).obj _ ⟶ Z.obj _ ↦ φ (⟨y, hy⟩, t))
      (NatTrans.congr_app Φ₂.boundary_map _)
  let f₁ : (H : SSet.{u}) ⊗ Δ[1] ⟶ Z :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨x, s⟩ ↦
        if hA : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 2 then
          Φ₁.map.app d (simplexShrink32 x.1 hA, s)
        else if ∀ k, stdSimplex.asOrderHom x.1 k ≠ 1 then
          Φ₂.map.app d (simplexDrop1_32 x.1, s)
        else
          γ.map.app d s
      naturality := fun d e θ ↦ by
        ext ⟨x, s⟩
        change (if hA : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k ≤ 2 then
            Φ₁.map.app e (simplexShrink32 ((H : SSet.{u}).map θ x).1 hA, (Δ[1] : SSet.{u}).map θ s)
          else if ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k ≠ 1 then
            Φ₂.map.app e (simplexDrop1_32 ((H : SSet.{u}).map θ x).1, (Δ[1] : SSet.{u}).map θ s)
          else γ.map.app e ((Δ[1] : SSet.{u}).map θ s)) =
          Z.map θ (if hA : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 2 then
            Φ₁.map.app d (simplexShrink32 x.1 hA, s)
          else if ∀ k, stdSimplex.asOrderHom x.1 k ≠ 1 then
            Φ₂.map.app d (simplexDrop1_32 x.1, s)
          else γ.map.app d s)
        by_cases hA : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 2
        · have hAθ : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k ≤ 2 :=
            fun k ↦ hA (θ.unop.toOrderHom k)
          rw [dite_eq_left_of_eq_true (eq_true hA), dite_eq_left_of_eq_true (eq_true hAθ)]
          exact congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦
            φ (simplexShrink32 x.1 hA, s)) (Φ₁.map.naturality θ)
        · rw [dite_eq_right_of_eq_false (eq_false hA)]
          by_cases hB : ∀ k, stdSimplex.asOrderHom x.1 k ≠ 1
          · have hBθ : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k ≠ 1 :=
              fun k ↦ hB (θ.unop.toOrderHom k)
            split_ifs with hAθ
            · have hnat2 : Φ₂.map.app e ((Δ[2] : SSet.{u}).map θ (simplexDrop1_32 x.1),
                  (Δ[1] : SSet.{u}).map θ s) = Z.map θ (Φ₂.map.app d (simplexDrop1_32 x.1, s)) :=
                congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦
                  φ (simplexDrop1_32 x.1, s)) (Φ₂.map.naturality θ)
              rw [← hnat2]
              rw [hΦ₁_bdy _ (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨1, ?_⟩
                rintro ⟨k, hk⟩
                have hk' : (stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k).val = 1 :=
                  congrArg Fin.val hk
                exact hBθ k (Fin.ext hk')),
                hΦ₂_bdy _ (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨2, ?_⟩
                rintro ⟨k, hk⟩
                have hk' : (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val ≤ 2 := hAθ k
                have hk2 : (if (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val = 0 then 0
                    else (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val - 1) = 2 :=
                  congrArg Fin.val hk
                split_ifs at hk2; omega)]
            · exact congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj e ↦
                φ (simplexDrop1_32 x.1, s)) (Φ₂.map.naturality θ)
          · have hC : ∀ k, stdSimplex.asOrderHom x.1 k ≠ 0 :=
              ((hhorn x).resolve_left hA).resolve_left hB
            have hCθ : ∀ k, stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k ≠ 0 :=
              fun k ↦ hC (θ.unop.toOrderHom k)
            have hγnat : γ.map.app e ((Δ[1] : SSet.{u}).map θ s) = Z.map θ (γ.map.app d s) :=
              congrArg (fun φ : (Δ[1] : SSet.{u}).obj d ⟶ Z.obj e ↦ φ s) (γ.map.naturality θ)
            split_ifs with hAθ hBθ
            · rw [← hγnat]
              exact hΦ₁_bdy _ (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨0, ?_⟩
                rintro ⟨k, hk⟩
                have hk' : (stdSimplex.asOrderHom ((H : SSet.{u}).map θ x).1 k).val = 0 :=
                  congrArg Fin.val hk
                exact hCθ k (Fin.ext hk')) _
            · rw [← hγnat]
              exact hΦ₂_bdy _ (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨0, ?_⟩
                rintro ⟨k, hk⟩
                have hk0 : (if (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val = 0 then 0
                    else (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val - 1) = 0 :=
                  congrArg Fin.val hk
                have hne0 : (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val ≠ 0 :=
                  fun h ↦ hCθ k (Fin.ext h)
                have hne1 : (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom k)).val ≠ 1 :=
                  fun h ↦ hBθ k (Fin.ext h)
                split_ifs at hk0 <;> omega) _
            · exact hγnat }
  let f₂ : (Δ[3] : SSet.{u}) ⊗ (subsimplexZero.{u} : SSet.{u}) ⟶ Z := fst _ _ ≫ hmul.map
  have hw : (H.ι ▷ (subsimplexZero.{u} : SSet.{u})) ≫ f₂ =
      ((H : SSet.{u}) ◁ subsimplexZero.{u}.ι) ≫ f₁ := by
    ext d ⟨x, s⟩
    have hs0 : s.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
      obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 s.2
      rw [← hφ]; apply stdSimplex.objEquiv.injective; ext a; rfl
    change hmul.map.app d x.1 =
      (if hA : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 2 then
        Φ₁.map.app d (simplexShrink32 x.1 hA, s.1)
      else if ∀ k, stdSimplex.asOrderHom x.1 k ≠ 1 then
        Φ₂.map.app d (simplexDrop1_32 x.1, s.1)
      else γ.map.app d s.1)
    by_cases hA : ∀ k, stdSimplex.asOrderHom x.1 k ≤ 2
    · rw [dite_eq_left_of_eq_true (eq_true hA)]
      let y := simplexShrink32 x.1 hA
      have hx_eq : x.1 = (stdSimplex.{u}.δ (3 : Fin 4)).app d y := by
        apply stdSimplex.objEquiv.injective; ext k
        change (stdSimplex.asOrderHom x.1 k).val = ((3 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val
        have hk : (stdSimplex.asOrderHom x.1 k).val < 3 := Nat.lt_succ_of_le (hA k)
        change (stdSimplex.asOrderHom x.1 k).val =
          ((3 : Fin 4).succAbove ⟨(stdSimplex.asOrderHom x.1 k).val, hk⟩).val
        rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
        rfl
      have h1 : hmul.map.app d x.1 = p₁.map.app d y := by
        rw [hx_eq]
        exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
          (NatTrans.congr_app hmul.δ_succ_succ_map d)
      have h2 : Φ₁.map.app d (y, s.1) = p₁.map.app d y := by
        rw [hs0]
        exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
          (NatTrans.congr_app Φ₁.ι₀_map d)
      exact h1.trans h2.symm
    · rw [dite_eq_right_of_eq_false (eq_false hA)]
      split_ifs with hB
      · let y := simplexDrop1_32 x.1
        have hx_eq : x.1 = (stdSimplex.{u}.δ (1 : Fin 4)).app d y := by
          apply stdSimplex.objEquiv.injective; ext k
          have hne1 : (stdSimplex.asOrderHom x.1 k).val ≠ 1 := fun h ↦ hB k (Fin.ext h)
          have hlt4 : (stdSimplex.asOrderHom x.1 k).val < 4 := (stdSimplex.asOrderHom x.1 k).isLt
          change (stdSimplex.asOrderHom x.1 k).val =
            ((1 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val
          by_cases h0 : (stdSimplex.asOrderHom x.1 k).val = 0
          · have hy0 : stdSimplex.asOrderHom y k = 0 := Fin.ext (by
              change (if (stdSimplex.asOrderHom x.1 k).val = 0 then 0 else _) = 0; simp [h0])
            rw [hy0, h0]; decide
          · have hge2 : 2 ≤ (stdSimplex.asOrderHom x.1 k).val := by omega
            have hnotlt : ¬ (stdSimplex.asOrderHom y k).castSucc < (1 : Fin 4) := by
              rw [Fin.lt_def]
              change ¬ (if (stdSimplex.asOrderHom x.1 k).val = 0 then 0
                else (stdSimplex.asOrderHom x.1 k).val - 1) < 1
              simp [h0]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hnotlt)]
            change (stdSimplex.asOrderHom x.1 k).val =
              (if (stdSimplex.asOrderHom x.1 k).val = 0 then 0
               else (stdSimplex.asOrderHom x.1 k).val - 1) + 1
            simp [h0]; omega
        have h1 : hmul.map.app d x.1 = p₂.map.app d y := by
          rw [hx_eq]
          exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
            (NatTrans.congr_app hmul.δ_castSucc_castSucc_map d)
        have h2 : Φ₂.map.app d (y, s.1) = p₂.map.app d y := by
          rw [hs0]
          exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
            (NatTrans.congr_app Φ₂.ι₀_map d)
        exact h1.trans h2.symm
      · have hC : ∀ k, stdSimplex.asOrderHom x.1 k ≠ 0 :=
          ((hhorn x).resolve_left hA).resolve_left hB
        let y := simplexShift32 x.1
        have hx_eq : x.1 = (stdSimplex.{u}.δ (0 : Fin 4)).app d y := by
          apply stdSimplex.objEquiv.injective; ext k
          have hne0 : (stdSimplex.asOrderHom x.1 k).val ≠ 0 := fun h ↦ hC k (Fin.ext h)
          change (stdSimplex.asOrderHom x.1 k).val =
            ((0 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val
          rw [Fin.succAbove_zero]
          change (stdSimplex.asOrderHom x.1 k).val = (stdSimplex.asOrderHom x.1 k).val - 1 + 1
          omega
        rw [hx_eq, hs0]
        have h1 := congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
          (NatTrans.congr_app (hmul.δ_map_of_lt (0 : Fin 4) (by decide)) d)
        have h2 : γ.map.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)) =
            (SSet.const z : (Δ[2] : SSet.{u}) ⟶ Z).app d y := by
          have hv : stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) =
              (stdSimplex.{u}.δ (1 : Fin 2)).app d
                (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
            apply stdSimplex.objEquiv.injective; ext k; rfl
          rw [hv]
          exact congrArg (fun φ : (Δ[0] : SSet.{u}).obj d ⟶ Z.obj d ↦
            φ (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))
            (NatTrans.congr_app (simSphere2.ptSimplex_δ γ 1) d)
        exact h1.trans h2.symm
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_lift_unionProd_right H subsimplexZero.{u}
    anodyneExtensions_subsimplexZero f₁ f₂ hw
  have hΨ_ι0 : SSet.ι₀ ≫ Ψ = hmul.map := by
    rw [ι₀_eq_lift_subsimplexZero, Category.assoc, hΨ₂]
    dsimp [f₂]
    rw [← Category.assoc, lift_fst, Category.id_comp]
  let Φ₁₂_map : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Z := (stdSimplex.δ (2 : Fin 4) ▷ Δ[1]) ≫ Ψ
  have hΦ₁₂_bdy : ((SSet.boundary.{u} 2).ι ▷ Δ[1]) ≫ Φ₁₂_map = snd _ _ ≫ γ.map := by
    ext d ⟨x, s⟩
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    let x3 : (Δ[3] : SSet.{u}).obj d := (stdSimplex.{u}.δ (2 : Fin 4)).app d x.1
    have hx3_H : x3 ∈ H.obj d := by
      change x3 ∈ (SSet.horn.{u} 3 2).obj d
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨(2 : Fin 4).succAbove j, Fin.succAbove_ne 2 j⟩, ?_⟩
      rw [stdSimplex.mem_face_iff]
      intro k
      simp only [Finset.mem_compl, Finset.mem_singleton]
      intro hk
      apply hj
      exact ⟨k, Fin.succAbove_right_injective (p := (2 : Fin 4)) hk⟩
    have h1 := congrArg (fun φ : ((H : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦ φ (⟨x3, hx3_H⟩, s))
      (NatTrans.congr_app hΨ₁ d)
    change Ψ.app d (x3, s) = γ.map.app d s
    change Ψ.app d (x3, s) = f₁.app d (⟨x3, hx3_H⟩, s) at h1
    rw [h1]
    change (if hA : ∀ k, stdSimplex.asOrderHom x3 k ≤ 2 then
        Φ₁.map.app d (simplexShrink32 x3 hA, s)
      else if ∀ k, stdSimplex.asOrderHom x3 k ≠ 1 then
        Φ₂.map.app d (simplexDrop1_32 x3, s)
      else γ.map.app d s) = γ.map.app d s
    split_ifs with hA hB
    · exact hΦ₁_bdy (simplexShrink32 x3 hA) (by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨2, ?_⟩
        rintro ⟨k, hk⟩
        have hne2 : stdSimplex.asOrderHom x3 k ≠ 2 := Fin.succAbove_ne 2 _
        have hk' : (stdSimplex.asOrderHom x3 k).val = 2 := congrArg Fin.val hk
        exact hne2 (Fin.ext hk')) s
    · exact hΦ₂_bdy (simplexDrop1_32 x3) (by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨1, ?_⟩
        rintro ⟨k, hk⟩
        have hne2 : (stdSimplex.asOrderHom x3 k).val ≠ 2 :=
          fun h ↦ Fin.succAbove_ne 2 (stdSimplex.asOrderHom x.1 k) (Fin.ext h)
        have hval : (if (stdSimplex.asOrderHom x3 k).val = 0 then 0
            else (stdSimplex.asOrderHom x3 k).val - 1) = 1 := congrArg Fin.val hk
        split_ifs at hval; omega) s
    · rfl
  let q₁₂ : Z.PtSimplex 2 z :=
    { map := SSet.ι₁ ≫ Φ₁₂_map
      comm := by
        rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hΦ₁₂_bdy, ← Category.assoc]
        have hι₁ : SSet.ι₁ (X := (∂Δ[2] : SSet.{u})) ≫ snd _ _ =
            SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
          ext d x; apply stdSimplex.objEquiv.injective; ext k; rfl
        rw [hι₁, Category.assoc, simSphere2.ptSimplex_δ γ 0, SSet.comp_const]
        rfl }
  have hAct : ActionStruct γ p₁₂ q₁₂ :=
    { map := Φ₁₂_map
      ι₀_map := by
        dsimp [Φ₁₂_map]
        rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hΨ_ι0]
        exact hmul.δ_succ_castSucc_map
      ι₁_map := rfl
      boundary_map := hΦ₁₂_bdy }
  have hMul' : PtSimplex.MulStruct q₁ q₂ q₁₂ (Fin.last 1) :=
    { map := SSet.ι₁ ≫ Ψ
      δ_castSucc_castSucc_map := by
        ext d y
        let y3 : (H : SSet.{u}).obj d :=
          ⟨(stdSimplex.{u}.δ (1 : Fin 4)).app d y, by
            change _ ∈ (SSet.horn.{u} 3 2).obj d
            rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact ⟨⟨1, by decide⟩, by
              rw [stdSimplex.mem_face_iff]; intro k
              simp only [Finset.mem_compl, Finset.mem_singleton]
              exact Fin.succAbove_ne (1 : Fin 4) _⟩⟩
        have h1 := congrArg (fun φ : ((H : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦
          φ (y3, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)))
          (NatTrans.congr_app hΨ₁ d)
        change Ψ.app d (y3.1, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          q₂.map.app d y
        change Ψ.app d (y3.1, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          f₁.app d (y3, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) at h1
        rw [h1]
        have hB : ∀ k, stdSimplex.asOrderHom y3.1 k ≠ 1 :=
          fun k ↦ Fin.succAbove_ne (1 : Fin 4) _
        have hΦ₂_eq : Φ₂.map.app d (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
            q₂.map.app d y :=
          congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
            (NatTrans.congr_app Φ₂.ι₁_map d)
        change (if hA : ∀ k, stdSimplex.asOrderHom y3.1 k ≤ 2 then
            Φ₁.map.app d (simplexShrink32 y3.1 hA,
              stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
          else if ∀ k, stdSimplex.asOrderHom y3.1 k ≠ 1 then
            Φ₂.map.app d (simplexDrop1_32 y3.1,
              stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
          else γ.map.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) =
          q₂.map.app d y
        by_cases hA : ∀ k, stdSimplex.asOrderHom y3.1 k ≤ 2
        · rw [dite_eq_left_of_eq_true (eq_true hA)]
          have hy_bdy : y ∈ (SSet.boundary.{u} 2).obj d := by
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨2, ?_⟩
            rintro ⟨k, hk⟩
            have hle : (stdSimplex.asOrderHom y3.1 k).val ≤ 2 := hA k
            have hk' : stdSimplex.asOrderHom y k = 2 := hk
            have h3 : (stdSimplex.asOrderHom y3.1 k).val = 3 := by
              change ((1 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val = 3
              rw [hk']; decide
            omega
          rw [hΦ₁_bdy (simplexShrink32 y3.1 hA) (by
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨1, ?_⟩
            rintro ⟨k, hk⟩
            have hk' : (stdSimplex.asOrderHom y3.1 k).val = 1 := congrArg Fin.val hk
            exact hB k (Fin.ext hk')),
            ← hΦ₂_bdy y hy_bdy, hΦ₂_eq]
        · rw [dite_eq_right_of_eq_false (eq_false hA)]
          split_ifs
          have hy_eq : simplexDrop1_32 y3.1 = y := by
            apply stdSimplex.objEquiv.injective; ext k
            change (if ((1 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val = 0 then 0
              else ((1 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val - 1) =
              (stdSimplex.asOrderHom y k).val
            generalize stdSimplex.asOrderHom y k = a
            fin_cases a <;> decide
          rw [hy_eq, hΦ₂_eq]
      δ_succ_castSucc_map := by
        change stdSimplex.δ (2 : Fin 4) ≫ SSet.ι₁ ≫ Ψ =
          SSet.ι₁ ≫ (stdSimplex.δ (2 : Fin 4) ▷ Δ[1]) ≫ Ψ
        rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc]
      δ_succ_succ_map := by
        ext d y
        let y3 : (H : SSet.{u}).obj d :=
          ⟨(stdSimplex.{u}.δ (3 : Fin 4)).app d y, by
            change _ ∈ (SSet.horn.{u} 3 2).obj d
            rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact ⟨⟨3, by decide⟩, by
              rw [stdSimplex.mem_face_iff]; intro k
              simp only [Finset.mem_compl, Finset.mem_singleton]
              exact Fin.succAbove_ne (3 : Fin 4) _⟩⟩
        have h1 := congrArg (fun φ : ((H : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦
          φ (y3, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)))
          (NatTrans.congr_app hΨ₁ d)
        change Ψ.app d (y3.1, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          q₁.map.app d y
        change Ψ.app d (y3.1, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          f₁.app d (y3, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) at h1
        rw [h1]
        have hA : ∀ k, stdSimplex.asOrderHom y3.1 k ≤ 2 := fun k ↦ by
          change ((3 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val ≤ 2
          generalize stdSimplex.asOrderHom y k = a
          fin_cases a <;> decide
        have hy_eq : simplexShrink32 y3.1 hA = y := by
          apply stdSimplex.objEquiv.injective; ext k
          change ((3 : Fin 4).succAbove (stdSimplex.asOrderHom y k)).val =
            (stdSimplex.asOrderHom y k).val
          generalize stdSimplex.asOrderHom y k = a
          fin_cases a <;> decide
        change (if hA : ∀ k, stdSimplex.asOrderHom y3.1 k ≤ 2 then
          Φ₁.map.app d (simplexShrink32 y3.1 hA,
            stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
          else _) = q₁.map.app d y
        rw [dite_eq_left_of_eq_true (eq_true hA), hy_eq]
        exact congrArg (fun φ : (Δ[2] : SSet.{u}).obj d ⟶ Z.obj d ↦ φ y)
          (NatTrans.congr_app Φ₁.ι₁_map d)
      δ_map_of_lt := fun j hj ↦ by
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0
        ext d y
        let y3 : (H : SSet.{u}).obj d :=
          ⟨(stdSimplex.{u}.δ (0 : Fin 4)).app d y, by
            change _ ∈ (SSet.horn.{u} 3 2).obj d
            rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact ⟨⟨0, by decide⟩, by
              rw [stdSimplex.mem_face_iff]; intro k
              simp only [Finset.mem_compl, Finset.mem_singleton]
              exact Fin.succAbove_ne (0 : Fin 4) _⟩⟩
        have h1 := congrArg (fun φ : ((H : SSet.{u}) ⊗ Δ[1]).obj d ⟶ Z.obj d ↦
          φ (y3, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)))
          (NatTrans.congr_app hΨ₁ d)
        change Ψ.app d (y3.1, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          (SSet.const z : (Δ[2] : SSet.{u}) ⟶ Z).app d y
        change Ψ.app d (y3.1, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          f₁.app d (y3, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) at h1
        rw [h1]
        have hC : ∀ k, stdSimplex.asOrderHom y3.1 k ≠ 0 :=
          fun k ↦ Fin.succAbove_ne (0 : Fin 4) _
        have hγ1 : γ.map.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
            (SSet.const z : (Δ[2] : SSet.{u}) ⟶ Z).app d y := by
          have hv : stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) =
              (stdSimplex.{u}.δ (0 : Fin 2)).app d
                (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
            apply stdSimplex.objEquiv.injective; ext k; rfl
          rw [hv]
          exact congrArg (fun φ : (Δ[0] : SSet.{u}).obj d ⟶ Z.obj d ↦
            φ (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))
            (NatTrans.congr_app (simSphere2.ptSimplex_δ γ 0) d)
        change (if hA : ∀ k, stdSimplex.asOrderHom y3.1 k ≤ 2 then
            Φ₁.map.app d (simplexShrink32 y3.1 hA,
              stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
          else if ∀ k, stdSimplex.asOrderHom y3.1 k ≠ 1 then
            Φ₂.map.app d (simplexDrop1_32 y3.1,
              stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))
          else γ.map.app d (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) = _
        split_ifs with hA hB
        · exact (hΦ₁_bdy (simplexShrink32 y3.1 hA) (by
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨0, ?_⟩
            rintro ⟨k, hk⟩
            have hk' : (stdSimplex.asOrderHom y3.1 k).val = 0 := congrArg Fin.val hk
            exact hC k (Fin.ext hk')) _).trans hγ1
        · exact (hΦ₂_bdy (simplexDrop1_32 y3.1) (by
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨0, ?_⟩
            rintro ⟨k, hk⟩
            have hne0 : (stdSimplex.asOrderHom y3.1 k).val ≠ 0 := fun h ↦ hC k (Fin.ext h)
            have hne1 : (stdSimplex.asOrderHom y3.1 k).val ≠ 1 := fun h ↦ hB k (Fin.ext h)
            have hval : (if (stdSimplex.asOrderHom y3.1 k).val = 0 then 0
                else (stdSimplex.asOrderHom y3.1 k).val - 1) = 0 := congrArg Fin.val hk
            split_ifs at hval <;> omega) _).trans hγ1
        · exact hγ1
      δ_map_of_gt := fun j hj ↦ by
        rw [Fin.lt_def] at hj
        have := j.isLt
        simp at hj
        omega }
  exact ⟨q₁₂, ⟨hAct⟩, ⟨hMul'⟩⟩

/-- Pushforward of an `ActionStruct` along a pointed map. -/
def ActionStruct.pushforward {Z W : SSet.{u}} {z : Z _⦋0⦌} {w : W _⦋0⦌}
    {γ : Z.PtSimplex 1 z} {p q : Z.PtSimplex 2 z} (Φ : ActionStruct γ p q)
    (f : Z ⟶ W) (hf : f.app (op ⦋0⦌) z = w) :
    ActionStruct (γ.pushforward' f w hf) (p.pushforward' f w hf) (q.pushforward' f w hf) where
  map := Φ.map ≫ f
  ι₀_map := by rw [← Category.assoc, Φ.ι₀_map]; rfl
  ι₁_map := by rw [← Category.assoc, Φ.ι₁_map]; rfl
  boundary_map := by rw [← Category.assoc, Φ.boundary_map, Category.assoc]; rfl

/-- The monodromy action of `π₁(Z, z)` on `π₂(Z, z)` for a Kan complex `Z`. -/
def pi1Action {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (γ : SimplicialHomotopyGroup Z 1 z) (a : SimplicialHomotopyGroup Z 2 z) :
    SimplicialHomotopyGroup Z 2 z :=
  Quot.lift₂
    (fun (γ₀ : Z.PtSimplex 1 z) (p₀ : Z.PtSimplex 2 z) ↦
      SimplicialHomotopyGroup.mk (exists_actionStruct γ₀ p₀).choose)
    (fun γ₀ p₁ p₂ hp ↦ mk_eq_of_actionStruct rfl (Quot.sound hp)
      (exists_actionStruct γ₀ p₁).choose_spec.some
      (exists_actionStruct γ₀ p₂).choose_spec.some)
    (fun γ₁ γ₂ p₀ hγ ↦ mk_eq_of_actionStruct (Quot.sound hγ) rfl
      (exists_actionStruct γ₁ p₀).choose_spec.some
      (exists_actionStruct γ₂ p₀).choose_spec.some)
    γ a

lemma pi1Action_eq_of_actionStruct {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    {γ : Z.PtSimplex 1 z} {p q : Z.PtSimplex 2 z} (Φ : ActionStruct γ p q) :
    pi1Action (SimplicialHomotopyGroup.mk γ) (SimplicialHomotopyGroup.mk p) =
      SimplicialHomotopyGroup.mk q :=
  mk_eq_of_actionStruct rfl rfl (exists_actionStruct γ p).choose_spec.some Φ

@[simp]
lemma pi1Action_one {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (a : SimplicialHomotopyGroup Z 2 z) : pi1Action 1 a = a := by
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
    exact pi1Action_eq_of_actionStruct (actionStruct_const p)

lemma pi1Action_mul_left {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (γ₁ γ₂ : SimplicialHomotopyGroup Z 1 z) (a : SimplicialHomotopyGroup Z 2 z) :
    pi1Action (γ₁ * γ₂) a = pi1Action γ₂ (pi1Action γ₁ a) := by
  induction γ₁ using SimplicialHomotopyGroup.induction_on with | h g₁ =>
  induction γ₂ using SimplicialHomotopyGroup.induction_on with | h g₂ =>
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  obtain ⟨q₁, ⟨Φ₁⟩⟩ := exists_actionStruct g₁ p
  obtain ⟨q₂, ⟨Φ₂⟩⟩ := exists_actionStruct g₂ q₁
  have hmul := SimplicialHomotopyGroup.mulStruct g₁ g₂ (Fin.last 0)
  obtain ⟨Φ₁₂⟩ := exists_actionStruct_mul_left hmul Φ₁ Φ₂
  rw [SimplicialHomotopyGroup.mk_mul_mk, pi1Action_eq_of_actionStruct Φ₁,
    pi1Action_eq_of_actionStruct Φ₂, pi1Action_eq_of_actionStruct Φ₁₂]

lemma pi1Action_mul_right {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (γ : SimplicialHomotopyGroup Z 1 z) (a b : SimplicialHomotopyGroup Z 2 z) :
    pi1Action γ (a * b) = pi1Action γ a * pi1Action γ b := by
  induction γ using SimplicialHomotopyGroup.induction_on with | h g =>
  induction a using SimplicialHomotopyGroup.induction_on with | h p₁ =>
  induction b using SimplicialHomotopyGroup.induction_on with | h p₂ =>
  obtain ⟨q₁, ⟨Φ₁⟩⟩ := exists_actionStruct g p₁
  obtain ⟨q₂, ⟨Φ₂⟩⟩ := exists_actionStruct g p₂
  have hmul := SimplicialHomotopyGroup.mulStruct p₁ p₂ (Fin.last 1)
  obtain ⟨q₁₂, ⟨Φ₁₂⟩, ⟨hmul'⟩⟩ := exists_actionStruct_mul_right hmul Φ₁ Φ₂
  rw [SimplicialHomotopyGroup.mk_mul_mk, pi1Action_eq_of_actionStruct Φ₁,
    pi1Action_eq_of_actionStruct Φ₂, pi1Action_eq_of_actionStruct Φ₁₂,
    SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct hmul']

lemma pi1Action_map {Z W : SSet.{u}} [Z.KanComplex] [W.KanComplex] {z : Z _⦋0⦌} {w : W _⦋0⦌}
    (f : Z ⟶ W) (hf : f.app (op ⦋0⦌) z = w)
    (γ : SimplicialHomotopyGroup Z 1 z) (a : SimplicialHomotopyGroup Z 2 z) :
    SimplicialHomotopyGroup.map f w hf (pi1Action γ a) =
      pi1Action (SimplicialHomotopyGroup.map f w hf γ)
        (SimplicialHomotopyGroup.map f w hf a) := by
  induction γ using SimplicialHomotopyGroup.induction_on with | h g =>
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  obtain ⟨q, ⟨Φ⟩⟩ := exists_actionStruct g p
  rw [pi1Action_eq_of_actionStruct Φ, SimplicialHomotopyGroup.map_mk,
    SimplicialHomotopyGroup.map_mk, SimplicialHomotopyGroup.map_mk,
    pi1Action_eq_of_actionStruct (Φ.pushforward f hf)]

/-- For a commutative group `G` and a homomorphism `ρ : G →* π₁(Z, z)`, equip
`Additive (SimplicialHomotopyGroup Z 2 z)` with the `MonoidAlgebra ℤ G`-module structure
induced by `pi1Action`. -/
@[instance_reducible]
def moduleOfPi1Action {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    {G : Type u} [CommGroup G] (ρ : G →* SimplicialHomotopyGroup Z 1 z) :
    Module (MonoidAlgebra ℤ G) (Additive (SimplicialHomotopyGroup Z 2 z)) :=
  let φ : G →* Module.End ℤ (Additive (SimplicialHomotopyGroup Z 2 z)) :=
    { toFun := fun g ↦
        AddMonoidHom.toIntLinearMap
          { toFun := fun a ↦ Additive.ofMul (pi1Action (ρ g) (Additive.toMul a))
            map_zero' := by
              change Additive.ofMul (pi1Action (ρ g) 1) = Additive.ofMul 1
              apply congrArg Additive.ofMul
              have h := pi1Action_mul_right (ρ g) (1 : SimplicialHomotopyGroup Z 2 z) 1
              rw [mul_one] at h
              exact mul_eq_left.1 h.symm
            map_add' := fun a b ↦ by
              change Additive.ofMul (pi1Action (ρ g) (Additive.toMul a * Additive.toMul b)) =
                Additive.ofMul (pi1Action (ρ g) (Additive.toMul a) *
                  pi1Action (ρ g) (Additive.toMul b))
              rw [pi1Action_mul_right] }
      map_one' := by
        ext a
        change Additive.ofMul (pi1Action (ρ 1) (Additive.toMul a)) = a
        rw [map_one, pi1Action_one]; rfl
      map_mul' := fun g h ↦ by
        ext a
        change Additive.ofMul (pi1Action (ρ (g * h)) (Additive.toMul a)) =
          Additive.ofMul (pi1Action (ρ g) (pi1Action (ρ h) (Additive.toMul a)))
        rw [mul_comm g h, map_mul, pi1Action_mul_left] }
  Module.compHom (Additive (SimplicialHomotopyGroup Z 2 z))
    (MonoidAlgebra.lift ℤ (Module.End ℤ (Additive (SimplicialHomotopyGroup Z 2 z))) G φ).toRingHom

lemma moduleOfPi1Action_of_smul {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    {G : Type u} [CommGroup G] (ρ : G →* SimplicialHomotopyGroup Z 1 z)
    (g : G) (a : SimplicialHomotopyGroup Z 2 z) :
    @HSMul.hSMul (MonoidAlgebra ℤ G)
      (Additive (SimplicialHomotopyGroup Z 2 z))
      (Additive (SimplicialHomotopyGroup Z 2 z))
      (@instHSMul _ _ (moduleOfPi1Action ρ).toSMul)
      (MonoidAlgebra.of ℤ G g) (Additive.ofMul a) =
    Additive.ofMul (pi1Action (ρ g) a) := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (Additive (SimplicialHomotopyGroup Z 2 z))) G _
      (MonoidAlgebra.of ℤ G g)) (Additive.ofMul a) = _
  rw [MonoidAlgebra.lift_of]
  rfl

end Pi1Action

/-! ### Part 4: Equivariant simplicial Hurewicz homomorphism -/

section SimplicialHurewicz

variable {G : Type u} [CommGroup G]

/-- Map a 2-cycle `x : C.X 2` (`C.d 2 1 x = 0`) to its homology class in `C.homology 2`. -/
def cycleClass2 {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (x : C.X 2) (hx : C.d 2 1 x = 0) : C.homology 2 :=
  (C.homologyIsoSc' 3 2 1 (by simp) (by simp)).inv
    ((C.sc' 3 2 1).homologyπ ((C.sc' 3 2 1).moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.2 hx⟩))

lemma cycleClass2_add {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    {x y : C.X 2} (hx : C.d 2 1 x = 0) (hy : C.d 2 1 y = 0) :
    cycleClass2 C (x + y) (by rw [map_add, hx, hy, add_zero]) =
      cycleClass2 C x hx + cycleClass2 C y hy := by
  unfold cycleClass2
  rw [← map_add, ← map_add, ← map_add]
  rfl

lemma cycleClass2_smul {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (r : R) {x : C.X 2} (hx : C.d 2 1 x = 0) :
    cycleClass2 C (r • x) (by rw [map_smul, hx, smul_zero]) = r • cycleClass2 C x hx := by
  unfold cycleClass2
  rw [← map_smul, ← map_smul, ← map_smul]
  rfl

lemma cycleClass2_neg {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    {x : C.X 2} (hx : C.d 2 1 x = 0) :
    cycleClass2 C (-x) (by rw [map_neg, hx, neg_zero]) = -cycleClass2 C x hx := by
  unfold cycleClass2
  rw [← map_neg, ← map_neg, ← map_neg]
  rfl

lemma cycleClass2_sub {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    {x y : C.X 2} (hx : C.d 2 1 x = 0) (hy : C.d 2 1 y = 0) :
    cycleClass2 C (x - y) (by rw [map_sub, hx, hy, sub_self]) =
      cycleClass2 C x hx - cycleClass2 C y hy := by
  unfold cycleClass2
  rw [← map_sub, ← map_sub, ← map_sub]
  rfl

lemma cycleClass2_eq_zero_of_boundary {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) {x : C.X 2} (hx : C.d 2 1 x = 0)
    (b : C.X 3) (hb : C.d 3 2 b = x) :
    cycleClass2 C x hx = 0 := by
  unfold cycleClass2
  have h1 : (C.sc' 3 2 1).moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.2 hx⟩ =
      (C.sc' 3 2 1).toCycles b := by
    apply (ModuleCat.mono_iff_injective (C.sc' 3 2 1).moduleCatCyclesIso.hom).1 inferInstance
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply,
      ← ConcreteCategory.comp_apply, ShortComplex.toCycles_moduleCatCyclesIso_hom]
    apply Subtype.ext
    exact hb.symm
  rw [h1]
  change (C.homologyIsoSc' 3 2 1 (by simp) (by simp)).inv
    (((C.sc' 3 2 1).toCycles ≫ (C.sc' 3 2 1).homologyπ) b) = 0
  rw [ShortComplex.toCycles_comp_homologyπ]
  simp

lemma homologyMap_cycleClass2 {R : Type u} [Ring R]
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (φ : C ⟶ D)
    {x : C.X 2} (hx : C.d 2 1 x = 0) :
    HomologicalComplex.homologyMap φ 2 (cycleClass2 C x hx) =
      cycleClass2 D (φ.f 2 x) (by
        have hcomm := congrArg (fun f : C.X 2 ⟶ D.X 1 ↦ f x) (φ.comm 2 1)
        change (D.d 2 1) (φ.f 2 x) = (φ.f 1) ((C.d 2 1) x) at hcomm
        rw [hcomm, hx, map_zero]) := by
  unfold cycleClass2
  have hnat' : (C.homologyIsoSc' 3 2 1 (by simp) (by simp)).inv ≫
      HomologicalComplex.homologyMap φ 2 =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ 3 2 1).map φ) ≫
        (D.homologyIsoSc' 3 2 1 (by simp) (by simp)).inv :=
    ((HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) (ComplexShape.down ℕ) 3 2 1
      (by simp) (by simp)).inv.naturality φ).symm
  rw [← ConcreteCategory.comp_apply, hnat', ConcreteCategory.comp_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (D.sc' 3 2 1).iCycles).1 inferInstance
  rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  rfl

/-- Every constant simplex in positive degree is degenerate. -/
private lemma mem_degenerate_const (Z : SSet.{u}) (z : Z _⦋0⦌) (k : ℕ) :
    SSet.yonedaEquiv (SSet.const z : (Δ[k + 1] : SSet.{u}) ⟶ Z) ∈ Z.degenerate (k + 1) := by
  have hepi : Epi (SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0) :=
    @IsSplitEpi.epi _ _ _ _ _ (IsSplitEpi.mk' ⟨SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0, Subsingleton.elim _ _⟩)
  exact (SSet.mem_degenerate_iff Z _).2 ⟨0, by omega, SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0,
    hepi, z, rfl⟩

/-- The group element `g ∈ G` assigned by `α : S ⟶ BG G` to a 1-simplex `e : Δ[1] ⟶ S`. -/
def edgeLabel {S : SSet.{u}} (α : S ⟶ BG G) (e : Δ[1] ⟶ S) : G :=
  let c : ComposableArrows (SingleObj G) 1 := SSet.yonedaEquiv (e ≫ α)
  c.hom

/-- The normalized 2-chain `(p, 1)` associated to a pointed 2-simplex `p : Z.PtSimplex 2 z`. -/
private def ptSimplexChain {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G) (p : Z.PtSimplex 2 z) :
    (coverNormalizedChainComplex α).X 2 :=
  ((simplicialCover α).ιNormalizedChainComplex (R := AddCommGrpCat.of (ULift.{u} ℤ))
    (show (simplicialCover α) _⦋2⦌ from (SSet.yonedaEquiv p.map, (1 : G)))) (ULift.up 1)

private lemma ptSimplexChain_d_eq_zero {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G)
    (p : Z.PtSimplex 2 z) :
    (coverNormalizedChainComplex α).d 2 1 (ptSimplexChain α p) = 0 := by
  let E := simplicialCover α
  let R := coeffInt.{u}
  let σ : E _⦋2⦌ := (SSet.yonedaEquiv p.map, (1 : G))
  have hd := congrArg (fun f : R ⟶ (E.normalizedChainComplex R).X 1 ↦ f (ULift.up 1))
    (E.ιNormalizedChainComplex_d (R := R) σ)
  change (E.ιNormalizedChainComplex (R := R) σ ≫ (E.normalizedChainComplex R).d 2 1) (ULift.up 1) =
    (0 : (E.normalizedChainComplex R).X 1)
  rw [hd]
  have hsum : (∑ i : Fin 3, (-1 : ℤ) ^ i.val •
      E.ιNormalizedChainComplex (R := R) (E.δ i σ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hdeg : E.δ i σ ∈ E.degenerate 1 := by
      rw [simplicialCover.mem_degenerate_iff]
      have hface : Z.δ i (SSet.yonedaEquiv p.map) = SSet.yonedaEquiv (SSet.const z) := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, simSphere2.ptSimplex_δ p i]
      rw [show (E.δ i σ).1 = Z.δ i (SSet.yonedaEquiv p.map) from rfl, hface]
      exact mem_degenerate_const Z z 0
    rw [E.ιNormalizedChainComplex_eq_zero _ hdeg, smul_zero]
  rw [hsum]
  rfl

/-- Raw Hurewicz map sending a pointed 2-simplex `p : Z.PtSimplex 2 z` to its class in
`(coverNormalizedChainComplex α).homology 2`. -/
def simplicialHurewiczRaw {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G)
    (p : Z.PtSimplex 2 z) : (coverNormalizedChainComplex α).homology 2 :=
  cycleClass2 (coverNormalizedChainComplex α) (ptSimplexChain α p)
    (ptSimplexChain_d_eq_zero α p)

/-- Helper: boundary of a `3`-simplex `(σ, 1)` in `coverNormalizedChainComplex α` whose
`0`-th face is degenerate and whose `1, 2, 3`-faces are pointed `2`-simplices. -/
private lemma d3_simplex_eq {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G)
    (σ : (Δ[3] : SSet.{u}) ⟶ Z)
    (h0 : stdSimplex.δ (0 : Fin 4) ≫ σ = SSet.const z)
    (p₁ p₂ p₃ : Z.PtSimplex 2 z)
    (h1 : stdSimplex.δ (1 : Fin 4) ≫ σ = p₁.map)
    (h2 : stdSimplex.δ (2 : Fin 4) ≫ σ = p₂.map)
    (h3 : stdSimplex.δ (3 : Fin 4) ≫ σ = p₃.map) :
    (coverNormalizedChainComplex α).d 3 2
      (((simplicialCover α).ιNormalizedChainComplex (R := AddCommGrpCat.of (ULift.{u} ℤ))
        (show (simplicialCover α) _⦋3⦌ from (SSet.yonedaEquiv σ, (1 : G)))) (ULift.up 1)) =
      -ptSimplexChain α p₁ + ptSimplexChain α p₂ - ptSimplexChain α p₃ := by
  let E := simplicialCover α
  let R := coeffInt.{u}
  let τ : E _⦋3⦌ := (SSet.yonedaEquiv σ, (1 : G))
  have hd := congrArg (fun f : R ⟶ (E.normalizedChainComplex R).X 2 ↦ f (ULift.up 1))
    (E.ιNormalizedChainComplex_d (R := R) τ)
  change (E.ιNormalizedChainComplex (R := R) τ ≫ (E.normalizedChainComplex R).d 3 2) (ULift.up 1) = _
  rw [hd]
  have hface0 : E.δ 0 τ ∈ E.degenerate 2 := by
    rw [simplicialCover.mem_degenerate_iff]
    change Z.δ 0 (SSet.yonedaEquiv σ) ∈ Z.degenerate 2
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h0]
    exact mem_degenerate_const Z z 1
  have hface_pos (i : Fin 4) (hi : i ≠ 0) :
      E.δ i τ = (Z.δ i (SSet.yonedaEquiv σ), (1 : G)) := by
    refine Prod.ext rfl ?_
    change (1 : G) * (simplexOriginEdge α (SSet.yonedaEquiv σ) (i.succAbove 0))⁻¹ = 1
    have hi0 : i.succAbove (0 : Fin 3) = 0 := by fin_cases i <;> simp_all
    rw [hi0, simplexOriginEdge_zero, inv_one, mul_one]
  have hδ1 : E.δ 1 τ = (SSet.yonedaEquiv p₁.map, (1 : G)) := by
    rw [hface_pos 1 (by decide), ← SSet.stdSimplex.yonedaEquiv_δ_comp, h1]
  have hδ2 : E.δ 2 τ = (SSet.yonedaEquiv p₂.map, (1 : G)) := by
    rw [hface_pos 2 (by decide), ← SSet.stdSimplex.yonedaEquiv_δ_comp, h2]
  have hδ3 : E.δ 3 τ = (SSet.yonedaEquiv p₃.map, (1 : G)) := by
    rw [hface_pos 3 (by decide), ← SSet.stdSimplex.yonedaEquiv_δ_comp, h3]
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    Fin.val_two, show ((-1 : ℤ) ^ 2) = 1 from rfl,
    show (3 : Fin 4).val = 3 from rfl, show ((-1 : ℤ) ^ 3) = -1 from rfl]
  rw [E.ιNormalizedChainComplex_eq_zero _ hface0, hδ1, hδ2, hδ3]
  change (0 : (coverNormalizedChainComplex α).X 2) + (-ptSimplexChain α p₁) +
    ptSimplexChain α p₂ + (-ptSimplexChain α p₃) = _
  abel

private lemma ptSimplexChain_const {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G) :
    ptSimplexChain α (RelativeMorphism.const : Z.PtSimplex 2 z) = 0 := by
  let E := simplicialCover α
  have hdeg : (show E _⦋2⦌ from
      (SSet.yonedaEquiv (RelativeMorphism.const : Z.PtSimplex 2 z).map, (1 : G))) ∈
      E.degenerate 2 := by
    rw [simplicialCover.mem_degenerate_iff]
    exact mem_degenerate_const Z z 1
  change (E.ιNormalizedChainComplex (R := AddCommGrpCat.of (ULift.{u} ℤ)) _) (ULift.up 1) = 0
  rw [E.ιNormalizedChainComplex_eq_zero _ hdeg]
  rfl

lemma simplicialHurewiczRaw_eq_of_relStruct {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G)
    {p q : Z.PtSimplex 2 z} (h : p.RelStruct q (Fin.last 2)) :
    simplicialHurewiczRaw α p = simplicialHurewiczRaw α q := by
  have hd := d3_simplex_eq α h.map
    (h.δ_map_of_lt 0 (by decide))
    RelativeMorphism.const p q
    (h.δ_map_of_lt 1 (by decide))
    h.δ_castSucc_map h.δ_succ_map
  rw [ptSimplexChain_const, neg_zero, zero_add] at hd
  have h0 : cycleClass2 (coverNormalizedChainComplex α)
      (ptSimplexChain α p - ptSimplexChain α q)
      (by rw [map_sub, ptSimplexChain_d_eq_zero, ptSimplexChain_d_eq_zero, sub_self]) = 0 :=
    cycleClass2_eq_zero_of_boundary (coverNormalizedChainComplex α) _ _ hd
  have hsub : cycleClass2 (coverNormalizedChainComplex α)
      (ptSimplexChain α p - ptSimplexChain α q)
      (by rw [map_sub, ptSimplexChain_d_eq_zero, ptSimplexChain_d_eq_zero, sub_self]) =
      simplicialHurewiczRaw α p - simplicialHurewiczRaw α q :=
    cycleClass2_sub (coverNormalizedChainComplex α)
      (ptSimplexChain_d_eq_zero α p) (ptSimplexChain_d_eq_zero α q)
  rw [hsub] at h0
  exact sub_eq_zero.1 h0

/-- The simplicial Hurewicz map `π₂(Z, z) → H₂(coverNormalizedChainComplex α)`. -/
def simplicialHurewiczMap {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G) :
    SimplicialHomotopyGroup Z 2 z → (coverNormalizedChainComplex α).homology 2 :=
  Quot.lift (simplicialHurewiczRaw α) (fun _ _ ⟨h⟩ ↦ simplicialHurewiczRaw_eq_of_relStruct α h)

@[simp]
lemma simplicialHurewiczMap_mk {Z : SSet.{u}} {z : Z _⦋0⦌} (α : Z ⟶ BG G)
    (p : Z.PtSimplex 2 z) :
    simplicialHurewiczMap α (SimplicialHomotopyGroup.mk p) = simplicialHurewiczRaw α p := by
  rfl

lemma simplicialHurewiczMap_mul {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌} (α : Z ⟶ BG G)
    (a b : SimplicialHomotopyGroup Z 2 z) :
    simplicialHurewiczMap α (a * b) =
      simplicialHurewiczMap α a + simplicialHurewiczMap α b := by
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  induction b using SimplicialHomotopyGroup.induction_on with | h q =>
  have hmul := SimplicialHomotopyGroup.mulStruct p q (Fin.last 1)
  set r := SimplicialHomotopyGroup.mulSimplex p q (Fin.last 1)
  have hd := d3_simplex_eq α hmul.map
    (hmul.δ_map_of_lt 0 (by decide))
    q r p
    hmul.δ_castSucc_castSucc_map hmul.δ_succ_castSucc_map hmul.δ_succ_succ_map
  have h0 := cycleClass2_eq_zero_of_boundary (coverNormalizedChainComplex α)
    (by
      rw [map_sub, map_add, map_neg, ptSimplexChain_d_eq_zero, ptSimplexChain_d_eq_zero,
        ptSimplexChain_d_eq_zero]
      simp)
    _ hd
  have hsplit : cycleClass2 (coverNormalizedChainComplex α)
      (-ptSimplexChain α q + ptSimplexChain α r - ptSimplexChain α p)
      (by
        rw [map_sub, map_add, map_neg, ptSimplexChain_d_eq_zero, ptSimplexChain_d_eq_zero,
          ptSimplexChain_d_eq_zero]
        simp) =
      -simplicialHurewiczRaw α q + simplicialHurewiczRaw α r - simplicialHurewiczRaw α p := by
    rw [cycleClass2_sub _ (by rw [map_add, map_neg, ptSimplexChain_d_eq_zero, ptSimplexChain_d_eq_zero]; simp)
        (ptSimplexChain_d_eq_zero α p),
      cycleClass2_add _ (by rw [map_neg, ptSimplexChain_d_eq_zero, neg_zero]) (ptSimplexChain_d_eq_zero α r),
      cycleClass2_neg _ (ptSimplexChain_d_eq_zero α q)]
    rfl
  rw [hsplit] at h0
  rw [SimplicialHomotopyGroup.mk_mul_mk, simplicialHurewiczMap_mk, simplicialHurewiczMap_mk,
    simplicialHurewiczMap_mk]
  have hr : simplicialHurewiczRaw α r = simplicialHurewiczRaw α p + simplicialHurewiczRaw α q := by
    have h1 := sub_eq_zero.1 h0
    have h2 := congrArg (simplicialHurewiczRaw α q + ·) h1
    simpa [add_comm, add_left_comm, add_assoc] using h2
  exact hr

/-- Equivariance of `simplicialHurewiczMap`: monodromy along a loop `γ` multiplies the
Hurewicz class by `MonoidAlgebra.of ℤ G (edgeLabel α γ.map)`. -/
theorem simplicialHurewiczMap_pi1Action {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (α : Z ⟶ BG G) (γ : Z.PtSimplex 1 z) (a : SimplicialHomotopyGroup Z 2 z) :
    simplicialHurewiczMap α (pi1Action (SimplicialHomotopyGroup.mk γ) a) =
      MonoidAlgebra.of ℤ G (edgeLabel α γ.map) • simplicialHurewiczMap α a := by
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  obtain ⟨q, ⟨Φ⟩⟩ := exists_actionStruct γ p
  rw [pi1Action_eq_of_actionStruct Φ, simplicialHurewiczMap_mk, simplicialHurewiczMap_mk]
  -- Descend `Φ` to a simplicial homotopy `H : simSphere2.desc p ≃ simSphere2.desc q`.
  let H : SSet.Homotopy (simSphere2.desc p) (simSphere2.desc q) :=
    simSphere2.homotopyOfPrism γ Φ.map Φ.ι₀_map Φ.ι₁_map Φ.boundary_map
  let Hα := simplicialCover.homotopyPostcomp H α
  let Hcov := simplicialCover.liftHomotopy α H
  -- On `simSphere2`, every map to `BG G` is constant, so `homotopyIso Hα` acts by
  -- multiplying the fiber by `(edgeLabel α γ.map)⁻¹`.
  have hlab : simplicialCover.homotopyVertexLabel Hα simSphere2.baseVertex =
      edgeLabel α γ.map := by
    unfold simplicialCover.homotopyVertexLabel edgeLabel
    have hpt : (simSphere2.pt ▷ (Δ[1] : SSet.{u})) ≫ H.h = snd _ _ ≫ γ.map :=
      simSphere2.homotopyOfPrism_pt γ Φ.map Φ.ι₀_map Φ.ι₁_map Φ.boundary_map
    have hpt_app := congrArg (fun φ : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ ⟶ Z _⦋1⦌ ↦
      φ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) (NatTrans.congr_app hpt (op ⦋1⦌))
    change H.h.app (op ⦋1⦌) (simSphere2.pt.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      γ.map.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at hpt_app
    have hσ0 : simSphere2.pt.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) =
        simSphere2.σ 0 simSphere2.baseVertex := by
      rw [simSphere2.pt_eq_const]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ simSphere2.map φ.op simSphere2.baseVertex)
        (Subsingleton.elim _ _)
    rw [hσ0] at hpt_app
    have h1 : simplexOriginEdge Hα.h
        (simSphere2.σ 0 simSphere2.baseVertex, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 1 =
        (SSet.yonedaEquiv (γ.map ≫ α)).hom := by
      change (α.app (op ⦋1⦌) (H.h.app (op ⦋1⦌) _)).hom = _
      rw [hpt_app]
      rfl
    exact h1
  -- Compare `(simplicialCover.map (simSphere2.desc p) α)` and
  -- `(homotopyIso Hα).hom ≫ (simplicialCover.map (simSphere2.desc q) α)` on `H₂` of
  -- normalized chains via `toNormalizedChainComplex` and `fromNormalizedChainComplex`!
  let R := coeffInt.{u}
  have hH_hom := SSet.Homotopy.congr_homologyMap Hcov R 2
  let βp : simSphere2.{u} ⟶ BG G := simSphere2.desc p ≫ α
  have hnorm_hom :
      HomologicalComplex.homologyMap
        (SSet.normalizedChainComplexMap (simplicialCover.map (simSphere2.desc p) α) R) 2 =
      HomologicalComplex.homologyMap
        (SSet.normalizedChainComplexMap
          ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R) 2 := by
    have hnat1 := (simplicialCover βp).toNormalizedChainComplex_normalizedChainComplexMap
      (simplicialCover.map (simSphere2.desc p) α) R
    have hnat2 := (simplicialCover βp).toNormalizedChainComplex_normalizedChainComplexMap
      ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R
    have h1 := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ 2) hnat1
    have h2 := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ 2) hnat2
    simp only [HomologicalComplex.homologyMap_comp] at h1 h2
    have hH2 : HomologicalComplex.homologyMap
        (SSet.chainComplexMap (simplicialCover.map (simSphere2.desc p) α) R) 2 =
        HomologicalComplex.homologyMap
        (SSet.chainComplexMap
          ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R) 2 :=
      hH_hom
    have hiso : IsIso (HomologicalComplex.homologyMap
        ((simplicialCover βp).toNormalizedChainComplex R) 2) :=
      (quasiIsoAt_iff_isIso_homologyMap _ 2).1 (inferInstance : QuasiIsoAt _ 2)
    rw [← cancel_epi (HomologicalComplex.homologyMap
      ((simplicialCover βp).toNormalizedChainComplex R) 2), h1, h2, hH2]
  -- Lift `hnorm_hom` to `ModuleCat (MonoidAlgebra ℤ G)` and apply to the fundamental 2-cycle of `simSphere2`!
  let cellPt : simSphere2.{u}.PtSimplex 2 simSphere2.baseVertex :=
    { map := simSphere2.cell
      comm := simSphere2.boundary_cell }
  have hcell_p : (coverNormalizedChainComplexMap (simSphere2.desc p) α).f 2
      (ptSimplexChain βp cellPt) = ptSimplexChain α p := by
    have hnat := congrArg (fun f : R ⟶ ((simplicialCover α).normalizedChainComplex R).X 2 ↦
      f (ULift.up 1))
      (SSet.ι_normalizedChainComplexMap_f (simplicialCover.map (simSphere2.desc p) α) R
        (show (simplicialCover βp) _⦋2⦌ from (SSet.yonedaEquiv simSphere2.cell, (1 : G))))
    change ((simplicialCover βp).ιNormalizedChainComplex (R := R) _ ≫
      (SSet.normalizedChainComplexMap (simplicialCover.map (simSphere2.desc p) α) R).f 2)
      (ULift.up 1) = _
    rw [hnat]
    have hσ : (simplicialCover.map (simSphere2.desc p) α).app (op ⦋2⦌)
        (SSet.yonedaEquiv simSphere2.cell, (1 : G)) = (SSet.yonedaEquiv p.map, (1 : G)) := by
      refine Prod.ext ?_ rfl
      change (simSphere2.desc p).app (op ⦋2⦌) (SSet.yonedaEquiv simSphere2.cell) = _
      rw [← SSet.yonedaEquiv_comp, simSphere2.cell_desc]
    rw [hσ]
    rfl
  have hcell_q : ((SSet.normalizedChainComplexMap
      ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R).f 2)
      (ptSimplexChain βp cellPt) =
      MonoidAlgebra.of ℤ G (edgeLabel α γ.map)⁻¹ • ptSimplexChain α q := by
    have hnat := congrArg (fun f : R ⟶ ((simplicialCover α).normalizedChainComplex R).X 2 ↦
      f (ULift.up 1))
      (SSet.ι_normalizedChainComplexMap_f
        ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R
        (show (simplicialCover βp) _⦋2⦌ from (SSet.yonedaEquiv simSphere2.cell, (1 : G))))
    change ((simplicialCover βp).ιNormalizedChainComplex (R := R) _ ≫
      (SSet.normalizedChainComplexMap
        ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R).f 2)
      (ULift.up 1) = _
    rw [hnat]
    have hv : simSphere2.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op
        (SSet.yonedaEquiv simSphere2.cell) = simSphere2.baseVertex := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ simSphere2.cell =
          SSet.const simSphere2.baseVertex := by
        have h1 : stdSimplex.δ (2 : Fin 3) ≫ simSphere2.cell = SSet.const simSphere2.baseVertex := by
          have := congrArg (fun φ : (∂Δ[2] : SSet.{u}) ⟶ simSphere2 ↦
            simSphere2.boundaryFace 1 2 ≫ φ) simSphere2.boundary_cell
          dsimp at this
          rw [← Category.assoc, simSphere2.boundaryFace_ι] at this
          simpa using this
        rw [h1, SSet.comp_const]
      have h0' : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
      rw [h0', op_comp, Functor.map_comp_apply]
      change simSphere2.δ 1 (simSphere2.δ 2 (SSet.yonedaEquiv simSphere2.cell)) = _
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        h0, SSet.yonedaEquiv_const]
    have hpt_eq : ((simplicialCover.homotopyIso Hα).hom ≫
        simplicialCover.map (simSphere2.desc q) α).app (op ⦋2⦌)
        (SSet.yonedaEquiv simSphere2.cell, (1 : G)) =
        (SSet.yonedaEquiv q.map, (edgeLabel α γ.map)⁻¹) := by
      refine Prod.ext ?_ ?_
      · change (simSphere2.desc q).app (op ⦋2⦌) (SSet.yonedaEquiv simSphere2.cell) = _
        rw [← SSet.yonedaEquiv_comp, simSphere2.cell_desc]
      · change (1 : G) * (simplicialCover.homotopyVertexLabel Hα
            (simSphere2.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op
              (SSet.yonedaEquiv simSphere2.cell)))⁻¹ = _
        rw [hv, hlab, one_mul]
    rw [hpt_eq]
    have hmul_eq := congrArg (fun f : R ⟶ ((simplicialCover α).normalizedChainComplex R).X 2 ↦
      f (ULift.up 1))
      (SSet.ι_normalizedChainComplexMap_f (simplicialCover.mulLeft α (edgeLabel α γ.map)⁻¹) R
        (show (simplicialCover α) _⦋2⦌ from (SSet.yonedaEquiv q.map, (1 : G))))
    have hmul_pt : (simplicialCover.mulLeft α (edgeLabel α γ.map)⁻¹).app (op ⦋2⦌)
        (SSet.yonedaEquiv q.map, (1 : G)) = (SSet.yonedaEquiv q.map, (edgeLabel α γ.map)⁻¹) := by
      exact Prod.ext rfl (mul_one _)
    rw [hmul_pt] at hmul_eq
    rw [← hmul_eq, ConcreteCategory.comp_apply]
    exact (moduleOfGroupAction_of_smul
      (((simplicialCover α).normalizedChainComplex coeffInt.{u}).X 2)
      (fun g ↦ (SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f 2)
      (by simp [simplicialCover.mulLeft_one, SSet.normalizedChainComplexMap])
      (fun g h ↦ by
        rw [simplicialCover.mulLeft_mul]
        have := congrArg (fun ψ : (simplicialCover α).normalizedChainComplex coeffInt.{u} ⟶
            (simplicialCover α).normalizedChainComplex coeffInt.{u} ↦ ψ.f 2)
          ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp
            (simplicialCover.mulLeft α h) (simplicialCover.mulLeft α g))
        exact this.trans (HomologicalComplex.comp_f _ _ 2))
      (edgeLabel α γ.map)⁻¹ (ptSimplexChain α q)).symm
  -- Apply `hnorm_hom` to the underlying `AddCommGrpCat` homology class of `ptSimplexChain βp cellPt`!
  let U := forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}
  have heq_class :
      simplicialHurewiczRaw α p =
        MonoidAlgebra.of ℤ G (edgeLabel α γ.map)⁻¹ • simplicialHurewiczRaw α q := by
    let φ₁ : coverNormalizedChainComplex βp ⟶ coverNormalizedChainComplex α :=
      coverNormalizedChainComplexMap (simSphere2.desc p) α
    have hφ₂_eq : ∀ g : G,
        SSet.normalizedChainComplexMap (simplicialCover.mulLeft βp g) R ≫
          SSet.normalizedChainComplexMap
            ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R =
        SSet.normalizedChainComplexMap
            ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R ≫
          SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) R := by
      intro g
      change ((SSet.normalizedChainComplexFunctorObj R).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj R).map _) =
        ((SSet.normalizedChainComplexFunctorObj R).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj R).map _)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext n ⟨σ, x⟩
      exact Prod.ext rfl (mul_assoc g x _)
    have h₁ : HomologicalComplex.homologyMap φ₁ 2 (simplicialHurewiczRaw βp cellPt) =
        simplicialHurewiczRaw α p := by
      unfold simplicialHurewiczRaw
      rw [homologyMap_cycleClass2]
      congr 1
    let eDom : (U.mapHomologicalComplex _).obj (coverNormalizedChainComplex βp) ≅
        (simplicialCover βp).normalizedChainComplex R :=
      HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by ext x; rfl)
    let eCod : (U.mapHomologicalComplex _).obj (coverNormalizedChainComplex α) ≅
        (simplicialCover α).normalizedChainComplex R :=
      HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by ext x; rfl)
    let φ₂ : coverNormalizedChainComplex βp ⟶ coverNormalizedChainComplex α :=
      liftChainMap (SSet.normalizedChainComplexMap
        ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R) hφ₂_eq
    have h₂ : HomologicalComplex.homologyMap φ₂ 2 (simplicialHurewiczRaw βp cellPt) =
        MonoidAlgebra.of ℤ G (edgeLabel α γ.map)⁻¹ • simplicialHurewiczRaw α q := by
      unfold simplicialHurewiczRaw
      rw [homologyMap_cycleClass2]
      have hval : φ₂.f 2 (ptSimplexChain βp cellPt) =
          MonoidAlgebra.of ℤ G (edgeLabel α γ.map)⁻¹ • ptSimplexChain α q := hcell_q
      rw [← cycleClass2_smul]
      congr 1
    have hφ_eq : HomologicalComplex.homologyMap φ₁ 2 = HomologicalComplex.homologyMap φ₂ 2 := by
      apply U.map_injective
      have hU1 : HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₁) 2 ≫
          (((coverNormalizedChainComplex α).sc 2).mapHomologyIso U).hom =
          (((coverNormalizedChainComplex βp).sc 2).mapHomologyIso U).hom ≫
            U.map (HomologicalComplex.homologyMap φ₁ 2) :=
        ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor _ _ 2).map φ₁) U
      have hU2 : HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₂) 2 ≫
          (((coverNormalizedChainComplex α).sc 2).mapHomologyIso U).hom =
          (((coverNormalizedChainComplex βp).sc 2).mapHomologyIso U).hom ≫
            U.map (HomologicalComplex.homologyMap φ₂ 2) :=
        ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor _ _ 2).map φ₂) U
      have hφ1U : (U.mapHomologicalComplex _).map φ₁ =
          eDom.hom ≫ SSet.normalizedChainComplexMap (simplicialCover.map (simSphere2.desc p) α) R ≫
            eCod.inv := by ext n x; rfl
      have hφ2U : (U.mapHomologicalComplex _).map φ₂ =
          eDom.hom ≫ SSet.normalizedChainComplexMap
            ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (simSphere2.desc q) α) R ≫
            eCod.inv := by ext n x; rfl
      have hmap_eq : HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₁) 2 =
          HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₂) 2 := by
        rw [hφ1U, hφ2U, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
          HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, hnorm_hom]
      rw [← cancel_epi (((coverNormalizedChainComplex βp).sc 2).mapHomologyIso U).hom,
        ← hU1, ← hU2, hmap_eq]
    rw [← h₁, hφ_eq, h₂]
  calc simplicialHurewiczRaw α q
      = (1 : MonoidAlgebra ℤ G) • simplicialHurewiczRaw α q := (one_smul _ _).symm
    _ = (MonoidAlgebra.of ℤ G (edgeLabel α γ.map) *
          MonoidAlgebra.of ℤ G (edgeLabel α γ.map)⁻¹) • simplicialHurewiczRaw α q := by
        rw [← map_mul, mul_inv_cancel, map_one]
    _ = MonoidAlgebra.of ℤ G (edgeLabel α γ.map) •
          (MonoidAlgebra.of ℤ G (edgeLabel α γ.map)⁻¹ • simplicialHurewiczRaw α q) :=
        mul_smul _ _ _
    _ = MonoidAlgebra.of ℤ G (edgeLabel α γ.map) • simplicialHurewiczRaw α p := by
        rw [← heq_class]

/-- Naturality of `simplicialHurewiczMap` under pointed maps over `BG G`. -/
theorem simplicialHurewiczMap_naturality {Z W : SSet.{u}} {z : Z _⦋0⦌} {w : W _⦋0⦌}
    (f : Z ⟶ W) (hf : f.app (op ⦋0⦌) z = w) (α : W ⟶ BG G)
    (a : SimplicialHomotopyGroup Z 2 z) :
    HomologicalComplex.homologyMap (coverNormalizedChainComplexMap f α) 2
        (simplicialHurewiczMap (f ≫ α) a) =
      simplicialHurewiczMap α (SimplicialHomotopyGroup.map f w hf a) := by
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  rw [simplicialHurewiczMap_mk, SimplicialHomotopyGroup.map_mk, simplicialHurewiczMap_mk]
  unfold simplicialHurewiczRaw
  rw [homologyMap_cycleClass2]
  congr 1
  have hnat := congrArg (fun φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((simplicialCover α).normalizedChainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).X 2 ↦
      φ (ULift.up 1))
    (SSet.ι_normalizedChainComplexMap_f (simplicialCover.map f α)
      (AddCommGrpCat.of (ULift.{u} ℤ))
      (show (simplicialCover (f ≫ α)) _⦋2⦌ from (SSet.yonedaEquiv p.map, (1 : G))))
  change ((simplicialCover (f ≫ α)).ιNormalizedChainComplex (R := AddCommGrpCat.of (ULift.{u} ℤ)) _ ≫
    (SSet.normalizedChainComplexMap (simplicialCover.map f α)
      (AddCommGrpCat.of (ULift.{u} ℤ))).f 2) (ULift.up 1) = _
  rw [hnat]
  have hσ : (simplicialCover.map f α).app (op ⦋2⦌) (SSet.yonedaEquiv p.map, (1 : G)) =
      (SSet.yonedaEquiv (p.pushforward' f w hf).map, (1 : G)) :=
    Prod.ext (SSet.yonedaEquiv_comp _ _).symm rfl
  rw [hσ]
  rfl

/-- The `MonoidAlgebra ℤ G`-linear equivariant Hurewicz homomorphism from `π₂(Z, z)` to
`(coverNormalizedChainComplex α).homology 2`, given a section `ρ : G →* π₁(Z, z)` matching
`α` on edge labels. -/
def simplicialHurewicz {Z : SSet.{u}} [Z.KanComplex] {z : Z _⦋0⦌}
    (α : Z ⟶ BG G) (ρ : G →* SimplicialHomotopyGroup Z 1 z)
    (hρ : ∀ (g : G) (γ : Z.PtSimplex 1 z), SimplicialHomotopyGroup.mk γ = ρ g →
      edgeLabel α γ.map = g) :
    letI := moduleOfPi1Action ρ
    Additive (SimplicialHomotopyGroup Z 2 z) →ₗ[MonoidAlgebra ℤ G]
      (coverNormalizedChainComplex α).homology 2 := by
  letI : Module (MonoidAlgebra ℤ G) (Additive (SimplicialHomotopyGroup Z 2 z)) :=
    moduleOfPi1Action ρ
  exact
    { toFun := fun a ↦ simplicialHurewiczMap α (Additive.toMul a)
      map_add' := fun a b ↦ simplicialHurewiczMap_mul α (Additive.toMul a) (Additive.toMul b)
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          obtain ⟨γ, hγ⟩ := SimplicialHomotopyGroup.mk_surjective (ρ g)
          have hact := moduleOfPi1Action_of_smul ρ g (Additive.toMul a)
          change simplicialHurewiczMap α (Additive.toMul _) = _
          rw [show (Additive.ofMul (Additive.toMul a)) = a from rfl] at hact
          rw [hact, toMul_ofMul, ← hγ, simplicialHurewiczMap_pi1Action, hρ g γ hγ]
        | add r₁ r₂ ih₁ ih₂ =>
          rw [add_smul]
          exact (simplicialHurewiczMap_mul α _ _).trans
            ((congrArg₂ (· + ·) ih₁ ih₂).trans (add_smul r₁ r₂ _).symm)
        | smul c r ih =>
          rw [smul_assoc]
          let f : Additive (SimplicialHomotopyGroup Z 2 z) →+
              (coverNormalizedChainComplex α).homology 2 :=
            { toFun := fun b ↦ simplicialHurewiczMap α (Additive.toMul b)
              map_zero' := by
                have h := simplicialHurewiczMap_mul α (1 : SimplicialHomotopyGroup Z 2 z) 1
                rw [mul_one] at h
                have h' := congrArg (· - simplicialHurewiczMap α (1 : SimplicialHomotopyGroup Z 2 z)) h
                simpa using h'.symm
              map_add' := fun b₁ b₂ ↦ simplicialHurewiczMap_mul α _ _ }
          exact (map_zsmul f c _).trans ((congrArg (c • ·) ih).trans (smul_assoc c r _).symm) }

end SimplicialHurewicz

end

end HigherToposTheory
