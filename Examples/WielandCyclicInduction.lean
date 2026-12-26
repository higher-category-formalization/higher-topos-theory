module

import HigherToposTheory.Chapter7.WielandCyclicInduction
import all HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Examples for the Wieland cyclic prime-power diagonal induction

1. Genuine nontrivial quotient (`p = 2`, `r = 1`): `cyclicReductionHom 2 1`
   from `C_4` onto `C_2` is non-injective and nonconstant; its literal vertex
   fiber has two distinct 1-simplices and is isomorphic to `B(C_2)`.
2. Non-contractible Kan target `Two` (two-point discrete space): the prime-order
   constant diagonal `Two ⟶ Map(B(C_2), Two)` is an isomorphism, so the
   induction yields geometric weak equivalences for `pre (cyclicReductionMap 2 1)`
   and for `constantDiagramMap (cyclicClassifyingNerve 2 d) Two` for all `d`.
3. Non-example (`X = B(C_2)`): the constant diagonal `B(C_2) ⟶ Map(B(C_2), B(C_2))`
   fails to be a geometric weak equivalence, detected on `π₀` by the constant
   and identity endomorphisms of `B(C_2)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory
open HigherToposTheory.FunctorAccessibility
open HigherToposTheory.WielandProfiniteSite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.Examples.WielandCyclicInduction

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev B2 : SSet.{0} := nerve (SingleObj (Multiplicative (ZMod 2)))

private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private abbrev b2Vertex : B2 _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star _)

private abbrev b2Edge (g : Multiplicative (ZMod 2)) : B2 _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) g

private abbrev b2Triangle (g h : Multiplicative (ZMod 2)) : B2 _⦋2⦌ :=
  ComposableArrows.mk₂ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (X₂ := SingleObj.star _) g h

private theorem b2Edge_ext {σ τ : B2 _⦋1⦌}
    (h : σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      τ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) : σ = τ := by
  apply CategoryTheory.Functor.ext
  · intro i j hij
    simp only [eqToHom_refl, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one, one_mul]
    fin_cases i <;> fin_cases j
    · exact (σ.map_id 0).trans (τ.map_id 0).symm
    · exact h
    · exact absurd hij.le (by decide)
    · exact (σ.map_id 1).trans (τ.map_id 1).symm
  · intro i
    rfl

/-- The standard reduction `C_4 → C_2` is genuinely nontrivial: it has a
nonzero kernel element (`2 : ZMod 4`) and a nonzero image (`1 : ZMod 4`). -/
example :
    let a : Multiplicative (ZMod (2 ^ 2)) := Multiplicative.ofAdd (2 : ZMod 4)
    let b : Multiplicative (ZMod (2 ^ 2)) := Multiplicative.ofAdd (1 : ZMod 4)
    a ≠ 1 ∧ cyclicReductionHom 2 1 a = 1 ∧ cyclicReductionHom 2 1 b ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (2 : ZMod 4) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (2 : ZMod 4) ≠ 0) h0
  · rw [cyclicReductionHom_apply]
    apply Multiplicative.toAdd.injective
    change ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 1)) (ZMod (2 ^ 1)) (2 : ZMod 4) = 0
    have h2 : (2 : ZMod 4) = ((2 : ℕ) : ZMod (2 ^ 2)) := rfl
    rw [h2, map_natCast]
    decide
  · intro h
    rw [cyclicReductionHom_apply] at h
    have h0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 1)) (ZMod (2 ^ 1)) (1 : ZMod 4) = 0 :=
      congrArg Multiplicative.toAdd h
    rw [map_one] at h0
    exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) h0

/-- The literal vertex fiber of the nontrivial left fibration
`cyclicReductionMap 2 1 : B(C_4) ⟶ B(C_2)` has two distinct 1-simplices. -/
example :
    let v : (Δ[0] : SSet.{0}) ⟶ cyclicClassifyingNerve 2 1 :=
      SSet.const (ComposableArrows.mk₀ (SingleObj.star _))
    ∃ x y : (pullback v (cyclicReductionMap 2 1)) _⦋1⦌, x ≠ y := by
  intro v
  let e := cyclicReductionVertexFiberIso 2 1 v
  let s₀ : B2 _⦋1⦌ := b2Edge 1
  let s₁ : B2 _⦋1⦌ := b2Edge (Multiplicative.ofAdd (1 : ZMod 2))
  refine ⟨e.inv.app (op ⦋1⦌) s₀, e.inv.app (op ⦋1⦌) s₁, ?_⟩
  intro h
  have h' : s₀ = s₁ := by
    have h1 := congrArg (e.hom.app (op ⦋1⦌)) h
    have hi : ∀ z : B2 _⦋1⦌, e.hom.app (op ⦋1⦌) (e.inv.app (op ⦋1⦌) z) = z := fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋1⦌)) z
    rw [hi, hi] at h1
    exact h1
  have hm : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := by
    have hmap := congrArg (fun σ : B2 _⦋1⦌ => σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h'
    exact hmap
  have h0 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd hm
  exact (by decide : (0 : ZMod 2) ≠ 1) h0

/-- The discrete two-point Kan complex `Two` is not weakly contractible: its
`π₀` separates `false` and `true`. -/
example : π₀.mk (X := Two) false ≠ π₀.mk (X := Two) true := by
  intro h
  have hlift := congrArg (π₀.lift (X := Two) id (fun x y e => by
    have h1 : Two.δ 1 e.edge = x := e.src_eq
    have h0 : Two.δ 0 e.edge = y := e.tgt_eq
    exact h1.symm.trans h0)) h
  exact Bool.false_ne_true hlift

private theorem constantDiagramMap_B2_Two_isIso :
    IsIso (constantDiagramMap B2 Two) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro x y hxy
    have hev := congrArg ((evalAtVertex b2Vertex Two).app k) hxy
    have hl : ∀ z : Two.obj k,
        (evalAtVertex b2Vertex Two).app k ((constantDiagramMap B2 Two).app k z) = z := fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (constantDiagramMap_eval (C := Two) b2Vertex) k) z
    rw [hl, hl] at hev
    exact hev
  · intro z
    let f : B2 ⊗ SSet.stdSimplex.obj k.unop ⟶ Two := uncurry (SSet.yonedaEquiv.symm z)
    let v0 : (SSet.stdSimplex.obj k.unop) _⦋0⦌ :=
      stdSimplex.obj₀Equiv.symm (0 : Fin (k.unop.len + 1))
    let b : Bool := f.app (op ⦋0⦌) (b2Vertex, v0)
    have hconst : ∀ (m : SimplexCategoryᵒᵖ) (p : (B2 ⊗ SSet.stdSimplex.obj k.unop).obj m),
        f.app m p = b := by
      intro m p
      let c0 : ⦋0⦌ ⟶ m.unop := SimplexCategory.const ⦋0⦌ m.unop 0
      have hm := ConcreteCategory.congr_hom (f.naturality c0.op) p
      change f.app (op ⦋0⦌) ((B2 ⊗ SSet.stdSimplex.obj k.unop).map c0.op p) = f.app m p at hm
      rw [← hm]
      let q : (B2 ⊗ SSet.stdSimplex.obj k.unop) _⦋0⦌ := (B2 ⊗ SSet.stdSimplex.obj k.unop).map c0.op p
      have hq1 : q.1 = b2Vertex := ComposableArrows.ext₀ rfl
      let i : Fin (k.unop.len + 1) := stdSimplex.obj₀Equiv q.2
      let edgeK : (SSet.stdSimplex.obj k.unop) _⦋1⦌ :=
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j => if j = 0 then 0 else i, by
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · exact Fin.zero_le i
          · exact absurd hab (by decide)
          · exact le_rfl⟩)
      let edgeB : B2 _⦋1⦌ := b2Edge 1
      let edgePair : (B2 ⊗ SSet.stdSimplex.obj k.unop) _⦋1⦌ := (edgeB, edgeK)
      have h1 := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) edgePair
      have h0 := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) edgePair
      change f.app (op ⦋0⦌) (B2.δ 1 edgeB, (SSet.stdSimplex.obj k.unop).δ 1 edgeK) =
        f.app (op ⦋1⦌) edgePair at h1
      change f.app (op ⦋0⦌) (B2.δ 0 edgeB, (SSet.stdSimplex.obj k.unop).δ 0 edgeK) =
        f.app (op ⦋1⦌) edgePair at h0
      have hb1 : B2.δ 1 edgeB = b2Vertex := ComposableArrows.ext₀ rfl
      have hb0 : B2.δ 0 edgeB = b2Vertex := ComposableArrows.ext₀ rfl
      have hk1 : (SSet.stdSimplex.obj k.unop).δ 1 edgeK = v0 := by
        apply stdSimplex.obj₀Equiv.injective
        rfl
      have hk0 : (SSet.stdSimplex.obj k.unop).δ 0 edgeK = q.2 := by
        apply stdSimplex.obj₀Equiv.injective
        change i = stdSimplex.obj₀Equiv q.2
        rfl
      rw [hb1, hk1] at h1
      rw [hb0, hk0] at h0
      change f.app (op ⦋0⦌) (q.1, q.2) = b
      rw [hq1, h0, ← h1]
    refine ⟨b, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have heq : uncurry (SSet.yonedaEquiv.symm ((constantDiagramMap B2 Two).app k b)) =
        snd B2 (SSet.stdSimplex.obj k.unop) ≫ SSet.yonedaEquiv.symm b := by
      rw [← SSet.yonedaEquiv_symm_comp, constantDiagramMap, uncurry_natural_left, uncurry_curry,
        whiskerLeft_snd]
    rw [heq]
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro p
    exact (hconst m p).symm

/-- Applying the conditional induction to the nontrivial quotient `C_4 → C_2`
and the non-contractible Kan complex `Two` yields geometric weak equivalences
for precomposition and for every prime-power classifying nerve `B(C_{2^d})`. -/
example :
    let : Two.KanComplex := kanComplex_const Bool
    simplicialGeometricWeakEquivalences ((pre (cyclicReductionMap 2 1)).app Two) ∧
    simplicialGeometricWeakEquivalences (constantDiagramMap (cyclicClassifyingNerve 2 2) Two) ∧
    simplicialGeometricWeakEquivalences (constantDiagramMap (cyclicClassifyingNerve 2 3) Two) := by
  let : Two.KanComplex := kanComplex_const Bool
  have : IsIso (constantDiagramMap B2 Two) := constantDiagramMap_B2_Two_isIso
  have h1 : simplicialGeometricWeakEquivalences (constantDiagramMap B2 Two) :=
    simplicialGeometricWeakEquivalences.of_isIso _
  refine ⟨simplicialGeometricWeakEquivalences_pre_cyclicReductionMap 2 Two h1 1,
    simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower 2 Two h1 2,
    simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower 2 Two h1 3⟩

/-- Non-example: for `X = B(C_2)`, the prime-order diagonal
`B(C_2) ⟶ Map(B(C_2), B(C_2))` is NOT a geometric weak equivalence, because
the constant map and identity map lie in distinct path components of
`Map(B(C_2), B(C_2))` while `π₀(B(C_2))` is a singleton. -/
example : ¬ simplicialGeometricWeakEquivalences (constantDiagramMap B2 B2) := by
  intro hwe
  let gen : B2 _⦋1⦌ := b2Edge (Multiplicative.ofAdd (1 : ZMod 2))
  let evalGen : ((ihom B2).obj B2) _⦋0⦌ → ZMod 2 := fun z =>
    let f : B2 ⟶ B2 :=
      CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2) ≫
        uncurry (SSet.yonedaEquiv.symm z)
    Multiplicative.toAdd ((f.app (op ⦋1⦌) gen).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have hinv : ∀ ⦃x₀ x₁ : ((ihom B2).obj B2) _⦋0⦌⦄ (_ : ((ihom B2).obj B2).Edge x₀ x₁),
      evalGen x₀ = evalGen x₁ := by
    intro x₀ x₁ e
    let H : B2 ⊗ (Δ[1] : SSet.{0}) ⟶ B2 := uncurry (SSet.yonedaEquiv.symm e.edge)
    let τL : (B2 ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ :=
      (b2Triangle (Multiplicative.ofAdd (1 : ZMod 2)) 1,
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩))
    let τU : (B2 ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ :=
      (b2Triangle 1 (Multiplicative.ofAdd (1 : ZMod 2)),
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩))
    have hdiag : (B2 ⊗ (Δ[1] : SSet.{0})).δ 1 τL = (B2 ⊗ (Δ[1] : SSet.{0})).δ 1 τU := by
      apply Prod.ext
      · apply b2Edge_ext
        change (1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) =
          Multiplicative.ofAdd (1 : ZMod 2) * 1
        rw [one_mul, mul_one]
      · apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        fin_cases i <;> rfl
    have hvert : (B2 ⊗ (Δ[1] : SSet.{0})).δ 2 τU = (B2 ⊗ (Δ[1] : SSet.{0})).δ 0 τL := by
      apply Prod.ext
      · apply b2Edge_ext
        rfl
      · apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        fin_cases i <;> rfl
    let sL := H.app (op ⦋2⦌) τL
    let sU := H.app (op ⦋2⦌) τU
    have hcompL : sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        sL.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
      (sL.map_comp _ _).symm
    have hcompU : sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        sU.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
      (sU.map_comp _ _).symm
    have hdiagEq : sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
      have h1 := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (1 : Fin 3)).op) τL
      have h2 := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (1 : Fin 3)).op) τU
      have hface : B2.δ 1 sL = B2.δ 1 sU := h1.symm.trans ((congrArg (H.app (op ⦋1⦌)) hdiag).trans h2)
      exact congrArg (fun σ : B2 _⦋1⦌ => σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hface
    have hvertEq : sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
        sL.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
      have h1 := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (2 : Fin 3)).op) τU
      have h2 := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (0 : Fin 3)).op) τL
      have hface : B2.δ 2 sU = B2.δ 0 sL := h1.symm.trans ((congrArg (H.app (op ⦋1⦌)) hvert).trans h2)
      exact congrArg (fun σ : B2 _⦋1⦌ => σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) hface
    have hbot : Multiplicative.toAdd (sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) = evalGen x₀ := by
      have h1 := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (2 : Fin 3)).op) τL
      have hface : B2.δ 2 sL = H.app (op ⦋1⦌) ((B2 ⊗ (Δ[1] : SSet.{0})).δ 2 τL) := h1.symm
      have heq : (B2 ⊗ (Δ[1] : SSet.{0})).δ 2 τL =
          (B2 ◁ stdSimplex.δ (1 : Fin 2)).app (op ⦋1⦌)
            ((CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2)).app (op ⦋1⦌) gen) := by
        apply Prod.ext
        · apply b2Edge_ext
          rfl
        · apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          fin_cases i <;> rfl
      have hx0 : B2 ◁ stdSimplex.δ (1 : Fin 2) ≫ H = uncurry (SSet.yonedaEquiv.symm x₀) := by
        rw [← uncurry_natural_left, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hx0 (op ⦋1⦌))
        ((CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2)).app (op ⦋1⦌) gen)
      have hres : B2.δ 2 sL =
          (CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2) ≫
            uncurry (SSet.yonedaEquiv.symm x₀)).app (op ⦋1⦌) gen :=
        hface.trans ((congrArg (H.app (op ⦋1⦌)) heq).trans hpt)
      exact congrArg (fun σ : B2 _⦋1⦌ =>
        Multiplicative.toAdd (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) hres
    have htop : Multiplicative.toAdd (sU.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) = evalGen x₁ := by
      have h1 := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ (0 : Fin 3)).op) τU
      have hface : B2.δ 0 sU = H.app (op ⦋1⦌) ((B2 ⊗ (Δ[1] : SSet.{0})).δ 0 τU) := h1.symm
      have heq : (B2 ⊗ (Δ[1] : SSet.{0})).δ 0 τU =
          (B2 ◁ stdSimplex.δ (0 : Fin 2)).app (op ⦋1⦌)
            ((CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2)).app (op ⦋1⦌) gen) := by
        apply Prod.ext
        · apply b2Edge_ext
          rfl
        · apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          fin_cases i <;> rfl
      have hx1 : B2 ◁ stdSimplex.δ (0 : Fin 2) ≫ H = uncurry (SSet.yonedaEquiv.symm x₁) := by
        rw [← uncurry_natural_left, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hx1 (op ⦋1⦌))
        ((CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2)).app (op ⦋1⦌) gen)
      have hres : B2.δ 0 sU =
          (CartesianMonoidalCategory.lift (𝟙 B2) (stdSimplex.isTerminalObj₀.from B2) ≫
            uncurry (SSet.yonedaEquiv.symm x₁)).app (op ⦋1⦌) gen :=
        hface.trans ((congrArg (H.app (op ⦋1⦌)) heq).trans hpt)
      exact congrArg (fun σ : B2 _⦋1⦌ =>
        Multiplicative.toAdd (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) hres
    rw [SingleObj.comp_as_mul] at hcompL hcompU
    let aL01 : Multiplicative (ZMod 2) := sL.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    let aL12 : Multiplicative (ZMod 2) := sL.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    let aU01 : Multiplicative (ZMod 2) := sU.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    let aU12 : Multiplicative (ZMod 2) := sU.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    have heqMul : aL12 * aL01 = aU12 * aU01 := hcompL.trans (hdiagEq.trans hcompU.symm)
    have hvertEq' : aU01 = aL12 := hvertEq
    rw [hvertEq'] at heqMul
    have hadd := congrArg Multiplicative.toAdd heqMul
    simp only [toAdd_mul] at hadd
    have hbot' : Multiplicative.toAdd aL01 = evalGen x₀ := hbot
    have htop' : Multiplicative.toAdd aU12 = evalGen x₁ := htop
    rw [hbot', htop'] at hadd
    exact add_left_cancel (hadd.trans (add_comm _ _))
  let c0 : ((ihom B2).obj B2) _⦋0⦌ := (constantDiagramMap B2 B2).app (op ⦋0⦌) b2Vertex
  let c1 : ((ihom B2).obj B2) _⦋0⦌ := SSet.yonedaEquiv (curry (fst B2 (Δ[0] : SSet.{0})))
  have hc0 : evalGen c0 = 0 := by
    change Multiplicative.toAdd (((CartesianMonoidalCategory.lift (𝟙 B2)
      (stdSimplex.isTerminalObj₀.from B2) ≫
      uncurry (SSet.yonedaEquiv.symm ((constantDiagramMap B2 B2).app (op ⦋0⦌) b2Vertex))).app
        (op ⦋1⦌) gen).map _) = 0
    have hu : uncurry (SSet.yonedaEquiv.symm ((constantDiagramMap B2 B2).app (op ⦋0⦌) b2Vertex)) =
        snd B2 (Δ[0] : SSet.{0}) ≫ SSet.yonedaEquiv.symm b2Vertex := by
      rw [← SSet.yonedaEquiv_symm_comp, constantDiagramMap, uncurry_natural_left, uncurry_curry,
        whiskerLeft_snd]
    rw [hu, lift_snd_assoc]
    rfl
  have hc1 : evalGen c1 = 1 := by
    change Multiplicative.toAdd (((CartesianMonoidalCategory.lift (𝟙 B2)
      (stdSimplex.isTerminalObj₀.from B2) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (fst B2 (Δ[0] : SSet.{0})))))).app
        (op ⦋1⦌) gen).map _) = 1
    rw [Equiv.symm_apply_apply, uncurry_curry, lift_fst]
    rfl
  have hneq : π₀.mk c0 ≠ π₀.mk c1 := by
    intro h
    have he := congrArg (π₀.lift evalGen hinv) h
    change evalGen c0 = evalGen c1 at he
    rw [hc0, hc1] at he
    exact (by decide : (0 : ZMod 2) ≠ 1) he
  have hbij := (isIso_iff_bijective (π₀Functor.map (constantDiagramMap B2 B2))).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ hwe)
  obtain ⟨u, hu⟩ := hbij.2 (π₀.mk c0)
  obtain ⟨v, hv⟩ := hbij.2 (π₀.mk c1)
  have huv : u = v := by
    obtain ⟨a, rfl⟩ := π₀.mk_surjective (X := B2) u
    obtain ⟨b, rfl⟩ := π₀.mk_surjective (X := B2) v
    exact congrArg π₀.mk (ComposableArrows.ext₀ rfl)
  rw [huv] at hu
  exact hneq (hu.symm.trans hv)

end HigherToposTheory.Examples.WielandCyclicInduction
