module

public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Pullback functors from Cartesian cylinders over an edge

Let `p : E ⟶ S` be a Cartesian fibration and let `e` be an edge of `S`. A pullback functor `g`
along `e` is only determined up to homotopy. This file recognizes it from a cylinder in the total
space `E` itself: if `H : K × Δ¹ ⟶ E` lies over `e` and is Cartesian on each `{x} × Δ¹`, then `g`
sends the face `H(-, 1)` to the face `H(-, 0)`, up to homotopy.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem endpointInclusion_fst {E S : SSet.{u}} (p : E ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S)
    (i : Fin 2) :
    ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
      pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = pullback.fst p _ := by
  rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
    Iso.inv_hom_id_assoc]

/-- A cylinder `H : K × Δ¹ ⟶ E` over an edge `e`, Cartesian on each `{x} × Δ¹`, exhibits its face
at `0` as the composition of its face at `1` with any pullback functor along `e`. -/
theorem areHomotopic_comp_of_cartesianCylinder {E S K : SSet.{u}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ E) (hH : H ≫ p = snd K (Δ[1] : SSet.{u}) ≫ e)
    (hC : ∀ x : K _⦋0⦌, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ H))
    (k₁ : K ⟶ pullback p (edgeEndpointPoint e 1)) (k₀ : K ⟶ pullback p (edgeEndpointPoint e 0))
    (h₁ : k₁ ≫ pullback.fst p _ = IntervalCorrespondence.intervalFace K 1 ≫ H)
    (h₀ : k₀ ≫ pullback.fst p _ = IntervalCorrespondence.intervalFace K 0 ≫ H) :
    AreHomotopic (k₁ ≫ g) k₀ := by
  let q := pullback.snd p e
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  let L : K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p e := pullback.lift H (snd _ _) hH
  have hL : L ≫ q = snd _ _ := pullback.lift_snd _ _ _
  obtain ⟨G, hG⟩ := hg
  let γ : pullback p (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p e := G.hom
  have hγ : γ ≫ q = snd _ _ := G.over
  have hγ₁ : IntervalCorrespondence.intervalFace _ 1 ≫ γ =
      (IntervalCorrespondence.ofEdge p e).targetInclusion := G.atTarget
  have hγ₀ : IntervalCorrespondence.intervalFace _ 0 ≫ γ =
      g ≫ (IntervalCorrespondence.ofEdge p e).sourceInclusion := G.atSource
  let L' : K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p e := (k₁ ▷ (Δ[1] : SSet.{u})) ≫ γ
  have hL' : L' ≫ q = snd _ _ := by
    dsimp only [L']
    rw [Category.assoc, hγ, whiskerRight_snd]
  have hface (i : Fin 2) : IntervalCorrespondence.intervalFace K i ≫ (k₁ ▷ (Δ[1] : SSet.{u})) =
      k₁ ≫ IntervalCorrespondence.intervalFace _ i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hinc {k : K ⟶ pullback p e} {i : Fin 2} (f : K ⟶ pullback p (edgeEndpointPoint e i))
      (h : k ≫ pullback.fst p e = f ≫ pullback.fst p _)
      (h' : k ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
      k = f ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
        pullback.fst (pullback.snd p e) _ := by
    apply pullback.hom_ext
    · rw [h, Category.assoc, endpointInclusion_fst]
    · rw [h', Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        ← Category.assoc, SSet.comp_const]
  have hLface (i : Fin 2) : (IntervalCorrespondence.intervalFace K i ≫ L) ≫ q =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    rw [Category.assoc, hL]; exact lift_snd _ _
  have hL₁ := hinc (k := IntervalCorrespondence.intervalFace K 1 ≫ L) k₁
    (by rw [Category.assoc, pullback.lift_fst, h₁]) (hLface 1)
  have hL₀ := hinc (k := IntervalCorrespondence.intervalFace K 0 ≫ L) k₀
    (by rw [Category.assoc, pullback.lift_fst, h₀]) (hLface 0)
  have hL'₁ : IntervalCorrespondence.intervalFace K 1 ≫ L' =
      k₁ ≫ (IntervalCorrespondence.ofEdge p e).targetInclusion := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ γ) (hface 1)).trans
      ((Category.assoc _ _ _).trans (congrArg (k₁ ≫ ·) hγ₁)))
  have hL'₀ : IntervalCorrespondence.intervalFace K 0 ≫ L' =
      k₁ ≫ g ≫ (IntervalCorrespondence.ofEdge p e).sourceInclusion := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ γ) (hface 0)).trans
      ((Category.assoc _ _ _).trans (congrArg (k₁ ≫ ·) hγ₀)))
  have hCL (x : K _⦋0⦌) : IsCartesianEdge q (IntervalCorrespondence.intervalEdge x ≫ L) :=
    isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p e) _
      (by rw [Category.assoc, pullback.lift_fst]; exact hC x)
  have hCL' (x : K _⦋0⦌) : IsCartesianEdge q (IntervalCorrespondence.intervalEdge x ≫ L') := by
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (k₁ ▷ (Δ[1] : SSet.{u})) =
        IntervalCorrespondence.intervalEdge (k₁.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    have h : IntervalCorrespondence.intervalEdge x ≫ L' =
        IntervalCorrespondence.intervalEdge (k₁.app (op ⦋0⦌) x) ≫ γ :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ) hEdge)
    rw [h]
    exact hG _
  have hF := areHomotopic_of_cartesian_cylinders hq L' L hL' hL (hL'₁.trans hL₁.symm) hCL' hCL
  let e₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
  have key {k : K ⟶ pullback p e} (f : K ⟶ pullback p (edgeEndpointPoint e 0))
      (hk : k = f ≫ e₀.inv ≫ pullback.fst (pullback.snd p e) _)
      (w : k ≫ q = stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
      pullback.lift k (stdSimplex.isTerminalObj₀.from K) w ≫ e₀.hom = f := by
    rw [← Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hk, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h := hF.comp_right e₀.hom
  rwa [key (k₁ ≫ g) (hL'₀.trans (Category.assoc _ _ _).symm), key k₀ hL₀] at h

end

end HigherToposTheory
