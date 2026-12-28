module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedSquares
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismPasting

/-! The actual evaluated tetrahedron squares paste along their identified
shared sides. The result retains the six outer paths with their whiskers. -/

open CategoryTheory Opposite SSet MonoidalCategory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

private theorem edgeSource_eq_of_simplex_eq {Y : SSet.{u}} {a b a' b' : Y _⦋0⦌}
    {f : Edge a b} {g : Edge a' b'} (e : f.edge = g.edge) : a = a' :=
  f.src_eq.symm.trans ((congrArg (Y.δ 1) e).trans g.src_eq)

private theorem edgeTarget_eq_of_simplex_eq {Y : SSet.{u}} {a b a' b' : Y _⦋0⦌}
    {f : Edge a b} {g : Edge a' b'} (e : f.edge = g.edge) : b = b' :=
  f.tgt_eq.symm.trans ((congrArg (Y.δ 0) e).trans g.tgt_eq)

private def PrismOuterClassEquation {Y : SSet.{u}} [Y.KanComplex] (P Q R : KanPathSquare Y)
    (h₂ : P.f.edge = Q.f.edge) (h₁ : Q.h.edge = R.h.edge) : Prop :=
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  let a₂ := congrArg HomotopyCategory.mk (edgeSource_eq_of_simplex_eq h₂)
  let a₁ := congrArg HomotopyCategory.mk (edgeSource_eq_of_simplex_eq h₁)
  let b₂ := congrArg HomotopyCategory.mk (edgeTarget_eq_of_simplex_eq h₂)
  let c₁ := congrArg HomotopyCategory.mk (edgeTarget_eq_of_simplex_eq h₁)
  (homMk P.h ≫ homMk P.k) ≫ inv (homMk P.g) ≫ eqToHom b₂ ≫ homMk Q.g =
    eqToHom (a₂.trans a₁) ≫ (homMk R.f ≫ homMk R.g) ≫ inv (homMk R.k) ≫
      eqToHom c₁.symm ≫ homMk Q.k

private theorem pasteKanPathSquares {Y : SSet.{u}} [Y.KanComplex] (P Q R : KanPathSquare Y)
    (h₂ : P.f.edge = Q.f.edge) (h₁ : Q.h.edge = R.h.edge) :
    PrismOuterClassEquation P Q R h₂ h₁ := by
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  have ha₂ := edgeSource_eq_of_simplex_eq h₂
  have ha₁ := edgeSource_eq_of_simplex_eq h₁
  have hb₂ := edgeTarget_eq_of_simplex_eq h₂
  have hc₁ := edgeTarget_eq_of_simplex_eq h₁
  rcases P with ⟨p₀, p₁, p₂, p₃, pf, pg, ph, pk, hp⟩
  rcases Q with ⟨q₀, q₁, q₂, q₃, qf, qg, qh, qk, hq⟩
  rcases R with ⟨r₀, r₁, r₂, r₃, rf, rg, rh, rk, hr⟩
  change p₀ = q₀ at ha₂
  change q₀ = r₀ at ha₁
  change p₁ = q₁ at hb₂
  change q₂ = r₂ at hc₁
  subst q₀ r₀ q₁ r₂
  have hf : pf = qf := Edge.ext h₂
  have hh : qh = rh := Edge.ext h₁
  subst qf rh
  simpa only [PrismOuterClassEquation, eqToHom_refl, Category.id_comp] using
    refinementPrism_paste (C := HomotopyCategory Y) (homMk pf) (homMk qh) (homMk pg) (homMk qg) (homMk qk) (homMk rk)
      (homMk ph) (homMk pk) (homMk rf) (homMk rg) hp hq hr

/-- Evaluate the actual coherent prism along any map out of its common
endpoint Hom and paste its three specified squares in the resulting Kan complex. -/
private theorem evaluatedPrism_paste {D : SmallSimplicialCategory.{u}}
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D)
    (hKan : ∀ (x y : D), (x ⟶[SSet.{u}] y).KanComplex)
    {Y : SSet.{u}} [Y.KanComplex] (E : endpointHom (prismTetraBoundary H 2) ⟶ Y) :
    PrismOuterClassEquation (evaluatedPrismSquare H 2 hKan E) (evaluatedPrismSquare H 1 hKan E)
      (evaluatedPrismSquare H 0 hKan E) (evaluatedPrismSquare_shared H hKan E).1
      (evaluatedPrismSquare_shared H hKan E).2 :=
  pasteKanPathSquares _ _ _ _ _

end

end HigherToposTheory.HoyoisEquivalenceRecognition
