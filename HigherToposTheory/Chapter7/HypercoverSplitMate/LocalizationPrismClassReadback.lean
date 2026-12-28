module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedPasting

/-! Read the two pasted square equations on named native edges, removing
the faces whose evaluated intervals are constant. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private abbrev MiddlePrismClassEquation {Y : SSet.{u}} [Y.KanComplex]
    {c w u u' v : Y _⦋0⦌}
    (T₀ : Edge c u) (T₁ : Edge c v) (α₀ : Edge w u) (α₁ : Edge w u') (qR : Edge u' v) : Prop :=
  letI := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  homMk T₀ ≫ inv (homMk α₀) ≫ homMk α₁ = homMk T₁ ≫ inv (homMk qR)

/-- With the coefficient sides and the first unit triangle strict, the
middle prism gives the equation on its five moving boundary paths. -/
private theorem middlePrism_classReadback {Y : SSet.{u}} [Y.KanComplex]
    (P Q R : KanPathSquare Y)
    (h₂ : P.f.edge = Q.f.edge) (h₁ : Q.h.edge = R.h.edge)
    (hP : P.h.edge = (Edge.id P.a).edge)
    (hQ : Q.k.edge = (Edge.id Q.c).edge)
    (hR : R.f.edge = (Edge.id R.a).edge)
    {c w u u' v : Y _⦋0⦌}
    (T₀ : Edge c u) (T₁ : Edge c v) (α₀ : Edge w u) (α₁ : Edge w u') (qR : Edge u' v)
    (hT₀ : P.k.edge = T₀.edge) (hT₁ : R.g.edge = T₁.edge)
    (hα₀ : P.g.edge = α₀.edge) (hα₁ : Q.g.edge = α₁.edge) (hqR : R.k.edge = qR.edge) :
    MiddlePrismClassEquation T₀ T₁ α₀ α₁ qR := by
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  have hPaste := pasteKanPathSquares P Q R h₂ h₁
  have hpq₀ := edgeSource_eq_of_simplex_eq h₂
  have hqr₀ := edgeSource_eq_of_simplex_eq h₁
  have hpq₁ := edgeTarget_eq_of_simplex_eq h₂
  have hqr₁ := edgeTarget_eq_of_simplex_eq h₁
  have hp₂ := edgeTarget_eq_of_simplex_eq hP
  have hq₂ := edgeTarget_eq_of_simplex_eq hQ
  have hr₂ := edgeTarget_eq_of_simplex_eq hR
  rcases P with ⟨p₀, p₁, p₂, p₃, pf, pg, ph, pk, hp⟩
  rcases Q with ⟨q₀, q₁, q₂, q₃, qf, qg, qh, qk, hq⟩
  rcases R with ⟨r₀, r₁, r₂, r₃, rf, rg, rh, rk, hr⟩
  change p₀ = q₀ at hpq₀
  change q₀ = r₀ at hqr₀
  change p₁ = q₁ at hpq₁
  change q₂ = r₂ at hqr₁
  change p₂ = p₀ at hp₂
  change q₃ = q₂ at hq₂
  change r₁ = r₀ at hr₂
  subst q₀ r₀ q₁ r₂ p₂ q₃ r₁
  have hph : ph = Edge.id p₀ := Edge.ext hP
  have hqk : qk = Edge.id q₂ := Edge.ext hQ
  have hrf : rf = Edge.id p₀ := Edge.ext hR
  subst ph qk rf
  have hc : p₀ = c := edgeSource_eq_of_simplex_eq hT₀
  have hu : p₃ = u := edgeTarget_eq_of_simplex_eq hT₀
  have hv : r₃ = v := edgeTarget_eq_of_simplex_eq hT₁
  have hw : p₁ = w := edgeSource_eq_of_simplex_eq hα₀
  have hu' : q₂ = u' := edgeTarget_eq_of_simplex_eq hα₁
  subst c u v w u'
  have hpk : pk = T₀ := Edge.ext hT₀
  have hrg : rg = T₁ := Edge.ext hT₁
  have hpg : pg = α₀ := Edge.ext hα₀
  have hqg : qg = α₁ := Edge.ext hα₁
  have hrk : rk = qR := Edge.ext hqR
  subst pk rg pg qg rk
  simpa only [PrismOuterClassEquation, eqToHom_refl, HomotopyCategory.homMk_id,
    Category.id_comp, Category.comp_id] using hPaste

/-- With the two augmentation and two mate sides strict, the second
prism compares its two diagonal sides followed by the mate homotopy. -/
private theorem matePrism_classReadback {Y : SSet.{u}} [Y.KanComplex]
    (P Q R : KanPathSquare Y)
    (h₂ : P.f.edge = Q.f.edge) (h₁ : Q.h.edge = R.h.edge)
    (hP : P.g.edge = (Edge.id P.b).edge)
    (hQ₀ : Q.g.edge = (Edge.id Q.b).edge) (hQ₁ : Q.k.edge = (Edge.id Q.c).edge)
    (hR : R.k.edge = (Edge.id R.c).edge)
    {w u u' x : Y _⦋0⦌}
    (α₀ : Edge w u) (α₁ : Edge w u') (W₀ : Edge u x) (W₁ : Edge u' x)
    (hα₀ : P.h.edge = α₀.edge) (hα₁ : R.f.edge = α₁.edge)
    (hW₀ : P.k.edge = W₀.edge) (hW₁ : R.g.edge = W₁.edge) :
    homMk α₀ ≫ homMk W₀ = homMk α₁ ≫ homMk W₁ := by
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  have hPaste := pasteKanPathSquares P Q R h₂ h₁
  have hpq₀ := edgeSource_eq_of_simplex_eq h₂
  have hqr₀ := edgeSource_eq_of_simplex_eq h₁
  have hpq₁ := edgeTarget_eq_of_simplex_eq h₂
  have hqr₁ := edgeTarget_eq_of_simplex_eq h₁
  have hp₂ := edgeTarget_eq_of_simplex_eq hP
  have hq₂ := edgeTarget_eq_of_simplex_eq hQ₀
  have hq₃ := edgeTarget_eq_of_simplex_eq hQ₁
  have hr₂ := edgeTarget_eq_of_simplex_eq hR
  rcases P with ⟨p₀, p₁, p₂, p₃, pf, pg, ph, pk, hp⟩
  rcases Q with ⟨q₀, q₁, q₂, q₃, qf, qg, qh, qk, hq⟩
  rcases R with ⟨r₀, r₁, r₂, r₃, rf, rg, rh, rk, hr⟩
  change p₀ = q₀ at hpq₀
  change q₀ = r₀ at hqr₀
  change p₁ = q₁ at hpq₁
  change q₂ = r₂ at hqr₁
  change p₃ = p₁ at hp₂
  change q₃ = q₁ at hq₂
  change q₃ = q₂ at hq₃
  change r₃ = r₂ at hr₂
  subst q₀ r₀ q₁ r₂ p₃ q₃ q₂ r₃
  have hpg : pg = Edge.id p₁ := Edge.ext hP
  have hqg : qg = Edge.id p₁ := Edge.ext hQ₀
  have hqk : qk = Edge.id p₁ := Edge.ext hQ₁
  have hrk : rk = Edge.id p₁ := Edge.ext hR
  subst pg qg qk rk
  have hw : p₀ = w := edgeSource_eq_of_simplex_eq hα₀
  have hu : p₂ = u := edgeTarget_eq_of_simplex_eq hα₀
  have hu' : r₁ = u' := edgeTarget_eq_of_simplex_eq hα₁
  have hx : p₁ = x := edgeTarget_eq_of_simplex_eq hW₀
  subst w u u' x
  have hph : ph = α₀ := Edge.ext hα₀
  have hrf : rf = α₁ := Edge.ext hα₁
  have hpk : pk = W₀ := Edge.ext hW₀
  have hrg : rg = W₁ := Edge.ext hW₁
  subst ph rf pk rg
  simpa only [PrismOuterClassEquation, eqToHom_refl, HomotopyCategory.homMk_id,
    Category.id_comp, Category.comp_id, IsIso.inv_id] using hPaste

end

end HigherToposTheory.HoyoisEquivalenceRecognition
