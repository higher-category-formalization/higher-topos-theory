module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SquareBridge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMateClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftEtale
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SpanApex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ActualShift
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EtaleRestriction
import all HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
import all HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Change of presentation for
`SquareBridge.SpanPrismEquation`, following Lurie's terminal shift argument as
detailed by Keima Akasaka (Hub #4060, comment 8021263839).

One six-triangle presentation `(P₀, Q₀, D₀, A₀, T₀, R₀)` with the six
prescribed 2-simplices and its pointwise `legIso` coherence equation (in either
orientation, including the reversed orientation produced by the prism geometry)
implies `SquareBridge.SpanPrismEquation E` for arbitrary presentations, feeds
`SquareBridge.returnFaces`, `EtaleSquareSpanTransport.returnMate`, and
`shiftSquareBridge`, and discharges the universal presentation quantifier in
the downstream consumers `ShiftChange.EtaleShiftComparison`,
`ShiftMateClient.coequalizerOfShiftMate`, and `EtaleGroupoidRealizationEtale`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms PointwiseKanExtension BicartesianDualClassification
open RelativeHomotopySequence EtaleSliceFibration IntervalCorrespondence
open AugmentedParallelPair
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem compStruct_eq_of_simplex_eq {K : SSet.{v}}
    {x y z : K _⦋0⦌} {f : K.Edge x y} {g : K.Edge y z} {h : K.Edge x z}
    {c₁ c₂ : Edge.CompStruct f g h} (hc : c₁.simplex = c₂.simplex) :
    c₁ = c₂ := by
  cases c₁; cases c₂; cases hc; rfl

private theorem edge_endpoints_eq {K : SSet.{v}}
    {a b a' b' : K _⦋0⦌} {e : K.Edge a b} {e' : K.Edge a' b'}
    (h : e.edge = e'.edge) : a = a' ∧ b = b' :=
  ⟨e.src_eq.symm.trans ((congrArg (K.δ (1 : Fin (0 + 2))) h).trans e'.src_eq),
   e.tgt_eq.symm.trans ((congrArg (K.δ (0 : Fin (0 + 2))) h).trans e'.tgt_eq)⟩

private theorem compStruct_edges_eq {K : SSet.{v}}
    {a b c a' b' c' : K _⦋0⦌}
    {f : K.Edge a b} {g : K.Edge b c} {d : K.Edge a c}
    {f' : K.Edge a' b'} {g' : K.Edge b' c'} {d' : K.Edge a' c'}
    {P : Edge.CompStruct f g d} {P' : Edge.CompStruct f' g' d'}
    (h : P.simplex = P'.simplex) :
    f.edge = f'.edge ∧ g.edge = g'.edge ∧ d.edge = d'.edge :=
  ⟨P.d₂.symm.trans ((congrArg (K.δ (2 : Fin (1 + 2))) h).trans P'.d₂),
   P.d₀.symm.trans ((congrArg (K.δ (0 : Fin (1 + 2))) h).trans P'.d₀),
   P.d₁.symm.trans ((congrArg (K.δ (1 : Fin (1 + 2))) h).trans P'.d₁)⟩

private theorem transfer_six_presentations {K : SSet.{v}}
    (M : ∀ {x m n y z : K _⦋0⦌}
      {i : K.Edge x m} {k : K.Edge m z} {g : K.Edge x y} {r : K.Edge y z}
      {j : K.Edge x n} {l : K.Edge n z} {φ : K.Edge m n} {d d' : K.Edge x z},
      Edge.CompStruct i k d → Edge.CompStruct g r d →
      Edge.CompStruct j l d' → Edge.CompStruct g r d' →
      Edge.CompStruct i φ j → Edge.CompStruct φ l k → Prop)
    {x₀ m₀ n₀ y₀ z₀ : K _⦋0⦌}
    {i₀ : K.Edge x₀ m₀} {k₀ : K.Edge m₀ z₀} {g₀ : K.Edge x₀ y₀} {r₀ : K.Edge y₀ z₀}
    {j₀ : K.Edge x₀ n₀} {l₀ : K.Edge n₀ z₀} {φ₀ : K.Edge m₀ n₀} {d₀ d₀' : K.Edge x₀ z₀}
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀)
    (hM : M P₀ Q₀ D₀ A₀ T₀ R₀)
    {x m n y z : K _⦋0⦌}
    {i : K.Edge x m} {k : K.Edge m z} {g : K.Edge x y} {r : K.Edge y z}
    {j : K.Edge x n} {l : K.Edge n z} {φ : K.Edge m n} {d d' : K.Edge x z}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g r d')
    (T : Edge.CompStruct i φ j) (R : Edge.CompStruct φ l k)
    (ep : P₀.simplex = P.simplex) (eq : Q₀.simplex = Q.simplex)
    (ed : D₀.simplex = D.simplex) (ea : A₀.simplex = A.simplex)
    (et : T₀.simplex = T.simplex) (er : R₀.simplex = R.simplex) :
    M P Q D A T R := by
  obtain ⟨hi, hk, hd_eq⟩ := compStruct_edges_eq ep
  obtain ⟨hg, hr_eq, -⟩ := compStruct_edges_eq eq
  obtain ⟨hj, hl, hd'_eq⟩ := compStruct_edges_eq ed
  obtain ⟨-, hφ, -⟩ := compStruct_edges_eq et
  obtain ⟨hx, hm⟩ := edge_endpoints_eq hi
  obtain ⟨-, hn⟩ := edge_endpoints_eq hj
  obtain ⟨-, hy⟩ := edge_endpoints_eq hg
  obtain ⟨-, hz⟩ := edge_endpoints_eq hk
  subst hx hm hn hy hz
  obtain rfl := Edge.ext hi
  obtain rfl := Edge.ext hk
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hr_eq
  obtain rfl := Edge.ext hj
  obtain rfl := Edge.ext hl
  obtain rfl := Edge.ext hφ
  obtain rfl := Edge.ext hd_eq
  obtain rfl := Edge.ext hd'_eq
  obtain rfl := compStruct_eq_of_simplex_eq ep
  obtain rfl := compStruct_eq_of_simplex_eq eq
  obtain rfl := compStruct_eq_of_simplex_eq ed
  obtain rfl := compStruct_eq_of_simplex_eq ea
  obtain rfl := compStruct_eq_of_simplex_eq et
  obtain rfl := compStruct_eq_of_simplex_eq er
  exact hM

-- Identifying all six triangles at once requires reducing their common faces.
set_option maxHeartbeats 400000 in
attribute [local irreducible] edgeInverseImage legIso in
/-- Change of presentation for the six-triangle pointwise `legIso` equation:
equality of the six underlying 2-simplices identifies all five vertices via
their edge faces, all nine edges via `Edge.ext`, and all six `Edge.CompStruct`
witnesses. -/
private theorem prismPointwiseLaw_of_presentation
    {σP σQ σD σA σT σR : Tops.{u} _⦋2⦌}
    {x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌}
    {i₀ : Edge x₀ m₀} {k₀ : Edge m₀ z₀} {g₀ : Edge x₀ y₀} {r₀ : Edge y₀ z₀}
    {j₀ : Edge x₀ n₀} {l₀ : Edge n₀ z₀} {φ₀ : Edge m₀ n₀} {d₀ d₀' : Edge x₀ z₀}
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀)
    (hp₀ : P₀.simplex = σP) (hq₀ : Q₀.simplex = σQ)
    (hd₀ : D₀.simplex = σD) (ha₀ : A₀.simplex = σA)
    (ht₀ : T₀.simplex = σT) (hr₀ : R₀.simplex = σR)
    (hlaw₀ : ∀ a,
      (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a =
      (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a)
    {x m n y z : Tops.{u} _⦋0⦌}
    {i : Edge x m} {k : Edge m z} {g : Edge x y} {r : Edge y z}
    {j : Edge x n} {l : Edge n z} {φ : Edge m n} {d d' : Edge x z}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g r d')
    (T : Edge.CompStruct i φ j) (R : Edge.CompStruct φ l k)
    (hp : P.simplex = σP) (hq : Q.simplex = σQ)
    (hd : D.simplex = σD) (ha : A.simplex = σA)
    (ht : T.simplex = σT) (hr : R.simplex = σR) :
    ∀ a,
      (mapHomotopyCategory (edgeInverseImage l)).map ((legIso T).hom.app a) ≫
        (legIso D ≪≫ (legIso A).symm).hom.app a =
      (legIso R).hom.app ((mapHomotopyCategory (edgeInverseImage i)).obj a) ≫
        (legIso P ≪≫ (legIso Q).symm).hom.app a :=
  transfer_six_presentations (K := Tops.{u})
    (fun {_ _ _ _ _} {i' _ _ _ _ l' _ _ _} P' Q' D' A' T' R' ↦
      ∀ a,
        (mapHomotopyCategory (edgeInverseImage l')).map ((legIso T').hom.app a) ≫
          (legIso D' ≪≫ (legIso A').symm).hom.app a =
        (legIso R').hom.app ((mapHomotopyCategory (edgeInverseImage i')).obj a) ≫
          (legIso P' ≪≫ (legIso Q').symm).hom.app a)
    P₀ Q₀ D₀ A₀ T₀ R₀ hlaw₀ P Q D A T R
    (hp₀.trans hp.symm) (hq₀.trans hq.symm) (hd₀.trans hd.symm)
    (ha₀.trans ha.symm) (ht₀.trans ht.symm) (hr₀.trans hr.symm)

variable {t₀ : Sq ⟶ Tops.{u}}

/-- Deduce `SquareBridge.SpanPrismEquation E` for all presentations from one set
of six `Edge.CompStruct` witnesses `(P₀, Q₀, D₀, A₀, T₀, R₀)` satisfying the
six prescribed simplex equalities and the pointwise `legIso` law. -/
private theorem spanPrismEquation_of_presentation
    (E : EtaleSquareSpanTransport t₀)
    {x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌}
    {i₀ : Edge x₀ m₀} {k₀ : Edge m₀ z₀} {g₀ : Edge x₀ y₀} {r₀ : Edge y₀ z₀}
    {j₀ : Edge x₀ n₀} {l₀ : Edge n₀ z₀} {φ₀ : Edge m₀ n₀} {d₀ d₀' : Edge x₀ z₀}
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀)
    (hp₀ : P₀.simplex = (lTopSqDownComp t₀).simplex)
    (hq₀ : Q₀.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd₀ : D₀.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha₀ : A₀.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (ht₀ : T₀.simplex = SSet.yonedaEquiv E.span.transport.τ)
    (hr₀ : R₀.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1))
    (hlaw₀ : ∀ a,
      (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a =
      (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a) :
    SpanPrismEquation E := by
  intro x m n y z i k g r j l φ d d' P Q D A T R hp hq hd ha ht hr
  exact prismPointwiseLaw_of_presentation
    P₀ Q₀ D₀ A₀ T₀ R₀ hp₀ hq₀ hd₀ ha₀ ht₀ hr₀ hlaw₀
    P Q D A T R hp hq hd ha ht hr

/-- Deduce `SquareBridge.SpanPrismEquation E` from one distinguished
presentation `(P₀, Q₀, D₀, A₀, T₀, R₀)` whose pointwise `legIso` law has its
two sides reversed (matching the geometric prism equation of `SpanPrism`). -/
private theorem spanPrismEquation_of_reversedPresentation
    (E : EtaleSquareSpanTransport t₀)
    {x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌}
    {i₀ : Edge x₀ m₀} {k₀ : Edge m₀ z₀} {g₀ : Edge x₀ y₀} {r₀ : Edge y₀ z₀}
    {j₀ : Edge x₀ n₀} {l₀ : Edge n₀ z₀} {φ₀ : Edge m₀ n₀} {d₀ d₀' : Edge x₀ z₀}
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀)
    (hp₀ : P₀.simplex = (lTopSqDownComp t₀).simplex)
    (hq₀ : Q₀.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd₀ : D₀.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha₀ : A₀.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (ht₀ : T₀.simplex = SSet.yonedaEquiv E.span.transport.τ)
    (hr₀ : R₀.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1))
    (hlaw₀ : ∀ a,
      (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a =
      (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a) :
    SpanPrismEquation E :=
  spanPrismEquation_of_presentation E P₀ Q₀ D₀ A₀ T₀ R₀ hp₀ hq₀ hd₀ ha₀ ht₀ hr₀
    fun a ↦ (hlaw₀ a).symm

/-- Existential single-presentation form of the geometric prism equation for `E`
with sides in the `SpanPrism` orientation. -/
private def ReversedSpanPrismPresentation (E : EtaleSquareSpanTransport t₀) : Prop :=
  ∃ (x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌)
    (i₀ : Edge x₀ m₀) (k₀ : Edge m₀ z₀) (g₀ : Edge x₀ y₀) (r₀ : Edge y₀ z₀)
    (j₀ : Edge x₀ n₀) (l₀ : Edge n₀ z₀) (φ₀ : Edge m₀ n₀) (d₀ d₀' : Edge x₀ z₀)
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀),
    P₀.simplex = (lTopSqDownComp t₀).simplex ∧
    Q₀.simplex = (lTopSqAcrossComp t₀).simplex ∧
    D₀.simplex = (lTopSqDownComp E.sq.t').simplex ∧
    A₀.simplex = (lTopSqAcrossComp E.sq.t').simplex ∧
    T₀.simplex = SSet.yonedaEquiv E.span.transport.τ ∧
    R₀.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1) ∧
    ∀ a, (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a =
      (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a

/-- Existential single-presentation form of the prism equation for `E` in the
`SpanPrismEquation` orientation. -/
private def SpanPrismPresentation (E : EtaleSquareSpanTransport t₀) : Prop :=
  ∃ (x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌)
    (i₀ : Edge x₀ m₀) (k₀ : Edge m₀ z₀) (g₀ : Edge x₀ y₀) (r₀ : Edge y₀ z₀)
    (j₀ : Edge x₀ n₀) (l₀ : Edge n₀ z₀) (φ₀ : Edge m₀ n₀) (d₀ d₀' : Edge x₀ z₀)
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀),
    P₀.simplex = (lTopSqDownComp t₀).simplex ∧
    Q₀.simplex = (lTopSqAcrossComp t₀).simplex ∧
    D₀.simplex = (lTopSqDownComp E.sq.t').simplex ∧
    A₀.simplex = (lTopSqAcrossComp E.sq.t').simplex ∧
    T₀.simplex = SSet.yonedaEquiv E.span.transport.τ ∧
    R₀.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1) ∧
    ∀ a, (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a =
      (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a

private theorem ReversedSpanPrismPresentation.toSpanPrismEquation
    {E : EtaleSquareSpanTransport t₀} (h : ReversedSpanPrismPresentation E) :
    SpanPrismEquation E := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    P₀, Q₀, D₀, A₀, T₀, R₀, hp₀, hq₀, hd₀, ha₀, ht₀, hr₀, hlaw₀⟩ := h
  exact spanPrismEquation_of_reversedPresentation E
    P₀ Q₀ D₀ A₀ T₀ R₀ hp₀ hq₀ hd₀ ha₀ ht₀ hr₀ hlaw₀

private theorem SpanPrismPresentation.toSpanPrismEquation
    {E : EtaleSquareSpanTransport t₀} (h : SpanPrismPresentation E) :
    SpanPrismEquation E := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    P₀, Q₀, D₀, A₀, T₀, R₀, hp₀, hq₀, hd₀, ha₀, ht₀, hr₀, hlaw₀⟩ := h
  exact spanPrismEquation_of_presentation E
    P₀ Q₀ D₀ A₀ T₀ R₀ hp₀ hq₀ hd₀ ha₀ ht₀ hr₀ hlaw₀

/-- Feed `SquareBridge.returnFaces` on all presented square data from one
distinguished six-triangle presentation `(P₀, Q₀, D₀, A₀, T₀, R₀)`. -/
private theorem returnFaces_of_presentation
    (E : EtaleSquareSpanTransport t₀)
    {x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌}
    {i₀ : Edge x₀ m₀} {k₀ : Edge m₀ z₀} {g₀ : Edge x₀ y₀} {r₀ : Edge y₀ z₀}
    {j₀ : Edge x₀ n₀} {l₀ : Edge n₀ z₀} {φ₀ : Edge m₀ n₀} {d₀ d₀' : Edge x₀ z₀}
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀)
    (hp₀ : P₀.simplex = (lTopSqDownComp t₀).simplex)
    (hq₀ : Q₀.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd₀ : D₀.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha₀ : A₀.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (ht₀ : T₀.simplex = SSet.yonedaEquiv E.span.transport.τ)
    (hr₀ : R₀.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1))
    (hlaw₀ : ∀ a,
      (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a =
      (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a)
    {x m y z x' n y' z' : Tops.{u} _⦋0⦌}
    {i : Edge x m} {k : Edge m z} {g : Edge x y} {r : Edge y z} {d : Edge x z}
    {j : Edge x' n} {l : Edge n z'} {g' : Edge x' y'} {r' : Edge y' z'} {d' : Edge x' z'}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g' r' d')
    (hp : P.simplex = (lTopSqDownComp t₀).simplex)
    (hq : Q.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd : D.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha : A.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (hg : g'.edge = g.edge) (hr : r'.edge = r.edge)
    (hi : i.edge = SSet.yonedaEquiv (vert 0 ≫ t₀))
    (hj : j.edge = SSet.yonedaEquiv (vert 0 ≫ E.sq.t'))
    (hk : k.edge = SSet.yonedaEquiv (horiz 1 ≫ t₀))
    (hl : l.edge = SSet.yonedaEquiv (horiz 1 ≫ E.sq.t'))
    (hm : IsLeftAdjointableSquare (legIso D ≪≫ (legIso A).symm)) :
    IsLeftAdjointableSquare (legIso P ≪≫ (legIso Q).symm) :=
  returnFaces E
    (spanPrismEquation_of_presentation E P₀ Q₀ D₀ A₀ T₀ R₀ hp₀ hq₀ hd₀ ha₀ ht₀ hr₀ hlaw₀)
    P Q D A hp hq hd ha hg hr hi hj hk hl hm

/-- Feed `SquareBridge.returnFaces` on all presented square data from one
distinguished six-triangle presentation with reversed pointwise `legIso` law. -/
private theorem returnFaces_of_reversedPresentation
    (E : EtaleSquareSpanTransport t₀)
    {x₀ m₀ n₀ y₀ z₀ : Tops.{u} _⦋0⦌}
    {i₀ : Edge x₀ m₀} {k₀ : Edge m₀ z₀} {g₀ : Edge x₀ y₀} {r₀ : Edge y₀ z₀}
    {j₀ : Edge x₀ n₀} {l₀ : Edge n₀ z₀} {φ₀ : Edge m₀ n₀} {d₀ d₀' : Edge x₀ z₀}
    (P₀ : Edge.CompStruct i₀ k₀ d₀) (Q₀ : Edge.CompStruct g₀ r₀ d₀)
    (D₀ : Edge.CompStruct j₀ l₀ d₀') (A₀ : Edge.CompStruct g₀ r₀ d₀')
    (T₀ : Edge.CompStruct i₀ φ₀ j₀) (R₀ : Edge.CompStruct φ₀ l₀ k₀)
    (hp₀ : P₀.simplex = (lTopSqDownComp t₀).simplex)
    (hq₀ : Q₀.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd₀ : D₀.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha₀ : A₀.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (ht₀ : T₀.simplex = SSet.yonedaEquiv E.span.transport.τ)
    (hr₀ : R₀.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1))
    (hlaw₀ : ∀ a,
      (legIso R₀).hom.app ((mapHomotopyCategory (edgeInverseImage i₀)).obj a) ≫
        (legIso P₀ ≪≫ (legIso Q₀).symm).hom.app a =
      (mapHomotopyCategory (edgeInverseImage l₀)).map ((legIso T₀).hom.app a) ≫
        (legIso D₀ ≪≫ (legIso A₀).symm).hom.app a)
    {x m y z x' n y' z' : Tops.{u} _⦋0⦌}
    {i : Edge x m} {k : Edge m z} {g : Edge x y} {r : Edge y z} {d : Edge x z}
    {j : Edge x' n} {l : Edge n z'} {g' : Edge x' y'} {r' : Edge y' z'} {d' : Edge x' z'}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g' r' d')
    (hp : P.simplex = (lTopSqDownComp t₀).simplex)
    (hq : Q.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd : D.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha : A.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (hg : g'.edge = g.edge) (hr : r'.edge = r.edge)
    (hi : i.edge = SSet.yonedaEquiv (vert 0 ≫ t₀))
    (hj : j.edge = SSet.yonedaEquiv (vert 0 ≫ E.sq.t'))
    (hk : k.edge = SSet.yonedaEquiv (horiz 1 ≫ t₀))
    (hl : l.edge = SSet.yonedaEquiv (horiz 1 ≫ E.sq.t'))
    (hm : IsLeftAdjointableSquare (legIso D ≪≫ (legIso A).symm)) :
    IsLeftAdjointableSquare (legIso P ≪≫ (legIso Q).symm) :=
  returnFaces E
    (spanPrismEquation_of_reversedPresentation E P₀ Q₀ D₀ A₀ T₀ R₀ hp₀ hq₀ hd₀ ha₀ ht₀ hr₀ hlaw₀)
    P Q D A hp hq hd ha hg hr hi hj hk hl hm

private theorem EtaleSquareSpanTransport.returnMate_of_reversedPresentation
    (E : EtaleSquareSpanTransport t₀) (ht : IsPushoutSquare t₀)
    (h : ReversedSpanPrismPresentation E) :
    IsLeftAdjointableLTopSquare t₀ :=
  E.returnMate ht h.toSpanPrismEquation

private theorem shiftSquareBridge_of_reversedPresentation
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : Δ[1] ⟶ Base.{u + 2})
    (he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))))
    (h : ReversedSpanPrismPresentation (shiftEtaleSpanTransport X e he).choose) :
    let s := reverseShift (shiftOpSquare X e)
    IsLeftAdjointableSquare (legIso (lTopSqDownComp s) ≪≫ (legIso (lTopSqAcrossComp s)).symm) ∧
      s ≫ LTop.ι = reverseShift (C := catInfinity.{u + 1})
        (square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv) :=
  shiftSquareBridge X e he h.toSpanPrismEquation

/-- Downstream shift corner-face input with `SquareBridge.SpanPrismEquation`
discharged to a single distinguished six-triangle presentation in the
`SpanPrism` orientation, retaining the exact commutativity witness
`legIso (lTopSqDownComp s) ≪≫ (legIso (lTopSqAcrossComp s)).symm`. -/
private def ShiftPrismCornerFaces (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) : Prop :=
  IsCartesianClassifiedBy q (inverseImages X) →
  ∀ e : Δ[1] ⟶ Base.{u + 2},
    ∀ he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))),
    ReversedSpanPrismPresentation (shiftEtaleSpanTransport X e he).choose ∧
    ∀ (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
      (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
      (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)),
      let P := transport q e H h
      let f := pullback.snd q (row e 1)
      let hf : IsCartesianFibration f :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let hf' : IsCartesianFibration (P ≫ f) := by
        unfold P f
        rw [transport_proj]
        exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
      let a := verticalAdjunction q e hq H h h₀ hv
      let R := rightTransport f hf
      let R' := rightTransport (P ≫ f) hf'
      let w := transportCell P f hf hf' R.choose_spec R'.choose_spec
        (a 0).2 (a 1).2
      let s := reverseShift (shiftOpSquare X e)
      CornerFaces.{u + 1, u + 2, w} (legIso (lTopSqDownComp s))
        (legIso (lTopSqAcrossComp s)) w

private theorem shiftCornerFaces_of_prismPresentation
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {Z : SSet.{u + 2}} {q : Z ⟶ Base} {hq : IsBicartesianFibration q}
    (charts : ShiftPrismCornerFaces.{u, w} X q hq) :
    ShiftCornerFaces.{u, w} X q hq := by
  intro hclass e he
  obtain ⟨hprism, faces⟩ := charts hclass e he
  exact ⟨hprism.toSpanPrismEquation, faces⟩

/-- Consumer application to `ShiftChange.EtaleShiftComparison`. -/
private theorem comparisonOfShiftPrismCornerFaces
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {Z : SSet.{u + 2}} {q : Z ⟶ Base} {hq : IsBicartesianFibration q}
    (charts : ShiftPrismCornerFaces.{u, w} X q hq) :
    EtaleShiftComparison X q hq :=
  comparisonOfShiftCornerFaces (shiftCornerFaces_of_prismPresentation charts)

/-- Consumer application to `EtaleGroupoidRealizationEtale` (`hGpd` in #2727). -/
private theorem groupoidLegOfShiftPrismCornerFaces
    (charts : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
        ShiftPrismCornerFaces.{u, w} X q hq) :
    HigherToposTheory.EtaleSmallColimitsAssembly.EtaleGroupoidRealizationEtale.{u} :=
  fun X V hX hV ↦
    groupoidLegOfShiftCornerFaces
      (fun Y hY {_} q hq ↦ shiftCornerFaces_of_prismPresentation (charts Y hY q hq))
      X V hX hV

/-- Consumer application to `ShiftMateClient.coequalizerOfShiftMate` (#2658). -/
private theorem coequalizerOfShiftPrismCornerFaces
    (charts : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
        ShiftPrismCornerFaces.{u, w} X q hq)
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  coequalizerOfShiftMate
    (fun X hX {_} q hq ↦ comparisonOfShiftPrismCornerFaces (charts X hX q hq))
    hRes hU hEt

end
end HigherToposTheory.ShiftSection
