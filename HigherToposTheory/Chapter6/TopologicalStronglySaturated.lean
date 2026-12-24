module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.ColimitTransformations
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import Mathlib.Order.Antisymmetrization

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.ZeroToposClassification
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

/-!
# Topological strongly saturated classes and small monomorphism generation

Formalization of [HTT Definition 6.2.1.4 and Proposition 6.2.1.5]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=594)
(April 9, 2017, printed pp. 576–577).

A strongly saturated class `S` of morphisms of an ∞-category `X` is *topological*
(`IsTopologicalStronglySaturated`) if it is generated as a strongly saturated class by a subclass
of monomorphisms and is stable under pullback (`IsPullbackStableArrowClass`). A localization
`L : X ⟶ Y` is *topological* (`IsTopologicalLocalization`) if its class of inverted arrows is
topological.

When `X` admits small colimits which are universal, is generated under small colimits by a small
set of objects `A`, and has small hom-sets in the homotopy category between objects of `A`, every
object `U` with small homotopy hom-sets from `A` has a small poset of subobjects `Subobject X U`,
and every topological strongly saturated class `S` is generated as a strongly saturated class by a
small subset `S₀ ⊆ S` consisting of monomorphisms
(`IsTopologicalStronglySaturated.exists_small_monomorphism_generators`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.LocalEquivalences (IsStronglySaturated)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Helper lemmas for edges and squares in `Fun(Δ¹, X)` -/

private theorem homMk_congr_edge_eq {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
    (ha : a = a') (hb : b = b') :
    (eqToIso (congrArg HomotopyCategory.mk ha)).hom ≫ homMk e' =
      homMk e ≫ (eqToIso (congrArg HomotopyCategory.mk hb)).hom := by
  subst ha; subst hb
  rw [Edge.ext h]
  simp

private theorem isMonomorphism_congr_edge' {C : SSet.{u}} [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsMonomorphism e ↔ IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

private theorem edgeOfArrowVertex_eq_arrowVertexEquiv {X : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    edgeOfArrowVertex v = arrowVertexEquiv X v :=
  rfl

private theorem arrowEndpoint_app_zero_arrowVertex_zero {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (arrowEndpoint X 0).app (op ⦋0⦌) (arrowVertex f) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
  have h := arrowVertexEdge_edge_eq (arrowVertex f)
  rw [← edgeOfArrowVertex_eq_arrowVertexEquiv, edgeOfArrowVertex_arrowVertex] at h
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← h]
  exact (arrowVertexEdge (arrowVertex f)).src_eq.symm

private theorem arrowEndpoint_app_zero_arrowVertex_one {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (arrowEndpoint X 1).app (op ⦋0⦌) (arrowVertex f) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
  have h := arrowVertexEdge_edge_eq (arrowVertex f)
  rw [← edgeOfArrowVertex_eq_arrowVertexEquiv, edgeOfArrowVertex_arrowVertex] at h
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← h]
  exact (arrowVertexEdge (arrowVertex f)).tgt_eq.symm

private theorem arrowEndpoint_app_zero_eq_one {X : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    (arrowEndpoint X 1).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edgeOfArrowVertex v) := by
  have h := arrowEndpoint_app_zero_arrowVertex_one (edgeOfArrowVertex v)
  rwa [arrowVertex_edgeOfArrowVertex] at h

private theorem arrowSquare_endpoint_src {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    X.δ 1 (SSet.yonedaEquiv (E ≫ arrowEndpoint X i)) =
      (arrowEndpoint X i).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex.δ_one_eq_const,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem arrowSquare_endpoint_tgt {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    X.δ 0 (SSet.yonedaEquiv (E ≫ arrowEndpoint X i)) =
      (arrowEndpoint X i).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem arrowSquare_vert_edge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    SSet.yonedaEquiv.symm (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry E := by
  rw [arrowVertexEdge_edge_eq, ← edgeOfArrowVertex_eq_arrowVertexEquiv, Equiv.symm_apply_apply]
  unfold edgeOfArrowVertex
  have hconst : SSet.yonedaEquiv.symm (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ E := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [hconst, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]

private theorem arrowSquare_side_edge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    E ≫ arrowEndpoint X i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry E := by
  rw [← curry_uncurry E, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
  rfl

private abbrev arrowSquareTopEdge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    Edge ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  Edge.mk (SSet.yonedaEquiv (E ≫ arrowEndpoint X 0))
    (arrowSquare_endpoint_src E 0) (arrowSquare_endpoint_tgt E 0)

private abbrev arrowSquareBotEdge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    Edge ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  Edge.mk (SSet.yonedaEquiv (E ≫ arrowEndpoint X 1))
    (arrowSquare_endpoint_src E 1) (arrowSquare_endpoint_tgt E 1)

private theorem arrowSquare_homMk_comm {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≫
        homMk (arrowSquareBotEdge E) =
      homMk (arrowSquareTopEdge E) ≫
        homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  homMk_comp_eq_of_square (arrowSquare_vert_edge E 0)
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 0)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 0])
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 1)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 1])
    (arrowSquare_vert_edge E 1)

private theorem arrowSquare_pullback_exists_hom {X : SSet.{u}} [X.Quasicategory]
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hE : IsCartesianEdge (arrowEndpoint X 1) E)
    {w : X _⦋0⦌}
    (φ : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk
        ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (ψ : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk
        ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
    (h : φ ≫ homMk (arrowSquareBotEdge E) =
      ψ ≫ homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    ∃ χ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk
          ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))),
      χ ≫ homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = φ ∧
      χ ≫ homMk (arrowSquareTopEdge E) = ψ :=
  ((isCartesianEdge_arrowTarget_iff_isPullbackSquare E).1 hE).exists_hom
    (arrowSquare_vert_edge E 0)
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 0)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 0])
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 1)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 1])
    (arrowSquare_vert_edge E 1)
    φ ψ h

/-! ### Section 1: Subobjects of an object -/

/-- A monomorphism into `U` viewed as a `(-1)`-truncated object of the overcategory `X_{/U}`. -/
abbrev SubobjectVertex (X : SSet.{u}) [X.Quasicategory] (U : X _⦋0⦌) : Type u :=
  { v : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ //
      IsTruncatedObject (-1) v }

/-- Inclusion preorder on monomorphisms into `U`: `v₁ ≤ v₂` when there is a morphism `v₁ ⟶ v₂`
in the homotopy category of `X_{/U}`. -/
instance subobjectVertexPreorder (X : SSet.{u}) [X.Quasicategory] (U : X _⦋0⦌) :
    Preorder (SubobjectVertex X U) where
  le v₁ v₂ := Nonempty (HomotopyCategory.mk v₁.1 ⟶ HomotopyCategory.mk v₂.1)
  le_refl v := ⟨𝟙 _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.some ≫ h₂.some⟩

/-- **HTT §6.2.1 (`Sub(U)`).** The partially ordered collection of equivalence classes of
monomorphisms into an object `U` of an ∞-category `X`. -/
@[expose] def Subobject (X : SSet.{u}) [X.Quasicategory] (U : X _⦋0⦌) : Type u :=
  Antisymmetrization (SubobjectVertex X U) (· ≤ ·)

instance subobjectPartialOrder (X : SSet.{u}) [X.Quasicategory] (U : X _⦋0⦌) :
    PartialOrder (Subobject X U) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (SubobjectVertex X U) (· ≤ ·)))

/-- The underlying arrow `Δ[1] ⟶ X` of a monomorphism vertex over `U`. -/
@[expose] def SubobjectVertex.arrow {X : SSet.{u}} [X.Quasicategory] {U : X _⦋0⦌}
    (v : SubobjectVertex X U) : (Δ[1] : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm (overVertexEdgeStruct U v.1).edge

/-- The underlying arrow of a `SubobjectVertex` is a monomorphism. -/
theorem SubobjectVertex.arrow_mem_monomorphismArrows {X : SSet.{u}} [X.Quasicategory]
    {U : X _⦋0⦌} (v : SubobjectVertex X U) :
    v.arrow ∈ monomorphismArrows X := by
  have hm : IsMonomorphism (overVertexEdgeStruct U v.1) := by
    unfold IsMonomorphism
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      overcategoryVertex_overVertexEdgeStruct]
    exact v.2
  exact (isMonomorphism_congr_edge' (overVertexEdgeStruct U v.1)
    (Edge.mk' (SSet.yonedaEquiv v.arrow)) (by simp [SubobjectVertex.arrow])).1 hm

/-- Target vertex of the underlying arrow of a `SubobjectVertex`. -/
theorem SubobjectVertex.arrow_target {X : SSet.{u}} [X.Quasicategory] {U : X _⦋0⦌}
    (v : SubobjectVertex X U) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ v.arrow) = U := by
  rw [SubobjectVertex.arrow, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (overVertexEdgeStruct U v.1).tgt_eq

/-- View a monomorphism arrow `f : Δ[1] ⟶ X` with target `U` as a `SubobjectVertex X U`. -/
def SubobjectVertex.ofArrow {X : SSet.{u}} [X.Quasicategory] {U : X _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hf_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = U)
    (hf_mono : f ∈ monomorphismArrows X) : SubobjectVertex X U := by
  let e : Edge (X.δ 1 (SSet.yonedaEquiv f)) U :=
    Edge.mk (SSet.yonedaEquiv f) rfl (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact hf_tgt)
  have hm : IsMonomorphism e :=
    (isMonomorphism_congr_edge' (Edge.mk' (SSet.yonedaEquiv f)) e rfl).1 hf_mono
  exact ⟨overcategoryVertex e,
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) e).1 hm⟩

theorem SubobjectVertex.arrow_ofArrow {X : SSet.{u}} [X.Quasicategory] {U : X _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hf_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = U)
    (hf_mono : f ∈ monomorphismArrows X) :
    (SubobjectVertex.ofArrow f hf_tgt hf_mono).arrow = f := by
  unfold SubobjectVertex.arrow SubobjectVertex.ofArrow
  dsimp only
  rw [overVertexEdgeStruct_overcategoryVertex]
  exact Equiv.symm_apply_apply SSet.yonedaEquiv f

/-- Two subobject vertices representing the same subobject class are isomorphic in the homotopy
category of `X_{/U}`. -/
theorem SubobjectVertex.nonempty_iso_of_toAntisymmetrization_eq {X : SSet.{u}} [X.Quasicategory]
    {U : X _⦋0⦌} {v₁ v₂ : SubobjectVertex X U}
    (h : toAntisymmetrization (· ≤ ·) v₁ = toAntisymmetrization (· ≤ ·) v₂) :
    Nonempty (HomotopyCategory.mk v₁.1 ≅ HomotopyCategory.mk v₂.1) := by
  let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hrel : AntisymmRel (· ≤ ·) v₁ v₂ :=
    (toAntisymmetrization_eq (r := (· ≤ ·)) v₁ v₂).1 h
  obtain ⟨f⟩ := hrel.1
  obtain ⟨g⟩ := hrel.2
  have h1 : Subsingleton (HomotopyCategory.mk v₁.1 ⟶ HomotopyCategory.mk v₁.1) :=
    subterminalHom_subsingleton v₁.2 v₁.1
  have h2 : Subsingleton (HomotopyCategory.mk v₂.1 ⟶ HomotopyCategory.mk v₂.1) :=
    subterminalHom_subsingleton v₂.2 v₂.1
  exact ⟨⟨f, g, h1.elim _ _, h2.elim _ _⟩⟩

private theorem arrowVertex_subobjectVertex_arrow {X : SSet.{u}} [X.Quasicategory] {U : X _⦋0⦌}
    (v : SubobjectVertex X U) :
    (overcategoryArrow (SSet.const U)).app (op ⦋0⦌) v.1 = arrowVertex v.arrow := by
  apply (arrowVertexEquiv X).injective
  rw [← edgeOfArrowVertex_eq_arrowVertexEquiv, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
    edgeOfArrowVertex_arrowVertex]
  apply SSet.yonedaEquiv.injective
  rw [SubobjectVertex.arrow, Equiv.apply_symm_apply, edgeOfArrowVertex_eq_arrowVertexEquiv,
    ← arrowVertexEdge_edge_eq]
  exact arrowVertexEdge_overcategoryArrow v.1

/-- Equivalent monomorphisms into `U` are isomorphic (hence retracts of each other) in the arrow
homotopy category, so they belong to any strongly saturated class together. -/
theorem LocalEquivalences.IsStronglySaturated.mem_iff_of_subobject_eq {X : SSet.{u}}
    [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsStronglySaturated.{u, w} S)
    {U : X _⦋0⦌} {v₁ v₂ : SubobjectVertex X U}
    (h : toAntisymmetrization (· ≤ ·) v₁ = toAntisymmetrization (· ≤ ·) v₂) :
    v₁.arrow ∈ S ↔ v₂.arrow ∈ S := by
  obtain ⟨i⟩ := SubobjectVertex.nonempty_iso_of_toAntisymmetrization_eq h
  let F := SSet.mapHomotopyCategory (overcategoryArrow (SSet.const U))
  let j := F.mapIso i
  have hj₁ : F.obj (HomotopyCategory.mk v₁.1) = HomotopyCategory.mk (arrowVertex v₁.arrow) := by
    change HomotopyCategory.mk ((overcategoryArrow (SSet.const U)).app (op ⦋0⦌) v₁.1) = _
    rw [arrowVertex_subobjectVertex_arrow]
  have hj₂ : F.obj (HomotopyCategory.mk v₂.1) = HomotopyCategory.mk (arrowVertex v₂.arrow) := by
    change HomotopyCategory.mk ((overcategoryArrow (SSet.const U)).app (op ⦋0⦌) v₂.1) = _
    rw [arrowVertex_subobjectVertex_arrow]
  let k : HomotopyCategory.mk (arrowVertex v₁.arrow) ≅
      HomotopyCategory.mk (arrowVertex v₂.arrow) :=
    (eqToIso hj₁).symm ≪≫ j ≪≫ eqToIso hj₂
  exact ⟨hS.mem_of_isEdgeRetract ⟨Retract.ofIso k.symm⟩,
    hS.mem_of_isEdgeRetract ⟨Retract.ofIso k⟩⟩

/-! ### Section 2: Topological strongly saturated classes (HTT Definition 6.2.1.4) -/

/-- **HTT Definition 6.2.1.4.** A strongly saturated class `S` of morphisms of an ∞-category `X`
is *topological* if:
1. There exists a subclass `M ⊆ S` consisting of monomorphisms which generates `S` as a strongly
   saturated class of morphisms; and
2. `S` is stable under pullback (`IsPullbackStableArrowClass S`). -/
structure IsTopologicalStronglySaturated {X : SSet.{u}} [X.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop where
  /-- The class is strongly saturated (HTT Definition 5.5.4.5). -/
  stronglySaturated : IsStronglySaturated.{u, w} S
  /-- Condition (1): generated as a strongly saturated class by a subclass of monomorphisms. -/
  exists_monomorphism_generators :
    ∃ M : Set ((Δ[1] : SSet.{u}) ⟶ X),
      M ⊆ S ∧ M ⊆ monomorphismArrows X ∧ stronglySaturatedClosure.{u, w} M = S
  /-- Condition (2): stable under pullback squares. -/
  pullbackStable : IsPullbackStableArrowClass S

/-- Generation by a subclass of monomorphisms is equivalent to being generated by all
monomorphisms in `S`. -/
theorem IsTopologicalStronglySaturated.stronglySaturatedClosure_inter_monomorphisms
    {X : SSet.{u}} [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{u, w} S) :
    stronglySaturatedClosure.{u, w} (S ∩ monomorphismArrows X) = S := by
  obtain ⟨M, hMS, hMm, hMgen⟩ := hS.exists_monomorphism_generators
  apply Set.Subset.antisymm
  · exact (stronglySaturatedClosure_subset_iff hS.stronglySaturated).2 Set.inter_subset_left
  · have hMsub : M ⊆ stronglySaturatedClosure.{u, w} (S ∩ monomorphismArrows X) :=
      fun f hf ↦ subset_stronglySaturatedClosure _ ⟨hMS hf, hMm hf⟩
    calc S = stronglySaturatedClosure.{u, w} M := hMgen.symm
      _ ⊆ stronglySaturatedClosure.{u, w} (S ∩ monomorphismArrows X) :=
        (stronglySaturatedClosure_subset_iff (isStronglySaturated_stronglySaturatedClosure _)).2
          hMsub

/-- **HTT Definition 6.2.1.4 (topological localizations).** A localization `L : X ⟶ Y` is
*topological* if the class `invertedArrows L` of morphisms inverted by `L` is a topological
strongly saturated class. -/
@[expose] def IsTopologicalLocalization {X Y : SSet.{u}} [X.Quasicategory] (L : X ⟶ Y) : Prop :=
  IsLocalizationFunctor L ∧ IsTopologicalStronglySaturated.{u, w} (invertedArrows L)

/-! ### Section 3: Colimit stability of `X₀` and small monomorphism generation -/

private theorem small_stdSimplex_zero : FunctorToTypes.Small.{w} (Δ[0] : SSet.{u}) := by
  intro d
  let : Finite ((Δ[0] : SSet.{u}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem isCartesianFibration_of_hasSmallUniversalColimits {X : SSet.{u}}
    (hUniv : HasSmallUniversalColimits.{u, w} X) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  let : FunctorToTypes.Small.{w} (Δ[0] : SSet.{u}) := small_stdSimplex_zero.{u, w}
  exact (hUniv (Δ[0] : SSet.{u})).1

/-- The canonical radial edge in `K ⋆ Δ⁰` from a base vertex `k : K₀` to the cone point. -/
private def rightConeRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem δ_one_rightConeRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K k =
      SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{u}) := by
  unfold rightConeRadialEdge
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  rw [h1, simplicialJoinInl_naturality]

private theorem δ_zero_rightConeRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K k =
      simplicialJoinInr K (Δ[0] : SSet.{u}) := by
  unfold rightConeRadialEdge
  rw [← Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  rw [h0, simplicialJoinInr_naturality, Category.id_comp]

private theorem stdSimplex_zero_vertex_eq (w : (Δ[0] : SSet.{u}) _⦋0⦌) :
    w = stdSimplex.obj₀Equiv.symm 0 := by
  apply stdSimplex.obj₀Equiv.injective
  exact Fin.eq_zero _

private theorem simplicialJoinInr_zero_eq_coneVertex (K : SSet.{u}) :
    (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      simplicialRightConeVertex K := by
  have h : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.eq_zero _
  rw [h, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rfl

/-- Helper: colimits in `Fun(Δ¹, X)` are detected on the two endpoints. -/
private theorem isColimitDiagram_arrow_of_endpoints {X K : SSet.{u}} [X.Quasicategory]
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint X 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint X 1)) :
    IsColimitDiagram q := by
  apply LocalEquivalences.colimit_of_arrowEndpoints
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The key colimit-stability step in the proof of HTT Proposition 6.2.1.5: if `S` is
pullback-stable and `S'` is strongly saturated, then the full subcategory `X₀` of objects `U`
such that every monomorphism `V → U` in `S` belongs to `S'` is stable under small colimits. -/
theorem isStableUnderSmallColimits_monomorphism_in_saturated {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S S' : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPb : IsPullbackStableArrowClass S)
    (hS' : IsStronglySaturated.{u, w} S') :
    IsStableUnderSmallColimits.{w} (C := X) (fun u ↦
      ∀ f : (Δ[1] : SSet.{u}) ⟶ X,
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = HomotopyCategory.objEquiv u →
        f ∈ monomorphismArrows X → f ∈ S → f ∈ S') := by
  let P : ObjectProperty X.HomotopyCategory := fun u ↦
    ∀ f : (Δ[1] : SSet.{u}) ⟶ X,
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = HomotopyCategory.objEquiv u →
      f ∈ monomorphismArrows X → f ∈ S → f ∈ S'
  intro K hK p c hp hc
  have hApex : P (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    intro f hf_tgt hf_mono hfS
    let f₀ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := SSet.const (arrowVertex f)
    have hf₀_tgt : f₀ ≫ arrowEndpoint X 1 = simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        arrowEndpoint_app_zero_arrowVertex_one f, hf_tgt]
      change c.app (op ⦋0⦌) (simplicialRightConeVertex K) =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
      rw [SSet.yonedaEquiv_comp]
      rfl
    have hColK : ∀ d : K ⟶ X, ∃ q, IsInfinityColimit d q := fun d ↦ by
      obtain ⟨q, hq, hcol⟩ := @hColim K hK d
      exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
        (isInfinityColimit_iff_isColimitDiagram d _).2 (by simpa using hcol)⟩
    obtain ⟨β, hβ_cart, hβ_tgt, hβ_apex, hβ_src⟩ :=
      exists_isCartesianTransformation_isColimitDiagram (hUniv K) hColK hc f₀ hf₀_tgt
    have hβ_colim : IsColimitDiagram β :=
      isColimitDiagram_arrow_of_endpoints β hβ_src (hβ_tgt.symm ▸ hc)
    have hBase : ∀ k : K _⦋0⦌,
        edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ S' := by
      intro k
      let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
        rightConeRadialEdge K k ≫ β
      have hF_lim : IsLimitDiagram (arrowCoherentSquare F) := hβ_cart (rightConeRadialEdge K k)
      have hF_tgt : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = f := by
        change arrowVertexEquiv X (SSet.yonedaEquiv
          (stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K k ≫ β)) = f
        rw [← Category.assoc, δ_zero_rightConeRadialEdge, hβ_apex, SSet.yonedaEquiv_const,
          ← edgeOfArrowVertex_eq_arrowVertexEquiv, edgeOfArrowVertex_arrowVertex]
      have hF_src : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
          edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) := by
        change arrowVertexEquiv X (SSet.yonedaEquiv
          (stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K k ≫ β)) = _
        rw [← Category.assoc, δ_one_rightConeRadialEdge, Category.assoc, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]
        rfl
      have hk_mono : edgeOfArrowVertex
          ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ monomorphismArrows X := by
        rw [← hF_src]
        exact isPullbackStableArrowClass_monomorphismArrows X F hF_lim (hF_tgt.symm ▸ hf_mono)
      have hk_S : edgeOfArrowVertex
          ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ S := by
        rw [← hF_src]
        exact hPb F hF_lim (hF_tgt.symm ▸ hfS)
      have hk_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
          edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k)) =
          (p.app (op ⦋0⦌) k).val := by
        rw [← arrowEndpoint_app_zero_eq_one]
        change ((simplicialRightConeDiagram.app K ≫ β) ≫ arrowEndpoint X 1).app (op ⦋0⦌) k = _
        rw [Category.assoc, hβ_tgt, hp]
        rfl
      have hPk : P (HomotopyCategory.mk (p.app (op ⦋0⦌) k).val) :=
        (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).property
      exact hPk _ hk_tgt hk_mono hk_S
    have hMem : edgeOfArrowVertex (β.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S' :=
      hS'.colimit hK hβ_colim hBase
    have hβ_vert : β.app (op ⦋0⦌) (simplicialRightConeVertex K) = arrowVertex f := by
      have h := congrArg SSet.yonedaEquiv hβ_apex
      rw [SSet.yonedaEquiv_const] at h
      exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) β).symm.trans h
    rwa [hβ_vert, edgeOfArrowVertex_arrowVertex] at hMem
  have hRange : Subcomplex.range c ≤ fullSubcategory X P := by
    apply range_le_fullSubcategory_of_vertices P c
    intro v
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
    · change P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
      rw [hp]
      exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).property
    · rw [stdSimplex_zero_vertex_eq w, simplicialJoinInr_zero_eq_coneVertex]
      exact hApex
  let c' : simplicialRightCone K ⟶ (fullSubcategory X P : SSet.{u}) :=
    Subcomplex.lift c hRange
  refine ⟨c', ?_, Subcomplex.lift_ι c hRange⟩
  apply (cancel_mono (fullSubcategory X P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hp]

/-- **HTT Proposition 6.2.1.5 (given small subobject posets on a small generating set).**
If `X` admits `w`-small universal colimits, is generated under `w`-small colimits by a `w`-small
set `A` of objects whose subobject posets `Subobject X U` are `w`-small (as supplied by HTT
Proposition 6.2.1.3), and `S` is a topological strongly saturated class, then `S` is generated as
a strongly saturated class by a `w`-small subset `S₀ ⊆ S` consisting of monomorphisms. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_small_subobjects
    {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {A : Set (X _⦋0⦌)} [Small.{w} A]
    (hGen : GeneratesUnderSmallColimits.{w} A)
    (hSub : ∀ U ∈ A, Small.{w} (Subobject X U))
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{u, w} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X),
      Small.{w} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u, w} S₀ = S := by
  let Sub₀ (U : A) : Set (Subobject X U.1) :=
    { c | ∃ v : SubobjectVertex X U.1,
        toAntisymmetrization (· ≤ ·) v = c ∧ v.arrow ∈ S }
  let rep (p : Σ U : A, Sub₀ U) : (Δ[1] : SSet.{u}) ⟶ X :=
    p.2.2.choose.arrow
  let S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X) := Set.range rep
  have hS₀_small : Small.{w} S₀ := by
    let : ∀ U : A, Small.{w} (Sub₀ U) := fun U ↦ by
      let := hSub U.1 U.2
      exact inferInstance
    exact small_range rep
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨p, rfl⟩
    exact p.2.2.choose_spec.2
  have hS₀_mono : S₀ ⊆ monomorphismArrows X := by
    rintro _ ⟨p, rfl⟩
    exact p.2.2.choose.arrow_mem_monomorphismArrows
  let S' := stronglySaturatedClosure.{u, w} S₀
  have hS'_sat : IsStronglySaturated.{u, w} S' := isStronglySaturated_stronglySaturatedClosure S₀
  have hS'_sub : S' ⊆ S := (stronglySaturatedClosure_subset_iff hS.stronglySaturated).2 hS₀_sub
  let P : ObjectProperty X.HomotopyCategory := fun u ↦
    ∀ f : (Δ[1] : SSet.{u}) ⟶ X,
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = HomotopyCategory.objEquiv u →
      f ∈ monomorphismArrows X → f ∈ S → f ∈ S'
  have hP_gen : ∀ U ∈ A, P (HomotopyCategory.mk U) := by
    intro U hU f hf_tgt hf_mono hfS
    let v : SubobjectVertex X U := SubobjectVertex.ofArrow f hf_tgt hf_mono
    have hv_arrow : v.arrow = f := SubobjectVertex.arrow_ofArrow f hf_tgt hf_mono
    let c : Subobject X U := toAntisymmetrization (· ≤ ·) v
    have hc : c ∈ Sub₀ ⟨U, hU⟩ := ⟨v, rfl, hv_arrow.symm ▸ hfS⟩
    let p : Σ U : A, Sub₀ U := ⟨⟨U, hU⟩, ⟨c, hc⟩⟩
    have hrep_mem : rep p ∈ S' := subset_stronglySaturatedClosure S₀ ⟨p, rfl⟩
    have hEq : toAntisymmetrization (· ≤ ·) v =
        toAntisymmetrization (· ≤ ·) p.2.2.choose := p.2.2.choose_spec.1.symm
    rw [← hv_arrow]
    exact (hS'_sat.mem_iff_of_subobject_eq hEq).2 hrep_mem
  have hP_stable : IsStableUnderSmallColimits.{w} P :=
    isStableUnderSmallColimits_monomorphism_in_saturated hColim hUniv hS.pullbackStable hS'_sat
  have hTop : fullSubcategory X P = ⊤ := hGen P hP_gen hP_stable
  have hMono_sub : S ∩ monomorphismArrows X ⊆ S' := by
    intro f ⟨hfS, hf_mono⟩
    let U : X _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)
    have hU_mem : U ∈ (fullSubcategory X P).obj (op ⦋0⦌) := hTop.symm ▸ Set.mem_univ U
    have hPU : P (HomotopyCategory.mk U) := (mem_fullSubcategory_obj_zero P U).1 hU_mem
    exact hPU f rfl hf_mono hfS
  have hS_sub : S ⊆ S' := by
    rw [← hS.stronglySaturatedClosure_inter_monomorphisms]
    exact (stronglySaturatedClosure_subset_iff hS'_sat).2 hMono_sub
  exact ⟨S₀, hS₀_small, hS₀_sub, hS₀_mono, Set.Subset.antisymm hS'_sub hS_sub⟩

/-! ### Section 4: Smallness of subobject posets under universal colimits and generation -/

private def rightMappingSpaceEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (p : (rightMappingSpace x y) _⦋0⦌) : Edge x y :=
  let a := rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y (SSet.yonedaEquiv.symm p)
  let m : (Δ[1] : SSet.{u}) ⟶ X := (simplicialJoinStdIso 0 0).inv ≫ a.val
  Edge.mk (SSet.yonedaEquiv m)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [h1, a.property.1, SSet.yonedaEquiv_const])
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [h0, a.property.2, SSet.yonedaEquiv_const])

private theorem rightMappingSpace_edge_homMk_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {p₀ p₁ : (rightMappingSpace x y) _⦋0⦌} (e : (rightMappingSpace x y).Edge p₀ p₁) :
    homMk (rightMappingSpaceEdge p₀) = homMk (rightMappingSpaceEdge p₁) := by
  let a := rightMappingSpaceHomEquiv (Δ[1] : SSet.{u}) x y (SSet.yonedaEquiv.symm e.edge)
  let σ : (Δ[2] : SSet.{u}) ⟶ X := (simplicialJoinStdIso 1 0).inv ≫ a.val
  have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const x := by
    have h : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, h, a.property.1]
  have hd_side (i : Fin 2) (p : (rightMappingSpace x y) _⦋0⦌)
      (hp : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm p) :
      stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm (rightMappingSpaceEdge p).edge := by
    have hnat' : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ i.castSucc := by
      apply stdSimplex_hom_ext
      intro v
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) Δ[0] v with ⟨k, rfl⟩ | ⟨w, rfl⟩
      · rw [stdSimplex_zero_vertex_eq k]
        change (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso.{u} 1 0).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ i.castSucc).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl,
          ← Category.assoc, simplicialJoinStdIso_inl]
        refine congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ f.app (op ⦋0⦌) _) ?_
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j; fin_cases i <;> fin_cases j <;> rfl
      · rw [stdSimplex_zero_vertex_eq w]
        change (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso.{u} 1 0).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ i.castSucc).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr,
          ← Category.assoc, simplicialJoinStdIso_inr]
        refine congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ f.app (op ⦋0⦌) _) ?_
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j; fin_cases i <;> fin_cases j <;> rfl
    have hjoin : stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hnat', Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hjoin, Category.assoc, ← rightMappingSpaceHomEquiv_naturality, hp]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm p₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.src_eq
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm p₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have hface₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (rightMappingSpaceEdge p₀).edge :=
    hd_side 1 p₀ hδ₁
  have hface₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (rightMappingSpaceEdge p₁).edge :=
    hd_side 0 p₁ hδ₀
  have hcs : SSet.Edge.CompStruct (Edge.id x) (rightMappingSpaceEdge p₁) (rightMappingSpaceEdge p₀) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd₂]
        change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.map (SimplexCategory.σ 0).op x
        have : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
          ext i; fin_cases i <;> rfl
        rw [this])
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hface₀, Equiv.apply_symm_apply])
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hface₁, Equiv.apply_symm_apply])
  have hc := SSet.HomotopyCategory.homMk_comp_homMk hcs
  rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at hc
  exact hc.symm

/-- A quasicategory with essentially `w`-small right mapping space between `x` and `y` has a
`w`-small hom-set `HomotopyCategory.mk x ⟶ HomotopyCategory.mk y`. -/
theorem small_hom_of_isEssentiallySmallSpace {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (h : IsEssentiallySmallSpace.{w} (rightMappingSpace x y)) :
    Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  obtain ⟨K, hK_small, hK_kan, f, hf⟩ := h
  let : K.KanComplex := hK_kan
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  obtain ⟨g, -, ⟨H⟩⟩ := (geometricEquivalence_iff_homotopyInverse f).1 hf
  let : Small.{w} (K _⦋0⦌) := hK_small (op ⦋0⦌)
  let Φ (k : K _⦋0⦌) : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
    homMk (rightMappingSpaceEdge (f.app (op ⦋0⦌) k))
  refine small_of_surjective (f := Φ) ?_
  intro α
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom α
  let pMap : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y :=
    (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge, by
        rw [← Category.assoc, simplicialJoinStdIso_inl]
        have h1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
            (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        rw [h1]
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact e.src_eq, by
        rw [← Category.assoc, simplicialJoinStdIso_inr]
        have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
            (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        rw [h0]
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact e.tgt_eq⟩
  let p : (rightMappingSpace x y) _⦋0⦌ := SSet.yonedaEquiv pMap
  refine ⟨g.app (op ⦋0⦌) p, ?_⟩
  let path : (Δ[1] : SSet.{u}) ⟶ rightMappingSpace x y :=
    lift (SSet.const p) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
  have hp₀ : (rightMappingSpace x y).δ 1 (SSet.yonedaEquiv path) = f.app (op ⦋0⦌) (g.app (op ⦋0⦌) p) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ path =
        (SSet.const p : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) ≫ SSet.ι₀ ≫ H.h := by
      simp only [path, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      rfl
    rw [h0, H.h₀, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hp₁ : (rightMappingSpace x y).δ 0 (SSet.yonedaEquiv path) = p := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ path =
        (SSet.const p : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) ≫ SSet.ι₁ ≫ H.h := by
      simp only [path, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      rfl
    rw [h1, H.h₁, Category.comp_id, SSet.yonedaEquiv_const]
  have heq := rightMappingSpace_edge_homMk_eq (Edge.mk (SSet.yonedaEquiv path) hp₀ hp₁)
  refine heq.trans ?_
  congr 1
  apply Edge.ext
  change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y (SSet.yonedaEquiv.symm (SSet.yonedaEquiv pMap))).val) =
    e.edge
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  dsimp only
  rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private theorem isCartesianEdge_comp_simplex {X : SSet.{u}} [X.Quasicategory]
    {F G : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hF : IsCartesianEdge (arrowEndpoint X 1) F)
    (hG : IsCartesianEdge (arrowEndpoint X 1) G)
    (hmatch : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ G) :
    ∃ H : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsCartesianEdge (arrowEndpoint X 1) H ∧
      stdSimplex.δ (1 : Fin 2) ≫ H = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ H = stdSimplex.δ (0 : Fin 2) ≫ G := by
  let A := (ihom (Δ[1] : SSet.{u})).obj X
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ _
  let eF : Edge (A.δ 1 (SSet.yonedaEquiv F)) (A.δ 0 (SSet.yonedaEquiv F)) :=
    Edge.mk' (SSet.yonedaEquiv F)
  have hmatch' : A.δ 0 (SSet.yonedaEquiv F) = A.δ 1 (SSet.yonedaEquiv G) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp, hmatch]
  let eG : Edge (A.δ 0 (SSet.yonedaEquiv F)) (A.δ 0 (SSet.yonedaEquiv G)) :=
    Edge.mk (SSet.yonedaEquiv G) hmatch'.symm rfl
  let σ := SSet.Edge.compStruct eF eG
  let s : (Δ[2] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm σ.simplex
  have hs₂ : stdSimplex.δ (2 : Fin 3) ≫ s = F := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact σ.d₂
  have hs₀ : stdSimplex.δ (0 : Fin 3) ≫ s = G := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact σ.d₀
  let H : (Δ[1] : SSet.{u}) ⟶ A := stdSimplex.δ (1 : Fin 3) ≫ s
  have hH_cart : IsCartesianEdge (arrowEndpoint X 1) H := by
    let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint X 1) s (hs₀.symm ▸ hG)).1 (hs₂.symm ▸ hF)
  have hH_src : stdSimplex.δ (1 : Fin 2) ≫ H = stdSimplex.δ (1 : Fin 2) ≫ F := by
    rw [← hs₂, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) (le_refl 1)).symm
  have hH_tgt : stdSimplex.δ (0 : Fin 2) ≫ H = stdSimplex.δ (0 : Fin 2) ≫ G := by
    rw [← hs₀, ← Category.assoc, ← Category.assoc]
    congr 1
  exact ⟨H, hH_cart, hH_src, hH_tgt⟩

/-- **HTT Proposition 6.2.1.3 under universal colimits and small colimit generation.**
If `X` admits `w`-small universal colimits, is generated under `w`-small colimits by a `w`-small
set `A`, and has `w`-small homotopy hom-sets from every `a ∈ A` into `U`, then the poset
`Subobject X U` of subobjects of `U` is `w`-small.

The map sending a subobject `[m : V ↪ U]` to the family of subsets
`a ↦ { g : a ⟶ U | g factors through m }` is an order embedding into
`∀ a : A, Set (HomotopyCategory.mk a ⟶ HomotopyCategory.mk U)`. -/
theorem small_subobject_of_generatesUnderSmallColimits {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {A : Set (X _⦋0⦌)} [Small.{w} A]
    (hGen : GeneratesUnderSmallColimits.{w} A)
    {U : X _⦋0⦌}
    (hHom : ∀ a ∈ A, Small.{w} (HomotopyCategory.mk a ⟶ HomotopyCategory.mk U)) :
    Small.{w} (Subobject X U) := by
  have hCart : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_of_hasSmallUniversalColimits hUniv
  -- Sieve signature of a subobject vertex on the generators `A`.
  let sig₀ (v : SubobjectVertex X U) (a : A) :
      Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U) :=
    { g | ∃ k : HomotopyCategory.mk a.1 ⟶
        HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v.1),
        k ≫ homMk (overVertexEdgeStruct U v.1) = g }
  -- `sig₀` is monotone with respect to the subobject preorder.
  have hsig₀_mono {v₁ v₂ : SubobjectVertex X U} (hle : v₁ ≤ v₂) :
      ∀ a : A, sig₀ v₁ a ⊆ sig₀ v₂ a := by
    obtain ⟨eHom⟩ := hle
    intro a g ⟨k, hk⟩
    let F := overHomotopyFunctor U
    let iso₁ := eqToIso (overHomotopyFunctor_obj_mk U v₁.1)
    let iso₂ := eqToIso (overHomotopyFunctor_obj_mk U v₂.1)
    let m := (iso₁.inv ≫ F.map eHom ≫ iso₂.hom).left
    have hm_w : m ≫ homMk (overVertexEdgeStruct U v₂.1) = homMk (overVertexEdgeStruct U v₁.1) :=
      Over.w (iso₁.inv ≫ F.map eHom ≫ iso₂.hom)
    exact ⟨k ≫ m, by rw [Category.assoc, hm_w, hk]⟩
  -- Core step: `sig₀ v₁ ⊆ sig₀ v₂` implies `v₁ ≤ v₂`.
  have hsig₀_reflect {v₁ v₂ : SubobjectVertex X U}
      (hsub : ∀ a : A, sig₀ v₁ a ⊆ sig₀ v₂ a) : v₁ ≤ v₂ := by
    let m₁ := v₁.arrow
    let m₂ := v₂.arrow
    let m₁Edge := overVertexEdgeStruct U v₁.1
    let m₂Edge := overVertexEdgeStruct U v₂.1
    let V₁ : X _⦋0⦌ := (simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v₁.1
    let V₂ : X _⦋0⦌ := (simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v₂.1
    have hm₁_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m₁) = V₁ := by
      dsimp only [m₁, SubobjectVertex.arrow]
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact m₁Edge.src_eq
    have hm₂_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m₂) = V₂ := by
      dsimp only [m₂, SubobjectVertex.arrow]
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact m₂Edge.src_eq
    -- Pull back `m₂` along `m₁` to obtain a Cartesian edge `F₀ : Δ[1] ⟶ Fun(Δ¹, X)`.
    have hm₂_tgt : SSet.const (arrowVertex m₂) ≫ arrowEndpoint X 1 =
        stdSimplex.δ (0 : Fin 2) ≫ m₁ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        arrowEndpoint_app_zero_arrowVertex_one m₂, v₁.arrow_target, v₂.arrow_target]
    obtain ⟨F₀, hF₀_tgt, hF₀_base, hF₀_cart⟩ := hCart.2 m₁ (SSet.const (arrowVertex m₂)) hm₂_tgt
    let p₁ : (Δ[1] : SSet.{u}) ⟶ X :=
      edgeOfArrowVertex (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hF₀_v1 : F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex m₂ := by
      have h := congrArg SSet.yonedaEquiv hF₀_tgt
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
      exact h
    have hF₀_bot_src : (arrowEndpoint X 1).app (op ⦋0⦌)
        (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = V₁ := by
      rw [← arrowSquare_endpoint_src F₀ 1, hF₀_base, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact hm₁_src
    have hF₀_bot_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
        (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = U := by
      rw [hF₀_v1, arrowEndpoint_app_zero_arrowVertex_one m₂, v₂.arrow_target]
    have hF₀_top_tgt : (arrowEndpoint X 0).app (op ⦋0⦌)
        (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = V₂ := by
      rw [hF₀_v1, arrowEndpoint_app_zero_arrowVertex_zero m₂, hm₂_src]
    have hp₁_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ p₁) = V₁ := by
      rw [← arrowEndpoint_app_zero_eq_one]
      exact hF₀_bot_src
    have hp₁_mono : p₁ ∈ monomorphismArrows X := by
      have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F₀)) = m₂ := by
        rw [hF₀_tgt, SSet.yonedaEquiv_const, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
          edgeOfArrowVertex_arrowVertex]
      have h0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₀)) = p₁ := by
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
        rfl
      rw [← h0]
      exact isPullbackStableArrowClass_monomorphismArrows X F₀
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F₀).1 hF₀_cart)
        (h1.symm ▸ v₂.arrow_mem_monomorphismArrows)
    let P_src : X _⦋0⦌ :=
      (arrowEndpoint X 0).app (op ⦋0⦌) (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    let p₁Edge : Edge P_src V₁ :=
      (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).ofEq rfl hF₀_bot_src
    -- Define the object property `Q w`: every morphism `w ⟶ V₁` lifts along `p₁Edge`.
    let Q : ObjectProperty X.HomotopyCategory := fun w ↦
      ∀ h : w ⟶ HomotopyCategory.mk V₁,
        ∃ k : w ⟶ HomotopyCategory.mk P_src, k ≫ homMk p₁Edge = h
    -- Characterization: `Q w` implies every Cartesian pullback of `p₁` over `w` is an equivalence.
    have hQ_pullback {w : X _⦋0⦌} (hQw : Q (HomotopyCategory.mk w))
        (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
        (hE_cart : IsCartesianEdge (arrowEndpoint X 1) E)
        (hE_tgt : stdSimplex.δ (0 : Fin 2) ≫ E = SSet.const (arrowVertex p₁))
        (hE_src_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = w) :
        IsIso (homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
      let qEdge := edgeOfArrowVertex (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have hEv1 : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex p₁ := by
        have h := congrArg SSet.yonedaEquiv hE_tgt
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
        exact h
      have hq_mono : IsMonomorphism (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
        have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) = p₁ := by
          rw [hE_tgt, SSet.yonedaEquiv_const, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
            edgeOfArrowVertex_arrowVertex]
        have h0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ E)) = qEdge := by
          rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
          rfl
        have hm := isPullbackStableArrowClass_monomorphismArrows X E
          ((isCartesianEdge_arrowTarget_iff_isLimitDiagram E).1 hE_cart) (h1.symm ▸ hp₁_mono)
        rw [h0] at hm
        exact (isMonomorphism_congr_edge' (Edge.mk' (SSet.yonedaEquiv qEdge)) _
          (arrowVertexEdge_edge_eq _).symm).1 hm
      have hE_top_tgt : (arrowEndpoint X 0).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = P_src := by
        rw [hEv1, arrowVertex_edgeOfArrowVertex]
      have hE_bot_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = V₁ := by
        rw [hEv1, arrowVertex_edgeOfArrowVertex]
        exact hF₀_bot_src
      let w' := (arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have hQw' : Q (HomotopyCategory.mk w') := by
        dsimp only [w']; rw [hE_src_tgt]; exact hQw
      obtain ⟨k, hk⟩ := hQw' (homMk (arrowSquareBotEdge E) ≫
        (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt)).hom)
      have hRightEq : (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt.symm)).hom ≫
          homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
          homMk p₁Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt.symm)).hom :=
        homMk_congr_edge_eq p₁Edge
          (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
          (by
            change (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge = _
            rw [hEv1, arrowVertex_edgeOfArrowVertex])
          hE_top_tgt.symm hE_bot_tgt.symm
      have hcomm : 𝟙 (HomotopyCategory.mk w') ≫ homMk (arrowSquareBotEdge E) =
          (k ≫ (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt.symm)).hom) ≫
            homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
        rw [Category.id_comp, Category.assoc, hRightEq, ← Category.assoc, hk, Category.assoc]
        simp
      obtain ⟨sec, hsec, -⟩ := arrowSquare_pullback_exists_hom E hE_cart
        (𝟙 _) (k ≫ (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt.symm)).hom) hcomm
      exact ⟨sec, hq_mono.homMk_cancel (by
        rw [Category.assoc, hsec, Category.comp_id, Category.id_comp]), hsec⟩
    -- Step 1: Every generator `a ∈ A` satisfies `Q`.
    have hQ_gen : ∀ a ∈ A, Q (HomotopyCategory.mk a) := by
      intro a ha h
      have h_in₁ : h ≫ homMk m₁Edge ∈ sig₀ v₁ ⟨a, ha⟩ := ⟨h, rfl⟩
      obtain ⟨r, hr⟩ := hsub ⟨a, ha⟩ h_in₁
      have hBotEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom ≫
          homMk (arrowSquareBotEdge F₀) =
          homMk m₁Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt.symm)).hom :=
        homMk_congr_edge_eq m₁Edge (arrowSquareBotEdge F₀)
          (by
            change m₁Edge.edge = SSet.yonedaEquiv (F₀ ≫ arrowEndpoint X 1)
            rw [hF₀_base]
            dsimp only [m₁, SubobjectVertex.arrow]
            exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
          hF₀_bot_src.symm hF₀_bot_tgt.symm
      have hRightEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt.symm)).hom ≫
          homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
          homMk m₂Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt.symm)).hom :=
        homMk_congr_edge_eq m₂Edge
          (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
          (by
            rw [hF₀_v1, arrowVertexEdge_edge_eq, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
              edgeOfArrowVertex_arrowVertex]
            dsimp only [m₂, SubobjectVertex.arrow]
            exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
          hF₀_top_tgt.symm hF₀_bot_tgt.symm
      have hcomm : (h ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom) ≫
          homMk (arrowSquareBotEdge F₀) =
          (r ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt.symm)).hom) ≫
            homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
        rw [Category.assoc, hBotEq, Category.assoc, hRightEq, ← Category.assoc, ← Category.assoc, hr]
      obtain ⟨χ, hχ, -⟩ := arrowSquare_pullback_exists_hom F₀ hF₀_cart
        (h ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom)
        (r ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt.symm)).hom) hcomm
      have hLeftEq : homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≫
          (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src)).hom = homMk p₁Edge := by
        have := homMk_congr_edge_eq
          (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          p₁Edge rfl rfl hF₀_bot_src
        simpa using this.symm
      refine ⟨χ, ?_⟩
      rw [← hLeftEq, ← Category.assoc, hχ, Category.assoc]
      simp
    -- Step 2: `Q` is stable under `w`-small colimits.
    have hQ_stable : IsStableUnderSmallColimits.{w} Q := by
      intro K hK p c hp hc
      have hApex : Q (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
        intro h
        let W : X _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
        obtain ⟨e_h, rfl⟩ : ∃ e : Edge W V₁, homMk e = h :=
          exists_edge_of_homotopyCategory_hom h
        let e_h_map : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e_h.edge
        have hp₁_tgt' : SSet.const (arrowVertex p₁) ≫ arrowEndpoint X 1 =
            stdSimplex.δ (0 : Fin 2) ≫ e_h_map := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
            arrowEndpoint_app_zero_arrowVertex_one p₁, hp₁_tgt,
            SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e_h.tgt_eq]
        obtain ⟨E, hE_tgt, hE_base, hE_cart⟩ :=
          hCart.2 e_h_map (SSet.const (arrowVertex p₁)) hp₁_tgt'
        let f₀ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
          stdSimplex.δ (1 : Fin 2) ≫ E
        have hf₀_tgt : f₀ ≫ arrowEndpoint X 1 = simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c := by
          rw [Category.assoc, hE_base]
          apply SSet.yonedaEquiv.injective
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e_h.src_eq]
          change W = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
          rw [SSet.yonedaEquiv_comp]; rfl
        have hColK : ∀ d : K ⟶ X, ∃ q, IsInfinityColimit d q := fun d ↦ by
          obtain ⟨q, hq, hcol⟩ := @hColim K hK d
          exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
            (isInfinityColimit_iff_isColimitDiagram d _).2 (by simpa using hcol)⟩
        obtain ⟨β, hβ_cart, hβ_tgt, hβ_apex, hβ_src⟩ :=
          exists_isCartesianTransformation_isColimitDiagram (hUniv K) hColK hc f₀ hf₀_tgt
        have hBaseIso : ∀ k : K _⦋0⦌, IsIso (homMk
            (arrowVertexEdge ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ β).app (op ⦋0⦌) k))) := by
          intro k
          let R : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
            rightConeRadialEdge K k ≫ β
          have hR_cart : IsCartesianEdge (arrowEndpoint X 1) R :=
            (isCartesianTransformation_iff_cartesianEdges β).1 hβ_cart (rightConeRadialEdge K k)
          have hmatch : stdSimplex.δ (0 : Fin 2) ≫ R = stdSimplex.δ (1 : Fin 2) ≫ E := by
            change stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K k ≫ β = _
            rw [← Category.assoc, δ_zero_rightConeRadialEdge]
            exact hβ_apex
          obtain ⟨H, hH_cart, hH_src, hH_tgt⟩ := isCartesianEdge_comp_simplex hR_cart hE_cart hmatch
          have hH_v0 : H.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ β).app (op ⦋0⦌) k := by
            have h1 := congrArg SSet.yonedaEquiv hH_src
            have hL : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ H) =
                H.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
              rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            rw [← hL, h1]
            change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K k ≫ β) = _
            rw [← Category.assoc, δ_one_rightConeRadialEdge, Category.assoc,
              SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          have hH_src_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
              (H.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = (p.app (op ⦋0⦌) k).val := by
            rw [hH_v0]
            change ((simplicialRightConeDiagram.app K ≫ β) ≫ arrowEndpoint X 1).app (op ⦋0⦌) k = _
            rw [Category.assoc, hβ_tgt, hp]
            rfl
          have hQk : Q (HomotopyCategory.mk (p.app (op ⦋0⦌) k).val) :=
            (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property
          have hiso := hQ_pullback hQk H hH_cart (hH_tgt.trans hE_tgt) hH_src_tgt
          rwa [hH_v0] at hiso
        have hApexIso : IsIso (homMk (arrowVertexEdge
            (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ β)))) :=
          isIso_apex_of_isColimitDiagram β hβ_src (hβ_tgt.symm ▸ hc) hBaseIso
        have hE_v0 : SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ β) =
            E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
          rw [hβ_apex]
          dsimp only [f₀]
          rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        rw [hE_v0] at hApexIso
        have hEv1 : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex p₁ := by
          have h1 := congrArg SSet.yonedaEquiv hE_tgt
          rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h1
          exact h1
        have hE_bot_src : (arrowEndpoint X 1).app (op ⦋0⦌)
            (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = W := by
          rw [← arrowSquare_endpoint_src E 1, hE_base, Equiv.apply_symm_apply, e_h.src_eq]
        have hE_bot_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
            (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = V₁ := by
          rw [hEv1, arrowVertex_edgeOfArrowVertex]
          exact hF₀_bot_src
        have hE_top_tgt : (arrowEndpoint X 0).app (op ⦋0⦌)
            (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = P_src := by
          rw [hEv1, arrowVertex_edgeOfArrowVertex]
        have hRightEq : (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt)).hom ≫ homMk p₁Edge =
            homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ≫
              (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt)).hom :=
          homMk_congr_edge_eq
            (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
            p₁Edge
            (by
              change _ = (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge
              rw [hEv1, arrowVertex_edgeOfArrowVertex])
            hE_top_tgt hE_bot_tgt
        have hBotEq : (eqToIso (congrArg HomotopyCategory.mk hE_bot_src.symm)).hom ≫
            homMk (arrowSquareBotEdge E) ≫
              (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt)).hom = homMk e_h := by
          have := homMk_congr_edge_eq e_h (arrowSquareBotEdge E)
            (by
              change e_h.edge = SSet.yonedaEquiv (E ≫ arrowEndpoint X 1)
              rw [hE_base, Equiv.apply_symm_apply])
            hE_bot_src.symm hE_bot_tgt.symm
          rw [← Category.assoc, this, Category.assoc]
          simp
        refine ⟨(eqToIso (congrArg HomotopyCategory.mk hE_bot_src.symm)).hom ≫
            inv (homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) ≫
              homMk (arrowSquareTopEdge E) ≫
                (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt)).hom, ?_⟩
        rw [Category.assoc, Category.assoc, Category.assoc, hRightEq,
          ← Category.assoc (homMk (arrowSquareTopEdge E)), ← arrowSquare_homMk_comm E,
          Category.assoc, IsIso.inv_hom_id_assoc, hBotEq]
      have hRange : Subcomplex.range c ≤ fullSubcategory X Q := by
        apply range_le_fullSubcategory_of_vertices Q c
        intro v
        rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
        · change Q (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
          rw [hp]
          exact (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property
        · rw [stdSimplex_zero_vertex_eq w, simplicialJoinInr_zero_eq_coneVertex]
          exact hApex
      let c' : simplicialRightCone K ⟶ (fullSubcategory X Q : SSet.{u}) :=
        Subcomplex.lift c hRange
      refine ⟨c', ?_, Subcomplex.lift_ι c hRange⟩
      apply (cancel_mono (fullSubcategory X Q).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, hp]
    -- Step 3: Since `A` generates `X` under small colimits, `Q = ⊤`, so `Q V₁` holds.
    have hQ_top : fullSubcategory X Q = ⊤ := hGen Q hQ_gen hQ_stable
    have hQV₁ : Q (HomotopyCategory.mk V₁) :=
      (mem_fullSubcategory_obj_zero Q V₁).1 (hQ_top.symm ▸ Set.mem_univ V₁)
    obtain ⟨sec, hsec⟩ := hQV₁ (𝟙 (HomotopyCategory.mk V₁))
    -- Compose `sec : V₁ ⟶ P_src` with the top projection `P_src ⟶ V₂` of `F₀`.
    have hRightEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt)).hom ≫ homMk m₂Edge =
        homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ≫
          (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom :=
      homMk_congr_edge_eq
        (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        m₂Edge
        (by
          rw [hF₀_v1, arrowVertexEdge_edge_eq, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
            edgeOfArrowVertex_arrowVertex]
          dsimp only [m₂, SubobjectVertex.arrow]
          exact Equiv.apply_symm_apply SSet.yonedaEquiv _)
        hF₀_top_tgt hF₀_bot_tgt
    have hLeftEq : homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
        homMk p₁Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom := by
      have := homMk_congr_edge_eq p₁Edge
        (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) rfl rfl hF₀_bot_src.symm
      simpa using this
    have hBotEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom ≫
        homMk (arrowSquareBotEdge F₀) ≫
          (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom = homMk m₁Edge := by
      have := homMk_congr_edge_eq m₁Edge (arrowSquareBotEdge F₀)
        (by
          change m₁Edge.edge = SSet.yonedaEquiv (F₀ ≫ arrowEndpoint X 1)
          rw [hF₀_base]
          dsimp only [m₁, SubobjectVertex.arrow]
          exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
        hF₀_bot_src.symm hF₀_bot_tgt.symm
      rw [← Category.assoc, this, Category.assoc]
      simp
    let f₁₂ : HomotopyCategory.mk V₁ ⟶ HomotopyCategory.mk V₂ :=
      sec ≫ homMk (arrowSquareTopEdge F₀) ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt)).hom
    have hf₁₂ : f₁₂ ≫ homMk m₂Edge = homMk m₁Edge := by
      dsimp only [f₁₂]
      rw [Category.assoc, Category.assoc, hRightEq,
        ← Category.assoc (homMk (arrowSquareTopEdge F₀)), ← arrowSquare_homMk_comm F₀,
        hLeftEq, Category.assoc, Category.assoc, ← Category.assoc sec, hsec, Category.id_comp, hBotEq]
    obtain ⟨e_f, he_f⟩ := exists_edge_of_homotopyCategory_hom f₁₂
    obtain ⟨e_slice, -⟩ := exists_edge_overcategoryVertex (he_f.symm ▸ hf₁₂)
    rw [overcategoryVertex_overVertexEdgeStruct, overcategoryVertex_overVertexEdgeStruct] at e_slice
    exact ⟨homMk e_slice⟩
  -- Descend `sig₀` to an injection `Subobject X U → ∀ a : A, Set (mk a.1 ⟶ mk U)`.
  let sig : Subobject X U → ∀ a : A, Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U) :=
    Quotient.lift sig₀ (fun v₁ v₂ hrel ↦ by
      funext a
      exact Set.Subset.antisymm (hsig₀_mono hrel.1 a) (hsig₀_mono hrel.2 a))
  have hsig_inj : Function.Injective sig := by
    intro c₁ c₂ heq
    induction c₁ using Quotient.inductionOn with | h v₁ =>
    induction c₂ using Quotient.inductionOn with | h v₂ =>
    apply Quotient.sound
    have h12 : ∀ a : A, sig₀ v₁ a ⊆ sig₀ v₂ a := fun a ↦ (congrFun heq a).subset
    have h21 : ∀ a : A, sig₀ v₂ a ⊆ sig₀ v₁ a := fun a ↦ (congrFun heq a).symm.subset
    exact ⟨hsig₀_reflect h12, hsig₀_reflect h21⟩
  let : ∀ a : A, Small.{w} (Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U)) := fun a ↦ by
    let := hHom a.1 a.2
    exact small_of_injective
      (f := fun s : Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U) ↦
        (equivShrink.{w} (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U)) '' s)
      (Set.image_injective.2 (equivShrink _).injective)
  exact small_of_injective hsig_inj

/-- **HTT Proposition 6.2.1.5 (general form).**
Let `X` be a quasicategory admitting `w`-small colimits which are universal, generated under
`w`-small colimits by a `w`-small set `A`, with `w`-small homotopy hom-sets between objects of `A`.
Then every topological strongly saturated class `S` of morphisms of `X` is generated as a strongly
saturated class by a `w`-small subset `S₀ ⊆ S` consisting of monomorphisms. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators
    {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {A : Set (X _⦋0⦌)} [Small.{w} A]
    (hGen : GeneratesUnderSmallColimits.{w} A)
    (hHom : ∀ a ∈ A, ∀ b ∈ A, Small.{w} (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b))
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{u, w} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X),
      Small.{w} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u, w} S₀ = S :=
  hS.exists_small_monomorphism_generators_of_small_subobjects hColim hUniv hGen
    (fun U hU ↦ small_subobject_of_generatesUnderSmallColimits hColim hUniv hGen
      (fun a ha ↦ hHom a ha U hU))

/-- Locally `w`-small variant of HTT Proposition 6.2.1.5 using `IsEssentiallySmallSpace`. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_locallySmall
    {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {A : Set (X _⦋0⦌)} [Small.{w} A]
    (hGen : GeneratesUnderSmallColimits.{w} A)
    (hLocSmall : ∀ x y : X _⦋0⦌, IsEssentiallySmallSpace.{w} (rightMappingSpace x y))
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{u, w} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X),
      Small.{w} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u, w} S₀ = S :=
  hS.exists_small_monomorphism_generators hColim hUniv hGen
    (fun a _ b _ ↦ small_hom_of_isEssentiallySmallSpace (hLocSmall a b))

/-- The image of the small quasicategory in a `κ`-accessible presentation
(`IsKappaAccessibleQuasicategory`, HTT Proposition 5.4.2.2(3)) is a `w`-small set of objects which
generates under `w`-small colimits and has `w`-small homotopy hom-sets. -/
theorem exists_small_generators_of_accessible {X : SSet.{u}} [X.Quasicategory]
    {κ : Cardinal.{w}} (h : IsKappaAccessibleQuasicategory.{u, w, w} X κ) :
    ∃ A : Set (X _⦋0⦌), Small.{w} A ∧ GeneratesUnderSmallColimits.{w} A ∧
      ∀ a ∈ A, ∀ b ∈ A, Small.{w} (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) := by
  obtain ⟨-, B, hB, hBs, f, hf, -, hgen⟩ := h
  have hs0 : Small.{w} (B _⦋0⦌) := hBs _
  refine ⟨Set.range (f.app (op ⦋0⦌)), small_range _, ?_, ?_⟩
  · intro P hPA hP
    have hall : ∀ x : X _⦋0⦌, P (HomotopyCategory.mk x) := by
      intro x
      obtain ⟨K, hK, -, d, c, hc, hcol, ⟨i⟩⟩ := hgen x
      have hR : Subcomplex.range (d ≫ f) ≤ fullSubcategory X P := by
        apply range_le_fullSubcategory_of_vertices P _
        intro k
        exact hPA _ ⟨d.app (op ⦋0⦌) k, rfl⟩
      exact hP.mem_of_iso i (hP.mem_apex (Subcomplex.lift _ hR) c
        (by rw [hc, Subcomplex.lift_ι]) hcol)
    apply top_le_iff.mp
    intro d s _
    exact (mem_fullSubcategory_obj P s).2 fun a ↦ hall (X.map a.op s)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨ff⟩ := hf.ordinary
    have hs1 : Small.{w} (B _⦋1⦌) := hBs _
    have hB1 : Small.{w} (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) := by
      have : Small.{w} (Edge a b) :=
        small_of_injective (f := fun e : Edge a b ↦ e.edge) (fun _ _ h ↦ Edge.ext h)
      refine small_of_surjective (f := fun e : Edge a b ↦ HomotopyCategory.homMk e) ?_
      intro φ
      obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom φ
      exact ⟨e, he⟩
    exact small_of_surjective (f := (SSet.mapHomotopyCategory f).map (X := HomotopyCategory.mk a)
      (Y := HomotopyCategory.mk b)) ff.full.map_surjective

/-- **HTT Proposition 6.2.1.5 (accessible form).**
Let `X` be a quasicategory admitting `w`-small colimits which are universal and which is
`κ`-accessible (`IsKappaAccessibleQuasicategory`, the form of HTT Proposition 5.4.2.2(3)). Then
every topological strongly saturated class `S` of morphisms of `X` is generated as a strongly
saturated class by a `w`-small subset `S₀ ⊆ S` consisting of monomorphisms. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_accessible
    {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    {κ : Cardinal.{w}} (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsTopologicalStronglySaturated.{u, w} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X),
      Small.{w} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u, w} S₀ = S := by
  obtain ⟨A, _, hGen, hHom⟩ := exists_small_generators_of_accessible hAcc
  exact hS.exists_small_monomorphism_generators hColim hUniv hGen hHom

/-- **HTT Proposition 6.2.1.5 (as printed).**
Let `X` be a presentable quasicategory (`IsPresentableQuasicategory`, HTT Definition 5.5.0.1) in
which `w`-small colimits are universal. Then every topological strongly saturated class `S` of
morphisms of `X` is generated as a strongly saturated class by a `w`-small subset `S₀ ⊆ S`
consisting of monomorphisms. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_presentable
    {X : SSet.{u}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsTopologicalStronglySaturated.{u, w} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X),
      Small.{w} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u, w} S₀ = S := by
  obtain ⟨⟨-, κ, hAcc⟩, hColim⟩ := hX
  exact hS.exists_small_monomorphism_generators_of_accessible hColim hAcc hUniv

/-! ### Section 5: Reflective localizations of presheaves and ∞-topoi -/

/-- Any reflective localization of presheaves on a small simplicial set admits all small colimits. -/
theorem admitsSmallColimits_of_localization_printedPresheaves {C : SSet.{u}} {X : SSet.{u + 1}}
    {L : printedPresheaves C ⟶ X} {R : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X := by
  intro K _ q
  have hLoc : IsLocalizationFunctor L := ⟨R, hAdj, hR⟩
  exact hLoc.hasColimitsOfShape (fun p ↦ exists_colimitDiagram_functorSpaces p) q

/-- Any reflective localization of presheaves on a small simplicial set is generated under small
colimits by the images of the representable presheaves. -/
theorem generatesUnderSmallColimits_of_localization_printedPresheaves {C : SSet.{u}}
    {X : SSet.{u + 1}} [X.Quasicategory]
    {L : printedPresheaves C ⟶ X} {R : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R) :
    GeneratesUnderSmallColimits.{u}
      (Set.range (fun c : C _⦋0⦌ ↦ L.app (op ⦋0⦌) (printedYonedaVertex c))) := by
  intro P hPA hP
  let Q : ObjectProperty (printedPresheaves C).HomotopyCategory :=
    fun y ↦ P ((SSet.mapHomotopyCategory L).obj y)
  have hQ_gen : ∀ y ∈ Set.range ((printedYonedaEmbedding C).app (op ⦋0⦌)),
      Q (HomotopyCategory.mk y) := by
    rintro _ ⟨c, rfl⟩
    exact hPA _ ⟨c.down, rfl⟩
  have hQ_stable : IsStableUnderSmallColimits.{u} Q := by
    intro K _ p c hp hc
    have hRangeP : Subcomplex.range (p ≫ (fullSubcategory (printedPresheaves C) Q).ι ≫ L) ≤
        fullSubcategory X P := by
      apply range_le_fullSubcategory_of_vertices P _
      intro k
      exact (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property
    let p' : K ⟶ (fullSubcategory X P : SSet.{u + 1}) := Subcomplex.lift _ hRangeP
    have hp' : simplicialRightConeDiagram.app K ≫ (c ≫ L) = p' ≫ (fullSubcategory X P).ι := by
      rw [← Category.assoc, hp, Category.assoc, Subcomplex.lift_ι]
    have hApexP : P (HomotopyCategory.mk ((c ≫ L).app (op ⦋0⦌) (simplicialRightConeVertex K))) :=
      hP.mem_apex p' (c ≫ L) hp' (hAdj.isColimitDiagram_comp c hc)
    have hRangeQ : Subcomplex.range c ≤ fullSubcategory (printedPresheaves C) Q := by
      apply range_le_fullSubcategory_of_vertices Q c
      intro v
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
      · change Q (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
        rw [hp]
        exact (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property
      · rw [stdSimplex_zero_vertex_eq w, simplicialJoinInr_zero_eq_coneVertex]
        exact hApexP
    let c' : simplicialRightCone K ⟶ (fullSubcategory (printedPresheaves C) Q : SSet.{u + 1}) :=
      Subcomplex.lift c hRangeQ
    refine ⟨c', ?_, Subcomplex.lift_ι c hRangeQ⟩
    apply (cancel_mono (fullSubcategory (printedPresheaves C) Q).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hp]
  have hQ_top : fullSubcategory (printedPresheaves C) Q = ⊤ :=
    printedYonedaEmbedding_generatesUnderSmallColimits C Q hQ_gen hQ_stable
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  have hP_all : ∀ x : X _⦋0⦌, P (HomotopyCategory.mk x) := by
    intro x
    have hRx : Q (HomotopyCategory.mk (R.app (op ⦋0⦌) x)) :=
      (mem_fullSubcategory_obj_zero Q _).1 (hQ_top.symm ▸ Set.mem_univ _)
    let i : HomotopyCategory.mk (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) x)) ≅ HomotopyCategory.mk x :=
      @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk x))
        (show IsIso (adj.counit.app (HomotopyCategory.mk x)) from inferInstance)
    exact hP.mem_of_iso i hRx
  apply top_le_iff.mp
  intro d s _
  exact (mem_fullSubcategory_obj P s).2 fun a ↦ hP_all (X.map a.op s)

/-- Any reflective localization of presheaves on a small simplicial set has `u`-small homotopy
hom-sets. -/
theorem small_hom_of_localization_printedPresheaves {C : SSet.{u}} {X : SSet.{u + 1}}
    [X.Quasicategory] {R : X ⟶ printedPresheaves C} (hR : SimplicialMap.IsFullyFaithful R)
    (x y : X _⦋0⦌) :
    Small.{u} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  obtain ⟨ff⟩ := hR.ordinary
  have hS : Small.{u} ((SSet.mapHomotopyCategory R).obj (HomotopyCategory.mk x) ⟶
      (SSet.mapHomotopyCategory R).obj (HomotopyCategory.mk y)) :=
    small_hom_of_isEssentiallySmallSpace (locallySmall_printedPresheaves C _ _)
  let := hS
  exact small_of_injective (f := (SSet.mapHomotopyCategory R).map)
    (fun _ _ h ↦ ff.faithful.map_injective h)

/-- **HTT Proposition 6.2.1.5 (for reflective localizations of presheaves, i.e., presentable
∞-categories by HTT Theorem 5.5.1.1(2)).**
If `X` is a reflective localization of `printedPresheaves C` (for a small simplicial set `C`) in
which small colimits are universal, then every topological strongly saturated class `S` of
morphisms of `X` is generated as a strongly saturated class by a small subset `S₀ ⊆ S` consisting
of monomorphisms. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_localization_printedPresheaves
    {C : SSet.{u}} {X : SSet.{u + 1}} [X.Quasicategory]
    {L : printedPresheaves C ⟶ X} {R : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{u + 1, u} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X),
      Small.{u} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u + 1, u} S₀ = S := by
  let A : Set (X _⦋0⦌) := Set.range (fun c : C _⦋0⦌ ↦ L.app (op ⦋0⦌) (printedYonedaVertex c))
  let : Small.{u} A := small_range _
  exact hS.exists_small_monomorphism_generators
    (admitsSmallColimits_of_localization_printedPresheaves hAdj hR)
    hUniv
    (generatesUnderSmallColimits_of_localization_printedPresheaves hAdj hR)
    (fun a _ b _ ↦ small_hom_of_localization_printedPresheaves hR a b)

/-- **HTT Proposition 6.2.1.5 (for every ∞-topos).**
In any ∞-topos `X`, every topological strongly saturated class `S` of morphisms is generated as a
strongly saturated class by a small subset `S₀ ⊆ S` consisting of monomorphisms. -/
theorem IsInfinityTopos.exists_small_monomorphism_generators {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    [X.Quasicategory]
    (hS : IsTopologicalStronglySaturated.{u + 1, u} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X),
      Small.{u} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u + 1, u} S₀ = S := by
  have hUniv := hX.hasSmallUniversalColimits
  obtain ⟨C, _, L, R, hAdj, hR, -, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  have hAdj' : IsQuasicategoryLeftAdjoint (e.inv ≫ L) (R ≫ e.hom) :=
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp)
  have hR' : SimplicialMap.IsFullyFaithful (R ≫ e.hom) :=
    hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  exact hS.exists_small_monomorphism_generators_of_localization_printedPresheaves hAdj' hR' hUniv

/-- In particular, every topological strongly saturated class in an ∞-topos is of small
generation (`IsSmallGeneratedStronglySaturated`). -/
theorem IsInfinityTopos.isSmallGeneratedStronglySaturated {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    [X.Quasicategory]
    (hS : IsTopologicalStronglySaturated.{u + 1, u} S) :
    IsSmallGeneratedStronglySaturated.{u + 1, u} S := by
  obtain ⟨S₀, hSmall, hSub, -, hGen⟩ := hX.exists_small_monomorphism_generators hS
  exact ⟨S₀, hSmall, hSub, hGen⟩

/-- Every topological localization of an ∞-topos has its inverted arrows generated as a strongly
saturated class by a small set of monomorphisms. -/
theorem IsInfinityTopos.exists_small_monomorphism_generators_of_topologicalLocalization
    {X Y : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ Y} (hL : IsTopologicalLocalization.{u + 1, u} L) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X),
      Small.{u} S₀ ∧ S₀ ⊆ invertedArrows L ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{u + 1, u} S₀ = invertedArrows L :=
  hX.exists_small_monomorphism_generators hL.2

end

end HigherToposTheory
