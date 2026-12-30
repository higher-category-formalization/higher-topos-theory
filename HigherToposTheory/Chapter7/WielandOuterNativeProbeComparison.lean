module

public import HigherToposTheory.Chapter7.WielandOuterSieveCounitLimit
public import HigherToposTheory.Chapter7.WielandOriginalSpaceSheafEquivalence

import all HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import all HigherToposTheory.Chapter4.CategoricalIntervals
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter6.ConnectiveProductMorphisms
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter4.JoinMappingBridgeStructure
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter6.SheafPlusIdentityCounit
import all HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-! # The native right-extension counit on the original total probes -/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization (includeProbe liftedConeMap)
open SieveComponents (orbitRightExtension orbitRightExtension_pointwise orbitRestriction
  orbitRightExtensionCounit isIso_orbitRightExtensionCounit)
open SliceClassification (homEdge homotopyPrecomp)

noncomputable section

variable {p : ℕ} [Fact p.Prime]

set_option quotPrecheck false
local notation "orbitIndex[" p "]" =>
  (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op

/-- The original orbit diagram of the presheaf. -/
abbrev nativeOrbitDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    orbitIndex[p] ⟶ spaces.{0} :=
  presheaves.vertexEquiv _ F

/-- The original orbit diagram of the native finite-action extension,
restricted along the literal orbit inclusion. -/
abbrev nativeOrbitRoundTripDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    orbitIndex[p] ⟶ spaces.{0} :=
  nativeOrbitDiagram ((orbitRightExtension p ≫ orbitRestriction p).app (op ⦋0⦌) F)

set_option backward.isDefEq.respectTransparency false in
theorem nativeOrbitRoundTripDiagram_eq
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    nativeOrbitRoundTripDiagram F =
      (SSet.uliftFunctor.{1,0}).map (opFunctor.map (CategoryTheory.nerveMap (orbitInclusion p))) ≫
        presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F) :=
  CoveringSievePlus.restrict_vertex (CategoryTheory.nerveMap (orbitInclusion p)) _

set_option backward.isDefEq.respectTransparency false in
/-- On an original orbit sheaf the comparison uses the actual chosen
finite-action sheaf extension and subsequent restriction. -/
theorem nativeOrbitRoundTripDiagram_of_sheaf (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) :
    nativeOrbitRoundTripDiagram F.val = nativeOrbitDiagram
      (((SieveComponents.chosenOrbitSheafRightExtension p ≫ SieveComponents.finiteSheafOrbitRestriction p).app
        (op ⦋0⦌) F).val) := by
  have h :
      (SieveComponents.chosenOrbitSheafRightExtension p ≫ SieveComponents.finiteSheafOrbitRestriction p) ≫
          (wielandInfinitySheaves p).ι =
        (wielandInfinitySheaves p).ι ≫ (orbitRightExtension p ≫ orbitRestriction p) := by
    rw [Category.assoc, SieveComponents.finiteSheafOrbitRestriction_ι,
      SieveComponents.chosenOrbitSheafRightExtension_ι_assoc]
  let evaluate (f : (wielandInfinitySheaves p : SSet) ⟶ presheaves (nerve (WielandObj p))) :=
    nativeOrbitDiagram (f.app (op ⦋0⦌) F)
  exact (congrArg evaluate h).symm

private theorem orbitDiagram_vertex (v : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0} (nativeOrbitDiagram v) = v := by
  change functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0}
    (functorSimplicialSetVertexEquiv (orbitIndex[p]) spaces.{0} v) = v
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact Equiv.symm_apply_apply _ _

private abbrev nativeCounit (p : ℕ) [Fact p.Prime] :=
  orbitRightExtensionCounit (SieveComponents.orbitRightExtension_adjunction p)

private def nativeCounitFunctionEdge (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    Edge (functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0} (nativeOrbitRoundTripDiagram F))
      (functionSpaceVertexEquiv (orbitIndex[p]) spaces.{0} (nativeOrbitDiagram F)) :=
  (homEdge (nativeCounit p) F).ofEq (orbitDiagram_vertex _).symm (orbitDiagram_vertex _).symm

set_option maxHeartbeats 700000 in
/-- The native right-extension counit at the supplied presheaf, viewed on
the original orbit index. -/
@[no_expose] def nativeOrbitCounitHomotopy
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    SSet.Homotopy (nativeOrbitRoundTripDiagram F) (nativeOrbitDiagram F) :=
  PlusDiagonalAux.edgeHomotopy (nativeCounitFunctionEdge F)

/-- Evaluating the native diagram homotopy recovers the original presheaf
counit's cylinder at the given orbit presheaf. -/
theorem nativeOrbitCounitHomotopy_cylinder
    (hAdj : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p))
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    (nativeOrbitCounitHomotopy F).h =
      uncurry (SSet.yonedaEquiv.symm (homEdge (orbitRightExtensionCounit hAdj) F).edge) := by
  rw [show hAdj = SieveComponents.orbitRightExtension_adjunction p from Subsingleton.elim _ _]
  exact Eq.symm rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual counit of the original space-sheaf comparison, evaluated at
a sheaf and viewed on its orbit diagram, is the native counit used by the
outer right Kan mate. This reads back the whole cylinder on the orbit index. -/
theorem nativeOrbitCounitHomotopy_sheaf_cylinder
    (hAdj : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p))
    (F : (wielandInfinitySheaves p : SSet) _⦋0⦌)
    (η : SSet.Homotopy (SieveComponents.chosenOrbitSheafRightExtension p ≫
      SieveComponents.finiteSheafOrbitRestriction p) (𝟙 (wielandInfinitySheaves p : SSet)))
    (hη : η.h ≫ (wielandInfinitySheaves p).ι =
      ((wielandInfinitySheaves p).ι ▷ (Δ[1] : SSet.{1})) ≫
        (orbitRightExtensionCounit hAdj).h) :
    (nativeOrbitCounitHomotopy F.val).h =
      uncurry (SSet.yonedaEquiv.symm ((homEdge η F).map (wielandInfinitySheaves p).ι).edge) := by
  rw [nativeOrbitCounitHomotopy_cylinder hAdj]
  congr 1
  let i := (wielandInfinitySheaves p).ι
  let ε := orbitRightExtensionCounit hAdj
  calc
    _ = SSet.yonedaEquiv.symm (homEdge (homotopyPrecomp i ε) F).edge := by
      rw [SliceClassification.homEdge_homotopyPrecomp]
      rfl
    _ = SSet.yonedaEquiv.symm (homEdge (SliceClassification.homotopyPostcomp i η) F).edge := by
      rw [SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda]
      exact congrArg (CartesianMonoidalCategory.lift (SSet.const F) (𝟙 (Δ[1] : SSet.{1})) ≫ ·) hη.symm
    _ = _ := by
      rw [SliceClassification.homEdge_homotopyPostcomp]
      rfl

set_option backward.isDefEq.respectTransparency false in
theorem isIso_nativeOrbitCounitHomotopy_component
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) (a : (orbitIndex[p]) _⦋0⦌) :
    IsIso (homMk (homEdge (nativeOrbitCounitHomotopy F) a)) := by
  let e := nativeCounitFunctionEdge F
  have he : IsIso (homMk e) := isIso_homMk_of_edge_eq _ _
    (show (homEdge (nativeCounit p) F).edge = e.edge from rfl)
    (isIso_orbitRightExtensionCounit (SieveComponents.orbitRightExtension_adjunction p)
      (orbitRightExtension_pointwise p) F)
  have h := CoveringSievePlus.evalFunctionEdge_isIso a e he
  rw [PlusDiagonalAux.evalFunctionEdge_eq] at h
  exact h

variable {X : FiniteSite p} (R : Sieve X)

local notation "probes[" r "]" =>
  (SSet.uliftFunctor.{1,0}).map (opFunctor.map (CategoryTheory.nerveMap (SieveFactorization.totalProj (orbitInclusion p) r)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The two original counits give a comparison on the total probes. Its
composite with the native counit reads back the outer counit at each probe. -/
theorem exists_orbitOuterNativeProbeComparison
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0}}
    (ε : SSet.Homotopy (E ≫ (MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0}) (𝟙 _)) :
    ∃ h : SSet.Homotopy
        (orbitOuterIndexMap R ≫ orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E)
        (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)),
      ∀ a, homMk (homEdge h a) ≫ homMk (homEdge (homotopyPrecomp probes[R]
        (nativeOrbitCounitHomotopy F)) a) =
          homMk (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) ε) a) := by
  let n := homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)
  let o := orbitOuterCounitHomotopy R (nativeOrbitDiagram F) ε
  have hn a : IsIso (homMk (homEdge n a)) := by
    rw [show homEdge n a = homEdge (nativeOrbitCounitHomotopy F)
      (probes[R].app (op ⦋0⦌) a) from SliceClassification.homEdge_homotopyPrecomp _ _ _]
    exact isIso_nativeOrbitCounitHomotopy_component _ _
  obtain ⟨invN, hInv⟩ := SliceClassification.exists_homotopy_inverse n hn
  obtain ⟨h, hcomp⟩ := SliceClassification.exists_homotopy_comp o invN
  refine ⟨h, fun a ↦ ?_⟩
  have := hn a
  have hInv' : homMk (homEdge invN a) ≫ homMk (homEdge n a) = 𝟙 _ := by
    apply (cancel_epi (homMk (homEdge n a))).1
    rw [← Category.assoc, hInv a, Category.id_comp, Category.comp_id]
  rw [← hcomp a, Category.assoc, hInv', Category.comp_id]

local notation "U₁" => SSet.uliftFunctor.{1,0}
local notation "I" => orbitInclusion p
local notation "D" => spaces.{0}
local notation "A[" r "]" => (U₁).obj (nerve (SieveFactorization.Total I r)).op
local notation "B[" r "]" => (U₁).obj (nerve (r).arrows.category).op
local notation "N[" f "]" => CategoryTheory.nerveMap f
local notation "liftOp[" f "]" => (U₁).map (opFunctor.map N[f])

private abbrev outerDomain (R : Sieve X) := SieveFactorization.outerProjection I R ⋙ R.arrows.diagram

/-- Evaluate the native finite-action extension on the domains of the
original outer sieve arrows. -/
abbrev nativeOuterDomainDiagram (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    B[R] ⟶ D :=
  liftOp[R.arrows.diagram] ≫
    presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)

/-- The native diagram sends the opposite of an outer triangle to the
restriction along its actual domain arrow. -/
theorem nativeOuterDomainDiagram_edge
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {s t : R.arrows.category} (f : s ⟶ t) :
    ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk f))).map (nativeOuterDomainDiagram R F)).edge =
      ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk (R.arrows.diagram.map f)))).map
        (presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F))).edge := by
  let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
  change d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm
    ((nerve.edgeMk f).map N[R.arrows.diagram]).edge)) =
    d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm (nerve.edgeMk (R.arrows.diagram.map f)).edge))
  have h : ((nerve.edgeMk f).map N[R.arrows.diagram]).edge =
      (nerve.edgeMk (R.arrows.diagram.map f)).edge := by
    congr 1
    apply nerve.homEquiv.injective
    exact (nerve.homEquiv_edgeMk_map_nerveMap f R.arrows.diagram).trans (nerve.homEquiv_edgeMk _).symm
  exact congrArg (fun k : (nerve (FiniteSite p)) _⦋1⦌ ↦
    d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm k))) h

private def factorizationLeg : SieveFactorization.totalProj I R ⋙ I ⟶ outerDomain R where
  app a := a.fiber.hom
  naturality _ _ m := CostructuredArrow.w m.fiber

set_option backward.isDefEq.respectTransparency false in
private theorem liftOp_comp {C J K : Type} [SmallCategory C] [SmallCategory J] [SmallCategory K]
    (f : C ⥤ J) (g : J ⥤ K) :
    liftOp[f ⋙ g] = liftOp[f] ≫ liftOp[g] := by
  rw [show N[f ⋙ g] = N[f] ≫ N[g] from rfl, Functor.map_comp, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The native restriction to the inner probe follows the actual
factorization arrow at every object of the total category. -/
@[no_expose] def nativeFactorizationRestriction (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    SSet.Homotopy (orbitOuterIndexMap R ≫ nativeOuterDomainDiagram R F)
      (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)) := by
  let H := homotopyUnderOpposite (nerveNatTransHomotopy (factorizationLeg R))
  let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
  refine LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (uliftCylinder H.h ≫ d) ?_ ?_
  · rw [← Category.assoc, ι₀_uliftCylinder, H.h₀]
    change liftOp[outerDomain R] ≫ d = _
    rw [liftOp_comp, Category.assoc]
  · rw [← Category.assoc, ι₁_uliftCylinder, H.h₁]
    change liftOp[SieveFactorization.totalProj I R ⋙ I] ≫ d = probes[R] ≫ nativeOrbitRoundTripDiagram F
    rw [liftOp_comp, Category.assoc, nativeOrbitRoundTripDiagram_eq]

/-- The original factorization of an orbit-domain arrow through the identity of its domain. -/
abbrev orbitOuterIdentityFactorization (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    SieveFactorization.Total I R :=
  ⟨R.arrows.categoryMk f hf, CostructuredArrow.mk (𝟙 ((I).obj a))⟩

/-- The total probe vertex of the identity factorization. -/
abbrev orbitOuterIdentityProbe (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    A[R] _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (nerveVertex (orbitOuterIdentityFactorization R a f hf)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- At the identity factorization the native restriction component is degenerate. -/
theorem nativeFactorizationRestriction_identity_edge
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    (homEdge (nativeFactorizationRestriction R F) (orbitOuterIdentityProbe R a f hf)).edge =
      (Edge.id ((nativeOuterDomainDiagram R F).app (op ⦋0⦌)
        (orbitOuterVertex R (R.arrows.categoryMk f hf)))).edge := by
  let b := orbitOuterIdentityFactorization R a f hf
  let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
  let v : ((U₁).obj (nerve (FiniteSite p)).op) _⦋0⦌ := ULift.up (opObjEquiv.symm (nerveVertex ((I).obj a)))
  have hv : (nativeOuterDomainDiagram R F).app (op ⦋0⦌)
      (orbitOuterVertex R (R.arrows.categoryMk f hf)) = d.app (op ⦋0⦌) v := by
    exact congrArg (fun k : (nerve (FiniteSite p)) _⦋0⦌ ↦
      d.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm k))) (ComposableArrows.ext₀ rfl)
  rw [hv, ← Edge.map_id, Edge.map_edge]
  have hc := congrArg SSet.yonedaEquiv
    (SliceClassification.homEdge_yoneda (nativeFactorizationRestriction R F)
      (orbitOuterIdentityProbe R a f hf))
  rw [Equiv.apply_symm_apply] at hc
  rw [hc]
  change d.app (op ⦋1⦌) (ULift.up (opObjEquiv.symm (_ : (nerve (FiniteSite p)) _⦋1⦌))) = _
  apply congrArg (d.app (op ⦋1⦌))
  rw [← congrArg Edge.edge (SiteSheaves.uliftEdge_id (opObjEquiv.symm (nerveVertex ((I).obj a)))),
    ← opEdge_id]
  have hid : (Edge.id (nerveVertex ((I).obj a))) =
      nerve.edgeMk (𝟙 ((I).obj a)) := (nerve.edgeMk_id ((I).obj a)).symm
  rw [hid]
  apply ULift.ext
  apply opObjEquiv.injective
  simp only [SiteSheaves.uliftEdge, opEdge_edge, Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ (by rfl) (by rfl) ?_
  change _ = 𝟙 ((I).obj a) ≫ 𝟙 ((I).obj a) ≫ 𝟙 ((I).obj a)
  simp only [Category.id_comp]
  change (SieveFactorization.totalProj I R ⋙ I).map (𝟙 b) ≫ (factorizationLeg R).app b = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

section IdentityProbe

open SieveFactorization (outerProjection Total)
open Limits

set_option backward.isDefEq.respectTransparency false in
private theorem outerProjection_map_bijective_into_identity
    (b : Total I R) (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    Function.Bijective (fun g : b ⟶ orbitOuterIdentityFactorization R a f hf ↦
      (outerProjection I R).map g) := by
  let t : IsTerminal (CostructuredArrow.mk (𝟙 ((I).obj a)) :
      CostructuredArrow I ((I).obj a)) := CostructuredArrow.mkIdTerminal
  constructor
  · intro g h hgh
    have hb : g.base = h.base := hgh
    refine Grothendieck.ext g h hb ?_
    exact t.hom_ext _ _
  · intro g
    exact ⟨⟨g, t.from _⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_nerveRightMappingMap_of_bijective {C J : Type} [SmallCategory C]
    [SmallCategory J] (P : C ⥤ J) (a b : C)
    (h : Function.Bijective (fun f : a ⟶ b ↦ P.map f)) :
    IsIso (HigherToposTheory.rightMappingSpaceMap (nerveMap P) (nerveVertex a) (nerveVertex b)) := by
  let e := Equiv.ofBijective (fun f : a ⟶ b ↦ P.map f) h
  let c := ordinaryNerveHomConstantMap P a b
  let : IsIso c := by
    let (n : SimplexCategoryᵒᵖ) : IsIso (c.app n) := by
      apply (isIso_iff_bijective _).2
      change Function.Bijective (fun g : ULift.{0} (a ⟶ b) ↦
        (ULift.up (e g.down) : ULift.{0} (P.obj a ⟶ P.obj b)))
      exact (Equiv.ulift.trans (e.trans Equiv.ulift.symm)).bijective
    exact NatIso.isIso_of_isIso_app c
  have hc := ordinaryNerveRightMappingIso_naturality P a b
  let : IsIso (ordinaryNerveRightMappingMap P a b ≫
      (ordinaryNerveRightMappingIso (P.obj a) (P.obj b)).hom) := hc.symm ▸ inferInstance
  have hm := IsIso.of_isIso_comp_right (ordinaryNerveRightMappingMap P a b)
    (ordinaryNerveRightMappingIso (P.obj a) (P.obj b)).hom
  let eq := congrArg₂ (fun x y ↦ HigherToposTheory.rightMappingSpace x y)
    (nerveMap_app_mk₀ P a) (nerveMap_app_mk₀ P b)
  let m := HigherToposTheory.rightMappingSpaceMap (nerveMap P) (nerveVertex a) (nerveVertex b)
  have hEq : ordinaryNerveRightMappingMap P a b = m ≫ eqToHom eq := rfl
  let : IsIso (m ≫ eqToHom eq) := hEq ▸ hm
  exact IsIso.of_isIso_comp_right m (eqToHom eq)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem isIso_outerIndexOpposite_rightMapping
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) (x : (A[R]).op _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (orbitOuterIndexMap R)) x
      (opObjEquiv.symm (orbitOuterIdentityProbe R a f hf))) := by
  let P := outerProjection I R
  let b := orbitOuterIdentityFactorization R a f hf
  let δ := opFunctor.map (orbitOuterIndexMap R)
  let u := CoveringSievePlus.doubleOppositeIndexIso (nerve (Total I R))
  let v := CoveringSievePlus.doubleOppositeIndexIso (nerve R.arrows.category)
  let y : (A[R]).op _⦋0⦌ := opObjEquiv.symm (orbitOuterIdentityProbe R a f hf)
  let m := HigherToposTheory.rightMappingSpaceMap δ x y
  have hs : δ ≫ v.hom = u.hom ≫ (U₁).map (nerveMap P) := by
    change (U₁).map (opFunctor.map (opFunctor.map (nerveMap P))) ≫
        (U₁).map (opFunctorCompOpFunctorIso.hom.app _) =
      (U₁).map (opFunctorCompOpFunctorIso.hom.app _) ≫ (U₁).map (nerveMap P)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg ((U₁).map) (opFunctorCompOpFunctorIso.hom.naturality (nerveMap P))
  let z := nerveEquiv (u.hom.app (op ⦋0⦌) x).down
  have hx : u.hom.app (op ⦋0⦌) x = ULift.up (nerveVertex z) := by
    dsimp only [z, nerveVertex]
    rw [Equiv.symm_apply_apply]
    rfl
  have hy : u.hom.app (op ⦋0⦌) y = ULift.up (nerveVertex b) := rfl
  let : IsIso (HigherToposTheory.rightMappingSpaceMap (nerveMap P) (nerveVertex z) (nerveVertex b)) :=
    isIso_nerveRightMappingMap_of_bijective P z b (outerProjection_map_bijective_into_identity R z a f hf)
  have hLift := liftRightMappingIso_naturality.{0,1} (nerveMap P) (nerveVertex z) (nerveVertex b)
  let : IsIso ((liftRightMappingIso.{0,1} (nerveVertex z) (nerveVertex b)).hom ≫
      HigherToposTheory.rightMappingSpaceMap ((U₁).map (nerveMap P))
        (ULift.up (nerveVertex z)) (ULift.up (nerveVertex b))) := hLift ▸ inferInstance
  let hUp := IsIso.of_isIso_comp_left (liftRightMappingIso.{0,1} (nerveVertex z) (nerveVertex b)).hom
    (HigherToposTheory.rightMappingSpaceMap ((U₁).map (nerveMap P))
      (ULift.up (nerveVertex z)) (ULift.up (nerveVertex b)))
  let : IsIso (HigherToposTheory.rightMappingSpaceMap ((U₁).map (nerveMap P))
      (u.hom.app (op ⦋0⦌) x) (u.hom.app (op ⦋0⦌) y)) := by
    rw [hx, hy]
    exact hUp
  let : IsIso (HigherToposTheory.rightMappingSpaceMap u.hom x y) :=
    isIso_rightMappingSpaceMap_of_iso u x y
  let : IsIso (HigherToposTheory.rightMappingSpaceMap v.hom (δ.app (op ⦋0⦌) x)
      (δ.app (op ⦋0⦌) y)) := isIso_rightMappingSpaceMap_of_iso v _ _
  have hm : IsIso m := by
    have hc : IsIso (HigherToposTheory.rightMappingSpaceMap (u.hom ≫ (U₁).map (nerveMap P)) x y) := by
      rw [HigherToposTheory.rightMappingSpaceMap_comp]
      infer_instance
    have hh : IsIso (HigherToposTheory.rightMappingSpaceMap (δ ≫ v.hom) x y) := hs.symm ▸ hc
    rw [HigherToposTheory.rightMappingSpaceMap_comp] at hh
    let := hh
    exact IsIso.of_isIso_comp_right m
      (HigherToposTheory.rightMappingSpaceMap v.hom (δ.app (op ⦋0⦌) x) (δ.app (op ⦋0⦌) y))
  have h := rightMappingSpaceIso_naturality δ x y
  let : IsIso (m ≫ (rightMappingSpaceIso (δ.app (op ⦋0⦌) x) (δ.app (op ⦋0⦌) y)).hom) := by
    let := hm
    infer_instance
  have hh : IsIso ((rightMappingSpaceIso x y).hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap δ x y) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (rightMappingSpaceIso x y).hom _

end IdentityProbe

open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open CoveringSievePlus (homotopyFunctionEdge evalFunctionEdge_compStruct)

local notation "L[" r "]" => (MonoidalClosed.pre (orbitOuterIndexMap r)).app D

section IdentityCounit

open CoveringSievePlus
open LeanFormalizations.Quasicategories (quasicategory_op quasicategory_ulift_iff
  yonedaEquiv_opEdgeMap opEdgeMap opEdgeMap_comp)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual outer right Kan counit is invertible when evaluated at the
identity factorization of an orbit-domain arrow. -/
theorem isIso_orbitOuterCounit_identity
    (F : orbitIndex[p] ⟶ D)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (hE : IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory := quasicategory_op; θ.IsUnit)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    IsIso (homMk (homEdge (orbitOuterCounitHomotopy R F θ.opCounit)
      (orbitOuterIdentityProbe R a f hf))) := by
  let A := A[R]
  let B := B[R]
  let : A.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : (D).op.Quasicategory := quasicategory_op
  let : ((ihom A).obj D).op.Quasicategory := quasicategory_op
  let : ((ihom B).obj D).op.Quasicategory := quasicategory_op
  let : FunctorToTypes.Small.{0} A := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} B := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} A.op := CoveringSievePlus.small_op _
  let : FunctorToTypes.Small.{0} B.op := CoveringSievePlus.small_op _
  let v := orbitOuterIdentityProbe R a f hf
  let x := opObjEquiv.symm v
  let G := orbitFactorizationDiagram R F
  let g := functionSpaceVertexEquiv A D G
  let g' := opObjEquiv.symm g
  let k := (opFunctor.map E).app (op ⦋0⦌) g'
  let δ := opFunctor.map (orbitOuterIndexMap R)
  let U := functionSpaceOpIso A D
  let V := functionSpaceOpIso B D
  let r := (MonoidalClosed.pre δ).app (D).op
  let Q := mapHomotopyCategory (evalAtVertex x (D).op)
  obtain ⟨H, hSource, _, w, _⟩ := hE G
  let e := LeftExtension.ofCylinder H rfl
  have he : e.IsLeftKan := by
    change IsLeftKanExtensionAlong ((LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩).toCylinder)
    have hs := congrArg Subtype.val (LeftExtension.cylinderEquiv.apply_symm_apply ⟨H, rfl⟩)
    change (LeftExtension.cylinderEquiv.symm ⟨H, rfl⟩).toCylinder = H at hs
    rw [hs]
    exact ⟨w⟩
  let src := functionSpaceVertexEquiv A.op (D).op (LeftExtensionCylinder.sourceIn δ ≫ H)
  let dst := functionSpaceVertexEquiv B.op (D).op (LeftExtensionCylinder.targetIn δ ≫ H)
  let c : HomotopyCategory.mk src ⟶ (mapHomotopyCategory r).obj (HomotopyCategory.mk dst) :=
    homMk e.edge
  have hSrc : src = U.hom.app (op ⦋0⦌) g' := by
    dsimp only [src, g', g]
    rw [hSource, functionSpaceOpIso_vertex]
  have hr : mapHomotopyCategory (opFunctor.map L[R]) ⋙ mapHomotopyCategory U.hom =
      mapHomotopyCategory V.hom ⋙ mapHomotopyCategory r := by
    have hh : hoFunctor.map (opFunctor.map L[R]) ≫ hoFunctor.map U.hom =
        hoFunctor.map V.hom ≫ hoFunctor.map r := by
      rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, functionSpaceOpIso_pre]
    exact congrArg Cat.Hom.toFunctor hh
  let i := eqToHom (congrArg HomotopyCategory.mk hSrc)
  let j := eqToHom (Functor.congr_obj hr (HomotopyCategory.mk k))
  let ε := (θ.component g').map U.hom
  let ε' : HomotopyCategory.mk src ⟶ (mapHomotopyCategory r).obj
      ((mapHomotopyCategory V.hom).obj (HomotopyCategory.mk k)) := i ≫ homMk ε ≫ j
  have hε (z : ((ihom B.op).obj (D).op).HomotopyCategory) :
      Function.Bijective (fun m : _ ⟶ z ↦ ε' ≫ (mapHomotopyCategory r).map m) :=
    universalArrow_change_source _ (congrArg HomotopyCategory.mk hSrc) _
      (universalUnit_map θ hθ U V r hr g') z
  have hc (z : ((ihom B.op).obj (D).op).HomotopyCategory) :
      Function.Bijective (fun m : _ ⟶ z ↦ c ≫ (mapHomotopyCategory r).map m) := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact cylinderPrism_universal δ @exists_colimitDiagram_spaces_op H ⟨w⟩ z
  obtain ⟨α, hα⟩ := compareUniversalArrows (mapHomotopyCategory r) c ε' hc hε
  have hcEval : IsIso (Q.map c) := by
    rw [show Q.map c = homMk (e.edge.map (evalAtVertex x (D).op)) from rfl]
    have hpt := e.isIso_component_of_isLeftKan he x fun z ↦ by
      let := isIso_outerIndexOpposite_rightMapping R a f hf z
      exact Functor.map_isIso _ _
    apply isIso_homMk_of_edge_eq _ _ _ hpt
    change SSet.yonedaEquiv (e.componentMap x) = (e.edge.map (evalAtVertex x (D).op)).edge
    rw [LeftExtension.componentMap]
    exact (congrArg SSet.yonedaEquiv (CoveringSievePlus.evaluatedFunctionEdge e.edge x)).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hεEval : IsIso (Q.map ε') := by
    let := hcEval
    have hh := congrArg Q.map hα
    rw [Functor.map_comp] at hh
    let : IsIso (Q.map ε' ≫ Q.map ((mapHomotopyCategory r).map α.hom)) := hh.symm ▸ hcEval
    exact IsIso.of_isIso_comp_right _ (Q.map ((mapHomotopyCategory r).map α.hom))
  have hEval : IsIso (homMk (ε.map (evalAtVertex x (D).op))) := by
    change IsIso (Q.map (i ≫ homMk ε ≫ j)) at hεEval
    rw [Functor.map_comp, Functor.map_comp] at hεEval
    let := hεEval
    have hi := IsIso.of_isIso_comp_left (Q.map i) (Q.map (homMk ε) ≫ Q.map j)
    let := hi
    exact IsIso.of_isIso_comp_right (Q.map (homMk ε)) (Q.map j)
  let o := homEdge (orbitOuterCounitHomotopy R F θ.opCounit) v
  have hedge : SSet.yonedaEquiv.symm (ε.map (evalAtVertex x (D).op)).edge =
      opEdgeMap (SSet.yonedaEquiv.symm o.edge) := by
    rw [CoveringSievePlus.evaluatedFunctionEdge]
    have hp := SliceClassification.opEdge_homEdge_opCounit θ g
    have hPrism : uncurry (SSet.yonedaEquiv.symm ε.edge) =
        (LeftExtensionCylinder.oppositePrismIso A).inv ≫
          opFunctor.map (orbitOuterCounitHomotopy R F θ.opCounit).h := by
      dsimp only [ε]
      rw [Edge.map_edge, ← hp, ← Edge.map_edge]
      exact (CoveringSievePlus.presheafOpIso_edge (homEdge θ.opCounit g)).trans
        (congrArg (fun k ↦ (LeftExtensionCylinder.oppositePrismIso A).inv ≫ opFunctor.map k)
          (orbitOuterCounitHomotopy_cylinder R F θ.opCounit).symm)
    have hI : IntervalCorrespondence.intervalEdge x ≫ (LeftExtensionCylinder.oppositePrismIso A).inv =
        opEdgeMap (IntervalCorrespondence.intervalEdge v) := by
      change IntervalCorrespondence.intervalEdge (opObjEquiv.symm v) ≫ _ = _
      rw [← HigherToposTheory.opPrismIso_edge v, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hPrism, ← Category.assoc, hI, ← opEdgeMap_comp]
    exact congrArg opEdgeMap (SliceClassification.homEdge_yoneda _ v).symm
  apply isIso_of_isIso_opEdge
  have h := congrArg SSet.yonedaEquiv hedge
  rw [Equiv.apply_symm_apply] at h
  have hy := yonedaEquiv_opEdgeMap (SSet.yonedaEquiv.symm o.edge)
  rw [Equiv.apply_symm_apply] at hy
  exact isIso_homMk_of_edge_eq _ _ (h.trans hy) hEval

end IdentityCounit

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_outerCounitMate
    (F : orbitIndex[p] ⟶ D) (d : B[R] ⟶ D)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
    (n : SSet.Homotopy (orbitOuterIndexMap R ≫ d) (orbitFactorizationDiagram R F)) :
    ∃ h : SSet.Homotopy d (orbitOuterExtensionDiagram R F E),
      ∀ a, homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap R) h) a) ≫
        homMk (homEdge (orbitOuterCounitHomotopy R F θ.opCounit) a) = homMk (homEdge n a) := by
  let δ := orbitOuterIndexMap R
  let f := orbitFactorizationDiagram R F
  let g := orbitOuterExtensionDiagram R F E
  let v := functionSpaceVertexEquiv A[R] D f
  let w := functionSpaceVertexEquiv B[R] D d
  let ε := homEdge θ.opCounit v
  let en := (homotopyFunctionEdge n).ofEq (functionSpaceVertexEquiv_pre δ d).symm rfl
  let : ((ihom A[R]).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B[R]).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A[R]).obj D).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : ((ihom B[R]).obj D).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨m, hm⟩ := (SliceClassification.bijective_opCounit θ hθ w v).2 (homMk en)
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom m
  have hm' : homMk (e.map L[R]) ≫ homMk ε = homMk en := by
    rw [← mapHomotopyCategory_map_homMk, he]
    exact hm
  obtain ⟨τ⟩ := compStruct_of_homMk_comp_eq hm'
  let h := PlusDiagonalAux.edgeHomotopy (e.ofEq rfl
    (Equiv.apply_symm_apply (functionSpaceVertexEquiv B[R] D) (E.app (op ⦋0⦌) v)).symm)
  let hδ := homotopyPrecomp δ h
  let o := orbitOuterCounitHomotopy R F θ.opCounit
  have h₀ : (e.map L[R]).edge = (homotopyFunctionEdge hδ).edge := by
    change _ = SSet.yonedaEquiv (curry ((δ ▷ (Δ[1] : SSet.{1})) ≫
      uncurry (SSet.yonedaEquiv.symm e.edge)))
    rw [← curry_pre_app, curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₁ : ε.edge = (homotopyFunctionEdge o).edge := by
    symm
    change SSet.yonedaEquiv (curry o.h) = _
    rw [orbitOuterCounitHomotopy_cylinder, curry_uncurry, Equiv.apply_symm_apply]
  let τ' : Edge.CompStruct (homotopyFunctionEdge hδ) (homotopyFunctionEdge o)
      (homotopyFunctionEdge n) :=
    Edge.CompStruct.mk τ.simplex (τ.d₂.trans h₀) (τ.d₀.trans h₁) τ.d₁
  refine ⟨h, fun a ↦ ?_⟩
  have hh := HomotopyCategory.homMk_comp_homMk (evalFunctionEdge_compStruct a τ')
  rw [CoveringSievePlus.evalFunctionEdge_homotopy, CoveringSievePlus.evalFunctionEdge_homotopy,
    CoveringSievePlus.evalFunctionEdge_homotopy] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The comparison on outer arrows transposes the actual native restriction
along the factorization, followed by the native counit. -/
theorem exists_orbitOuterNativeDomainComparison
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit) :
    ∃ h : SSet.Homotopy (nativeOuterDomainDiagram R F)
        (orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E),
      ∀ a, homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap R) h) a) ≫
          homMk (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) θ.opCounit) a) =
        homMk (homEdge (nativeFactorizationRestriction R F) a) ≫
          homMk (homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) a) := by
  obtain ⟨n, hn⟩ := SliceClassification.exists_homotopy_comp
    (nativeFactorizationRestriction R F) (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F))
  obtain ⟨h, hh⟩ := exists_outerCounitMate R (nativeOrbitDiagram F) (nativeOuterDomainDiagram R F) θ hθ n
  exact ⟨h, fun a ↦ (hh a).trans (hn a).symm⟩

private theorem orbitOuterIdentityProbe_project
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    (probes[R]).app (op ⦋0⦌) (orbitOuterIdentityProbe R a f hf) =
      OrdinaryPresheafDensity.siteVertex a := by
  apply ULift.ext
  change opObjEquiv.symm ((nerveMap (SieveFactorization.totalProj I R)).app (op ⦋0⦌)
    (nerveVertex (orbitOuterIdentityFactorization R a f hf))) = opObjEquiv.symm (nerveVertex a)
  exact congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeOuterDomain_identity_value
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    (nativeOuterDomainDiagram R F).app (op ⦋0⦌) (orbitOuterVertex R (R.arrows.categoryMk f hf)) =
      (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)).app (op ⦋0⦌)
        (orbitOuterIdentityProbe R a f hf) := by
  change _ = (nativeOrbitRoundTripDiagram F).app (op ⦋0⦌)
    ((probes[R]).app (op ⦋0⦌) (orbitOuterIdentityProbe R a f hf))
  rw [orbitOuterIdentityProbe_project, nativeOrbitRoundTripDiagram_eq]
  let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
  exact congrArg (fun k : (nerve (FiniteSite p)) _⦋0⦌ ↦
    d.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm k))) (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The value isomorphism at an orbit-domain arrow uses the original native
counit and the inverse of the actual outer counit at the identity factorization. -/
@[no_expose] def orbitOuterNativeIdentityValueIso
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    let s := orbitOuterVertex R (R.arrows.categoryMk f hf)
    HomotopyCategory.mk ((nativeOuterDomainDiagram R F).app (op ⦋0⦌) s) ≅
      HomotopyCategory.mk ((orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E).app (op ⦋0⦌) s) := by
  let o := homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) θ.opCounit)
    (orbitOuterIdentityProbe R a f hf)
  let v := orbitOuterIdentityProbe R a f hf
  let n := homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) v
  let : IsIso (homMk o) := isIso_orbitOuterCounit_identity R (nativeOrbitDiagram F) hE θ hθ a f hf
  let : IsIso (homMk n) := by
    dsimp only [n]
    rw [SliceClassification.homEdge_homotopyPrecomp]
    exact isIso_nativeOrbitCounitHomotopy_component F _
  exact eqToIso (congrArg HomotopyCategory.mk (nativeOuterDomain_identity_value R F a f hf)) ≪≫
    asIso (homMk n) ≪≫ (asIso (homMk o)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Every comparison satisfying the original mate equation evaluates at an
orbit domain to the value isomorphism built from the two actual counits. -/
theorem orbitOuterNativeDomainComparison_identity
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
    (h : SSet.Homotopy (nativeOuterDomainDiagram R F)
      (orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E))
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f)
    (hm : let v := orbitOuterIdentityProbe R a f hf
      homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap R) h) v) ≫
          homMk (homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) θ.opCounit) v) =
        homMk (homEdge (nativeFactorizationRestriction R F) v) ≫
          homMk (homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) v)) :
    homMk (homEdge h (orbitOuterVertex R (R.arrows.categoryMk f hf))) =
      (orbitOuterNativeIdentityValueIso R F hE θ hθ a f hf).hom := by
  let v := orbitOuterIdentityProbe R a f hf
  let n := homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) v
  let o := homEdge (orbitOuterCounitHomotopy R (nativeOrbitDiagram F) θ.opCounit) v
  let : IsIso (homMk o) := isIso_orbitOuterCounit_identity R (nativeOrbitDiagram F) hE θ hθ a f hf
  have hl : homEdge (homotopyPrecomp (orbitOuterIndexMap R) h) v =
      homEdge h (orbitOuterVertex R (R.arrows.categoryMk f hf)) :=
    SliceClassification.homEdge_homotopyPrecomp _ _ _
  have hId := CoveringSievePlus.homMk_eqToHom_of_degenerate
    (homEdge (nativeFactorizationRestriction R F) v)
    (nativeOuterDomain_identity_value R F a f hf) (nativeFactorizationRestriction_identity_edge R F a f hf)
  dsimp only at hm
  rw [hl, hId] at hm
  apply (cancel_mono (homMk o)).1
  rw [hm]
  change _ = (eqToHom (congrArg HomotopyCategory.mk (nativeOuterDomain_identity_value R F a f hf)) ≫
    homMk n ≫ inv (homMk o)) ≫ homMk o
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- At an outer arrow whose domain is an original orbit, the native
finite-action value and the outer right-extension value are isomorphic.
Both compare to the original probe at the identity of that orbit. -/
theorem nonempty_iso_nativeOuterDomain_at_orbit
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    let s := R.arrows.categoryMk f hf
    Nonempty (HomotopyCategory.mk ((nativeOuterDomainDiagram R F).app (op ⦋0⦌) (orbitOuterVertex R s)) ≅
      HomotopyCategory.mk ((orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E).app
        (op ⦋0⦌) (orbitOuterVertex R s))) := by
  intro s
  let K₀ := nerve (CostructuredArrow I ((I).obj a))
  let K := (U₁).obj K₀.op
  let idProbe : CostructuredArrow I ((I).obj a) := CostructuredArrow.mk (𝟙 ((I).obj a))
  let z : K _⦋0⦌ := ULift.up (opObjEquiv.symm (nerveVertex idProbe))
  have hFin : LeanFormalizations.Quasicategories.IsFinal K₀ (nerveVertex idProbe) :=
    (isFinal_nerve_iff_nonempty_isTerminal idProbe).2 ⟨CostructuredArrow.mkIdTerminal⟩
  have hInit : LeanFormalizations.Quasicategories.IsInitial K z :=
    (isInitial_ulift_iff.{0,1}).2 (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal hFin)
  let : K.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨q, _, hp, _, hq, hb⟩ :=
    exists_orbitOuterPointwiseLimit R (nativeOrbitDiagram F) hE s
  let q' : simplicialLeftCone K ⟶ D := liftedConeMap (includeProbe I R s) ≫ q
  let e := limitConeLeg q' z
  have he : IsIso (homMk e) :=
    isIso_homMk_of_edge_eq _ e (limitConeLeg_edge _ _).symm (isIso_homMk_of_isLimitDiagram_initial hInit q' hq)
  have ha :
      limitConeApex q' = (orbitOuterExtensionDiagram R (nativeOrbitDiagram F) E).app
        (op ⦋0⦌) (orbitOuterVertex R s) := by
    change SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q') = _
    have h : simplicialLeftConePoint.app K ≫ q' = simplicialLeftConePoint.app _ ≫ q := by
      change simplicialLeftConePoint.app K ≫
        simplicialLeftConeFunctor.map liftOp[includeProbe I R s] ≫ q = _
      rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
      exact congrArg (· ≫ q) (Category.id_comp _)
    rw [h, hp, SSet.yonedaEquiv_const]
  let a₀ := OrdinaryPresheafDensity.siteVertex a
  have ht : (simplicialLeftConeDiagram.app K ≫ q').app (op ⦋0⦌) z =
      (nativeOrbitDiagram F).app (op ⦋0⦌) a₀ := by
    change (simplicialLeftConeDiagram.app _ ≫ liftedConeMap (includeProbe I R s) ≫ q).app (op ⦋0⦌) z = _
    rw [hb]
    rfl
  have hn : (nativeOuterDomainDiagram R F).app (op ⦋0⦌) (orbitOuterVertex R s) =
      (nativeOrbitRoundTripDiagram F).app (op ⦋0⦌) a₀ := by
    rw [nativeOrbitRoundTripDiagram_eq]
    let d := presheaves.vertexEquiv (nerve (FiniteSite p)) ((orbitRightExtension p).app (op ⦋0⦌) F)
    exact congrArg (fun k : (nerve (FiniteSite p)) _⦋0⦌ ↦
      d.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm k))) (ComposableArrows.ext₀ rfl)
  have hi := isIso_nativeOrbitCounitHomotopy_component F a₀
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hn) ≪≫
    asIso (homMk (homEdge (nativeOrbitCounitHomotopy F) a₀)) ≪≫
    (eqToIso (congrArg HomotopyCategory.mk ha.symm) ≪≫ asIso (homMk e) ≪≫
      eqToIso (congrArg HomotopyCategory.mk ht)).symm⟩

section IdentityCone

open Limits SieveFactorization
open LeanFormalizations.Quasicategories (quasicategory_op quasicategory_ulift_iff isInitial_op_of_isFinal)
open scoped CategoryTheory.Prod

private abbrev orbitOuterIdentityCommaObject
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    CostructuredArrow (outerProjection I R) (R.arrows.categoryMk f hf) :=
  CostructuredArrow.mk (Y := orbitOuterIdentityFactorization R a f hf) (𝟙 _)

/-- The identity triangle on the identity factorization, in the original outgoing comma index. -/
abbrev orbitOuterIdentityCommaVertex (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    ((U₁).obj (nerve (CostructuredArrow (outerProjection I R) (R.arrows.categoryMk f hf))).op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (nerveVertex
    (CostructuredArrow.mk (Y := orbitOuterIdentityFactorization R a f hf) (𝟙 _))))

set_option backward.isDefEq.respectTransparency false in
private theorem orbitOuterIdentityCommaVertex_isInitial
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    LeanFormalizations.Quasicategories.IsInitial _ (orbitOuterIdentityCommaVertex R a f hf) := by
  let b := orbitOuterIdentityCommaObject R a f hf
  let P := outerProjection I R
  let lift (k : CostructuredArrow P (R.arrows.categoryMk f hf)) : k ⟶ b :=
    let h := (outerProjection_map_bijective_into_identity R k.left a f hf).surjective k.hom
    CostructuredArrow.homMk h.choose (Category.comp_id _ |>.trans h.choose_spec)
  let hterm : IsTerminal b := {
    lift := fun k ↦ lift k.pt
    uniq := fun k m _ ↦ by
      apply CostructuredArrow.hom_ext
      apply (outerProjection_map_bijective_into_identity R k.pt.left a f hf).injective
      exact ((Category.comp_id _).symm.trans (CostructuredArrow.w m)).trans
        ((CostructuredArrow.w (lift k.pt)).symm.trans (Category.comp_id _)) }
  have hfin := (isFinal_nerve_iff_nonempty_isTerminal b).2 ⟨hterm⟩
  exact (isInitial_ulift_iff.{0,1}).2 (isInitial_op_of_isFinal hfin)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1050000 in
/-- The selected outer right Kan counit is the literal leg at the identity
factorization of a limiting cone on the original comma diagram. -/
theorem exists_orbitOuterPointwiseLimit_counit_identity
    (F : orbitIndex[p] ⟶ D)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E)
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[R]))
    (hθ : letI : ((ihom A[R]).obj D).op.Quasicategory := quasicategory_op; θ.IsUnit)
    (a : WielandObj p) (f : (I).obj a ⟶ X) (hf : R f) :
    let s := R.arrows.categoryMk f hf
    let K := (U₁).obj (nerve (CostructuredArrow (outerProjection I R) s)).op
    let d := liftOp[CostructuredArrow.proj (outerProjection I R) s ⋙ totalProj I R] ≫ F
    let w := (orbitOuterExtensionDiagram R F E).app (op ⦋0⦌) (orbitOuterVertex R s)
    ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = d ∧
      simplicialLeftConePoint.app K ≫ q = SSet.const w ∧
      IsLimitDiagram q ∧ IsLimitDiagram (liftedConeMap (includeProbe I R s) ≫ q) ∧
      (limitConeLeg q (orbitOuterIdentityCommaVertex R a f hf)).edge =
        (homEdge (orbitOuterCounitHomotopy R F θ.opCounit) (orbitOuterIdentityProbe R a f hf)).edge := by
  dsimp only
  let s := R.arrows.categoryMk f hf
  let K := (U₁).obj (nerve (CostructuredArrow (outerProjection I R) s)).op
  let d : K ⟶ D := liftOp[CostructuredArrow.proj (outerProjection I R) s ⋙ totalProj I R] ≫ F
  let w := (orbitOuterExtensionDiagram R F E).app (op ⦋0⦌) (orbitOuterVertex R s)
  let z := orbitOuterIdentityCommaVertex R a f hf
  let j : (Δ[0] : SSet.{1}) ⟶ K := SSet.const z
  let c := homEdge (orbitOuterCounitHomotopy R F θ.opCounit) (orbitOuterIdentityProbe R a f hf)
  let e : (Δ[1] : SSet.{1}) ⟶ D := SSet.yonedaEquiv.symm c.edge
  let u : (Δ[0] : SSet.{1}) ⟶ D := SSet.const w
  let e' := (simplicialJoinStdIso.{1} 0 0).hom ≫ e
  let π := simplicialUndercategoryProjection u
  have he₀ : simplicialJoinInl _ _ ≫ e' = u := by
    dsimp only [e', e, u]
    rw [← Category.assoc, simplicialJoinStdIso_inl,
      show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm c.edge) = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, c.src_eq, SSet.yonedaEquiv_const]
    rfl
  have he₁ : simplicialJoinInr _ _ ≫ e' = j ≫ d := by
    dsimp only [e', e, j]
    rw [← Category.assoc, simplicialJoinStdIso_inr, SSet.const_comp,
      show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm c.edge) = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, c.tgt_eq, SSet.yonedaEquiv_const]
    rfl
  let k := (simplicialUndercategoryHomEquiv u Δ[0]).symm ⟨e', he₀⟩
  let sq : CommSq k j π d := ⟨by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact he₁⟩
  let : K.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have hi := orbitOuterIdentityCommaVertex_isInitial R a f hf
  let : HasLiftingProperty j π :=
    hi.leftAnodyneExtensions_point π
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection u))
  let q := (simplicialUndercategoryHomEquiv u K sq.lift).val
  have hBase : simplicialLeftConeDiagram.app K ≫ q = d :=
    (simplicialUndercategoryProjection_homEquiv u sq.lift).symm.trans sq.fac_right
  have hLeg : (limitConeLeg q z).edge = c.edge := by
    rw [limitConeLeg_edge]
    change SSet.yonedaEquiv ((simplicialJoinStdIso.{1} 0 0).inv ≫
      (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ q)) = _
    have heq : simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ q = e' := by
      dsimp only [q]
      rw [← simplicialUndercategoryHomEquiv_naturality, sq.fac_left, Equiv.apply_symm_apply]
    rw [heq, show e' = (simplicialJoinStdIso.{1} 0 0).hom ≫ e from rfl, Iso.inv_hom_id_assoc]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨q₀, hBase₀, _, hLim₀, _, _⟩ := exists_orbitOuterPointwiseLimit R F hE s
  have hLim : IsLimitDiagram q := by
    apply isLimitDiagram_of_isIso_comparison hLim₀ (hBase₀.trans hBase.symm)
    intro χ hχ
    let l := (limitConeLeg q₀ z).ofEq rfl (congrArg (fun g : K ⟶ D ↦ g.app (op ⦋0⦌) z)
      (hBase₀.trans hBase.symm))
    let e₀ := Edge.mk' (SSet.yonedaEquiv
      ((simplicialJoinStdIso.{1} 0 0).inv ≫ simplicialLeftConeFunctor.map j ≫ q₀))
    let : IsIso (homMk l) := isIso_homMk_of_edge_eq e₀ l (limitConeLeg_edge q₀ z).symm
      (isIso_homMk_of_isLimitDiagram_initial hi q₀ hLim₀)
    let : IsIso (homMk (limitConeLeg q z)) := isIso_homMk_of_edge_eq _ _ hLeg.symm
      (isIso_orbitOuterCounit_identity R F hE θ hθ a f hf)
    let : IsIso (χ ≫ homMk l) := (hχ z l rfl).symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right χ (homMk l)
  exact ⟨q, hBase, (simplicialUndercategoryHomEquiv u K sq.lift).property, hLim,
    (outerFiber_limit_iff I R s q).1 hLim, hLeg⟩

end IdentityCone

section OrbitCoverTransport

open SieveFactorization (Total totalProj outerProjection totalCompose totalCompose_cofinal totalCompose_proj
  liftedConeMap_limit_iff)

variable {x : WielandObj p} (S : Sieve x)

local notation "Rₛ" => S.functorPushforward I
local notation "Eligibleₛ" =>
  ObjectProperty.FullSubcategory (fun a : CostructuredArrow I ((I).obj x) ↦ Rₛ a.hom)

private theorem originalOrbitArrow_mem (a : Eligibleₛ) :
    S ((I).preimage a.obj.hom) := by
  have h := Sieve.functorPullback_functorPushforward_eq I (S := S)
  apply (congrArg (fun Q : Sieve x ↦ Q ((I).preimage a.obj.hom)) h).mp
  change Rₛ ((I).map ((I).preimage a.obj.hom))
  rw [(I).map_preimage]
  exact a.property

private def eligibleToOrbitCover : Eligibleₛ ⥤ S.arrows.category where
  obj a := S.arrows.categoryMk ((I).preimage a.obj.hom) (originalOrbitArrow_mem S a)
  map f := ObjectProperty.homMk (Over.homMk f.hom.left (by
    apply (I).map_injective
    change (I).map (f.hom.left ≫ (I).preimage _) = (I).map ((I).preimage _)
    rw [Functor.map_comp, (I).map_preimage, (I).map_preimage]
    exact CostructuredArrow.w f.hom))
  map_id _ := by
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext rfl

private theorem eligibleToOrbitCover_isEquivalence : (eligibleToOrbitCover S).IsEquivalence := by
  let G := eligibleToOrbitCover S
  have hf : G.Faithful := ⟨fun {a b f g} h ↦ by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    exact congrArg (fun m : G.obj a ⟶ G.obj b ↦ m.hom.left) h⟩
  have hh : G.Full := ⟨fun {a b} f ↦ by
    let k : a.obj.left ⟶ b.obj.left := f.hom.left
    have h : k ≫ (I).preimage b.obj.hom = (I).preimage a.obj.hom := Over.w f.hom
    have hw : (I).map k ≫ b.obj.hom = a.obj.hom := by
      rw [← (I).map_preimage b.obj.hom, ← Functor.map_comp, h, (I).map_preimage]
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk k hw), ?_⟩
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext rfl⟩
  have he : G.EssSurj := ⟨fun a ↦ by
    let b : Eligibleₛ :=
      ⟨CostructuredArrow.mk ((I).map a.obj.hom), Sieve.image_mem_functorPushforward _ _ a.property⟩
    refine ⟨b, ⟨ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) ?_)⟩⟩
    change 𝟙 _ ≫ a.obj.hom = (I).preimage ((I).map a.obj.hom)
    rw [Category.id_comp, Functor.preimage_map]⟩
  exact { faithful := hf, full := hh, essSurj := he }

/-- Compose an original total factorization and read its composite back as
an arrow of the original orbit sieve, using the full inclusion. -/
@[no_expose] def orbitCoverTotalProjection : Total I Rₛ ⥤ S.arrows.category :=
  totalCompose I Rₛ ⋙ eligibleToOrbitCover S

private theorem orbitCoverTotalProjection_source :
    orbitCoverTotalProjection S ⋙ S.arrows.diagram = totalProj I Rₛ :=
  totalCompose_proj I Rₛ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem orbitCoverTotalProjection_cofinal :
    IsCofinal (nerveMap (orbitCoverTotalProjection S)) := by
  let G := eligibleToOrbitCover S
  let : G.IsEquivalence := eligibleToOrbitCover_isEquivalence S
  have hG : IsCofinal (nerveMap G) := by
    apply (isCofinal_nerveMap_iff _).2
    intro a
    exact isWeaklyContractible_nerve_of_isInitial
      (mkInitialOfLeftAdjoint _ G.asEquivalence.symm.toAdjunction a)
  change IsCofinal (nerveMap (totalCompose I Rₛ) ≫ nerveMap G)
  exact (totalCompose_cofinal I Rₛ).comp hG

/-- Pull the original covering-site cone back to the total category, keeping
the cone point and using composition of probes on the base. -/
@[no_expose] def orbitCoverTotalCone
    (c : simplicialLeftCone ((U₁).obj (nerve (S.arrows.category)ᵒᵖ)) ⟶ D) :
    simplicialLeftCone A[Rₛ] ⟶ D :=
  liftedConeMap (orbitCoverTotalProjection S) ≫
    simplicialLeftConeFunctor.map ((U₁).map (nerveOpIso S.arrows.category).inv) ≫ c

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The pullback of an original limiting cover cone is a limit on the
literal total probe diagram of the orbit-generated finite-action sieve. -/
theorem orbitCoverTotalCone_limit
    (F : orbitIndex[p] ⟶ D)
    (c : simplicialLeftCone ((U₁).obj (nerve (S.arrows.category)ᵒᵖ)) ⟶ D)
    (hc : simplicialLeftConeDiagram.app _ ≫ c =
      (U₁).map ((nerveOpIso S.arrows.category).hom ≫
        opFunctor.map (nerveMap S.arrows.diagram)) ≫ F)
    (hlim : IsLimitDiagram c) :
    simplicialLeftConeDiagram.app _ ≫ orbitCoverTotalCone S c = orbitFactorizationDiagram Rₛ F ∧
      IsLimitDiagram (orbitCoverTotalCone S c) := by
  let e := (U₁).mapIso (nerveOpIso S.arrows.category).symm
  have hb : simplicialLeftConeDiagram.app _ ≫ (simplicialLeftConeFunctor.map e.hom ≫ c) =
      liftOp[S.arrows.diagram] ≫ F := by
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Functor.id_map, Category.assoc, hc]
    change (U₁).map (nerveOpIso S.arrows.category).inv ≫
      (U₁).map ((nerveOpIso S.arrows.category).hom ≫ opFunctor.map (nerveMap S.arrows.diagram)) ≫ F = _
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]
    rfl
  constructor
  · change simplicialLeftConeDiagram.app _ ≫
      simplicialLeftConeFunctor.map liftOp[orbitCoverTotalProjection S] ≫
        (simplicialLeftConeFunctor.map e.hom ≫ c) = _
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Functor.id_map, Category.assoc, hb]
    rw [← Category.assoc, ← liftOp_comp, orbitCoverTotalProjection_source]
  · apply (liftedConeMap_limit_iff (orbitCoverTotalProjection S) (orbitCoverTotalProjection_cofinal S) _).1
    exact (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (opFunctor.map e.hom)) c).1 hlim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For an orbit-generated finite-action sieve, transport the supplied
original covering-site limit to the total probes. The outer counit cone
compares to that limit, and its counit determines both the native comparison
along every original orbit transition and the limiting identity leg. -/
theorem exists_orbitOuterSheafDescentComparison
    (hNative : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p))
    (F : (wielandInfinitySheaves p : SSet) _⦋0⦌)
    (c : simplicialLeftCone ((U₁).obj (nerve (S.arrows.category)ᵒᵖ)) ⟶ D)
    (hc : simplicialLeftConeDiagram.app _ ≫ c =
      (U₁).map ((nerveOpIso S.arrows.category).hom ≫
        opFunctor.map N[S.arrows.diagram]) ≫ nativeOrbitDiagram F.val)
    (hlim : IsLimitDiagram c) :
    let G := nativeOrbitDiagram F.val
    let N := nativeOuterDomainDiagram Rₛ F.val
    ∃ (E : (ihom A[Rₛ]).obj D ⟶ (ihom B[Rₛ]).obj D)
      (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap Rₛ) E)
      (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[Rₛ]))
      (hθ : letI : ((ihom A[Rₛ]).obj D).op.Quasicategory :=
        LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
      (η : SSet.Homotopy (SieveComponents.chosenOrbitSheafRightExtension p ≫
        SieveComponents.finiteSheafOrbitRestriction p) (𝟙 (wielandInfinitySheaves p : SSet)))
      (h : SSet.Homotopy N (orbitOuterExtensionDiagram Rₛ G E)),
      η.h ≫ (wielandInfinitySheaves p).ι =
        ((wielandInfinitySheaves p).ι ▷ (Δ[1] : SSet.{1})) ≫ (orbitRightExtensionCounit hNative).h ∧
      (nativeOrbitCounitHomotopy F.val).h = uncurry (SSet.yonedaEquiv.symm
        ((homEdge η F).map (wielandInfinitySheaves p).ι).edge) ∧
      (∀ a, homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap Rₛ) h) a) ≫
          homMk (homEdge (orbitOuterCounitHomotopy Rₛ G θ.opCounit) a) =
        homMk (homEdge (nativeFactorizationRestriction Rₛ F.val) a) ≫
          homMk (homEdge (homotopyPrecomp probes[Rₛ] (nativeOrbitCounitHomotopy F.val)) a)) ∧
      (∃ (q : simplicialLeftCone B[Rₛ] ⟶ D) (k : OrbitOuterCounitCone Rₛ G θ.opCounit q)
          (hd : simplicialLeftConeDiagram.app _ ≫ orbitCoverTotalCone S c =
            orbitFactorizationDiagram Rₛ G),
        simplicialLeftConeDiagram.app _ ≫ q = orbitOuterExtensionDiagram Rₛ G E ∧
        IsLimitDiagram q ∧ IsLimitDiagram k.target ∧
        ∃ e : (simplicialOvercategory (orbitFactorizationDiagram Rₛ G)).Edge
            ((simplicialOvercategoryVertexEquiv _).symm ⟨k.target, k.target_base⟩)
            ((simplicialOvercategoryVertexEquiv _).symm ⟨orbitCoverTotalCone S c, hd⟩),
          IsIso (homMk (e.map (simplicialOvercategoryProjection (orbitFactorizationDiagram Rₛ G))))) ∧
      (∀ (a b : WielandObj p) (f : (I).obj a ⟶ (I).obj x) (g : (I).obj b ⟶ (I).obj x)
          (hf : Rₛ f) (hg : Rₛ g) (m : (Rₛ).arrows.categoryMk f hf ⟶ (Rₛ).arrows.categoryMk g hg),
        let e := SiteSheaves.uliftEdge (opEdge (nerve.edgeMk m))
        let O := orbitOuterExtensionDiagram Rₛ G E
        let vf := orbitOuterNativeIdentityValueIso Rₛ F.val hE θ hθ a f hf
        let vg := orbitOuterNativeIdentityValueIso Rₛ F.val hE θ hθ b g hg
        homMk (e.map N) ≫ vf.hom = vg.hom ≫ homMk (e.map O)) ∧
      (∀ (a : WielandObj p) (f : (I).obj a ⟶ (I).obj x) (hf : Rₛ f),
        let s := (Rₛ).arrows.categoryMk f hf
        let K := (U₁).obj (nerve (CostructuredArrow (outerProjection I Rₛ) s)).op
        let d := liftOp[CostructuredArrow.proj (outerProjection I Rₛ) s ⋙ totalProj I Rₛ] ≫ G
        let w := (orbitOuterExtensionDiagram Rₛ G E).app (op ⦋0⦌) (orbitOuterVertex Rₛ s)
        homMk (homEdge h (orbitOuterVertex Rₛ s)) =
          (orbitOuterNativeIdentityValueIso Rₛ F.val hE θ hθ a f hf).hom ∧
        ∃ q : simplicialLeftCone K ⟶ D,
          simplicialLeftConeDiagram.app K ≫ q = d ∧
          simplicialLeftConePoint.app K ≫ q = SSet.const w ∧
          IsLimitDiagram q ∧ IsLimitDiagram (liftedConeMap (includeProbe I Rₛ s) ≫ q) ∧
          (limitConeLeg q (orbitOuterIdentityCommaVertex Rₛ a f hf)).edge =
            (homEdge (orbitOuterCounitHomotopy Rₛ G θ.opCounit)
              (orbitOuterIdentityProbe Rₛ a f hf)).edge) := by
  dsimp only
  let G := nativeOrbitDiagram F.val
  obtain ⟨hd, hdLim⟩ := orbitCoverTotalCone_limit S G c hc hlim
  obtain ⟨E, hAdj, hE⟩ := exists_orbitOuterRightExtension Rₛ
  obtain ⟨q, _, hq, _, hqLim, _, _⟩ := exists_orbitOuterIteratedLimit Rₛ G hAdj
  obtain ⟨θ, hθ, k, hk, e, he⟩ :=
    exists_orbitOuterCounitLimitComparison Rₛ G hAdj q hq hqLim (orbitCoverTotalCone S c) hd hdLim
  obtain ⟨η, hη, _⟩ := SieveComponents.exists_chosenOrbitSheafRightExtensionCounit p hNative
  obtain ⟨h, hm⟩ := exists_orbitOuterNativeDomainComparison Rₛ F.val θ hθ
  refine ⟨E, hE, θ, hθ, η, h, hη, nativeOrbitCounitHomotopy_sheaf_cylinder hNative F η hη, hm,
    ⟨q, k, hd, hq, hqLim, hk, e, he⟩, ?_, ?_⟩
  · intro a b f g hf hg m
    have ha := orbitOuterNativeDomainComparison_identity Rₛ F.val hE θ hθ h a f hf (hm _)
    have hb := orbitOuterNativeDomainComparison_identity Rₛ F.val hE θ hθ h b g hg (hm _)
    rw [← ha, ← hb]
    exact SliceClassification.homEdge_naturality h (SiteSheaves.uliftEdge (opEdge (nerve.edgeMk m)))
  · intro a f hf
    obtain ⟨q', hBase, hPoint, hq', hFiber, hLeg⟩ :=
      exists_orbitOuterPointwiseLimit_counit_identity Rₛ G hE θ hθ a f hf
    exact ⟨orbitOuterNativeDomainComparison_identity Rₛ F.val hE θ hθ h a f hf (hm _),
      q', hBase, hPoint, hq', hFiber, hLeg⟩

end OrbitCoverTransport

open EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder isEquivalenceCylinder_iff)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Transport the actual counit cone to the native round-trip probe diagram
along the inverse of the original native counit. The resulting cylinder
compares the two limiting cones over the specified diagram equivalence. -/
theorem exists_orbitOuterCounitCone_nativeTransport
    (F : (presheaves (nerve (WielandObj p))) _⦋0⦌)
    {E : (ihom A[R]).obj D ⟶ (ihom B[R]).obj D}
    {ε : SSet.Homotopy (E ≫ L[R]) (𝟙 _)}
    {q : simplicialLeftCone B[R] ⟶ D}
    (c : OrbitOuterCounitCone R (nativeOrbitDiagram F) ε q) (hc : IsLimitDiagram c.target) :
    ∃ h : SSet.Homotopy (orbitFactorizationDiagram R (nativeOrbitDiagram F))
        (orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F)),
      (∀ a, homMk (homEdge (homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)) a) ≫
        homMk (homEdge h a) = 𝟙 _) ∧
      ∃ H : simplicialLeftCone A[R] ⊗ (Δ[1] : SSet.{1}) ⟶ D,
        SSet.ι₀ ≫ H = c.target ∧
        (simplicialLeftConeDiagram.app A[R] ▷ (Δ[1] : SSet.{1})) ≫ H = h.h ∧
        IsEquivalenceCylinder H ∧ IsLimitDiagram (SSet.ι₁ ≫ H) ∧
        simplicialLeftConeDiagram.app A[R] ≫ SSet.ι₁ ≫ H =
          orbitFactorizationDiagram R (nativeOrbitRoundTripDiagram F) := by
  let n := homotopyPrecomp probes[R] (nativeOrbitCounitHomotopy F)
  have hn (a : A[R] _⦋0⦌) : IsIso (homMk (homEdge n a)) := by
    dsimp only [n]
    rw [SliceClassification.homEdge_homotopyPrecomp]
    exact isIso_nativeOrbitCounitHomotopy_component _ _
  obtain ⟨h, hh⟩ := SliceClassification.exists_homotopy_inverse n hn
  have hi : IsEquivalenceCylinder h.h := (isEquivalenceCylinder_iff h.h).2 fun a ↦ by
    have := hn a
    have hcomp : IsIso (homMk (homEdge n a) ≫ homMk (homEdge h a)) := by
      rw [hh a]
      infer_instance
    have hinv : IsIso (homMk (homEdge h a)) := IsIso.of_isIso_comp_left (homMk (homEdge n a))
      (homMk (homEdge h a))
    have he : (homEdge h a).edge = cylinderEdge h.h a := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SliceClassification.homEdge_yoneda, cylinderEdge, Equiv.symm_apply_apply]
    exact isIso_homMk_of_edge_eq _ _ he hinv
  let i := simplicialLeftConeDiagram.app A[R]
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨H, h₀, hB, hInv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono i c.target h.h
      (h.h₀.trans c.target_base.symm) ((isIso_homMk_iff_nonempty_invStruct _).1 hi)
  have hIso : IsEquivalenceCylinder H := (isIso_homMk_iff_nonempty_invStruct _).2 hInv
  refine ⟨h, hh, H, h₀, hB, hIso, (isLimitDiagram_iff_of_equivalenceCylinder H hIso).1
    (h₀.symm ▸ hc), ?_⟩
  rw [← SSet.ι₁_comp_assoc, hB, h.h₁]

end

end HigherToposTheory.WielandProfiniteSite
