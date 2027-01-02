module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping

import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping

import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Adjunctions in the enriched homotopy category

[HTT Proposition 5.2.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=362)
uses the image of an actual unit transformation in the enrichment of coherent realization.
The universal map applies the right functor on homs and precomposes with the unit.
Enriched composition and functoriality give naturality in the target object, and the
unit naturality equation gives naturality in the source object. Thus inverting the
universal maps gives the natural isomorphism of enriched Homs.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap vertex vertex_map)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "hVertex" => SimplicialMap.homotopyEnrichmentVertex
local notation "hF" => SimplicialMap.homotopyEnrichedFunctor

variable {X Y : SSet.{u}}

/-- The geometric localization of the actual right mapping space, compared with the
corresponding enriched hom of coherent realization. -/
def rightMappingSpaceHomotopyIso [X.Quasicategory] (x y : X _⦋0⦌) :
    (Q).obj (RM x y) ≅ (hVertex X x ⟶[H] hVertex X y) := by
  let p := coherentRightMappingProjection.app (RM x y)
  letI : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence (RM x y))
  letI := isIso_rightMappingSpaceHomotopyComparison x y
  exact (asIso ((Q).map p)).symm ≪≫ asIso (rightMappingSpaceHomotopyComparison x y)

@[reassoc]
private theorem rightMappingSpaceHomotopyIso_fac [X.Quasicategory] (x y : X _⦋0⦌) :
    (Q).map (coherentRightMappingProjection.app (RM x y)) ≫ (rightMappingSpaceHomotopyIso x y).hom =
      rightMappingSpaceHomotopyComparison x y := by
  simp [rightMappingSpaceHomotopyIso]

/-- The action of a simplicial functor on its actual geometric Hom, with specified endpoint labels. -/
@[expose]
def homotopyHomMap (f : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    (hVertex X x ⟶[H] hVertex X y) ⟶ (hVertex Y x' ⟶[H] hVertex Y y') :=
  (Q).map (realizedHomMap R rv f hx hy)

set_option backward.isDefEq.respectTransparency false in
/-- The right mapping-space comparison commutes with the actual action of a functor. -/
@[reassoc]
theorem rightMappingSpaceHomotopyIso_naturality [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    (Q).map (RMMap f x y) ≫
        (rightMappingSpaceHomotopyIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (rightMappingSpaceHomotopyIso x y).hom ≫ homotopyHomMap f (x := x) (y := y) rfl rfl := by
  let p := coherentRightMappingProjection.app (RM x y)
  let m := RMMap f x y
  let : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence (RM x y))
  apply (cancel_epi ((Q).map p)).1
  have h : rightMappingRealization.map m ≫ coherentRightMappingProjection.app
      (RM (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) = p ≫ m := coherentRightMappingProjection.naturality m
  change (Q).map p ≫ (Q).map m ≫ _ = _
  rw [← (Q).map_comp_assoc, ← h, (Q).map_comp, Category.assoc, rightMappingSpaceHomotopyIso_fac]
  change _ = (Q).map (coherentRightMappingProjection.app (RM x y)) ≫
    (rightMappingSpaceHomotopyIso x y).hom ≫ _
  rw [rightMappingSpaceHomotopyIso_fac_assoc]
  exact rightMappingSpaceHomotopyComparison_naturality f x y

private theorem homotopyHomMap_comp {Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : f ≫ g = h) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌} {a b : Z _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y')
    (ha : g.app (op ⦋0⦌) x' = a) (hb : g.app (op ⦋0⦌) y' = b)
    (hxa : h.app (op ⦋0⦌) x = a) (hyb : h.app (op ⦋0⦌) y = b) :
    homotopyHomMap f hx hy ≫ homotopyHomMap g ha hb = homotopyHomMap h hxa hyb := by
  unfold homotopyHomMap
  rw [← Functor.map_comp]
  exact congrArg (Q).map (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_comp
    R rv w hx hy ha hb hxa hyb)

private theorem coherentRealization_op_vertex (x : X _⦋0⦌) :
    (NativeCoherentOpposite.coherentRealizationOpIso.hom.app X).obj
        (vertex R rv (SSet.opObjEquiv.symm x)) = op (vertex R rv x) := by
  let P := (Δ[0] : SSet.{u})
  let t : P _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let g : P ⟶ X := SSet.const x
  let t' : P.op _⦋0⦌ := SSet.opObjEquiv.symm t
  have hg : g.app (op ⦋0⦌) t = x := by
    have h := SSet.yonedaEquiv_comp (SSet.const (X := P) t) g
    simpa only [g, SSet.comp_const, SSet.yonedaEquiv_const] using h.symm
  have hgop : (SSet.opFunctor.map g).app (op ⦋0⦌) t' = SSet.opObjEquiv.symm x := hg
  have ht : (NativeCoherentOpposite.coherentRealizationOpIso.hom.app P).obj
      (vertex R rv t') = op (vertex R rv t) := by
    apply Opposite.unop_injective
    obtain ⟨w, hw⟩ := coherentRealization_vertex_surjective P
      ((NativeCoherentOpposite.coherentRealizationOpIso.hom.app P).obj (vertex R rv t')).unop
    have hwt : w = t := SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact hw.symm.trans (congrArg (vertex R rv) hwt)
  have h := congrArg (fun F : (R).obj P.op ⟶ NativeCoherentOpposite.O ((R).obj X) ↦ F.obj (vertex R rv t'))
    (NativeCoherentOpposite.coherentRealizationOpIso.hom.naturality g)
  change (NativeCoherentOpposite.coherentRealizationOpIso.hom.app X).obj
      (((R).map (SSet.opFunctor.map g)).obj (vertex R rv t')) =
    op (((R).map g).obj ((NativeCoherentOpposite.coherentRealizationOpIso.hom.app P).obj (vertex R rv t')).unop) at h
  rw [vertex_map R rv, hgop, ht] at h
  exact h.trans (congrArg op ((vertex_map R rv g t).trans (congrArg (vertex R rv) hg)))

/-- Opposite coherent realization identifies the geometric hom with the hom in reverse order. -/
def geometricHomOppositeIso (x y : X _⦋0⦌) :
    (hVertex X.op (SSet.opObjEquiv.symm y) ⟶[H] hVertex X.op (SSet.opObjEquiv.symm x)) ≅
      (hVertex X x ⟶[H] hVertex X y) := by
  let E := NativeCoherentOpposite.coherentRealizationOpIso.app X
  let I := E.hom.map (vertex R rv (SSet.opObjEquiv.symm y)) (vertex R rv (SSet.opObjEquiv.symm x))
  letI : IsIso I := EndpointChain.homMap_isIso E _ _
  exact (Q).mapIso (asIso I ≪≫ eqToIso (congrArg₂ (fun a b : NativeCoherentOpposite.O ((R).obj X) ↦
    a ⟶[SSet.{u}] b) (coherentRealization_op_vertex y) (coherentRealization_op_vertex x)))

private abbrev coherentOppositeHomMap (x y : X _⦋0⦌) :
    realizedHom R rv (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ⟶ realizedHom R rv x y :=
  LeanFormalizations.Quasicategories.RightMappingComparison.homMap
    (NativeCoherentOpposite.coherentRealizationOpIso.hom.app X)
      (coherentRealization_op_vertex y) (coherentRealization_op_vertex x)

private theorem geometricHomOppositeIso_hom (x y : X _⦋0⦌) :
    (geometricHomOppositeIso x y).hom = (Q).map (coherentOppositeHomMap x y) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Passing to the opposite hom intertwines the geometric hom maps of the given functor. -/
@[reassoc]
theorem geometricHomOppositeIso_naturality (f : X ⟶ Y) (x y : X _⦋0⦌) :
    homotopyHomMap (SSet.opFunctor.map f) (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x)
      (x' := SSet.opObjEquiv.symm (f.app (op ⦋0⦌) y)) (y' := SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))
      rfl rfl ≫ (geometricHomOppositeIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (geometricHomOppositeIso x y).hom ≫ homotopyHomMap f (x := x) (y := y) rfl rfl := by
  rw [homotopyHomMap, homotopyHomMap, geometricHomOppositeIso_hom, geometricHomOppositeIso_hom,
    ← (Q).map_comp, ← (Q).map_comp]
  apply congrArg (Q).map
  let E := NativeCoherentOpposite.coherentRealizationOpIso
  let F := (R).map (SSet.opFunctor.map f)
  let G := NativeCoherentOpposite.opHom ((R).map f)
  let a : (R).obj X.op := vertex R rv (SSet.opObjEquiv.symm y)
  let b : (R).obj X.op := vertex R rv (SSet.opObjEquiv.symm x)
  let a' : (R).obj Y.op := vertex R rv (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) y))
  let b' : (R).obj Y.op := vertex R rv (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))
  have u : F.obj a = a' := vertex_map R rv (SSet.opFunctor.map f) _
  have w : F.obj b = b' := vertex_map R rv (SSet.opFunctor.map f) _
  let c : NativeCoherentOpposite.O ((R).obj Y) := op (vertex R rv (f.app (op ⦋0⦌) y))
  let d : NativeCoherentOpposite.O ((R).obj Y) := op (vertex R rv (f.app (op ⦋0⦌) x))
  have hc : (E.hom.app Y).obj a' = c := coherentRealization_op_vertex _
  have hd : (E.hom.app Y).obj b' = d := coherentRealization_op_vertex _
  have hs : G.obj (op (vertex R rv y)) = c := congrArg op (vertex_map R rv f y)
  have ht : G.obj (op (vertex R rv x)) = d := congrArg op (vertex_map R rv f x)
  have he : F.comp SSet.{u} (E.hom.app Y) = (E.hom.app X).comp SSet.{u} G := E.hom.naturality f
  let homMap := @LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  change homMap F u w ≫ homMap (E.hom.app Y) hc hd =
    homMap (E.hom.app X) (coherentRealization_op_vertex y) (coherentRealization_op_vertex x) ≫ homMap G hs ht
  have hl : ((E.hom.app X).comp SSet.{u} G).obj a = c :=
    (congrArg G.obj (coherentRealization_op_vertex y)).trans hs
  have hr : ((E.hom.app X).comp SSet.{u} G).obj b = d :=
    (congrArg G.obj (coherentRealization_op_vertex x)).trans ht
  exact (LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp he u w hc hd hl hr).trans
    (LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp rfl
      (coherentRealization_op_vertex y) (coherentRealization_op_vertex x) hs ht hl hr).symm

set_option backward.isDefEq.respectTransparency false in
/-- Opposite preserves geometric full faithfulness of an arbitrary simplicial map,
reversing the two geometric hom endpoints. -/
theorem SimplicialMap.isFullyFaithful_opFunctor_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful (opFunctor.map f) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory.{u}] at hf ⊢
  intro a b
  obtain ⟨a, rfl⟩ := (opObjEquiv (X := A)).symm.surjective a
  obtain ⟨b, rfl⟩ := (opObjEquiv (X := A)).symm.surjective b
  let m := homotopyHomMap (opFunctor.map f)
    (x := opObjEquiv.symm a) (y := opObjEquiv.symm b)
    (x' := opObjEquiv.symm (f.app _ a)) (y' := opObjEquiv.symm (f.app _ b)) rfl rfl
  let j := (geometricHomOppositeIso (f.app _ b) (f.app _ a)).hom
  have : IsIso (homotopyHomMap f (x := b) (y := a) rfl rfl) := hf b a
  have : IsIso (m ≫ j) := by
    have he : m ≫ j = (geometricHomOppositeIso b a).hom ≫ homotopyHomMap f rfl rfl :=
      geometricHomOppositeIso_naturality f b a
    exact he.symm ▸ (inferInstance : IsIso
      ((geometricHomOppositeIso b a).hom ≫ homotopyHomMap f rfl rfl))
  exact IsIso.of_isIso_comp_right m j

/-- Localizing simplicial Homs commutes with enriched opposition. -/
private def localizedOpposite (C : Type u) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor H (simplicialGeometricHomotopyEnrichment Cᵒᵖ)
      (simplicialGeometricHomotopyEnrichment C)ᵒᵖ where
  obj a := op a.unop
  map _ _ := 𝟙 _
  map_id a := Category.comp_id _
  map_comp a b c := by
    change Cᵒᵖ at a b c
    let A := b.unop ⟶[SSet.{u}] a.unop
    let B := c.unop ⟶[SSet.{u}] b.unop
    change (Functor.LaxMonoidal.μ Q A B ≫ (Q).map (eComp SSet.{u} a b c)) ≫ 𝟙 _ =
      (𝟙 ((Q).obj A) ⊗ₘ 𝟙 ((Q).obj B)) ≫
        (β_ ((Q).obj A) ((Q).obj B)).hom ≫ Functor.LaxMonoidal.μ Q B A ≫
          (Q).map (eComp SSet.{u} c.unop b.unop a.unop)
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, eComp_op_eq SSet.{u} c b a,
      (Q).map_comp, ← Category.assoc (Functor.LaxMonoidal.μ Q A B), Functor.LaxBraided.braided,
      Category.assoc]

private def homotopyOppositeFunctor (X : SSet.{u}) :
    EnrichedFunctor H (SimplicialMap.homotopyEnrichment X.op) (SimplicialMap.homotopyEnrichment X)ᵒᵖ :=
  (simplicialGeometricHomotopyFunctor (NativeCoherentOpposite.coherentRealizationOpIso.hom.app X)).comp H
    (localizedOpposite ((R).obj X))

/-- Compose an enriched Hom on the left with a specified unit-shaped point. -/
def homotopyHomPrecompose {C : Type u} [EnrichedCategory H C] {a b : C}
    (p : 𝟙_ H ⟶ (a ⟶[H] b)) (c : C) : (b ⟶[H] c) ⟶ (a ⟶[H] c) :=
  eHomWhiskerRight H (ForgetEnrichment.homOf H p) (ForgetEnrichment.of H c)

/-- Compose an enriched Hom on the right with a specified unit-shaped point. -/
def homotopyHomPostcompose {C : Type u} [EnrichedCategory H C] (a : C) {b c : C}
    (p : 𝟙_ H ⟶ (b ⟶[H] c)) : (a ⟶[H] b) ⟶ (a ⟶[H] c) :=
  eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p)

private theorem homotopyHomPostcompose_op {C : Type u} [EnrichedCategory H C] {a b c : C}
    (p : 𝟙_ H ⟶ (a ⟶[H] b)) :
    homotopyHomPostcompose (op c) (b := op b) (c := op a) p = homotopyHomPrecompose p c := by
  change (ρ_ _).inv ≫ _ ◁ p ≫ eComp H (op c) (op b) (op a) =
    (λ_ _).inv ≫ p ▷ _ ≫ eComp H a b c
  rw [eComp_op_eq]
  let K := b ⟶[H] c
  change (ρ_ K).inv ≫ K ◁ p ≫ (β_ K (a ⟶[H] b)).hom ≫ eComp H a b c =
    (λ_ K).inv ≫ p ▷ K ≫ eComp H a b c
  rw [← id_tensorHom, BraidedCategory.braiding_naturality_assoc,
    tensorHom_id, rightUnitor_inv_braiding_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedOppositeHomMap (x y : X _⦋0⦌) :
    (geometricHomOppositeIso x y).hom = (homotopyOppositeFunctor X).map
        (hVertex X.op (SSet.opObjEquiv.symm y)) (hVertex X.op (SSet.opObjEquiv.symm x)) ≫
      eqToHom (congrArg₂ (fun a b : (SimplicialMap.homotopyEnrichment X)ᵒᵖ ↦ a ⟶[H] b)
        (coherentRealization_op_vertex y) (coherentRealization_op_vertex x)) := by
  rw [geometricHomOppositeIso_hom]
  unfold coherentOppositeHomMap LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  rw [(Q).map_comp, eqToHom_map]
  change _ = ((_ ≫ 𝟙 _) ≫ _)
  rw [Category.comp_id]
  rfl

private theorem normalizedHomPostcompose_naturality {C D : Type u}
    [EnrichedCategory H C] [EnrichedCategory H D] (F : EnrichedFunctor H C D)
    {a b c : C} {x y z : D} (hx : F.obj a = x) (hy : F.obj b = y) (hz : F.obj c = z)
    (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
    homotopyHomPostcompose a p ≫ F.map a c ≫ eqToHom (congrArg₂ (fun l r : D ↦ l ⟶[H] r) hx hz) =
      (F.map a b ≫ eqToHom (congrArg₂ (fun l r : D ↦ l ⟶[H] r) hx hy)) ≫
        homotopyHomPostcompose x ((p ≫ F.map b c) ≫ eqToHom (congrArg₂ (fun l r : D ↦ l ⟶[H] r) hy hz)) := by
  subst x y z
  have h := LeanFormalizations.Quasicategories.EnrichedEquivalence.map_postcomp F
    (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p)
  change homotopyHomPostcompose a p ≫ F.map a c =
    F.map a b ≫ homotopyHomPostcompose (F.obj a) (p ≫ F.map b c) at h
  simpa only [eqToHom_refl, Category.comp_id] using h

/-- Postcomposition in the opposite geometric enrichment is precomposition in the original. -/
theorem geometricHomOppositeIso_postcompose {a b c : X _⦋0⦌}
    (p : 𝟙_ H ⟶ (hVertex X.op (SSet.opObjEquiv.symm b) ⟶[H] hVertex X.op (SSet.opObjEquiv.symm a))) :
    homotopyHomPostcompose (hVertex X.op (SSet.opObjEquiv.symm c)) p ≫ (geometricHomOppositeIso a c).hom =
      (geometricHomOppositeIso b c).hom ≫ homotopyHomPrecompose (p ≫ (geometricHomOppositeIso a b).hom)
        (hVertex X c) := by
  rw [← homotopyHomPostcompose_op, normalizedOppositeHomMap, normalizedOppositeHomMap, normalizedOppositeHomMap]
  have h := normalizedHomPostcompose_naturality (homotopyOppositeFunctor X)
    (a := hVertex X.op (SSet.opObjEquiv.symm c))
    (coherentRealization_op_vertex c) (coherentRealization_op_vertex b) (coherentRealization_op_vertex a) p
  simp only [Category.assoc] at h ⊢
  exact h

private abbrev I : SSet.{u} := Δ[1]
private abbrev iVertex (i : Fin 2) : I.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i

private def isTerminal_geometricIntervalHom (i j : Fin 2) (h : i ≤ j) :
    IsTerminal (hVertex I.{u} (iVertex i) ⟶[H] hVertex I (iVertex j)) :=
  (isTerminalLocalizedObj Q simplicialGeometricWeakEquivalences
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex h)).ofIso
      (rightMappingSpaceHomotopyIso (iVertex i) (iVertex j))

private abbrev geometricIntervalPoint : 𝟙_ H ⟶ (hVertex I (iVertex 0) ⟶[H] hVertex I (iVertex 1)) :=
  (isTerminal_geometricIntervalHom 0 1 (by decide)).from _

/-- The point in the geometric Hom represented by an actual interval map. -/
def geometricIntervalEdgePoint (e : (Δ[1] : SSet.{u}) ⟶ X) {a b : X _⦋0⦌}
    (ha : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = a)
    (hb : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = b) :
    𝟙_ H ⟶ (hVertex X a ⟶[H] hVertex X b) :=
  geometricIntervalPoint ≫ homotopyHomMap e ha hb

private theorem geometricIntervalEdgePoint_comp (e : I.{u} ⟶ X) (f : X ⟶ Y) (d : I.{u} ⟶ Y)
    (w : e ≫ f = d) {a b : X _⦋0⦌} {c t : Y _⦋0⦌}
    (ha : e.app (op ⦋0⦌) (iVertex 0) = a) (hb : e.app (op ⦋0⦌) (iVertex 1) = b)
    (hc : f.app (op ⦋0⦌) a = c) (ht : f.app (op ⦋0⦌) b = t)
    (h₀ : d.app (op ⦋0⦌) (iVertex 0) = c) (h₁ : d.app (op ⦋0⦌) (iVertex 1) = t) :
    geometricIntervalEdgePoint e ha hb ≫ homotopyHomMap f hc ht = geometricIntervalEdgePoint d h₀ h₁ := by
  unfold geometricIntervalEdgePoint
  rw [Category.assoc, homotopyHomMap_comp e f d w ha hb hc ht h₀ h₁]

private theorem homotopyHomMap_normalize (f : X ⟶ Y) {x y : X _⦋0⦌} {a b : Y _⦋0⦌}
    (ha : f.app (op ⦋0⦌) x = a) (hb : f.app (op ⦋0⦌) y = b) :
    homotopyHomMap f ha hb = (hF f).map (hVertex X x) (hVertex X y) ≫ eqToHom
      (congrArg₂ (fun a b : SimplicialMap.homotopyEnrichment Y ↦ a ⟶[H] b)
        ((vertex_map R rv f x).trans (congrArg (hVertex Y) ha))
        ((vertex_map R rv f y).trans (congrArg (hVertex Y) hb))) := by
  unfold homotopyHomMap realizedHomMap LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  rw [(Q).map_comp, eqToHom_map]
  rfl

private theorem edgeYoneda_source {a b : X _⦋0⦌} (e : Edge a b) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iVertex 0) = a := by
  have h := congrArg SSet.yonedaEquiv (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero a))
  simpa only [SSet.stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h

private theorem edgeYoneda_target {a b : X _⦋0⦌} (e : Edge a b) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iVertex 1) = b := by
  have h := congrArg SSet.yonedaEquiv (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero b))
  simpa only [SSet.stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h

private theorem homotopyEnrichmentEdge_formula {a b : X _⦋0⦌} (e : Edge a b) :
    homotopyEnrichmentEdge e = geometricIntervalEdgePoint (SSet.yonedaEquiv.symm e.edge)
      (edgeYoneda_source e) (edgeYoneda_target e) := by
  unfold homotopyEnrichmentEdge hEdgePoint geometricIntervalEdgePoint
  have h : hIntervalPoint = geometricIntervalPoint := (isTerminal_geometricIntervalHom 0 1 (by decide)).hom_ext _ _
  rw [h]
  rfl

private theorem geometricHomOppositeIso_naturality_to (f : X ⟶ Y) {x y : X _⦋0⦌} {a b : Y _⦋0⦌}
    (ha : f.app (op ⦋0⦌) x = a) (hb : f.app (op ⦋0⦌) y = b) :
    homotopyHomMap (SSet.opFunctor.map f) (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x)
      (congrArg SSet.opObjEquiv.symm hb) (congrArg SSet.opObjEquiv.symm ha) ≫
        (geometricHomOppositeIso a b).hom = (geometricHomOppositeIso x y).hom ≫ homotopyHomMap f ha hb := by
  subst a b
  exact geometricHomOppositeIso_naturality f x y

private theorem reverseInterval_vertex (i : Fin 2) :
    ((SSet.stdSimplex.opIso ⦋1⦌ : (I.{u}).op ≅ I.{u}).inv).app (op ⦋0⦌) (iVertex i) =
      SSet.opObjEquiv.symm (iVertex i.rev) := by
  apply SSet.opObjEquiv.injective
  apply SSet.stdSimplex.obj₀Equiv.injective
  fin_cases i <;> decide

/-- Reversing a simplicial edge and reversing its coherent Hom gives the same point. -/
@[reassoc]
theorem geometricHomOppositeIso_edge {a b : X _⦋0⦌} (e : Edge a b) :
    homotopyEnrichmentEdge (opEdge e) ≫ (geometricHomOppositeIso a b).hom = homotopyEnrichmentEdge e := by
  let k := (SSet.stdSimplex.opIso ⦋1⦌ : (I.{u}).op ≅ I.{u}).inv
  let g := SSet.yonedaEquiv.symm e.edge
  let d := SSet.yonedaEquiv.symm (opEdge e).edge
  have h : k ≫ SSet.opFunctor.map g = d := by
    apply SSet.yonedaEquiv.injective
    dsimp only [k, g, d]
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, Equiv.apply_symm_apply,
      opEdge_edge, Equiv.apply_symm_apply]
  have h₀ : k.app (op ⦋0⦌) (iVertex 0) = SSet.opObjEquiv.symm (iVertex 1) := reverseInterval_vertex 0
  have h₁ : k.app (op ⦋0⦌) (iVertex 1) = SSet.opObjEquiv.symm (iVertex 0) := reverseInterval_vertex 1
  have ha : (SSet.opFunctor.map g).app (op ⦋0⦌) (SSet.opObjEquiv.symm (iVertex 0)) =
      SSet.opObjEquiv.symm a := edgeYoneda_source e
  have hb : (SSet.opFunctor.map g).app (op ⦋0⦌) (SSet.opObjEquiv.symm (iVertex 1)) =
      SSet.opObjEquiv.symm b := edgeYoneda_target e
  have hc : geometricIntervalEdgePoint k h₀ h₁ ≫
      (geometricHomOppositeIso (iVertex 0) (iVertex 1)).hom = geometricIntervalPoint :=
    (isTerminal_geometricIntervalHom 0 1 (by decide)).hom_ext _ _
  have hn : homotopyHomMap (SSet.opFunctor.map g) hb ha ≫ (geometricHomOppositeIso a b).hom =
      (geometricHomOppositeIso (iVertex 0) (iVertex 1)).hom ≫
        homotopyHomMap g (edgeYoneda_source e) (edgeYoneda_target e) := by
    exact geometricHomOppositeIso_naturality_to g (edgeYoneda_source e) (edgeYoneda_target e)
  rw [homotopyEnrichmentEdge_formula, homotopyEnrichmentEdge_formula]
  rw [← geometricIntervalEdgePoint_comp k (SSet.opFunctor.map g) d h h₀ h₁ hb ha
      (edgeYoneda_source (opEdge e)) (edgeYoneda_target (opEdge e)), Category.assoc,
    hn, ← Category.assoc, hc]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The comparison intertwines actual simplicial and enriched postcomposition by an edge. -/
@[reassoc]
theorem rightMappingSpaceHomotopyIso_postcompose [X.Quasicategory] (x : X _⦋0⦌) {y z : X _⦋0⦌}
    (e : Edge y z) :
    (Q).map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) ≫
        (rightMappingSpaceHomotopyIso x z).hom =
      (rightMappingSpaceHomotopyIso x y).hom ≫ homotopyHomPostcompose (hVertex X x) (homotopyEnrichmentEdge e) := by
  let p := coherentRightMappingProjection.app (RM x y)
  let m := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e
  let : IsIso ((Q).map p) := Localization.inverts Q simplicialGeometricWeakEquivalences p
    (coherentRightMappingProjection_geometricWeakEquivalence _)
  apply (cancel_epi ((Q).map p)).1
  have h : rightMappingRealization.map m ≫ coherentRightMappingProjection.app (RM x z) = p ≫ m :=
    coherentRightMappingProjection.naturality m
  change (Q).map p ≫ (Q).map m ≫ (rightMappingSpaceHomotopyIso x z).hom = _
  rw [← (Q).map_comp_assoc, ← h, (Q).map_comp, Category.assoc, rightMappingSpaceHomotopyIso_fac]
  change _ = (Q).map (coherentRightMappingProjection.app (RM x y)) ≫
      (rightMappingSpaceHomotopyIso x y).hom ≫ _
  rw [rightMappingSpaceHomotopyIso_fac_assoc]
  exact rightMappingSpaceHomotopyComparison_postcompose x e

section Unit

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- The actual enriched map given by applying the right functor and then precomposing
with the image of the unit. Its endpoints use the original vertices. -/
def AdjunctionUnitTransformation.geometricHomMap (η : AdjunctionUnitTransformation f g)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    (hVertex D (f.app (op ⦋0⦌) x) ⟶[H] hVertex D y) ⟶
      (hVertex C x ⟶[H] hVertex C (g.app (op ⦋0⦌) y)) :=
  homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
    homotopyHomPrecompose (homotopyEnrichmentEdge (η.component x)) (hVertex C (g.app (op ⦋0⦌) y))

/-- The enriched comparison applies the right functor and then precomposes with
the enriched image of the original unit edge. -/
theorem AdjunctionUnitTransformation.geometricHomMap_eq (η : AdjunctionUnitTransformation f g)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    η.geometricHomMap x y = homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge (η.component x))
        (hVertex C (g.app (op ⦋0⦌) y)) := by
  rw [AdjunctionUnitTransformation.geometricHomMap]

variable [C.Quasicategory] [D.Quasicategory]

local instance (A : SSet.{u}) [A.Quasicategory] : A.op.Quasicategory :=
  LeanFormalizations.Quasicategories.quasicategory_op

set_option backward.isDefEq.respectTransparency false in
/-- The two mapping-space models identify the original unit comparison with the
actual enriched Hom map through the canonical opposite Hom isomorphisms. -/
theorem AdjunctionUnitTransformation.mappingSpaceComparison_geometricHomMap
    (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    (Q).map (η.mappingSpaceComparison x y) ≫
      (rightMappingSpaceHomotopyIso (SSet.opObjEquiv.symm (g.app (op ⦋0⦌) y))
        (SSet.opObjEquiv.symm x)).hom ≫
        (geometricHomOppositeIso x (g.app (op ⦋0⦌) y)).hom =
      ((rightMappingSpaceHomotopyIso (SSet.opObjEquiv.symm y)
        (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))).hom ≫
        (geometricHomOppositeIso (f.app (op ⦋0⦌) x) y).hom) ≫ η.geometricHomMap x y := by
  let fy := f.app (op ⦋0⦌) x
  let gy := g.app (op ⦋0⦌) y
  let gfy := g.app (op ⦋0⦌) fy
  let e := η.component x
  let yp : D.op _⦋0⦌ := SSet.opObjEquiv.symm y
  let fyp : D.op _⦋0⦌ := SSet.opObjEquiv.symm fy
  let gyp : C.op _⦋0⦌ := SSet.opObjEquiv.symm gy
  let gfyp : C.op _⦋0⦌ := SSet.opObjEquiv.symm gfy
  let xp : C.op _⦋0⦌ := SSet.opObjEquiv.symm x
  change (Q).map (RMMap (SSet.opFunctor.map g) yp fyp ≫
      LeanFormalizations.Quasicategories.rightMappingSpacePostcompose gyp (opEdge e)) ≫
        (rightMappingSpaceHomotopyIso gyp xp).hom ≫ (geometricHomOppositeIso x gy).hom =
      ((rightMappingSpaceHomotopyIso yp fyp).hom ≫ (geometricHomOppositeIso fy y).hom) ≫
        η.geometricHomMap x y
  have hm : (Q).map (RMMap (SSet.opFunctor.map g) yp fyp) ≫ (rightMappingSpaceHomotopyIso gyp gfyp).hom =
      (rightMappingSpaceHomotopyIso yp fyp).hom ≫ homotopyHomMap (SSet.opFunctor.map g)
        (x := yp) (y := fyp) (x' := gyp) (y' := gfyp) rfl rfl :=
    rightMappingSpaceHomotopyIso_naturality (SSet.opFunctor.map g) yp fyp
  have hop : homotopyHomMap (SSet.opFunctor.map g) (x := yp) (y := fyp) (x' := gyp) (y' := gfyp) rfl rfl ≫
      (geometricHomOppositeIso gfy gy).hom = (geometricHomOppositeIso fy y).hom ≫
        homotopyHomMap g (x := fy) (y := y) (x' := gfy) (y' := gy) rfl rfl :=
    geometricHomOppositeIso_naturality g fy y
  rw [(Q).map_comp, Category.assoc, rightMappingSpaceHomotopyIso_postcompose_assoc]
  change (Q).map (RMMap (SSet.opFunctor.map g) yp fyp) ≫ (rightMappingSpaceHomotopyIso gyp gfyp).hom ≫
      homotopyHomPostcompose (hVertex C.op gyp) (homotopyEnrichmentEdge (opEdge e)) ≫
        (geometricHomOppositeIso x gy).hom = _
  rw [reassoc_of% hm, geometricHomOppositeIso_postcompose, geometricHomOppositeIso_edge, reassoc_of% hop]
  simp only [AdjunctionUnitTransformation.geometricHomMap_eq, Category.assoc, fy, gy, e]

set_option backward.isDefEq.respectTransparency false in
/-- The unit criterion transfers to the actual enriched Hom. -/
theorem AdjunctionUnitTransformation.isIso_geometricHomMap (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (x : C _⦋0⦌) (y : D _⦋0⦌) : IsIso (η.geometricHomMap x y) := by
  let fy := f.app (op ⦋0⦌) x
  let gy := g.app (op ⦋0⦌) y
  let m := η.mappingSpaceComparison x y
  let L := rightMappingSpaceHomotopyIso (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm fy) ≪≫
    geometricHomOppositeIso fy y
  let R' := rightMappingSpaceHomotopyIso (SSet.opObjEquiv.symm gy) (SSet.opObjEquiv.symm x) ≪≫
    geometricHomOppositeIso x gy
  have hMap : (Q).map m ≫ R'.hom = L.hom ≫ η.geometricHomMap x y :=
    η.mappingSpaceComparison_geometricHomMap x y
  let : IsIso (toKanHomotopyCategory.map m) := hη x y
  let : IsIso ((Q).map m) := Localization.inverts Q simplicialGeometricWeakEquivalences m
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).2 inferInstance)
  have : IsIso (L.hom ≫ η.geometricHomMap x y) := by
    rw [← hMap]
    infer_instance
  exact IsIso.of_isIso_comp_left L.hom _

end Unit

/-- An adjunction of functors enriched in the Book's homotopy category of spaces,
presented by the enriched unit and its universal Hom maps. -/
structure HomotopyEnrichedAdjunction {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    (F : EnrichedFunctor H A B) (G : EnrichedFunctor H B A) where
  /-- The unit at every object of the original H-enriched category. -/
  unit : ∀ a, 𝟙_ H ⟶ (a ⟶[H] G.obj (F.obj a))
  /-- Naturality in the base category of spaces, as an equality on the whole Hom object. -/
  naturality : ∀ a a', homotopyHomPostcompose a (unit a') =
    (F.map a a' ≫ G.map (F.obj a) (F.obj a')) ≫
      homotopyHomPrecompose (unit a) (G.obj (F.obj a'))
  /-- The enriched map induced by right functor followed by precomposition with the unit is universal. -/
  isIso_homMap : ∀ a b,
    IsIso (G.map (F.obj a) b ≫ homotopyHomPrecompose (unit a) (G.obj b))

/-- The unit gives the enriched adjunction isomorphism on actual Homs. -/
def HomotopyEnrichedAdjunction.homIso {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A} (w : HomotopyEnrichedAdjunction F G)
    (a : A) (b : B) : (F.obj a ⟶[H] b) ≅ (a ⟶[H] G.obj b) := by
  letI := w.isIso_homMap a b
  exact asIso (G.map (F.obj a) b ≫ homotopyHomPrecompose (w.unit a) (G.obj b))

@[simp]
theorem HomotopyEnrichedAdjunction.homIso_hom {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A} (w : HomotopyEnrichedAdjunction F G)
    (a : A) (b : B) :
    (w.homIso a b).hom = G.map (F.obj a) b ≫ homotopyHomPrecompose (w.unit a) (G.obj b) := by
  unfold HomotopyEnrichedAdjunction.homIso
  rfl

private theorem comp_homotopyHomPrecompose {C : Type u} [EnrichedCategory H C] {a b : C}
    (p : 𝟙_ H ⟶ (a ⟶[H] b)) (c d : C) :
    eComp H b c d ≫ homotopyHomPrecompose p d =
      homotopyHomPrecompose p c ▷ (c ⟶[H] d) ≫ eComp H a c d :=
  eComp_eHomWhiskerRight H (ForgetEnrichment.homOf H p)
    (ForgetEnrichment.of H c) (ForgetEnrichment.of H d)

private theorem homotopyHom_whisker_middle {C : Type u} [EnrichedCategory H C] (a : C)
    {b c : C} (p : 𝟙_ H ⟶ (b ⟶[H] c)) (d : C) :
    homotopyHomPostcompose a p ▷ (c ⟶[H] d) ≫ eComp H a c d =
      (a ⟶[H] b) ◁ homotopyHomPrecompose p d ≫ eComp H a b d := by
  change (((ρ_ _).inv ≫ _ ◁ p ≫ eComp H a b c) ▷ _) ≫ eComp H a c d =
    _ ◁ ((λ_ _).inv ≫ p ▷ _ ≫ eComp H b c d) ≫ eComp H a b d
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
    associator_naturality_middle_assoc, triangle_assoc_comp_right_inv_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Naturality of the enriched Hom isomorphism on the tensor for composition in the target. -/
theorem HomotopyEnrichedAdjunction.homIso_naturality_target
    {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A}
    (w : HomotopyEnrichedAdjunction F G) (a : A) (b b' : B) :
    eComp H (F.obj a) b b' ≫ (w.homIso a b').hom =
      ((w.homIso a b).hom ⊗ₘ G.map b b') ≫ eComp H a (G.obj b) (G.obj b') := by
  simp only [homIso_hom]
  rw [G.map_comp_assoc, comp_homotopyHomPrecompose, tensorHom_comp_whiskerRight_assoc]

/-- Naturality of the enriched Hom isomorphism on the tensor for composition in the source. -/
theorem HomotopyEnrichedAdjunction.homIso_naturality_source
    {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A}
    (w : HomotopyEnrichedAdjunction F G) (a a' : A) (b : B) :
    (F.map a a' ▷ (F.obj a' ⟶[H] b)) ≫ eComp H (F.obj a) (F.obj a') b ≫
        (w.homIso a b).hom =
      ((a ⟶[H] a') ◁ (w.homIso a' b).hom) ≫ eComp H a a' (G.obj b) := by
  simp only [homIso_hom]
  rw [G.map_comp_assoc, whiskerRight_comp_tensorHom_assoc,
    comp_homotopyHomPrecompose, tensorHom_comp_whiskerRight_assoc,
    ← w.naturality, tensorHom_def'_assoc, homotopyHom_whisker_middle,
    MonoidalCategory.whiskerLeft_comp_assoc]

private theorem hFunctor_vertex (f : X ⟶ Y) (x : X _⦋0⦌) :
    (hF f).obj (hVertex X x) = hVertex Y (f.app (op ⦋0⦌) x) := vertex_map R rv f x

private theorem hFunctor_comp {Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hF (f ≫ g) = (hF f).comp H (hF g) := by
  unfold SimplicialMap.homotopyEnrichedFunctor
  rw [(R).map_comp]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ ?_)
  simp only [EnrichedFunctor.comp_map]
  exact (Q).map_comp _ _

section Assemble

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

private theorem unitTargetVertex (x : C _⦋0⦌) :
    (hF g).obj ((hF f).obj (hVertex C x)) = hVertex C ((f ≫ g).app (op ⦋0⦌) x) :=
  (congrArg (hF g).obj (hFunctor_vertex f x)).trans (hFunctor_vertex g (f.app (op ⦋0⦌) x))

private def unitAtLabel (η : AdjunctionUnitTransformation f g)
    (x : C _⦋0⦌) (a : SimplicialMap.homotopyEnrichment C) (ha : hVertex C x = a) :
    𝟙_ H ⟶ (a ⟶[H] (hF g).obj ((hF f).obj a)) :=
  homotopyEnrichmentEdge (η.component x) ≫ eqToHom (congrArg₂
    (fun l r : SimplicialMap.homotopyEnrichment C ↦ l ⟶[H] r) ha
    ((unitTargetVertex (f := f) (g := g) x).symm.trans
      (congrArg (fun a ↦ (hF g).obj ((hF f).obj a)) ha)))

private theorem unitAtLabel_congr (η : AdjunctionUnitTransformation f g)
    {x y : C _⦋0⦌} {a : SimplicialMap.homotopyEnrichment C}
    (hx : hVertex C x = a) (hy : hVertex C y = a) (e : x = y) :
    unitAtLabel η x a hx = unitAtLabel η y a hy := by
  subst y
  rfl

/-- The image of the unit at an actual object of the coherent realization. -/
def AdjunctionUnitTransformation.enrichedComponent (η : AdjunctionUnitTransformation f g)
    (a : SimplicialMap.homotopyEnrichment C) : 𝟙_ H ⟶ (a ⟶[H] (hF g).obj ((hF f).obj a)) :=
  unitAtLabel η (coherentRealizationObjectsIso.hom.app C a) a
    (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app C) a)

private theorem enrichedComponent_vertex (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌) :
    η.enrichedComponent (hVertex C x) = unitAtLabel η x (hVertex C x) rfl := by
  unfold AdjunctionUnitTransformation.enrichedComponent
  apply unitAtLabel_congr
  exact ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app C) x

private theorem isIso_invariant_of_unitTransport {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    (F : EnrichedFunctor H A B) (G : EnrichedFunctor H B A) {a a' c : A} {b b' : B}
    (hf : F.obj a = b') (hg : G.obj b' = a') (hb : G.obj b = c) (e : 𝟙_ H ⟶ a ⟶[H] a') :
    IsIso (G.map (F.obj a) b ≫ homotopyHomPrecompose
        (e ≫ eqToHom (congrArg (fun z : A ↦ a ⟶[H] z) (hg.symm.trans (congrArg G.obj hf.symm)))) (G.obj b)) ↔
      IsIso ((G.map b' b ≫ eqToHom (congrArg₂ (fun y z : A ↦ y ⟶[H] z) hg hb)) ≫ homotopyHomPrecompose e c) := by
  subst b' a' c
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The image of a unit is universal on all objects of the actual coherent realization. -/
theorem AdjunctionUnitTransformation.isIso_enrichedComponentHomMap [C.Quasicategory] [D.Quasicategory]
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (a : SimplicialMap.homotopyEnrichment C) (b : SimplicialMap.homotopyEnrichment D) :
    IsIso ((hF g).map ((hF f).obj a) b ≫ homotopyHomPrecompose (η.enrichedComponent a) ((hF g).obj b)) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective C a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective D b
  rw [enrichedComponent_vertex, unitAtLabel]
  have hu := η.isIso_geometricHomMap hη x y
  rw [AdjunctionUnitTransformation.geometricHomMap_eq, homotopyHomMap_normalize] at hu
  exact (isIso_invariant_of_unitTransport (hF f) (hF g) (hFunctor_vertex f x)
    (hFunctor_vertex g (f.app (op ⦋0⦌) x)) (hFunctor_vertex g y) (homotopyEnrichmentEdge (η.component x))).2 hu

private theorem naturality_of_unitTransport {A : Type u} [EnrichedCategory H A] (T : EnrichedFunctor H A A)
    {a b c d : A} (ha : T.obj a = c) (hb : T.obj b = d)
    (u : 𝟙_ H ⟶ a ⟶[H] c) (w : 𝟙_ H ⟶ b ⟶[H] d)
    (h : homotopyHomPostcompose a w =
      (T.map a b ≫ eqToHom (congrArg₂ (fun x y : A ↦ x ⟶[H] y) ha hb)) ≫ homotopyHomPrecompose u d) :
    homotopyHomPostcompose a (w ≫ eqToHom (congrArg (fun z : A ↦ b ⟶[H] z) hb.symm)) =
      T.map a b ≫ homotopyHomPrecompose (u ≫ eqToHom (congrArg (fun z : A ↦ a ⟶[H] z) ha.symm)) (T.obj b) := by
  subst c d
  simpa only [eqToHom_refl, Category.comp_id] using h

private theorem enrichedMapTransport_congr {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    {F G : EnrichedFunctor H A B} (h : F = G) {a b : A} {c d : B}
    (hf : F.obj a = c) (hf' : F.obj b = d) (hg : G.obj a = c) (hg' : G.obj b = d) :
    F.map a b ≫ eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[H] y) hf hf') =
      G.map a b ≫ eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[H] y) hg hg') := by
  subst G
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedComponent_naturality_of_vertex (η : AdjunctionUnitTransformation f g)
    (hη : ∀ x y : C _⦋0⦌,
      homotopyHomPostcompose (hVertex C x) (homotopyEnrichmentEdge (η.component y)) =
        homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge (η.component x)) (hVertex C ((f ≫ g).app (op ⦋0⦌) y)))
    (a b : SimplicialMap.homotopyEnrichment C) :
    homotopyHomPostcompose a (η.enrichedComponent b) =
      ((hF f).map a b ≫ (hF g).map ((hF f).obj a) ((hF f).obj b)) ≫
        homotopyHomPrecompose (η.enrichedComponent a) ((hF g).obj ((hF f).obj b)) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective C a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective C b
  let T := (hF f).comp H (hF g)
  have ha := unitTargetVertex (f := f) (g := g) x
  have hb := unitTargetVertex (f := f) (g := g) y
  have w := hη x y
  rw [homotopyHomMap_normalize,
    enrichedMapTransport_congr (hFunctor_comp f g) (hFunctor_vertex (f ≫ g) x)
      (hFunctor_vertex (f ≫ g) y) ha hb] at w
  have h := naturality_of_unitTransport T ha hb (homotopyEnrichmentEdge (η.component x))
    (homotopyEnrichmentEdge (η.component y)) w
  rw [enrichedComponent_vertex, enrichedComponent_vertex]
  exact h

private theorem unit_cylinder_end_zero (C : SSet.{u}) :
    lift (𝟙 C) (SSet.const (iVertex 0) : C ⟶ I.{u}) = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [iVertex]

private theorem unit_cylinder_end_one (C : SSet.{u}) :
    lift (𝟙 C) (SSet.const (iVertex 1) : C ⟶ I.{u}) = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [iVertex]

/-- The unit induces naturality on the full Hom objects of the geometric enrichment. -/
theorem AdjunctionUnitTransformation.enrichedComponent_naturality (η : AdjunctionUnitTransformation f g)
    (a b : SimplicialMap.homotopyEnrichment C) :
    homotopyHomPostcompose a (η.enrichedComponent b) =
      ((hF f).map a b ≫ (hF g).map ((hF f).obj a) ((hF f).obj b)) ≫
        homotopyHomPrecompose (η.enrichedComponent a) ((hF g).obj ((hF f).obj b)) := by
  apply enrichedComponent_naturality_of_vertex η _ a b
  intro x y
  have h₀ : lift (𝟙 C) (SSet.const (iVertex 0) : C ⟶ I.{u}) ≫ η.h = 𝟙 C := by
    rw [unit_cylinder_end_zero, η.h₀]
  have h₁ : lift (𝟙 C) (SSet.const (iVertex 1) : C ⟶ I.{u}) ≫ η.h = f ≫ g := by
    rw [unit_cylinder_end_one, η.h₁]
  have h := homotopyEnrichment_cylinder_naturality η.h (𝟙 C) (f ≫ g) x y h₀ h₁
    (η.component x) (η.component y) (η.component_yoneda x).symm (η.component_yoneda y).symm
  change homotopyHomMap (𝟙 C) (x := x) (y := y) (x' := x) (y' := y) rfl rfl ≫
      homotopyHomPostcompose (hVertex C x) (homotopyEnrichmentEdge (η.component y)) =
    homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge (η.component x))
        (hVertex C ((f ≫ g).app (op ⦋0⦌) y)) at h
  have hid : homotopyHomMap (𝟙 C) (x := x) (y := y) (x' := x) (y' := y) rfl rfl = 𝟙 _ := by
    unfold homotopyHomMap
    rw [LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_id R rv rfl]
    exact (Q).map_id _
  rw [hid, Category.id_comp] at h
  exact h

/-- An actual unit transformation supplies the H-enriched adjunction of the induced functors. -/
def AdjunctionUnitTransformation.homotopyEnrichedAdjunction [C.Quasicategory] [D.Quasicategory]
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) : HomotopyEnrichedAdjunction (hF f) (hF g) where
  unit := η.enrichedComponent
  naturality := η.enrichedComponent_naturality
  isIso_homMap := η.isIso_enrichedComponentHomMap hη

/-- The induced adjunction uses the image of the given unit at each object. -/
@[simp]
theorem AdjunctionUnitTransformation.homotopyEnrichedAdjunction_unit [C.Quasicategory] [D.Quasicategory]
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (a : SimplicialMap.homotopyEnrichment C) :
    (η.homotopyEnrichedAdjunction hη).unit a = η.enrichedComponent a := by
  unfold AdjunctionUnitTransformation.homotopyEnrichedAdjunction
  rfl

/-- **HTT Proposition 5.2.2.9.** A pair of adjoint functors of quasicategories induces an
adjunction of the actual H-enriched homotopy categories. -/
theorem IsQuasicategoryLeftAdjoint.nonempty_homotopyEnrichedAdjunction [C.Quasicategory] [D.Quasicategory]
    (h : IsQuasicategoryLeftAdjoint f g) : Nonempty (HomotopyEnrichedAdjunction (hF f) (hF g)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  exact ⟨η.homotopyEnrichedAdjunction hη⟩

end Assemble

end

end HigherToposTheory
