module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.RightMappingSpaceEdgeBaseChange
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import all HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Representability of a Cartesian correspondence

[HTT Lemma 5.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=362)
(April 2017, printed pp. 344–345). The mapping objects of a correspondence
are the mixed homs of the enriched homotopy category of the original total
space. The source and target categories are the literal strict fibers.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_snd)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap homMap vertex_map)
open Functor.LaxMonoidal (ε)
open LeanFormalizations.Quasicategories (rightMappingSpaceMapTo
  rightMappingSpaceMapTo_homEquiv rightMappingSpaceVertexEquiv
  rightMappingSpaceEdgePoint rightMappingSpaceEdgePoint_edge)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "hC" => SimplicialMap.homotopyEnrichment
local notation "hF" => SimplicialMap.homotopyEnrichedFunctor
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "rms" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "rmap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

/-- Representation of the mixed homs of two enriched functors into a common
category, with enriched naturality in both variables. -/
structure MixedHomRepresentation {A B E : Type u} [EnrichedCategory H A]
    [EnrichedCategory H B] [EnrichedCategory H E] (i : EnrichedFunctor H A E)
    (j : EnrichedFunctor H B E) where
  /-- The representing enriched functor. -/
  functor : EnrichedFunctor H B A
  /-- The comparison from the represented hom to the mixed hom. -/
  homIso (a : A) (b : B) : (a ⟶[H] functor.obj b) ≅ (i.obj a ⟶[H] j.obj b)
  /-- Enriched naturality in the source variable. -/
  naturality_source (a a' : A) (b : B) :
    eComp H a a' (functor.obj b) ≫ (homIso a b).hom =
      (i.map a a' ⊗ₘ (homIso a' b).hom) ≫ eComp H (i.obj a) (i.obj a') (j.obj b)
  /-- Enriched naturality in the target variable. -/
  naturality_target (a : A) (b b' : B) :
    (𝟙 _ ⊗ₘ functor.map b b') ≫ eComp H a (functor.obj b) (functor.obj b') ≫
        (homIso a b').hom =
      ((homIso a b).hom ⊗ₘ j.map b b') ≫ eComp H (i.obj a) (j.obj b) (j.obj b')

/-- The inclusion of the literal final fiber into the total simplicial set. -/
abbrev correspondenceTargetInclusion {M : SSet.{u}} (p : M ⟶ Δ[1]) :
    correspondenceTargetFiber p ⟶ M := pullback.fst _ _

/-- The representation by an H-enriched functor of the actual mixed homs of a
correspondence. -/
abbrev CartesianCorrespondenceRepresentation {M : SSet.{u}} (p : M ⟶ Δ[1]) :=
  MixedHomRepresentation (hF (correspondenceSourceInclusion p)) (hF (correspondenceTargetInclusion p))

private abbrev pointHom {E : Type u} [EnrichedCategory H E] (x y : E) := 𝟙_ H ⟶ (x ⟶[H] y)

private def post {E : Type u} [EnrichedCategory H E] (a : E) {b c : E} (e : pointHom b c) :
    (a ⟶[H] b) ⟶ (a ⟶[H] c) :=
  eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H e)

private def pre {E : Type u} [EnrichedCategory H E] {a b : E} (e : pointHom a b) (c : E) :
    (b ⟶[H] c) ⟶ (a ⟶[H] c) :=
  eHomWhiskerRight H (ForgetEnrichment.homOf H e) (ForgetEnrichment.of H c)

private theorem eComp_post {E : Type u} [EnrichedCategory H E] (a b c d : E)
    (η : pointHom c d) :
    eComp H a b c ≫ post a η = ((a ⟶[H] b) ◁ post b η) ≫ eComp H a b d :=
  eComp_eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.of H b)
    (ForgetEnrichment.homOf H η)

private theorem eComp_pre {E : Type u} [EnrichedCategory H E] (a b c d : E)
    (η : pointHom a b) :
    eComp H b c d ≫ pre η d = (pre η c ▷ (c ⟶[H] d)) ≫ eComp H a c d :=
  eComp_eHomWhiskerRight H (ForgetEnrichment.homOf H η)
    (ForgetEnrichment.of H c) (ForgetEnrichment.of H d)

private theorem composedComparison_source {A B E : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    [EnrichedCategory H E] (i : EnrichedFunctor H A E) (j : EnrichedFunctor H B E)
    (g : EnrichedFunctor H B A) (η : ∀ b, pointHom (i.obj (g.obj b)) (j.obj b))
    (a a' : A) (b : B) :
    eComp H a a' (g.obj b) ≫ i.map a (g.obj b) ≫ post (i.obj a) (η b) =
      (i.map a a' ⊗ₘ (i.map a' (g.obj b) ≫ post (i.obj a') (η b))) ≫
        eComp H (i.obj a) (i.obj a') (j.obj b) := by
  rw [← Category.assoc, i.map_comp, Category.assoc, eComp_post,
    ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem middle_post_pre {E : Type u} [EnrichedCategory H E] (a b c d : E) (η : pointHom b c) :
    post a η ▷ (c ⟶[H] d) ≫ eComp H a c d =
      (a ⟶[H] b) ◁ pre η d ≫ eComp H a b d := by
  let A := (a ⟶[H] b)
  let C := (c ⟶[H] d)
  change ((ρ_ A).inv ≫ A ◁ η ≫ eComp H a b c) ▷ C ≫ eComp H a c d =
    A ◁ ((λ_ C).inv ≫ η ▷ C ≫ eComp H b c d) ≫ eComp H a b d
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, whiskerLeft_comp_assoc,
    whiskerLeft_comp_assoc, ← e_assoc H a b c d, ← Category.assoc (A ◁ (η ▷ C)),
    associator_inv_naturality_middle]
  simp only [Category.assoc, triangle_assoc_comp_left_inv_assoc]
  rfl

private theorem composedComparison_target {A B E : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    [EnrichedCategory H E] (i : EnrichedFunctor H A E) (j : EnrichedFunctor H B E)
    (g : EnrichedFunctor H B A) (η : ∀ b, pointHom (i.obj (g.obj b)) (j.obj b))
    (hη : ∀ b b', g.map b b' ≫ i.map (g.obj b) (g.obj b') ≫ post (i.obj (g.obj b)) (η b') =
      j.map b b' ≫ pre (η b) (j.obj b')) (a : A) (b b' : B) :
    (𝟙 _ ⊗ₘ g.map b b') ≫ eComp H a (g.obj b) (g.obj b') ≫
        i.map a (g.obj b') ≫ post (i.obj a) (η b') =
      ((i.map a (g.obj b) ≫ post (i.obj a) (η b)) ⊗ₘ j.map b b') ≫
        eComp H (i.obj a) (j.obj b) (j.obj b') := by
  rw [← Category.assoc (eComp H a (g.obj b) (g.obj b')), i.map_comp, Category.assoc, eComp_post]
  simp only [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [Category.assoc (g.map b b'), hη b b']
  nth_rw 1 [← Category.comp_id (i.map a (g.obj b))]
  rw [← tensorHom_comp_tensorHom_assoc, id_tensorHom, ← middle_post_pre]
  nth_rw 2 [← Category.comp_id (j.map b b')]
  rw [← tensorHom_comp_tensorHom_assoc, tensorHom_id]

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_eq_postIdentity {A B E : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    [EnrichedCategory H E] {i : EnrichedFunctor H A E} {j : EnrichedFunctor H B E}
    (R : MixedHomRepresentation i j) (a : A) (b : B) :
    (R.homIso a b).hom = i.map a (R.functor.obj b) ≫
      post (i.obj a) (eId H (R.functor.obj b) ≫ (R.homIso (R.functor.obj b) b).hom) := by
  let x := R.functor.obj b
  let T := (a ⟶[H] x)
  have h := congrArg (((ρ_ T).inv ≫ T ◁ eId H x) ≫ ·) (R.naturality_source a x b)
  have hid : (ρ_ T).inv ≫ T ◁ eId H x ≫ eComp H a x (R.functor.obj b) = 𝟙 T := e_comp_id H a x
  rw [Category.assoc, Category.assoc, reassoc_of% hid] at h
  rw [h]
  change _ = i.map a x ≫ (ρ_ _).inv ≫ _ ◁ (eId H x ≫ (R.homIso x b).hom) ≫
    eComp H (i.obj a) (i.obj x) (j.obj b)
  rw [rightUnitor_inv_naturality_assoc]
  simp only [tensorHom_def, whiskerLeft_comp_assoc, Category.assoc]
  rw [whisker_exchange_assoc (i.map a x) (eId H x)]

private abbrev vertexLabel {X : SSet.{u}} (a : hC X) : X _⦋0⦌ := coherentRealizationObjectsIso.hom.app X a

private theorem vertex_vertexLabel {X : SSet.{u}} (a : hC X) : vtx X (vertexLabel a) = a :=
  ConcreteCategory.congr_hom ((coherentRealizationObjectsIso.app X).hom_inv_id) a

private theorem hF_vertex {X Y : SSet.{u}} (f : X ⟶ Y) (a : X _⦋0⦌) :
    (hF f).obj (vtx X a) = vtx Y (f.app (op ⦋0⦌) a) :=
  vertex_map coherentRealization coherentRealizationObjectsIso f a

private theorem hF_map_vertex {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌)
    {x y : Y _⦋0⦌} (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y) :
    (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f hx hy) =
      (hF f).map (vtx X a) (vtx X b) ≫ eqToHom (congrArg₂ (fun a b : hC Y ↦ a ⟶[H] b)
        ((hF_vertex f a).trans (congrArg (vtx Y) hx))
        ((hF_vertex f b).trans (congrArg (vtx Y) hy))) := by
  unfold realizedHomMap homMap
  rw [Functor.map_comp, eqToHom_map]
  rfl

private def localizedVertex {X : SSet.{u}} (x : X _⦋0⦌) :
    𝟙_ H ⟶ (L).obj X :=
  ε L ≫ (L).map (SSet.const (X := 𝟙_ SSet.{u}) x)

private theorem localizedVertex_surjective (X : SSet.{u}) :
    Function.Surjective (localizedVertex (X := X)) := by
  intro q
  obtain ⟨q, rfl⟩ := (simplicialGeometricUnitPointEquiv X).surjective q
  obtain ⟨q, rfl⟩ := (localizedSimplexEquiv L ⦋0⦌ X).surjective q
  obtain ⟨x, rfl⟩ := π₀.mk_surjective q
  refine ⟨x, ?_⟩
  rw [localizedSimplexEquiv_mk]
  simp only [simplicialGeometricUnitPointEquiv, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom,
    Category.assoc, ← Functor.map_comp, SSet.comp_const, localizedVertex]

private theorem localizedVertex_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    localizedVertex (f.app (op ⦋0⦌) x) = localizedVertex x ≫ (L).map f := by
  rw [localizedVertex, localizedVertex, Category.assoc, ← Functor.map_comp, SSet.const_comp]

private instance isIso_localizedProjection (X : SSet.{u}) :
    IsIso ((L).map (coherentRightMappingProjection.app X)) :=
  Localization.inverts L simplicialGeometricWeakEquivalences _
    (coherentRightMappingProjection_geometricWeakEquivalence X)

private def mappingClassComparison {X : SSet.{u}} (x y : X _⦋0⦌) :
    (L).obj (rms x y) ⟶ (vtx X x ⟶[H] vtx X y) :=
  inv ((L).map (coherentRightMappingProjection.app (rms x y))) ≫ rightMappingSpaceHomotopyComparison x y

private instance isIso_mappingClassComparison {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    IsIso (mappingClassComparison x y) := by
  have := isIso_rightMappingSpaceHomotopyComparison x y
  unfold mappingClassComparison
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem mappingClassComparison_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    (L).map (rmap f x y) ≫
        mappingClassComparison (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      mappingClassComparison x y ≫
        (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f
          (x := x) (y := y) rfl rfl) := by
  have h : (L).map (coherentRightMappingProjection.app (rms x y)) ≫ (L).map (rmap f x y) =
      (L).map (rightMappingRealization.map (rmap f x y)) ≫
        (L).map (coherentRightMappingProjection.app (rms (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) := by
    simp only [← Functor.map_comp]
    exact congrArg (L).map (coherentRightMappingProjection.naturality (rmap f x y)).symm
  apply (cancel_epi ((L).map (coherentRightMappingProjection.app (rms x y)))).1
  unfold mappingClassComparison
  rw [← Category.assoc ((L).map (coherentRightMappingProjection.app (rms x y))), h]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  exact rightMappingSpaceHomotopyComparison_naturality f x y

private theorem rightPointMap_edge {X Y : SSet.{u}} (f : X ⟶ Y)
    (x y : X _⦋0⦌) {a b : Y _⦋0⦌} (ha : f.app (op ⦋0⦌) x = a) (hb : f.app (op ⦋0⦌) y = b)
    (v : (rms x y) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv a b
      ((rightMappingSpaceMapTo f x y ha hb).app (op ⦋0⦌) v)).edge =
        f.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y v).edge := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  change SSet.yonedaEquiv (e.inv ≫ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] a b
      (show Δ[0] ⟶ rms a b from
        SSet.yonedaEquiv.symm ((rightMappingSpaceMapTo f x y ha hb).app _ v))).val) =
    f.app _ (SSet.yonedaEquiv (e.inv ≫
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y (show Δ[0] ⟶ rms x y from SSet.yonedaEquiv.symm v)).val))
  rw [← SSet.yonedaEquiv_symm_comp, rightMappingSpaceMapTo_homEquiv,
    ← Category.assoc, SSet.yonedaEquiv_comp]

private abbrev iVertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem representedEdge_zero {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iVertex 0) = x := by
  have h := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
  simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using h

private theorem representedEdge_one {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iVertex 1) = y := by
  have h := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
  simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using h

private theorem localizedHomMap_eq {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)
    {a b : Y _⦋0⦌} (ha : f.app (op ⦋0⦌) x = a) (hb : f.app (op ⦋0⦌) y = b) :
    (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f ha hb) =
      (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f
        (x := x) (y := y) rfl rfl) ≫
      eqToHom (congrArg₂ (fun a b : hC Y ↦ a ⟶[H] b) (congrArg (vtx Y) ha) (congrArg (vtx Y) hb)) := by
  subst a b
  simp

private theorem mappingClassComparison_naturalityTo {X Y : SSet.{u}} (f : X ⟶ Y)
    (x y : X _⦋0⦌) {a b : Y _⦋0⦌}
    (ha : f.app (op ⦋0⦌) x = a) (hb : f.app (op ⦋0⦌) y = b) :
    (L).map (rightMappingSpaceMapTo f x y ha hb) ≫ mappingClassComparison a b =
      mappingClassComparison x y ≫
        (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f ha hb) := by
  subst a b
  simpa [rightMappingSpaceMapTo] using mappingClassComparison_naturality f x y

private theorem rightMappingSpaceEdgePoint_naturality {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X)
    {x y : X _⦋0⦌} (hx : f.app (op ⦋0⦌) (iVertex 0) = x) (hy : f.app (op ⦋0⦌) (iVertex 1) = y) :
    (rightMappingSpaceMapTo f (iVertex 0) (iVertex 1) hx hy).app (op ⦋0⦌)
      (rightMappingSpaceEdgePoint (𝟙 (Δ[1] : SSet.{u})) (x := iVertex 0) (y := iVertex 1) rfl rfl) =
        rightMappingSpaceEdgePoint f hx hy := by
  apply (rightMappingSpaceVertexEquiv _ _).injective
  apply Edge.ext
  rw [rightPointMap_edge, rightMappingSpaceEdgePoint_edge, rightMappingSpaceEdgePoint_edge,
    ← SSet.yonedaEquiv_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the coherent homotopy mapping object of a quasicategory
is the image of an actual edge with the specified endpoints. -/
theorem exists_homotopyEnrichmentEdge {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌)
    (η : 𝟙_ H ⟶ (vtx X x ⟶[H] vtx X y)) :
    ∃ (f : (Δ[1] : SSet.{u}) ⟶ X) (hx : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
      (hy : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y),
      SimplicialMap.homotopyEnrichmentEdge f ≫
        eqToHom (congrArg₂ (fun a b : hC X ↦ a ⟶[H] b) (congrArg (vtx X) hx) (congrArg (vtx X) hy)) = η := by
  obtain ⟨v, hv⟩ := localizedVertex_surjective _ (η ≫ inv (mappingClassComparison x y))
  let e := rightMappingSpaceVertexEquiv x y v
  let f := SSet.yonedaEquiv.symm e.edge
  let hx := representedEdge_zero e
  let hy := representedEdge_one e
  let w := rightMappingSpaceEdgePoint (𝟙 (Δ[1] : SSet.{u})) (x := iVertex 0) (y := iVertex 1) rfl rfl
  have hvw : (rightMappingSpaceMapTo f (iVertex 0) (iVertex 1) hx hy).app (op ⦋0⦌) w = v := by
    rw [rightMappingSpaceEdgePoint_naturality]
    apply (rightMappingSpaceVertexEquiv _ _).injective
    apply Edge.ext
    exact (rightMappingSpaceEdgePoint_edge f hx hy).trans (SSet.yonedaEquiv.apply_symm_apply e.edge)
  have hm := mappingClassComparison_naturalityTo f (iVertex 0) (iVertex 1) hx hy
  refine ⟨f, hx, hy, ?_⟩
  rw [SimplicialMap.homotopyEnrichmentEdge_eq f (localizedVertex w ≫ mappingClassComparison _ _),
    Category.assoc, Category.assoc, ← localizedHomMap_eq f _ _ hx hy, ← hm,
    ← Category.assoc, ← localizedVertex_naturality, hvw, hv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

private abbrev face := IntervalCorrespondence.intervalFace.{u}
private abbrev component := @IntervalCorrespondence.intervalEdge.{u}

private theorem fiberInclusion_base {M : SSet.{u}} (p : M ⟶ Δ[1]) (k : Fin 2) :
    (pullback.fst p (stdSimplex.δ k) : pullback p (stdSimplex.δ k) ⟶ M) ≫ p =
      SSet.const (stdSimplex.obj₀Equiv.symm k.rev) := by
  rw [pullback.condition]
  fin_cases k
  · change pullback.snd p (stdSimplex.δ (0 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1)
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · change pullback.snd p (stdSimplex.δ (1 : Fin 2)) ≫ stdSimplex.δ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0)
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- A Cartesian fibration over the walking arrow yields an actual diagram in its
strict zero fiber and a Cartesian cylinder to the inclusion of its strict one fiber. -/
theorem exists_cartesianCorrespondenceCylinder {M : SSet.{u}} (p : M ⟶ Δ[1])
    (hp : IsCartesianFibration p) :
    ∃ (g : correspondenceTargetFiber p ⟶ correspondenceSourceFiber p)
      (W : correspondenceTargetFiber p ⊗ (Δ[1] : SSet.{u}) ⟶ M),
      W ≫ p = snd _ _ ∧ IntervalCorrespondence.intervalFace _ 0 ≫ W = g ≫ correspondenceSourceInclusion p ∧
      IntervalCorrespondence.intervalFace _ 1 ≫ W = correspondenceTargetInclusion p ∧
      ∀ v : (correspondenceTargetFiber p) _⦋0⦌,
        IsCartesianEdge p (IntervalCorrespondence.intervalEdge v ≫ W) := by
  let D := correspondenceTargetFiber p
  let j := correspondenceTargetInclusion p
  let b := curry (snd D (Δ[1] : SSet.{u}))
  let t := curry (fst D (Δ[0] : SSet.{u}) ≫ j)
  have ht : t ≫ (ihom D).map p = stdSimplex.δ (0 : Fin 2) ≫ b := by
    apply uncurry_injective
    change uncurry (curry (fst D (Δ[0] : SSet.{u}) ≫ j) ≫ (ihom D).map p) =
      uncurry (stdSimplex.δ (0 : Fin 2) ≫ curry (snd D (Δ[1] : SSet.{u})))
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry,
      whiskerLeft_snd, Category.assoc, fiberInclusion_base p (0 : Fin 2)]
    simp only [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rfl
  obtain ⟨e, het, heb, hec⟩ := (isCartesianFibration_ihom_map hp D).2 b t ht
  let W := uncurry e
  have hw : W ≫ p = snd D (Δ[1] : SSet.{u}) := by
    rw [← uncurry_natural_right, heb]
    exact uncurry_curry _
  have hW₁ : D ◁ stdSimplex.δ (0 : Fin 2) ≫ W = fst D (Δ[0] : SSet.{u}) ≫ j := by
    rw [← uncurry_natural_left, het]
    exact uncurry_curry _
  have factor : D ◁ stdSimplex.δ (0 : Fin 2) = fst D (Δ[0] : SSet.{u}) ≫ face D 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [face]
    · simp [face, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have h₁ : face D 1 ≫ W = j := by
    let s := lift (𝟙 D) (SSet.stdSimplex.isTerminalObj₀.from D)
    have eq := congrArg (s ≫ ·) hW₁
    simpa only [factor, ← Category.assoc, s, lift_fst, Category.id_comp] using eq
  let g : D ⟶ correspondenceSourceFiber p := pullback.lift (face D 0 ≫ W)
    (SSet.stdSimplex.isTerminalObj₀.from D) (by
      rw [Category.assoc, hw, stdSimplex.δ_one_eq_const, SSet.comp_const]
      exact lift_snd _ _)
  refine ⟨g, W, hw, (pullback.lift_fst _ _ _).symm, h₁, fun v ↦ ?_⟩
  have h := (isCartesianEdge_ihom_map_iff hp D e).1 hec v
  rwa [comp_evalAtVertex] at h

private theorem baseEdge_eq_id_or_const (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    g = 𝟙 _ ∨ ∃ i : Fin 2, g = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
  stdSimplex_one_edge_eq_id_or_const g

private theorem targetFiberVertex_lift {M : SSet.{u}} (p : M ⟶ Δ[1])
    (y : (Δ[0] : SSet.{u}) ⟶ M) (hy : y ≫ p = stdSimplex.δ (0 : Fin 2)) :
    ∃ d : (correspondenceTargetFiber p) _⦋0⦌,
      (correspondenceTargetInclusion p).app (op ⦋0⦌) d = SSet.yonedaEquiv y := by
  let l : (Δ[0] : SSet.{u}) ⟶ correspondenceTargetFiber p :=
    pullback.lift y (𝟙 _) (by simpa using hy)
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)

/-- Cartesian lifts of the forward edge at the vertices of the literal final
fiber suffice for a Cartesian fibration over the standard interval. -/
theorem isCartesianFibration_iff_exists_forward_cartesianEdge {M : SSet.{u}}
    (p : M ⟶ Δ[1]) [InnerFibration p] :
    IsCartesianFibration p ↔ ∀ d : (correspondenceTargetFiber p) _⦋0⦌,
      ∃ (f : (Δ[1] : SSet.{u}) ⟶ M), f ≫ p = 𝟙 Δ[1] ∧
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (correspondenceTargetInclusion p).app (op ⦋0⦌) d ∧ IsCartesianEdge p f := by
  constructor
  · intro hp d
    let y : (Δ[0] : SSet.{u}) ⟶ M := SSet.const d ≫ correspondenceTargetInclusion p
    have hy : y ≫ p = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1] := by
      rw [Category.assoc, fiberInclusion_base p (0 : Fin 2), SSet.comp_const, Category.comp_id,
        stdSimplex.δ_zero_eq_const]
      rfl
    obtain ⟨f, hf, hp', hcart⟩ := hp.2 _ y hy
    refine ⟨f, hp', ?_, hcart⟩
    have h := congrArg SSet.yonedaEquiv hf
    simpa only [y, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] using h
  · intro h
    refine ⟨inferInstance, fun e y hy ↦ ?_⟩
    rcases baseEdge_eq_id_or_const e with rfl | ⟨k, rfl⟩
    · obtain ⟨d, hd⟩ := targetFiberVertex_lift p y (by simpa using hy)
      obtain ⟨f, hf, ht, hc⟩ := h d
      refine ⟨f, ?_, hf, hc⟩
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, ht, hd]
    · let v := SSet.yonedaEquiv y
      have hv : SSet.const v = y := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      refine ⟨SSet.const v, ?_, ?_, isPCartesianEdge_const p v⟩
      · rwa [SSet.comp_const]
      · rw [SSet.const_comp]
        have h' := congrArg SSet.yonedaEquiv (hy.trans (SSet.comp_const _ _))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'
        exact congrArg SSet.const h'

/-- Enriched representability by actual forward edges gives a Cartesian fibration.
Each test is performed on the mapping objects of the literal initial fiber. -/
theorem isCartesianFibration_of_exists_cartesianCorrespondencePostcompose {M : SSet.{u}}
    (p : M ⟶ Δ[1]) [InnerFibration p]
    (h : ∀ d : (correspondenceTargetFiber p) _⦋0⦌,
      ∃ (f : (Δ[1] : SSet.{u}) ⟶ M) (hf : f ≫ p = 𝟙 Δ[1]),
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (correspondenceTargetInclusion p).app (op ⦋0⦌) d ∧
        ∀ c, IsIso (cartesianCorrespondencePostcompose p f hf c)) :
    IsCartesianFibration p := by
  refine (isCartesianFibration_iff_exists_forward_cartesianEdge p).2 fun d ↦ ?_
  obtain ⟨f, hf, ht, hc⟩ := h d
  exact ⟨f, hf, ht, (isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose p f hf).2 hc⟩

private abbrev homEq {E : Type u} [EnrichedCategory H E] {a b c d : E} (h : a = c) (k : b = d) :
    (a ⟶[H] b) ⟶ (c ⟶[H] d) :=
  eqToHom (congrArg₂ (fun a b : E ↦ a ⟶[H] b) h k)

private theorem post_transport {E : Type u} [EnrichedCategory H E] {a b c a' b' c' : E}
    (ha : a = a') (hb : b = b') (hc : c = c') (η : pointHom b c) :
    homEq ha.symm hb.symm ≫ post a η ≫ homEq ha hc =
      post a' (η ≫ homEq hb hc) := by
  subst a' b' c'
  simp [homEq]

private theorem compare_enriched_postcompose {M : SSet.{u}} (p : M ⟶ Δ[1])
    (f : (Δ[1] : SSet.{u}) ⟶ M) (hf : f ≫ p = 𝟙 Δ[1])
    (a : (correspondenceSourceFiber p) _⦋0⦌) {b : hC (correspondenceSourceFiber p)} {z : hC M}
    (hb : vtx (correspondenceSourceFiber p) (correspondenceSourceVertex p f hf) = b)
    (hz : vtx M (f.app (op ⦋0⦌) (iVertex 1)) = z)
    (η : pointHom ((hF (correspondenceSourceInclusion p)).obj b) z)
    (hη : SimplicialMap.homotopyEnrichmentEdge f ≫ homEq
      ((congrArg (vtx M) (correspondenceSourceVertex_inclusion p f hf).symm).trans
        ((hF_vertex (correspondenceSourceInclusion p) (correspondenceSourceVertex p f hf)).symm.trans
          (congrArg (hF (correspondenceSourceInclusion p)).obj hb))) hz = η) :
    IsIso (cartesianCorrespondencePostcompose p f hf a) ↔
      IsIso ((hF (correspondenceSourceInclusion p)).map (vtx (correspondenceSourceFiber p) a) b ≫
        post ((hF (correspondenceSourceInclusion p)).obj (vtx (correspondenceSourceFiber p) a)) η) := by
  subst b
  let i := correspondenceSourceInclusion p
  let X := correspondenceSourceFiber p
  let b := correspondenceSourceVertex p f hf
  let ha := (hF_vertex i a).symm
  let hb := ((hF_vertex i b).trans (congrArg (vtx M) (correspondenceSourceVertex_inclusion p f hf))).symm
  have test := post_transport ha hb hz (SimplicialMap.homotopyEnrichmentEdge f)
  have he : cartesianCorrespondencePostcompose p f hf a ≫ homEq ha hz =
      (hF i).map (vtx X a) (vtx X b) ≫ post ((hF i).obj (vtx X a)) η := by
    rw [cartesianCorrespondencePostcompose_eq,
      hF_map_vertex i a b rfl (correspondenceSourceVertex_inclusion p f hf)]
    change ((_ ≫ homEq ha.symm hb.symm) ≫ post _ _) ≫ homEq ha hz = _
    simp only [Category.assoc, test, hη]
    rfl
  rw [← he, isIso_comp_right_iff]

private theorem sourceInclusion_injective {M : SSet.{u}} (p : M ⟶ Δ[1]) :
    Function.Injective ((correspondenceSourceInclusion p).app (op ⦋0⦌)) := by
  let : Mono (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  exact (mono_iff_injective _).1 inferInstance

private theorem edge_over_id_of_endpoints {M : SSet.{u}} (p : M ⟶ Δ[1])
    (f : (Δ[1] : SSet.{u}) ⟶ M) (c : (correspondenceSourceFiber p) _⦋0⦌)
    (d : (correspondenceTargetFiber p) _⦋0⦌)
    (hc : f.app (op ⦋0⦌) (iVertex 0) = (correspondenceSourceInclusion p).app (op ⦋0⦌) c)
    (hd : f.app (op ⦋0⦌) (iVertex 1) = (correspondenceTargetInclusion p).app (op ⦋0⦌) d) :
    f ≫ p = 𝟙 Δ[1] := by
  rcases baseEdge_eq_id_or_const (f ≫ p) with hs | ⟨k, hk⟩
  · exact hs
  · have h₀ : (f ≫ p).app (op ⦋0⦌) (iVertex 0) = iVertex 0 := by
      change p.app _ (f.app _ _) = _
      rw [hc]
      exact ConcreteCategory.congr_hom (congr_app (fiberInclusion_base p (1 : Fin 2)) (op ⦋0⦌)) c
    have h₁ : (f ≫ p).app (op ⦋0⦌) (iVertex 1) = iVertex 1 := by
      change p.app _ (f.app _ _) = _
      rw [hd]
      exact ConcreteCategory.congr_hom (congr_app (fiberInclusion_base p (0 : Fin 2)) (op ⦋0⦌)) d
    rw [hk] at h₀ h₁
    have impossible := stdSimplex.obj₀Equiv.symm.injective (h₀.symm.trans h₁)
    exact (by decide : (0 : Fin 2) ≠ 1) impossible |>.elim

set_option backward.isDefEq.respectTransparency false in
/-- The representing enriched functor detects a Cartesian fibration on the
original interval projection. The class of the representing identity
gives an actual Cartesian edge at each vertex of the final fiber. -/
theorem isCartesianFibration_of_cartesianCorrespondenceRepresentation {M : SSet.{u}}
    (p : M ⟶ Δ[1]) [InnerFibration p] (R : CartesianCorrespondenceRepresentation p) :
    IsCartesianFibration p := by
  let C := correspondenceSourceFiber p
  let D := correspondenceTargetFiber p
  let i := correspondenceSourceInclusion p
  let j := correspondenceTargetInclusion p
  have : M.Quasicategory := quasicategory_of_innerFibration p
  refine isCartesianFibration_of_exists_cartesianCorrespondencePostcompose p fun d ↦ ?_
  let b := vtx D d
  let a := R.functor.obj b
  let c := vertexLabel a
  let x := i.app (op ⦋0⦌) c
  let y := j.app (op ⦋0⦌) d
  let η : pointHom ((hF i).obj a) ((hF j).obj b) := eId H a ≫ (R.homIso a b).hom
  let hx : (hF i).obj a = vtx M x :=
    (congrArg (hF i).obj (vertex_vertexLabel a).symm).trans (hF_vertex i c)
  let hy : (hF j).obj b = vtx M y := hF_vertex j d
  obtain ⟨f, hf₀, hf₁, hfη⟩ := exists_homotopyEnrichmentEdge x y (η ≫ homEq hx hy)
  have hf := edge_over_id_of_endpoints p f c d hf₀ hf₁
  have hc : correspondenceSourceVertex p f hf = c := sourceInclusion_injective p
    ((correspondenceSourceVertex_inclusion p f hf).trans hf₀)
  have hη : SimplicialMap.homotopyEnrichmentEdge f ≫
      homEq ((congrArg (vtx M) hf₀).trans hx.symm) ((congrArg (vtx M) hf₁).trans hy.symm) = η := by
    have heq : homEq ((congrArg (vtx M) hf₀).trans hx.symm)
        ((congrArg (vtx M) hf₁).trans hy.symm) =
        homEq (congrArg (vtx M) hf₀) (congrArg (vtx M) hf₁) ≫ homEq hx.symm hy.symm := by
      simp only [homEq, eqToHom_trans]
    rw [heq, ← Category.assoc]
    rw [hfη, Category.assoc]
    simp only [homEq, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ⟨f, hf, hf₁, fun u ↦ ?_⟩
  have h₀ := (congrArg (vtx C) hc).trans (vertex_vertexLabel a)
  apply (compare_enriched_postcompose p f hf u h₀ ((congrArg (vtx M) hf₁).trans hy.symm) η
    (by simpa [hx, hc] using hη)).2
  rw [← comparison_eq_postIdentity R (vtx C u) b]
  infer_instance

private theorem vertexLabel_vertex {X : SSet.{u}} (x : X _⦋0⦌) : vertexLabel (vtx X x) = x :=
  ConcreteCategory.congr_hom ((coherentRealizationObjectsIso.app X).inv_hom_id) x

private theorem edgeClass_eq_normalized {M : SSet.{u}} {a b : M _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ M) (e : Edge a b)
    (he : f = SSet.yonedaEquiv.symm e.edge)
    (ha : f.app (op ⦋0⦌) (iVertex 0) = a) (hb : f.app (op ⦋0⦌) (iVertex 1) = b) :
    homotopyEnrichmentEdge e =
      SimplicialMap.homotopyEnrichmentEdge f ≫ homEq (congrArg (vtx M) ha) (congrArg (vtx M) hb) := by
  subst f
  unfold homotopyEnrichmentEdge SimplicialMap.homotopyEnrichmentEdge
  unfold hEdgePoint
  rw [Category.assoc, ← localizedHomMap_eq _ _ _ ha hb]

private theorem comp_homEq {E : Type u} [EnrichedCategory H E] {a b c d e f : E}
    (ha : a = c) (hb : b = d) (hc : c = e) (hd : d = f) :
    homEq ha hb ≫ homEq hc hd = homEq (ha.trans hc) (hb.trans hd) := by
  subst c d e f
  simp

@[reassoc]
private theorem homEq_map {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    (F : EnrichedFunctor H A B) {a a' b b' : A} (ha : a = a') (hb : b = b') :
    homEq ha hb ≫ F.map a' b' = F.map a b ≫ homEq (congrArg F.obj ha) (congrArg F.obj hb) := by
  subst a' b'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem hF_map_comp_vertex {X Y Z : SSet.{u}} (g : X ⟶ Y) (i : Y ⟶ Z) (a b : X _⦋0⦌) :
    (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso (g ≫ i)
      (x := a) (y := b) rfl rfl) =
      (hF g).map (vtx X a) (vtx X b) ≫ (hF i).map ((hF g).obj (vtx X a)) ((hF g).obj (vtx X b)) ≫
        homEq ((congrArg (hF i).obj (hF_vertex g a)).trans (hF_vertex i _))
          ((congrArg (hF i).obj (hF_vertex g b)).trans (hF_vertex i _)) := by
  rw [← LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_comp
    coherentRealization coherentRealizationObjectsIso (f := g) (g := i) rfl
      (x := a) (y := b) rfl rfl rfl rfl rfl rfl, Functor.map_comp,
    hF_map_vertex g a b rfl rfl, hF_map_vertex i _ _ rfl rfl]
  change (_ ≫ homEq (hF_vertex g a) (hF_vertex g b)) ≫ _ ≫
    homEq (hF_vertex i _) (hF_vertex i _) = _
  simp only [Category.assoc, homEq_map_assoc, comp_homEq]

private theorem cylinderComponent_endpoint {A M : SSet.{u}} (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ M)
    (a : A _⦋0⦌) (k : Fin 2) :
    (component a ≫ W).app (op ⦋0⦌) (iVertex k) = (face A k ≫ W).app (op ⦋0⦌) a := by
  have h : (SSet.const (iVertex k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ component a =
      SSet.const a ≫ face A k := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [component, face, Category.assoc, lift_fst, Category.comp_id, SSet.comp_const]
    · simp only [component, face, Category.assoc, lift_snd, Category.comp_id, SSet.comp_const]
  have h' := congrArg (fun e ↦ SSet.yonedaEquiv (e ≫ W)) h
  change W.app (op ⦋0⦌) ((component a).app (op ⦋0⦌) (iVertex k)) =
    W.app (op ⦋0⦌) ((face A k).app (op ⦋0⦌) a)
  simpa only [Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const] using h'

private theorem unnormalize_cylinder_naturality {E : Type u} [EnrichedCategory H E]
    {x x' y y' a a' b b' : E} (hx : x = a) (hx' : x' = a') (hy : y = b) (hy' : y' = b')
    {T : H} (F : T ⟶ (x ⟶[H] x')) (G : T ⟶ (y ⟶[H] y'))
    (η : pointHom a b) (η' : pointHom a' b')
    (h : F ≫ homEq hx hx' ≫ post a η' = G ≫ homEq hy hy' ≫ pre η b') :
    F ≫ post x (η' ≫ homEq hx'.symm hy'.symm) =
      G ≫ pre (η ≫ homEq hx.symm hy.symm) y' := by
  subst a a' b b'
  simpa using h

private abbrev normalizedCylSource {A C M : SSet.{u}} (g : A ⟶ C) (i : C ⟶ M) (a : A _⦋0⦌) :
    (hF i).obj ((hF g).obj (vtx A a)) = vtx M ((g ≫ i).app (op ⦋0⦌) a) :=
  (congrArg (hF i).obj (hF_vertex g a)).trans (hF_vertex i _)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentCylinder_naturality {A C M : SSet.{u}}
    (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (g : A ⟶ C) (i : C ⟶ M) (j : A ⟶ M)
    (h₀ : face A 0 ≫ W = g ≫ i) (h₁ : face A 1 ≫ W = j)
    (a b : A _⦋0⦌)
    (E : ∀ v : A _⦋0⦌, Edge ((g ≫ i).app (op ⦋0⦌) v) (j.app (op ⦋0⦌) v))
    (hE : ∀ v, component v ≫ W = SSet.yonedaEquiv.symm (E v).edge) :
    (hF g).map (vtx A a) (vtx A b) ≫
      (hF i).map ((hF g).obj (vtx A a)) ((hF g).obj (vtx A b)) ≫
      post ((hF i).obj ((hF g).obj (vtx A a)))
        (homotopyEnrichmentEdge (E b) ≫ homEq (normalizedCylSource g i b).symm (hF_vertex j b).symm) =
      (hF j).map (vtx A a) (vtx A b) ≫
      pre (homotopyEnrichmentEdge (E a) ≫ homEq (normalizedCylSource g i a).symm (hF_vertex j a).symm)
        ((hF j).obj (vtx A b)) := by
  have h := homotopyEnrichment_cylinder_naturality W (g ≫ i) j a b h₀ h₁ (E a) (E b) (hE a) (hE b)
  rw [hF_map_comp_vertex g i a b, hF_map_vertex j a b rfl rfl] at h
  let F := (hF g).map (vtx A a) (vtx A b) ≫ (hF i).map ((hF g).obj (vtx A a)) ((hF g).obj (vtx A b))
  let G := (hF j).map (vtx A a) (vtx A b)
  have h' : F ≫ homEq (normalizedCylSource g i a) (normalizedCylSource g i b) ≫
        post (vtx M ((g ≫ i).app (op ⦋0⦌) a)) (homotopyEnrichmentEdge (E b)) =
      G ≫ homEq (hF_vertex j a) (hF_vertex j b) ≫
        pre (homotopyEnrichmentEdge (E a)) (vtx M (j.app (op ⦋0⦌) b)) := by
    simp only [F, G, Category.assoc, post, pre, homEq]
    simpa only [Category.assoc] using h
  rw [← Category.assoc]
  exact unnormalize_cylinder_naturality (normalizedCylSource g i a) (normalizedCylSource g i b)
    (hF_vertex j a) (hF_vertex j b) F G _ _ h'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A Cartesian fibration represents its mixed mapping objects by an actual
enriched functor induced by a simplicial map of its literal fibers. -/
theorem nonempty_cartesianCorrespondenceRepresentation_of_isCartesianFibration {M : SSet.{u}}
    (p : M ⟶ Δ[1]) (hp : IsCartesianFibration p) :
    Nonempty (CartesianCorrespondenceRepresentation p) := by
  have : InnerFibration p := hp.1
  obtain ⟨g, W, hW, h₀, h₁, hcart⟩ := exists_cartesianCorrespondenceCylinder p hp
  let C := correspondenceSourceFiber p
  let D := correspondenceTargetFiber p
  let i := correspondenceSourceInclusion p
  let j := correspondenceTargetInclusion p
  let F := hF g
  let I := hF i
  let J := hF j
  let f (d : D _⦋0⦌) := component d ≫ W
  have hEnd₀ (d : D _⦋0⦌) : (f d).app (op ⦋0⦌) (iVertex 0) = (g ≫ i).app (op ⦋0⦌) d :=
    (cylinderComponent_endpoint W d 0).trans (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) d)
  have hEnd₁ (d : D _⦋0⦌) : (f d).app (op ⦋0⦌) (iVertex 1) = j.app (op ⦋0⦌) d :=
    (cylinderComponent_endpoint W d 1).trans (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) d)
  let E (d : D _⦋0⦌) : Edge ((g ≫ i).app (op ⦋0⦌) d) (j.app (op ⦋0⦌) d) :=
    rightMappingSpaceVertexEquiv _ _ (rightMappingSpaceEdgePoint (f d) (hEnd₀ d) (hEnd₁ d))
  have hE (d : D _⦋0⦌) : f d = SSet.yonedaEquiv.symm (E d).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (rightMappingSpaceEdgePoint_edge (f d) (hEnd₀ d) (hEnd₁ d)).symm
  let ηv (d : D _⦋0⦌) : pointHom (I.obj (F.obj (vtx D d))) (J.obj (vtx D d)) :=
    homotopyEnrichmentEdge (E d) ≫ homEq (normalizedCylSource g i d).symm (hF_vertex j d).symm
  let ηAt (d : D _⦋0⦌) (b : hC D) (hd : vtx D d = b) : pointHom (I.obj (F.obj b)) (J.obj b) :=
    ηv d ≫ homEq (congrArg (fun b ↦ I.obj (F.obj b)) hd) (congrArg J.obj hd)
  let η (b : hC D) := ηAt (vertexLabel b) b (vertex_vertexLabel b)
  have hAt (d d' : D _⦋0⦌) (hd : vtx D d' = vtx D d) : ηAt d' (vtx D d) hd = ηv d := by
    have h := congrArg vertexLabel hd
    simp only [vertexLabel_vertex] at h
    subst d'
    simp [ηAt]
  have η_on (d : D _⦋0⦌) : η (vtx D d) = ηv d := hAt d (vertexLabel (vtx D d)) (vertex_vertexLabel (vtx D d))
  have hN (b b' : hC D) :
      F.map b b' ≫ I.map (F.obj b) (F.obj b') ≫ post (I.obj (F.obj b)) (η b') =
        J.map b b' ≫ pre (η b) (J.obj b') := by
    obtain ⟨d, rfl⟩ : ∃ d, vtx D d = b := ⟨vertexLabel b, vertex_vertexLabel b⟩
    obtain ⟨d', rfl⟩ : ∃ d', vtx D d' = b' := ⟨vertexLabel b', vertex_vertexLabel b'⟩
    rw [η_on, η_on]
    exact coherentCylinder_naturality W g i j h₀ h₁ d d' E hE
  have hIso (a : hC C) (b : hC D) :
      IsIso (I.map a (F.obj b) ≫ post (I.obj a) (η b)) := by
    obtain ⟨c, rfl⟩ : ∃ c, vtx C c = a := ⟨vertexLabel a, vertex_vertexLabel a⟩
    obtain ⟨d, rfl⟩ : ∃ d, vtx D d = b := ⟨vertexLabel b, vertex_vertexLabel b⟩
    have hf : f d ≫ p = 𝟙 Δ[1] := by
      dsimp only [f]
      rw [Category.assoc, hW]
      exact lift_snd _ _
    have hc : correspondenceSourceVertex p (f d) hf = g.app (op ⦋0⦌) d :=
      sourceInclusion_injective p ((correspondenceSourceVertex_inclusion p (f d) hf).trans (hEnd₀ d))
    have hb : vtx C (correspondenceSourceVertex p (f d) hf) = F.obj (vtx D d) :=
      (congrArg (vtx C) hc).trans (hF_vertex g d).symm
    have hz := (congrArg (vtx M) (hEnd₁ d)).trans (hF_vertex j d).symm
    have ht := (isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose p (f d) hf).1 (hcart d) c
    apply (compare_enriched_postcompose p (f d) hf c hb hz (η (vtx D d)) ?_).1 ht
    rw [η_on]
    unfold ηv
    rw [edgeClass_eq_normalized (f d) (E d) (hE d) (hEnd₀ d) (hEnd₁ d),
      Category.assoc, comp_homEq]
  let α (a : hC C) (b : hC D) := @asIso _ _ _ _ (I.map a (F.obj b) ≫ post (I.obj a) (η b)) (hIso a b)
  refine ⟨⟨F, α, ?_, ?_⟩⟩
  · exact composedComparison_source I J F η
  · exact composedComparison_target I J F η hN

/-- **HTT Lemma 5.2.2.11.** An inner fibration over the standard interval is
Cartesian exactly when an enriched functor from its literal final fiber to
its literal initial fiber represents the mixed mapping objects. -/
theorem isCartesianFibration_iff_nonempty_cartesianCorrespondenceRepresentation {M : SSet.{u}}
    (p : M ⟶ Δ[1]) [InnerFibration p] :
    IsCartesianFibration p ↔ Nonempty (CartesianCorrespondenceRepresentation p) :=
  ⟨nonempty_cartesianCorrespondenceRepresentation_of_isCartesianFibration p,
    fun ⟨R⟩ ↦ isCartesianFibration_of_cartesianCorrespondenceRepresentation p R⟩


end

end HigherToposTheory
