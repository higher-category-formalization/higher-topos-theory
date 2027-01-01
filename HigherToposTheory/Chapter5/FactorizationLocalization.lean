module

public import HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.Localizations

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import all LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import all LeanFormalizations.Quasicategories.IteratedOvercategory

/-!
# Right-class localization of the arrow quasicategory

[HTT Lemma 5.2.8.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=392),
April 9, 2017, printed pp. 374–375, PDF pp. 392–393.

The arrow slice is a pullback. Its target coordinate transports along the
equivalence component of the given square. Its source coordinate transports
in the slice by orthogonality. Together they give the mapping-space test for
localization of the original arrows.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint exists_edge_of_homotopyCategory_hom
  HasSimplicialHomotopyInverse opEdgeMap sectionSpaceRestriction quasicategory_op)
open HigherToposTheory.CovariantMappingSimplexMixedHoms (edgePrecomp)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The object property on the arrow quasicategory selecting the right-class arrows. -/
@[expose]
def rightClassArrowObjects {C : SSet.{u}} (SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory :=
  fun x ↦ edgeOfArrowVertex (HomotopyCategory.objEquiv x) ∈ SR

@[simp]
theorem rightClassArrowObjects_mk_arrowVertex {C : SSet.{u}}
    (SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    rightClassArrowObjects SR (HomotopyCategory.mk (arrowVertex f)) ↔ f ∈ SR := by
  change edgeOfArrowVertex (arrowVertex f) ∈ SR ↔ _
  rw [edgeOfArrowVertex_arrowVertex]

/-- The full subcategory of the actual arrow quasicategory on the right-class arrows. -/
abbrev rightClassArrowSubcategory {C : SSet.{u}} (SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (rightClassArrowObjects SR)

private theorem edgeVertex_curry {C : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i : Fin 2) :
    (curry s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      arrowVertex ((if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ s) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hv : yonedaEquiv v = stdSimplex.obj₀Equiv.symm i := yonedaEquiv_const _
  rw [← hv, ← yonedaEquiv_comp, arrowVertex, ← curry_natural_left]
  congr 2
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [whiskerLeft_fst, Category.assoc]
    fin_cases i <;> simp [ι₀_fst, ι₁_fst]
  · simp only [whiskerLeft_snd, Category.assoc]
    fin_cases i <;> simp [v, ι₀_snd, ι₁_snd, SSet.comp_const]

/-- A constant edge is an equivalence. -/
theorem isEquivalenceEdge_const {C : SSet.{u}} [C.Quasicategory] (v : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const v : (Δ[1] : SSet.{u}) ⟶ C) := by
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨(SSet.Edge.InvStruct.invStructId v).ofEq ?_⟩
  rw [SSet.Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

/-- A factorization triangle gives a square from its long edge to its right edge.
The square has the left factor as its source component and a constant target component. -/
theorem exists_factorizationSquare {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    ∃ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      edgeSource α = arrowVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) ∧
      edgeTarget α = arrowVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) ∧
      α ≫ arrowEndpoint C 0 = stdSimplex.δ (2 : Fin 3) ≫ σ ∧
      α ≫ arrowEndpoint C 1 = SSet.const (edgeTarget (stdSimplex.δ (1 : Fin 3) ≫ σ)) := by
  let τ := stdSimplex.σ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ
  have h : stdSimplex.δ (1 : Fin 3) ≫ τ = stdSimplex.δ (1 : Fin 3) ≫ σ := by
    dsimp [τ]
    rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 _ from stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)), Category.id_comp]
  let square := glue τ σ h
  refine ⟨curry square, ?_, ?_, ?_, ?_⟩
  · change (curry square).app _ (stdSimplex.obj₀Equiv.symm 0) = _
    rw [edgeVertex_curry]
    simp only [ite_true, square, horizontal0_glue, τ]
    rw [← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 _ from stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)), Category.id_comp]
  · change (curry square).app _ (stdSimplex.obj₀Equiv.symm 1) = _
    rw [edgeVertex_curry]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, square, horizontal1_glue]
  · rw [curry_arrowEndpoint]
    exact vertical0_glue _ _ _
  · rw [curry_arrowEndpoint]
    dsimp only [square]
    rw [vertical1_glue]
    dsimp [τ]
    rw [← Category.assoc]
    have he : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i <;> rfl
    rw [he, Category.assoc, stdSimplex_δ_zero_comp_eq_const _ rfl, SSet.comp_const]

/-- Each arrow has a square to a right-class arrow with left-class source component
and an equivalence as target component. -/
theorem IsFactorizationSystem.exists_rightClassArrowSquare {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (F : IsFactorizationSystem SL SR)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    ∃ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      edgeSource α = v ∧ rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)) ∧
      α ≫ arrowEndpoint C 0 ∈ SL ∧ IsEquivalenceEdge (α ≫ arrowEndpoint C 1) := by
  obtain ⟨σ, hh, hl, hr⟩ := F.exists_factorization (edgeOfArrowVertex v)
  obtain ⟨α, hs, ht, h0, h1⟩ := exists_factorizationSquare σ
  refine ⟨α, ?_, ?_, h0 ▸ hl, ?_⟩
  · rw [hs, hh, arrowVertex_edgeOfArrowVertex]
  · rw [ht, rightClassArrowObjects_mk_arrowVertex]
    exact hr
  · rw [h1]
    exact isEquivalenceEdge_const _

/-- The condition on a proposed right-class localization square in the actual arrow
quasicategory. The two components are evaluations of the given square. -/
@[expose]
def IsRightClassArrowSquare {C : SSet.{u}}
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : Prop :=
  rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)) ∧
    α ≫ arrowEndpoint C 0 ∈ SL ∧ IsEquivalenceEdge (α ≫ arrowEndpoint C 1)

private theorem map_equivalenceEdge {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C) (he : IsEquivalenceEdge e) :
    IsEquivalenceEdge (e ≫ p) := by
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  exact ⟨(I.map p).ofEq (SSet.yonedaEquiv_comp e p).symm⟩

/-- The conditions on the two components of a square are preserved by postcomposition
with an equivalence of arrows, provided the new target belongs to the right class. -/
theorem IsFactorizationSystem.isRightClassArrowSquare_comp_equivalence
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    (σ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hfirst : IsRightClassArrowSquare SL SR (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hlast : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (htarget : rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget
      (stdSimplex.δ (1 : Fin 3) ≫ σ)))) :
    IsRightClassArrowSquare SL SR (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  refine ⟨htarget, ?_, ?_⟩
  · rw [Category.assoc]
    apply F.left_comp (σ ≫ arrowEndpoint C 0)
    · rw [← Category.assoc]
      exact hfirst.2.1
    · rw [← Category.assoc]
      exact F.left_of_isEquivalenceEdge (map_equivalenceEdge _ _ hlast)
  · rw [Category.assoc]
    apply (trivialFactorizationSystem C).left_comp (σ ≫ arrowEndpoint C 1)
    · rw [← Category.assoc]
      exact hfirst.2.2
    · rw [← Category.assoc]
      exact map_equivalenceEdge _ _ hlast

/-- Precomposition on the original coherent Homs is invertible in the geometric
homotopy category exactly when restriction of sections of the representable right
fibration to the source of the original edge is a homotopy equivalence. -/
theorem isIso_map_edgePrecomp_iff_representableSectionRestriction
    {X : SSet.{u}} [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp e z)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) e) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [map_edgePrecomp_eq_eHomWhiskerRight]
  exact (isIso_eHomWhiskerRight_iff_op_postWhisker e z).symm.trans
    ((isIso_postWhisker_iff_intervalTop (opEdgeMap e) (SSet.opObjEquiv.symm z)).trans
      ((hasSimplicialHomotopyInverse_under_iff_overOp e z).symm.trans
        (coneFiberRestriction_iff_representableSectionRestriction e z (stdSimplex.δ (1 : Fin 2)))))

/-- A square with a right-class target is a localization when precomposition
by the original edge is invertible in the geometric homotopy category into each right-class arrow. -/
theorem isLocalizationMorphism_rightClassArrowObjects_of_precomp {C : SSet.{u}} [C.Quasicategory]
    {SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (htarget : rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)))
    (hpre : ∀ r ∈ SR, IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r)))) :
    IsLocalizationMorphism (rightClassArrowObjects SR) α := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  refine (isLocalizationMorphism_iff _ _).2 ⟨htarget, fun v hv ↦ ?_⟩
  rw [← map_edgePrecomp_eq_eHomWhiskerRight]
  have hh := hpre (edgeOfArrowVertex v) hv
  rw [arrowVertex_edgeOfArrowVertex] at hh
  exact hh

/-- The square mapping-space implication suffices for reflectivity, using the
factorization axiom for the original arrows. -/
theorem IsFactorizationSystem.isReflectiveSubcategory_rightClassArrowObjects_of_precomp
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    (hpre : ∀ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsRightClassArrowSquare SL SR α → ∀ r ∈ SR,
        IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r)))) :
    IsReflectiveSubcategory (rightClassArrowObjects SR) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  apply (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).2
  intro v
  obtain ⟨α, hs, ht, h₀, h₁⟩ := F.exists_rightClassArrowSquare v
  exact ⟨α, hs, isLocalizationMorphism_rightClassArrowObjects_of_precomp α ht
    (hpre α ⟨ht, h₀, h₁⟩)⟩

private def localizationVertexAt {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    {c : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X) (hs : edgeSource f = c)
    (ht : P (HomotopyCategory.mk (edgeTarget f))) : (localizationUndercategory X P c) _⦋0⦌ :=
  hs ▸ localizationUndercategoryVertex P f ht

private theorem localizationVertexAt_join {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    {c : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X) (hs : edgeSource f = c)
    (ht : P (HomotopyCategory.mk (edgeTarget f))) :
    (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
      (SSet.const (localizationVertexAt P f hs ht) ≫ pullback.fst _ _)).val =
        (simplicialJoinStdIso 0 0).hom ≫ f := by
  subst c
  unfold localizationVertexAt localizationUndercategoryVertex
  dsimp only
  rw [← SSet.yonedaEquiv_symm_zero (X := localizationUndercategory X P (edgeSource f)),
    Equiv.symm_apply_apply, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem localizationVertexAt_isInitial {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {c : X _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hs : edgeSource f = c)
    (ht : P (HomotopyCategory.mk (edgeTarget f))) (hf : IsLocalizationMorphism P f) :
    SimplicialMap.IsHInitial (localizationVertexAt P f hs ht) := by
  subst c
  exact (isLocalizationMorphism_iff_isHInitial P f ht).1 hf

/-- Two localization edges with common source fit into a triangle whose third edge
is an equivalence between the local targets. -/
theorem exists_triangle_of_isLocalizationMorphism {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {f g : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsLocalizationMorphism P f) (hg : IsLocalizationMorphism P g)
    (hs : edgeSource f = edgeSource g) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ σ = f ∧ stdSimplex.δ (1 : Fin 3) ≫ σ = g ∧
      IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
  let c := edgeSource g
  let U := simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)
  let V := localizationUndercategory X P c
  let pr : V ⟶ U := pullback.fst _ _
  have hft := ((isLocalizationMorphism_iff P f).1 hf).1
  have hgt := ((isLocalizationMorphism_iff P g).1 hg).1
  let x : V _⦋0⦌ := localizationVertexAt P f hs hft
  let y : V _⦋0⦌ := localizationVertexAt P g rfl hgt
  obtain ⟨hx⟩ := (localizationVertexAt_isInitial P f hs hft hf).isInitial_homotopyCategory
  obtain ⟨hy⟩ := (localizationVertexAt_isInitial P g rfl hgt hg).isInitial_homotopyCategory
  let e := hx.uniqueUpToIso hy
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let δ := SSet.yonedaEquiv.symm k.edge
  have hδ : IsEquivalenceEdge δ := by
    unfold IsEquivalenceEdge
    rw [Equiv.apply_symm_apply]
    have hi : IsIso (HomotopyCategory.homMk k) := by
      rw [hk]
      exact e.isIso_hom
    have I : Nonempty k.InvStruct := (isIso_homMk_iff_nonempty_invStruct k).1 hi
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.some.ofEq rfl⟩
  let τ := (simplicialUndercategoryHomEquiv (SSet.const c) Δ[1] (δ ≫ pr)).val
  let σ := (simplicialJoinStdIso 0 1).inv ≫ τ
  have hfaces (i : Fin 2) :
      stdSimplex.δ i ≫ δ = SSet.const (if i = 0 then y else x) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    fin_cases i
    · exact k.tgt_eq
    · exact k.src_eq
  have hshape (i : Fin 2) :
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) =
      stdSimplex.δ (i.succ) ≫ (simplicialJoinStdIso 0 1).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    have hn := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [CategoryTheory.Functor.map_id] at hn
    rw [CosimplicialObject.δ, hn, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  have hh (i : Fin 2) : stdSimplex.δ (i.succ) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
        (SSet.const (if i = 0 then y else x) ≫ pr)).val := by
    dsimp only [σ]
    rw [← Category.assoc, ← hshape, Category.assoc]
    dsimp only [τ]
    rw [← simplicialUndercategoryHomEquiv_naturality,
      ← Category.assoc, hfaces]
  refine ⟨σ, ?_, ?_, ?_⟩
  · change stdSimplex.δ (1 : Fin 2).succ ≫ σ = f
    rw [hh, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change _ ≫ (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
        (SSet.const (localizationVertexAt P f hs hft) ≫ pullback.fst _ _)).val = f
    rw [localizationVertexAt_join, Iso.inv_hom_id_assoc]
  · change stdSimplex.δ (0 : Fin 2).succ ≫ σ = g
    rw [hh, ite_eq_left rfl]
    change _ ≫ (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
        (SSet.const (localizationVertexAt P g rfl hgt) ≫ pullback.fst _ _)).val = g
    rw [localizationVertexAt_join, Iso.inv_hom_id_assoc]
  · have hright : stdSimplex.δ (0 : Fin 3) ≫ σ =
          (δ ≫ pr) ≫ simplicialUndercategoryProjection (SSet.const c) := by
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [σ]
      rw [← Category.assoc]
      have hj : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      rw [hj]
    rw [hright, Category.assoc]
    exact map_equivalenceEdge _ _ hδ

/-- Once a factorization square at the source is a localization, every original
localization square at that source has the same right-class and component conditions. -/
theorem IsFactorizationSystem.isRightClassArrowSquare_of_isLocalizationMorphism
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    {α β : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hα : IsLocalizationMorphism (rightClassArrowObjects SR) α)
    (hβ : IsLocalizationMorphism (rightClassArrowObjects SR) β)
    (hs : edgeSource β = edgeSource α) (hβclass : IsRightClassArrowSquare SL SR β) :
    IsRightClassArrowSquare SL SR α := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨σ, hshort, hlong, he⟩ := exists_triangle_of_isLocalizationMorphism _ hβ hα hs
  rw [← hlong]
  refine F.isRightClassArrowSquare_comp_equivalence σ (hshort ▸ hβclass) he ?_
  rw [hlong]
  exact ((isLocalizationMorphism_iff _ _).1 hα).1

/-- An orthogonality-to-precomposition comparison on the original squares implies
both the reflectivity statement and the square characterization. -/
theorem IsFactorizationSystem.rightClassLocalization_of_orthogonalPrecomp
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    (hmap : ∀ (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (r : (Δ[1] : SSet.{u}) ⟶ C), IsOrthogonal (α ≫ arrowEndpoint C 0) r →
      IsEquivalenceEdge (α ≫ arrowEndpoint C 1) →
      IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r)))) :
    IsReflectiveSubcategory (rightClassArrowObjects SR) ∧
      ∀ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
        IsLocalizationMorphism (rightClassArrowObjects SR) α ↔ IsRightClassArrowSquare SL SR α := by
  have hpre α (h : IsRightClassArrowSquare SL SR α) r (hr : r ∈ SR) :=
    hmap α r (F.orthogonal h.2.1 hr) h.2.2
  have localize α (h : IsRightClassArrowSquare SL SR α) :
      IsLocalizationMorphism (rightClassArrowObjects SR) α :=
    isLocalizationMorphism_rightClassArrowObjects_of_precomp α h.1 (hpre α h)
  refine ⟨F.isReflectiveSubcategory_rightClassArrowObjects_of_precomp hpre, fun α ↦
    ⟨?_, localize α⟩⟩
  intro hα
  obtain ⟨β, hs, ht, h₀, h₁⟩ := F.exists_rightClassArrowSquare (edgeSource α)
  exact F.isRightClassArrowSquare_of_isLocalizationMorphism hα
    (localize β ⟨ht, h₀, h₁⟩) hs ⟨ht, h₀, h₁⟩

section ArrowSlices

set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.Chapter5.ArrowLimits
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)

variable {B C T : SSet.{u}}

private theorem inr_intervalJoinLeft (T B : SSet.{u}) :
    sJoinInr ((Δ[1] : SSet.{u}) ⊗ T) B ≫ intervalJoinLeft T B =
      leftCylinderEndpoint 1 B ≫ (Δ[1] : SSet.{u}) ◁ sJoinInr T B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (sJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro j; rfl
  · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_snd, lift_snd_assoc,
      whiskerLeft_snd, Category.id_comp]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem inr_intervalJoinRight (T B : SSet.{u}) :
    sJoinInr T ((Δ[1] : SSet.{u}) ⊗ B) ≫ intervalJoinRight T B =
      (Δ[1] : SSet.{u}) ◁ sJoinInr T B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (sJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    have hσ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
        stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [hσ, Category.comp_id]
  · simp only [intervalJoinRight, Category.assoc, lift_snd, whiskerLeft_snd]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem inl_intervalJoinLeft (T B : SSet.{u}) :
    sJoinInl ((Δ[1] : SSet.{u}) ⊗ T) B ≫ intervalJoinLeft T B =
      (Δ[1] : SSet.{u}) ◁ sJoinInl T B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (sJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    have hσ : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [hσ, Category.comp_id]
  · simp only [intervalJoinLeft, Category.assoc, lift_snd, whiskerLeft_snd]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]

theorem arrowEndpoint_one_uncurry (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    leftCylinderEndpoint 1 B ≫ uncurry p = p ≫ arrowEndpoint C 1 := by
  rw [← curry_arrowEndpoint, curry_uncurry]

/-- Restrict a cone on the uncurried diagram to its target diagram. -/
abbrev arrowSliceRestrict (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    simplicialOvercategory (uncurry p) ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 1) :=
  simplicialOvercategoryRestrict (leftCylinderEndpoint 1 B) (arrowEndpoint_one_uncurry p)

/-- The pullback of the target slice and the uncurried slice along their restrictions. -/
abbrev arrowSlicePullback (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :=
  pullback (arrowEndpoint (simplicialOvercategory (p ≫ arrowEndpoint C 1)) 0)
    (arrowSliceRestrict p)

private def arrowSliceLeft (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 1) :=
  (simplicialOvercategoryHomEquiv _ _).symm
    ⟨intervalJoinLeft T B ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val, by
      change sJoinInr ((Δ[1] : SSet.{u}) ⊗ T) B ≫ intervalJoinLeft T B ≫
        uncurry (simplicialOvercategoryHomEquiv p T f).val = _
      rw [← Category.assoc, inr_intervalJoinLeft, Category.assoc, ← uncurry_natural_left]
      exact congrArg (fun k ↦ leftCylinderEndpoint 1 B ≫ uncurry k)
        (simplicialOvercategoryHomEquiv p T f).property |>.trans (arrowEndpoint_one_uncurry p)⟩

private def arrowSliceRight (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) : T ⟶ simplicialOvercategory (uncurry p) :=
  (simplicialOvercategoryHomEquiv _ _).symm
    ⟨intervalJoinRight T B ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val, by
      change sJoinInr T ((Δ[1] : SSet.{u}) ⊗ B) ≫ intervalJoinRight T B ≫
        uncurry (simplicialOvercategoryHomEquiv p T f).val = _
      rw [← Category.assoc, inr_intervalJoinRight, ← uncurry_natural_left]
      exact congrArg uncurry (simplicialOvercategoryHomEquiv p T f).property⟩

private theorem arrowSlice_compat (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) :
    curry (arrowSliceLeft p f) ≫ arrowEndpoint _ 0 =
      arrowSliceRight p f ≫ arrowSliceRestrict p := by
  rw [curry_arrowEndpoint]
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_restrict]
  simp only [arrowSliceLeft, arrowSliceRight, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val) (intervalJoin_w T B)

private def arrowSliceMap (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) : T ⟶ arrowSlicePullback p :=
  pullback.lift (curry (arrowSliceLeft p f)) (arrowSliceRight p f) (arrowSlice_compat p f)

private theorem arrowSliceMap_naturality {S : SSet.{u}}
    (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (k : S ⟶ T) (f : T ⟶ simplicialOvercategory p) :
    arrowSliceMap p (k ≫ f) = k ≫ arrowSliceMap p f := by
  apply pullback.hom_ext
  · simp only [arrowSliceMap, pullback.lift_fst, Category.assoc]
    rw [← curry_natural_left]
    congr 1
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    simp only [arrowSliceLeft, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val)
      (intervalJoinLeft_naturality k (𝟙 B)).symm
  · simp only [arrowSliceMap, pullback.lift_snd, Category.assoc]
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    simp only [arrowSliceRight, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc,
      ← whiskerLeft_id (Δ[1] : SSet.{u}) B]
    exact congrArg (· ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val)
      (intervalJoinRight_naturality k (𝟙 B)).symm

private theorem arrowSliceMap_bijective (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (T : SSet.{u}) :
    Function.Bijective (arrowSliceMap (T := T) p) := by
  let E := simplicialOvercategoryHomEquiv p T
  let P := intervalProdJoin_isPushout T B
  constructor
  · intro f g h
    apply E.injective
    apply Subtype.ext
    apply uncurry_injective
    apply P.hom_ext
    · have h' := congrArg (fun k ↦ uncurry (k ≫ pullback.fst _ _)) h
      simp only [arrowSliceMap, pullback.lift_fst, uncurry_curry] at h'
      have hh := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ _ k).val) h'
      simp only [arrowSliceLeft, Equiv.apply_symm_apply] at hh
      exact hh
    · have h' := congrArg (fun k ↦ k ≫ pullback.snd _ _) h
      simp only [arrowSliceMap, pullback.lift_snd] at h'
      have hh := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ _ k).val) h'
      simp only [arrowSliceRight, Equiv.apply_symm_apply] at hh
      exact hh
  · intro k
    let l := simplicialOvercategoryHomEquiv _ _ (uncurry (k ≫ pullback.fst _ _))
    let r := simplicialOvercategoryHomEquiv _ _ (k ≫ pullback.snd _ _)
    have h : sJoinBif.map (leftCylinderEndpoint 0 T ×ₘ 𝟙 B) ≫ l.val =
        sJoinBif.map (𝟙 T ×ₘ leftCylinderEndpoint 1 B) ≫ r.val := by
      have hk : (k ≫ pullback.fst _ _) ≫ arrowEndpoint _ 0 =
          (k ≫ pullback.snd _ _) ≫ arrowSliceRestrict p := by
        simp only [Category.assoc, pullback.condition]
      have h' := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv _ _ z).val) hk
      rw [← curry_uncurry (k ≫ pullback.fst _ _), curry_arrowEndpoint,
        simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_restrict] at h'
      exact h'
    let F := P.desc l.val r.val h
    have hF : sJoinInr T B ≫ curry F = p := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← inr_intervalJoinRight, Category.assoc, P.inr_desc]
      exact r.property
    let f := E.symm ⟨curry F, hF⟩
    refine ⟨f, pullback.hom_ext ?_ ?_⟩
    · rw [arrowSliceMap, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_curry]
      apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      simp only [arrowSliceLeft, f, E, Equiv.apply_symm_apply, uncurry_curry]
      exact P.inl_desc _ _ _
    · rw [arrowSliceMap, pullback.lift_snd]
      apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      simp only [arrowSliceRight, f, E, Equiv.apply_symm_apply, uncurry_curry]
      exact P.inr_desc _ _ _

/-- A cone to an arrow diagram is a cone to its target in the arrow category of the
target slice, together with a cone from its source to the uncurried diagram. The two
cones agree after evaluating at the source and restricting to the target. -/
def arrowOvercategoryIso (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    simplicialOvercategory p ≅ arrowSlicePullback p :=
  Yoneda.fullyFaithful.preimageIso (NatIso.ofComponents
    (fun T ↦ (Equiv.ofBijective _ (arrowSliceMap_bijective p T.unop)).toIso)
    (fun k ↦ by
      ext f
      exact arrowSliceMap_naturality p k.unop f))

/-- The slice comparison preserves the diagram underlying a cone. -/
theorem arrowOvercategoryIso_hom_projection
    (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (arrowOvercategoryIso p).hom ≫ pullback.fst _ _ ≫
        (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (p ≫ arrowEndpoint C 1)) =
      simplicialOvercategoryProjection p := by
  change arrowSliceMap p (𝟙 _) ≫ _ = _
  rw [arrowSliceMap, pullback.lift_fst_assoc]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, simplicialOvercategoryProjection_homEquiv]
  simp only [arrowSliceLeft, Equiv.apply_symm_apply]
  change sJoinInl _ _ ≫ intervalJoinLeft _ _ ≫ _ =
    uncurry (simplicialOvercategoryProjection p)
  rw [← Category.assoc, inl_intervalJoinLeft, ← uncurry_natural_left]
  exact congrArg uncurry ((simplicialOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans
    (Category.id_comp _))

end ArrowSlices

section SectionTransport

set_option backward.isDefEq.respectTransparency false

open LeanFormalizations.Quasicategories
open MorphismProperty

private abbrev sourceFace : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private theorem rightFibrations_sectionRestriction {A B X Y : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : X ⟶ Y) (hp : rightFibrations p) (g : B ⟶ Y) :
    rightFibrations (sectionSpaceRestriction i p g) := by
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g Q
  exact rightFibrations.of_isPullback h (rightFibrations_internalHomComparison hp Q)

private theorem rlp_sourceSectionRestriction_of_opFiber {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌)
    (h : trivialKanFibrations
      (cartesianEdgeFiberSquareTop (edgeOp e) (SSet.const (SSet.opObjEquiv.symm z)))) :
    (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction sourceFace
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) e) := by
  let p := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
  have hp := (isRightFibration_iff_rightFibrations p).1 (isRightFibration_simplicialOvercategoryProjection _)
  let : (sectionSpace p (sourceFace ≫ e)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration p hp _
  apply rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
    (rightFibrations_sectionRestriction sourceFace p hp e)
  apply (coneFiberRestriction_iff_representableSectionRestriction e z sourceFace).1
  apply (hasSimplicialHomotopyInverse_under_iff_overOp e z).2
  exact hasSimplicialHomotopyInverse_of_trivialKanFibrations h

private theorem rlp_sourceSectionRestriction_of_isEquivalenceEdge {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) (he : IsEquivalenceEdge e) :
    (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction sourceFace
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) e) := by
  let : X.op.Quasicategory := quasicategory_op
  exact rlp_sourceSectionRestriction_of_opFiber e z
    (isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop.1
      (isEquivalenceEdge_op_iff.2 he) _)

private theorem sectionDiagramPoint_post {A X Y : SSet.{u}} (b : A ⟶ X) (k : X ⟶ Y) :
    functionSpaceDiagramPoint b ≫ (ihom A).map k = functionSpaceDiagramPoint (b ≫ k) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_post b k

private def sectionMap {B P Q X Y : SSet.{u}} {p : P ⟶ X} {q : Q ⟶ Y}
    {k : X ⟶ Y} (f : P ⟶ Q) (w : f ≫ q = p ≫ k) (b : B ⟶ X) :
    sectionSpace p b ⟶ sectionSpace q (b ≫ k) :=
  pullback.lift (pullback.fst _ _ ≫ (ihom B).map f) (pullback.snd _ _) (by
    rw [Category.assoc, ← Functor.map_comp, w, Functor.map_comp, ← Category.assoc,
      pullback.condition, Category.assoc, sectionDiagramPoint_post])

private theorem sectionMap_restrict {A B P Q X Y : SSet.{u}} {p : P ⟶ X} {q : Q ⟶ Y}
    {k : X ⟶ Y} (f : P ⟶ Q) (w : f ≫ q = p ≫ k) (b : B ⟶ X) (i : A ⟶ B) :
    sectionSpaceRestriction i p b ≫ sectionMap f w (i ≫ b) =
      sectionMap f w b ≫ sectionSpaceRestriction i q (b ≫ k) ≫
        eqToHom (congrArg (sectionSpace q) (Category.assoc i b k).symm) := by
  have h : ∀ {a a' : A ⟶ Y} (e : a = a'),
      eqToHom (congrArg (sectionSpace q) e) ≫ pullback.fst _ _ = pullback.fst _ _ := by
    intro a a' r
    subst a'
    simp
  apply pullback.hom_ext
  · simp only [Category.assoc, h, sectionMap, sectionSpaceRestriction, pullback.lift_fst,
      pullback.lift_fst_assoc, ← (pre i).naturality f]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def sectionMapIsoOfPullback {B P Q X Y : SSet.{u}} {p : P ⟶ X} {q : Q ⟶ Y}
    {k : X ⟶ Y} {f : P ⟶ Q} (pb : IsPullback f p q k) (b : B ⟶ X) :
    sectionSpace p b ≅ sectionSpace q (b ≫ k) := by
  let h := (ihom B).map_isPullback pb
  let a := h.lift (pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint (b ≫ k)))
    (pullback.snd _ _ ≫ functionSpaceDiagramPoint b)
    (by rw [Category.assoc, sectionDiagramPoint_post, pullback.condition])
  let j := pullback.lift a (pullback.snd _ _) (h.lift_snd _ _ _)
  have jf : j ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _
  have jm : j ≫ sectionMap f pb.w b = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp, sectionMap, pullback.lift_fst, ← Category.assoc, jf]
      exact h.lift_fst _ _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨sectionMap f pb.w b, j, ?_, jm⟩
  apply pullback.hom_ext
  · apply h.hom_ext
    · simp only [Category.assoc, jf, a, h.lift_fst, sectionMap, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, jf, a, h.lift_snd, sectionMap, pullback.lift_snd_assoc,
        Category.id_comp, pullback.condition]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rlp_sectionRestriction_of_pullback {A B P Q X Y : SSet.{u}}
    {p : P ⟶ X} {q : Q ⟶ Y} {k : X ⟶ Y} {f : P ⟶ Q}
    (pb : IsPullback f p q k) (b : B ⟶ X) (i : A ⟶ B)
    (hr : (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i q (b ≫ k))) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p b) := by
  let M := (monomorphisms SSet.{u}).rlp
  let : IsIso (sectionMap f pb.w b) := (sectionMapIsoOfPullback pb b).isIso_hom
  let : IsIso (sectionMap f pb.w (i ≫ b)) := (sectionMapIsoOfPullback pb (i ≫ b)).isIso_hom
  apply (M.cancel_right_of_respectsIso _ (sectionMap f pb.w (i ≫ b))).1
  rw [sectionMap_restrict]
  exact M.comp_mem _ _ (rlp_of_isIso _ _) (M.comp_mem _ _ hr (rlp_of_isIso _ _))

private theorem sectionDiagramPoint_pre {A B Y : SSet.{u}} (i : A ⟶ B) (b : B ⟶ Y) :
    functionSpaceDiagramPoint b ≫ (pre i).app Y = functionSpaceDiagramPoint (i ≫ b) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_pre i b

private theorem rlp_comparison_over {A B X Y S : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : rightFibrations p) (Q : internalHom.PullbackObjObj i p)
    (s : S ⟶ Q.pt)
    (h : ∀ (l : B ⟶ Y) (v : (Δ[0] : SSet.{u}) ⟶ S),
      functionSpaceDiagramPoint l = v ≫ s ≫ Q.snd →
        (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p l)) :
    (monomorphisms SSet.{u}).rlp (pullback.snd Q.π s) := by
  let M := (monomorphisms SSet.{u}).rlp
  let G := pullback.snd Q.π s
  have hG := rightFibrations.pullback_snd Q.π s (rightFibrations_internalHomComparison hp Q)
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers G hG
  intro v
  let x := v ≫ s
  let l := (functionSpaceVertexEquiv B Y).symm (SSet.yonedaEquiv (x ≫ Q.snd))
  have hl : functionSpaceDiagramPoint l = x ≫ Q.snd := by
    simp [l, functionSpaceDiagramPoint]
  let a : (Δ[0] : SSet.{u}) ⟶ sectionSpace p (i ≫ l) :=
    pullback.lift (x ≫ Q.fst) (𝟙 _) (by
      rw [Category.id_comp, ← sectionDiagramPoint_pre, hl]
      exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) Q.isPullback.w).trans
        (Category.assoc _ _ _).symm))
  obtain ⟨t, ht₁, ht₂, ht⟩ := isPullback_sectionSpaceRestriction i p l Q
  have ha : a ≫ t = x := by
    apply Q.hom_ext
    · rw [Category.assoc, ht₁]
      exact pullback.lift_fst _ _ _
    · let s' := pullback.snd ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ l))
      have h' : a ≫ s' = 𝟙 _ := pullback.lift_snd _ _ _
      rw [Category.assoc, ht₂]
      exact (Category.assoc _ _ _).symm.trans (by rw [h', Category.id_comp, hl])
  let r := sectionSpaceRestriction i p l
  have hr : M r := h l v (hl.trans (Category.assoc _ _ _))
  have ht' := ((IsPullback.of_hasPullback r a).flip.paste_vert ht.flip).flip
  rw [ha] at ht'
  have hv := ((IsPullback.of_hasPullback G v).flip.paste_vert
    (IsPullback.of_hasPullback Q.π s).flip).flip
  let e := hv.isoPullback ≪≫ ht'.isoPullback.symm
  have hx : M (pullback.snd r a) := M.pullback_snd r a hr
  have hpt : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [terminalIsTerminal.hom_ext (terminal.from (pullback G v))
    (e.hom ≫ pullback.snd r a ≫ terminal.from (Δ[0] : SSet.{u}))]
  exact M.comp_mem _ _ (rlp_of_isIso _ _) (M.comp_mem _ _ hx (rlp_of_isIso _ _))

/-- Extend the projected family first. Over a fixed projected family, the
remaining comparison is a right fibration whose vertex fibers are the
comparisons for individual lifts of the base diagram. -/
private theorem rlp_sectionRestriction_of_comp {A B X Y Z : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (q : Y ⟶ Z) (hp : rightFibrations p) (b : B ⟶ Z)
    (hq : (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i q b))
    (hl : ∀ l : B ⟶ Y, l ≫ q = b →
      (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p l)) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i (p ≫ q) b) := by
  intro U V j hj
  refine ⟨fun {a d} sq ↦ ?_⟩
  let pB := (ihom B).map p
  let pA := (ihom A).map p
  let aq := sectionSpacePostcompose (p ≫ q) q p rfl b
  let dq := sectionSpacePostcompose (p ≫ q) q p rfl (i ≫ b)
  have hcomm : aq ≫ sectionSpaceRestriction i q b = sectionSpaceRestriction i (p ≫ q) b ≫ dq := by
    apply pullback.hom_ext
    · simp only [Category.assoc, aq, dq, sectionSpacePostcompose, sectionSpaceRestriction,
        pullback.lift_fst, pullback.lift_fst_assoc, (pre i).naturality p]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨l⟩ := ((hq j hj).sq_hasLift
    (CommSq.mk (show (a ≫ aq) ≫ sectionSpaceRestriction i q b = j ≫ d ≫ dq by
      rw [Category.assoc, hcomm, ← Category.assoc a, sq.w, Category.assoc]))).exists_lift
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let T := pullback Q.snd (pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint b))
  let s : T ⟶ Q.pt := pullback.fst _ _
  have hs : (monomorphisms SSet.{u}).rlp (pullback.snd Q.π s) := by
    apply rlp_comparison_over i p hp Q s
    intro g v hg
    apply hl g
    apply ((functionSpaceVertexEquiv B Z).trans SSet.yonedaEquiv.symm).injective
    change functionSpaceDiagramPoint (g ≫ q) = functionSpaceDiagramPoint b
    let t := pullback.snd Q.snd (pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint b))
    have hs' : s ≫ Q.snd = t ≫ pullback.fst _ _ := pullback.condition
    have he : v ≫ s ≫ Q.snd = (v ≫ t) ≫ pullback.fst _ _ :=
      (congrArg (v ≫ ·) hs').trans (Category.assoc _ _ _).symm
    rw [← sectionDiagramPoint_post, hg, he, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ functionSpaceDiagramPoint b)
      (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _)) |>.trans (Category.id_comp _)
  let aX := a ≫ pullback.fst ((ihom B).map (p ≫ q)) (functionSpaceDiagramPoint b)
  let dX := d ≫ pullback.fst ((ihom A).map (p ≫ q)) (functionSpaceDiagramPoint (i ≫ b))
  let lY := l.l ≫ pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint b)
  have ha : j ≫ lY = aX ≫ pB := by
    change j ≫ l.l ≫ _ = (a ≫ _) ≫ _
    rw [← Category.assoc, l.fac_left, Category.assoc]
    exact congrArg (a ≫ ·) (show aq ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pB from
      pullback.lift_fst _ _ _) |>.trans (Category.assoc _ _ _).symm
  have hd : dX ≫ pA = lY ≫ (pre i).app Y := by
    have h := congrArg (· ≫ pullback.fst ((ihom A).map q) (functionSpaceDiagramPoint (i ≫ b))) l.fac_right
    simpa only [Category.assoc, sectionSpaceRestriction, sectionSpacePostcompose, pullback.lift_fst,
      pullback.lift_fst_assoc, dq, dX, pA, lY] using h.symm
  let vQ := Q.isPullback.lift dX lY hd
  have hvQ₁ : vQ ≫ Q.fst = dX := Q.isPullback.lift_fst _ _ _
  have hvQ₂ : vQ ≫ Q.snd = lY := Q.isPullback.lift_snd _ _ _
  let vT : V ⟶ T := pullback.lift vQ l.l (Q.isPullback.lift_snd _ _ _)
  have hvT : vT ≫ s = vQ := pullback.lift_fst _ _ _
  have hw : aX ≫ Q.π = j ≫ vT ≫ s := by
    rw [hvT]
    apply Q.hom_ext
    · rw [Category.assoc, Q.π_fst, Category.assoc j, hvQ₁]
      have h := congrArg (· ≫ pullback.fst ((ihom A).map (p ≫ q))
        (functionSpaceDiagramPoint (i ≫ b))) sq.w
      exact (by
        simpa only [Category.assoc, sectionSpaceRestriction, pullback.lift_fst, aX, dX] using h :
        aX ≫ (pre i).app X = j ≫ dX)
    · rw [Category.assoc, Q.π_snd, Category.assoc j, hvQ₂]
      exact ha.symm
  obtain ⟨m⟩ := ((hs j hj).sq_hasLift
    (CommSq.mk (show pullback.lift aX (j ≫ vT) hw ≫ pullback.snd Q.π s = j ≫ vT from
      pullback.lift_snd _ _ _))).exists_lift
  let wX := m.l ≫ pullback.fst Q.π s
  have hwQ : wX ≫ Q.π = vQ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, m.fac_right, hvT]
  have hwY : wX ≫ pB = lY := by
    have h := congrArg (· ≫ Q.snd) hwQ
    rw [Category.assoc, Q.π_snd, hvQ₂] at h
    exact h
  let w : V ⟶ sectionSpace (p ≫ q) b := pullback.lift wX (l.l ≫ pullback.snd _ _) (by
    rw [Functor.map_comp, ← Category.assoc, hwY, Category.assoc, pullback.condition, ← Category.assoc])
  refine CommSq.HasLift.mk' ⟨w, ?_, ?_⟩
  · apply pullback.hom_ext
    · change j ≫ w ≫ _ = aX
      rw [show w ≫ pullback.fst _ _ = wX from pullback.lift_fst _ _ _, ← Category.assoc, m.fac_left,
        pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · have h := congrArg (· ≫ Q.fst) hwQ
      rw [Category.assoc, Q.π_fst, hvQ₁] at h
      simpa only [Category.assoc, sectionSpaceRestriction, pullback.lift_fst, pullback.lift_fst_assoc,
        w, dX] using (show wX ≫ (pre i).app X = dX from h)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem pre_terminal_pointCotensor (X : SSet.{u}) :
    (pre (stdSimplex.δ (0 : Fin 2))).app X ≫ pointCotensorNatIso.hom.app X =
      arrowEndpoint X 1 := by
  rw [comp_pointCotensorNatIso_hom_app]
  have h := uncurry_pre_app (stdSimplex.δ.{u} (0 : Fin 2))
    (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X))
  rw [Category.id_comp] at h
  rw [h]
  change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    stdSimplex.δ (0 : Fin 2) ▷ _ ≫ _ = _
  rw [arrowEndpoint, ← Category.assoc]
  congr 1

private theorem rlp_sectionRestriction_for_arrowTarget {X C : SSet.{u}}
    (q : X ⟶ C) (hq : rightFibrations q)
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction sourceFace q (α ≫ arrowEndpoint C 1))) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction sourceFace ((ihom Δ[1]).map q) α) := by
  let j := stdSimplex.δ.{u} (0 : Fin 2)
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom j q
  let F := ihom (Δ[1] : SSet.{u})
  let E := pointCotensorNatIso.{u}
  have hb : IsPullback (Q.fst ≫ E.hom.app X) Q.snd q (arrowEndpoint C 1) :=
    Q.isPullback.of_iso (Iso.refl _) (E.app X) (Iso.refl _) (E.app C)
      (by simp) (by simp) (E.hom.naturality q)
      (by
        rw [Iso.refl_hom, Category.id_comp]
        exact pre_terminal_pointCotensor C)
  have he : Q.π ≫ Q.snd = F.map q := Q.π_snd
  rw [← he]
  have ht := rlp_monomorphisms_internalHomComparison_of_rightAnodyne
    rightAnodyneExtensions_terminalEndpoint hq Q
  have hr := rightFibrations_internalHomComparison hq Q
  apply rlp_sectionRestriction_of_comp sourceFace Q.π Q.snd hr α
    (rlp_sectionRestriction_of_pullback hb α sourceFace h)
  intro g _
  let P := Functor.PullbackObjObj.ofHasPullback internalHom sourceFace Q.π
  obtain ⟨_, _, _, hP⟩ := isPullback_sectionSpaceRestriction sourceFace Q.π g P
  exact (monomorphisms SSet.{u}).rlp.of_isPullback hP (rlp_monomorphisms_leibnizCotensor ht P)

open HigherToposTheory.Chapter5.ArrowLimits

private theorem uncurry_const_arrowVertex {C : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ C) :
    uncurry (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _) =
      fst (Δ[1] : SSet.{u}) Δ[0] ≫ r := by
  rw [← SSet.yonedaEquiv_symm_zero, arrowVertex, Equiv.symm_apply_apply, uncurry_curry]

private theorem constantArrow_endpoint_one {C : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ C) :
    (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _) ≫ arrowEndpoint C 1 =
      SSet.const (edgeTarget r) := by
  rw [← arrowEndpoint_one_uncurry, uncurry_const_arrowVertex, ← Category.assoc]
  have h : leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ≫ fst _ _ = stdSimplex.δ (0 : Fin 2) := by
    rw [leftCylinderEndpoint, lift_fst, stdSimplex.δ_zero_eq_const]
  rw [h, delta_zero_comp_eq_const_edgeTarget]

private theorem rlp_arrowSectionRestriction_of_sliceTransport {C : SSet.{u}} [C.Quasicategory]
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (r : (Δ[1] : SSet.{u}) ⟶ C)
    (he : IsEquivalenceEdge (α ≫ arrowEndpoint C 1))
    (hsource :
      let b := (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _)
      let q := simplicialOvercategoryProjection (b ≫ arrowEndpoint C 1)
      ∀ f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (b ≫ arrowEndpoint C 1),
        f ≫ q = α ≫ arrowEndpoint C 0 →
          (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction sourceFace (arrowSliceRestrict b) f)) :
    (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction sourceFace (simplicialOvercategoryProjection
        (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _)) α) := by
  let b := (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _)
  let p := b ≫ arrowEndpoint C 1
  let Q := simplicialOvercategory p
  let q := simplicialOvercategoryProjection p
  let t := arrowSliceRestrict b
  let F := ihom (Δ[1] : SSet.{u})
  let π := pullback.fst (arrowEndpoint Q 0) t
  let e := arrowOvercategoryIso b
  have hπ : e.hom ≫ (π ≫ F.map q) = simplicialOvercategoryProjection b := by
    exact arrowOvercategoryIso_hom_projection b
  have hp : IsPullback e.hom (simplicialOvercategoryProjection b) (π ≫ F.map q) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hπ, Category.comp_id]⟩
  have hq : rightFibrations q :=
    (isRightFibration_iff_rightFibrations q).1 (isRightFibration_simplicialOvercategoryProjection p)
  have ht : rightFibrations t := by
    let j := leftCylinderEndpoint 1 (Δ[0] : SSet.{u})
    let : Mono j := mono_of_mono_fac (lift_snd _ _ : j ≫ snd _ _ = 𝟙 _)
    exact (isRightFibration_iff_rightFibrations t).1
      (isRightFibration_simplicialOvercategoryRestrict j (arrowEndpoint_one_uncurry b))
  have htarget : (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction sourceFace q (α ≫ arrowEndpoint C 1)) := by
    dsimp only [q, p, b]
    rw [constantArrow_endpoint_one]
    exact rlp_sourceSectionRestriction_of_isEquivalenceEdge _ _ he
  have hπ' : (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction sourceFace (π ≫ F.map q) α) := by
    apply rlp_sectionRestriction_of_comp sourceFace π (F.map q)
      (rightFibrations.pullback_fst _ _ ht) α
      (rlp_sectionRestriction_for_arrowTarget q hq α htarget)
    intro f hf
    apply rlp_sectionRestriction_of_pullback (IsPullback.of_hasPullback (arrowEndpoint Q 0) t).flip
    apply hsource
    rw [Category.assoc, ← LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc, hf]
  exact rlp_sectionRestriction_of_pullback hp α sourceFace (by rwa [Category.comp_id])

private theorem overcategoryRestrict_comp {A B D C : SSet.{u}} {r : A ⟶ C} {s : B ⟶ C} {p : D ⟶ C}
    (i : A ⟶ B) (j : B ⟶ D) (hi : i ≫ s = r) (hj : j ≫ p = s) :
    simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryRestrict (i ≫ j) ((Category.assoc _ _ _).trans ((hj ▸ hi) : i ≫ j ≫ p = r)) := by
  apply (simplicialOvercategoryHomEquiv r _).injective
  apply Subtype.ext
  have h := simplicialOvercategoryHomEquiv_restrict j hj (𝟙 _)
  rw [Category.id_comp] at h
  simpa only [Category.id_comp, ← Category.assoc, ← Functor.map_comp, prod_comp] using
    calc
      _ = simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val := by
        rw [simplicialOvercategoryHomEquiv_restrict, h]
      _ = (simplicialOvercategoryHomEquiv r _
          (𝟙 _ ≫ simplicialOvercategoryRestrict (i ≫ j) ((Category.assoc _ _ _).trans
            ((hj ▸ hi) : i ≫ j ≫ p = r)))).val := by
        rw [simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Category.id_comp]

private theorem overcategoryRestrict_id {A C : SSet.{u}} (r : A ⟶ C) :
    simplicialOvercategoryRestrict (𝟙 A) (Category.id_comp r) = 𝟙 _ := by
  apply (simplicialOvercategoryHomEquiv r _).injective
  apply Subtype.ext
  have h := simplicialOvercategoryHomEquiv_restrict (𝟙 A) (Category.id_comp r) (𝟙 _)
  rw [Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private def overcategoryReindexIso {A B C : SSet.{u}} (i : A ≅ B) (p : B ⟶ C) :
    simplicialOvercategory p ≅ simplicialOvercategory (i.hom ≫ p) where
  hom := simplicialOvercategoryRestrict i.hom rfl
  inv := simplicialOvercategoryRestrict i.inv (i.inv_hom_id_assoc p)
  hom_inv_id := by
    rw [overcategoryRestrict_comp]
    simp only [Iso.inv_hom_id, overcategoryRestrict_id]
  inv_hom_id := by
    rw [overcategoryRestrict_comp]
    simp only [Iso.hom_inv_id, overcategoryRestrict_id]

private theorem overcategoryRestrict_shared {A B C : SSet.{u}} {r : A ⟶ C} {p : B ⟶ C}
    (i : A ⟶ B) (h : i ≫ p = r) :
    simplicialOvercategoryRestrict i h ≫ (simplicialOvercategoryIsoShared r).hom =
      (simplicialOvercategoryIsoShared p).hom ≫ leftJoinExtensionsRestrict i p ≫
        eqToHom (congrArg leftJoinExtensions h) := by
  subst r
  simpa only [eqToHom_refl, Category.comp_id] using simplicialOvercategoryRestrict_isoShared i p

/-- The restriction from the uncurried arrow slice to the target slice is
represented by the original arrow as a vertex of the target slice. -/
private theorem exists_arrowSliceRepresentableIso {C : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ C) :
    let b := (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _)
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (edgeTarget r)
    let h := constantArrow_endpoint_one r
    ∃ e : simplicialOvercategory
        (SSet.const (edgeToOvercategoryVertex r) : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p) ≅
        simplicialOvercategory (uncurry b),
      e.hom ≫ arrowSliceRestrict b ≫ eqToHom (congrArg simplicialOvercategory h) =
        simplicialOvercategoryProjection (SSet.const (edgeToOvercategoryVertex r)) := by
  dsimp only
  let P := (Δ[0] : SSet.{u})
  let b := (SSet.const (arrowVertex r) : P ⟶ _)
  let p : P ⟶ C := SSet.const (edgeTarget r)
  let Q := simplicialOvercategory p
  let c := edgeToOvercategoryVertex r
  let E := simplicialOvercategoryIsoShared p
  let c' := E.hom.app (op ⦋0⦌) c
  let d := overcategoryConeDiagram p c'
  let v : P ⟶ Q := SSet.const c
  let v' : P ⟶ leftJoinExtensions p := SSet.const c'
  have hv : v ≫ E.hom = v' := SSet.const_comp _ _
  have hd : d = (simplicialJoinStdIso 0 0).hom ≫ r := by
    have h' := simplicialOvercategoryIsoShared_homEquiv p v
    rw [hv] at h'
    have hx : (simplicialOvercategoryHomEquiv p P v).val = (simplicialJoinStdIso 0 0).hom ≫ r := by
      change (simplicialOvercategoryHomEquiv p P (SSet.const c)).val = _
      rw [← SSet.yonedaEquiv_symm_zero c, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨_, _⟩)
    rw [hx] at h'
    have hd' := congrArg (fun a : (simplicialJoinUnderRight P).obj P ⟶ Under.mk p ↦ a.right)
      (Equiv.symm_apply_apply ((simplicialJoinUnderRightAdjunction P).homEquiv P (Under.mk p))
        (Under.homMk d (simplicialJoinInr_overcategoryConeDiagram p c')))
    rw [overcategoryConeDiagram_homEquiv] at hd'
    exact hd'.symm.trans h'
  let a := (Δ[1] : SSet.{u})
  let eP : a ⊗ P ≅ a :=
    { hom := fst a P
      inv := lift (𝟙 a) (stdSimplex.isTerminalObj₀.from a)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  let j := (simplicialJoinStdIso 0 0) ≪≫ eP.symm
  let i := simplicialJoinInr P P
  have hdi : j.hom ≫ uncurry b = d := by
    rw [hd, uncurry_const_arrowVertex, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) (eP.inv_hom_id_assoc r))
  have hi : i ≫ j.hom = leftCylinderEndpoint 1 P := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [j, Iso.trans_hom, Iso.symm_hom, Category.assoc, eP, lift_fst, i, leftCylinderEndpoint]
      change (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom) ≫
        𝟙 _ = _
      rw [Category.comp_id, simplicialJoinInr_joinStdIso00, stdSimplex.δ_zero_eq_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let K := (simplicialOvercategoryIsoShared v) ≪≫ ambientOvercategoryIso E v v' hv ≪≫
    iteratedOvercategoryIso p c' ≪≫
    (simplicialOvercategoryIsoShared d).symm
  let J := overcategoryReindexIso j (uncurry b) ≪≫ eqToIso (congrArg simplicialOvercategory hdi)
  refine ⟨K ≪≫ J.symm, ?_⟩
  let t := arrowSliceRestrict b ≫ eqToHom (congrArg simplicialOvercategory (constantArrow_endpoint_one r))
  have castRestrict {A B : SSet.{u}} {x : B ⟶ C} {y z : A ⟶ C}
      (i : A ⟶ B) (h : i ≫ x = y) (w : y = z) :
      simplicialOvercategoryRestrict i h ≫ eqToHom (congrArg simplicialOvercategory w) =
      simplicialOvercategoryRestrict i (h.trans w) := by subst z; simp
  have ht : t = simplicialOvercategoryRestrict (leftCylinderEndpoint 1 P)
      ((arrowEndpoint_one_uncurry b).trans (constantArrow_endpoint_one r)) := by
    exact castRestrict _ (arrowEndpoint_one_uncurry b) (constantArrow_endpoint_one r)
  let hd' := simplicialJoinInr_overcategoryConeDiagram p c'
  have hj : J.hom ≫ simplicialOvercategoryRestrict i hd' = t := by
    rw [ht]
    dsimp only [J, Iso.trans_hom, eqToIso.hom, overcategoryReindexIso]
    have h' {A B : SSet.{u}} {x y : B ⟶ C} {z : A ⟶ C}
        (w : x = y) (k : A ⟶ B) (h : k ≫ y = z) :
        eqToHom (congrArg simplicialOvercategory w) ≫ simplicialOvercategoryRestrict k h =
          simplicialOvercategoryRestrict k ((congrArg (k ≫ ·) w).trans h) := by subst y; simp
    rw [Category.assoc, h' hdi i hd', overcategoryRestrict_comp]
    have changeIndex {A B : SSet.{u}} {x : B ⟶ C} {z : A ⟶ C}
        {k k' : A ⟶ B} (e : k = k') (h : k ≫ x = z) :
        simplicialOvercategoryRestrict k h =
          simplicialOvercategoryRestrict k' ((congrArg (· ≫ x) e).symm.trans h) := by subst k'; rfl
    exact changeIndex hi _
  have hk : K.hom ≫ simplicialOvercategoryRestrict i hd' = simplicialOvercategoryProjection v := by
    apply (cancel_mono E.hom).1
    simp only [Category.assoc, E, overcategoryRestrict_shared, K, Iso.trans_hom,
      Iso.symm_hom, Iso.inv_hom_id_assoc]
    change (simplicialOvercategoryIsoShared v).hom ≫
      (ambientOvercategoryIso E v v' hv).hom ≫ (iteratedOvercategoryIso p c').hom ≫
      leftJoinExtensionsRestrict (LeanFormalizations.Quasicategories.simplicialJoinInr P P) d ≫
      eqToHom (congrArg leftJoinExtensions hd') = _
    rw [iteratedOvercategoryIso_hom_comp_restrict p c', ambientOvercategoryIso_hom]
    simp only [Category.assoc]
    change (simplicialOvercategoryIsoShared v).hom ≫ leftJoinExtensionsPostcomp v E.hom ≫
      eqToHom (congrArg leftJoinExtensions hv) ≫ leftJoinExtensionsProjection v' = _
    rw [leftJoinExtensions_transport_projection hv, leftJoinExtensionsPostcomp_projection,
      ← Category.assoc, simplicialOvercategoryIsoShared_projection]
  change K.hom ≫ J.inv ≫ t = simplicialOvercategoryProjection v
  rw [← hj, Iso.inv_hom_id_assoc, hk]

private theorem joinPointOpposite :
    simplicialJoinBifunctor.map
        ((SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv) ≫
      (joinOpIso (Δ[0] : SSet.{u}) Δ[0]).inv ≫ SSet.opFunctor.map (simplicialJoinStdIso 0 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv := by
  apply (cancel_mono (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom).1
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · have h := reassoc_of% (joinOpIso_inv_inl (Δ[0] : SSet.{u}) Δ[0])
    change simplicialJoinInl _ _ ≫ _ = simplicialJoinInl _ _ ≫ _
    simp only [Category.assoc, reassoc_of% simplicialJoinInl_naturality, h,
      ← SSet.opFunctor.map_comp_assoc, simplicialJoinInr_joinStdIso00,
      reassoc_of% simplicialJoinInl_joinStdIso00, reassoc_of% delta_one_comp_opIso_inv]
  · have h := reassoc_of% (joinOpIso_inv_inr (Δ[0] : SSet.{u}) Δ[0])
    change simplicialJoinInr _ _ ≫ _ = simplicialJoinInr _ _ ≫ _
    simp only [Category.assoc, reassoc_of% simplicialJoinInr_naturality, h,
      ← SSet.opFunctor.map_comp_assoc, simplicialJoinInl_joinStdIso00,
      reassoc_of% simplicialJoinInr_joinStdIso00, reassoc_of% delta_zero_comp_opIso_inv]

private theorem exists_oppositeArrowSliceIso {C : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ C) :
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (edgeTarget r)
    let Q := simplicialOvercategory p
    let p' : (Δ[0] : SSet.{u}) ⟶ C.op := SSet.const (edgeSource (edgeOp r))
    ∃ e : Q.op ≅ simplicialUndercategory p',
      e.hom ≫ simplicialUndercategoryProjection p' =
        SSet.opFunctor.map (simplicialOvercategoryProjection p) ∧
      (SSet.const (SSet.opObjEquiv.symm (edgeToOvercategoryVertex r)) : (Δ[0] : SSet.{u}) ⟶ Q.op) ≫
        e.hom = SSet.const (edgeToUndercategoryVertex (edgeOp r)) := by
  dsimp only
  let P := (Δ[0] : SSet.{u})
  let p : P ⟶ C := SSet.const (edgeTarget r)
  let Q := simplicialOvercategory p
  let p' : P ⟶ C.op := SSet.const (edgeSource (edgeOp r))
  let i := (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv
  let c := edgeToOvercategoryVertex r
  have hp : i ≫ SSet.opFunctor.map p = p' := by
    dsimp only [p, p', i]
    rw [edgeOp_source, opPointIso_inv_comp_const]
  let e := overcategoryOpIsoUndercategory p
  let E := e ≪≫ eqToIso (congrArg simplicialUndercategory hp)
  have hproj : eqToHom (congrArg simplicialUndercategory hp) ≫ simplicialUndercategoryProjection p' =
      simplicialUndercategoryProjection (i ≫ SSet.opFunctor.map p) := by
    generalize p' = x at hp ⊢
    subst x
    simp
  refine ⟨E, ?_, ?_⟩
  · simp only [E, Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [hproj]
    exact overcategoryOpIsoUndercategory_projection p
  · let v : P ⟶ Q := SSet.const c
    let v' : P ⟶ Q.op := SSet.const (SSet.opObjEquiv.symm c)
    have hv : v' = i ≫ SSet.opFunctor.map v := (opPointIso_inv_comp_const c).symm
    have hx : (simplicialOvercategoryHomEquiv p P v).val = (simplicialJoinStdIso 0 0).hom ≫ r := by
      change (simplicialOvercategoryHomEquiv p P (SSet.const c)).val = _
      rw [← SSet.yonedaEquiv_symm_zero c, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨_, _⟩)
    apply (simplicialUndercategoryHomEquiv p' P).injective
    apply Subtype.ext
    have htr {d d' : P ⟶ C.op} (h : d = d') (m : P ⟶ simplicialUndercategory d) :
        (simplicialUndercategoryHomEquiv d' P
          (m ≫ eqToHom (congrArg simplicialUndercategory h))).val =
          (simplicialUndercategoryHomEquiv d P m).val := by subst d'; simp
    change (simplicialUndercategoryHomEquiv p' P (v' ≫ E.hom)).val = _
    rw [show E.hom = e.hom ≫ eqToHom (congrArg simplicialUndercategory hp) from rfl,
      ← Category.assoc, htr hp (v' ≫ e.hom)]
    have hr : (simplicialUndercategoryHomEquiv p' P
        (SSet.const (edgeToUndercategoryVertex (edgeOp r)))).val =
        (simplicialJoinStdIso 0 0).hom ≫ edgeOp r := by
      rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p').apply_symm_apply
        ⟨_, _⟩)
    rw [hr, hv, simplicialUndercategoryHomEquiv_naturality]
    have hvE :
        (simplicialUndercategoryHomEquiv (i ≫ SSet.opFunctor.map p) Q.op e.hom).val =
          simplicialJoinBifunctor.map (i ×ₘ 𝟙 _) ≫ (joinOpIso Q P).inv ≫
            SSet.opFunctor.map (simplicialOvercategoryHomEquiv p Q (𝟙 _)).val := by
      change ((simplicialUndercategoryHomEquiv _ _)
        ((simplicialUndercategoryHomEquiv _ _).symm ⟨_, _⟩)).val = _
      rw [Equiv.apply_symm_apply]
    rw [hvE]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp]
    change simplicialJoinBifunctor.map ((𝟙 P ≫ i) ×ₘ ((i ≫ SSet.opFunctor.map v) ≫ 𝟙 _)) ≫
      (joinOpIso Q P).inv ≫ _ = _
    rw [Category.id_comp, Category.comp_id]
    have hNat := joinOpIso_inv_naturality v (𝟙 P)
    rw [SSet.opFunctor.map_id] at hNat
    have hMap : simplicialJoinBifunctor.map (i ×ₘ (i ≫ SSet.opFunctor.map v)) =
        simplicialJoinBifunctor.map (i ×ₘ i) ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.opFunctor.map v) := by
      rw [← Functor.map_comp, prod_comp, Category.comp_id]
    rw [hMap, Category.assoc, reassoc_of% hNat, ← SSet.opFunctor.map_comp,
      ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id, hx, SSet.opFunctor.map_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ SSet.opFunctor.map r) joinPointOpposite).trans (Category.assoc _ _ _))

private theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_of_iso
    {X Y : SSet.{u}} (E : X ≅ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) (z : (Δ[0] : SSet.{u}) ⟶ X)
    (h : trivialKanFibrations (cartesianEdgeFiberSquareTop e z)) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (e ≫ E.hom) (z ≫ E.hom)) := by
  let p := stdSimplex.isTerminalObj₀.{u}.from X
  let q := stdSimplex.isTerminalObj₀.{u}.from Y
  have pb : IsPullback E.hom p q (𝟙 (Δ[0] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hz : ∀ x y : Fin 1, x ≤ y := by
    intro x y
    fin_cases x
    fin_cases y
    exact le_rfl
  exact trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isPullback pb e z
    (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (hz _ _))
    (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (hz _ _))
    (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (hz _ _))
    (isTerminalSimplicialOvercategoryFiberStdSimplex _ _ (hz _ _)) h

private theorem rlp_sourceSectionRestriction_of_orthogonal {C : SSet.{u}} [C.Quasicategory]
    (f r : (Δ[1] : SSet.{u}) ⟶ C) (h : IsOrthogonal f r)
    (l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const (edgeTarget r) : Δ[0] ⟶ C))
    (hl : l ≫ simplicialOvercategoryProjection (SSet.const (edgeTarget r)) = f) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction sourceFace
      (simplicialOvercategoryProjection (SSet.const (edgeToOvercategoryVertex r) : (Δ[0] : SSet.{u}) ⟶ _)) l) := by
  let : C.op.Quasicategory := quasicategory_op
  let : (simplicialOvercategory (SSet.const (edgeTarget r) : Δ[0] ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨E, hE, hc⟩ := exists_oppositeArrowSliceIso r
  let g := edgeOp l ≫ E.hom
  have hg : g ≫ simplicialUndercategoryProjection (SSet.const (edgeSource (edgeOp r))) =
      edgeOp f := by
    change (edgeOp l ≫ E.hom) ≫ _ = _
    rw [Category.assoc, hE, edgeOp, Category.assoc, ← SSet.opFunctor.map_comp, hl]
    rfl
  have htk := isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1
    (isOrthogonal_op_iff.2 h) g hg
  have ht := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_iso E.symm g
    (SSet.const (edgeToUndercategoryVertex (edgeOp r))) htk
  have hz := congrArg (· ≫ E.inv) hc
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hz
  change trivialKanFibrations (cartesianEdgeFiberSquareTop
    ((edgeOp l ≫ E.hom) ≫ E.inv) (SSet.const (edgeToUndercategoryVertex (edgeOp r)) ≫ E.inv)) at ht
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hz] at ht
  exact rlp_sourceSectionRestriction_of_opFiber l (edgeToOvercategoryVertex r) ht

private theorem rlp_arrowSliceRestriction_of_orthogonal {C : SSet.{u}} [C.Quasicategory]
    (r : (Δ[1] : SSet.{u}) ⟶ C) :
    let b := (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _)
    ∀ (l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (b ≫ arrowEndpoint C 1)),
      IsOrthogonal (l ≫ simplicialOvercategoryProjection (b ≫ arrowEndpoint C 1)) r →
      (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction sourceFace (arrowSliceRestrict b) l) := by
  dsimp only
  intro l hl
  obtain ⟨e, he⟩ := exists_arrowSliceRepresentableIso r
  let h := constantArrow_endpoint_one r
  let j := eqToIso (congrArg simplicialOvercategory h)
  let p := simplicialOvercategoryProjection (SSet.const (edgeToOvercategoryVertex r) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const (edgeTarget r) : Δ[0] ⟶ C))
  have w : e.inv ≫ p = arrowSliceRestrict (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _) ≫ j.hom := by
    exact (congrArg (e.inv ≫ ·) he).symm.trans (Iso.inv_hom_id_assoc e _)
  have hp : IsPullback e.inv (arrowSliceRestrict (SSet.const (arrowVertex r) : (Δ[0] : SSet.{u}) ⟶ _))
      p j.hom := IsPullback.of_horiz_isIso ⟨w⟩
  apply rlp_sectionRestriction_of_pullback hp l sourceFace
  exact rlp_sourceSectionRestriction_of_orthogonal _ r hl (l ≫ j.hom) (by
    have hproj {x y : (Δ[0] : SSet.{u}) ⟶ C} (w : x = y) :
        eqToHom (congrArg simplicialOvercategory w) ≫ simplicialOvercategoryProjection y =
          simplicialOvercategoryProjection x := by subst y; simp
    exact (Category.assoc _ _ _).trans (congrArg (l ≫ ·) (hproj h)))

/-- An original square with equivalent target component induces an equivalence by
precomposition into any arrow orthogonal to its source component. -/
theorem isIso_map_edgePrecomp_arrowVertex_of_orthogonal {C : SSet.{u}} [C.Quasicategory]
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (r : (Δ[1] : SSet.{u}) ⟶ C) (h : IsOrthogonal (α ≫ arrowEndpoint C 0) r)
    (he : IsEquivalenceEdge (α ≫ arrowEndpoint C 1)) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r))) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  apply (isIso_map_edgePrecomp_iff_representableSectionRestriction α (arrowVertex r)).2
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  exact rlp_arrowSectionRestriction_of_sliceTransport α r he fun f hf ↦
    rlp_arrowSliceRestriction_of_orthogonal r f (hf.symm ▸ h)

/-- **HTT Lemma 5.2.8.19.** The full subcategory on right-class arrows is reflective.
The localization morphisms are exactly the squares with right-class target,
left-class source component, and equivalent target component. -/
theorem IsFactorizationSystem.rightClassLocalization
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR) :
    IsReflectiveSubcategory (rightClassArrowObjects SR) ∧
      ∀ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
        IsLocalizationMorphism (rightClassArrowObjects SR) α ↔ IsRightClassArrowSquare SL SR α :=
  F.rightClassLocalization_of_orthogonalPrecomp isIso_map_edgePrecomp_arrowVertex_of_orthogonal

end SectionTransport

end

end HigherToposTheory
