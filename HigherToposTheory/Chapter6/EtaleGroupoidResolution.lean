module

public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.CechNerveFunctor
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.EffectiveGroupoidResolution
public import HigherToposTheory.Chapter6.EssentiallySmallRealizationFibers
public import HigherToposTheory.Chapter6.EtaleToposSubcategory
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter6.GroupoidResolutionMappings
public import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.LargeSheafificationCovering
public import HigherToposTheory.Chapter6.LargeSheafificationFibers
public import HigherToposTheory.Chapter6.RepresentableToposSheaves

import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.EffectiveGroupoidResolution
import all HigherToposTheory.Chapter6.GeneratedGroupoidResolution
import all HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.LargeSheafification
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.SimplexFaceDiagrams
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Étale groupoid resolutions of simplicial objects in `RTop^ét` (partial toward HTT Lemma 6.3.5.15)

This module formalizes the unconditional simplicial, ∞-topos, and Čech-induction infrastructure
together with the conditional assembly of
[HTT Lemma 6.3.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=643)
(April 9, 2017, stated on printed p. 625 / PDF p. 643, proved on printed pp. 633–635 /
PDF pp. 651–653), modulo the clean bundle `EtaleSheafInputs` packaging the currently unlanded
Wave 3 and Wave 5 results on `Shv̂(LTopᵒᵖ)` (HTT Example `6.3.5.20`, Lemma `6.3.5.21`,
Lemma `6.3.5.25`, Remark `6.3.5.26`, Remark `6.3.5.7`, and Proposition `6.3.1.13`).

## Attribution

- Proof blueprint, minimal dependency analysis, and moving-control design for HTT Lemma 6.3.5.15:
  `@Yonoha`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3692#issuecomment-8026965681`
  and
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8021263839`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.SimplicialObjectRestriction
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleGroupoidResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Unconditional étale right-cancellation and `RTop^ét` factorization (HTT Corollary 6.3.5.9) -/

/-- **Right cancellation of étale edges in `RTop` (HTT Corollary 6.3.5.9 / Remark 6.3.5.10).**
In any commuting triangle `e ≫ f = g` in `rTop.{u}`, if `f` and `g` lie in `rTopEt.{u}`, then
`e` also lies in `rTopEt.{u}`. -/
theorem edge_mem_rTopEt_of_comp_right {v w x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e : Edge v w} {f : Edge w x} {g : Edge v x}
    (t : Edge.CompStruct e f g)
    (hf : f.edge ∈ rTopEt.{u}.obj (op ⦋1⦌))
    (hg : g.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  rw [edge_mem_rTopEt_iff] at hf hg ⊢
  obtain ⟨φ_f, hφ_f, hφ_f_et⟩ := hf
  obtain ⟨φ_g, hφ_g, hφ_g_et⟩ := hg
  obtain ⟨φ_e, hφ_e⟩ := exists_geometricMorphism_edgePushforward e
  have hcomm : AreHomotopic φ_g.pushforward (φ_e.pushforward ≫ φ_f.pushforward) := by
    rw [hφ_g, hφ_e, hφ_f]
    exact (homMk_comp_homMk_rTop_iff e f g).1 (HomotopyCategory.homMk_comp_homMk t)
  exact ⟨φ_e, hφ_e, isEtale_of_comm_pushforward_over_etale φ_f φ_g φ_e hφ_f_et hφ_g_et hcomm⟩

/-- A simplicial map `F : K ⟶ rTop.{u}` lands in the subcomplex `rTopEt.{u}` if and only if every
1-simplex of `K` maps into `rTopEt.{u}`. -/
theorem range_le_rTopEt_of_edges {K : SSet.{u + 2}} (F : K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hF : ∀ e : K _⦋1⦌, F.app (op ⦋1⦌) e ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    Subcomplex.range F ≤ rTopEt.{u} := by
  rintro ⟨d⟩ _ ⟨σ, rfl⟩
  rw [mem_rTopEt_iff]
  intro α
  have hnat : (rTop.{u} : SSet.{u + 2}).map α.op (F.app (op d) σ) =
      F.app (op ⦋1⦌) (K.map α.op σ) :=
    (ConcreteCategory.congr_hom (F.naturality α.op) σ).symm
  rw [hnat]
  have hmem := hF (K.map α.op σ)
  have hpush := (edge_mem_rTopEt_iff (Edge.mk' (F.app (op ⦋1⦌) (K.map α.op σ)))).1 hmem
  rwa [edgePushforward_mk'] at hpush

/-- Strict lift of a simplicial map `F : K ⟶ rTop.{u}` into `rTopEt.{u}` when all its edges are
étale. -/
@[expose] def liftToRTopEt {K : SSet.{u + 2}} (F : K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hF : ∀ e : K _⦋1⦌, F.app (op ⦋1⦌) e ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    K ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
  Subcomplex.lift F (range_le_rTopEt_of_edges F hF)

@[reassoc (attr := simp)]
theorem liftToRTopEt_ι {K : SSet.{u + 2}} (F : K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hF : ∀ e : K _⦋1⦌, F.app (op ⦋1⦌) e ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    liftToRTopEt F hF ≫ rTopEt.{u}.ι = F :=
  Subcomplex.lift_ι F (range_le_rTopEt_of_edges F hF)

/-- The vertex `[n]` of `N(Δ)ᵒᵖ`. -/
@[expose] def simplexOpVertex (n : ℕ) : ((simplexCategoryNerve.{v}).op) _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌))

/-- The 1-simplex of `N(Δ)ᵒᵖ` corresponding to a morphism `φ : [m] ⟶ [n]` in `Δ`
(pointing from `[n]` to `[m]` in `N(Δ)ᵒᵖ`). -/
@[expose] def simplexOpEdge {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    ((simplexCategoryNerve.{v}).op) _⦋1⦌ :=
  SSet.opObjEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map φ))

/-- `simplexOpEdge φ` as an `SSet.Edge` from `[n]` to `[m]` in `N(Δ)ᵒᵖ`. -/
private def simplexOpEdgeObj {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    Edge (simplexOpVertex.{v} n) (simplexOpVertex.{v} m) :=
  Edge.mk (simplexOpEdge φ)
    (by
      apply SSet.opObjEquiv.injective
      rw [simplexOpEdge, simplexOpVertex, Equiv.apply_symm_apply]
      apply ComposableArrows.ext₀
      rfl)
    (by
      apply SSet.opObjEquiv.injective
      rw [simplexOpEdge, simplexOpVertex, Equiv.apply_symm_apply]
      apply ComposableArrows.ext₀
      rfl)

private theorem exists_simplexOpVertex_eq (v : (simplexCategoryNerve.{v}).op _⦋0⦌) :
    ∃ n : ℕ, v = simplexOpVertex.{v} n := by
  let a : ComposableArrows (AsSmall.{v} SimplexCategory) 0 := SSet.opObjEquiv v
  let d : SimplexCategory := AsSmall.down.obj (a.obj 0)
  refine ⟨d.len, ?_⟩
  apply SSet.opObjEquiv.injective
  rw [simplexOpVertex, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ (ULift.ext (SimplexCategory.mk_len d).symm)

private theorem simplexOpEdge_src {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (SSet.yonedaEquiv.symm (simplexOpEdge.{v} φ)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      simplexOpVertex.{v} n := by
  have h := congrArg SSet.yonedaEquiv (simplexOpEdgeObj.{v} φ).δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h
  exact h

private theorem simplexOpEdge_tgt {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (SSet.yonedaEquiv.symm (simplexOpEdge.{v} φ)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      simplexOpVertex.{v} m := by
  have h := congrArg SSet.yonedaEquiv (simplexOpEdgeObj.{v} φ).δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h
  exact h

/-- Every 1-simplex of `N(Δ)ᵒᵖ` arises from a morphism `φ : [m] ⟶ [n]` in `Δ`. -/
private theorem exists_simplexOpEdge_eq (e : ((simplexCategoryNerve.{v}).op) _⦋1⦌) :
    ∃ (m n : ℕ) (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌), e = simplexOpEdge φ := by
  let a : ComposableArrows (AsSmall.{v} SimplexCategory) 1 := SSet.opObjEquiv e
  let d₀ : SimplexCategory := AsSmall.down.obj (a.obj 0)
  let d₁ : SimplexCategory := AsSmall.down.obj (a.obj 1)
  let h01 : a.obj 0 ⟶ a.obj 1 := a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  refine ⟨d₀.len, d₁.len,
    eqToHom (SimplexCategory.mk_len d₀).symm ≫ AsSmall.down.map h01 ≫
      eqToHom (SimplexCategory.mk_len d₁), ?_⟩
  apply SSet.opObjEquiv.injective
  dsimp only [simplexOpEdge]
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ (ULift.ext (SimplexCategory.mk_len d₀).symm)
    (ULift.ext (SimplexCategory.mk_len d₁).symm) ?_
  change h01 = eqToHom _ ≫ AsSmall.up.map (eqToHom _ ≫ AsSmall.down.map h01 ≫ eqToHom _) ≫ eqToHom _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- A composable pair `ψ : [k] ⟶ [m]` and `φ : [m] ⟶ [n]` in `Δ` defines a 2-simplex in `N(Δ)ᵒᵖ`
witnessing `simplexOpEdge φ ≫ simplexOpEdge ψ = simplexOpEdge (ψ ≫ φ)`. -/
private def simplexOpCompStruct {k m n : ℕ}
    (ψ : (⦋k⦌ : SimplexCategory) ⟶ ⦋m⦌) (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    Edge.CompStruct
      (simplexOpEdgeObj.{v} φ)
      (simplexOpEdgeObj.{v} ψ)
      (simplexOpEdgeObj.{v} (ψ ≫ φ)) where
  simplex := SSet.opObjEquiv.symm
    (ComposableArrows.mk₂ (AsSmall.up.map ψ) (AsSmall.up.map φ))
  d₂ := by
    change (simplexCategoryNerve.{v}.op).δ (2 : Fin 3)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₂ (AsSmall.up.map ψ) (AsSmall.up.map φ))) =
      simplexOpEdge φ
    apply SSet.opObjEquiv.injective
    rw [simplexOpEdge, Equiv.apply_symm_apply]
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  d₀ := by
    change (simplexCategoryNerve.{v}.op).δ (0 : Fin 3)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₂ (AsSmall.up.map ψ) (AsSmall.up.map φ))) =
      simplexOpEdge ψ
    apply SSet.opObjEquiv.injective
    rw [simplexOpEdge, Equiv.apply_symm_apply]
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  d₁ := by
    change (simplexCategoryNerve.{v}.op).δ (1 : Fin 3)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₂ (AsSmall.up.map ψ) (AsSmall.up.map φ))) =
      simplexOpEdge (ψ ≫ φ)
    apply SSet.opObjEquiv.injective
    rw [simplexOpEdge, Equiv.apply_symm_apply]
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (AsSmall.up.map ψ ≫ AsSmall.up.map φ) = AsSmall.up.map (ψ ≫ φ)
    rw [Functor.map_comp]

/-- **Factorization of simplicial objects into `RTop^ét` via vertex morphisms (HTT Corollary 6.3.5.9).**
If a simplicial object `X : SimplicialObjectIn rTop.{u}` sends every vertex inclusion
`const [0] [n] k : [0] ⟶ [n]` to an étale edge `X_n ⟶ X_0` in `rTopEt.{u}`, then every edge of
`X` lies in `rTopEt.{u}`, so `X` lifts strictly to `SimplicialObjectIn rTopEt.{u}`. -/
theorem simplicialObject_factorsThrough_rTopEt_of_vertex_edges
    (X : SimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hVert : ∀ (n : ℕ) (k : Fin (n + 1)),
      X.app (op ⦋1⦌) (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)) ∈
        rTopEt.{u}.obj (op ⦋1⦌)) :
    ∃ X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}), X' ≫ rTopEt.{u}.ι = X := by
  have hEdges : ∀ e : ((simplexCategoryNerve.{u + 2}).op) _⦋1⦌,
      X.app (op ⦋1⦌) e ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    intro e
    obtain ⟨m, n, φ, rfl⟩ := exists_simplexOpEdge_eq e
    let i : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0
    have hcomp : i ≫ φ = SimplexCategory.const ⦋0⦌ ⦋n⦌ (φ.toOrderHom 0) := by
      ext j; fin_cases j; rfl
    let t := (simplexOpCompStruct i φ).map X
    have hf : ((simplexOpEdgeObj i).map X).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := hVert m 0
    have hg : ((simplexOpEdgeObj (i ≫ φ)).map X).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
      change X.app (op ⦋1⦌) (simplexOpEdge (i ≫ φ)) ∈ _
      rw [hcomp]
      exact hVert n (φ.toOrderHom 0)
    exact edge_mem_rTopEt_of_comp_right t hf hg
  exact ⟨liftToRTopEt X hEdges, liftToRTopEt_ι X hEdges⟩

/-- Helper for faces of 2-simplices in `Δ[1]`. -/
private theorem stdSimplexOne_δ_apply (f : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) (k : Fin 3)
    (g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (h : SimplexCategory.δ k ≫ f = g) :
    (Δ[1] : SSet.{v}).δ k (stdSimplex.objEquiv.{v}.symm f) = stdSimplex.objEquiv.{v}.symm g := by
  apply stdSimplex.objEquiv.{v}.injective
  rw [Equiv.apply_symm_apply]
  change SimplexCategory.δ k ≫ stdSimplex.objEquiv.{v} (stdSimplex.objEquiv.{v}.symm f) = g
  rw [Equiv.apply_symm_apply, h]

/-- **Factorization of simplicial natural transformations into `RTop^ét` (HTT Corollary 6.3.5.9).**
Let `α : N(Δ)ᵒᵖ ⊗ Δ[1] ⟶ rTop.{u}` be a transformation between two simplicial objects whose
edges all lie in `rTopEt.{u}`. If the degree-0 component `α_0 : X_0 ⟶ X'_0` lies in `rTopEt.{u}`,
then `α` factors strictly through `rTopEt.{u}.ι`. -/
theorem simplicialMap_factorsThrough_rTopEt_of_degreeZero_etale
    (α : (simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))
    (h0 : Subcomplex.range (SSet.ι₀ ≫ α) ≤ rTopEt.{u})
    (h1 : Subcomplex.range (SSet.ι₁ ≫ α) ≤ rTopEt.{u})
    (hdeg0 : α.app (op ⦋1⦌) (simplexOpEdge (𝟙 (⦋0⦌ : SimplexCategory)),
        stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory))) ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    ∃ α' : (simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (rTopEt.{u} : SSet.{u + 2}), α' ≫ rTopEt.{u}.ι = α := by
  have hEdges : ∀ e : ((simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2})) _⦋1⦌,
      α.app (op ⦋1⦌) e ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    rintro ⟨eA, e1⟩
    let f1 : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ := stdSimplex.objEquiv e1
    have h1cases : e1 = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ∨
        e1 = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) ∨
        e1 = stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)) := by
      have h01 : f1.toOrderHom 0 ≤ f1.toOrderHom 1 := f1.toOrderHom.monotone (by decide)
      have hf0 : f1.toOrderHom 0 = 0 ∨ f1.toOrderHom 0 = 1 := by
        have hlt : (f1.toOrderHom 0 : ℕ) < 2 := (f1.toOrderHom 0).isLt
        match hval : f1.toOrderHom 0 with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      have hf1 : f1.toOrderHom 1 = 0 ∨ f1.toOrderHom 1 = 1 := by
        match hval : f1.toOrderHom 1 with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      rcases hf0 with h0' | h0' <;> rcases hf1 with h1' | h1'
      · left; apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]
        ext j; fin_cases j <;> simp [f1, h0', h1']
      · right; right; apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]
        ext j; fin_cases j <;> simp [f1, h0', h1']
      · exfalso; rw [h0', h1'] at h01; exact absurd h01 (by decide)
      · right; left; apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]
        ext j; fin_cases j <;> simp [f1, h0', h1']
    rcases h1cases with rfl | rfl | rfl
    · have heq : (eA, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
          SSet.ι₀.app (op ⦋1⦌) eA := by
        apply Prod.ext rfl
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> rfl
      rw [heq]
      exact h0 (op ⦋1⦌) ⟨eA, rfl⟩
    · have heq : (eA, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) =
          SSet.ι₁.app (op ⦋1⦌) eA := by
        apply Prod.ext rfl
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> rfl
      rw [heq]
      exact h1 (op ⦋1⦌) ⟨eA, rfl⟩
    · obtain ⟨m, n, φ, rfl⟩ := exists_simplexOpEdge_eq eA
      let i : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0
      let c : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌ := i ≫ φ
      let v0 : (Δ[1] : SSet.{u + 2}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      let v1 : (Δ[1] : SSet.{u + 2}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
      let e00 : Edge v0 v0 := Edge.mk (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
        (by apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl)
        (by apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl)
      let e11 : Edge v1 v1 := Edge.mk (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
        (by apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl)
        (by apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl)
      let e01 : Edge v0 v1 := Edge.mk (stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)))
        (by apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl)
        (by apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl)
      let pairEdge {a b : ((simplexCategoryNerve.{u + 2}).op) _⦋0⦌}
          {p q : (Δ[1] : SSet.{u + 2}) _⦋0⦌}
          (ea : Edge a b) (eb : Edge p q) :
          Edge (X := (simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2})) (a, p) (b, q) :=
        Edge.mk (ea.edge, eb.edge) (Prod.ext ea.src_eq eb.src_eq) (Prod.ext ea.tgt_eq eb.tgt_eq)
      -- First triangle: `(c, 0→0) ≫ (id_0, 0→1) = (c, 0→1)`
      let tA1 := simplexOpCompStruct (𝟙 (⦋0⦌ : SimplexCategory)) c
      let s1f : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩
      let t1 : Edge.CompStruct
          (pairEdge (simplexOpEdgeObj c) e00)
          (pairEdge (simplexOpEdgeObj (𝟙 (⦋0⦌ : SimplexCategory))) e01)
          (pairEdge (simplexOpEdgeObj (𝟙 ⦋0⦌ ≫ c)) e01) :=
        { simplex := (tA1.simplex, stdSimplex.objEquiv.symm s1f)
          d₂ := Prod.ext tA1.d₂ (stdSimplexOne_δ_apply s1f 2 _ (by ext j; fin_cases j <;> rfl))
          d₀ := Prod.ext tA1.d₀ (stdSimplexOne_δ_apply s1f 0 _ (by ext j; fin_cases j <;> rfl))
          d₁ := Prod.ext tA1.d₁ (stdSimplexOne_δ_apply s1f 1 _ (by ext j; fin_cases j <;> rfl)) }
      have hc00 : ((pairEdge (simplexOpEdgeObj c) e00).map α).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
        have heq : (simplexOpEdge c, e00.edge) =
            SSet.ι₀.app (op ⦋1⦌) (simplexOpEdge c) := by
          apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
        change α.app (op ⦋1⦌) (simplexOpEdge c, e00.edge) ∈ _
        rw [heq]
        exact h0 (op ⦋1⦌) ⟨simplexOpEdge c, rfl⟩
      have hc01 : ((pairEdge (simplexOpEdgeObj c) e01).map α).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
        have hcomp := edge_mem_rTopEt_of_compStruct (t1.map α) hc00 hdeg0
        simpa only [Category.id_comp] using hcomp
      -- Second triangle: `(φ, 0→1) ≫ (i, 1→1) = (c, 0→1)`
      let tA2 := simplexOpCompStruct i φ
      let s2f : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩
      let t2 : Edge.CompStruct
          (pairEdge (simplexOpEdgeObj φ) e01)
          (pairEdge (simplexOpEdgeObj i) e11)
          (pairEdge (simplexOpEdgeObj c) e01) :=
        { simplex := (tA2.simplex, stdSimplex.objEquiv.symm s2f)
          d₂ := Prod.ext tA2.d₂ (stdSimplexOne_δ_apply s2f 2 _ (by ext j; fin_cases j <;> rfl))
          d₀ := Prod.ext tA2.d₀ (stdSimplexOne_δ_apply s2f 0 _ (by ext j; fin_cases j <;> rfl))
          d₁ := Prod.ext tA2.d₁ (stdSimplexOne_δ_apply s2f 1 _ (by ext j; fin_cases j <;> rfl)) }
      have hi11 : ((pairEdge (simplexOpEdgeObj i) e11).map α).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
        have heq : (simplexOpEdge i, e11.edge) =
            SSet.ι₁.app (op ⦋1⦌) (simplexOpEdge i) := by
          apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
        change α.app (op ⦋1⦌) (simplexOpEdge i, e11.edge) ∈ _
        rw [heq]
        exact h1 (op ⦋1⦌) ⟨simplexOpEdge i, rfl⟩
      exact edge_mem_rTopEt_of_comp_right (t2.map α) hi11 hc01
  exact ⟨liftToRTopEt α hEdges, liftToRTopEt_ι α hEdges⟩

/-- Equivalence specialization of `simplicialMap_factorsThrough_rTopEt_of_degreeZero_etale`: if the
degree-0 component `α_0 : X_0 ⟶ X'_0` is an equivalence in `rTop.{u}`, then `α` lifts strictly to
`rTopEt.{u}`. -/
theorem simplicialMap_factorsThrough_rTopEt_of_degreeZero_equiv
    (α : (simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))
    (h0 : Subcomplex.range (SSet.ι₀ ≫ α) ≤ rTopEt.{u})
    (h1 : Subcomplex.range (SSet.ι₁ ≫ α) ≤ rTopEt.{u})
    (hIso : IsIso (homMk (Edge.mk' (α.app (op ⦋1⦌) (simplexOpEdge (𝟙 (⦋0⦌ : SimplexCategory)),
        stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory))))))) :
    ∃ α' : (simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (rTopEt.{u} : SSet.{u + 2}), α' ≫ rTopEt.{u}.ι = α :=
  simplicialMap_factorsThrough_rTopEt_of_degreeZero_etale α h0 h1
    (edge_mem_rTopEt_of_isIso (Edge.mk' _))

/-! #### Reflection of nonempty limit diagrams and groupoid objects along `rTopEt.ι` -/

private def joinMixedEdge {J T : SSet.{v}} (j : (Δ[0] : SSet.{v}) ⟶ J)
    (v : (Δ[0] : SSet.{v}) ⟶ T) : (Δ[1] : SSet.{v}) ⟶ simplicialJoin J T :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (j ×ₘ v)

private theorem joinEdge_cases {J T : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ simplicialJoin J T) :
    (∃ a : (Δ[1] : SSet.{v}) ⟶ J, e = a ≫ simplicialJoinInl J T) ∨
    (∃ a : (Δ[1] : SSet.{v}) ⟶ T, e = a ≫ simplicialJoinInr J T) ∨
    (∃ j : (Δ[0] : SSet.{v}) ⟶ J, ∃ v : (Δ[0] : SSet.{v}) ⟶ T, e = joinMixedEdge j v) := by
  have h := sameColor_induction
    (fun k (a _ : (Δ[k] : SSet.{v}) ⟶ simplicialJoin J T) ↦
      ∀ h : k = 1, (∃ j : Δ[k] ⟶ J, a = j ≫ simplicialJoinInl J T) ∨
        (∃ j : Δ[k] ⟶ T, a = j ≫ simplicialJoinInr J T) ∨
        (∃ j : (Δ[0] : SSet.{v}) ⟶ J, ∃ v : (Δ[0] : SSet.{v}) ⟶ T,
          eqToHom (by subst k; rfl) ≫ a = joinMixedEdge j v))
    (fun _ x _ _ ↦ Or.inl ⟨x, rfl⟩)
    (fun _ y _ _ ↦ Or.inr (Or.inl ⟨y, rfl⟩))
    (fun k l x _ y _ h ↦ by
      have hk : k = 0 := by omega
      have hl : l = 0 := by omega
      subst k; subst l
      exact Or.inr (Or.inr ⟨x, y, by simp [joinMixedEdge, splice]⟩)) e e rfl rfl
  rcases h with h | h | ⟨j, v, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨j, v, (Category.id_comp e).symm.trans h⟩)

private theorem joinStdIso_1_0_δ_castSucc (i : Fin 2) :
    stdSimplex.δ.{v} i.castSucc ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 1 0).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ.{v} i ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    fin_cases i <;> decide
  have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ.{v} i ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 1 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).hom ≫
        stdSimplex.δ.{v} i.castSucc := by
    simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, h] using
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{v}
        (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [hnat, Iso.inv_hom_id_assoc]

private theorem joinStdIso_1_0_δ_two :
    stdSimplex.δ.{v} (2 : Fin 3) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 1 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by decide
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{v} 1 0, h]
  rfl

/-- Right cancellation stated directly on a 2-simplex `τ : Δ[2] ⟶ rTop.{u}`. -/
private theorem edge_mem_rTopEt_of_twoSimplex (τ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))
    (h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ) ∈ rTopEt.{u}.obj (op ⦋1⦌))
    (h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ) ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let v (k : Fin 3) : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k) ≫ τ)
  have hface (i : Fin 2) (j : Fin 3) (k : Fin 3)
      (h : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.const ⦋0⦌ ⦋2⦌ k) :
      (rTop.{u} : SSet.{u + 2}).δ i (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ)) = v k := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv ((stdSimplex.map (SimplexCategory.δ i) ≫
      stdSimplex.map (SimplexCategory.δ j)) ≫ τ) = v k
    rw [← Functor.map_comp, h]
  let e2 : Edge (v 0) (v 1) := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))
    (hface 1 2 0 (by decide)) (hface 0 2 1 (by decide))
  let e0 : Edge (v 1) (v 2) := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ))
    (hface 1 0 1 (by decide)) (hface 0 0 2 (by decide))
  let e1 : Edge (v 0) (v 2) := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ))
    (hface 1 1 0 (by decide)) (hface 0 1 2 (by decide))
  let t : Edge.CompStruct e2 e0 e1 :=
    { simplex := SSet.yonedaEquiv τ
      d₂ := by
        change (rTop.{u} : SSet.{u + 2}).δ 2 (SSet.yonedaEquiv τ) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₀ := by
        change (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv τ) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₁ := by
        change (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv τ) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl }
  exact edge_mem_rTopEt_of_comp_right t h0 h1

/-- **Reflection of nonempty limit diagrams along `rTopEt.ι` (HTT Corollary 6.3.5.9).**
For any nonempty diagram shape `K`, if a cone `q : Δ⁰ ⋆ K ⟶ rTopEt.{u}` becomes a limit diagram
after composition with `rTopEt.{u}.ι`, then `q` is already a limit diagram in `rTopEt.{u}`. -/
theorem isLimitDiagram_of_comp_rTopEt_ι {K : SSet.{u + 2}} (k₀ : K _⦋0⦌)
    (q : simplicialLeftCone K ⟶ (rTopEt.{u} : SSet.{u + 2}))
    (hq : IsLimitDiagram (q ≫ rTopEt.{u}.ι)) :
    IsLimitDiagram q := by
  let i := rTopEt.{u}.ι
  let p := simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialOvercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)
  have hd : (simplicialOvercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, hy, simplicialOvercategoryHomEquiv_postcomp,
      ← simplicialOvercategoryVertexEquiv_apply_val, hc]
  have hdLim : IsInfinityLimit (p ≫ i) d :=
    (isInfinityLimit_iff_isLimitDiagram (p ≫ i) d).2 (hd.symm ▸ hq)
  rw [← hc]
  apply (isInfinityLimit_iff_isLimitDiagram p c).1
  intro n f hf
  obtain ⟨g, hg⟩ := hdLim n (f ≫ simplicialOvercategoryPostcomp p i) (by
    change (simplicialOvercategoryPostcomp p i).app (op ⦋0⦌)
      (f.app (op ⦋0⦌) (boundaryLastVertex n)) = d
    rw [hf])
  let G : simplicialJoin (Δ[n + 1] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (simplicialOvercategoryHomEquiv (p ≫ i) Δ[n + 1] g).val
  have hGinr : simplicialJoinInr (Δ[n + 1] : SSet.{u + 2}) K ≫ G = p ≫ i :=
    (simplicialOvercategoryHomEquiv (p ≫ i) Δ[n + 1] g).property
  let F : simplicialJoin (∂Δ[n + 1] : SSet.{u + 2}) K ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
    (simplicialOvercategoryHomEquiv p (∂Δ[n + 1] : SSet.{u + 2}) f).val
  have hGF : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((boundary (n + 1)).ι ×ₘ 𝟙 K) ≫ G = F ≫ i := by
    have h1 := simplicialOvercategoryHomEquiv_naturality (p ≫ i) (boundary (n + 1)).ι g
    have h2 := simplicialOvercategoryHomEquiv_postcomp p i f
    exact h1.symm.trans ((congrArg (fun x ↦ (simplicialOvercategoryHomEquiv (p ≫ i) _ x).val) hg).trans h2)
  have hMixed : ∀ (j : (Δ[0] : SSet.{u + 2}) ⟶ Δ[n + 1]) (v : (Δ[0] : SSet.{u + 2}) ⟶ K),
      SSet.yonedaEquiv (joinMixedEdge j v ≫ G) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    intro j v
    let j' : (Δ[0] : SSet.{u + 2}) ⟶ (∂Δ[n + 1] : SSet.{u + 2}) :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv j, by
        intro hsurj
        have hcard := Fintype.card_le_of_surjective _ hsurj
        simp only [Fintype.card_fin] at hcard
        omega⟩
    have hj' : j' ≫ (boundary (n + 1)).ι = j := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hfac : joinMixedEdge j v ≫ G = (joinMixedEdge j' v ≫ F) ≫ i := by
      dsimp only [joinMixedEdge]
      have hprod : ((j' ≫ (boundary (n + 1)).ι) ×ₘ v :
          ((Δ[0] : SSet.{u + 2}), (Δ[0] : SSet.{u + 2})) ⟶ (Δ[n + 1], K)) =
          (j' ×ₘ v) ≫ ((boundary (n + 1)).ι ×ₘ 𝟙 K) := by
        ext <;> simp
      rw [← hj', hprod, Functor.map_comp, Category.assoc, Category.assoc, hGF]
      simp only [Category.assoc]
    rw [hfac, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (joinMixedEdge j' v ≫ F)).property
  have hGedges : ∀ e : (simplicialJoin (Δ[n + 1] : SSet.{u + 2}) K) _⦋1⦌,
      G.app (op ⦋1⦌) e ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    intro e
    have heq : G.app (op ⦋1⦌) e = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ G) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [heq]
    rcases joinEdge_cases (SSet.yonedaEquiv.symm e) with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨j, v, ha⟩
    · rw [ha]
      let τ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (a ×ₘ SSet.const k₀) ≫ G
      have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = a ≫ simplicialJoinInl Δ[n + 1] K ≫ G := by
        dsimp only [τ]
        rw [← Category.assoc, joinStdIso_1_0_δ_two, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
        rfl
      have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = joinMixedEdge (stdSimplex.δ 0 ≫ a) (SSet.const k₀) ≫ G := by
        dsimp only [τ, joinMixedEdge]
        change (stdSimplex.δ (Fin.castSucc (0 : Fin 2))) ≫ _ = _
        rw [← Category.assoc, joinStdIso_1_0_δ_castSucc (0 : Fin 2), Category.assoc,
          ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
          ← Functor.map_comp]
        have hp : ((stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ (a ×ₘ SSet.const k₀) :
            ((Δ[0] : SSet.{u + 2}), (Δ[0] : SSet.{u + 2})) ⟶ (Δ[n + 1], K)) =
            ((stdSimplex.δ 0 ≫ a) ×ₘ SSet.const k₀) := by ext <;> simp
        rw [hp, Category.assoc]
      have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ = joinMixedEdge (stdSimplex.δ 1 ≫ a) (SSet.const k₀) ≫ G := by
        dsimp only [τ, joinMixedEdge]
        change (stdSimplex.δ (Fin.castSucc (1 : Fin 2))) ≫ _ = _
        rw [← Category.assoc, joinStdIso_1_0_δ_castSucc (1 : Fin 2), Category.assoc,
          ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
          ← Functor.map_comp]
        have hp : ((stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ (a ×ₘ SSet.const k₀) :
            ((Δ[0] : SSet.{u + 2}), (Δ[0] : SSet.{u + 2})) ⟶ (Δ[n + 1], K)) =
            ((stdSimplex.δ 1 ≫ a) ×ₘ SSet.const k₀) := by ext <;> simp
        rw [hp, Category.assoc]
      rw [Category.assoc, ← hτ2]
      exact edge_mem_rTopEt_of_twoSimplex τ (hτ0 ▸ hMixed _ _) (hτ1 ▸ hMixed _ _)
    · rw [ha, Category.assoc, hGinr, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (a ≫ p)).property
    · rw [ha]
      exact hMixed j v
  let G' : simplicialJoin (Δ[n + 1] : SSet.{u + 2}) K ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
    liftToRTopEt G hGedges
  have hG'inr : simplicialJoinInr (Δ[n + 1] : SSet.{u + 2}) K ≫ G' = p :=
    (cancel_mono i).1 (by rw [Category.assoc, liftToRTopEt_ι, hGinr])
  let g' : (Δ[n + 1] : SSet.{u + 2}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p Δ[n + 1]).symm ⟨G', hG'inr⟩
  refine ⟨g', (simplicialOvercategoryHomEquiv p _).injective (Subtype.ext ?_)⟩
  rw [simplicialOvercategoryHomEquiv_naturality]
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    ((boundary (n + 1)).ι ×ₘ 𝟙 K) ≫ ((simplicialOvercategoryHomEquiv p Δ[n + 1]) g').val = F
  dsimp only [g']
  rw [Equiv.apply_symm_apply]
  exact (cancel_mono i).1 (by rw [Category.assoc, liftToRTopEt_ι, hGF])

/-- **Reflection of groupoid objects along `rTopEt.ι` (HTT Corollary 6.3.5.9).**
A simplicial object `X : SimplicialObjectIn rTopEt.{u}` is a groupoid object in `rTopEt.{u}`
whenever `X ≫ rTopEt.{u}.ι` is a groupoid object in `rTop.{u}`. -/
theorem isGroupoidObject_of_comp_rTopEt_ι (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι)) :
    IsGroupoidObject X := by
  intro n S T s hUnion hInter
  refine isLimitDiagram_of_comp_rTopEt_ι (nerveVertex (AsSmall.up.obj WalkingCospan.one)) _ ?_
  rw [← faceSquareDiagram_comp]
  exact hX n S T s hUnion hInter

/-! ### Section 2: Fully faithful reflection, diagram lifting, and Yoneda realization comparison -/

/-- **Unconditional reflection of groupoid objects along any fully faithful functor.** -/
theorem isGroupoidObject_of_comp_isFullyFaithful {T E : SSet.{v}} [T.Quasicategory] [E.Quasicategory]
    {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j)
    (X : SimplicialObjectIn T) (hX : IsGroupoidObject (X ≫ j)) :
    IsGroupoidObject X := by
  intro n S T_s s hUnion hInter
  refine isLimitDiagram_of_fullyFaithful hj _ ?_
  rw [← faceSquareDiagram_comp]
  exact hX n S T_s s hUnion hInter

/-- The essential image object property of a simplicial map `j : T ⟶ E` in `E.HomotopyCategory`. -/
@[expose] def essImageProperty {T E : SSet.{v}} (j : T ⟶ E) : ObjectProperty E.HomotopyCategory :=
  fun y ↦ ∃ x : T _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) x) ≅ y)

/-- The full subcategory of `E` spanned by the essential image of `j : T ⟶ E`. -/
abbrev essImageSubcategory {T E : SSet.{v}} (j : T ⟶ E) : E.Subcomplex :=
  fullSubcategory E (essImageProperty j)

/-- Factorization of `j : T ⟶ E` through its essential-image full subcategory. -/
@[expose] def toEssImage {T E : SSet.{v}} (j : T ⟶ E) : T ⟶ (essImageSubcategory j : SSet.{v}) :=
  Subcomplex.lift j (range_le_fullSubcategory_of_vertices _ j fun x ↦ ⟨x, ⟨Iso.refl _⟩⟩)

@[reassoc (attr := simp)]
theorem toEssImage_ι {T E : SSet.{v}} (j : T ⟶ E) :
    toEssImage j ≫ (essImageSubcategory j).ι = j :=
  Subcomplex.lift_ι _ _

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    SSet.mapHomotopyCategory (f ≫ g) =
      SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem uncurry_functionSpaceVertex_eq {A B : SSet.{v}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
      fst A (Δ[0] : SSet.{v}) ≫ f := by
  change uncurry (curry (fst A (Δ[0] : SSet.{v}) ≫ f)) = _
  exact uncurry_curry _

private theorem uncurry_ihom_map_eq {K A B : SSet.{v}} (g : A ⟶ B) :
    uncurry ((ihom K).map g) = (ihom.ev K).app A ≫ g := by
  rw [uncurry_eq]
  exact (ihom.ev K).naturality g

/-- A fully faithful functor `j : T ⟶ E` between quasicategories induces a categorical equivalence
onto its essential-image full subcategory `essImageSubcategory j`. -/
theorem isCategoricalEquivalence_toEssImage {T E : SSet.{v}} [T.Quasicategory] [E.Quasicategory]
    {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j) :
    SimplicialMap.IsCategoricalEquivalence (toEssImage j) := by
  let F := essImageSubcategory j
  let q := toEssImage j
  have hEss : (SSet.mapHomotopyCategory q).EssSurj := ⟨fun y ↦ by
    induction y using SSet.HomotopyCategory.rec with | mk v =>
    obtain ⟨x, ⟨e⟩⟩ := (mem_fullSubcategory_obj_zero (essImageProperty j) v.val).1 v.property
    have hFF : (SSet.mapHomotopyCategory F.ι).FullyFaithful :=
      (isFullyFaithful_fullSubcategory_ι (essImageProperty j)).ordinary.some
    have hqι : (SSet.mapHomotopyCategory F.ι).obj ((SSet.mapHomotopyCategory q).obj
        (SSet.HomotopyCategory.mk x)) =
        SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) x) := by
      rw [← Functor.comp_obj, ← mapHomotopyCategory_comp_eq, toEssImage_ι]
      rfl
    have hyι : (SSet.mapHomotopyCategory F.ι).obj (SSet.HomotopyCategory.mk v) =
        SSet.HomotopyCategory.mk v.val := rfl
    refine ⟨SSet.HomotopyCategory.mk x, ⟨hFF.preimageIso (eqToIso hqι ≪≫ e ≪≫ eqToIso hyι.symm)⟩⟩⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse, and_iff_right hEss]
  intro x y
  have hMap : LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F.ι
          (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) := by
    change LeanFormalizations.Quasicategories.rightMappingSpaceMap (q ≫ F.ι) x y = _
    exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp q F.ι x y
  have := isIso_rightMappingSpaceMap_fullSubcategory_ι (essImageProperty j)
    (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  have hjMap := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).1 hj x y
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hjMap ⊢
  rw [hMap] at hjMap
  exact (categoricalEquivalences.cancel_right_of_respectsIso
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap F.ι
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))).1 hjMap

/-- Postcomposition with a full subcategory inclusion `(fullSubcategory E P).ι` is fully faithful
on functor quasicategories `Fun(K, -)`. -/
private theorem isFullyFaithful_ihom_map_fullSubcategory_ι {E : SSet.{v}} [E.Quasicategory]
    (P : ObjectProperty E.HomotopyCategory) (K : SSet.{v}) :
    SimplicialMap.IsFullyFaithful ((ihom K).map (fullSubcategory E P).ι) := by
  let F := fullSubcategory E P
  let Q : ObjectProperty ((ihom K).obj E).HomotopyCategory := fun f ↦
    ∀ k : K _⦋0⦌, P (SSet.HomotopyCategory.mk
      (((functionSpaceVertexEquiv K E).symm (SSet.HomotopyCategory.objEquiv f)).app (op ⦋0⦌) k))
  let G := fullSubcategory ((ihom K).obj E) Q
  have hRange : Subcomplex.range ((ihom K).map F.ι) ≤ G := by
    apply range_le_fullSubcategory_of_vertices Q ((ihom K).map F.ι)
    intro f k
    have hf : (functionSpaceVertexEquiv K E).symm (((ihom K).map F.ι).app (op ⦋0⦌) f) =
        (functionSpaceVertexEquiv K (F : SSet.{v})).symm f ≫ F.ι := by
      apply (functionSpaceVertexEquiv K E).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc,
        ← uncurry_eq, ← Equiv.apply_symm_apply (functionSpaceVertexEquiv K (F : SSet.{v})) f,
        uncurry_functionSpaceVertex_eq, Equiv.apply_symm_apply,
        uncurry_functionSpaceVertex_eq, Category.assoc]
    change P (SSet.HomotopyCategory.mk (((functionSpaceVertexEquiv K E).symm
      (((ihom K).map F.ι).app (op ⦋0⦌) f)).app (op ⦋0⦌) k))
    rw [hf]
    exact (mem_fullSubcategory_obj_zero P _).1
      (((functionSpaceVertexEquiv K (F : SSet.{v})).symm f).app (op ⦋0⦌) k).property
  let toG : (ihom K).obj (F : SSet.{v}) ⟶ (G : SSet.{v}) := Subcomplex.lift ((ihom K).map F.ι) hRange
  have hInv : Subcomplex.range (uncurry G.ι) ≤ F := by
    apply range_le_fullSubcategory_of_vertices P (uncurry G.ι)
    rintro ⟨k, g⟩
    have hg := (mem_fullSubcategory_obj_zero Q g.val).1 g.property k
    have heval : (uncurry G.ι).app (op ⦋0⦌) (k, g) =
        ((functionSpaceVertexEquiv K E).symm g.val).app (op ⦋0⦌) k := by
      have h1 : SSet.yonedaEquiv.symm (k, g) ≫ uncurry G.ι =
          SSet.yonedaEquiv.symm k ≫ (functionSpaceVertexEquiv K E).symm g.val := by
        have hpair : (SSet.yonedaEquiv.symm (k, g) : (Δ[0] : SSet.{v}) ⟶ K ⊗ (G : SSet.{v})) =
            lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm g) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_fst, Equiv.apply_symm_apply]
            rfl
          · apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_snd, Equiv.apply_symm_apply]
            rfl
        have hgval : SSet.yonedaEquiv.symm g ≫ G.ι = SSet.yonedaEquiv.symm g.val := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        have hfact : lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm g.val) =
            lift (SSet.yonedaEquiv.symm k) (𝟙 (Δ[0] : SSet.{v})) ≫
              (K ◁ SSet.yonedaEquiv.symm g.val) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hpair, uncurry_eq, ← Category.assoc, lift_whiskerLeft, hgval, hfact, Category.assoc,
          ← uncurry_eq, ← Equiv.apply_symm_apply (functionSpaceVertexEquiv K E) g.val,
          uncurry_functionSpaceVertex_eq, lift_fst_assoc, Equiv.apply_symm_apply]
      have h2 := congrArg SSet.yonedaEquiv h1
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h2
    rw [heval]
    exact hg
  let fromG : (G : SSet.{v}) ⟶ (ihom K).obj (F : SSet.{v}) := curry (Subcomplex.lift (uncurry G.ι) hInv)
  have htoG_ι : toG ≫ G.ι = (ihom K).map F.ι := Subcomplex.lift_ι _ _
  have hfromG_map : fromG ≫ (ihom K).map F.ι = G.ι := by
    apply uncurry_injective
    dsimp only [fromG]
    rw [uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc, ← uncurry_eq, uncurry_curry,
      Subcomplex.lift_ι]
  have hIso : IsIso toG := by
    refine ⟨⟨fromG, ?_, ?_⟩⟩
    · apply uncurry_injective
      apply (cancel_mono F.ι).1
      have hL : uncurry (toG ≫ fromG) ≫ F.ι = uncurry ((toG ≫ fromG) ≫ (ihom K).map F.ι) := by
        symm
        rw [uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc, ← uncurry_eq]
      rw [hL, Category.assoc, hfromG_map, htoG_ι, uncurry_id_eq_ev, ← uncurry_ihom_map_eq]
    · apply (cancel_mono G.ι).1
      rw [Category.assoc, htoG_ι, hfromG_map, Category.id_comp]
  have : ((ihom K).obj (F : SSet.{v})).Quasicategory := functorSimplicialSet_quasicategory K _
  have : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
  have hGff : SimplicialMap.IsFullyFaithful G.ι := isFullyFaithful_fullSubcategory_ι Q
  have hToGff : SimplicialMap.IsFullyFaithful toG :=
    categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso toG)
  rw [← htoG_ι]
  exact SimplicialMap.IsFullyFaithful.comp hToGff hGff

/-- **Postcomposition with a fully faithful functor is fully faithful on functor quasicategories.** -/
theorem isFullyFaithful_ihom_map {T E : SSet.{v}} [T.Quasicategory] [E.Quasicategory]
    {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j) (K : SSet.{v}) :
    SimplicialMap.IsFullyFaithful ((ihom K).map j) := by
  have : ((ihom K).obj T).Quasicategory := functorSimplicialSet_quasicategory K T
  have : ((ihom K).obj (fullVertexImage j : SSet.{v})).Quasicategory :=
    functorSimplicialSet_quasicategory K _
  have : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
  have hEq : SimplicialMap.IsCategoricalEquivalence ((ihom K).map (toFullVertexImage j)) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff j).2 hj).functorSimplicialSet_postcomp K
  have hFac : (ihom K).map (toFullVertexImage j) ≫ (ihom K).map (fullVertexImage j).ι =
      (ihom K).map j := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [← hFac]
  exact SimplicialMap.IsFullyFaithful.comp
    (categoricalEquivalences.fullyFaithful hEq.categoricalEquivalences)
    (isFullyFaithful_ihom_map_fullSubcategory_ι _ K)

/-- Postcomposition `(ihom K).map j` sends the vertex of `X : K ⟶ T` to the vertex of `X ≫ j`. -/
theorem ihom_map_functionSpaceVertexEquiv {K T E : SSet.{v}} (j : T ⟶ E) (X : K ⟶ T) :
    ((ihom K).map j).app (op ⦋0⦌) (functionSpaceVertexEquiv K T X) =
      functionSpaceVertexEquiv K E (X ≫ j) := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc,
    ← uncurry_eq, uncurry_functionSpaceVertex_eq, uncurry_functionSpaceVertex_eq, Category.assoc]

/-- Evaluation at a vertex `k : K _⦋0⦌` commutes with postcomposition `(ihom K).map j`. -/
theorem ihom_map_comp_evalAtVertex {K T E : SSet.{v}} (j : T ⟶ E) (k : K _⦋0⦌) :
    (ihom K).map j ≫ evalAtVertex k E = evalAtVertex k T ≫ j := by
  dsimp only [evalAtVertex, PointwiseIsomorphisms.evaluation]
  rw [← Category.assoc]
  have h1 : (ihom K).map j ≫ lift (SSet.const k) (𝟙 ((ihom K).obj E)) =
      lift (SSet.const k) (𝟙 ((ihom K).obj T)) ≫ (K ◁ (ihom K).map j) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h1, Category.assoc, ← uncurry_eq, uncurry_ihom_map_eq, Category.assoc]

/-- **Lifting diagrams into the essential image of a fully faithful functor.**
Given a fully faithful functor `j : T ⟶ E` of quasicategories and a diagram `W : K ⟶ E` whose
vertices all lie in the essential image of `j`, there exists `X' : K ⟶ T` with
`AreHomotopic (X' ≫ j) W`. -/
theorem exists_lift_diagram_of_essImage_isFullyFaithful {K T E : SSet.{v}}
    [T.Quasicategory] [E.Quasicategory] {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j)
    (W : K ⟶ E) (hW : ∀ k : K _⦋0⦌, essImageProperty j (SSet.HomotopyCategory.mk (W.app (op ⦋0⦌) k))) :
    ∃ X' : K ⟶ T, AreHomotopic (X' ≫ j) W := by
  let F := essImageSubcategory j
  let W₀ : K ⟶ (F : SSet.{v}) := Subcomplex.lift W (range_le_fullSubcategory_of_vertices _ W hW)
  have hW₀ : W₀ ≫ F.ι = W := Subcomplex.lift_ι _ _
  have hEq : SimplicialMap.IsCategoricalEquivalence ((ihom K).map (toEssImage j)) :=
    (isCategoricalEquivalence_toEssImage hj).functorSimplicialSet_postcomp K
  have : ((ihom K).obj T).Quasicategory := functorSimplicialSet_quasicategory K T
  have : ((ihom K).obj (F : SSet.{v})).Quasicategory := functorSimplicialSet_quasicategory K _
  have : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
  have hEss : (SSet.mapHomotopyCategory ((ihom K).map (toEssImage j))).EssSurj :=
    (hEq.isEquivalence_mapHomotopyCategory).essSurj
  let vW := functionSpaceVertexEquiv K (F : SSet.{v}) W₀
  obtain ⟨vX, ⟨e⟩⟩ := hEss.mem_essImage (SSet.HomotopyCategory.mk vW)
  let X' : K ⟶ T := (functionSpaceVertexEquiv K T).symm (SSet.HomotopyCategory.objEquiv vX)
  refine ⟨X', ?_⟩
  have hComp : ((ihom K).map F.ι).app (op ⦋0⦌) (((ihom K).map (toEssImage j)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv K T X')) = functionSpaceVertexEquiv K E (X' ≫ j) := by
    rw [ihom_map_functionSpaceVertexEquiv, ihom_map_functionSpaceVertexEquiv, Category.assoc,
      toEssImage_ι]
  have hWι : ((ihom K).map F.ι).app (op ⦋0⦌) vW = functionSpaceVertexEquiv K E W := by
    dsimp only [vW]
    rw [ihom_map_functionSpaceVertexEquiv, hW₀]
  have hvX : vX = SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K T X') := by
    dsimp only [X']
    rw [Equiv.apply_symm_apply]
    rfl
  let e1 : (SSet.mapHomotopyCategory ((ihom K).map F.ι)).obj
        ((SSet.mapHomotopyCategory ((ihom K).map (toEssImage j))).obj vX) ≅
      (SSet.mapHomotopyCategory ((ihom K).map F.ι)).obj (SSet.HomotopyCategory.mk vW) :=
    (SSet.mapHomotopyCategory ((ihom K).map F.ι)).mapIso e
  have hL : (SSet.mapHomotopyCategory ((ihom K).map F.ι)).obj
        ((SSet.mapHomotopyCategory ((ihom K).map (toEssImage j))).obj vX) =
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K E (X' ≫ j)) := by
    rw [hvX]
    exact congrArg SSet.HomotopyCategory.mk hComp
  have hR : (SSet.mapHomotopyCategory ((ihom K).map F.ι)).obj (SSet.HomotopyCategory.mk vW) =
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K E W) :=
    congrArg SSet.HomotopyCategory.mk hWι
  let eE : SSet.HomotopyCategory.mk (X := (ihom K).obj E) (functionSpaceVertexEquiv K E (X' ≫ j)) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K E W) :=
    eqToIso hL.symm ≪≫ e1 ≪≫ eqToIso hR
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom eE.hom
  refine (areHomotopic_iff_exists_equivalenceEdge (X' ≫ j) W).2 ?_
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  refine ⟨d.edge, d.src_eq, d.tgt_eq, ?_⟩
  have hIsoD : IsIso (homMk d) := by rw [hd]; infer_instance
  exact isIso_homMk_of_edge_eq d (Edge.mk' d.edge) rfl hIsoD

/-- **Lifting natural transformations into the essential image of a fully faithful functor.**
Given a fully faithful functor `j : T ⟶ E`, a diagram `X : K ⟶ T`, a diagram `W : K ⟶ E` whose
vertices lie in the essential image of `j`, and an edge `f : X ≫ j ⟶ W` in `Fun(K, E)`, there
exist `X' : K ⟶ T`, an edge `α : X ⟶ X'` in `Fun(K, T)`, and an isomorphism
`e : mk (X' ≫ j) ≅ mk W` in `h(Fun(K, E))` identifying `α ≫ j` with `f` up to `e`.
In particular, `AreHomotopic (X' ≫ j) W`, and at every vertex `k : K _⦋0⦌`, `α_k` is an
equivalence in `T` if and only if `f_k` is an equivalence in `E`. -/
theorem exists_lift_arrow_of_essImage_isFullyFaithful {K T E : SSet.{v}}
    [T.Quasicategory] [E.Quasicategory] {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j)
    (X : K ⟶ T) (W : K ⟶ E)
    (hW : ∀ k : K _⦋0⦌, essImageProperty j (SSet.HomotopyCategory.mk (W.app (op ⦋0⦌) k)))
    (f : Edge (X := (ihom K).obj E) (functionSpaceVertexEquiv K E (X ≫ j))
      (functionSpaceVertexEquiv K E W)) :
    ∃ (X' : K ⟶ T)
      (α : Edge (X := (ihom K).obj T) (functionSpaceVertexEquiv K T X)
        (functionSpaceVertexEquiv K T X'))
      (e : SSet.HomotopyCategory.mk (X := (ihom K).obj E) (functionSpaceVertexEquiv K E (X' ≫ j)) ≅
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K E W)),
      AreHomotopic (X' ≫ j) W ∧
      eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X)).symm ≫
        (SSet.mapHomotopyCategory ((ihom K).map j)).map (homMk α) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X')) ≫
        e.hom = homMk f ∧
      (∀ k : K _⦋0⦌,
        IsIso (homMk (α.map (evalAtVertex k T))) ↔ IsIso (homMk (f.map (evalAtVertex k E)))) := by
  have : ((ihom K).obj T).Quasicategory := functorSimplicialSet_quasicategory K T
  have : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory K E
  have : (functorSimplicialSet K E).Quasicategory := functorSimplicialSet_quasicategory K E
  obtain ⟨X', hX'⟩ := exists_lift_diagram_of_essImage_isFullyFaithful hj W hW
  obtain ⟨de, hde_src, hde_tgt, hde_iso⟩ := (areHomotopic_iff_exists_equivalenceEdge (X' ≫ j) W).1 hX'
  have hde_src' : ((ihom K).obj E).δ 1 de = functionSpaceVertexEquiv K E (X' ≫ j) := by
    change (functorSimplicialSet K E).δ 1 de = _
    rw [hde_src, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hde_tgt' : ((ihom K).obj E).δ 0 de = functionSpaceVertexEquiv K E W := by
    change (functorSimplicialSet K E).δ 0 de = _
    rw [hde_tgt, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  let eEdge : Edge (X := (ihom K).obj E) (functionSpaceVertexEquiv K E (X' ≫ j))
      (functionSpaceVertexEquiv K E W) := Edge.mk de hde_src' hde_tgt'
  have : IsIso (homMk eEdge) := isIso_homMk_of_edge_eq (Edge.mk' de) eEdge rfl hde_iso
  let e : SSet.HomotopyCategory.mk (X := (ihom K).obj E) (functionSpaceVertexEquiv K E (X' ≫ j)) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K E W) := asIso (homMk eEdge)
  have hFF : (SSet.mapHomotopyCategory ((ihom K).map j)).FullyFaithful :=
    (isFullyFaithful_ihom_map hj K).ordinary.some
  let targetHom :
      (SSet.mapHomotopyCategory ((ihom K).map j)).obj
          (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K T X)) ⟶
        (SSet.mapHomotopyCategory ((ihom K).map j)).obj
          (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv K T X')) :=
    eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X)) ≫
      homMk f ≫ e.inv ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X')).symm
  let αHom := hFF.preimage targetHom
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom αHom
  have hcomm : eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X)).symm ≫
      (SSet.mapHomotopyCategory ((ihom K).map j)).map (homMk α) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X')) ≫
      e.hom = homMk f := by
    rw [hα, hFF.map_preimage]
    dsimp only [targetHom]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  refine ⟨X', α, e, hX', hcomm, fun k ↦ ?_⟩
  let evE := SSet.mapHomotopyCategory (evalAtVertex k E)
  let evT := SSet.mapHomotopyCategory (evalAtVertex k T)
  let jH := SSet.mapHomotopyCategory j
  have heq : (SSet.mapHomotopyCategory ((ihom K).map j) ⋙ evE) = (evT ⋙ jH) := by
    rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, ihom_map_comp_evalAtVertex]
  have hnat : evE.map ((SSet.mapHomotopyCategory ((ihom K).map j)).map (homMk α)) =
      eqToHom (Functor.congr_obj heq _) ≫ jH.map (evT.map (homMk α)) ≫
      eqToHom (Functor.congr_obj heq _).symm :=
    Functor.congr_hom heq (homMk α)
  have hevComm := congrArg evE.map hcomm
  simp only [Functor.map_comp, eqToHom_map] at hevComm
  rw [hnat] at hevComm
  have hIsoE : IsIso (jH.map (evT.map (homMk α))) ↔ IsIso (evE.map (homMk f)) := by
    rw [← hevComm]
    constructor
    · intro _; infer_instance
    · intro h
      have h1 : IsIso (eqToHom _ ≫ (eqToHom _ ≫ jH.map (evT.map (homMk α)) ≫ eqToHom _) ≫
          eqToHom _ ≫ evE.map e.hom) := h
      have h2 : IsIso ((eqToHom _ ≫ jH.map (evT.map (homMk α)) ≫ eqToHom _) ≫
          eqToHom _ ≫ evE.map e.hom) := (isIso_comp_left_iff _ _).1 h1
      have h3 : IsIso (eqToHom _ ≫ jH.map (evT.map (homMk α)) ≫ eqToHom _) :=
        (isIso_comp_right_iff _ (eqToHom _ ≫ evE.map e.hom)).1 h2
      have h4 : IsIso (jH.map (evT.map (homMk α)) ≫ eqToHom _) := (isIso_comp_left_iff _ _).1 h3
      exact (isIso_comp_right_iff _ _).1 h4
  have hFFj : jH.FullyFaithful := hj.ordinary.some
  have : jH.Full := hFFj.full
  have : jH.Faithful := hFFj.faithful
  have hReflect : IsIso (evT.map (homMk α)) ↔ IsIso (jH.map (evT.map (homMk α))) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_fully_faithful jH _⟩
  dsimp only [evT, evE] at hReflect hIsoE
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hReflect hIsoE
  exact hReflect.trans hIsoE

/-! #### Yoneda comparison of geometric realizations along a fully faithful functor -/

/-- Pointwise action of the terminal-object homotopy `N(Δ_+)ᵒᵖ ⊗ Δ[1] ⟶ N(Δ_+)ᵒᵖ`. -/
private def augTerminalApp (d : SimplexCategoryᵒᵖ)
    (p : (augmentedSimplicialObjectIndex.{v} ⊗ (Δ[1] : SSet.{v})).obj d) :
    augmentedSimplicialObjectIndex.{v}.obj d :=
  let x : ComposableArrows (AsSmall.{v} AugmentedSimplexCategory)ᵒᵖ d.unop.len := p.1
  let s : d.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.2
  let objFn : Fin (d.unop.len + 1) → (AsSmall.{v} AugmentedSimplexCategory)ᵒᵖ :=
    fun i ↦ if s.toOrderHom i = 0 then x.obj i else op (AsSmall.up.obj WithInitial.star)
  let toStar (a : (AsSmall.{v} AugmentedSimplexCategory)ᵒᵖ) :
      a ⟶ op (AsSmall.up.obj WithInitial.star) :=
    (AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj a.unop))).op
  { obj := objFn
    map := fun {i j} hij ↦
      if hj : s.toOrderHom j = 0 then
        have hi : s.toOrderHom i = 0 :=
          Fin.le_zero_iff.mp (hj ▸ s.toOrderHom.monotone (leOfHom hij))
        eqToHom (by dsimp [objFn]; exact ite_eq_left hi) ≫ x.map hij ≫
          eqToHom (by dsimp [objFn]; exact (ite_eq_left hj).symm)
      else
        toStar (objFn i) ≫ eqToHom (by dsimp [objFn]; exact (ite_eq_right hj).symm)
    map_id := fun i ↦ by
      by_cases hi : s.toOrderHom i = 0
      · simp only [hi, ↓reduceDIte, x.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · simp only [hi, ↓reduceDIte]
        have hsub : Subsingleton (objFn i ⟶ objFn i) := by
          have hobj : objFn i = op (AsSmall.up.obj WithInitial.star) := by
            dsimp [objFn]; exact ite_eq_right hi
          rw [hobj]
          exact ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (WithInitial.starInitial.hom_ext _ _))⟩
        exact Subsingleton.elim _ _
    map_comp := fun {i j k} hij hjk ↦ by
      by_cases hk : s.toOrderHom k = 0
      · have hj : s.toOrderHom j = 0 :=
          Fin.le_zero_iff.mp (hk ▸ s.toOrderHom.monotone (leOfHom hjk))
        simp only [hk, hj, ↓reduceDIte, x.map_comp, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
      · have hsub : Subsingleton (objFn i ⟶ objFn k) := by
          have hobj : objFn k = op (AsSmall.up.obj WithInitial.star) := by
            dsimp [objFn]; exact ite_eq_right hk
          rw [hobj]
          exact ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (WithInitial.starInitial.hom_ext _ _))⟩
        exact Subsingleton.elim _ _ }

/-- Explicit simplicial homotopy contracting `N(Δ_+)ᵒᵖ` onto its terminal augmentation vertex `[-1]`. -/
private def augTerminalHomotopy :
    augmentedSimplicialObjectIndex.{v} ⊗ (Δ[1] : SSet.{v}) ⟶
      augmentedSimplicialObjectIndex.{v} where
  app d := TypeCat.ofHom (augTerminalApp d)
  naturality d₁ d₂ φ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, p2⟩
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · change (if (φ.unop ≫ stdSimplex.objEquiv p2).toOrderHom i = 0 then _ else _) =
        (if (stdSimplex.objEquiv p2).toOrderHom (φ.unop.toOrderHom i) = 0 then _ else _)
      rfl
    · by_cases hj : (stdSimplex.objEquiv p2).toOrderHom (φ.unop.toOrderHom j) = 0
      · have hj' : (φ.unop ≫ stdSimplex.objEquiv p2).toOrderHom j = 0 := hj
        change (if h : (φ.unop ≫ stdSimplex.objEquiv p2).toOrderHom j = 0 then _ else _) =
          eqToHom _ ≫ (if h : (stdSimplex.objEquiv p2).toOrderHom (φ.unop.toOrderHom j) = 0
            then _ else _) ≫ eqToHom _
        simp only [hj, hj', ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · have hj' : (φ.unop ≫ stdSimplex.objEquiv p2).toOrderHom j ≠ 0 := hj
        let q := ((augmentedSimplicialObjectIndex.{v} ⊗ (Δ[1] : SSet.{v})).map φ) (x, p2)
        have hobj : (augTerminalApp d₂ q).obj j = op (AsSmall.up.obj WithInitial.star) :=
          ite_eq_right hj'
        have hsub : Subsingleton ((augTerminalApp d₂ q).obj i ⟶ (augTerminalApp d₂ q).obj j) := by
          rw [hobj]
          exact ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (WithInitial.starInitial.hom_ext _ _))⟩
        exact hsub.elim _ _

private theorem augTerminalHomotopy_ι₀ :
    SSet.ι₀ ≫ augTerminalHomotopy.{v} = 𝟙 augmentedSimplicialObjectIndex.{v} := by
  ext d x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · change (if (0 : Fin 2) = 0 then x.obj i else op (AsSmall.up.obj WithInitial.star)) = x.obj i
    simp
  · change (augTerminalApp d (SSet.ι₀.app d x)).map hij = eqToHom _ ≫ x.map hij ≫ eqToHom _
    dsimp only [augTerminalApp]
    have h0 : ∀ k : Fin (d.unop.len + 1),
        (stdSimplex.objEquiv ((SSet.ι₀.app d x).2)).toOrderHom k = 0 := fun _ ↦ rfl
    simp only [h0, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private theorem augTerminalHomotopy_ι₁ :
    SSet.ι₁ ≫ augTerminalHomotopy.{v} = SSet.const augmentedEmptyVertex.{v} := by
  ext d x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · change (if (1 : Fin 2) = 0 then x.obj i else op (AsSmall.up.obj WithInitial.star)) =
      op (AsSmall.up.obj WithInitial.star)
    simp
  · have hsub : Subsingleton
        (((SSet.ι₁ ≫ augTerminalHomotopy.{v}).app d x).obj i ⟶
         ((SSet.ι₁ ≫ augTerminalHomotopy.{v}).app d x).obj j) := by
      have h1 : ((SSet.ι₁ ≫ augTerminalHomotopy.{v}).app d x).obj j =
          op (AsSmall.up.obj WithInitial.star) := by
        change (if (1 : Fin 2) = 0 then x.obj j else op (AsSmall.up.obj WithInitial.star)) = _
        simp
      rw [h1]
      exact ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (WithInitial.starInitial.hom_ext _ _))⟩
    exact Subsingleton.elim _ _

private theorem augTerminalHomotopy_empty {X : SSet.{v}} :
    ((SSet.const augmentedEmptyVertex.{v} : X ⟶ augmentedSimplicialObjectIndex.{v}) ⊗ₘ
      𝟙 (Δ[1] : SSet.{v})) ≫ augTerminalHomotopy.{v} =
      SSet.const augmentedEmptyVertex.{v} := by
  ext d p
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · change (if _ then op (AsSmall.up.obj WithInitial.star) else op (AsSmall.up.obj WithInitial.star)) =
      op (AsSmall.up.obj WithInitial.star)
    simp
  · have hsub : Subsingleton
        ((((SSet.const augmentedEmptyVertex.{v} : X ⟶ augmentedSimplicialObjectIndex.{v}) ⊗ₘ
          𝟙 (Δ[1] : SSet.{v})) ≫ augTerminalHomotopy.{v} |>.app d p).obj i ⟶
         (((SSet.const augmentedEmptyVertex.{v} : X ⟶ augmentedSimplicialObjectIndex.{v}) ⊗ₘ
          𝟙 (Δ[1] : SSet.{v})) ≫ augTerminalHomotopy.{v} |>.app d p).obj j) := by
      have h1 : (((SSet.const augmentedEmptyVertex.{v} : X ⟶ augmentedSimplicialObjectIndex.{v}) ⊗ₘ
          𝟙 (Δ[1] : SSet.{v})) ≫ augTerminalHomotopy.{v} |>.app d p).obj j =
          op (AsSmall.up.obj WithInitial.star) := by
        change (if _ then op (AsSmall.up.obj WithInitial.star)
          else op (AsSmall.up.obj WithInitial.star)) = _
        simp
      rw [h1]
      exact ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (WithInitial.starInitial.hom_ext _ _))⟩
    exact Subsingleton.elim _ _

/-- The constant augmented simplicial diagram functor `C ⟶ Fun(N(Δ_+)ᵒᵖ, C)`. -/
@[expose] def constAugDiagram (C : SSet.{v}) : C ⟶ augmentedSimplicialObjectCategory C :=
  curry (snd augmentedSimplicialObjectIndex.{v} C)

@[simp]
theorem constAugDiagram_vertex (C : SSet.{v}) (y : C _⦋0⦌) :
    (constAugDiagram C).app (op ⦋0⦌) y =
      functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} C (SSet.const y) := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [← SSet.yonedaEquiv_symm_comp, constAugDiagram, uncurry_natural_left, uncurry_curry,
    uncurry_functionSpaceVertex_eq, whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
    SSet.comp_const]

theorem constAugDiagram_comp_evalEmpty (C : SSet.{v}) :
    constAugDiagram C ≫ evalAtVertex augmentedEmptyVertex.{v} C = 𝟙 C := by
  dsimp only [constAugDiagram, evalAtVertex, PointwiseIsomorphisms.evaluation]
  rw [← Category.assoc]
  have h1 : curry (snd augmentedSimplicialObjectIndex.{v} C) ≫
        lift (SSet.const augmentedEmptyVertex.{v}) (𝟙 _) =
      lift (SSet.const augmentedEmptyVertex.{v}) (𝟙 C) ≫
        (augmentedSimplicialObjectIndex.{v} ◁ curry (snd augmentedSimplicialObjectIndex.{v} C)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h1, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

/-- The constant simplicial diagram functor `C ⟶ Fun(N(Δ)ᵒᵖ, C)`. -/
@[expose] def constSimplicialDiagram (C : SSet.{v}) : C ⟶ simplicialObjectCategory C :=
  curry (snd (simplexCategoryNerve.{v}).op C)

theorem constAugDiagram_comp_forgetMap (C : SSet.{v}) :
    constAugDiagram C ≫ forgetMap C = constSimplicialDiagram C := by
  apply uncurry_injective
  dsimp only [constAugDiagram, constSimplicialDiagram, forgetMap]
  rw [uncurry_natural_left, uncurry_pre, uncurry_curry, ← Category.assoc,
    whisker_exchange, Category.assoc, ← uncurry_eq, uncurry_curry, whiskerRight_snd]

theorem constSimplicialDiagram_comp_ihom_map {T E : SSet.{v}} (j : T ⟶ E) :
    constSimplicialDiagram T ≫ (ihom (simplexCategoryNerve.{v}).op).map j =
      j ≫ constSimplicialDiagram E := by
  apply uncurry_injective
  dsimp only [constSimplicialDiagram]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc,
    ← uncurry_eq, uncurry_curry, uncurry_curry, whiskerLeft_snd]

/-- The homotopy unit `𝟙 ⟹ ev_{[-1]} ≫ constAugDiagram` on `Fun(N(Δ_+)ᵒᵖ, C)`. -/
private def augTerminalUnitH (C : SSet.{v}) :
    augmentedSimplicialObjectCategory C ⊗ (Δ[1] : SSet.{v}) ⟶
      augmentedSimplicialObjectCategory C :=
  curry (lift
    (lift (fst augmentedSimplicialObjectIndex.{v} _) (snd _ _ ≫ snd _ _) ≫ augTerminalHomotopy.{v})
    (snd _ _ ≫ fst _ _) ≫ (ihom.ev augmentedSimplicialObjectIndex.{v}).app C)

private theorem augTerminalUnitH_ι₀ (C : SSet.{v}) :
    SSet.ι₀ ≫ augTerminalUnitH C = 𝟙 (augmentedSimplicialObjectCategory C) := by
  let B := augmentedSimplicialObjectIndex.{v}
  let A := augmentedSimplicialObjectCategory C
  apply uncurry_injective
  dsimp only [augTerminalUnitH]
  rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, ← Category.assoc]
  have h1 : B ◁ (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫
        lift (lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ augTerminalHomotopy.{v})
          (snd B (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      𝟙 (B ⊗ A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, Category.id_comp]
      have h2 : B ◁ (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫
            lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          fst B A ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀_fst, SSet.ι₀_snd, SSet.comp_const]
      rw [h2, Category.assoc, augTerminalHomotopy_ι₀, Category.comp_id]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₀_fst, Category.comp_id,
        Category.id_comp]
      rfl
  rw [h1, Category.id_comp]

private theorem augTerminalUnitH_ι₁ (C : SSet.{v}) :
    SSet.ι₁ ≫ augTerminalUnitH C =
      evalAtVertex augmentedEmptyVertex.{v} C ≫ constAugDiagram C := by
  let B := augmentedSimplicialObjectIndex.{v}
  let A := augmentedSimplicialObjectCategory C
  apply uncurry_injective
  dsimp only [augTerminalUnitH, constAugDiagram, evalAtVertex, PointwiseIsomorphisms.evaluation]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
    whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
  have h1 : B ◁ (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫
        lift (lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ augTerminalHomotopy.{v})
          (snd B (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      snd B A ≫ lift (SSet.const augmentedEmptyVertex.{v}) (𝟙 A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, SSet.comp_const, ← Category.assoc]
      have h2 : B ◁ (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫
            lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          fst B A ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁_fst, SSet.ι₁_snd, SSet.comp_const]
      rw [h2, Category.assoc, augTerminalHomotopy_ι₁, SSet.comp_const]
    · simp [SSet.ι₁_fst]
  rw [h1]

private theorem augTerminalUnitH_evalEmpty (C : SSet.{v}) :
    augTerminalUnitH C ≫ evalAtVertex augmentedEmptyVertex.{v} C =
      fst _ (Δ[1] : SSet.{v}) ≫ evalAtVertex augmentedEmptyVertex.{v} C := by
  let B := augmentedSimplicialObjectIndex.{v}
  let A := augmentedSimplicialObjectCategory C
  dsimp only [evalAtVertex, PointwiseIsomorphisms.evaluation]
  rw [← Category.assoc]
  have h1 : augTerminalUnitH C ≫ lift (SSet.const augmentedEmptyVertex.{v}) (𝟙 A) =
      lift (SSet.const augmentedEmptyVertex.{v}) (𝟙 (A ⊗ Δ[1])) ≫ (B ◁ augTerminalUnitH C) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]
  rw [h1, Category.assoc, ← uncurry_eq, augTerminalUnitH, uncurry_curry, ← Category.assoc,
    ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← Category.assoc, SSet.comp_const]
    have h2 : lift (SSet.const augmentedEmptyVertex.{v}) (𝟙 (A ⊗ Δ[1])) ≫
          lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
        ((SSet.const augmentedEmptyVertex.{v} : A ⟶ B) ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, tensorHom_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, tensorHom_snd,
          Category.comp_id]
    rw [h2, augTerminalHomotopy_empty]
  · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, Category.assoc, lift_snd,
      Category.comp_id]

private theorem augTerminalUnitH_const (C : SSet.{v}) :
    (constAugDiagram C ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ augTerminalUnitH C =
      fst C (Δ[1] : SSet.{v}) ≫ constAugDiagram C := by
  let B := augmentedSimplicialObjectIndex.{v}
  let A := augmentedSimplicialObjectCategory C
  apply uncurry_injective
  dsimp only [augTerminalUnitH, constAugDiagram]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
    whiskerLeft_snd, ← Category.assoc]
  have h1 : B ◁ (curry (snd B C) ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫
        lift (lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ augTerminalHomotopy.{v})
          (snd B (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      lift (lift (fst B (C ⊗ Δ[1])) (snd B (C ⊗ Δ[1]) ≫ snd C Δ[1]) ≫ augTerminalHomotopy.{v})
          (snd B (C ⊗ Δ[1]) ≫ fst C Δ[1]) ≫
        (B ◁ curry (snd B C)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, ← Category.assoc]
      have h2 : B ◁ (curry (snd B C) ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫
            lift (fst B (A ⊗ Δ[1])) (snd B (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          lift (fst B (C ⊗ Δ[1])) (snd B (C ⊗ Δ[1]) ≫ snd C Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, lift_fst, whiskerLeft_fst]
        · rw [Category.assoc, lift_snd, lift_snd, whiskerLeft_snd_assoc, tensorHom_snd,
            Category.comp_id]
      rw [h2]
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        whiskerLeft_snd_assoc, tensorHom_fst, Category.assoc]
  rw [h1, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

/-- Generic component edge of a cylinder homotopy `H : A ⊗ Δ[1] ⟶ A` from `𝟙 A` to `F`. -/
private def cylinderComponentEdge {A : SSet.{v}} {F : A ⟶ A}
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ A) (h0 : SSet.ι₀ ≫ H = 𝟙 A) (h1 : SSet.ι₁ ≫ H = F)
    (w : A _⦋0⦌) : Edge w (F.app (op ⦋0⦌) w) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{v})) ≫ H))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const w) (𝟙 (Δ[1] : SSet.{v})) =
          SSet.const w ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, SSet.ι₀_fst,
            Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₀_snd,
            SSet.comp_const, SSet.stdSimplex.δ_one_eq_const]
      rw [h, Category.assoc, h0, Category.comp_id, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const w) (𝟙 (Δ[1] : SSet.{v})) =
          SSet.const w ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, SSet.ι₁_fst,
            Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₁_snd,
            SSet.comp_const, SSet.stdSimplex.δ_zero_eq_const]
      rw [h, Category.assoc, h1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])

private theorem cubeUpperTriangle_diag_δ₁ :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ cubeUpperTriangle.{v} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeUpperTriangle]
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  · dsimp only [cubeUpperTriangle]
    rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem cubeUpperTriangle_diag_δ₀ :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ cubeUpperTriangle.{v} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeUpperTriangle]
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  · dsimp only [cubeUpperTriangle]
    rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem cubeUpperTriangle_δ₂_local :
    stdSimplex.δ (2 : Fin 3) ≫ cubeUpperTriangle.{v} = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeUpperTriangle]; rw [Category.assoc, lift_fst, SSet.ι₀_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  · dsimp only [cubeUpperTriangle]; rw [Category.assoc, lift_snd, SSet.ι₀_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl

private theorem cubeUpperTriangle_δ₀_local :
    stdSimplex.δ (0 : Fin 3) ≫ cubeUpperTriangle.{v} = leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeUpperTriangle, leftCylinderEndpoint]; rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  · dsimp only [cubeUpperTriangle, leftCylinderEndpoint]; rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl

private theorem cubeLowerTriangle_δ₂_local :
    stdSimplex.δ (2 : Fin 3) ≫ cubeLowerTriangle.{v} = leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeLowerTriangle, leftCylinderEndpoint]; rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  · dsimp only [cubeLowerTriangle, leftCylinderEndpoint]; rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl

private theorem cubeLowerTriangle_δ₀_local :
    stdSimplex.δ (0 : Fin 3) ≫ cubeLowerTriangle.{v} = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeLowerTriangle]; rw [Category.assoc, lift_fst, SSet.ι₁_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  · dsimp only [cubeLowerTriangle]; rw [Category.assoc, lift_snd, SSet.ι₁_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl

private theorem cubeUpperTriangle_δ₁_eq_lower_local :
    stdSimplex.δ (1 : Fin 3) ≫ cubeUpperTriangle.{v} =
      stdSimplex.δ (1 : Fin 3) ≫ cubeLowerTriangle.{v} := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [cubeUpperTriangle, cubeLowerTriangle]
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  · dsimp only [cubeUpperTriangle, cubeLowerTriangle]
    rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl

/-- Naturality of a cylinder homotopy `H : A ⊗ Δ[1] ⟶ A` from `𝟙 A` to `F` on `A.HomotopyCategory`. -/
private theorem cylinderComponentEdge_naturality {A : SSet.{v}} [A.Quasicategory] {F : A ⟶ A}
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ A) (h0 : SSet.ι₀ ≫ H = 𝟙 A) (h1 : SSet.ι₁ ≫ H = F)
    {w₁ w₂ : A _⦋0⦌} (e : Edge w₁ w₂) :
    homMk e ≫ homMk (cylinderComponentEdge H h0 h1 w₂) =
      homMk (cylinderComponentEdge H h0 h1 w₁) ≫ (SSet.mapHomotopyCategory F).map (homMk e) := by
  let sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ A := (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ H
  let diag : Edge w₁ (F.app (op ⦋0⦌) w₂) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ cubeUpperTriangle ≫ sq))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          Category.assoc (stdSimplex.δ (1 : Fin 2)), cubeUpperTriangle_diag_δ₁]
        have hs : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
            (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) =
            SSet.const w₁ ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, ← SSet.stdSimplex.δ_one_eq_const,
              e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Category.assoc, SSet.ι₀_fst,
              Category.comp_id]
          · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, Category.assoc,
              SSet.ι₀_snd, SSet.comp_const]
        dsimp only [sq]
        rw [← Category.assoc, hs, Category.assoc, h0, Category.comp_id, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          Category.assoc (stdSimplex.δ (0 : Fin 2)), cubeUpperTriangle_diag_δ₀]
        have hs : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
              (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
            (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) =
            SSet.const w₂ ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, ← SSet.stdSimplex.δ_zero_eq_const,
              e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, Category.assoc, SSet.ι₁_fst,
              Category.comp_id]
          · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, Category.assoc,
              SSet.ι₁_snd, SSet.comp_const]
        dsimp only [sq]
        rw [← Category.assoc, hs, Category.assoc, h1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
  have hTop : SSet.ι₀ ≫ sq = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [sq]
    have h : SSet.ι₀ ≫ (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) =
        SSet.yonedaEquiv.symm e.edge ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, SSet.ι₀_fst_assoc, Category.assoc, SSet.ι₀_fst,
          Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, SSet.ι₀_snd, Category.assoc,
          SSet.ι₀_snd, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, h0, Category.comp_id]
  have hBot : SSet.ι₁ ≫ sq = SSet.yonedaEquiv.symm (e.map F).edge := by
    dsimp only [sq]
    have h : SSet.ι₁ ≫ (SSet.yonedaEquiv.symm e.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) =
        SSet.yonedaEquiv.symm e.edge ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, SSet.ι₁_fst_assoc, Category.assoc, SSet.ι₁_fst,
          Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, SSet.ι₁_snd, Category.assoc,
          SSet.ι₁_snd, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, h1, SSet.yonedaEquiv_symm_comp]
    rfl
  have hLeft : leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ sq =
      SSet.yonedaEquiv.symm (cylinderComponentEdge H h0 h1 w₁).edge := by
    dsimp only [sq]
    have heq : (cylinderComponentEdge H h0 h1 w₁).edge =
        SSet.yonedaEquiv (lift (SSet.const w₁) (𝟙 (Δ[1] : SSet.{v})) ≫ H) := rfl
    rw [heq, Equiv.symm_apply_apply, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst, leftCylinderEndpoint, lift_fst_assoc,
        ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), Category.assoc,
        ← SSet.stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    · rw [Category.assoc, tensorHom_snd, Category.comp_id, leftCylinderEndpoint, lift_snd, lift_snd]
  have hRight : leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ sq =
      SSet.yonedaEquiv.symm (cylinderComponentEdge H h0 h1 w₂).edge := by
    dsimp only [sq]
    have heq : (cylinderComponentEdge H h0 h1 w₂).edge =
        SSet.yonedaEquiv (lift (SSet.const w₂) (𝟙 (Δ[1] : SSet.{v})) ≫ H) := rfl
    rw [heq, Equiv.symm_apply_apply, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst, leftCylinderEndpoint, lift_fst_assoc,
        ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), Category.assoc,
        ← SSet.stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    · rw [Category.assoc, tensorHom_snd, Category.comp_id, leftCylinderEndpoint, lift_snd, lift_snd]
  let tUp : Edge.CompStruct e (cylinderComponentEdge H h0 h1 w₂) diag :=
    { simplex := SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)
      d₂ := by
        change A.δ 2 (SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeUpperTriangle_δ₂_local, hTop,
          Equiv.apply_symm_apply]; rfl
      d₀ := by
        change A.δ 0 (SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeUpperTriangle_δ₀_local, hRight,
          Equiv.apply_symm_apply]; rfl
      d₁ := by
        change A.δ 1 (SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl }
  let tLo : Edge.CompStruct (cylinderComponentEdge H h0 h1 w₁) (e.map F) diag :=
    { simplex := SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)
      d₂ := by
        change A.δ 2 (SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeLowerTriangle_δ₂_local, hLeft,
          Equiv.apply_symm_apply]; rfl
      d₀ := by
        change A.δ 0 (SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeLowerTriangle_δ₀_local, hBot,
          Equiv.apply_symm_apply]; rfl
      d₁ := by
        change A.δ 1 (SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          cubeUpperTriangle_δ₁_eq_lower_local.symm, Category.assoc]; rfl }
  rw [SSet.mapHomotopyCategory_map_homMk]
  exact (HomotopyCategory.homMk_comp_homMk tUp).trans (HomotopyCategory.homMk_comp_homMk tLo).symm

private theorem homMk_eq_of_edge_eq_local {A : SSet.{v}} [A.Quasicategory] {x y x' y' : A _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge x' y') (hx : x = x') (hy : y = y') (h : e₁.edge = e₂.edge) :
    homMk e₁ = eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫ homMk e₂ ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm) := by
  subst hx; subst hy
  have he : e₁ = e₂ := by
    cases e₁; cases e₂; simp only [Edge.edge] at h; subst h; rfl
  subst he
  simp

/-- Generic reflective-adjunction hom bijection from a section `cD ≫ evE = 𝟙 C` and a cylinder
homotopy `H : A ⊗ Δ[1] ⟶ A` from `𝟙 A` to `evE ≫ cD` that is constant on `evE` and on `cD`. -/
private def homEquivOfCylinderAdjunction {A C : SSet.{v}} [A.Quasicategory] [C.Quasicategory]
    (evE : A ⟶ C) (cD : C ⟶ A) (hsec : cD ≫ evE = 𝟙 C)
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ A) (h0 : SSet.ι₀ ≫ H = 𝟙 A) (h1 : SSet.ι₁ ≫ H = evE ≫ cD)
    (hH_ev : H ≫ evE = fst A (Δ[1] : SSet.{v}) ≫ evE)
    (hH_cD : (cD ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ H = fst C (Δ[1] : SSet.{v}) ≫ cD)
    (U : A _⦋0⦌) (y : C _⦋0⦌) :
    (SSet.HomotopyCategory.mk (evE.app (op ⦋0⦌) U) ⟶ SSet.HomotopyCategory.mk y) ≃
    (SSet.HomotopyCategory.mk U ⟶ SSet.HomotopyCategory.mk (cD.app (op ⦋0⦌) y)) := by
  have hη_ev : ∀ W : A _⦋0⦌,
      (SSet.mapHomotopyCategory evE).map (homMk (cylinderComponentEdge H h0 h1 W)) =
        eqToHom (by
          change SSet.HomotopyCategory.mk (evE.app (op ⦋0⦌) W) =
            SSet.HomotopyCategory.mk ((evE ≫ (cD ≫ evE)).app (op ⦋0⦌) W)
          rw [hsec, Category.comp_id]) := by
    intro W
    rw [SSet.mapHomotopyCategory_map_homMk]
    have hedge : ((cylinderComponentEdge H h0 h1 W).map evE).edge =
        (Edge.id (evE.app (op ⦋0⦌) W)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (evE.app (op ⦋1⦌) (cylinderComponentEdge H h0 h1 W).edge) = _
      rw [← SSet.yonedaEquiv_symm_comp]
      have heq : (cylinderComponentEdge H h0 h1 W).edge =
          SSet.yonedaEquiv (lift (SSet.const W) (𝟙 (Δ[1] : SSet.{v})) ≫ H) := rfl
      rw [heq, Equiv.symm_apply_apply, Category.assoc, hH_ev, lift_fst_assoc, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have hy' : evE.app (op ⦋0⦌) ((evE ≫ cD).app (op ⦋0⦌) W) = evE.app (op ⦋0⦌) W := by
      change (evE ≫ (cD ≫ evE)).app (op ⦋0⦌) W = evE.app (op ⦋0⦌) W
      rw [hsec, Category.comp_id]
    have hcomp := homMk_eq_of_edge_eq_local _ _ rfl hy' hedge
    simpa only [HomotopyCategory.homMk_id, eqToHom_refl, Category.id_comp, Category.comp_id] using hcomp
  have hη_const : ∀ z : C _⦋0⦌,
      homMk (cylinderComponentEdge H h0 h1 (cD.app (op ⦋0⦌) z)) =
        eqToHom (by
          change SSet.HomotopyCategory.mk (cD.app (op ⦋0⦌) z) =
            SSet.HomotopyCategory.mk (((cD ≫ evE) ≫ cD).app (op ⦋0⦌) z)
          rw [hsec, Category.id_comp]) := by
    intro z
    have hedge : (cylinderComponentEdge H h0 h1 (cD.app (op ⦋0⦌) z)).edge =
        (Edge.id (cD.app (op ⦋0⦌) z)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      have heq : (cylinderComponentEdge H h0 h1 (cD.app (op ⦋0⦌) z)).edge =
          SSet.yonedaEquiv (lift (SSet.const (cD.app (op ⦋0⦌) z)) (𝟙 (Δ[1] : SSet.{v})) ≫ H) := rfl
      rw [heq, Equiv.symm_apply_apply]
      have hlift : lift (SSet.const (cD.app (op ⦋0⦌) z)) (𝟙 (Δ[1] : SSet.{v})) =
          lift (SSet.const z) (𝟙 (Δ[1] : SSet.{v})) ≫ (cD ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc, SSet.const_comp]
        · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
      rw [hlift, Category.assoc, hH_cD, lift_fst_assoc, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have hy' : (evE ≫ cD).app (op ⦋0⦌) (cD.app (op ⦋0⦌) z) = cD.app (op ⦋0⦌) z := by
      change ((cD ≫ evE) ≫ cD).app (op ⦋0⦌) z = cD.app (op ⦋0⦌) z
      rw [hsec, Category.id_comp]
    have hcomp := homMk_eq_of_edge_eq_local _ _ rfl hy' hedge
    simpa only [HomotopyCategory.homMk_id, eqToHom_refl, Category.id_comp, Category.comp_id] using hcomp
  have hce : (cD ≫ evE).app (op ⦋0⦌) y = y := by rw [hsec]; rfl
  refine
    { toFun := fun g ↦ homMk (cylinderComponentEdge H h0 h1 U) ≫ (SSet.mapHomotopyCategory cD).map g
      invFun := fun k ↦
        (SSet.mapHomotopyCategory evE).map k ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hce)
      left_inv := fun g ↦ by
        dsimp only
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
        change Edge (evE.app (op ⦋0⦌) U) y at e
        rw [(SSet.mapHomotopyCategory evE).map_comp, hη_ev U, Category.assoc,
          SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
        have hx : evE.app (op ⦋0⦌) ((evE ≫ cD).app (op ⦋0⦌) U) = evE.app (op ⦋0⦌) U := by
          change (evE ≫ (cD ≫ evE)).app (op ⦋0⦌) U = evE.app (op ⦋0⦌) U
          rw [hsec, Category.comp_id]
        have hedge : ((e.map cD).map evE).edge = e.edge := by
          change (cD ≫ evE).app (op ⦋1⦌) e.edge = e.edge
          rw [hsec]; rfl
        have hcomp := homMk_eq_of_edge_eq_local ((e.map cD).map evE) e hx hce hedge
        rw [hcomp]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      right_inv := fun k ↦ by
        dsimp only
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom k
        change Edge U (cD.app (op ⦋0⦌) y) at e
        rw [(SSet.mapHomotopyCategory cD).map_comp, eqToHom_map, ← Category.assoc,
          SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
        have hnat := cylinderComponentEdge_naturality H h0 h1 e
        rw [SSet.mapHomotopyCategory_map_homMk] at hnat
        change (homMk (cylinderComponentEdge H h0 h1 U) ≫ homMk (e.map (evE ≫ cD))) ≫ _ = _
        rw [← hnat, Category.assoc, hη_const y, eqToHom_trans, eqToHom_refl, Category.comp_id] }

private theorem homEquivOfCylinderAdjunction_natural {A C : SSet.{v}} [A.Quasicategory] [C.Quasicategory]
    (evE : A ⟶ C) (cD : C ⟶ A) (hsec : cD ≫ evE = 𝟙 C)
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ A) (h0 : SSet.ι₀ ≫ H = 𝟙 A) (h1 : SSet.ι₁ ≫ H = evE ≫ cD)
    (hH_ev : H ≫ evE = fst A (Δ[1] : SSet.{v}) ≫ evE)
    (hH_cD : (cD ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ H = fst C (Δ[1] : SSet.{v}) ≫ cD)
    {U V : A _⦋0⦌} (β : Edge U V) (y : C _⦋0⦌)
    (k : SSet.HomotopyCategory.mk (evE.app (op ⦋0⦌) V) ⟶ SSet.HomotopyCategory.mk y) :
    homEquivOfCylinderAdjunction evE cD hsec H h0 h1 hH_ev hH_cD U y
        (homMk (β.map evE) ≫ k) =
      homMk β ≫ homEquivOfCylinderAdjunction evE cD hsec H h0 h1 hH_ev hH_cD V y k := by
  dsimp only [homEquivOfCylinderAdjunction, Equiv.coe_fn_mk]
  rw [(SSet.mapHomotopyCategory cD).map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [SSet.mapHomotopyCategory_map_homMk]
  have hnat := cylinderComponentEdge_naturality H h0 h1 β
  rw [SSet.mapHomotopyCategory_map_homMk] at hnat
  exact hnat.symm

/-- Natural bijection `Hom_{h(C)}(U_{-1}, y) ≃ Hom_{h(Fun(N(Δ_+)ᵒᵖ, C))}(U, const y)` induced by
the terminal augmentation vertex `[-1]` of `N(Δ_+)ᵒᵖ`. -/
private def homAugTerminalEquiv {C : SSet.{v}} [C.Quasicategory]
    (U : (augmentedSimplicialObjectCategory C) _⦋0⦌) (y : C _⦋0⦌) :
    (SSet.HomotopyCategory.mk ((evalAtVertex augmentedEmptyVertex.{v} C).app (op ⦋0⦌) U) ⟶
      SSet.HomotopyCategory.mk y) ≃
    (SSet.HomotopyCategory.mk U ⟶
      SSet.HomotopyCategory.mk ((constAugDiagram C).app (op ⦋0⦌) y)) :=
  have : (augmentedSimplicialObjectCategory C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  homEquivOfCylinderAdjunction (evalAtVertex augmentedEmptyVertex.{v} C) (constAugDiagram C)
    (constAugDiagram_comp_evalEmpty C) (augTerminalUnitH C) (augTerminalUnitH_ι₀ C)
    (augTerminalUnitH_ι₁ C) (augTerminalUnitH_evalEmpty C) (augTerminalUnitH_const C) U y

private theorem homAugTerminalEquiv_natural {C : SSet.{v}} [C.Quasicategory]
    {U V : (augmentedSimplicialObjectCategory C) _⦋0⦌} (β : Edge U V) (y : C _⦋0⦌)
    (k : SSet.HomotopyCategory.mk ((evalAtVertex augmentedEmptyVertex.{v} C).app (op ⦋0⦌) V) ⟶
      SSet.HomotopyCategory.mk y) :
    homAugTerminalEquiv U y (homMk (β.map (evalAtVertex augmentedEmptyVertex.{v} C)) ≫ k) =
      homMk β ≫ homAugTerminalEquiv V y k :=
  letI : (augmentedSimplicialObjectCategory C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  homEquivOfCylinderAdjunction_natural (evalAtVertex augmentedEmptyVertex.{v} C) (constAugDiagram C)
    (constAugDiagram_comp_evalEmpty C) (augTerminalUnitH C) (augTerminalUnitH_ι₀ C)
    (augTerminalUnitH_ι₁ C) (augTerminalUnitH_evalEmpty C) (augTerminalUnitH_const C) β y k

private theorem bijective_map_hom_forgetMap_of_isResolution {C : SSet.{v}} [C.Quasicategory]
    (U W : AugmentedSimplicialObjectIn C) (hU : IsResolution U) :
    Function.Bijective ((SSet.mapHomotopyCategory (forgetMap C)).map :
      (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ C U) ⟶
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ C W)) → _) := by
  have : (augmentedSimplicialObjectCategory C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (rightMappingSpace (functionSpaceVertexEquiv _ C U)
      (functionSpaceVertexEquiv _ C W)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : (rightMappingSpace ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U))
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C W))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  apply GroupoidResolution.bijective_map_hom_of_mappingSpace (forgetMap C)
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations_forgetMap U W hU

/-- Every simplicial transformation `α : U.forget ⟶ V.forget` out of a resolution `U` lifts along
`forgetMap C` to a transformation of augmented simplicial objects `U ⟶ V`. -/
theorem exists_lift_realizationComparison {C : SSet.{v}} [C.Quasicategory]
    (U V : AugmentedSimplicialObjectIn C) (hU : IsResolution U)
    (α : Edge (X := simplicialObjectCategory C)
      (functionSpaceVertexEquiv _ C U.forget) (functionSpaceVertexEquiv _ C V.forget)) :
    ∃ β : Edge (X := augmentedSimplicialObjectCategory C)
      (functionSpaceVertexEquiv _ C U) (functionSpaceVertexEquiv _ C V),
      (β.map (forgetMap C)).edge = α.edge := by
  have hU_v : (forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U) =
      functionSpaceVertexEquiv _ C U.forget := by
    dsimp only [forgetMap]
    rw [functionSpaceVertexEquiv_pre, AugmentedSimplicialObjectIn.forget_eq]
  have hV_v : (forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) =
      functionSpaceVertexEquiv _ C V.forget := by
    dsimp only [forgetMap]
    rw [functionSpaceVertexEquiv_pre, AugmentedSimplicialObjectIn.forget_eq]
  let α' : Edge (X := simplicialObjectCategory C)
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U))
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) :=
    Edge.mk α.edge (α.src_eq.trans hU_v.symm) (α.tgt_eq.trans hV_v.symm)
  obtain ⟨β, hβ⟩ := GroupoidResolution.exists_edge_lift (trivialKanFibrations_forgetMap U V hU) α'
  exact ⟨β, congrArg Edge.edge hβ⟩

/-- **Yoneda comparison of geometric realizations along a fully faithful functor (unconditional).**
Let `j : T ⟶ E` be a fully faithful functor of quasicategories (NOT assumed to preserve colimits).
Let `U, V` be simplicial resolutions in `T` and `β : U ⟶ V` a morphism of augmented simplicial
objects in `T`. Let `U_E, V_E` be simplicial resolutions in `E` of `U.forget ≫ j` and `W`
(respectively), and let `β_E : U_E ⟶ V_E` be a morphism of augmented simplicial objects in `E`
whose underlying simplicial map agrees with `(β ≫ forgetMap T) ≫ (ihom _).map j` up to an
isomorphism `e : mk (V.forget ≫ j) ≅ mk V_E.forget` in `h(Fun(N(Δ)ᵒᵖ, E))`.
If `β_E` induces an equivalence on augmentations `U_E(-1) ⟶ V_E(-1)` in `E`, then `β` induces an
equivalence on augmentations `U(-1) ⟶ V(-1)` in `T`. -/
theorem isIso_realizationComparison_of_isFullyFaithful {T E : SSet.{v}}
    [T.Quasicategory] [E.Quasicategory] {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j)
    (U V : AugmentedSimplicialObjectIn T) (hU : IsResolution U) (hV : IsResolution V)
    (β : Edge (X := augmentedSimplicialObjectCategory T)
      (functionSpaceVertexEquiv _ T U) (functionSpaceVertexEquiv _ T V))
    (U_E V_E : AugmentedSimplicialObjectIn E) (hUE : IsResolution U_E) (hVE : IsResolution V_E)
    (hUE_eq : U_E.forget = U.forget ≫ j)
    (β_E : Edge (X := augmentedSimplicialObjectCategory E)
      (functionSpaceVertexEquiv _ E U_E) (functionSpaceVertexEquiv _ E V_E))
    (e : SSet.HomotopyCategory.mk (X := simplicialObjectCategory E)
        (functionSpaceVertexEquiv _ E (V.forget ≫ j)) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E.forget))
    (hCompat :
      eqToHom (by
        change SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E U_E)) =
          SSet.HomotopyCategory.mk (((ihom _).map j).app (op ⦋0⦌)
            ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T U)))
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
          ihom_map_functionSpaceVertexEquiv, ← AugmentedSimplicialObjectIn.forget_eq U_E,
          ← AugmentedSimplicialObjectIn.forget_eq U]
        exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ E) hUE_eq)) ≫
      (SSet.mapHomotopyCategory ((ihom _).map j)).map
        ((SSet.mapHomotopyCategory (forgetMap T)).map (homMk β)) ≫
      eqToHom (by
        change SSet.HomotopyCategory.mk (((ihom _).map j).app (op ⦋0⦌)
            ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T V))) =
          SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E (V.forget ≫ j))
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
          ← AugmentedSimplicialObjectIn.forget_eq V]) ≫
      e.hom ≫
      eqToHom (by
        change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E.forget) =
          SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E V_E))
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq V_E]) =
      (SSet.mapHomotopyCategory (forgetMap E)).map (homMk β_E))
    (hIsoE : IsIso (homMk (β_E.map (evalAtVertex augmentedEmptyVertex.{v} E)))) :
    IsIso (homMk (β.map (evalAtVertex augmentedEmptyVertex.{v} T))) := by
  have : (augmentedSimplicialObjectCategory T).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory T).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (augmentedSimplicialObjectCategory E).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory E).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Yoneda in `T.HomotopyCategory`: `g : x ⟶ x'` is an iso iff `(g ≫ ·)` is bijective for all `y`.
  let g := homMk (β.map (evalAtVertex augmentedEmptyVertex.{v} T))
  suffices hBij : ∀ y : T _⦋0⦌, Function.Bijective (fun k : _ ⟶ SSet.HomotopyCategory.mk y ↦ g ≫ k) by
    obtain ⟨s, hs⟩ := (hBij ((evalAtVertex augmentedEmptyVertex.{v} T).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ T U))).2 (𝟙 _)
    have hgs : g ≫ s = 𝟙 _ := hs
    refine ⟨⟨s, hgs, (hBij ((evalAtVertex augmentedEmptyVertex.{v} T).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ T V))).1 ?_⟩⟩
    change g ≫ (s ≫ g) = g ≫ 𝟙 _
    rw [← Category.assoc, hgs, Category.id_comp, Category.comp_id]
  intro y
  let yAugT := (constAugDiagram T).app (op ⦋0⦌) y
  let ySimpT := (forgetMap T).app (op ⦋0⦌) yAugT
  let yE := j.app (op ⦋0⦌) y
  let yAugE := (constAugDiagram E).app (op ⦋0⦌) yE
  let ySimpE := (forgetMap E).app (op ⦋0⦌) yAugE
  have hyAugT : yAugT = functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} T (SSet.const y) :=
    constAugDiagram_vertex T y
  have hyAugE : yAugE = functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{v} E (SSet.const yE) :=
    constAugDiagram_vertex E yE
  have hΦ_nat : ∀ k : SSet.HomotopyCategory.mk ((evalAtVertex augmentedEmptyVertex.{v} T).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ T V)) ⟶ SSet.HomotopyCategory.mk y,
      homAugTerminalEquiv _ y (g ≫ k) = homMk β ≫ homAugTerminalEquiv _ y k :=
    fun k ↦ homAugTerminalEquiv_natural β y k
  -- By `homAugTerminalEquiv` naturality, `(g ≫ ·)` is bijective iff `(homMk β ≫ ·)` into `yAugT` is bijective!
  suffices hβBij : Function.Bijective
      (fun k : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V) ⟶
          SSet.HomotopyCategory.mk yAugT ↦ homMk β ≫ k) by
    have hEqU := (homAugTerminalEquiv (functionSpaceVertexEquiv _ T U) y).bijective
    have hEqV := (homAugTerminalEquiv (functionSpaceVertexEquiv _ T V) y).bijective
    have hComp : (homAugTerminalEquiv (functionSpaceVertexEquiv _ T U) y) ∘ (fun k ↦ g ≫ k) =
        (fun h ↦ homMk β ≫ h) ∘ (homAugTerminalEquiv (functionSpaceVertexEquiv _ T V) y) :=
      funext hΦ_nat
    exact (Function.Bijective.of_comp_iff' hEqU _).1 (by rw [hComp]; exact hβBij.comp hEqV)
  -- By `bijective_map_hom_forgetMap_of_isResolution`, `(homMk β ≫ ·)` into `yAugT` is bijective iff
  -- `((forgetMap T)(homMk β) ≫ ·)` into `ySimpT` is bijective!
  have hFU : Function.Bijective ((SSet.mapHomotopyCategory (forgetMap T)).map :
      (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T U) ⟶
        SSet.HomotopyCategory.mk yAugT) → _) := by
    rw [hyAugT]
    exact bijective_map_hom_forgetMap_of_isResolution U (SSet.const y) hU
  have hFV : Function.Bijective ((SSet.mapHomotopyCategory (forgetMap T)).map :
      (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V) ⟶
        SSet.HomotopyCategory.mk yAugT) → _) := by
    rw [hyAugT]
    exact bijective_map_hom_forgetMap_of_isResolution V (SSet.const y) hV
  suffices hSimpT : Function.Bijective
      (fun k : (SSet.mapHomotopyCategory (forgetMap T)).obj
            (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V)) ⟶
          (SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT) ↦
        (SSet.mapHomotopyCategory (forgetMap T)).map (homMk β) ≫ k) by
    have hsq : (SSet.mapHomotopyCategory (forgetMap T)).map ∘
          (fun k : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V) ⟶
              SSet.HomotopyCategory.mk yAugT ↦ homMk β ≫ k) =
        (fun k ↦ (SSet.mapHomotopyCategory (forgetMap T)).map (homMk β) ≫ k) ∘
          (SSet.mapHomotopyCategory (forgetMap T)).map := by
      funext k; exact (SSet.mapHomotopyCategory (forgetMap T)).map_comp (homMk β) k
    exact (Function.Bijective.of_comp_iff' hFU _).1 (by rw [hsq]; exact hSimpT.comp hFV)
  -- By `isFullyFaithful_ihom_map hj`, `((forgetMap T)(homMk β) ≫ ·)` is bijective iff its image
  -- under `(ihom _).map j` is bijective!
  let J := SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{v}).op).map j)
  have hJff : J.FullyFaithful := (isFullyFaithful_ihom_map hj _).ordinary.some
  have hJU : Function.Bijective (J.map :
      ((SSet.mapHomotopyCategory (forgetMap T)).obj
          (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T U)) ⟶
        (SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT)) → _) :=
    ⟨fun _ _ h ↦ hJff.map_injective h, fun m ↦ ⟨hJff.preimage m, hJff.map_preimage m⟩⟩
  have hJV : Function.Bijective (J.map :
      ((SSet.mapHomotopyCategory (forgetMap T)).obj
          (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V)) ⟶
        (SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT)) → _) :=
    ⟨fun _ _ h ↦ hJff.map_injective h, fun m ↦ ⟨hJff.preimage m, hJff.map_preimage m⟩⟩
  suffices hSimpJ : Function.Bijective
      (fun k : J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj
            (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V))) ⟶
          J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT)) ↦
        J.map ((SSet.mapHomotopyCategory (forgetMap T)).map (homMk β)) ≫ k) by
    have hsq : J.map ∘
          (fun k : (SSet.mapHomotopyCategory (forgetMap T)).obj
                (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V)) ⟶
              (SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT) ↦
            (SSet.mapHomotopyCategory (forgetMap T)).map (homMk β) ≫ k) =
        (fun k ↦ J.map ((SSet.mapHomotopyCategory (forgetMap T)).map (homMk β)) ≫ k) ∘ J.map := by
      funext k; exact J.map_comp _ k
    exact (Function.Bijective.of_comp_iff' hJU _).1 (by rw [hsq]; exact hSimpJ.comp hJV)
  -- Identify the codomain `J (ySimpT)` with `ySimpE`!
  have hySimpEq : J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT)) =
      (SSet.mapHomotopyCategory (forgetMap E)).obj (SSet.HomotopyCategory.mk yAugE) := by
    change SSet.HomotopyCategory.mk ((((constAugDiagram T ≫ forgetMap T) ≫
        (ihom (simplexCategoryNerve.{v}).op).map j)).app (op ⦋0⦌) y) =
      SSet.HomotopyCategory.mk (((j ≫ (constAugDiagram E ≫ forgetMap E))).app (op ⦋0⦌) y)
    rw [constAugDiagram_comp_forgetMap, constAugDiagram_comp_forgetMap,
      constSimplicialDiagram_comp_ihom_map]
  -- On the `E` side, `((forgetMap E)(homMk β_E) ≫ ·)` into `ySimpE` is bijective because `hIsoE` holds!
  have hβEBij : Function.Bijective
      (fun k : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E) ⟶
          SSet.HomotopyCategory.mk yAugE ↦ homMk β_E ≫ k) := by
    let gE := homMk (β_E.map (evalAtVertex augmentedEmptyVertex.{v} E))
    have hgE_bij : Function.Bijective (fun k : _ ⟶ SSet.HomotopyCategory.mk yE ↦ gE ≫ k) :=
      ⟨fun a b h ↦ (cancel_epi gE).1 h, fun m ↦ ⟨inv gE ≫ m, by
        dsimp only; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩⟩
    have hΦE_nat : ∀ k : SSet.HomotopyCategory.mk ((evalAtVertex augmentedEmptyVertex.{v} E).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ E V_E)) ⟶ SSet.HomotopyCategory.mk yE,
        homAugTerminalEquiv _ yE (gE ≫ k) = homMk β_E ≫ homAugTerminalEquiv _ yE k :=
      fun k ↦ homAugTerminalEquiv_natural β_E yE k
    have hEqUE := (homAugTerminalEquiv (functionSpaceVertexEquiv _ E U_E) yE).bijective
    have hEqVE := (homAugTerminalEquiv (functionSpaceVertexEquiv _ E V_E) yE).bijective
    have hComp : (fun h ↦ homMk β_E ≫ h) ∘ (homAugTerminalEquiv (functionSpaceVertexEquiv _ E V_E) yE) =
        (homAugTerminalEquiv (functionSpaceVertexEquiv _ E U_E) yE) ∘ (fun k ↦ gE ≫ k) :=
      funext fun k ↦ (hΦE_nat k).symm
    exact (Function.Bijective.of_comp_iff _ hEqVE).1 (by rw [hComp]; exact hEqUE.comp hgE_bij)
  have hFUE : Function.Bijective ((SSet.mapHomotopyCategory (forgetMap E)).map :
      (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E U_E) ⟶
        SSet.HomotopyCategory.mk yAugE) → _) := by
    rw [hyAugE]
    exact bijective_map_hom_forgetMap_of_isResolution U_E (SSet.const yE) hUE
  have hFVE : Function.Bijective ((SSet.mapHomotopyCategory (forgetMap E)).map :
      (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E) ⟶
        SSet.HomotopyCategory.mk yAugE) → _) := by
    rw [hyAugE]
    exact bijective_map_hom_forgetMap_of_isResolution V_E (SSet.const yE) hVE
  have hSimpE : Function.Bijective
      (fun k : (SSet.mapHomotopyCategory (forgetMap E)).obj
            (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E)) ⟶
          (SSet.mapHomotopyCategory (forgetMap E)).obj (SSet.HomotopyCategory.mk yAugE) ↦
        (SSet.mapHomotopyCategory (forgetMap E)).map (homMk β_E) ≫ k) := by
    have hsq : (fun k : (SSet.mapHomotopyCategory (forgetMap E)).obj
              (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E)) ⟶
            (SSet.mapHomotopyCategory (forgetMap E)).obj (SSet.HomotopyCategory.mk yAugE) ↦
          (SSet.mapHomotopyCategory (forgetMap E)).map (homMk β_E) ≫ k) ∘
          (SSet.mapHomotopyCategory (forgetMap E)).map =
        (SSet.mapHomotopyCategory (forgetMap E)).map ∘
          (fun k : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E) ⟶
              SSet.HomotopyCategory.mk yAugE ↦ homMk β_E ≫ k) := by
      funext k; exact ((SSet.mapHomotopyCategory (forgetMap E)).map_comp (homMk β_E) k).symm
    exact (Function.Bijective.of_comp_iff _ hFVE).1 (by rw [hsq]; exact hFUE.comp hβEBij)
  -- Finally transport `hSimpE` to `hSimpJ` via `hCompat` and `hySimpEq`!
  let iU : (SSet.mapHomotopyCategory (forgetMap E)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E U_E)) ≅
      J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T U))) :=
    eqToIso (by
      change SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E U_E)) =
        SSet.HomotopyCategory.mk (((ihom _).map j).app (op ⦋0⦌)
          ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T U)))
      dsimp only [forgetMap]
      rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
        ihom_map_functionSpaceVertexEquiv, ← AugmentedSimplicialObjectIn.forget_eq U_E,
        ← AugmentedSimplicialObjectIn.forget_eq U]
      exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ E) hUE_eq))
  let iV : J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V))) ≅
      (SSet.mapHomotopyCategory (forgetMap E)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E)) :=
    eqToIso (by
      change SSet.HomotopyCategory.mk (((ihom _).map j).app (op ⦋0⦌)
          ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T V))) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E (V.forget ≫ j))
      dsimp only [forgetMap]
      rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
        ← AugmentedSimplicialObjectIn.forget_eq V]) ≪≫
    e ≪≫
    eqToIso (by
      change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E.forget) =
        SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E V_E))
      dsimp only [forgetMap]
      rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq V_E])
  let iY : J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT)) ≅
      (SSet.mapHomotopyCategory (forgetMap E)).obj (SSet.HomotopyCategory.mk yAugE) :=
    eqToIso hySimpEq
  have hFac : iU.hom ≫ J.map ((SSet.mapHomotopyCategory (forgetMap T)).map (homMk β)) ≫ iV.hom =
      (SSet.mapHomotopyCategory (forgetMap E)).map (homMk β_E) := by
    simpa only [iU, iV, Iso.trans_hom, eqToIso.hom, Category.assoc] using hCompat
  let trV : (J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T V))) ⟶
      J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT))) ≃
      ((SSet.mapHomotopyCategory (forgetMap E)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E)) ⟶
      (SSet.mapHomotopyCategory (forgetMap E)).obj (SSet.HomotopyCategory.mk yAugE)) :=
    { toFun := fun k ↦ iV.inv ≫ k ≫ iY.hom
      invFun := fun k ↦ iV.hom ≫ k ≫ iY.inv
      left_inv := fun k ↦ by simp [Category.assoc]
      right_inv := fun k ↦ by simp [Category.assoc] }
  let trU : (J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T U))) ⟶
      J.obj ((SSet.mapHomotopyCategory (forgetMap T)).obj (SSet.HomotopyCategory.mk yAugT))) ≃
      ((SSet.mapHomotopyCategory (forgetMap E)).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E U_E)) ⟶
      (SSet.mapHomotopyCategory (forgetMap E)).obj (SSet.HomotopyCategory.mk yAugE)) :=
    { toFun := fun k ↦ iU.hom ≫ k ≫ iY.hom
      invFun := fun k ↦ iU.inv ≫ k ≫ iY.inv
      left_inv := fun k ↦ by simp [Category.assoc]
      right_inv := fun k ↦ by simp [Category.assoc] }
  have htr : trU ∘ (fun k ↦ J.map ((SSet.mapHomotopyCategory (forgetMap T)).map (homMk β)) ≫ k) =
      (fun k ↦ (SSet.mapHomotopyCategory (forgetMap E)).map (homMk β_E) ≫ k) ∘ trV := by
    funext k
    dsimp only [Function.comp_apply, trU, trV, Equiv.coe_fn_mk]
    rw [← hFac]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (Function.Bijective.of_comp_iff' trU.bijective _).1 (by rw [htr]; exact hSimpE.comp trV.bijective)

/-! ### Section 3: Unconditional effective epimorphism, generated Čech resolution in any ∞-topos, and `FaceCospan ↔ IsPullbackSquare` bridge -/

/-- **Degree-0 leg of any simplicial resolution in an ∞-topos is an effective epimorphism
(HTT Lemma 6.2.3.13).** -/
theorem isEffectiveEpimorphism_realization_degreeZero {E : SSet.{max (u + 1) v}}
    (hE : IsInfinityTopos.{u, v} E) (U : AugmentedSimplicialObjectIn E) (hU : IsResolution U) :
    letI := hE.quasicategory_ambient
    IsEffectiveEpimorphism (joinConeLeg (augmentedSimplicialObjectConeEquiv E U)
      (simplexOpVertex 0)) := by
  let : E.Quasicategory := hE.quasicategory_ambient
  have hSmall : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  have hUcol : HasUniversalColimitsOfShape (simplexCategoryNerve.{max (u + 1) v}).op E :=
    hE.hasSmallUniversalColimits_anyUniverse _
  have hColim : ∀ d : (simplexCategoryNerve.{max (u + 1) v}).op ⟶ E, ∃ c, IsInfinityColimit d c :=
    fun d ↦ by
      obtain ⟨q, hq, hcol⟩ := hE.admitsSmallColimits d
      exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
        (isInfinityColimit_iff_isColimitDiagram d _).2 (by rw [Equiv.apply_symm_apply]; exact hcol)⟩
  let p := augmentedSimplicialObjectConeEquiv E U
  refine isEffectiveEpimorphism_of_forall_joinConeLeg_factors hUcol hColim hUcol hColim hU fun x ↦ ?_
  let d₀ : SimplexCategory := AsSmall.down.obj ((SSet.opObjEquiv x).obj 0)
  have hx : x = simplexOpVertex d₀.len := by
    apply SSet.opObjEquiv.injective
    rw [simplexOpVertex, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ (ULift.ext (SimplexCategory.mk_len d₀).symm)
  let c : (⦋0⦌ : SimplexCategory) ⟶ ⦋d₀.len⦌ := SimplexCategory.const ⦋0⦌ ⦋d₀.len⦌ 0
  let e : Edge (simplexOpVertex.{max (u + 1) v} d₀.len) (simplexOpVertex 0) := simplexOpEdgeObj c
  let τ : (Δ[2] : SSet.{max (u + 1) v}) ⟶ E :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm e.edge ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ p
  have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm e.edge ≫ simplicialJoinInl _ Δ[0] ≫ p := by
    dsimp only [τ]
    rw [← Category.assoc, joinStdIso_1_0_δ_two, ← Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
    rfl
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
      joinMixedEdge (SSet.const (simplexOpVertex 0)) (𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ p := by
    dsimp only [τ, joinMixedEdge]
    change stdSimplex.δ (Fin.castSucc (0 : Fin 2)) ≫ _ = _
    rw [← Category.assoc, joinStdIso_1_0_δ_castSucc (0 : Fin 2), Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      ← Functor.map_comp]
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const (simplexOpVertex 0) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact e.tgt_eq
    have hp : ((stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫
          (SSet.yonedaEquiv.symm e.edge ×ₘ 𝟙 Δ[0]) :
        ((Δ[0] : SSet.{max (u + 1) v}), (Δ[0] : SSet.{max (u + 1) v})) ⟶
          ((simplexCategoryNerve.{max (u + 1) v}).op, Δ[0])) =
        (SSet.const (simplexOpVertex 0) ×ₘ 𝟙 Δ[0]) := by
      ext; simp [hδ0]
    rw [hp, Category.assoc]
  have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
      joinMixedEdge (SSet.const (simplexOpVertex d₀.len)) (𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ p := by
    dsimp only [τ, joinMixedEdge]
    change stdSimplex.δ (Fin.castSucc (1 : Fin 2)) ≫ _ = _
    rw [← Category.assoc, joinStdIso_1_0_δ_castSucc (1 : Fin 2), Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      ← Functor.map_comp]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const (simplexOpVertex d₀.len) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact e.src_eq
    have hp : ((stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫
          (SSet.yonedaEquiv.symm e.edge ×ₘ 𝟙 Δ[0]) :
        ((Δ[0] : SSet.{max (u + 1) v}), (Δ[0] : SSet.{max (u + 1) v})) ⟶
          ((simplexCategoryNerve.{max (u + 1) v}).op, Δ[0])) =
        (SSet.const (simplexOpVertex d₀.len) ×ₘ 𝟙 Δ[0]) := by
      ext; simp [hδ1]
    rw [hp, Category.assoc]
  have hMixedLeg (w : (simplexCategoryNerve.{max (u + 1) v}).op _⦋0⦌) :
      SSet.yonedaEquiv (joinMixedEdge (SSet.const w) (𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ p) =
        (joinConeLeg p w).edge := rfl
  let t : Edge.CompStruct
      (e.map (simplicialJoinInl _ Δ[0] ≫ p))
      (joinConeLeg p (simplexOpVertex 0))
      (joinConeLeg p (simplexOpVertex d₀.len)) :=
    { simplex := SSet.yonedaEquiv τ
      d₂ := by
        change E.δ 2 (SSet.yonedaEquiv τ) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      d₀ := by
        change E.δ 0 (SSet.yonedaEquiv τ) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ0, hMixedLeg]
        rfl
      d₁ := by
        change E.δ 1 (SSet.yonedaEquiv τ) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hτ1, hMixedLeg]
        rfl }
  refine ⟨eqToHom (congrArg (fun w ↦ SSet.HomotopyCategory.mk ((simplicialJoinInl _ Δ[0] ≫ p).app (op ⦋0⦌) w)) hx) ≫
    homMk (e.map (simplicialJoinInl _ Δ[0] ≫ p)), ?_⟩
  rw [Category.assoc, HomotopyCategory.homMk_comp_homMk t]
  have hleg : ∀ (w₁ w₂ : (simplexCategoryNerve.{max (u + 1) v}).op _⦋0⦌) (hw : w₁ = w₂),
      eqToHom (congrArg (fun w ↦ SSet.HomotopyCategory.mk ((simplicialJoinInl _ Δ[0] ≫ p).app (op ⦋0⦌) w)) hw) ≫
        homMk (joinConeLeg p w₂) = homMk (joinConeLeg p w₁) := by
    rintro w₁ _ rfl; exact Category.id_comp _
  exact hleg x (simplexOpVertex d₀.len) hx

/-- Every ∞-topos admits all geometric realizations of simplicial objects. -/
theorem hasSimplicialRealizations_of_isInfinityTopos {E : SSet.{max (u + 1) v}}
    (hE : IsInfinityTopos.{u, v} E) :
    HasSimplicialRealizations E := by
  intro U
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  obtain ⟨q, hq, hcol⟩ := hE.admitsSmallColimits U
  let W : AugmentedSimplicialObjectIn E := (augmentedSimplicialObjectConeEquiv E).symm q
  refine ⟨W, ?_, ?_⟩
  · rw [← augmentedSimplicialObjectConeEquiv_inl W]
    dsimp only [W]
    rw [Equiv.apply_symm_apply]
    exact hq
  · dsimp only [IsResolution, W]
    rw [Equiv.apply_symm_apply]
    exact hcol

/-- Every ∞-topos admits the degree-zero Čech comma limits `HasZeroTruncationLimits E`. -/
theorem hasZeroTruncationLimits_of_isInfinityTopos {E : SSet.{max (u + 1) v}}
    (hE : IsInfinityTopos.{u, v} E) :
    HasZeroTruncationLimits E := by
  have : E.Quasicategory := hE.quasicategory_ambient
  apply HigherToposTheory.hasZeroTruncationLimits_of_finiteLimits
  intro K _ d
  have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  exact hE.isPresentableQuasicategory_anyUniverse.exists_limitDiagram d

/-- **Unconditional generated Čech groupoid resolution in any ∞-topos (HTT Lemmas 6.1.4.5,
6.1.4.6, and Proposition 6.1.2.11).**
For every ∞-topos `E` and every simplicial object `U : SimplicialObjectIn E`, there exist a
geometric realization `U_aug` of `U`, a Čech groupoid resolution `V` in `E`, and a natural
transformation `f : Δ[1] ⟶ augmentedSimplicialObjectCategory E` from `U_aug` to `V` whose
augmentation (`[-1]`) and degree-`0` components are equivalences in `E`. -/
theorem exists_generatedGroupoidResolution_of_isInfinityTopos {E : SSet.{max (u + 1) v}}
    (hE : IsInfinityTopos.{u, v} E) (U : SimplicialObjectIn E) :
    letI := hE.quasicategory_ambient
    ∃ (U_aug V : AugmentedSimplicialObjectIn E)
      (f : (Δ[1] : SSet.{max (u + 1) v}) ⟶ augmentedSimplicialObjectCategory E),
      IsGeometricRealization U U_aug ∧
      IsGroupoidResolution V ∧
      IsCechNerve V ∧
      endpointDiagram f 1 = U_aug ∧
      endpointDiagram f 0 = V ∧
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (componentAt f augmentedEmptyVertex)))) ∧
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (componentAt f (augmentedSimplexVertex 0))))) := by
  let : E.Quasicategory := hE.quasicategory_ambient
  have hReal : HasSimplicialRealizations E := hasSimplicialRealizations_of_isInfinityTopos hE
  have hLim : HasZeroTruncationLimits E := hasZeroTruncationLimits_of_isInfinityTopos hE
  obtain ⟨U_aug, hU_aug⟩ := hReal U
  obtain ⟨f, hf1, hf⟩ := exists_exhibitsGroupoidResolution_of_effective hLim
    (fun W hW ↦ hE.isEffectiveGroupoid W hW) U_aug hU_aug.2
  obtain ⟨hAugIso, hDeg0Iso⟩ := hf.isIso_augmentation_and_degreeZero hReal hLim
  refine ⟨U_aug, endpointDiagram f 0, f, hU_aug, hf.target,
    hf.target.isCechNerve (hE.isEffectiveGroupoid _ hf.target.2), hf1, rfl, hAugIso, hDeg0Iso⟩

/-! #### Canonical bridge between `Δ⁰ ⋆ N(FaceCospan)` and `Δ¹ ⊗ Δ¹` (`IsPullbackSquare`) -/

/-- Canonical functor `FaceCospan ⥤ CospanPoset` sending `left ↦ (1, 0)`, `right ↦ (0, 1)`,
`one ↦ (1, 1)`. -/
@[expose] def faceCospanToCospanPoset : FaceCospan.{v} ⥤ CospanPoset.{v} where
  obj x :=
    match AsSmall.down.obj x with
    | .some .left => ULift.up ⟨(1, 0), by decide⟩
    | .some .right => ULift.up ⟨(0, 1), by decide⟩
    | .none => ULift.up ⟨(1, 1), by decide⟩
  map {x y} f := by
    obtain ⟨x'⟩ := x
    obtain ⟨y'⟩ := y
    obtain ⟨f'⟩ := f
    change WidePullbackShape.Hom x' y' at f'
    cases f' with
    | id => exact 𝟙 _
    | term j =>
      cases j
      · exact homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
      · exact homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Inverse functor `CospanPoset ⥤ FaceCospan`. -/
@[expose] def cospanPosetToFaceCospan : CospanPoset.{v} ⥤ FaceCospan.{v} where
  obj p :=
    match p.down.1.1.val, p.down.1.2.val with
    | 1, 0 => AsSmall.up.obj WalkingCospan.left
    | 0, 1 => AsSmall.up.obj WalkingCospan.right
    | _, _ => AsSmall.up.obj WalkingCospan.one
  map {p q} f := by
    have hle : p.down.1.1.val ≤ q.down.1.1.val ∧ p.down.1.2.val ≤ q.down.1.2.val := leOfHom f
    obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hp⟩⟩ := p
    obtain ⟨⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, hq⟩⟩ := q
    dsimp only at hle
    have hab : a < 2 ∧ b < 2 := ⟨ha, hb⟩
    have hcd : c < 2 ∧ d < 2 := ⟨hc, hd⟩
    have hp' : ¬(a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩; exact hp rfl
    have hq' : ¬(c = 0 ∧ d = 0) := by
      rintro ⟨rfl, rfl⟩; exact hq rfl
    match a, b, c, d, hab, hcd, hp', hq', hle with
    | 0, 0, _, _, _, _, hp', _, _ => exact (hp' ⟨rfl, rfl⟩).elim
    | _, _, 0, 0, _, _, _, hq', _ => exact (hq' ⟨rfl, rfl⟩).elim
    | 1, 0, 1, 0, _, _, _, _, _ => exact 𝟙 _
    | 0, 1, 0, 1, _, _, _, _, _ => exact 𝟙 _
    | 1, 1, 1, 1, _, _, _, _, _ => exact 𝟙 _
    | 1, 0, 1, 1, _, _, _, _, _ => exact AsSmall.up.map WalkingCospan.Hom.inl
    | 0, 1, 1, 1, _, _, _, _, _ => exact AsSmall.up.map WalkingCospan.Hom.inr
    | 1, 0, 0, 1, _, _, _, _, ⟨h, _⟩ => exact absurd h (by omega)
    | 0, 1, 1, 0, _, _, _, _, ⟨_, h⟩ => exact absurd h (by omega)
    | 1, 1, 1, 0, _, _, _, _, ⟨_, h⟩ => exact absurd h (by omega)
    | 1, 1, 0, 1, _, _, _, _, ⟨h, _⟩ => exact absurd h (by omega)
    | n + 2, _, _, _, ⟨h, _⟩, _, _, _, _ => exact absurd h (by omega)
    | _, n + 2, _, _, ⟨_, h⟩, _, _, _, _ => exact absurd h (by omega)
    | _, _, n + 2, _, _, ⟨h, _⟩, _, _, _ => exact absurd h (by omega)
    | _, _, _, n + 2, _, ⟨_, h⟩, _, _, _ => exact absurd h (by omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Canonical isomorphism `N(FaceCospan) ≅ Λ²₂` identifying `left ↦ 0`, `right ↦ 1`, `one ↦ 2`. -/
@[expose] def faceCospanNerveIsoHorn22 :
    nerve FaceCospan.{v} ≅ (horn 2 (2 : Fin 3) : SSet.{v}) :=
  { hom := nerveMap faceCospanToCospanPoset ≫ horn22IsoNerveCospan.inv
    inv := horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetToFaceCospan
    hom_inv_id := by
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      have hObj : ∀ x : FaceCospan.{v},
          (faceCospanToCospanPoset.{v} ⋙ cospanPosetToFaceCospan).obj x = x := by
        rintro ⟨x⟩; rcases x with _ | (_ | _) <;> rfl
      have h : faceCospanToCospanPoset.{v} ⋙ cospanPosetToFaceCospan = 𝟭 _ :=
        CategoryTheory.Functor.ext hObj fun _ _ _ ↦ Subsingleton.elim _ _
      change nerveMap (faceCospanToCospanPoset.{v} ⋙ cospanPosetToFaceCospan) = 𝟙 _
      rw [h]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (nerveMap cospanPosetToFaceCospan)]
      have hObj : ∀ p : CospanPoset.{v},
          (cospanPosetToFaceCospan.{v} ⋙ faceCospanToCospanPoset).obj p = p := by
        rintro ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hp⟩⟩
        have hp' : ¬(a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; exact hp rfl
        have hab : a < 2 ∧ b < 2 := ⟨ha, hb⟩
        match a, b, hab, hp' with
        | 0, 0, _, hp' => exact (hp' ⟨rfl, rfl⟩).elim
        | 1, 0, _, _ => rfl
        | 0, 1, _, _ => rfl
        | 1, 1, _, _ => rfl
        | n + 2, _, ⟨h, _⟩, _ => exact absurd h (by omega)
        | _, n + 2, ⟨_, h⟩, _ => exact absurd h (by omega)
      have h : cospanPosetToFaceCospan.{v} ⋙ faceCospanToCospanPoset = 𝟭 _ :=
        CategoryTheory.Functor.ext hObj fun _ _ _ ↦ Subsingleton.elim _ _
      have hcomp : nerveMap cospanPosetToFaceCospan.{v} ≫ nerveMap faceCospanToCospanPoset = 𝟙 _ := by
        change nerveMap (cospanPosetToFaceCospan.{v} ⋙ faceCospanToCospanPoset) = 𝟙 _
        rw [h]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [hcomp, Category.id_comp, Iso.hom_inv_id] }

/-- Canonical isomorphism `Δ⁰ ⋆ N(FaceCospan) ≅ Δ¹ ⊗ Δ¹` sending the cone point to `(0, 0)`,
`left` to `(1, 0)`, `right` to `(0, 1)`, and `one` to `(1, 1)`. -/
@[expose] def faceCospanConeIsoSquare :
    simplicialJoin (Δ[0] : SSet.{v}) (nerve FaceCospan.{v}) ≅ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{v})).prod faceCospanNerveIsoHorn22) ≪≫
    horn22LeftConeIsoSquare

/-- Transport a `Δ⁰ ⋆ N(FaceCospan)` cone diagram to an actual square `Δ¹ ⊗ Δ¹ ⟶ C`. -/
@[expose] def faceCospanConeToSquare {C : SSet.{v}}
    (q : simplicialJoin (Δ[0] : SSet.{v}) (nerve FaceCospan.{v}) ⟶ C) :
    (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C :=
  faceCospanConeIsoSquare.inv ≫ q

/-- **Exact equivalence between `IsLimitDiagram q` and `IsPullbackSquare (faceCospanConeToSquare q)`.** -/
theorem isPullbackSquare_faceCospanConeToSquare_iff {C : SSet.{v}}
    (q : simplicialJoin (Δ[0] : SSet.{v}) (nerve FaceCospan.{v}) ⟶ C) :
    IsPullbackSquare (faceCospanConeToSquare q) ↔ IsLimitDiagram q := by
  dsimp only [IsPullbackSquare, faceCospanConeToSquare, faceCospanConeIsoSquare]
  rw [Iso.trans_inv, ← Category.assoc, Iso.hom_inv_id_assoc]
  exact (HigherToposTheory.isLimitDiagram_iff_of_iso faceCospanNerveIsoHorn22.symm q).symm

/-! #### Boundary edges of `faceCospanConeToSquare` for `augmentationPullbackSquare` and `faceSquareDiagram` -/

private def faceSquareToSquarePoset :
    Join PointCat.{v} FaceCospan.{v} ⥤ SquarePoset.{v} where
  obj
    | .left _ => ULift.up (0, 0)
    | .right c => ULift.up (faceCospanToCospanPoset.obj c).down.1
  map {x y} f := by
    cases x with
    | left _ =>
      cases y with
      | left _ => exact 𝟙 _
      | right c =>
        exact homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (faceCospanToCospanPoset.obj c).down.1 from
          ⟨Fin.zero_le _, Fin.zero_le _⟩)
    | right c =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right d =>
        have h : (faceCospanToCospanPoset.obj c).down.1 ≤ (faceCospanToCospanPoset.obj d).down.1 :=
          ULift.up_le.1 (leOfHom (faceCospanToCospanPoset.map
            ((Join.inclRightFullyFaithful (C := PointCat.{v})
              (D := FaceCospan.{v})).preimage f)))
        exact homOfLE h
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def squarePosetToFaceSquare :
    SquarePoset.{v} ⥤ Join PointCat.{v} FaceCospan.{v} where
  obj p :=
    match p.down.1.val, p.down.2.val with
    | 0, 0 => Join.left (ULift.up 0)
    | 1, 0 => Join.right (AsSmall.up.obj WalkingCospan.left)
    | 0, 1 => Join.right (AsSmall.up.obj WalkingCospan.right)
    | _, _ => Join.right (AsSmall.up.obj WalkingCospan.one)
  map {p q} f := by
    have hle : p.down.1.val ≤ q.down.1.val ∧ p.down.2.val ≤ q.down.2.val := leOfHom f
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ := p
    obtain ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩⟩ := q
    dsimp only at hle
    have hab : a < 2 ∧ b < 2 := ⟨ha, hb⟩
    have hcd : c < 2 ∧ d < 2 := ⟨hc, hd⟩
    match a, b, c, d, hab, hcd, hle with
    | 0, 0, 0, 0, _, _, _ => exact 𝟙 _
    | 0, 0, 1, 0, _, _, _ => exact Join.edge _ _
    | 0, 0, 0, 1, _, _, _ => exact Join.edge _ _
    | 0, 0, 1, 1, _, _, _ => exact Join.edge _ _
    | 1, 0, 1, 0, _, _, _ => exact 𝟙 _
    | 0, 1, 0, 1, _, _, _ => exact 𝟙 _
    | 1, 1, 1, 1, _, _, _ => exact 𝟙 _
    | 1, 0, 1, 1, _, _, _ =>
      exact (Join.inclRight PointCat.{v} FaceCospan.{v}).map (AsSmall.up.map WalkingCospan.Hom.inl)
    | 0, 1, 1, 1, _, _, _ =>
      exact (Join.inclRight PointCat.{v} FaceCospan.{v}).map (AsSmall.up.map WalkingCospan.Hom.inr)
    | 1, 0, 0, _, _, _, ⟨h, _⟩ => exact absurd h (by omega)
    | 0, 1, _, 0, _, _, ⟨_, h⟩ => exact absurd h (by omega)
    | 1, 1, 0, _, _, _, ⟨h, _⟩ => exact absurd h (by omega)
    | 1, 1, _, 0, _, _, ⟨_, h⟩ => exact absurd h (by omega)
    | n + 2, _, _, _, ⟨h, _⟩, _, _ => exact absurd h (by omega)
    | _, n + 2, _, _, ⟨_, h⟩, _, _ => exact absurd h (by omega)
    | _, _, n + 2, _, _, ⟨h, _⟩, _ => exact absurd h (by omega)
    | _, _, _, n + 2, _, ⟨_, h⟩, _ => exact absurd h (by omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem faceSquareToSquarePoset_comp_inv :
    faceSquareToSquarePoset.{v} ⋙ squarePosetToFaceSquare.{v} = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  cases x with
  | left p =>
    obtain ⟨⟨i, hi⟩⟩ := p
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | right c =>
    obtain ⟨c'⟩ := c
    rcases c' with _ | (_ | _) <;> rfl

private theorem squarePosetToFaceSquare_comp :
    squarePosetToFaceSquare.{v} ⋙ faceSquareToSquarePoset.{v} = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ := p
  have hab : a < 2 ∧ b < 2 := ⟨ha, hb⟩
  match a, b, hab with
  | 0, 0, _ => rfl
  | 1, 0, _ => rfl
  | 0, 1, _ => rfl
  | 1, 1, _ => rfl
  | n + 2, _, ⟨h, _⟩ => exact absurd h (by omega)
  | _, n + 2, ⟨_, h⟩ => exact absurd h (by omega)

private theorem nerveMap_id_eq {J : Type v} [SmallCategory J] [Quiver.IsThin J] :
    nerveMap (𝟭 J) = 𝟙 (nerve J) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem faceCospanConeIsoSquare_hom_comp_squareIsoNerve :
    faceCospanConeIsoSquare.{v}.hom ≫ squareIsoNerve.hom =
      (leftConeNerveIso FaceCospan.{v}).hom ≫ nerveMap faceSquareToSquarePoset.{v} := by
  apply nerve_poset_join_hom_ext
  · apply nerve_poset_hom_ext; intro x
    dsimp only [faceCospanConeIsoSquare, horn22LeftConeIsoSquare, leftConeNerveIso,
      joinCospanNerveIsoSquare, joinRemoveBotNerveIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom]
    simp only [Iso.prod_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl',
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  · apply nerve_poset_hom_ext; intro c
    dsimp only [faceCospanConeIsoSquare, horn22LeftConeIsoSquare, leftConeNerveIso,
      joinCospanNerveIsoSquare, joinRemoveBotNerveIso, faceCospanNerveIsoHorn22,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Iso.prod_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      nerveJoinIso_inr', ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      nerveJoinIso_inr']
    simp only [← Category.assoc (nerveMap faceCospanToCospanPoset), Iso.inv_hom_id_assoc]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rfl

private theorem faceCospanConeIsoSquare_inv_comp_leftConeNerveIso :
    faceCospanConeIsoSquare.{v}.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom =
      squareIsoNerve.hom ≫ nerveMap squarePosetToFaceSquare.{v} := by
  have h1 : (leftConeNerveIso FaceCospan.{v}).hom =
      faceCospanConeIsoSquare.{v}.hom ≫ squareIsoNerve.hom ≫ nerveMap squarePosetToFaceSquare.{v} := by
    rw [← Category.assoc, faceCospanConeIsoSquare_hom_comp_squareIsoNerve, Category.assoc]
    change _ = (leftConeNerveIso FaceCospan.{v}).hom ≫
      nerveMap (faceSquareToSquarePoset.{v} ⋙ squarePosetToFaceSquare.{v})
    rw [faceSquareToSquarePoset_comp_inv, nerveMap_id_eq, Category.comp_id]
  rw [h1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private def faceSquareEdge {a b : Join PointCat.{v} FaceCospan.{v}} (f : a ⟶ b) :
    (Δ[1] : SSet.{v}) ⟶ nerve (Join PointCat.{v} FaceCospan.{v}) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)

private theorem leftEdge_comp_faceCospanConeIsoSquare_inv :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        faceCospanConeIsoSquare.{v}.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom =
      faceSquareEdge (Join.edge (ULift.up (0 : Fin 1)) (AsSmall.up.obj WalkingCospan.left)) := by
  rw [faceCospanConeIsoSquare_inv_comp_leftConeNerveIso]
  apply SSet.yonedaEquiv.injective
  rw [faceSquareEdge, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private theorem topEdge_comp_faceCospanConeIsoSquare_inv :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫
        faceCospanConeIsoSquare.{v}.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom =
      faceSquareEdge (Join.edge (ULift.up (0 : Fin 1)) (AsSmall.up.obj WalkingCospan.right)) := by
  rw [faceCospanConeIsoSquare_inv_comp_leftConeNerveIso]
  apply SSet.yonedaEquiv.injective
  rw [faceSquareEdge, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private theorem bottomEdge_comp_faceCospanConeIsoSquare_inv :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫
        faceCospanConeIsoSquare.{v}.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom =
      faceSquareEdge ((Join.inclRight PointCat.{v} FaceCospan.{v}).map
        (AsSmall.up.map WalkingCospan.Hom.inl)) := by
  rw [faceCospanConeIsoSquare_inv_comp_leftConeNerveIso]
  apply SSet.yonedaEquiv.injective
  rw [faceSquareEdge, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private theorem rightEdge_comp_faceCospanConeIsoSquare_inv :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        faceCospanConeIsoSquare.{v}.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom =
      faceSquareEdge ((Join.inclRight PointCat.{v} FaceCospan.{v}).map
        (AsSmall.up.map WalkingCospan.Hom.inr)) := by
  rw [faceCospanConeIsoSquare_inv_comp_leftConeNerveIso]
  apply SSet.yonedaEquiv.injective
  rw [faceSquareEdge, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private theorem nerveOpIso_inv_simplexOpVertex (n : ℕ) :
    (nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋0⦌) (simplexOpVertex n) =
      nerveVertex (op (AsSmall.up.obj ⦋n⦌)) := by
  have hhom : (nerveOpIso (AsSmall.{v} SimplexCategory)).hom.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋n⦌))) = simplexOpVertex n := by
    apply SSet.opObjEquiv.injective
    refine (?_ : _ = nerveVertex (AsSmall.up.obj ⦋n⦌)).trans
      (Equiv.apply_symm_apply SSet.opObjEquiv (nerveVertex (AsSmall.up.obj ⦋n⦌))).symm
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i; exact nerveOpIso_hom_app_obj _ _ 0
    · fin_cases i; fin_cases j
      rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [← hhom, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]
  rfl

private theorem nerveOpIso_inv_simplexOpEdge {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋1⦌) (simplexOpEdge φ) =
      ComposableArrows.mk₁ (AsSmall.up.map φ).op := by
  have hhom : (nerveOpIso (AsSmall.{v} SimplexCategory)).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map φ).op) = simplexOpEdge φ := by
    apply SSet.opObjEquiv.injective
    refine (?_ : _ = ComposableArrows.mk₁ (AsSmall.up.map φ)).trans ?_
    · refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
      · fin_cases i
        · exact nerveOpIso_hom_app_obj _ _ 0
        · exact nerveOpIso_hom_app_obj _ _ 1
      · fin_cases i <;> fin_cases j
        · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
        · exact nerveOpIso_hom_app_map _ _ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        · exact absurd (leOfHom hij) (by decide)
        · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · let x : simplexCategoryNerve.{v} _⦋1⦌ := ComposableArrows.mk₁ (AsSmall.up.map φ)
      exact (Equiv.apply_symm_apply SSet.opObjEquiv x).symm
  rw [← hhom, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]
  rfl

/-- Boundary-edge identifications of `faceCospanConeToSquare (augmentationPullbackSquare V)`:
- `left` (`ι₀ ≫ sq` = `lift 𝟙 (const 0) ≫ sq`) is `V.forget` on `const ⦋0⦌ ⦋1⦌ 0 : V₁ ⟶ V₀`;
- `top` (`leftCylinderEndpoint 0 ≫ sq` = `lift (const 0) 𝟙 ≫ sq`) is `V.forget` on
  `const ⦋0⦌ ⦋1⦌ 1 : V₁ ⟶ V₀`;
- `bottom` (`leftCylinderEndpoint 1 ≫ sq` = `lift (const 1) 𝟙 ≫ sq`) and `right`
  (`ι₁ ≫ sq` = `lift 𝟙 (const 1) ≫ sq`) are BOTH the degree-`0` augmentation edge `V₀ ⟶ V_{-1}`
  (`joinConeLeg (augmentedSimplicialObjectConeEquiv C V) (simplexOpVertex 0)`). -/
theorem faceCospanConeToSquare_augmentationPullbackSquare_left {C : SSet.{v}}
    (V : AugmentedSimplicialObjectIn C) :
    SSet.ι₀ ≫ faceCospanConeToSquare (augmentationPullbackSquare V) =
      SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ V.forget := by
  rw [AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc]
  change ((lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        nerveMap faceCospanConeToAug : (Δ[1] : SSet.{v}) ⟶ augmentedSimplicialObjectIndex.{v}) ≫ V = _
  congr 1
  rw [leftEdge_comp_faceCospanConeIsoSquare_inv]
  apply SSet.yonedaEquiv.injective
  rw [faceSquareEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialObjectAugmentationInclusion_eq]
  change ((nerveMap faceCospanConeToAug).app (op ⦋1⦌) _) =
    (nerveMap _).app (op ⦋1⦌) ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋1⦌)
      (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
  rw [nerveOpIso_inv_simplexOpEdge]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · rfl
    · exact absurd (leOfHom hij) (by decide)
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem faceCospanConeToSquare_augmentationPullbackSquare_top {C : SSet.{v}}
    (V : AugmentedSimplicialObjectIn C) :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫
        faceCospanConeToSquare (augmentationPullbackSquare V) =
      SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ V.forget := by
  rw [AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc]
  change ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        nerveMap faceCospanConeToAug : (Δ[1] : SSet.{v}) ⟶ augmentedSimplicialObjectIndex.{v}) ≫ V = _
  congr 1
  rw [topEdge_comp_faceCospanConeIsoSquare_inv]
  apply SSet.yonedaEquiv.injective
  rw [faceSquareEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialObjectAugmentationInclusion_eq]
  change ((nerveMap faceCospanConeToAug).app (op ⦋1⦌) _) =
    (nerveMap _).app (op ⦋1⦌) ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋1⦌)
      (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
  rw [nerveOpIso_inv_simplexOpEdge]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · rfl
    · exact absurd (leOfHom hij) (by decide)
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private theorem augEdge_to_empty_eq {e₁ e₂ : (Δ[1] : SSet.{v}) ⟶ augmentedSimplicialObjectIndex.{v}}
    (h0 : (SSet.yonedaEquiv e₁).obj 0 = (SSet.yonedaEquiv e₂).obj 0)
    (h1 : (SSet.yonedaEquiv e₁).obj 1 = op (AsSmall.up.obj WithInitial.star))
    (h2 : (SSet.yonedaEquiv e₂).obj 1 = op (AsSmall.up.obj WithInitial.star)) :
    e₁ = e₂ := by
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i
    · exact h0
    · exact h1.trans h2.symm
  · fin_cases i <;> fin_cases j
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · have hsub : Subsingleton ((SSet.yonedaEquiv e₁).obj 0 ⟶ (SSet.yonedaEquiv e₁).obj 1) := by
        rw [h1]
        exact ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (WithInitial.starInitial.hom_ext _ _))⟩
      exact hsub.elim _ _
    · exact absurd (leOfHom hij) (by decide)
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem faceCospanConeToSquare_augmentationPullbackSquare_bottom {C : SSet.{v}}
    (V : AugmentedSimplicialObjectIn C) :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫
        faceCospanConeToSquare (augmentationPullbackSquare V) =
      SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv C V) (simplexOpVertex 0)).edge := by
  have hLeg : SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv C V) (simplexOpVertex 0)).edge =
      (SSet.yonedaEquiv.symm (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge) ≫
        V := by
    change SSet.yonedaEquiv.symm
      (V.app (op ⦋1⦌) (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge) = _
    rw [SSet.yonedaEquiv_symm_comp]
  rw [hLeg]
  change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom ≫
        nerveMap faceCospanConeToAug) ≫ V = _
  congr 1
  change ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        nerveMap faceCospanConeToAug : (Δ[1] : SSet.{v}) ⟶ augmentedSimplicialObjectIndex.{v}) = _
  rw [bottomEdge_comp_faceCospanConeIsoSquare_inv]
  have hSrc : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge)).obj 0 =
      op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) := by
    have h := (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).src_eq
    have hd : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge)).obj 0 =
        (augmentedSimplicialObjectIndex.{v}.δ 1
          (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge).obj 0 := rfl
    rw [hd, h]
    have hinl : (simplicialJoinInl (simplexCategoryNerve.{v}).op (Δ[0] : SSet.{v}) ≫
        simplicialObjectAugmentationIso.hom).app (op ⦋0⦌) (simplexOpVertex 0) =
        augmentedSimplexVertex 0 := by
      rw [simplicialObjectAugmentationIso_inl, simplicialObjectAugmentationInclusion_eq]
      change (nerveMap _).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋0⦌) (simplexOpVertex 0)) = _
      rw [nerveOpIso_inv_simplexOpVertex]
      rfl
    exact congrArg (fun F : ComposableArrows _ 0 ↦ F.obj 0) hinl
  have hTgt : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge)).obj 1 =
      op (AsSmall.up.obj WithInitial.star) := by
    have h := (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).tgt_eq
    have hd : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge)).obj 1 =
        (augmentedSimplicialObjectIndex.{v}.δ 0
          (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge).obj 0 := rfl
    rw [hd, h, simplicialObjectAugmentationIso_inr]
    dsimp only [simplicialObjectAugmentationPoint]
    rw [SSet.yonedaEquiv_const]
    rfl
  exact augEdge_to_empty_eq (by rw [faceSquareEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hSrc.symm)
    (by rw [faceSquareEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl) hTgt

theorem faceCospanConeToSquare_augmentationPullbackSquare_right {C : SSet.{v}}
    (V : AugmentedSimplicialObjectIn C) :
    SSet.ι₁ ≫ faceCospanConeToSquare (augmentationPullbackSquare V) =
      SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv C V) (simplexOpVertex 0)).edge := by
  rw [← faceCospanConeToSquare_augmentationPullbackSquare_bottom V]
  change ((lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        nerveMap faceCospanConeToAug) ≫ V =
    ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        nerveMap faceCospanConeToAug) ≫ V
  congr 1
  rw [rightEdge_comp_faceCospanConeIsoSquare_inv, bottomEdge_comp_faceCospanConeIsoSquare_inv]
  exact augEdge_to_empty_eq
    (by rw [faceSquareEdge, faceSquareEdge, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
    (by rw [faceSquareEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
    (by rw [faceSquareEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)

/-- Helper computing the `SimplexCategory` morphism associated to an edge `x ⟶ y` of
`FaceSquare` under `squareIndexMap ≫ projection Δ[n]`. -/
private theorem faceSquareEdge_comp_squareIndexMap_projection
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hS : s ∈ S) (hT : s ∈ T)
    {a b : Join PointCat.{v} FaceCospan.{v}} (f : a ⟶ b)
    {k l : ℕ} (φ : ⦋k⦌ ⟶ ⦋l⦌)
    (hk : ((squareData.{v} S T s hS hT).obj (op b)).dim = k)
    (hl : ((squareData.{v} S T s hS hT).obj (op a)).dim = l)
    (hmap : ∀ (i : Fin (k + 1)),
      stdSimplex.asOrderHom (SSet.yonedaEquiv ((squareData.{v} S T s hS hT).obj (op b)).simplex)
        (Fin.cast (congrArg (· + 1) hk.symm) i) =
      stdSimplex.asOrderHom (SSet.yonedaEquiv ((squareData.{v} S T s hS hT).obj (op a)).simplex)
        (Fin.cast (congrArg (· + 1) hl.symm) (φ.toOrderHom i))) :
    faceSquareEdge f ≫ (nerveOppositeIso FaceSquare.{v}).hom ≫
        SSet.opFunctor.map (nerveMap (squareData.{v} S T s hS hT)) ≫
        SimplicialObjectRestriction.projection (Δ[n] : SSet.{v}) =
      SSet.yonedaEquiv.symm (simplexOpEdge φ) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply SSet.opObjEquiv.injective
  let g := (squareData.{v} S T s hS hT).map f.op
  have hgDim : g.hom.left = eqToHom (show Δ[((squareData.{v} S T s hS hT).obj (op b)).dim] = Δ[k]
      from congrArg (fun m ↦ (Δ[m] : SSet.{v})) hk) ≫
      stdSimplex.map φ ≫
      eqToHom (show Δ[l] = Δ[((squareData.{v} S T s hS hT).obj (op a)).dim]
      from congrArg (fun m ↦ (Δ[m] : SSet.{v})) hl.symm) := by
    have hcomp := CategoryOfSimplices.w g
    have hmono : Mono ((squareData.{v} S T s hS hT).obj (op a)).simplex := mono_faceLift _ _ _ _
    apply (cancel_mono ((squareData.{v} S T s hS hT).obj (op a)).simplex).1
    rw [hcomp]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    have hi := hmap (Fin.cast (congrArg (· + 1) hk) i)
    have hcast : Fin.cast (congrArg (· + 1) hk.symm) (Fin.cast (congrArg (· + 1) hk) i) = i :=
      Fin.ext rfl
    rw [hcast] at hi
    change (stdSimplex.asOrderHom (SSet.yonedaEquiv ((squareData.{v} S T s hS hT).obj (op b)).simplex)) i = _
    rw [hi]
    cases hk; cases hl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Fin.cast_refl]
    have hnat := ConcreteCategory.congr_hom
      (((squareData.{v} S T s hS hT).obj (op a)).simplex.naturality φ.op)
      (stdSimplex.objEquiv.symm (𝟙 _))
    have hcomp2 : SSet.yonedaEquiv (stdSimplex.map φ ≫
        ((squareData.{v} S T s hS hT).obj (op a)).simplex) =
        (Δ[n] : SSet.{v}).map φ.op
          (SSet.yonedaEquiv ((squareData.{v} S T s hS hT).obj (op a)).simplex) := by
      change (((squareData.{v} S T s hS hT).obj (op a)).simplex.app _
        ((stdSimplex.map φ).app _ (stdSimplex.objEquiv.symm (𝟙 _)))) = _
      have hid : (stdSimplex.map φ).app (op ⦋_⦌) (stdSimplex.objEquiv.symm (𝟙 _)) =
          (Δ[_] : SSet.{v}).map φ.op (stdSimplex.objEquiv.symm (𝟙 _)) := by
        apply stdSimplex.objEquiv.injective
        change 𝟙 _ ≫ φ = φ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      rw [hid]
      exact hnat
    rw [hcomp2]
    rfl
  have hw : (nerveOppositeIso FaceSquare.{v}).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SSet.opObjEquiv.symm (ComposableArrows.mk₁ f.op) := by
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i
      · exact (nerveOpIso_hom_app_obj _ _ 0).trans rfl
      · exact (nerveOpIso_hom_app_obj _ _ 1).trans rfl
    · fin_cases i <;> fin_cases j
      · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · exact Subsingleton.elim _ _
      · exact absurd (leOfHom hij) (by decide)
      · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [SSet.yonedaEquiv_comp, faceSquareEdge, Equiv.apply_symm_apply]
  change SSet.opObjEquiv ((SimplicialObjectRestriction.projection (Δ[n] : SSet.{v})).app (op ⦋1⦌)
    ((SSet.opFunctor.map (nerveMap (squareData.{v} S T s hS hT))).app (op ⦋1⦌)
      ((nerveOppositeIso FaceSquare.{v}).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) = _
  rw [hw]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i
    · change AsSmall.up.obj ⦋((squareData.{v} S T s hS hT).obj (op b)).dim⦌ = AsSmall.up.obj ⦋k⦌
      rw [hk]
    · change AsSmall.up.obj ⦋((squareData.{v} S T s hS hT).obj (op a)).dim⦌ = AsSmall.up.obj ⦋l⦌
      rw [hl]
  · fin_cases i <;> fin_cases j
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · change AsSmall.up.map (stdSimplex.objEquiv (SSet.yonedaEquiv g.hom.left)) = _
      rw [hgDim]
      cases hk; cases hl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have hφ : stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map φ)) = φ := by
        change 𝟙 _ ≫ φ = φ; exact Category.id_comp φ
      rw [hφ]
      rfl
    · exact absurd (leOfHom hij) (by decide)
    · rw [Subsingleton.elim hij (𝟙 _), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- **First Čech-induction face square (`S = {0, ..., m+1}`, `T = {m+1, m+2}`, `s = m+1`)**:
- `left` (`ι₀ ≫ sq`) is `U(δ_{m+2}) : U_{m+2} ⟶ U_{m+1}`;
- `right` (`ι₁ ≫ sq`) is `U(const ⦋0⦌ ⦋1⦌ 0) : U₁ ⟶ U₀`. -/
@[expose] def cechInitFace (m : ℕ) : Finset (Fin (m + 3)) :=
  Finset.univ.erase (Fin.last (m + 2))

@[expose] def cechLastEdge (m : ℕ) : Finset (Fin (m + 3)) :=
  {Fin.castSucc (Fin.last (m + 1)), Fin.last (m + 2)}

theorem cechInitFace_union_lastEdge (m : ℕ) :
    cechInitFace m ∪ cechLastEdge m = Finset.univ := by
  ext x
  simp only [cechInitFace, cechLastEdge, Finset.mem_union, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_insert, Finset.mem_singleton, iff_true]
  by_cases h : x = Fin.last (m + 2)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

theorem cechInitFace_inter_lastEdge (m : ℕ) :
    cechInitFace m ∩ cechLastEdge m = {Fin.castSucc (Fin.last (m + 1))} := by
  ext x
  simp only [cechInitFace, cechLastEdge, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · rfl
    · exact (hne rfl).elim
  · rintro rfl
    refine ⟨?_, Or.inl rfl⟩
    intro h
    have := congrArg Fin.val h
    simp at this

/-- **Second Čech-induction face square (`S = {0, 1}`, `T = {1, ..., m+2}`, `s = 1`)**:
- `top` (`leftCylinderEndpoint 0 ≫ sq`) is `U(δ_0) : U_{m+2} ⟶ U_{m+1}`;
- `bottom` (`leftCylinderEndpoint 1 ≫ sq`) is `U(const ⦋0⦌ ⦋1⦌ 1) : U₁ ⟶ U₀`. -/
@[expose] def cechFirstEdge (m : ℕ) : Finset (Fin (m + 3)) :=
  {0, (1 : Fin (m + 3))}

@[expose] def cechTailFace (m : ℕ) : Finset (Fin (m + 3)) :=
  Finset.univ.erase 0

theorem cechFirstEdge_union_tailFace (m : ℕ) :
    cechFirstEdge m ∪ cechTailFace m = Finset.univ := by
  ext x
  simp only [cechFirstEdge, cechTailFace, Finset.mem_union, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_insert, Finset.mem_singleton, iff_true]
  by_cases h : x = 0
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem cechFirstEdge_inter_tailFace (m : ℕ) :
    cechFirstEdge m ∩ cechTailFace m = {(1 : Fin (m + 3))} := by
  ext x
  simp only [cechFirstEdge, cechTailFace, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · exact (hne rfl).elim
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this

private theorem orderIso_fin_unique {n : ℕ} {α : Type*} [LinearOrder α]
    (e₁ e₂ : Fin n ≃o α) : e₁ = e₂ := by
  have hAuto : ∀ f : Fin n ≃o Fin n, ∀ i : Fin n, f i = i := by
    cases n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m =>
      intro f
      have hle : ∀ g : Fin (m + 1) ≃o Fin (m + 1), ∀ i : Fin (m + 1), i ≤ g i := fun g i ↦ by
        induction i using Fin.induction with
        | zero => exact Fin.zero_le _
        | succ j ih =>
          have hlt : g j.castSucc < g j.succ := g.strictMono Fin.castSucc_lt_succ
          exact Fin.le_iff_val_le_val.2 (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt))
      intro i
      have hge : f i ≤ i := by
        have := f.monotone (hle f.symm i)
        simpa using this
      exact le_antisymm hge (hle f i)
  ext i
  have := hAuto (e₁.trans e₂.symm) i
  have := congrArg e₂ this
  simpa using this

private theorem orderedFace_asOrderHom_eq {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (k : ℕ) (hk : D.card - 1 = k) (i : Fin (k + 1)) :
    stdSimplex.asOrderHom
        (SSet.yonedaEquiv (faceLift (𝟙 (Δ[n] : SSet.{v})) D hD (le_top.trans (by simp [Subfunctor.range_id]))))
        (Fin.cast (congrArg (· + 1) hk.symm) i) =
      (D.orderEmbOfFin (by have := Finset.card_pos.2 hD; omega)) i := by
  have hcomp := faceLift_comp (𝟙 (Δ[n] : SSet.{v})) D hD (le_top.trans (by simp [Subfunctor.range_id]))
  rw [Category.comp_id] at hcomp
  rw [hcomp]
  have huniq := orderIso_fin_unique
    (D.orderIsoOfFin (by have := Finset.card_pos.2 hD; omega))
    ((Fin.castOrderIso (congrArg (· + 1) hk.symm)).trans (monoEquivOfFin D (by
      rw [Fintype.card_coe]
      have := Finset.card_pos.2 hD
      omega)))
  have hi := congrArg (fun e : Fin (k + 1) ≃o D ↦ (e i).val) huniq
  exact hi.symm

private theorem orderEmbOfFin_eq_of_strictMono {n k : ℕ} (D : Finset (Fin n)) (hD : D.card = k)
    (f : Fin k → Fin n) (hf_mono : StrictMono f) (hf_mem : ∀ i, f i ∈ D) (i : Fin k) :
    D.orderEmbOfFin hD i = f i := by
  have hrange : ∀ x ∈ D, ∃ j, f j = x := by
    have hcard : (Finset.univ.image f).card = D.card := by
      rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_fin, hD]
    have hsub : Finset.univ.image f ⊆ D := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩; exact hf_mem j
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro x hx; rw [← heq] at hx; rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  let e : Fin k ≃o D :=
    OrderIso.ofRelIsoLT (RelIso.ofSurjective
      ⟨⟨fun j ↦ ⟨f j, hf_mem j⟩, fun a b h ↦ hf_mono.injective (congrArg Subtype.val h)⟩,
        fun {a b} ↦ hf_mono.lt_iff_lt⟩
      fun ⟨x, hx⟩ ↦ by rcases hrange x hx with ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have heq := orderIso_fin_unique (D.orderIsoOfFin hD) e
  exact congrArg (fun g : Fin k ≃o D ↦ (g i).val) heq

theorem faceCospanConeToSquare_cechInit_left {C : SSet.{v}}
    (U : SimplicialObjectIn C) (m : ℕ) :
    SSet.ι₀ ≫ faceCospanConeToSquare
        (faceSquareDiagram U (cechInitFace m) (cechLastEdge m)
          (Fin.castSucc (Fin.last (m + 1))) (cechInitFace_inter_lastEdge m)) =
      SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ U := by
  dsimp only [faceCospanConeToSquare, faceSquareDiagram, squareIndexMap, diagram, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  change ((lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        (nerveOppositeIso FaceSquare.{v}).hom) ≫
        SSet.opFunctor.map (nerveMap (squareData _ _ _ _ _)) ≫
        SimplicialObjectRestriction.projection (Δ[m + 2] : SSet.{v}) = _
  rw [leftEdge_comp_faceCospanConeIsoSquare_inv, Category.assoc (faceSquareEdge _)]
  have hCardS : (cechInitFace m).card = m + 2 := by simp [cechInitFace]
  refine faceSquareEdge_comp_squareIndexMap_projection _ _ _ _ _ _
    (SimplexCategory.δ (Fin.last (m + 2)))
    (by rw [simplexFaceDiagram_obj_dim]; change (cechInitFace m).card - 1 = m + 1; omega)
    (by rw [simplexFaceDiagram_obj_dim]; change (Finset.univ : Finset (Fin (m + 3))).card - 1 = m + 2; simp)
    fun i ↦ ?_
  dsimp only [squareData, simplexFaceDiagram, squareLabel, cospanLabel, faceLabel,
    CategoryOfSimplices.mk, CategoryOfSimplices.simplex, AsSmall.up, AsSmall.down]
  rw [orderedFace_asOrderHom_eq (cechInitFace m) _ (m + 1) (by omega) i,
    orderedFace_asOrderHom_eq Finset.univ _ (m + 2) (by simp)]
  rw [orderEmbOfFin_eq_of_strictMono (cechInitFace m) hCardS Fin.castSucc
      (fun _ _ h ↦ h) (fun a ↦ by simp [cechInitFace, Fin.castSucc_ne_last]) i,
    orderEmbOfFin_eq_of_strictMono Finset.univ (by simp) id (fun _ _ h ↦ h) (fun _ ↦ Finset.mem_univ _)]
  exact (congrFun Fin.succAbove_last i).symm

theorem faceCospanConeToSquare_cechInit_right {C : SSet.{v}}
    (U : SimplicialObjectIn C) (m : ℕ) :
    SSet.ι₁ ≫ faceCospanConeToSquare
        (faceSquareDiagram U (cechInitFace m) (cechLastEdge m)
          (Fin.castSucc (Fin.last (m + 1))) (cechInitFace_inter_lastEdge m)) =
      SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ U := by
  dsimp only [faceCospanConeToSquare, faceSquareDiagram, squareIndexMap, diagram, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  change ((lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        (nerveOppositeIso FaceSquare.{v}).hom) ≫
        SSet.opFunctor.map (nerveMap (squareData _ _ _ _ _)) ≫
        SimplicialObjectRestriction.projection (Δ[m + 2] : SSet.{v}) = _
  rw [rightEdge_comp_faceCospanConeIsoSquare_inv, Category.assoc (faceSquareEdge _)]
  have hne : Fin.castSucc (Fin.last (m + 1)) ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
  have hCardT : (cechLastEdge m).card = 2 := by
    simp [cechLastEdge, Finset.card_pair hne]
  refine faceSquareEdge_comp_squareIndexMap_projection _ _ _ _ _ _
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (by rw [simplexFaceDiagram_obj_dim]; change ({Fin.castSucc (Fin.last (m + 1))} : Finset _).card - 1 = 0; simp)
    (by rw [simplexFaceDiagram_obj_dim]; change (cechLastEdge m).card - 1 = 1; omega)
    fun i ↦ ?_
  have hi : i = 0 := Fin.eq_zero i; subst hi
  dsimp only [squareData, simplexFaceDiagram, squareLabel, cospanLabel, faceLabel,
    CategoryOfSimplices.mk, CategoryOfSimplices.simplex, AsSmall.up, AsSmall.down, Join.inclRight]
  rw [orderedFace_asOrderHom_eq {Fin.castSucc (Fin.last (m + 1))} _ 0 (by simp) 0,
    orderedFace_asOrderHom_eq (cechLastEdge m) _ 1 (by omega)]
  rw [orderEmbOfFin_eq_of_strictMono {Fin.castSucc (Fin.last (m + 1))} (by simp)
      (fun _ ↦ Fin.castSucc (Fin.last (m + 1))) (fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (by decide))
      (fun _ ↦ by simp) 0,
    orderEmbOfFin_eq_of_strictMono (cechLastEdge m) hCardT
      (fun a ↦ if a = 0 then Fin.castSucc (Fin.last (m + 1)) else Fin.last (m + 2))
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · exact Fin.castSucc_lt_last _
        · exact absurd hab (by decide)
        · exact absurd hab (by decide))
      (fun a ↦ by fin_cases a <;> simp [cechLastEdge])]
  rfl

theorem faceCospanConeToSquare_cechTail_top {C : SSet.{v}}
    (U : SimplicialObjectIn C) (m : ℕ) :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ faceCospanConeToSquare
        (faceSquareDiagram U (cechFirstEdge m) (cechTailFace m)
          (1 : Fin (m + 3)) (cechFirstEdge_inter_tailFace m)) =
      SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ U := by
  dsimp only [faceCospanConeToSquare, faceSquareDiagram, squareIndexMap, diagram, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  change ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        (nerveOppositeIso FaceSquare.{v}).hom) ≫
        SSet.opFunctor.map (nerveMap (squareData _ _ _ _ _)) ≫
        SimplicialObjectRestriction.projection (Δ[m + 2] : SSet.{v}) = _
  rw [topEdge_comp_faceCospanConeIsoSquare_inv, Category.assoc (faceSquareEdge _)]
  have hCardT : (cechTailFace m).card = m + 2 := by simp [cechTailFace]
  refine faceSquareEdge_comp_squareIndexMap_projection _ _ _ _ _ _
    (SimplexCategory.δ (0 : Fin (m + 3)))
    (by rw [simplexFaceDiagram_obj_dim]; change (cechTailFace m).card - 1 = m + 1; omega)
    (by rw [simplexFaceDiagram_obj_dim]; change (Finset.univ : Finset (Fin (m + 3))).card - 1 = m + 2; simp)
    fun i ↦ ?_
  dsimp only [squareData, simplexFaceDiagram, squareLabel, cospanLabel, faceLabel,
    CategoryOfSimplices.mk, CategoryOfSimplices.simplex, AsSmall.up, AsSmall.down]
  rw [orderedFace_asOrderHom_eq (cechTailFace m) _ (m + 1) (by omega) i,
    orderedFace_asOrderHom_eq Finset.univ _ (m + 2) (by simp)]
  rw [orderEmbOfFin_eq_of_strictMono (cechTailFace m) hCardT Fin.succ
      (fun _ _ h ↦ Fin.succ_lt_succ_iff.2 h) (fun a ↦ by simp [cechTailFace, Fin.succ_ne_zero]) i,
    orderEmbOfFin_eq_of_strictMono Finset.univ (by simp) id (fun _ _ h ↦ h) (fun _ ↦ Finset.mem_univ _)]
  exact (congrFun Fin.succAbove_zero i).symm

theorem faceCospanConeToSquare_cechTail_bottom {C : SSet.{v}}
    (U : SimplicialObjectIn C) (m : ℕ) :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ faceCospanConeToSquare
        (faceSquareDiagram U (cechFirstEdge m) (cechTailFace m)
          (1 : Fin (m + 3)) (cechFirstEdge_inter_tailFace m)) =
      SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ U := by
  dsimp only [faceCospanConeToSquare, faceSquareDiagram, squareIndexMap, diagram, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  change ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      faceCospanConeIsoSquare.inv ≫ (leftConeNerveIso FaceCospan.{v}).hom) ≫
        (nerveOppositeIso FaceSquare.{v}).hom) ≫
        SSet.opFunctor.map (nerveMap (squareData _ _ _ _ _)) ≫
        SimplicialObjectRestriction.projection (Δ[m + 2] : SSet.{v}) = _
  rw [bottomEdge_comp_faceCospanConeIsoSquare_inv, Category.assoc (faceSquareEdge _)]
  have hne : (0 : Fin (m + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hCardS : (cechFirstEdge m).card = 2 := by
    simp [cechFirstEdge, Finset.card_pair hne]
  refine faceSquareEdge_comp_squareIndexMap_projection _ _ _ _ _ _
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (by rw [simplexFaceDiagram_obj_dim]; change ({(1 : Fin (m + 3))} : Finset _).card - 1 = 0; simp)
    (by rw [simplexFaceDiagram_obj_dim]; change (cechFirstEdge m).card - 1 = 1; omega)
    fun i ↦ ?_
  have hi : i = 0 := Fin.eq_zero i; subst hi
  dsimp only [squareData, simplexFaceDiagram, squareLabel, cospanLabel, faceLabel,
    CategoryOfSimplices.mk, CategoryOfSimplices.simplex, AsSmall.up, AsSmall.down, Join.inclRight]
  rw [orderedFace_asOrderHom_eq {(1 : Fin (m + 3))} _ 0 (by simp) 0,
    orderedFace_asOrderHom_eq (cechFirstEdge m) _ 1 (by omega)]
  rw [orderEmbOfFin_eq_of_strictMono {(1 : Fin (m + 3))} (by simp)
      (fun _ ↦ (1 : Fin (m + 3))) (fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (by decide))
      (fun _ ↦ by simp) 0,
    orderEmbOfFin_eq_of_strictMono (cechFirstEdge m) hCardS
      (fun a ↦ if a = 0 then (0 : Fin (m + 3)) else 1)
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · show ((0 : Fin (m + 3)) : ℕ) < (1 : Fin (m + 3)); simp
        · exact absurd hab (by decide)
        · exact absurd hab (by decide))
      (fun a ↦ by fin_cases a <;> simp [cechFirstEdge])]
  rfl

/-! ### Section 4: Essentially small sheaf fibers, inline 6.3.5.24, Čech induction, and partial HTT Lemma 6.3.5.15 -/

/-- **Essentially `u`-small homotopy fibers for morphisms of `Shv̂(LTopᵒᵖ)` (`lTopSheaves.{u}`).**
An edge `α : F ⟶ G` in `lTopSheaves.{u}` has essentially `u`-small fibers if for every ∞-topos
`X : SSet.{u + 1}`, every object `c : X _⦋0⦌`, and every point `b` of `G|_X(c)`, the homotopy fiber
of `F|_X(c) ⟶ G|_X(c)` over `b` is essentially `u`-small (`HasEssentiallySmallFiberAt`). -/
@[expose] def HasEssentiallySmallLTopSheafFibers
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) : Prop :=
  ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (c : X _⦋0⦌)
    (b : (presheaves.kanValue
      ((lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι).app (op ⦋0⦌)
        ((lTopSheaves.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv α))) c).obj _⦋0⦌),
    HasEssentiallySmallFiberAt
      (presheaves.kanValueMap
        ((Edge.mk' (SSet.yonedaEquiv α)).map
          (lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι)) c).hom b

private theorem isSquareWithSides_taut {C : SSet.{v}} (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    let v00 : C _⦋0⦌ := (SSet.ι₀ ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let v10 : C _⦋0⦌ := (SSet.ι₀ ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    let v01 : C _⦋0⦌ := (SSet.ι₁ ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let v11 : C _⦋0⦌ := (SSet.ι₁ ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    let xa : Edge v00 v10 :=
      (Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ s))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
    let xb : Edge v00 v01 :=
      (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ s))).ofEq
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
          have h : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const,
                Category.assoc, SSet.ι₀_fst, Category.comp_id]
            · rw [Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id,
                Category.assoc, SSet.ι₀_snd, SSet.comp_const]
          have h' : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ s =
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫ SSet.ι₀ ≫ s := by
            rw [← Category.assoc, h, Category.assoc]
          rw [h', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
          have h : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const,
                Category.assoc, SSet.ι₁_fst, Category.comp_id]
            · rw [Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id,
                Category.assoc, SSet.ι₁_snd, SSet.comp_const]
          have h' : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 0 (Δ[1] : SSet.{v}) ≫ s =
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫ SSet.ι₁ ≫ s := by
            rw [← Category.assoc, h, Category.assoc]
          rw [h', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
    let ac : Edge v10 v11 :=
      (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ s))).ofEq
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
          have h : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const,
                Category.assoc, SSet.ι₀_fst, Category.comp_id]
            · rw [Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id,
                Category.assoc, SSet.ι₀_snd, SSet.comp_const]
          have h' : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ s =
              (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫ SSet.ι₀ ≫ s := by
            rw [← Category.assoc, h, Category.assoc]
          rw [h', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
          have h : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const,
                Category.assoc, SSet.ι₁_fst, Category.comp_id]
            · rw [Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id,
                Category.assoc, SSet.ι₁_snd, SSet.comp_const]
          have h' : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
              leftCylinderEndpoint 1 (Δ[1] : SSet.{v}) ≫ s =
              (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫ SSet.ι₁ ≫ s := by
            rw [← Category.assoc, h, Category.assoc]
          rw [h', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
    let bc : Edge v01 v11 :=
      (Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ s))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
    IsSquareWithSides s xa xb ac bc := by
  intro v00 v10 v01 v11 xa xb ac bc
  exact ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
    Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩

private theorem isPullbackSquare_comp_lTopSheafRestriction_ι
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hsq : IsPullbackSquare sq) :
    IsPullbackSquare (sq ≫ lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι) := by
  have : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
  have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory :=
    (isInfinityTopos_largeSheaves.{u} hX).quasicategory_ambient
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h1 : IsPullbackSquare (sq ≫ lTopSheafRestriction.{u} hX) := by
    rw [IsPullbackSquare, ← Category.assoc]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      admitsFiniteColimits_op_lTopSheaves.{u} _).1
      (isLeftExact_lTopSheafRestriction.{u} hX) _ _ hsq
  rw [← Category.assoc, IsPullbackSquare, ← Category.assoc]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_largeSheaves X) _).1
    (isLeftExact_largeSheaves_ι X) _ _ h1

private theorem hasEssentiallySmallFiberAt_kanValueMap_of_edge_eq {X : SSet.{u + 1}}
    {A B A' B' : (presheaves X) _⦋0⦌} (e₁ : Edge A B) (e₂ : Edge A' B')
    (hA : A = A') (hB : B = B') (he : e₁.edge = e₂.edge) (c : X _⦋0⦌)
    (b : (presheaves.kanValue B c).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (presheaves.kanValueMap e₁ c).hom b ↔
      HasEssentiallySmallFiberAt (presheaves.kanValueMap e₂ c).hom
        (hB ▸ b) := by
  subst hA; subst hB
  have h : e₁ = e₂ := by cases e₁; cases e₂; simp only [Edge.edge] at he; subst he; rfl
  subst h; rfl

private theorem eval_presheaf_local {C : SSet.{u}} (U : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) U =
      spaces.ofKan (presheaves.kanValue U x) := by
  unfold presheaves.kanValue
  rw [spaces.ofKan_vertexEquiv]
  have hU : U = functionSpaceVertexEquiv _ _ (presheaves.vertexEquiv C U) :=
    (Equiv.symm_apply_apply (presheaves.vertexEquiv C) U).symm
  conv_lhs => rw [hU]
  exact evalAtVertex_app_functionSpaceVertexEquiv (presheaves.vertexEquiv C U) _

/-- **Unconditional pullback stability of `HasEssentiallySmallLTopSheafFibers` (horizontal).**
In any pullback square `sq : Δ[1] ⊗ Δ[1] ⟶ lTopSheaves.{u}`, if `ι₁ ≫ sq` has essentially
`u`-small fibers, then `ι₀ ≫ sq` has essentially `u`-small fibers. -/
theorem hasEssentiallySmallLTopSheafFibers_of_pullback
    {sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hsq : IsPullbackSquare sq)
    (hRight : HasEssentiallySmallLTopSheafFibers.{u} (SSet.ι₁ ≫ sq)) :
    HasEssentiallySmallLTopSheafFibers.{u} (SSet.ι₀ ≫ sq) := by
  intro X hX c b
  let R := lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι
  have hPb : IsPullbackSquare (sq ≫ R) := isPullbackSquare_comp_lTopSheafRestriction_ι hX hsq
  have hSides := isSquareWithSides_taut (sq ≫ R)
  have hEqLeft : ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ sq))).map R).edge =
      ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ sq ≫ R))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])).edge := by
    change R.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.ι₀ ≫ sq)) =
      SSet.yonedaEquiv (SSet.ι₀ ≫ sq ≫ R)
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  have hEqRight : ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ sq))).map R).edge =
      ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ sq ≫ R))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])).edge := by
    change R.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.ι₁ ≫ sq)) =
      SSet.yonedaEquiv (SSet.ι₁ ≫ sq ≫ R)
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  have hV0L : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ sq))) =
      (SSet.ι₀ ≫ sq ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← Category.assoc]; rfl
  have hV1L : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ sq))) =
      (SSet.ι₀ ≫ sq ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← Category.assoc]; rfl
  have hV0R : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ sq))) =
      (SSet.ι₁ ≫ sq ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← Category.assoc]; rfl
  have hV1R : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ sq))) =
      (SSet.ι₁ ≫ sq ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, ← Category.assoc]; rfl
  have h1 := (hasEssentiallySmallFiberAt_kanValueMap_of_edge_eq
    ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ sq))).map R)
    ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ sq ≫ R))).ofEq
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const])) hV0L hV1L hEqLeft c b).2
  apply h1
  rw [hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare hPb hSides c _]
  have hR' : ∀ z, HasEssentiallySmallFiberAt
      (presheaves.kanValueMap ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ sq ≫ R))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])) c).hom z := by
    intro z
    have h2 := (hasEssentiallySmallFiberAt_kanValueMap_of_edge_eq
      ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ sq))).map R)
      ((Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ sq ≫ R))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])) hV0R hV1R hEqRight c (hV1R.symm ▸ z)).1 (hRight hX c _)
    simpa only [eqRec_eq_cast, cast_cast, cast_eq] using h2
  exact hR' _

/-- **Unconditional pullback stability of `HasEssentiallySmallLTopSheafFibers` (vertical).**
In any pullback square `sq : Δ[1] ⊗ Δ[1] ⟶ lTopSheaves.{u}`, if `leftCylinderEndpoint 1 _ ≫ sq`
has essentially `u`-small fibers, then `leftCylinderEndpoint 0 _ ≫ sq` has essentially `u`-small
fibers. -/
theorem hasEssentiallySmallLTopSheafFibers_of_pullback_vertical
    {sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hsq : IsPullbackSquare sq)
    (hBottom : HasEssentiallySmallLTopSheafFibers.{u}
      (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ sq)) :
    HasEssentiallySmallLTopSheafFibers.{u}
      (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ sq) := by
  have hSwap : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ sq) :=
    (isPullbackSquare_swap sq).2 hsq
  have h0 : SSet.ι₀ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ sq =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ sq := by
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
  have h1 : SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ sq =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ sq := by
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
  rw [← h0]
  intro X hX c b
  exact hasEssentiallySmallLTopSheafFibers_of_pullback hSwap (by rw [h1]; exact hBottom) hX c b

/-- **Homotopy-square invariance of `HasEssentiallySmallFiberAt` on `printedPresheaves X`.** -/
private theorem hasEssentiallySmallFiberAt_kanValueMap_of_homotopySquare
    {X : SSet.{u + 1}}
    {A B A' B' : (printedPresheaves X) _⦋0⦌}
    (e : Edge A B) (e' : Edge A' B')
    (a : Edge A A') (b : Edge B B')
    (ha : letI : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
      IsIso (homMk a))
    (hb : letI : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
      IsIso (homMk b))
    (hcomm : letI : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
      homMk e ≫ homMk b = homMk a ≫ homMk e')
    (hsrc : ∀ c x, HasEssentiallySmallFiberAt (presheaves.kanValueMap e c).hom x) :
    ∀ c x', HasEssentiallySmallFiberAt (presheaves.kanValueMap e' c).hom x' := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro c x'
  let ev := evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1}
  have hToKan : ∀ {P Q : (printedPresheaves X) _⦋0⦌} (u : Edge P Q),
      (spaces.ofKan (presheaves.kanValue P c) = ev.app (op ⦋0⦌) P) ∧
      (spaces.ofKan (presheaves.kanValue Q c) = ev.app (op ⦋0⦌) Q) ∧
      (spacesEdgeOfHom (presheaves.kanValueMap u c)).edge = (u.map ev).edge := by
    intro P Q u
    exact ⟨(eval_presheaf_local P c).symm, (eval_presheaf_local Q c).symm,
      presheaves.spacesEdgeOfHom_kanValueMap u c⟩
  have hIsoOf : ∀ {P Q : (printedPresheaves X) _⦋0⦌} (u : Edge P Q),
      IsIso (homMk u) → HasSimplicialHomotopyInverse (presheaves.kanValueMap u c).hom := by
    intro P Q u hu
    have huEv : IsIso (homMk (u.map ev)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]; infer_instance
    have huSp : IsIso (homMk (spacesEdgeOfHom (presheaves.kanValueMap u c))) := by
      obtain ⟨hP, hQ, heq⟩ := hToKan u
      have hc := homMk_eq_of_edge_eq_local (spacesEdgeOfHom (presheaves.kanValueMap u c))
        (u.map ev) hP hQ heq
      rw [hc]; infer_instance
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact huSp
  have haInv : HasSimplicialHomotopyInverse (presheaves.kanValueMap a c).hom := hIsoOf a ha
  have hbInv : HasSimplicialHomotopyInverse (presheaves.kanValueMap b c).hom := hIsoOf b hb
  have hHomEq : homMk (spacesEdgeOfHom (presheaves.kanValueMap e c ≫ presheaves.kanValueMap b c)) =
      homMk (spacesEdgeOfHom (presheaves.kanValueMap a c ≫ presheaves.kanValueMap e' c)) := by
    rw [homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp]
    obtain ⟨hA, hB, heE⟩ := hToKan e
    obtain ⟨_, hB', heB⟩ := hToKan b
    obtain ⟨_, hA', heA⟩ := hToKan a
    obtain ⟨_, _, heE'⟩ := hToKan e'
    rw [homMk_eq_of_edge_eq_local _ _ hA hB heE, homMk_eq_of_edge_eq_local _ _ hB hB' heB,
      homMk_eq_of_edge_eq_local _ _ hA hA' heA, homMk_eq_of_edge_eq_local _ _ hA' hB' heE']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    have hmap := congrArg (SSet.mapHomotopyCategory ev).map hcomm
    simpa only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] using hmap
  have hsq : Nonempty (SSet.Homotopy
      ((presheaves.kanValueMap e c).hom ≫ (presheaves.kanValueMap b c).hom)
      ((presheaves.kanValueMap a c).hom ≫ (presheaves.kanValueMap e' c).hom)) :=
    (homMk_spacesEdgeOfHom_eq_iff_homotopy
      (presheaves.kanValueMap e c ≫ presheaves.kanValueMap b c)
      (presheaves.kanValueMap a c ≫ presheaves.kanValueMap e' c)).1 hHomEq
  have := (presheaves.kanValue A c).property
  have := (presheaves.kanValue B c).property
  have := (presheaves.kanValue A' c).property
  have := (presheaves.kanValue B' c).property
  have hπ₀ : Function.Bijective (π₀Functor.map (presheaves.kanValueMap b c).hom) :=
    (isIso_iff_bijective (π₀Functor.map (presheaves.kanValueMap b c).hom)).mp
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hbInv))
  obtain ⟨x₀, hx₀⟩ := hπ₀.2 (π₀.mk x')
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x₀
  have hπ : π₀.mk ((presheaves.kanValueMap b c).hom.app (op ⦋0⦌) x) = π₀.mk x' := hx₀
  rw [← hasEssentiallySmallFiberAt_iff_of_π₀_mk_eq _ hπ]
  exact (hasEssentiallySmallFiberAt_iff_of_homotopySquare haInv hbInv hsq x).1 (hsrc c x)

/-- Extract the commuting square `top ≫ right = left ≫ bottom` in `h(C)` from any square
`sq : Δ[1] ⊗ Δ[1] ⟶ C` in a quasicategory `C`. -/
private theorem homMk_square_comm {C : SSet.{v}} [C.Quasicategory]
    (sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C)
    {v00 v10 v01 v11 : C _⦋0⦌}
    (xa : Edge v00 v10) (xb : Edge v00 v01) (ac : Edge v10 v11) (bc : Edge v01 v11)
    (h : IsSquareWithSides sq xa xb ac bc) :
    homMk xa ≫ homMk ac = homMk xb ≫ homMk bc := by
  let diag : Edge v00 v11 :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ cubeUpperTriangle ≫ sq))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          Category.assoc (stdSimplex.δ (1 : Fin 2)), cubeUpperTriangle_diag_δ₁]
        have h0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
            stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{v}))
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst, Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_one_eq_const]
          · rw [lift_snd, Category.assoc, lift_snd, SSet.comp_const]
        rw [h0, Category.assoc, ← h.left, xa.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          Category.assoc (stdSimplex.δ (0 : Fin 2)), cubeUpperTriangle_diag_δ₀]
        have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
            stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{v}))
              (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst, Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_zero_eq_const]
          · rw [lift_snd, Category.assoc, lift_snd, SSet.comp_const]
        rw [h1, Category.assoc, ← h.right, bc.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  let tUp : Edge.CompStruct xa ac diag :=
    { simplex := SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)
      d₂ := by
        change C.δ 2 (SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeUpperTriangle_δ₂_local]
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq) = _
        rw [← h.left, Equiv.apply_symm_apply]; rfl
      d₀ := by
        change C.δ 0 (SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeUpperTriangle_δ₀_local]
        change SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sq) = _
        rw [← h.bottom, Equiv.apply_symm_apply]; rfl
      d₁ := by
        change C.δ 1 (SSet.yonedaEquiv (cubeUpperTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl }
  let tLo : Edge.CompStruct xb bc diag :=
    { simplex := SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)
      d₂ := by
        change C.δ 2 (SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeLowerTriangle_δ₂_local]
        change SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sq) = _
        rw [← h.top, Equiv.apply_symm_apply]; rfl
      d₀ := by
        change C.δ 0 (SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, cubeLowerTriangle_δ₀_local]
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq) = _
        rw [← h.right, Equiv.apply_symm_apply]; rfl
      d₁ := by
        change C.δ 1 (SSet.yonedaEquiv (cubeLowerTriangle ≫ sq)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          cubeUpperTriangle_δ₁_eq_lower_local.symm, Category.assoc]; rfl }
  exact (HomotopyCategory.homMk_comp_homMk tUp).trans (HomotopyCategory.homMk_comp_homMk tLo).symm

/-- Endpoint evaluations of `uncurry (SSet.yonedaEquiv.symm ψ.edge)` for an edge `ψ` in a functor
quasicategory `Fun(K, C)`. -/
private theorem ι₀_comp_uncurry_edge {K C : SSet.{v}} {U V : K ⟶ C}
    (ψ : Edge (functionSpaceVertexEquiv K C U) (functionSpaceVertexEquiv K C V)) :
    SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm ψ.edge) = U := by
  have h1 : SSet.ι₀ = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : K ⟶ Δ[0]) ≫
      (K ◁ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, SSet.ι₀_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.stdSimplex.δ_one_eq_const,
        SSet.comp_const, SSet.ι₀_snd]
  rw [h1, Category.assoc, ← uncurry_natural_left, ψ.δ_one_yonedaEquiv_symm,
    uncurry_functionSpaceVertex_eq, ← Category.assoc, lift_fst, Category.id_comp]

private theorem ι₁_comp_uncurry_edge {K C : SSet.{v}} {U V : K ⟶ C}
    (ψ : Edge (functionSpaceVertexEquiv K C U) (functionSpaceVertexEquiv K C V)) :
    SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm ψ.edge) = V := by
  have h1 : SSet.ι₁ = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : K ⟶ Δ[0]) ≫
      (K ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, SSet.ι₁_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.stdSimplex.δ_zero_eq_const,
        SSet.comp_const, SSet.ι₁_snd]
  rw [h1, Category.assoc, ← uncurry_natural_left, ψ.δ_zero_yonedaEquiv_symm,
    uncurry_functionSpaceVertex_eq, ← Category.assoc, lift_fst, Category.id_comp]

private theorem evalAtVertex_pre_eq {K L C : SSet.{v}} (f : K ⟶ L) (v : K _⦋0⦌) :
    evalAtVertex (f.app (op ⦋0⦌) v) C = (MonoidalClosed.pre f).app C ≫ evalAtVertex v C := by
  dsimp only [evalAtVertex, PointwiseIsomorphisms.evaluation]
  rw [← Category.assoc]
  have h1 : (MonoidalClosed.pre f).app C ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 _) ≫ (K ◁ (MonoidalClosed.pre f).app C) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h1, Category.assoc, ← uncurry_eq, MonoidalClosed.uncurry_pre, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]

private theorem forgetMap_comp_evalZero (C : SSet.{v}) :
    forgetMap C ≫ evalAtVertex (simplexOpVertex 0) C =
      evalAtVertex (augmentedSimplexVertex 0) C := by
  have h0 : simplicialObjectAugmentationInclusion.{v}.app (op ⦋0⦌) (simplexOpVertex 0) =
      augmentedSimplexVertex 0 := by
    rw [simplicialObjectAugmentationInclusion_eq]
    change (nerveMap _).app (op ⦋0⦌)
      ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋0⦌) (simplexOpVertex 0)) = _
    rw [nerveOpIso_inv_simplexOpVertex]; rfl
  rw [← h0]
  exact (evalAtVertex_pre_eq simplicialObjectAugmentationInclusion.{v} (simplexOpVertex 0)).symm

private theorem exists_edge_of_homotopyCategory_hom {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌}
    (a : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : Edge x y, homMk e = a := by
  let E := (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor
  obtain ⟨g₀, hg₀⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (E.map a)
  refine ⟨SSet.Edge.ofTruncated g₀, ?_⟩
  apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory C)).functor.map_injective
  change E.map (SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated g₀)) = E.map a
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  exact hg₀

private theorem exists_compStruct_of_homMk_comp {C : SSet.{v}} [C.Quasicategory]
    {x y z : C _⦋0⦌} (u : Edge x y) (v : Edge y z) (w : Edge x z)
    (h : homMk u ≫ homMk v = homMk w) :
    Nonempty (Edge.CompStruct u v w) := by
  have h2 := congrArg (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map h
  rw [Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h2
  exact ⟨SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac h2)⟩

/-- Naturality square in `h(C)` induced by an edge `ψ : U ⟶ V` in `Fun(K, C)` along an edge
`e : Δ[1] ⟶ K` from `v₀` to `v₁`. -/
private theorem homMk_naturality_of_functorEdge {K C : SSet.{v}} [C.Quasicategory]
    {U V : K ⟶ C}
    (ψ : Edge (functionSpaceVertexEquiv K C U) (functionSpaceVertexEquiv K C V))
    (e : (Δ[1] : SSet.{v}) ⟶ K) {v₀ v₁ : K _⦋0⦌}
    (hv₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (hv₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁) :
    let eU : Edge (U.app (op ⦋0⦌) v₀) (U.app (op ⦋0⦌) v₁) :=
      (Edge.mk' (SSet.yonedaEquiv (e ≫ U))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            exact congrArg (U.app (op ⦋0⦌)) hv₀)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            exact congrArg (U.app (op ⦋0⦌)) hv₁)
    let eV : Edge (V.app (op ⦋0⦌) v₀) (V.app (op ⦋0⦌) v₁) :=
      (Edge.mk' (SSet.yonedaEquiv (e ≫ V))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            exact congrArg (V.app (op ⦋0⦌)) hv₀)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            exact congrArg (V.app (op ⦋0⦌)) hv₁)
    let ψ₀ : Edge (U.app (op ⦋0⦌) v₀) (V.app (op ⦋0⦌) v₀) :=
      (ψ.map (evalAtVertex v₀ C)).ofEq (evalAtVertex_app_functionSpaceVertexEquiv U v₀)
        (evalAtVertex_app_functionSpaceVertexEquiv V v₀)
    let ψ₁ : Edge (U.app (op ⦋0⦌) v₁) (V.app (op ⦋0⦌) v₁) :=
      (ψ.map (evalAtVertex v₁ C)).ofEq (evalAtVertex_app_functionSpaceVertexEquiv U v₁)
        (evalAtVertex_app_functionSpaceVertexEquiv V v₁)
    homMk eU ≫ homMk ψ₁ = homMk ψ₀ ≫ homMk eV := by
  intro eU eV ψ₀ ψ₁
  let sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C :=
    (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ uncurry (SSet.yonedaEquiv.symm ψ.edge)
  have hL : SSet.yonedaEquiv.symm eU.edge =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ U)) = SSet.ι₀ ≫ sq
    rw [Equiv.symm_apply_apply]
    dsimp only [sq]
    have h : SSet.ι₀ ≫ (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = e ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀_fst, SSet.ι₀_snd, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, ι₀_comp_uncurry_edge]
  have hR : SSet.yonedaEquiv.symm eV.edge =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ V)) = SSet.ι₁ ≫ sq
    rw [Equiv.symm_apply_apply]
    dsimp only [sq]
    have h : SSet.ι₁ ≫ (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = e ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁_fst, SSet.ι₁_snd, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, ι₁_comp_uncurry_edge]
  have hT : SSet.yonedaEquiv.symm ψ₀.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ sq := by
    change SSet.yonedaEquiv.symm (ψ.map (evalAtVertex v₀ C)).edge = _
    dsimp only [sq]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, evalAtVertex,
      PointwiseIsomorphisms.evaluation, ← Category.assoc]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
        (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = lift (SSet.const v₀) (𝟙 (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, SSet.const_comp, hv₀]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    rw [← Category.assoc, h1]
    have h2 : SSet.yonedaEquiv.symm ψ.edge ≫ lift (SSet.const v₀) (𝟙 _) =
        lift (SSet.const v₀) (𝟙 (Δ[1] : SSet.{v})) ≫ (K ◁ SSet.yonedaEquiv.symm ψ.edge) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ← uncurry_eq]
  have hB : SSet.yonedaEquiv.symm ψ₁.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ sq := by
    change SSet.yonedaEquiv.symm (ψ.map (evalAtVertex v₁ C)).edge = _
    dsimp only [sq]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, evalAtVertex,
      PointwiseIsomorphisms.evaluation, ← Category.assoc]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
        (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = lift (SSet.const v₁) (𝟙 (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, SSet.const_comp, hv₁]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    rw [← Category.assoc, h1]
    have h2 : SSet.yonedaEquiv.symm ψ.edge ≫ lift (SSet.const v₁) (𝟙 _) =
        lift (SSet.const v₁) (𝟙 (Δ[1] : SSet.{v})) ≫ (K ◁ SSet.yonedaEquiv.symm ψ.edge) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ← uncurry_eq]
  exact homMk_square_comm sq eU ψ₀ ψ₁ eV ⟨hL, hT, hB, hR⟩

/-- Explicit-edge form of `homMk_naturality_of_functorEdge` avoiding `let` unfolding in large
quasicategories (`printedPresheaves`, `lTopSheaves`). -/
private theorem homMk_naturality_of_functorEdge_explicit {K C : SSet.{v}} [C.Quasicategory]
    {U V : K ⟶ C}
    (ψ : Edge (functionSpaceVertexEquiv K C U) (functionSpaceVertexEquiv K C V))
    (e : (Δ[1] : SSet.{v}) ⟶ K) {v₀ v₁ : K _⦋0⦌}
    (hv₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀)
    (hv₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁)
    (eU : Edge (U.app (op ⦋0⦌) v₀) (U.app (op ⦋0⦌) v₁))
    (eV : Edge (V.app (op ⦋0⦌) v₀) (V.app (op ⦋0⦌) v₁))
    (ψ₀ : Edge (U.app (op ⦋0⦌) v₀) (V.app (op ⦋0⦌) v₀))
    (ψ₁ : Edge (U.app (op ⦋0⦌) v₁) (V.app (op ⦋0⦌) v₁))
    (heU : eU.edge = SSet.yonedaEquiv (e ≫ U))
    (heV : eV.edge = SSet.yonedaEquiv (e ≫ V))
    (hψ₀ : ψ₀.edge = (ψ.map (evalAtVertex v₀ C)).edge)
    (hψ₁ : ψ₁.edge = (ψ.map (evalAtVertex v₁ C)).edge) :
    homMk eU ≫ homMk ψ₁ = homMk ψ₀ ≫ homMk eV := by
  let sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C :=
    (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ uncurry (SSet.yonedaEquiv.symm ψ.edge)
  have hL : SSet.yonedaEquiv.symm eU.edge =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq := by
    rw [heU, Equiv.symm_apply_apply]
    change e ≫ U = SSet.ι₀ ≫ sq
    dsimp only [sq]
    have h : SSet.ι₀ ≫ (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = e ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀_fst, SSet.ι₀_snd, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, ι₀_comp_uncurry_edge]
  have hR : SSet.yonedaEquiv.symm eV.edge =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq := by
    rw [heV, Equiv.symm_apply_apply]
    change e ≫ V = SSet.ι₁ ≫ sq
    dsimp only [sq]
    have h : SSet.ι₁ ≫ (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = e ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁_fst, SSet.ι₁_snd, SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, ι₁_comp_uncurry_edge]
  have hT : SSet.yonedaEquiv.symm ψ₀.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ sq := by
    rw [hψ₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, evalAtVertex,
      PointwiseIsomorphisms.evaluation, ← Category.assoc]
    dsimp only [sq]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
        (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = lift (SSet.const v₀) (𝟙 (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, SSet.const_comp, hv₀]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    rw [← Category.assoc, h1]
    have h2 : SSet.yonedaEquiv.symm ψ.edge ≫ lift (SSet.const v₀) (𝟙 _) =
        lift (SSet.const v₀) (𝟙 (Δ[1] : SSet.{v})) ≫ (K ◁ SSet.yonedaEquiv.symm ψ.edge) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ← uncurry_eq]
  have hB : SSet.yonedaEquiv.symm ψ₁.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ sq := by
    rw [hψ₁, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, evalAtVertex,
      PointwiseIsomorphisms.evaluation, ← Category.assoc]
    dsimp only [sq]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
        (e ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) = lift (SSet.const v₁) (𝟙 (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, SSet.const_comp, hv₁]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    rw [← Category.assoc, h1]
    have h2 : SSet.yonedaEquiv.symm ψ.edge ≫ lift (SSet.const v₁) (𝟙 _) =
        lift (SSet.const v₁) (𝟙 (Δ[1] : SSet.{v})) ≫ (K ◁ SSet.yonedaEquiv.symm ψ.edge) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h2, Category.assoc, ← uncurry_eq]
  exact homMk_square_comm sq eU ψ₀ ψ₁ eV ⟨hL, hT, hB, hR⟩

/-- **Invariance of `IsUniversalLTopSheafMorphism` under homotopy-commuting squares with vertical
equivalences.** -/
theorem isUniversalLTopSheafMorphism_of_homotopySquare
    {A B A' B' : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge A B) (e' : Edge A' B') (a : Edge A A') (b : Edge B B')
    (ha : letI : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
      IsIso (homMk a))
    (hb : letI : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
      IsIso (homMk b))
    (hcomm : letI : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
      homMk e ≫ homMk b = homMk a ≫ homMk e')
    (he : IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm e.edge)) :
    IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm e'.edge) := by
  have : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
  have hComp : ∀ {P Q R : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌}
      (u : Edge P Q) (v : Edge Q R) (w : Edge P R),
      homMk u ≫ homMk v = homMk w →
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm u.edge) →
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm v.edge) →
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm w.edge) := by
    intro P Q R u v w hEq hu hv
    obtain ⟨t⟩ := exists_compStruct_of_homMk_comp u v w hEq
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
        SSet.yonedaEquiv.symm u.edge := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]; exact t.d₂
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
        SSet.yonedaEquiv.symm v.edge := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]; exact t.d₀
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
        SSet.yonedaEquiv.symm w.edge := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]; exact t.d₁
    rw [← h1]
    exact isUniversalLTopSheafMorphism_comp (SSet.yonedaEquiv.symm t.simplex)
      (h2.symm ▸ hu) (h0.symm ▸ hv)
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk b)
  change Edge A B' at d
  have hbUniv : IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm b.edge) :=
    isUniversalLTopSheafMorphism_of_isEquivalence
      (isIso_homMk_of_edge_eq b (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm b.edge)))
        (by rw [Edge.mk'_edge, Equiv.apply_symm_apply]) hb)
  have hdUniv : IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm d.edge) :=
    hComp e b d hd.symm he hbUniv
  obtain ⟨ainv, hainv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk a))
  change Edge A' A at ainv
  have hainvIso : IsIso (homMk ainv) := by rw [hainv]; infer_instance
  have hainvUniv : IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm ainv.edge) :=
    isUniversalLTopSheafMorphism_of_isEquivalence
      (isIso_homMk_of_edge_eq ainv (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ainv.edge)))
        (by rw [Edge.mk'_edge, Equiv.apply_symm_apply]) hainvIso)
  have hFac : homMk ainv ≫ homMk d = homMk e' := by
    rw [hainv, hd, hcomm, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  exact hComp ainv d e' hFac hainvUniv hdUniv

/-- **Invariance of `HasEssentiallySmallLTopSheafFibers` under homotopy-commuting squares with
vertical equivalences.** -/
theorem hasEssentiallySmallLTopSheafFibers_of_homotopySquare
    {A B A' B' : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge A B) (e' : Edge A' B') (a : Edge A A') (b : Edge B B')
    (ha : letI : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
      IsIso (homMk a))
    (hb : letI : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
      IsIso (homMk b))
    (hcomm : letI : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
      homMk e ≫ homMk b = homMk a ≫ homMk e')
    (he : HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm e.edge)) :
    HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm e'.edge) := by
  have : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
  intro X hX c y'
  let R := lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hA : IsIso (homMk (a.map R)) := by rw [← SSet.mapHomotopyCategory_map_homMk]; infer_instance
  have hB : IsIso (homMk (b.map R)) := by rw [← SSet.mapHomotopyCategory_map_homMk]; infer_instance
  have hC : homMk (e.map R) ≫ homMk (b.map R) = homMk (a.map R) ≫ homMk (e'.map R) := by
    have h := congrArg (SSet.mapHomotopyCategory R).map hcomm
    simpa only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] using h
  have hSrc : ∀ c' x, HasEssentiallySmallFiberAt (presheaves.kanValueMap (e.map R) c').hom x := by
    intro c' x
    have hEqEdge : ((Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))).map R).edge =
        (e.map R).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, Equiv.apply_symm_apply, Edge.map_edge]
    have hEqSrc : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 1
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = R.app (op ⦋0⦌) A := by
      rw [Equiv.apply_symm_apply]; exact congrArg (R.app (op ⦋0⦌)) e.src_eq
    have hEqTgt : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 0
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = R.app (op ⦋0⦌) B := by
      rw [Equiv.apply_symm_apply]; exact congrArg (R.app (op ⦋0⦌)) e.tgt_eq
    have h1 := (hasEssentiallySmallFiberAt_kanValueMap_of_edge_eq
      ((Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))).map R) (e.map R)
      hEqSrc hEqTgt hEqEdge c' (hEqTgt.symm ▸ x)).1 (he hX c' _)
    simpa only [eqRec_eq_cast, cast_cast, cast_eq] using h1
  have hTgt := hasEssentiallySmallFiberAt_kanValueMap_of_homotopySquare
    (e.map R) (e'.map R) (a.map R) (b.map R) hA hB hC hSrc c
  have hEqEdge' : ((Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge))).map R).edge =
      (e'.map R).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, Equiv.apply_symm_apply, Edge.map_edge]
  have hEqSrc' : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 1
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge))) = R.app (op ⦋0⦌) A' := by
    rw [Equiv.apply_symm_apply]; exact congrArg (R.app (op ⦋0⦌)) e'.src_eq
  have hEqTgt' : R.app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge))) = R.app (op ⦋0⦌) B' := by
    rw [Equiv.apply_symm_apply]; exact congrArg (R.app (op ⦋0⦌)) e'.tgt_eq
  exact (hasEssentiallySmallFiberAt_kanValueMap_of_edge_eq
    ((Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge))).map R) (e'.map R)
    hEqSrc' hEqTgt' hEqEdge' c y').2 (hTgt _)

private theorem hasEssentiallySmallFiberAt_spacesHom_iff_kanValueMap
    {X : SSet.{u + 1}} {A B : (printedPresheaves X) _⦋0⦌}
    (p : Edge A B) (c : X _⦋0⦌)
    {x y : spaces.{u + 1} _⦋0⦌} (e : spaces.{u + 1}.Edge x y)
    (hx : x = (evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1}).app (op ⦋0⦌) A)
    (hy : y = (evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1}).app (op ⦋0⦌) B)
    (he : e.edge = (p.map (evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1})).edge) :
    (∀ z, HasEssentiallySmallFiberAt (spacesHom e).hom z) ↔
      (∀ z, HasEssentiallySmallFiberAt (presheaves.kanValueMap p c).hom z) := by
  have hxK : spaces.vertexEquiv x = presheaves.kanValue A c := by
    rw [hx, eval_presheaf_local, spaces.vertexEquiv_ofKan]
  have hyK : spaces.vertexEquiv y = presheaves.kanValue B c := by
    rw [hy, eval_presheaf_local, spaces.vertexEquiv_ofKan]
  have h1 : spaces.ofKan (spaces.vertexEquiv x) = spaces.ofKan (presheaves.kanValue A c) :=
    congrArg spaces.ofKan hxK
  have h2 : spaces.ofKan (spaces.vertexEquiv y) = spaces.ofKan (presheaves.kanValue B c) :=
    congrArg spaces.ofKan hyK
  have hHomEq : homMk (spacesEdgeOfHom (spacesHom e ≫ eqToHom hyK)) =
      homMk (spacesEdgeOfHom (eqToHom hxK ≫ presheaves.kanValueMap p c)) := by
    rw [homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp]
    have hEqTo : ∀ {P Q : KanCat.{u + 1}} (h : P = Q),
        homMk (spacesEdgeOfHom (eqToHom h)) = eqToHom (congrArg (fun K ↦ SSet.HomotopyCategory.mk (spaces.ofKan K)) h) := by
      intro P Q h; subst h; simp only [eqToHom_refl]; exact homMk_spacesEdgeOfHom_id P
    rw [hEqTo hxK, hEqTo hyK]
    have he1 : (spacesEdgeOfHom (spacesHom e)).edge =
        (spacesEdgeOfHom (presheaves.kanValueMap p c)).edge := by
      rw [presheaves.spacesEdgeOfHom_kanValueMap]
      have hsp : (spacesEdgeOfHom (spacesHom e)).edge = e.edge := by
        obtain ⟨P, rfl⟩ := spaces.vertexEquiv.symm.surjective x
        obtain ⟨Q, rfl⟩ := spaces.vertexEquiv.symm.surjective y
        exact congrArg Edge.edge (spacesEdgeOfHom_spacesHom (X := P) (Y := Q) e)
      rw [hsp, he]
      rfl
    rw [homMk_eq_of_edge_eq_local _ _ h1 h2 he1]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hsq : Nonempty (SSet.Homotopy ((spacesHom e).hom ≫ (eqToHom hyK).hom)
      ((eqToHom hxK).hom ≫ (presheaves.kanValueMap p c).hom)) :=
    (homMk_spacesEdgeOfHom_eq_iff_homotopy
      (spacesHom e ≫ eqToHom hyK) (eqToHom hxK ≫ presheaves.kanValueMap p c)).1 hHomEq
  have haInv : HasSimplicialHomotopyInverse (eqToHom hxK).hom :=
    hasSimplicialHomotopyInverse_of_isIso (eqToHom hxK).hom
  have hbInv : HasSimplicialHomotopyInverse (eqToHom hyK).hom :=
    hasSimplicialHomotopyInverse_of_isIso (eqToHom hyK).hom
  have := (spaces.vertexEquiv x).property
  have := (spaces.vertexEquiv y).property
  have := (presheaves.kanValue A c).property
  have := (presheaves.kanValue B c).property
  constructor
  · intro h z
    have hz := (hasEssentiallySmallFiberAt_iff_of_homotopySquare haInv hbInv hsq
      ((eqToHom hyK.symm).hom.app (op ⦋0⦌) z)).1 (h _)
    have heq : (eqToHom hyK).hom.app (op ⦋0⦌) ((eqToHom hyK.symm).hom.app (op ⦋0⦌) z) = z := by
      change ((eqToHom hyK.symm).hom ≫ (eqToHom hyK).hom).app (op ⦋0⦌) z = z
      have : (eqToHom hyK.symm).hom ≫ (eqToHom hyK).hom = 𝟙 _ := by
        change (eqToHom hyK.symm ≫ eqToHom hyK).hom = _; rw [eqToHom_trans, eqToHom_refl]; rfl
      rw [this]; rfl
    rwa [heq] at hz
  · intro h z
    exact (hasEssentiallySmallFiberAt_iff_of_homotopySquare haInv hbInv hsq z).2 (h _)

private theorem degreeVertex_eq_simplexOpVertex (n : ℕ) :
    CechTruncation.degreeVertex.{v} n = simplexOpVertex.{v} n := by
  dsimp only [CechTruncation.degreeVertex]
  have hinv := nerveOpIso_inv_simplexOpVertex.{v} n
  have h1 := ConcreteCategory.congr_hom
    (Iso.inv_hom_id_app (nerveOpIso (AsSmall.{v} SimplexCategory)) (op ⦋0⦌)) (simplexOpVertex.{v} n)
  change (nerveOpIso (AsSmall.{v} SimplexCategory)).hom.app (op ⦋0⦌)
    ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋0⦌) (simplexOpVertex.{v} n)) =
    simplexOpVertex.{v} n at h1
  rw [← h1, hinv]
  rfl

private theorem colimitConeApex_eq_augEmpty {C : SSet.{v}}
    (q : simplicialRightCone (simplexCategoryNerve.{v}).op ⟶ C) :
    colimitConeApex q =
      ((augmentedSimplicialObjectConeEquiv C).symm q).app (op ⦋0⦌) augmentedEmptyVertex.{v} := by
  let q_aug := (augmentedSimplicialObjectConeEquiv C).symm q
  have hq : simplicialObjectAugmentationIso.hom ≫ q_aug = q :=
    Equiv.apply_symm_apply (augmentedSimplicialObjectConeEquiv C) q
  change SSet.yonedaEquiv (simplicialJoinInr (simplexCategoryNerve.{v}).op Δ[0] ≫ q) =
    q_aug.app (op ⦋0⦌) augmentedEmptyVertex.{v}
  rw [← hq, ← Category.assoc, simplicialObjectAugmentationIso_inr]
  dsimp only [simplicialObjectAugmentationPoint]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

/-- Polymorphic naturality of `forgetMap` with `evalAtVertex (simplexOpVertex 0)` on homotopy
categories, avoiding `whnf` on concrete large quasicategories. -/
private theorem mapHomotopyCategory_evalZero_eq_forgetMap {C : SSet.{v}} [C.Quasicategory]
    [(augmentedSimplicialObjectCategory C).Quasicategory]
    [(simplicialObjectCategory C).Quasicategory]
    {U V : AugmentedSimplicialObjectIn C}
    (ψ : Edge (X := augmentedSimplicialObjectCategory C)
      (functionSpaceVertexEquiv _ C U) (functionSpaceVertexEquiv _ C V)) :
    (SSet.mapHomotopyCategory (evalAtVertex (augmentedSimplexVertex 0) C)).map (homMk ψ) =
      eqToHom (by
        change SSet.HomotopyCategory.mk ((evalAtVertex (augmentedSimplexVertex 0) C).app (op ⦋0⦌) _) =
          SSet.HomotopyCategory.mk ((evalAtVertex (simplexOpVertex 0) C).app (op ⦋0⦌)
            ((forgetMap C).app (op ⦋0⦌) _))
        exact congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ C ↦
          SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U)))
          (forgetMap_comp_evalZero C).symm) ≫
      (SSet.mapHomotopyCategory (evalAtVertex (simplexOpVertex 0) C)).map
        ((SSet.mapHomotopyCategory (forgetMap C)).map (homMk ψ)) ≫
      eqToHom (by
        change SSet.HomotopyCategory.mk ((evalAtVertex (simplexOpVertex 0) C).app (op ⦋0⦌)
            ((forgetMap C).app (op ⦋0⦌) _)) =
          SSet.HomotopyCategory.mk ((evalAtVertex (augmentedSimplexVertex 0) C).app (op ⦋0⦌) _)
        exact congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ C ↦
          SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)))
          (forgetMap_comp_evalZero C)) := by
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk]
  exact homMk_eq_of_edge_eq_local
    (ψ.map (evalAtVertex (augmentedSimplexVertex 0) C))
    ((ψ.map (forgetMap C)).map (evalAtVertex (simplexOpVertex 0) C))
    (congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ C ↦
      f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U)) (forgetMap_comp_evalZero C).symm)
    (congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ C ↦
      f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) (forgetMap_comp_evalZero C).symm)
    (congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ C ↦ f.app (op ⦋1⦌) ψ.edge)
      (forgetMap_comp_evalZero C).symm)

/-- Polymorphic naturality of `forgetMap` with `(ihom _).map L` on homotopy categories, avoiding
`whnf` on concrete large quasicategories. -/
private theorem mapHomotopyCategory_forgetMap_ihom_map {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    [(augmentedSimplicialObjectCategory C).Quasicategory]
    [(simplicialObjectCategory C).Quasicategory]
    [(augmentedSimplicialObjectCategory D).Quasicategory]
    [(simplicialObjectCategory D).Quasicategory]
    (L : C ⟶ D)
    {U V : AugmentedSimplicialObjectIn C}
    (ψ : Edge (X := augmentedSimplicialObjectCategory C)
      (functionSpaceVertexEquiv _ C U) (functionSpaceVertexEquiv _ C V)) :
    (SSet.mapHomotopyCategory (forgetMap D)).map
      ((SSet.mapHomotopyCategory ((ihom augmentedSimplicialObjectIndex.{v}).map L)).map (homMk ψ)) =
      eqToHom (by
        have hnat : forgetMap C ≫ (ihom (simplexCategoryNerve.{v}).op).map L =
            (ihom augmentedSimplicialObjectIndex.{v}).map L ≫ forgetMap D := by
          apply uncurry_injective
          dsimp only [forgetMap]
          calc uncurry ((pre simplicialObjectAugmentationInclusion).app C ≫
                  (ihom (simplexCategoryNerve.{v}).op).map L)
              = uncurry ((pre simplicialObjectAugmentationInclusion).app C) ≫ L := by
                  rw [uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc, ← uncurry_eq]
            _ = (simplicialObjectAugmentationInclusion ▷ _) ≫
                  (ihom.ev augmentedSimplicialObjectIndex.{v}).app C ≫ L := by
                  rw [MonoidalClosed.uncurry_pre, Category.assoc]
            _ = (simplicialObjectAugmentationInclusion ▷ _) ≫
                  (augmentedSimplicialObjectIndex.{v} ◁ (ihom _).map L) ≫
                  (ihom.ev augmentedSimplicialObjectIndex.{v}).app D := by
                  rw [← uncurry_ihom_map_eq, uncurry_eq]
            _ = ((simplexCategoryNerve.{v}).op ◁ (ihom _).map L) ≫
                  (simplicialObjectAugmentationInclusion ▷ _) ≫
                  (ihom.ev augmentedSimplicialObjectIndex.{v}).app D := by
                  rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
            _ = uncurry ((ihom augmentedSimplicialObjectIndex.{v}).map L ≫
                  (pre simplicialObjectAugmentationInclusion).app D) := by
                  rw [uncurry_natural_left, MonoidalClosed.uncurry_pre]
        exact congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ simplicialObjectCategory D ↦
          SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U))) hnat.symm) ≫
      (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{v}).op).map L)).map
        ((SSet.mapHomotopyCategory (forgetMap C)).map (homMk ψ)) ≫
      eqToHom (by
        have hnat : forgetMap C ≫ (ihom (simplexCategoryNerve.{v}).op).map L =
            (ihom augmentedSimplicialObjectIndex.{v}).map L ≫ forgetMap D := by
          apply uncurry_injective
          dsimp only [forgetMap]
          calc uncurry ((pre simplicialObjectAugmentationInclusion).app C ≫
                  (ihom (simplexCategoryNerve.{v}).op).map L)
              = uncurry ((pre simplicialObjectAugmentationInclusion).app C) ≫ L := by
                  rw [uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc, ← uncurry_eq]
            _ = (simplicialObjectAugmentationInclusion ▷ _) ≫
                  (ihom.ev augmentedSimplicialObjectIndex.{v}).app C ≫ L := by
                  rw [MonoidalClosed.uncurry_pre, Category.assoc]
            _ = (simplicialObjectAugmentationInclusion ▷ _) ≫
                  (augmentedSimplicialObjectIndex.{v} ◁ (ihom _).map L) ≫
                  (ihom.ev augmentedSimplicialObjectIndex.{v}).app D := by
                  rw [← uncurry_ihom_map_eq, uncurry_eq]
            _ = ((simplexCategoryNerve.{v}).op ◁ (ihom _).map L) ≫
                  (simplicialObjectAugmentationInclusion ▷ _) ≫
                  (ihom.ev augmentedSimplicialObjectIndex.{v}).app D := by
                  rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
            _ = uncurry ((ihom augmentedSimplicialObjectIndex.{v}).map L ≫
                  (pre simplicialObjectAugmentationInclusion).app D) := by
                  rw [uncurry_natural_left, MonoidalClosed.uncurry_pre]
        exact congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ simplicialObjectCategory D ↦
          SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V))) hnat) := by
  have hnat : forgetMap C ≫ (ihom (simplexCategoryNerve.{v}).op).map L =
      (ihom augmentedSimplicialObjectIndex.{v}).map L ≫ forgetMap D := by
    apply uncurry_injective
    dsimp only [forgetMap]
    calc uncurry ((pre simplicialObjectAugmentationInclusion).app C ≫
            (ihom (simplexCategoryNerve.{v}).op).map L)
        = uncurry ((pre simplicialObjectAugmentationInclusion).app C) ≫ L := by
            rw [uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc, ← uncurry_eq]
      _ = (simplicialObjectAugmentationInclusion ▷ _) ≫
            (ihom.ev augmentedSimplicialObjectIndex.{v}).app C ≫ L := by
            rw [MonoidalClosed.uncurry_pre, Category.assoc]
      _ = (simplicialObjectAugmentationInclusion ▷ _) ≫
            (augmentedSimplicialObjectIndex.{v} ◁ (ihom _).map L) ≫
            (ihom.ev augmentedSimplicialObjectIndex.{v}).app D := by
            rw [← uncurry_ihom_map_eq, uncurry_eq]
      _ = ((simplexCategoryNerve.{v}).op ◁ (ihom _).map L) ≫
            (simplicialObjectAugmentationInclusion ▷ _) ≫
            (ihom.ev augmentedSimplicialObjectIndex.{v}).app D := by
            rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
      _ = uncurry ((ihom augmentedSimplicialObjectIndex.{v}).map L ≫
            (pre simplicialObjectAugmentationInclusion).app D) := by
            rw [uncurry_natural_left, MonoidalClosed.uncurry_pre]
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
  exact homMk_eq_of_edge_eq_local
    ((ψ.map ((ihom augmentedSimplicialObjectIndex.{v}).map L)).map (forgetMap D))
    ((ψ.map (forgetMap C)).map ((ihom (simplexCategoryNerve.{v}).op).map L))
    (congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ simplicialObjectCategory D ↦
      f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U)) hnat.symm)
    (congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ simplicialObjectCategory D ↦
      f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) hnat.symm)
    (congrArg (fun f : augmentedSimplicialObjectCategory C ⟶ simplicialObjectCategory D ↦
      f.app (op ⦋1⦌) ψ.edge) hnat.symm)

private theorem category_eq_eqToHom_of_sandwich {𝒞 : Type*} [Category 𝒞]
    {x y a b : 𝒞} {f : x ⟶ y} {g : a ⟶ b}
    (hxy : x = y) (hf : f = eqToHom hxy) (ha : a = x) (hb : y = b)
    (hg : g = eqToHom ha ≫ f ≫ eqToHom hb) :
    g = eqToHom (ha.trans (hxy.trans hb)) := by
  subst hxy; subst ha; subst hb; subst hf; subst hg
  simp

private theorem category_eq_eqToHom_of_functor_sandwich {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (F : 𝒞 ⥤ 𝒟) {x y : 𝒞} {a b : 𝒟} {f : x ⟶ y} {g : a ⟶ b}
    (hxy : x = y) (hf : f = eqToHom hxy) (ha : a = F.obj x) (hb : F.obj y = b)
    (hg : g = eqToHom ha ≫ F.map f ≫ eqToHom hb) :
    g = eqToHom (ha.trans ((congrArg F.obj hxy).trans hb)) := by
  subst hxy; subst ha; subst hb; subst hf; subst hg
  simp

private theorem category_functor_eqToHom_of_comm {𝒞 𝒟 ℰ ℱ : Type*}
    [Category 𝒞] [Category 𝒟] [Category ℰ] [Category ℱ]
    (G : 𝒞 ⥤ 𝒟) (F : 𝒟 ⥤ ℰ) (K : 𝒞 ⥤ ℱ) (H : ℱ ⥤ ℰ)
    {x y : 𝒞} {a b : 𝒟} {f : x ⟶ y} {g : a ⟶ b}
    (ha : a = G.obj x) (hb : G.obj y = b)
    (hg : g = eqToHom ha ≫ G.map f ≫ eqToHom hb)
    (h1 : F.obj (G.obj x) = H.obj (K.obj x)) (h2 : H.obj (K.obj y) = F.obj (G.obj y))
    (hFG : F.map (G.map f) = eqToHom h1 ≫ H.map (K.map f) ≫ eqToHom h2)
    (hKxy : K.obj x = K.obj y) (hKf : K.map f = eqToHom hKxy) :
    F.map g = eqToHom ((congrArg F.obj ha).trans (h1.trans ((congrArg H.obj hKxy).trans
      (h2.trans (congrArg F.obj hb))))) := by
  subst ha; subst hb; subst hg
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hFG, hKf]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    eqToHom_map, eqToHom_trans]

private theorem category_eqToHom_square {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (F : 𝒞 ⥤ 𝒟) {x y : 𝒞} {a b c d : 𝒟}
    {f : x ⟶ y} {g : a ⟶ d}
    (hxy : x = y) (hf : f = eqToHom hxy)
    (hgd : a = d) (hg : g = eqToHom hgd)
    (h1 : a = F.obj x) (h2 : F.obj y = b) (h3 : b = c) (h4 : c = d) :
    eqToHom h1 ≫ F.map f ≫ eqToHom h2 ≫ (eqToIso h3).hom ≫ eqToHom h4 = g := by
  subst hxy; subst h1; subst h2; subst h3; subst h4; subst hf; subst hg
  simp

private theorem category_comp_eq_of_eqToHom {𝒞 : Type*} [Category 𝒞]
    {a a' a'' b b' c c' : 𝒞}
    (ha : a' = a) (ha'' : a'' = a) (hb : b' = b) (hc : c' = c)
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {k' : a' ⟶ a''} {h' : a'' ⟶ c'}
    (hNat : f' ≫ g' = k' ≫ h')
    (hk' : k' = eqToHom (ha.trans ha''.symm))
    (hf' : f' = eqToHom ha ≫ f ≫ eqToHom hb.symm)
    (hg' : g' = eqToHom hb ≫ g ≫ eqToHom hc.symm)
    (hh' : h' = eqToHom ha'' ≫ h ≫ eqToHom hc.symm) :
    f ≫ g = h := by
  subst ha; subst ha''; subst hb; subst hc
  rw [hf', hg', hk', hh'] at hNat
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hNat

private noncomputable def augLeg0 : (Δ[1] : SSet.{v}) ⟶ augmentedSimplicialObjectIndex.{v} :=
  SSet.yonedaEquiv.symm (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge

private theorem augLeg0_src :
    augLeg0.{v}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = augmentedSimplexVertex 0 := by
  dsimp only [augLeg0]
  have h1 := (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).δ_one_yonedaEquiv_symm
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h2
  refine h2.trans ?_
  rw [simplicialObjectAugmentationIso_inl, simplicialObjectAugmentationInclusion_eq]
  change (nerveMap _).app (op ⦋0⦌)
    ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋0⦌) (simplexOpVertex 0)) = _
  rw [nerveOpIso_inv_simplexOpVertex]; rfl

private theorem augLeg0_tgt :
    augLeg0.{v}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = augmentedEmptyVertex.{v} := by
  dsimp only [augLeg0]
  have h1 := (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).δ_zero_yonedaEquiv_symm
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h2
  refine h2.trans ?_
  rw [simplicialObjectAugmentationIso_inr]
  dsimp only [simplicialObjectAugmentationPoint]
  rw [SSet.yonedaEquiv_const]; rfl

private theorem augmentedSimplexVertex_zero_app {C : SSet.{v}} (D : AugmentedSimplicialObjectIn C) :
    D.app (op ⦋0⦌) (augmentedSimplexVertex 0) = D.forget.app (op ⦋0⦌) (simplexOpVertex 0) := by
  rw [AugmentedSimplicialObjectIn.forget_eq]
  change D.app (op ⦋0⦌) (augmentedSimplexVertex 0) =
    D.app (op ⦋0⦌) (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) (simplexOpVertex 0))
  congr 1
  rw [simplicialObjectAugmentationInclusion_eq]
  change augmentedSimplexVertex 0 = (nerveMap _).app (op ⦋0⦌)
    ((nerveOpIso (AsSmall.{v} SimplexCategory)).inv.app (op ⦋0⦌) (simplexOpVertex 0))
  rw [nerveOpIso_inv_simplexOpVertex]; rfl

private theorem augLeg0_comp_eq {C : SSet.{v}} (D : AugmentedSimplicialObjectIn C) :
    SSet.yonedaEquiv (augLeg0 ≫ D) =
      (joinConeLeg (augmentedSimplicialObjectConeEquiv C D) (simplexOpVertex 0)).edge := by
  dsimp only [augLeg0]
  rw [yonedaEquiv_symm_joinConeLeg_edge, joinConeLeg_edge, Category.assoc]
  rfl

/-- Polymorphic degree-0 naturality triangle for any comparison `ψ : U ⟶ V` of augmented
simplicial objects whose underlying simplicial map `forgetMap C (ψ)` is the identity `eqToHom`. -/
private theorem homMk_leg_comp_apex_of_forget_id {C : SSet.{v}} [C.Quasicategory]
    [(augmentedSimplicialObjectCategory C).Quasicategory]
    [(simplicialObjectCategory C).Quasicategory]
    (U V : AugmentedSimplicialObjectIn C) (hForget : U.forget = V.forget)
    (ψ : Edge (X := augmentedSimplicialObjectCategory C)
      (functionSpaceVertexEquiv _ C U) (functionSpaceVertexEquiv _ C V))
    (hψ_forget :
      (SSet.mapHomotopyCategory (forgetMap C)).map (homMk ψ) =
        eqToHom (by
          change SSet.HomotopyCategory.mk ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U)) =
            SSet.HomotopyCategory.mk ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V))
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
            ← AugmentedSimplicialObjectIn.forget_eq U, ← AugmentedSimplicialObjectIn.forget_eq V,
            hForget]))
    {v0 : C _⦋0⦌} (hv0U : U.forget.app (op ⦋0⦌) (simplexOpVertex 0) = v0)
    {uApex vApex : C _⦋0⦌}
    (huApex : U.app (op ⦋0⦌) augmentedEmptyVertex.{v} = uApex)
    (hvApex : V.app (op ⦋0⦌) augmentedEmptyVertex.{v} = vApex)
    (legU : Edge v0 uApex) (legV : Edge v0 vApex) (ψApex : Edge uApex vApex)
    (hlegU : legU.edge = (joinConeLeg (augmentedSimplicialObjectConeEquiv C U) (simplexOpVertex 0)).edge)
    (hlegV : legV.edge = (joinConeLeg (augmentedSimplicialObjectConeEquiv C V) (simplexOpVertex 0)).edge)
    (hψApex : ψApex.edge = (ψ.map (evalAtVertex augmentedEmptyVertex.{v} C)).edge) :
    homMk legU ≫ homMk ψApex = homMk legV := by
  have hU0 : U.app (op ⦋0⦌) (augmentedSimplexVertex 0) = v0 :=
    (augmentedSimplexVertex_zero_app U).trans hv0U
  have hV0 : V.app (op ⦋0⦌) (augmentedSimplexVertex 0) = v0 := by
    rw [augmentedSimplexVertex_zero_app V, ← hForget]; exact hv0U
  let legU' : Edge (U.app (op ⦋0⦌) (augmentedSimplexVertex 0)) (U.app (op ⦋0⦌) augmentedEmptyVertex.{v}) :=
    legU.ofEq hU0.symm huApex.symm
  let legV' : Edge (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)) (V.app (op ⦋0⦌) augmentedEmptyVertex.{v}) :=
    legV.ofEq hV0.symm hvApex.symm
  let ψ₀' : Edge (U.app (op ⦋0⦌) (augmentedSimplexVertex 0)) (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)) :=
    (ψ.map (evalAtVertex (augmentedSimplexVertex 0) C)).ofEq
      (evalAtVertex_app_functionSpaceVertexEquiv U _) (evalAtVertex_app_functionSpaceVertexEquiv V _)
  let ψ₁' : Edge (U.app (op ⦋0⦌) augmentedEmptyVertex.{v}) (V.app (op ⦋0⦌) augmentedEmptyVertex.{v}) :=
    ψApex.ofEq huApex.symm hvApex.symm
  have hNat : homMk legU' ≫ homMk ψ₁' = homMk ψ₀' ≫ homMk legV' :=
    homMk_naturality_of_functorEdge_explicit ψ augLeg0 augLeg0_src augLeg0_tgt legU' legV' ψ₀' ψ₁'
      (hlegU.trans (augLeg0_comp_eq U).symm)
      (hlegV.trans (augLeg0_comp_eq V).symm)
      rfl hψApex
  have hψ0_id : homMk ψ₀' = eqToHom ((congrArg SSet.HomotopyCategory.mk hU0).trans
      (congrArg SSet.HomotopyCategory.mk hV0).symm) := by
    have hψ0_raw := category_eq_eqToHom_of_functor_sandwich
      (SSet.mapHomotopyCategory (evalAtVertex (simplexOpVertex 0) C))
      _ hψ_forget _ _ (mapHomotopyCategory_evalZero_eq_forgetMap ψ)
    have h1 := homMk_eq_of_edge_eq_local ψ₀'
      (ψ.map (evalAtVertex (augmentedSimplexVertex 0) C))
      (evalAtVertex_app_functionSpaceVertexEquiv U _).symm
      (evalAtVertex_app_functionSpaceVertexEquiv V _).symm rfl
    rw [← SSet.mapHomotopyCategory_map_homMk] at h1
    exact category_eq_eqToHom_of_sandwich _ hψ0_raw _ _ h1
  exact category_comp_eq_of_eqToHom
    (congrArg SSet.HomotopyCategory.mk hU0) (congrArg SSet.HomotopyCategory.mk hV0)
    (congrArg SSet.HomotopyCategory.mk huApex) (congrArg SSet.HomotopyCategory.mk hvApex)
    hNat hψ0_id
    (homMk_eq_of_edge_eq_local legU' legU hU0 huApex rfl)
    (homMk_eq_of_edge_eq_local ψ₁' ψApex huApex hvApex rfl)
    (homMk_eq_of_edge_eq_local legV' legV hV0 hvApex rfl)

/-- Polymorphic adjunction-counit square for sheafification: given `L ⊣ ι`, a triangle
`legQ ≫ ψApex = ι(legW_S)` in `P`, and `IsIso (L(ψApex))` + `IsIso adj.counit`, produces a
homotopy-commuting square `legQ.map (L ≫ ι) ≫ bEdge = aEdge ≫ legW` in `P` with vertical
equivalences `aEdge`, `bEdge`. -/
private theorem exists_homotopySquare_sheafification_leg {P S : SSet.{v}}
    [P.Quasicategory] [S.Quasicategory]
    {L : P ⟶ S} {ι : S ⟶ P}
    (adj : SSet.mapHomotopyCategory L ⊣ SSet.mapHomotopyCategory ι) [IsIso adj.counit]
    {y0 yApex : S _⦋0⦌} {qApex : P _⦋0⦌}
    (legQ : Edge (ι.app (op ⦋0⦌) y0) qApex)
    (ψApex : Edge qApex (ι.app (op ⦋0⦌) yApex))
    (legWS : Edge y0 yApex)
    (hTri : homMk legQ ≫ homMk ψApex = homMk (legWS.map ι))
    (hIsoLψ : IsIso ((SSet.mapHomotopyCategory L).map (homMk ψApex))) :
    ∃ (aEdge : Edge ((L ≫ ι).app (op ⦋0⦌) (ι.app (op ⦋0⦌) y0)) (ι.app (op ⦋0⦌) y0))
      (bEdge : Edge ((L ≫ ι).app (op ⦋0⦌) qApex) (ι.app (op ⦋0⦌) yApex)),
      IsIso (homMk aEdge) ∧ IsIso (homMk bEdge) ∧
      homMk (legQ.map (L ≫ ι)) ≫ homMk bEdge = homMk aEdge ≫ homMk (legWS.map ι) := by
  let φ_hom : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) qApex) ⟶ SSet.HomotopyCategory.mk yApex :=
    (SSet.mapHomotopyCategory L).map (homMk ψApex) ≫ adj.counit.app (SSet.HomotopyCategory.mk yApex)
  have hφ_iso : IsIso φ_hom := inferInstance
  have hTriL : (SSet.mapHomotopyCategory L).map (homMk legQ) ≫ φ_hom =
      adj.counit.app (SSet.HomotopyCategory.mk y0) ≫ homMk legWS := by
    dsimp only [φ_hom]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hTri, ← SSet.mapHomotopyCategory_map_homMk]
    exact adj.counit.naturality (homMk legWS)
  obtain ⟨aEdge, haEdge⟩ := exists_edge_of_homotopyCategory_hom
    ((SSet.mapHomotopyCategory ι).map (adj.counit.app (SSet.HomotopyCategory.mk y0)))
  obtain ⟨bEdge, hbEdge⟩ := exists_edge_of_homotopyCategory_hom
    ((SSet.mapHomotopyCategory ι).map φ_hom)
  have hIsoA : IsIso (homMk aEdge) := by rw [haEdge]; infer_instance
  have hIsoB : IsIso (homMk bEdge) := by rw [hbEdge]; infer_instance
  refine ⟨aEdge, bEdge, hIsoA, hIsoB, ?_⟩
  rw [haEdge, hbEdge]
  have hcomp := congrArg (SSet.mapHomotopyCategory ι).map hTriL
  rw [CategoryTheory.Functor.map_comp (SSet.mapHomotopyCategory ι)
        ((SSet.mapHomotopyCategory L).map (homMk legQ)) φ_hom,
      CategoryTheory.Functor.map_comp (SSet.mapHomotopyCategory ι)
        (adj.counit.app (SSet.HomotopyCategory.mk y0)) (homMk legWS)] at hcomp
  have hEqLι : (SSet.mapHomotopyCategory ι).map ((SSet.mapHomotopyCategory L).map (homMk legQ)) =
      homMk (legQ.map (L ≫ ι)) := by
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    rfl
  rw [hEqLι, SSet.mapHomotopyCategory_map_homMk] at hcomp
  exact hcomp

/-- Polymorphic helper for `hasEssentiallySmallLTopSheafFibers_realization_degreeZero`: given a
reflective localization `L ⊣ ι` (`ι` fully faithful), a resolution `q_aug` in `P`, a resolution
`W_S` in `S` with the same underlying simplicial object `q_aug.forget = (W_S ≫ ι).forget`, and a
lifted comparison `ψ : q_aug ⟶ W_S ≫ ι` whose `forgetMap` image is the identity, `L(ψ_{-1})` is an
isomorphism in `h(S)`. -/
private theorem isIso_sheafified_realizationComparison_apex
    {P S : SSet.{v}} [P.Quasicategory] [S.Quasicategory]
    [(augmentedSimplicialObjectCategory P).Quasicategory]
    [(simplicialObjectCategory P).Quasicategory]
    [(augmentedSimplicialObjectCategory S).Quasicategory]
    [(simplicialObjectCategory S).Quasicategory]
    {L : P ⟶ S} {ι : S ⟶ P}
    (hL : IsQuasicategoryLeftAdjoint L ι)
    (hFFι : SimplicialMap.IsFullyFaithful ι)
    (q_aug : AugmentedSimplicialObjectIn P)
    (W_S : AugmentedSimplicialObjectIn S)
    (hq_res : IsResolution q_aug) (hW_res : IsResolution W_S)
    (hForgetEqDiag : q_aug.forget = AugmentedSimplicialObjectIn.forget (W_S ≫ ι))
    (ψ : Edge (X := augmentedSimplicialObjectCategory P)
      (functionSpaceVertexEquiv _ P q_aug)
      (functionSpaceVertexEquiv _ P (W_S ≫ ι)))
    (hψ_forget :
      (SSet.mapHomotopyCategory (forgetMap P)).map (homMk ψ) =
        eqToHom (by
          change SSet.HomotopyCategory.mk ((forgetMap P).app (op ⦋0⦌) (functionSpaceVertexEquiv _ P q_aug)) =
            SSet.HomotopyCategory.mk ((forgetMap P).app (op ⦋0⦌) (functionSpaceVertexEquiv _ P (W_S ≫ ι)))
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
            ← AugmentedSimplicialObjectIn.forget_eq q_aug,
            ← AugmentedSimplicialObjectIn.forget_eq (W_S ≫ ι),
            hForgetEqDiag])) :
    IsIso ((SSet.mapHomotopyCategory L).map
      (homMk (ψ.map (evalAtVertex augmentedEmptyVertex.{v} P)))) := by
  let W : AugmentedSimplicialObjectIn P := W_S ≫ ι
  have hιL_hom : AreHomotopic (ι ≫ L) (𝟙 S) :=
    hL.isFullyFaithful_right_iff_areHomotopic_id.1 hFFι
  have hιL_eq : SSet.categoricalEquivalences (ι ≫ L) :=
    categoricalEquivalences_of_areHomotopic hιL_hom.symm
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 S)).categoricalEquivalences
  have hqL_res : IsResolution (q_aug ≫ L) := by
    dsimp only [IsResolution]
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ q_aug ≫ L)
    rw [← Category.assoc]
    exact hL.isColimitDiagram_comp _ hq_res
  have hWL_res : IsResolution (W_S ≫ ι ≫ L) := by
    dsimp only [IsResolution]
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ W_S ≫ ι ≫ L)
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hιL_eq _).2 hW_res
  let ψL : Edge (functionSpaceVertexEquiv _ S (q_aug ≫ L))
      (functionSpaceVertexEquiv _ S (W_S ≫ ι ≫ L)) :=
    (ψ.map ((ihom augmentedSimplicialObjectIndex.{v}).map L)).ofEq
      (ihom_map_functionSpaceVertexEquiv L q_aug)
      (by rw [ihom_map_functionSpaceVertexEquiv]; rfl)
  have hLψ_apex_iso : IsIso (homMk (ψL.map (evalAtVertex augmentedEmptyVertex.{v} S))) := by
    have hF_L : AugmentedSimplicialObjectIn.forget (q_aug ≫ L) =
        AugmentedSimplicialObjectIn.forget (W_S ≫ ι ≫ L) := by
      dsimp only [AugmentedSimplicialObjectIn.forget]
      rw [← Category.assoc, ← Category.assoc]
      have : simplicialObjectAugmentationInclusion ≫ q_aug =
          simplicialObjectAugmentationInclusion ≫ W := hForgetEqDiag
      rw [this]; rfl
    have hFFid : SimplicialMap.IsFullyFaithful (𝟙 S) := by
      rw [SimplicialMap.IsFullyFaithful, CategoryTheory.Functor.map_id]
      intro x y
      change IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 _))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    have hFψL : (SSet.mapHomotopyCategory (forgetMap S)).map
        (homMk ψL) = eqToHom (by
          change SSet.HomotopyCategory.mk ((forgetMap S).app (op ⦋0⦌) (functionSpaceVertexEquiv _ S (q_aug ≫ L))) =
            SSet.HomotopyCategory.mk ((forgetMap S).app (op ⦋0⦌) (functionSpaceVertexEquiv _ S (W_S ≫ ι ≫ L)))
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
            ← AugmentedSimplicialObjectIn.forget_eq (q_aug ≫ L),
            ← AugmentedSimplicialObjectIn.forget_eq (W_S ≫ ι ≫ L), hF_L]) := by
      have hSrcL : ((ihom augmentedSimplicialObjectIndex.{v}).map L).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ P q_aug) = functionSpaceVertexEquiv _ S (q_aug ≫ L) :=
        ihom_map_functionSpaceVertexEquiv L q_aug
      have hTgtL : ((ihom augmentedSimplicialObjectIndex.{v}).map L).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ P W) = functionSpaceVertexEquiv _ S (W_S ≫ ι ≫ L) := by
        rw [ihom_map_functionSpaceVertexEquiv]; rfl
      have hψL_eq : homMk ψL = eqToHom (congrArg SSet.HomotopyCategory.mk hSrcL).symm ≫
          (SSet.mapHomotopyCategory ((ihom augmentedSimplicialObjectIndex.{v}).map L)).map (homMk ψ) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hTgtL) := by
        rw [SSet.mapHomotopyCategory_map_homMk]
        exact homMk_eq_of_edge_eq_local ψL (ψ.map ((ihom augmentedSimplicialObjectIndex.{v}).map L))
          hSrcL.symm hTgtL.symm rfl
      exact category_functor_eqToHom_of_comm
        (SSet.mapHomotopyCategory ((ihom augmentedSimplicialObjectIndex.{v}).map L))
        (SSet.mapHomotopyCategory (forgetMap S))
        (SSet.mapHomotopyCategory (forgetMap P))
        (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{v}).op).map L))
        _ _ hψL_eq _ _ (mapHomotopyCategory_forgetMap_ihom_map L ψ) _ hψ_forget
    refine isIso_realizationComparison_of_isFullyFaithful hFFid (q_aug ≫ L) (W_S ≫ ι ≫ L)
      hqL_res hWL_res ψL (q_aug ≫ L) (q_aug ≫ L) hqL_res hqL_res
      (by rw [Category.comp_id]) (Edge.id _)
      (eqToIso (by rw [Category.comp_id, hF_L])) ?_
      (by rw [Edge.map_id, HomotopyCategory.homMk_id]; infer_instance)
    have hR : (SSet.mapHomotopyCategory (forgetMap S)).map
        (homMk (Edge.id (functionSpaceVertexEquiv _ S (q_aug ≫ L)))) = eqToHom rfl := by
      rw [HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id, eqToHom_refl]
    exact category_eqToHom_square (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{v}).op).map (𝟙 S)))
      _ hFψL rfl hR _ _ _ _
  rw [SSet.mapHomotopyCategory_map_homMk]
  have hEvEq : ((ψ.map (evalAtVertex augmentedEmptyVertex.{v} P)).map L).edge =
      (ψL.map (evalAtVertex augmentedEmptyVertex.{v} S)).edge := by
    change (evalAtVertex augmentedEmptyVertex.{v} P ≫ L).app (op ⦋1⦌) ψ.edge =
      ((ihom augmentedSimplicialObjectIndex.{v}).map L ≫
        evalAtVertex augmentedEmptyVertex.{v} S).app (op ⦋1⦌) ψ.edge
    exact congrArg (fun f : (augmentedSimplicialObjectCategory P) ⟶ _ ↦
      f.app (op ⦋1⦌) ψ.edge) (ihom_map_comp_evalAtVertex L augmentedEmptyVertex.{v}).symm
  exact isIso_homMk_of_edge_eq
    (ψL.map (evalAtVertex augmentedEmptyVertex.{v} S)) _
    hEvEq.symm hLψ_apex_iso

/-- **Unconditional small fibers of geometric realizations in `lTopSheaves.{u}`
(HTT Lemmas 6.3.5.27 and 6.3.5.28(3)).**
Given an augmented simplicial object `U_aug` of `lTopSheaves.{u}` whose restriction to every
`largeSheaves X` is a geometric realization, if every connected component of `U_n|_X(c)` is
essentially `u`-small and every simplicial structure map `U_n ⟶ U_m` has essentially `u`-small
fibers, then the degree-`0` augmentation leg `U_0 ⟶ U_{-1}` has essentially `u`-small fibers. -/
theorem hasEssentiallySmallLTopSheafFibers_realization_degreeZero
    (U_aug : AugmentedSimplicialObjectIn (lTopSheaves.{u} : SSet.{u + 2}))
    (hColim : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      IsColimitDiagram ((augmentedSimplicialObjectConeEquiv _ U_aug) ≫ lTopSheafRestriction.{u} hX))
    (ha : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (c : X _⦋0⦌) (n : ℕ) (k),
      IsEssentiallySmallSpace.{u}
        (kanComponent (presheaves.kanValue
          ((lTopSheafRestriction.{u} hX ≫ (largeSheaves.{u} X).ι).app (op ⦋0⦌)
            (U_aug.forget.app (op ⦋0⦌) (simplexOpVertex n))) c) k).obj)
    (hb : ∀ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌),
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget)) :
    HasEssentiallySmallLTopSheafFibers.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)).edge) := by
  intro X hX c b
  let R := lTopSheafRestriction.{u} hX
  let ι := (largeSheaves.{u} X).ι
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory :=
    (isInfinityTopos_largeSheaves.{u} hX).quasicategory_ambient
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (augmentedSimplicialObjectCategory (printedPresheaves X)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory (printedPresheaves X)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (augmentedSimplicialObjectCategory (largeSheaves.{u} X : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory (largeSheaves.{u} X : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Step 1: Pointwise colimit cone `q` of `F = U_aug.forget ≫ R ≫ ι` in `printedPresheaves X`.
  have : FunctorToTypes.Small.{u + 1} (simplexCategoryNerve.{u + 2}).op :=
    small_simplexCategoryNerve_op.{u + 1, u + 2}
  let F : SimplicialObjectIn (printedPresheaves X) := U_aug.forget ≫ R ≫ ι
  obtain ⟨q, hqDiag, hqCol⟩ := exists_colimitDiagram_functorSpaces F
  have hqDiag' : colimitConeDiagram q = F := hqDiag
  -- Step 2: By HTT Lemma 6.3.5.27, the degree-0 colimit leg `legQ` of `q` has essentially `u`-small fibers.
  let legQ : Edge (F.app (op ⦋0⦌) (simplexOpVertex 0)) (colimitConeApex q) :=
    (colimitConeLeg q (CechTruncation.degreeVertex 0)).ofEq
      (by rw [degreeVertex_eq_simplexOpVertex]; exact congrArg (fun d : (simplexCategoryNerve.{u + 2}).op ⟶ printedPresheaves X ↦
        d.app (op ⦋0⦌) (simplexOpVertex 0)) hqDiag') rfl
  have hLegQ_small : ∀ (c' : X _⦋0⦌) (y),
      HasEssentiallySmallFiberAt (presheaves.kanValueMap legQ c').hom y := by
    intro c'
    let ev := evalAtVertex (printedYonedaEvaluationVertex c') spaces.{u + 1}
    have hqEv : IsColimitDiagram (q ≫ ev) :=
      (isColimitDiagram_functorSpaces_iff q).1 hqCol (printedYonedaEvaluationVertex c')
    have hColDiagEv : colimitConeDiagram (q ≫ ev) = F ≫ ev := by
      change simplicialRightConeDiagram.app _ ≫ q ≫ ev = F ≫ ev
      rw [← Category.assoc, hqDiag]
    have h63527 := hasEssentiallySmallFibers_geometricRealization (q ≫ ev) hqEv
      (fun n k ↦ by
        have hEq : (colimitConeDiagram (q ≫ ev)).app (op ⦋0⦌) (CechTruncation.degreeVertex n) =
            ev.app (op ⦋0⦌) (F.app (op ⦋0⦌) (simplexOpVertex n)) := by
          rw [hColDiagEv, degreeVertex_eq_simplexOpVertex]; rfl
        have hv : spaces.vertexEquiv ((colimitConeDiagram (q ≫ ev)).app (op ⦋0⦌)
              (CechTruncation.degreeVertex n)) =
            presheaves.kanValue (F.app (op ⦋0⦌) (simplexOpVertex n)) c' := by
          rw [hEq, eval_presheaf_local, spaces.vertexEquiv_ofKan]
        have hha := ha hX c' n (hv ▸ k)
        generalize hK : spaces.vertexEquiv ((colimitConeDiagram (q ≫ ev)).app (op ⦋0⦌)
          (CechTruncation.degreeVertex n)) = K at k hv ⊢
        subst hv
        exact hha)
      (fun {m n} φ Rrep y' ↦ by
        let pφ : Edge ((lTopSheaves.{u} : SSet.{u + 2}).δ 1
              (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget)))
            ((lTopSheaves.{u} : SSet.{u + 2}).δ 0
              (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget))) :=
          Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget))
        have hdeg : (CechTruncation.degreeEdge.{u + 2} φ).edge = simplexOpEdge φ := by
          rw [CechTruncation.degreeEdge_edge]
          have hinv := nerveOpIso_inv_simplexOpEdge.{u + 2} φ
          rw [← hinv, ← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
        have hSrcP : (R ≫ ι).app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 1
              (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget))) =
            F.app (op ⦋0⦌) (simplexOpVertex n) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
            SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          change (R ≫ ι).app (op ⦋0⦌) (U_aug.forget.app (op ⦋0⦌)
            ((SSet.yonedaEquiv.symm (simplexOpEdge.{u + 2} φ)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) = _
          rw [simplexOpEdge_src φ]; rfl
        have hTgtP : (R ≫ ι).app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 0
              (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget))) =
            F.app (op ⦋0⦌) (simplexOpVertex m) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
            SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          change (R ≫ ι).app (op ⦋0⦌) (U_aug.forget.app (op ⦋0⦌)
            ((SSet.yonedaEquiv.symm (simplexOpEdge.{u + 2} φ)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1))) = _
          rw [simplexOpEdge_tgt φ]; rfl
        have hAll : ∀ z, HasEssentiallySmallFiberAt
            (spacesHom ((CechTruncation.degreeEdge φ).map (colimitConeDiagram (q ≫ ev)))).hom z :=
          (hasEssentiallySmallFiberAt_spacesHom_iff_kanValueMap (pφ.map (R ≫ ι)) c'
            ((CechTruncation.degreeEdge φ).map (colimitConeDiagram (q ≫ ev)))
            (by
              change ((colimitConeDiagram (q ≫ ev)).app (op ⦋0⦌) (CechTruncation.degreeVertex n)) = _
              rw [hColDiagEv, degreeVertex_eq_simplexOpVertex, hSrcP]; rfl)
            (by
              change ((colimitConeDiagram (q ≫ ev)).app (op ⦋0⦌) (CechTruncation.degreeVertex m)) = _
              rw [hColDiagEv, degreeVertex_eq_simplexOpVertex, hTgtP]; rfl)
            (by
              change (colimitConeDiagram (q ≫ ev)).app (op ⦋1⦌) (CechTruncation.degreeEdge φ).edge =
                ev.app (op ⦋1⦌) ((R ≫ ι).app (op ⦋1⦌)
                  (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ U_aug.forget)))
              rw [hColDiagEv, hdeg, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)).2 (hb φ hX c')
        exact hAll y' Rrep)
      0
    exact (hasEssentiallySmallFiberAt_spacesHom_iff_kanValueMap legQ c'
      (colimitConeLeg (q ≫ ev) (CechTruncation.degreeVertex 0))
      (by
        change ((colimitConeDiagram (q ≫ ev)).app (op ⦋0⦌) (CechTruncation.degreeVertex 0)) = _
        rw [hColDiagEv, degreeVertex_eq_simplexOpVertex]; rfl) rfl
      (by
        change (colimitConeLeg (q ≫ ev) (CechTruncation.degreeVertex 0)).edge =
          ev.app (op ⦋1⦌) (colimitConeLeg q (CechTruncation.degreeVertex 0)).edge
        rw [colimitConeLeg_edge, colimitConeLeg_edge, ← Category.assoc, ← Category.assoc,
          SSet.yonedaEquiv_comp]
        rfl)).1
      (fun z Rrep ↦ h63527 Rrep z)
  -- Step 3: Apply sheafification `L ⊣ ι` and HTT Lemma 6.3.5.28(3).
  obtain ⟨L, hL⟩ := exists_leftAdjoint_largeSheaves_ι.{u} X
  have hL_small : ∀ (c' : X _⦋0⦌) (y),
      HasEssentiallySmallFiberAt (presheaves.kanValueMap (legQ.map (L ≫ ι)) c').hom y :=
    fun c' y ↦ hasEssentiallySmallFiberAt_sheafification hX hL legQ hLegQ_small c' y
  -- Step 4: Compare `legQ.map (L ≫ ι)` with the degree-0 leg of `U_aug ≫ R ≫ ι` via Yoneda!
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  have hFFι : (SSet.mapHomotopyCategory ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary.some
  have : (SSet.mapHomotopyCategory ι).Full := hFFι.full
  have : (SSet.mapHomotopyCategory ι).Faithful := hFFι.faithful
  have : IsIso adj.counit := inferInstance
  let q_aug : AugmentedSimplicialObjectIn (printedPresheaves X) :=
    (augmentedSimplicialObjectConeEquiv (printedPresheaves X)).symm q
  have hq_res : IsResolution q_aug := by
    dsimp only [IsResolution, q_aug]; rw [Equiv.apply_symm_apply]; exact hqCol
  have hq_forget : q_aug.forget = F := by
    rw [← augmentedSimplicialObjectConeEquiv_inl q_aug]
    dsimp only [q_aug]; rw [Equiv.apply_symm_apply]; exact hqDiag
  let W_S : AugmentedSimplicialObjectIn (largeSheaves.{u} X : SSet.{u + 2}) := U_aug ≫ R
  have hW_res : IsResolution W_S := by
    dsimp only [IsResolution, W_S]
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ U_aug ≫ R)
    rw [← Category.assoc]
    exact hColim hX
  let W : AugmentedSimplicialObjectIn (printedPresheaves X) := W_S ≫ ι
  have hW_forget : W.forget = F := by
    dsimp only [W, W_S, F, AugmentedSimplicialObjectIn.forget]
    rw [Category.assoc, Category.assoc]
  have hForgetBij := bijective_map_hom_forgetMap_of_isResolution q_aug W hq_res
  have hForgetEq : (SSet.mapHomotopyCategory (forgetMap (printedPresheaves X))).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ q_aug)) =
      (SSet.mapHomotopyCategory (forgetMap (printedPresheaves X))).obj
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ W)) := by
    change SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ q_aug)) =
      SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ W))
    dsimp only [forgetMap]
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
      ← AugmentedSimplicialObjectIn.forget_eq q_aug, ← AugmentedSimplicialObjectIn.forget_eq W,
      hq_forget, hW_forget]
  obtain ⟨ψ_hom, hψ_forget⟩ := hForgetBij.2 (eqToHom hForgetEq)
  obtain ⟨ψ, hψ_eq⟩ := exists_edge_of_homotopyCategory_hom ψ_hom
  change Edge (functionSpaceVertexEquiv _ _ q_aug) (functionSpaceVertexEquiv _ _ W) at ψ
  -- Uncurry `ψ` along the degree-0 augmentation edge to get `homMk legQ ≫ ψ_apex = homMk legW`!
  let augLeg0 : (Δ[1] : SSet.{u + 2}) ⟶ augmentedSimplicialObjectIndex.{u + 2} :=
    SSet.yonedaEquiv.symm (joinConeLeg simplicialObjectAugmentationIso.hom (simplexOpVertex 0)).edge
  let ψ_apex_edge : Edge (colimitConeApex q)
      (W.app (op ⦋0⦌) augmentedEmptyVertex.{u + 2}) :=
    (ψ.map (evalAtVertex augmentedEmptyVertex.{u + 2} (printedPresheaves X))).ofEq
      ((evalAtVertex_app_functionSpaceVertexEquiv q_aug _).trans (colimitConeApex_eq_augEmpty q).symm)
      (evalAtVertex_app_functionSpaceVertexEquiv W _)
  -- Show `IsIso ((mapHomotopyCategory L).map (homMk ψ_apex_edge))` via our helper lemma!
  have hIsoLψ_raw : IsIso ((SSet.mapHomotopyCategory L).map
      (homMk (ψ.map (evalAtVertex augmentedEmptyVertex.{u + 2} (printedPresheaves X))))) :=
    isIso_sheafified_realizationComparison_apex hL (isFullyFaithful_fullSubcategory_ι _)
      q_aug W_S hq_res hW_res (hq_forget.trans hW_forget.symm) ψ (by rw [hψ_eq]; exact hψ_forget)
  have hIsoLψ : IsIso ((SSet.mapHomotopyCategory L).map (homMk ψ_apex_edge)) := by
    rw [SSet.mapHomotopyCategory_map_homMk] at hIsoLψ_raw ⊢
    exact isIso_homMk_of_edge_eq
      ((ψ.map (evalAtVertex augmentedEmptyVertex.{u + 2} (printedPresheaves X))).map L) _
      rfl hIsoLψ_raw
  let yApex : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌ :=
    W_S.app (op ⦋0⦌) augmentedEmptyVertex.{u + 2}
  let y0 : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌ :=
    W_S.forget.app (op ⦋0⦌) (simplexOpVertex 0)
  let legWS : Edge y0 yApex :=
    (joinConeLeg (augmentedSimplicialObjectConeEquiv _ W_S) (simplexOpVertex 0)).ofEq
      (by
        change (simplicialJoinInl _ _ ≫ simplicialObjectAugmentationIso.hom ≫ W_S).app (op ⦋0⦌)
          (simplexOpVertex 0) = _
        rw [← Category.assoc, simplicialObjectAugmentationIso_inl]; rfl)
      (by
        change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ simplicialObjectAugmentationIso.hom ≫ W_S) = _
        rw [← Category.assoc, simplicialObjectAugmentationIso_inr]
        dsimp only [simplicialObjectAugmentationPoint]
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl)
  -- Naturality of `ψ` along the degree-0 augmentation edge gives `homMk legQ ≫ homMk ψ_apex_edge = homMk (legWS.map ι)`!
  have hTri : homMk legQ ≫ homMk ψ_apex_edge = homMk (legWS.map ι) :=
    homMk_leg_comp_apex_of_forget_id q_aug W (hq_forget.trans hW_forget.symm) ψ
      (by rw [hψ_eq]; exact hψ_forget)
      (by rw [hq_forget]) (colimitConeApex_eq_augEmpty q).symm rfl legQ (legWS.map ι) ψ_apex_edge
      (by
        change (colimitConeLeg q (CechTruncation.degreeVertex 0)).edge =
          (joinConeLeg (augmentedSimplicialObjectConeEquiv _ q_aug) (simplexOpVertex 0)).edge
        rw [colimitConeLeg_edge, degreeVertex_eq_simplexOpVertex, joinConeLeg_edge]
        have hq_eq : augmentedSimplicialObjectConeEquiv (printedPresheaves X) q_aug = q :=
          Equiv.apply_symm_apply _ _
        rw [hq_eq]
        dsimp only [joinConeLegMap]; rw [Category.assoc]; rfl)
      (by
        change ι.app (op ⦋1⦌) (joinConeLeg (augmentedSimplicialObjectConeEquiv _ W_S) (simplexOpVertex 0)).edge =
          (joinConeLeg (augmentedSimplicialObjectConeEquiv _ W) (simplexOpVertex 0)).edge
        rw [joinConeLeg_edge, joinConeLeg_edge, ← SSet.yonedaEquiv_comp]; congr 1)
      rfl
  obtain ⟨aEdge, bEdge, hIsoA, hIsoB, hSqP⟩ :=
    exists_homotopySquare_sheafification_leg adj legQ ψ_apex_edge legWS hTri hIsoLψ
  have hLegW_small := hasEssentiallySmallFiberAt_kanValueMap_of_homotopySquare
    (legQ.map (L ≫ ι)) (legWS.map ι) aEdge bEdge hIsoA hIsoB hSqP hL_small c
  have hFinalEq : ((Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)).edge))).map
        (R ≫ ι)).edge = (legWS.map ι).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, Equiv.apply_symm_apply]
    change (R ≫ ι).app (op ⦋1⦌) (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)).edge =
      ι.app (op ⦋1⦌) (joinConeLeg (augmentedSimplicialObjectConeEquiv _ W_S) (simplexOpVertex 0)).edge
    rw [joinConeLeg_edge, joinConeLeg_edge, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    congr 1
  have hSrcF : (R ≫ ι).app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 1
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)).edge))) =
      ι.app (op ⦋0⦌) y0 := by
    rw [Equiv.apply_symm_apply, (joinConeLeg _ _).src_eq]
    change ι.app (op ⦋0⦌) (R.app (op ⦋0⦌) ((simplicialJoinInl _ _ ≫
      simplicialObjectAugmentationIso.hom ≫ U_aug).app (op ⦋0⦌) (simplexOpVertex 0))) = _
    rw [← Category.assoc, simplicialObjectAugmentationIso_inl]; rfl
  have hTgtF : (R ≫ ι).app (op ⦋0⦌) ((lTopSheaves.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)).edge))) =
      ι.app (op ⦋0⦌) yApex := by
    rw [Equiv.apply_symm_apply, (joinConeLeg _ _).tgt_eq]
    change ι.app (op ⦋0⦌) (R.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫
      simplicialObjectAugmentationIso.hom ≫ U_aug))) = _
    rw [← Category.assoc, simplicialObjectAugmentationIso_inr]
    dsimp only [simplicialObjectAugmentationPoint]
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl
  exact (hasEssentiallySmallFiberAt_kanValueMap_of_edge_eq
    ((Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)).edge))).map (R ≫ ι))
    (legWS.map ι) hSrcF hTgtF hFinalEq c b).2 (hLegW_small _)

/-! #### Inline HTT Remark 6.3.5.24: universal colimit legs on mounted `lTopSheaves.{u}` -/

private theorem small_succ_of_small {K : SSet.{v}} [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u + 1} K :=
  fun d ↦ Small.mk' ((equivShrink.{u} (K.obj d)).trans Equiv.ulift.{u + 1, u}.symm)

private def lTopBaseChangeTransformationInline {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    BaseChangeTransformation (lTopSheaves.{u} : SSet.{u + 2}) where
  target := (largeSheaves.{u} Y : SSet.{u + 2})
  quasicategory := (isInfinityTopos_largeSheaves.{u} f.sourceTopos).quasicategory_ambient
  comparison := curry ((β_ (Δ[1] : SSet.{u + 2}) (lTopSheaves.{u} : SSet.{u + 2})).hom ≫
    lTopBaseChangeComparison.{u} f)

private theorem isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hRestr : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      IsColimitDiagram (p ≫ lTopSheafRestriction.{u} hZ))
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v) := by
  have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small.{u, u + 2}
  rw [isUniversalLTopSheafMorphism_iff]
  intro X Y f
  have hθ : ∀ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}),
      IsUniversalAt (lTopBaseChangeTransformationInline.{u} f) α ↔
        IsPullbackSquare (inducedLTopSquare.{u} f α) := fun α ↦ by
    rw [isUniversalAt_iff_isPullbackSquare]
    have hU : uncurry (α ≫ (lTopBaseChangeTransformationInline.{u} f).comparison) =
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ inducedLTopSquare.{u} f α := by
      dsimp only [lTopBaseChangeTransformationInline, inducedLTopSquare,
        UniversalMorphismSystem.inducedSquare, lTopUniversalMorphismSystem,
        UniversalMorphismSystem.ofSheavesOnLTop]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [hU]
    exact isPullbackSquare_swap (inducedLTopSquare.{u} f α)
  rw [← hθ]
  have hDesc : HasSmallColimitDescent.{u + 1} (largeSheaves.{u} Y : SSet.{u + 2}) :=
    fun _ _ _ h0 h1 hBase ↦
      ((isInfinityTopos_largeSheaves.{u} f.sourceTopos).isColimitDiagram_iff_isCartesianTransformation
        h1 hBase).1 h0
  refine isUniversalAt_colimitLeg (lTopBaseChangeTransformationInline.{u} f) p (hDesc K) ?_ ?_
    (fun e ↦ (hθ _).2 ((isUniversalLTopSheafMorphism_iff _).1 (hEdges e) X Y f)) v
  · have hSrc : (lTopBaseChangeTransformationInline.{u} f).sourceFunctor =
        lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage := by
      dsimp only [BaseChangeTransformation.sourceFunctor, lTopBaseChangeTransformationInline]
      rw [curry_arrowEndpoint, ← Category.assoc]
      exact lTopBaseChangeComparison_zero.{u} f
    rw [hSrc, ← Category.assoc]
    have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory :=
      (isInfinityTopos_largeSheaves.{u} f.targetTopos).quasicategory_ambient
    have : (largeSheaves.{u} Y : SSet.{u + 2}).Quasicategory :=
      (isInfinityTopos_largeSheaves.{u} f.sourceTopos).quasicategory_ambient
    exact (largeGeometricMorphism.{u} f).adjunction.isColimitDiagram_comp _ (hRestr f.targetTopos)
  · have hTgt : (lTopBaseChangeTransformationInline.{u} f).targetFunctor =
        lTopSheafRestriction.{u} f.sourceTopos := by
      dsimp only [BaseChangeTransformation.targetFunctor, lTopBaseChangeTransformationInline]
      rw [curry_arrowEndpoint, ← Category.assoc]
      exact lTopBaseChangeComparison_one.{u} f
    rw [hTgt]
    exact hRestr f.sourceTopos

/-! #### Explicit Wave 3 & Wave 5 input bundle, Čech induction, and partial HTT Lemma 6.3.5.15 -/

/-- **Wave 3 & Wave 5 interface for HTT Lemma 6.3.5.15.**
Packages the currently unlanded statements on `Shv̂(LTopᵒᵖ)` (`lTopSheaves.{u}`):
1. HTT Example `6.3.5.20`: the fully faithful Yoneda embedding `yoneda : RTop ⟶ Shv̂(LTopᵒᵖ)`;
2. HTT Lemma `6.3.5.21`: `Shv̂(LTopᵒᵖ)` is a large ∞-topos and `lTopSheafRestriction hX`
   preserves `u`-small colimits;
3. HTT Lemma `6.3.5.25`: a universal small-fibered morphism into a representable sheaf has
   representable source and corresponds to an étale geometric morphism in `RTop^ét`;
4. HTT Remark `6.3.5.26` + Remark `6.3.5.7` and Proposition `6.3.1.13`: every étale geometric
   morphism maps under `yoneda` to a universal morphism with essentially `u`-small fibers, and
   representables have essentially `u`-small connected components. -/
structure EtaleSheafInputs where
  /-- Yoneda embedding `RTop ⟶ Shv̂(LTopᵒᵖ)` (HTT Example 6.3.5.20). -/
  yoneda : (rTop.{u} : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})
  /-- Full faithfulness of `yoneda` (HTT Example 6.3.5.20). -/
  yoneda_isFullyFaithful : SimplicialMap.IsFullyFaithful yoneda
  /-- `Shv̂(LTopᵒᵖ)` is a `(u + 1)`-∞-topos (HTT Lemma 6.3.5.21). -/
  isInfinityTopos_lTopSheaves : IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2})
  /-- Every restriction `lTopSheafRestriction hX` preserves `u`-small colimits (HTT Lemma 6.3.5.21). -/
  preservesSmallColimits_lTopSheafRestriction :
    ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      PresheafAmbient.PreservesSmallColimits.{u} (lTopSheafRestriction.{u} hX)
  /-- Representability of universal small-fibered maps into representables (HTT Lemma 6.3.5.25). -/
  representable_of_universal_smallFibers :
    ∀ {e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})},
      IsUniversalLTopSheafMorphism.{u} e →
      HasEssentiallySmallLTopSheafFibers.{u} e →
      essImageProperty yoneda (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) →
      essImageProperty yoneda (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
  /-- Étaleness of maps in `RTop` whose Yoneda image is universal and small-fibered (HTT Lemma 6.3.5.25). -/
  isEtale_of_universal_smallFibers :
    ∀ {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w),
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm e.edge ≫ yoneda) →
      HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm e.edge ≫ yoneda) →
      e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
  /-- Every étale geometric morphism maps to a universal small-fibered sheaf morphism
  (HTT Remark 6.3.5.26 + Remark 6.3.5.7). -/
  etale_isUniversal_and_smallFibers :
    ∀ {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w),
      e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) →
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm e.edge ≫ yoneda) ∧
        HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm e.edge ≫ yoneda)
  /-- Every connected component of `yoneda(X)|_Z(c)` is essentially `u`-small
  (HTT Proposition 6.3.1.13: local `u`-smallness of `RTop`). -/
  yoneda_components_essentiallySmall :
    ∀ (X : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
      (c : Z _⦋0⦌) (k),
      IsEssentiallySmallSpace.{u}
        (kanComponent (presheaves.kanValue
          ((lTopSheafRestriction.{u} hZ ≫ (largeSheaves.{u} Z).ι).app (op ⦋0⦌)
            (yoneda.app (op ⦋0⦌) X)) c) k).obj

/-- **Inductive Čech-degree representability and face-edge universality/small-fibredness.** -/
theorem cechDegrees_representable_and_universal_smallFibers
    (inp : EtaleSheafInputs.{u})
    (V : AugmentedSimplicialObjectIn (lTopSheaves.{u} : SSet.{u + 2}))
    (hGrp : IsGroupoidObject V.forget) (hCech : IsCechNerve V)
    (hV0 : essImageProperty inp.yoneda
      (SSet.HomotopyCategory.mk (V.forget.app (op ⦋0⦌) (simplexOpVertex 0))))
    (hAugUniv : IsUniversalLTopSheafMorphism.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ V) (simplexOpVertex 0)).edge))
    (hAugSmall : HasEssentiallySmallLTopSheafFibers.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ V) (simplexOpVertex 0)).edge)) :
    (∀ n : ℕ, essImageProperty inp.yoneda
      (SSet.HomotopyCategory.mk (V.forget.app (op ⦋0⦌) (simplexOpVertex n)))) ∧
    (∀ j : Fin 2,
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ V.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ V.forget)) ∧
    (∀ m : ℕ,
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ V.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ V.forget) ∧
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ V.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ V.forget)) := by
  have : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
  have hAugPb : IsPullbackSquare (faceCospanConeToSquare (augmentationPullbackSquare V)) :=
    (isPullbackSquare_faceCospanConeToSquare_iff _).2 ((isCechNerve_iff V).1 hCech).2
  have hDeg1_0_univ : IsUniversalLTopSheafMorphism.{u}
      (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ V.forget) := by
    rw [← faceCospanConeToSquare_augmentationPullbackSquare_left V]
    exact isUniversalLTopSheafMorphism_of_pullback hAugPb
      (by rw [faceCospanConeToSquare_augmentationPullbackSquare_right V]; exact hAugUniv)
  have hDeg1_0_small : HasEssentiallySmallLTopSheafFibers.{u}
      (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ V.forget) := by
    rw [← faceCospanConeToSquare_augmentationPullbackSquare_left V]
    exact hasEssentiallySmallLTopSheafFibers_of_pullback hAugPb
      (by rw [faceCospanConeToSquare_augmentationPullbackSquare_right V]; exact hAugSmall)
  have hDeg1_1_univ : IsUniversalLTopSheafMorphism.{u}
      (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ V.forget) := by
    rw [← faceCospanConeToSquare_augmentationPullbackSquare_top V]
    exact isUniversalLTopSheafMorphism_of_pullback_vertical hAugPb
      (by rw [faceCospanConeToSquare_augmentationPullbackSquare_bottom V]; exact hAugUniv)
  have hDeg1_1_small : HasEssentiallySmallLTopSheafFibers.{u}
      (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ V.forget) := by
    rw [← faceCospanConeToSquare_augmentationPullbackSquare_top V]
    exact hasEssentiallySmallLTopSheafFibers_of_pullback_vertical hAugPb
      (by rw [faceCospanConeToSquare_augmentationPullbackSquare_bottom V]; exact hAugSmall)
  have hDeg1 : ∀ j : Fin 2,
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ V.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ V.forget) := by
    intro j; fin_cases j
    · exact ⟨hDeg1_0_univ, hDeg1_0_small⟩
    · exact ⟨hDeg1_1_univ, hDeg1_1_small⟩
  have hFaces : ∀ m : ℕ,
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ V.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ V.forget) ∧
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ V.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ V.forget) := by
    intro m
    have hInitPb : IsPullbackSquare (faceCospanConeToSquare
        (faceSquareDiagram V.forget (cechInitFace m) (cechLastEdge m)
          (Fin.castSucc (Fin.last (m + 1))) (cechInitFace_inter_lastEdge m))) :=
      (isPullbackSquare_faceCospanConeToSquare_iff _).2
        (hGrp (m + 2) (cechInitFace m) (cechLastEdge m) (Fin.castSucc (Fin.last (m + 1)))
          (cechInitFace_union_lastEdge m) (cechInitFace_inter_lastEdge m))
    have hTailPb : IsPullbackSquare (faceCospanConeToSquare
        (faceSquareDiagram V.forget (cechFirstEdge m) (cechTailFace m)
          (1 : Fin (m + 3)) (cechFirstEdge_inter_tailFace m))) :=
      (isPullbackSquare_faceCospanConeToSquare_iff _).2
        (hGrp (m + 2) (cechFirstEdge m) (cechTailFace m) (1 : Fin (m + 3))
          (cechFirstEdge_union_tailFace m) (cechFirstEdge_inter_tailFace m))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← faceCospanConeToSquare_cechInit_left V.forget m]
      exact isUniversalLTopSheafMorphism_of_pullback hInitPb
        (by rw [faceCospanConeToSquare_cechInit_right V.forget m]; exact hDeg1_0_univ)
    · rw [← faceCospanConeToSquare_cechInit_left V.forget m]
      exact hasEssentiallySmallLTopSheafFibers_of_pullback hInitPb
        (by rw [faceCospanConeToSquare_cechInit_right V.forget m]; exact hDeg1_0_small)
    · rw [← faceCospanConeToSquare_cechTail_top V.forget m]
      exact isUniversalLTopSheafMorphism_of_pullback_vertical hTailPb
        (by rw [faceCospanConeToSquare_cechTail_bottom V.forget m]; exact hDeg1_1_univ)
    · rw [← faceCospanConeToSquare_cechTail_top V.forget m]
      exact hasEssentiallySmallLTopSheafFibers_of_pullback_vertical hTailPb
        (by rw [faceCospanConeToSquare_cechTail_bottom V.forget m]; exact hDeg1_1_small)
  have hRep : ∀ n : ℕ, essImageProperty inp.yoneda
      (SSet.HomotopyCategory.mk (V.forget.app (op ⦋0⦌) (simplexOpVertex n))) := by
    intro n
    induction n with
    | zero => exact hV0
    | succ k ih =>
      cases k with
      | zero =>
        have h := inp.representable_of_universal_smallFibers hDeg1_0_univ hDeg1_0_small
        have h0 : (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫
            V.forget).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            V.forget.app (op ⦋0⦌) (simplexOpVertex 1) :=
          congrArg (V.forget.app (op ⦋0⦌)) (simplexOpEdge_src (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
        have h1 : (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫
            V.forget).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            V.forget.app (op ⦋0⦌) (simplexOpVertex 0) :=
          congrArg (V.forget.app (op ⦋0⦌)) (simplexOpEdge_tgt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
        rw [h0, h1] at h
        exact h hV0
      | succ m =>
        obtain ⟨hU, hS, _, _⟩ := hFaces m
        have h := inp.representable_of_universal_smallFibers hU hS
        have h0 : (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫
            V.forget).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            V.forget.app (op ⦋0⦌) (simplexOpVertex (m + 2)) :=
          congrArg (V.forget.app (op ⦋0⦌)) (simplexOpEdge_src (SimplexCategory.δ (Fin.last (m + 2))))
        have h1 : (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫
            V.forget).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            V.forget.app (op ⦋0⦌) (simplexOpVertex (m + 1)) :=
          congrArg (V.forget.app (op ⦋0⦌)) (simplexOpEdge_tgt (SimplexCategory.δ (Fin.last (m + 2))))
        rw [h0, h1] at h
        exact h ih
  exact ⟨hRep, hDeg1, hFaces⟩

/-- Helper for `exists_etaleGroupoidResolution`: given a simplicial object `X'_RTop` in `RTop`
equivalent under `inp.yoneda` to `V_E.forget` whose Čech face edges are universal and
essentially `u`-small fibered, every vertex edge `X'_RTop(const ⦋0⦌ ⦋n⦌ k)` lies in `rTopEt.{u}`. -/
private theorem vertexEdges_mem_rTopEt_of_cech_univ_small
    (inp : EtaleSheafInputs.{u})
    (X'_RTop : SimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (V_E : AugmentedSimplicialObjectIn (lTopSheaves.{u} : SSet.{u + 2}))
    (e_V : letI : (simplicialObjectCategory (lTopSheaves.{u} : SSet.{u + 2})).Quasicategory :=
        functorSimplicialSet_quasicategory _ _
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (X'_RTop ≫ inp.yoneda)) ≅
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ V_E.forget))
    (hV_deg1 : ∀ j : Fin 2,
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ V_E.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ V_E.forget))
    (hV_faces : ∀ m : ℕ,
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ V_E.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (Fin.last (m + 2)))) ≫ V_E.forget) ∧
      IsUniversalLTopSheafMorphism.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ V_E.forget) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (SSet.yonedaEquiv.symm (simplexOpEdge (SimplexCategory.δ (0 : Fin (m + 3)))) ≫ V_E.forget)) :
    ∀ (n : ℕ) (k : Fin (n + 1)),
      (X'_RTop.app (op ⦋1⦌) (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋n⦌ k))) ∈
        rTopEt.{u}.obj (op ⦋1⦌) := by
  have : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  have : (simplicialObjectCategory (lTopSheaves.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨e_V_inv_edge, he_V_inv⟩ := exists_edge_of_homotopyCategory_hom e_V.inv
  change Edge (functionSpaceVertexEquiv _ _ V_E.forget)
    (functionSpaceVertexEquiv _ _ (X'_RTop ≫ inp.yoneda)) at e_V_inv_edge
  have he_V_inv_iso : IsIso (homMk e_V_inv_edge) := by rw [he_V_inv]; infer_instance
  have hX'_etale_of_univ_small : ∀ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌),
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ V_E.forget) →
      HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ V_E.forget) →
      (X'_RTop.app (op ⦋1⦌) (simplexOpEdge φ)) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    intro m n φ hU hS
    have hSrcφ : (SSet.yonedaEquiv.symm (simplexOpEdge.{u + 2} φ)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = simplexOpVertex n := simplexOpEdge_src φ
    have hTgtφ : (SSet.yonedaEquiv.symm (simplexOpEdge.{u + 2} φ)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1) = simplexOpVertex m := simplexOpEdge_tgt φ
    let eVEdge : Edge (V_E.forget.app (op ⦋0⦌) (simplexOpVertex n))
        (V_E.forget.app (op ⦋0⦌) (simplexOpVertex m)) :=
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ V_E.forget))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]; exact congrArg (V_E.forget.app (op ⦋0⦌)) hSrcφ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]; exact congrArg (V_E.forget.app (op ⦋0⦌)) hTgtφ)
    let eXEdge : Edge ((X'_RTop ≫ inp.yoneda).app (op ⦋0⦌) (simplexOpVertex n))
        ((X'_RTop ≫ inp.yoneda).app (op ⦋0⦌) (simplexOpVertex m)) :=
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ X'_RTop ≫ inp.yoneda))).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]; exact congrArg ((X'_RTop ≫ inp.yoneda).app (op ⦋0⦌)) hSrcφ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]; exact congrArg ((X'_RTop ≫ inp.yoneda).app (op ⦋0⦌)) hTgtφ)
    let psiAt (v : (simplexCategoryNerve.{u + 2}).op _⦋0⦌) :
        Edge (V_E.forget.app (op ⦋0⦌) v) ((X'_RTop ≫ inp.yoneda).app (op ⦋0⦌) v) :=
      (e_V_inv_edge.map (evalAtVertex v (lTopSheaves.{u} : SSet.{u + 2}))).ofEq
        (evalAtVertex_app_functionSpaceVertexEquiv V_E.forget v)
        (evalAtVertex_app_functionSpaceVertexEquiv (X'_RTop ≫ inp.yoneda) v)
    have hNat : homMk eVEdge ≫ homMk (psiAt (simplexOpVertex m)) =
        homMk (psiAt (simplexOpVertex n)) ≫ homMk eXEdge :=
      homMk_naturality_of_functorEdge_explicit e_V_inv_edge
        (SSet.yonedaEquiv.symm (simplexOpEdge φ)) hSrcφ hTgtφ
        eVEdge eXEdge (psiAt (simplexOpVertex n)) (psiAt (simplexOpVertex m))
        rfl rfl rfl rfl
    have hIsoAt : ∀ v : (simplexCategoryNerve.{u + 2}).op _⦋0⦌, IsIso (homMk (psiAt v)) := by
      intro v
      have h1 : IsIso (homMk (e_V_inv_edge.map (evalAtVertex v (lTopSheaves.{u} : SSet.{u + 2})))) := by
        rw [← SSet.mapHomotopyCategory_map_homMk]; infer_instance
      exact isIso_homMk_of_edge_eq (e_V_inv_edge.map (evalAtVertex v (lTopSheaves.{u} : SSet.{u + 2})))
        (psiAt v) rfl h1
    have hU' := isUniversalLTopSheafMorphism_of_homotopySquare eVEdge eXEdge
      (psiAt (simplexOpVertex n)) (psiAt (simplexOpVertex m))
      (hIsoAt (simplexOpVertex n)) (hIsoAt (simplexOpVertex m)) hNat
      (by
        change IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ V_E.forget)))
        rw [Equiv.symm_apply_apply]; exact hU)
    have hS' : HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm eXEdge.edge) :=
      hasEssentiallySmallLTopSheafFibers_of_homotopySquare eVEdge eXEdge
        (psiAt (simplexOpVertex n)) (psiAt (simplexOpVertex m))
        (hIsoAt (simplexOpVertex n)) (hIsoAt (simplexOpVertex m)) hNat
        (by
          change HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm
            (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ V_E.forget)))
          rw [Equiv.symm_apply_apply]; exact hS)
    have hEdgeEq : SSet.yonedaEquiv.symm (Edge.mk' (X'_RTop.app (op ⦋1⦌) (simplexOpEdge φ))).edge ≫
        inp.yoneda = SSet.yonedaEquiv.symm eXEdge.edge := by
      change SSet.yonedaEquiv.symm (X'_RTop.app (op ⦋1⦌) (simplexOpEdge φ)) ≫ inp.yoneda =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫ X'_RTop ≫ inp.yoneda))
      rw [Equiv.symm_apply_apply, ← Category.assoc, ← SSet.yonedaEquiv_symm_comp]
    exact inp.isEtale_of_universal_smallFibers
      (Edge.mk' (X'_RTop.app (op ⦋1⦌) (simplexOpEdge φ)))
      (by rw [hEdgeEq]; exact hU') (by rw [hEdgeEq]; exact hS')
  intro n
  induction n with
  | zero =>
    intro k
    have hk : k = 0 := Fin.eq_zero k; subst hk
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      have := Fin.eq_zero i; subst this; rfl
    rw [hid]
    have : IsIso (homMk (Edge.mk' (X'_RTop.app (op ⦋1⦌) (simplexOpEdge (𝟙 (⦋0⦌ : SimplexCategory)))))) := by
      have hEq : (Edge.mk' (X'_RTop.app (op ⦋1⦌) (simplexOpEdge (𝟙 ⦋0⦌)))).edge =
          (Edge.id (X'_RTop.app (op ⦋0⦌) (simplexOpVertex 0))).edge := by
        rw [Edge.mk'_edge, Edge.id_edge]
        have hσ : simplexOpEdge.{u + 2} (𝟙 ⦋0⦌) = (simplexCategoryNerve.{u + 2}).op.σ 0 (simplexOpVertex 0) := by
          apply SSet.opObjEquiv.injective; rw [simplexOpEdge, Equiv.apply_symm_apply]
          refine ComposableArrows.ext₁ rfl rfl ?_
          apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hσ]
        exact ConcreteCategory.congr_hom (X'_RTop.naturality (SimplexCategory.σ (0 : Fin 1)).op)
          (simplexOpVertex 0)
      have hc := homMk_eq_of_edge_eq_local (Edge.mk' (X'_RTop.app (op ⦋1⦌) (simplexOpEdge (𝟙 ⦋0⦌))))
        (Edge.id (X'_RTop.app (op ⦋0⦌) (simplexOpVertex 0)))
        ((simplexOpEdgeObj.{u + 2} (𝟙 (⦋0⦌ : SimplexCategory))).map X'_RTop).src_eq
        ((simplexOpEdgeObj.{u + 2} (𝟙 (⦋0⦌ : SimplexCategory))).map X'_RTop).tgt_eq hEq
      rw [hc, HomotopyCategory.homMk_id]; infer_instance
    exact edge_mem_rTopEt_of_isIso (Edge.mk' _)
  | succ d ih =>
    cases d with
    | zero =>
      intro k
      exact hX'_etale_of_univ_small (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) (hV_deg1 k).1 (hV_deg1 k).2
    | succ m =>
      intro k
      by_cases hlast : k = Fin.last (m + 2)
      · subst hlast
        have hfac : SimplexCategory.const ⦋0⦌ ⦋m + 2⦌ (Fin.last (m + 2)) =
            SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) ≫
              SimplexCategory.δ (0 : Fin (m + 3)) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change Fin.last (m + 2) = (Fin.succAbove (0 : Fin (m + 3)) (Fin.last (m + 1)))
          rw [congrFun Fin.succAbove_zero (Fin.last (m + 1))]; rfl
        rw [hfac]
        exact edge_mem_rTopEt_of_compStruct
          ((simplexOpCompStruct (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)))
            (SimplexCategory.δ (0 : Fin (m + 3)))).map X'_RTop)
          (hX'_etale_of_univ_small _ (hV_faces m).2.2.1 (hV_faces m).2.2.2)
          (ih (Fin.last (m + 1)))
      · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hlast
        have hfac : SimplexCategory.const ⦋0⦌ ⦋m + 2⦌ k'.castSucc =
            SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k' ≫
              SimplexCategory.δ (Fin.last (m + 2)) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change k'.castSucc = (Fin.succAbove (Fin.last (m + 2)) k')
          rw [congrFun Fin.succAbove_last k']
        rw [hfac]
        exact edge_mem_rTopEt_of_compStruct
          ((simplexOpCompStruct (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k')
            (SimplexCategory.δ (Fin.last (m + 2)))).map X'_RTop)
          (hX'_etale_of_univ_small _ (hV_faces m).1 (hV_faces m).2.1)
          (ih k')

/-- Helper for `exists_etaleGroupoidResolution`: polymorphic Step 7 lifting an `RTop` simplicial
comparison `α_RTop : X_RTop ⟶ X'_RTop` to an augmented comparison `β : U_aug ⟶ V_aug` between any
pair of realizations, with both augmentation (`[-1]`) and degree-`0` equivalences. -/
private theorem exists_augmentedComparison_of_lift {T E : SSet.{v}}
    [T.Quasicategory] [E.Quasicategory] {j : T ⟶ E} (hj : SimplicialMap.IsFullyFaithful j)
    {X_T X'_T : SimplicialObjectIn T}
    (α_T : Edge (X := simplicialObjectCategory T)
      (functionSpaceVertexEquiv _ T X_T) (functionSpaceVertexEquiv _ T X'_T))
    (U_aug V_aug : AugmentedSimplicialObjectIn T)
    (hU_aug : IsGeometricRealization X_T U_aug)
    (hV_aug : IsGeometricRealization X'_T V_aug)
    (U_E V_E : AugmentedSimplicialObjectIn E)
    (hU_E : IsGeometricRealization (X_T ≫ j) U_E)
    (hV_E : IsResolution V_E)
    (f_E : Edge (X := augmentedSimplicialObjectCategory E)
      (functionSpaceVertexEquiv _ E U_E) (functionSpaceVertexEquiv _ E V_E))
    (e_V : letI : (simplicialObjectCategory E).Quasicategory := functorSimplicialSet_quasicategory _ _
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E (X'_T ≫ j)) ≅
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E.forget))
    (hα_compat :
      letI : (simplicialObjectCategory E).Quasicategory := functorSimplicialSet_quasicategory _ _
      letI : (simplicialObjectCategory T).Quasicategory := functorSimplicialSet_quasicategory _ _
      eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X_T)).symm ≫
        (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{v}).op).map j)).map (homMk α_T) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk (ihom_map_functionSpaceVertexEquiv j X'_T)) ≫
        e_V.hom =
        homMk ((f_E.map (forgetMap E)).ofEq
          (by dsimp only [forgetMap]; rw [functionSpaceVertexEquiv_pre,
            ← AugmentedSimplicialObjectIn.forget_eq U_E, hU_E.1])
          (by dsimp only [forgetMap]; rw [functionSpaceVertexEquiv_pre,
            ← AugmentedSimplicialObjectIn.forget_eq V_E])))
    (hfAug_iso : IsIso (homMk (f_E.map (evalAtVertex augmentedEmptyVertex.{v} E))))
    (hα_deg0_iso : IsIso (homMk (α_T.map (evalAtVertex (simplexOpVertex 0) T)))) :
    letI : (augmentedSimplicialObjectCategory T).Quasicategory := functorSimplicialSet_quasicategory _ _
    letI : (simplicialObjectCategory T).Quasicategory := functorSimplicialSet_quasicategory _ _
    ∃ (β : Edge (X := augmentedSimplicialObjectCategory T)
        (functionSpaceVertexEquiv _ T U_aug) (functionSpaceVertexEquiv _ T V_aug)),
      (SSet.mapHomotopyCategory (forgetMap T)).map (homMk β) =
        eqToHom (by
          change SSet.HomotopyCategory.mk ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T U_aug)) =
            SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T X_T)
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq U_aug, hU_aug.1]) ≫
        homMk α_T ≫
        eqToHom (by
          change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T X'_T) =
            SSet.HomotopyCategory.mk ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T V_aug))
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq V_aug, hV_aug.1]) ∧
      IsIso (homMk (β.map (evalAtVertex augmentedEmptyVertex.{v} T))) ∧
      IsIso (homMk (β.map (evalAtVertex (augmentedSimplexVertex 0) T))) := by
  have : (augmentedSimplicialObjectCategory T).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory T).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (augmentedSimplicialObjectCategory E).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let α_UV : Edge (X := simplicialObjectCategory T)
      (functionSpaceVertexEquiv _ T U_aug.forget) (functionSpaceVertexEquiv _ T V_aug.forget) :=
    α_T.ofEq (congrArg (functionSpaceVertexEquiv _ T) hU_aug.1.symm)
      (congrArg (functionSpaceVertexEquiv _ T) hV_aug.1.symm)
  obtain ⟨β, hβ_forget_edge⟩ := exists_lift_realizationComparison U_aug V_aug hU_aug.2 α_UV
  have hβ_forget : (SSet.mapHomotopyCategory (forgetMap T)).map (homMk β) =
      eqToHom (by
        change SSet.HomotopyCategory.mk ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T U_aug)) =
          SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T X_T)
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq U_aug, hU_aug.1]) ≫
      homMk α_T ≫
      eqToHom (by
        change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ T X'_T) =
          SSet.HomotopyCategory.mk ((forgetMap T).app (op ⦋0⦌) (functionSpaceVertexEquiv _ T V_aug))
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq V_aug, hV_aug.1]) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact homMk_eq_of_edge_eq_local (β.map (forgetMap T)) α_T
      (by dsimp only [forgetMap]; rw [functionSpaceVertexEquiv_pre,
        ← AugmentedSimplicialObjectIn.forget_eq U_aug, hU_aug.1])
      (by dsimp only [forgetMap]; rw [functionSpaceVertexEquiv_pre,
        ← AugmentedSimplicialObjectIn.forget_eq V_aug, hV_aug.1])
      hβ_forget_edge
  have hβ_aug_iso : IsIso (homMk (β.map (evalAtVertex augmentedEmptyVertex.{v} T))) := by
    refine isIso_realizationComparison_of_isFullyFaithful hj U_aug V_aug
      hU_aug.2 hV_aug.2 β U_E V_E hU_E.2 hV_E
      (by rw [hU_E.1, hU_aug.1]) f_E
      (eqToIso (by rw [hV_aug.1]) ≪≫ e_V) ?_ hfAug_iso
    rw [hβ_forget, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map]
    simp only [Category.assoc, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc]
    have hU_eq : SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E U_E)) =
        SSet.HomotopyCategory.mk (X := simplicialObjectCategory E) (functionSpaceVertexEquiv _ E (X_T ≫ j)) := by
      dsimp only [forgetMap]
      rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq U_E, hU_E.1]
    have hV_eq : SSet.HomotopyCategory.mk (X := simplicialObjectCategory E)
        (functionSpaceVertexEquiv _ E V_E.forget) =
        SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E V_E)) := by
      dsimp only [forgetMap]
      rw [functionSpaceVertexEquiv_pre]; rfl
    have hαc := congrArg (eqToHom hU_eq ≫ · ≫ eqToHom hV_eq) hα_compat
    have hfSimp : (SSet.mapHomotopyCategory (forgetMap E)).map (homMk f_E) =
        eqToHom (by
          change SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E U_E)) =
            SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E (X_T ≫ j))
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq U_E, hU_E.1]) ≫
        homMk ((f_E.map (forgetMap E)).ofEq
          (by
            change (forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E U_E) =
              functionSpaceVertexEquiv _ E (X_T ≫ j)
            dsimp only [forgetMap]
            rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq U_E, hU_E.1])
          (by
            change (forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E V_E) =
              functionSpaceVertexEquiv _ E V_E.forget
            dsimp only [forgetMap]
            rw [functionSpaceVertexEquiv_pre]; rfl)) ≫
        eqToHom (by
          change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ E V_E.forget) =
            SSet.HomotopyCategory.mk ((forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E V_E))
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre]; rfl) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact homMk_eq_of_edge_eq_local _ _
        (by
          change (forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E U_E) =
            functionSpaceVertexEquiv _ E (X_T ≫ j)
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre, ← AugmentedSimplicialObjectIn.forget_eq U_E, hU_E.1])
        (by
          change (forgetMap E).app (op ⦋0⦌) (functionSpaceVertexEquiv _ E V_E) =
            functionSpaceVertexEquiv _ E V_E.forget
          dsimp only [forgetMap]
          rw [functionSpaceVertexEquiv_pre]; rfl) rfl
    rw [hfSimp, ← hαc]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hβ_deg0_iso : IsIso (homMk (β.map (evalAtVertex (augmentedSimplexVertex 0) T))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, mapHomotopyCategory_evalZero_eq_forgetMap β,
      hβ_forget, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_map, eqToHom_map, SSet.mapHomotopyCategory_map_homMk]
    infer_instance
  exact ⟨β, hβ_forget, hβ_aug_iso, hβ_deg0_iso⟩

/-- Polymorphic invariance of `IsGroupoidObject` under `AreHomotopic` diagrams. -/
private theorem isGroupoidObject_of_areHomotopic {E : SSet.{v}} [E.Quasicategory]
    {U V : SimplicialObjectIn E} (h : AreHomotopic U V) (hV : IsGroupoidObject V) :
    IsGroupoidObject U := by
  intro n S T s hcov hinter
  have hU : SimplicialObjectRestriction.faceSquareDiagram U S T s hinter =
      SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{v}).op) S T s hinter ≫ U := by
    rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
  have hV' : SimplicialObjectRestriction.faceSquareDiagram V S T s hinter =
      SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{v}).op) S T s hinter ≫ V := by
    rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
  rw [hU]
  have hVlim : IsLimitDiagram
      (SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{v}).op) S T s hinter ≫ V) :=
    hV' ▸ hV n S T s hcov hinter
  exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left _)).2 hVlim

/-- Helper for `exists_etaleGroupoidResolution`: lifts a simplicial transformation
`α_RTop : X ≫ rTopEt.ι ⟶ X' ≫ rTopEt.ι` in `rTop.{u}` whose degree-`0` component is an
equivalence to an edge `α : X ⟶ X'` in `Fun(N(Δ)ᵒᵖ, RTop^ét)` whose degree-`0` component is an
equivalence in `RTop^ét`. -/
private theorem lift_simplicialEdge_to_rTopEt_of_degreeZero_equiv
    (X X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {X'_RTop : SimplicialObjectIn (rTop.{u} : SSet.{u + 2})}
    (hX'_eq : X' ≫ rTopEt.{u}.ι = X'_RTop)
    (α_RTop : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op
        (rTop.{u} : SSet.{u + 2}) (X ≫ rTopEt.{u}.ι))
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op
        (rTop.{u} : SSet.{u + 2}) X'_RTop))
    (hα_deg0_iso :
      letI : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
      IsIso (homMk (α_RTop.map (evalAtVertex (simplexOpVertex 0) (rTop.{u} : SSet.{u + 2}))))) :
    letI : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTopEt.{u}
    ∃ (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X)
                (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X')),
      (α.map ((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι)).edge = α_RTop.edge ∧
      IsIso (homMk (α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2})))) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  have : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTopEt.{u}
  let α_RTop_map : (simplexCategoryNerve.{u + 2}).op ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    uncurry (SSet.yonedaEquiv.symm α_RTop.edge)
  have hα_RTop_0 : SSet.ι₀ ≫ α_RTop_map = X ≫ rTopEt.{u}.ι := ι₀_comp_uncurry_edge α_RTop
  have hα_RTop_1 : SSet.ι₁ ≫ α_RTop_map = X' ≫ rTopEt.{u}.ι :=
    (ι₁_comp_uncurry_edge α_RTop).trans hX'_eq.symm
  have hα_RTop_deg0_map : IsIso (homMk (Edge.mk' (α_RTop_map.app (op ⦋1⦌)
      (simplexOpEdge (𝟙 (⦋0⦌ : SimplexCategory)), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) := by
    have hEdgeEq : (α_RTop.map (evalAtVertex (simplexOpVertex 0) (rTop.{u} : SSet.{u + 2}))).edge =
        α_RTop_map.app (op ⦋1⦌) (simplexOpEdge (𝟙 (⦋0⦌ : SimplexCategory)),
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, evalAtVertex,
        PointwiseIsomorphisms.evaluation, ← Category.assoc]
      have h1 : SSet.yonedaEquiv.symm α_RTop.edge ≫ lift (SSet.const (simplexOpVertex 0)) (𝟙 _) =
          lift (SSet.const (simplexOpVertex 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
            ((simplexCategoryNerve.{u + 2}).op ◁ SSet.yonedaEquiv.symm α_RTop.edge) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [h1, Category.assoc, ← uncurry_eq]
      change lift (SSet.const (simplexOpVertex 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ α_RTop_map = _
      rw [← SSet.yonedaEquiv_symm_comp]
      congr 1
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · apply SSet.opObjEquiv.injective; rw [simplexOpEdge, Equiv.apply_symm_apply]
        refine ComposableArrows.ext₁ rfl rfl ?_
        apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · rfl
    exact isIso_homMk_of_edge_eq _ _ hEdgeEq hα_deg0_iso
  obtain ⟨α_map, hα_map_ι⟩ :=
    simplicialMap_factorsThrough_rTopEt_of_degreeZero_equiv α_RTop_map
      (by rw [hα_RTop_0]; rintro _ _ ⟨x, rfl⟩; exact (X.app _ x).2)
      (by rw [hα_RTop_1]; rintro _ _ ⟨x, rfl⟩; exact (X'.app _ x).2) hα_RTop_deg0_map
  have hα_src : SSet.ι₀ ≫ α_map = X := by
    apply (cancel_mono rTopEt.{u}.ι).1
    rw [Category.assoc, hα_map_ι, hα_RTop_0]
  have hα_tgt : SSet.ι₁ ≫ α_map = X' := by
    apply (cancel_mono rTopEt.{u}.ι).1
    rw [Category.assoc, hα_map_ι, hα_RTop_1]
  let α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X)
               (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X') :=
    (Edge.mk' (SSet.yonedaEquiv (curry α_map))).ofEq
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_functionSpaceVertex_eq, uncurry_natural_left, uncurry_curry]
        have hδ : ((simplexCategoryNerve.{u + 2}).op ◁ stdSimplex.δ (1 : Fin 2)) =
            fst _ _ ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.stdSimplex.δ_one_eq_const,
              SSet.comp_const, SSet.comp_const]
        rw [hδ, Category.assoc, hα_src])
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_functionSpaceVertex_eq, uncurry_natural_left, uncurry_curry]
        have hδ : ((simplexCategoryNerve.{u + 2}).op ◁ stdSimplex.δ (0 : Fin 2)) =
            fst _ _ ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [whiskerLeft_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, SSet.stdSimplex.δ_zero_eq_const,
              SSet.comp_const, SSet.comp_const]
        rw [hδ, Category.assoc, hα_tgt])
  have hα_edge : (α.map ((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι)).edge = α_RTop.edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm
      (((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι).app (op ⦋1⦌)
        (SSet.yonedaEquiv (curry α_map))) = SSet.yonedaEquiv.symm α_RTop.edge
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_ihom_map_eq, ← Category.assoc, ← uncurry_eq, uncurry_curry,
      hα_map_ι]
  have hα_deg0_rTopEt : IsIso (homMk (α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2})))) := by
    rw [isIso_homMk_rTopEt_iff]
    have hEvEq : ((α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2}))).map
        rTopEt.{u}.ι).edge =
        (α_RTop.map (evalAtVertex (simplexOpVertex 0) (rTop.{u} : SSet.{u + 2}))).edge := by
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
      have hEv := ihom_map_comp_evalAtVertex rTopEt.{u}.ι (simplexOpVertex 0)
      have h := congrArg (fun f : (simplicialObjectCategory (rTopEt.{u} : SSet.{u + 2})) ⟶ _ ↦
        f.app (op ⦋1⦌) α.edge) hEv
      rw [← hα_edge, Edge.map_edge]
      exact h.symm
    exact isIso_homMk_of_edge_eq _ _ hEvEq.symm hα_deg0_iso
  exact ⟨α, hα_edge, hα_deg0_rTopEt⟩

/-- **Partial toward HTT Lemma 6.3.5.15 (April 9, 2017, stated on printed p. 625 / PDF p. 643,
proved on printed pp. 633–635 / PDF pp. 651–653, modulo `EtaleSheafInputs.{u}`).**
Given the Wave 3 & Wave 5 sheaf inputs `inp : EtaleSheafInputs.{u}`, for every simplicial object
`X : SimplicialObjectIn rTopEt.{u}` in `RTop^ét`, there exist a simplicial object
`X' : SimplicialObjectIn rTopEt.{u}` and a simplicial transformation `α : X ⟶ X'` in
`Fun(N(Δ)ᵒᵖ, RTop^ét)` such that:
1. `X' ≫ rTopEt.ι` is a groupoid object in `RTop = LTopᵒᵖ` (printed Clause (2)), and `X'` is also
   a groupoid object in `RTop^ét` itself;
2. the degree-`0` component `α₀ : X₀ ⟶ X'₀` is an equivalence in `RTop^ét`;
3. for every pair of geometric realizations `U_aug` of `X ≫ rTopEt.ι` and `V_aug` of `X' ≫ rTopEt.ι`
   in `RTop`, there exists an augmented comparison edge `β : U_aug ⟶ V_aug` in `Fun(N(Δ_+)ᵒᵖ, RTop)`
   extending `α ≫ (ihom _).map rTopEt.ι` whose augmentation (`[-1]`) and degree-`0` components are
   equivalences in `RTop`. -/
theorem exists_etaleGroupoidResolution
    (inp : EtaleSheafInputs.{u})
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    ∃ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X)
                (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X')),
      IsGroupoidObject (X' ≫ rTopEt.{u}.ι) ∧
      IsGroupoidObject X' ∧
      IsIso (homMk (α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2})))) ∧
      (∀ (U_aug V_aug : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
        (hU_aug : IsGeometricRealization (X ≫ rTopEt.{u}.ι) U_aug) →
        (hV_aug : IsGeometricRealization (X' ≫ rTopEt.{u}.ι) V_aug) →
        ∃ (β : Edge (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 2}
                        (rTop.{u} : SSet.{u + 2}) U_aug)
                      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 2}
                        (rTop.{u} : SSet.{u + 2}) V_aug)),
          (SSet.mapHomotopyCategory (forgetMap (rTop.{u} : SSet.{u + 2}))).map (homMk β) =
            eqToHom (by
              change SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ U_aug)) =
                SSet.HomotopyCategory.mk (((ihom _).map rTopEt.{u}.ι).app (op ⦋0⦌)
                  (functionSpaceVertexEquiv _ _ X))
              dsimp only [forgetMap]
              rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
                ← AugmentedSimplicialObjectIn.forget_eq U_aug]
              exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ _) hU_aug.1)) ≫
            (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι)).map
              (homMk α) ≫
            eqToHom (by
              change SSet.HomotopyCategory.mk (((ihom _).map rTopEt.{u}.ι).app (op ⦋0⦌)
                  (functionSpaceVertexEquiv _ _ X')) =
                SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ V_aug))
              dsimp only [forgetMap]
              rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
                ← AugmentedSimplicialObjectIn.forget_eq V_aug]
              exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ _) hV_aug.1.symm)) ∧
          IsIso (homMk (β.map (evalAtVertex augmentedEmptyVertex.{u + 2} (rTop.{u} : SSet.{u + 2})))) ∧
          IsIso (homMk (β.map (evalAtVertex (augmentedSimplexVertex 0) (rTop.{u} : SSet.{u + 2}))))) := by
  have : (lTopSheaves.{u} : SSet.{u + 2}).Quasicategory := quasicategory_lTopSheaves.{u}
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  have : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTopEt.{u}
  have : (simplicialObjectCategory (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory (rTopEt.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialObjectCategory (lTopSheaves.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (augmentedSimplicialObjectCategory (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (augmentedSimplicialObjectCategory (lTopSheaves.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Step 1: Embed `X` into `lTopSheaves.{u}` via `rTopEt.ι ≫ inp.yoneda` and form its Čech groupoid
  -- resolution `f_E : U_aug_E ⟶ V_E` inside `lTopSheaves.{u}`!
  let X_RTop : SimplicialObjectIn (rTop.{u} : SSet.{u + 2}) := X ≫ rTopEt.{u}.ι
  let U_E : SimplicialObjectIn (lTopSheaves.{u} : SSet.{u + 2}) := X_RTop ≫ inp.yoneda
  obtain ⟨U_aug_E, V_E, f_E, hU_aug_E, hV_E_grp, hV_E_cech, hf1, hf0, hAugIso_E, hDeg0Iso_E⟩ :=
    exists_generatedGroupoidResolution_of_isInfinityTopos inp.isInfinityTopos_lTopSheaves U_E
  -- Step 2: Prove `U_aug_E`'s degree-0 leg is universal (inline 6.3.5.24) and small-fibered (6.3.5.27 + 6.3.5.28(3)).
  have : FunctorToTypes.Small.{u} (SimplexCategory.rev.op ⋙ simplexCategoryNerve.{u + 2}) :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 2}).op :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  have hU_restr_colim : ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
      IsColimitDiagram ((augmentedSimplicialObjectConeEquiv _ U_aug_E) ≫
        lTopSheafRestriction.{u} hZ) :=
    fun hZ ↦ inp.preservesSmallColimits_lTopSheafRestriction hZ _ hU_aug_E.2
  have hU_edges_etale : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ (simplexCategoryNerve.{u + 2}).op,
      IsUniversalLTopSheafMorphism.{u}
        (e ≫ simplicialRightConeDiagram.app (simplexCategoryNerve.{u + 2}).op ≫
          augmentedSimplicialObjectConeEquiv _ U_aug_E) ∧
      HasEssentiallySmallLTopSheafFibers.{u}
        (e ≫ simplicialRightConeDiagram.app (simplexCategoryNerve.{u + 2}).op ≫
          augmentedSimplicialObjectConeEquiv _ U_aug_E) := by
    intro e
    have hEq : e ≫ simplicialRightConeDiagram.app (simplexCategoryNerve.{u + 2}).op ≫
        augmentedSimplicialObjectConeEquiv _ U_aug_E = (e ≫ X_RTop) ≫ inp.yoneda := by
      have hinl : simplicialRightConeDiagram.app (simplexCategoryNerve.{u + 2}).op ≫
          augmentedSimplicialObjectConeEquiv _ U_aug_E = U_aug_E.forget :=
        augmentedSimplicialObjectConeEquiv_inl U_aug_E
      rw [hinl, hU_aug_E.1, Category.assoc]
    rw [hEq]
    have heMem : (Edge.mk' (SSet.yonedaEquiv (e ≫ X_RTop))).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
      rw [Edge.mk'_edge, SSet.yonedaEquiv_comp]
      exact (X.app (op ⦋1⦌) (SSet.yonedaEquiv e)).2
    have h := inp.etale_isUniversal_and_smallFibers (Edge.mk' (SSet.yonedaEquiv (e ≫ X_RTop))) heMem
    simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using h
  have hU_leg0_univ : IsUniversalLTopSheafMorphism.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug_E) (simplexOpVertex 0)).edge) := by
    have hLegEq : SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug_E) (simplexOpVertex 0)).edge =
        colimitLeg (augmentedSimplicialObjectConeEquiv _ U_aug_E) (simplexOpVertex 0) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    rw [hLegEq]
    exact isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small
      (K := (simplexCategoryNerve.{u + 2}).op)
      (augmentedSimplicialObjectConeEquiv _ U_aug_E) hU_restr_colim
      (fun e ↦ (hU_edges_etale e).1) (simplexOpVertex 0)
  have hU_leg0_small : HasEssentiallySmallLTopSheafFibers.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug_E) (simplexOpVertex 0)).edge) := by
    refine hasEssentiallySmallLTopSheafFibers_realization_degreeZero U_aug_E hU_restr_colim
      (fun hZ c n k ↦ ?_) (fun {m n} φ ↦ ?_)
    · have hU := hU_aug_E.1
      generalize U_aug_E.forget = D at k hU ⊢
      subst hU
      exact inp.yoneda_components_essentiallySmall (X_RTop.app (op ⦋0⦌) (simplexOpVertex n)) hZ c k
    · have h : HasEssentiallySmallLTopSheafFibers.{u}
          (SSet.yonedaEquiv.symm (simplexOpEdge φ) ≫
            simplicialRightConeDiagram.app (simplexCategoryNerve.{u + 2}).op ≫
              augmentedSimplicialObjectConeEquiv _ U_aug_E) :=
        (hU_edges_etale (SSet.yonedaEquiv.symm (simplexOpEdge φ))).2
      have hinl : simplicialRightConeDiagram.app (simplexCategoryNerve.{u + 2}).op ≫
          augmentedSimplicialObjectConeEquiv _ U_aug_E = U_aug_E.forget :=
        augmentedSimplicialObjectConeEquiv_inl U_aug_E
      rw [hinl] at h
      intro Z hZ c b
      exact h hZ c b
  -- Transfer universality and small fibers from `U_aug_E` to `V_E` via naturality of `f_E` along `augLeg0`!
  let f_E_edge : Edge (functionSpaceVertexEquiv _ _ U_aug_E) (functionSpaceVertexEquiv _ _ V_E) :=
    (Edge.mk' (SSet.yonedaEquiv f_E)).ofEq
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← hf1]; exact (Equiv.apply_symm_apply _ _).symm)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← hf0]; exact (Equiv.apply_symm_apply _ _).symm)
  have hCompAt : ∀ (v : augmentedSimplicialObjectIndex.{u + 2} _⦋0⦌),
      (f_E_edge.map (evalAtVertex v (lTopSheaves.{u} : SSet.{u + 2}))).edge =
        SSet.yonedaEquiv (componentAt f_E v) := by
    intro v
    change (evalAtVertex v (lTopSheaves.{u} : SSet.{u + 2})).app (op ⦋1⦌) (SSet.yonedaEquiv f_E) =
      SSet.yonedaEquiv (f_E ≫ evalAtVertex v (lTopSheaves.{u} : SSet.{u + 2}))
    rw [SSet.yonedaEquiv_comp]
  let f0Edge : Edge (U_aug_E.app (op ⦋0⦌) (augmentedSimplexVertex 0))
      (V_E.app (op ⦋0⦌) (augmentedSimplexVertex 0)) :=
    (f_E_edge.map (evalAtVertex (augmentedSimplexVertex 0) (lTopSheaves.{u} : SSet.{u + 2}))).ofEq
      (evalAtVertex_app_functionSpaceVertexEquiv U_aug_E _)
      (evalAtVertex_app_functionSpaceVertexEquiv V_E _)
  let fAugEdge : Edge (U_aug_E.app (op ⦋0⦌) augmentedEmptyVertex.{u + 2})
      (V_E.app (op ⦋0⦌) augmentedEmptyVertex.{u + 2}) :=
    (f_E_edge.map (evalAtVertex augmentedEmptyVertex.{u + 2} (lTopSheaves.{u} : SSet.{u + 2}))).ofEq
      (evalAtVertex_app_functionSpaceVertexEquiv U_aug_E _)
      (evalAtVertex_app_functionSpaceVertexEquiv V_E _)
  have hf0_iso : IsIso (homMk f0Edge) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (componentAt f_E (augmentedSimplexVertex 0))))
      f0Edge (hCompAt (augmentedSimplexVertex 0)).symm hDeg0Iso_E
  have hfAug_iso : IsIso (homMk fAugEdge) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (componentAt f_E augmentedEmptyVertex.{u + 2})))
      fAugEdge (hCompAt augmentedEmptyVertex.{u + 2}).symm hAugIso_E
  let legUE : Edge (U_aug_E.app (op ⦋0⦌) (augmentedSimplexVertex 0))
      (U_aug_E.app (op ⦋0⦌) augmentedEmptyVertex.{u + 2}) :=
    (Edge.mk' (SSet.yonedaEquiv (augLeg0 ≫ U_aug_E))).ofEq
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]; exact congrArg (U_aug_E.app (op ⦋0⦌)) augLeg0_src)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]; exact congrArg (U_aug_E.app (op ⦋0⦌)) augLeg0_tgt)
  let legVE : Edge (V_E.app (op ⦋0⦌) (augmentedSimplexVertex 0))
      (V_E.app (op ⦋0⦌) augmentedEmptyVertex.{u + 2}) :=
    (Edge.mk' (SSet.yonedaEquiv (augLeg0 ≫ V_E))).ofEq
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]; exact congrArg (V_E.app (op ⦋0⦌)) augLeg0_src)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]; exact congrArg (V_E.app (op ⦋0⦌)) augLeg0_tgt)
  have hNatAug : homMk legUE ≫ homMk fAugEdge = homMk f0Edge ≫ homMk legVE :=
    homMk_naturality_of_functorEdge_explicit f_E_edge augLeg0 augLeg0_src augLeg0_tgt
      legUE legVE f0Edge fAugEdge rfl rfl rfl rfl
  have hV_leg0_univ : IsUniversalLTopSheafMorphism.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ V_E) (simplexOpVertex 0)).edge) := by
    have h1 := isUniversalLTopSheafMorphism_of_homotopySquare legUE legVE f0Edge fAugEdge
      hf0_iso hfAug_iso hNatAug (by
        change IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (augLeg0 ≫ U_aug_E)))
        rw [augLeg0_comp_eq U_aug_E]; exact hU_leg0_univ)
    change IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (augLeg0 ≫ V_E))) at h1
    rwa [augLeg0_comp_eq V_E] at h1
  have hV_leg0_small : HasEssentiallySmallLTopSheafFibers.{u}
      (SSet.yonedaEquiv.symm
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ V_E) (simplexOpVertex 0)).edge) := by
    have h1 : HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm legVE.edge) :=
      hasEssentiallySmallLTopSheafFibers_of_homotopySquare legUE legVE f0Edge fAugEdge
        hf0_iso hfAug_iso hNatAug (by
          change HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (augLeg0 ≫ U_aug_E)))
          rw [augLeg0_comp_eq U_aug_E]; exact hU_leg0_small)
    change HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (augLeg0 ≫ V_E))) at h1
    rwa [augLeg0_comp_eq V_E] at h1
  -- Step 3: Čech induction proves every `V_E(n)` lies in `essImageProperty inp.yoneda` AND all
  -- Čech face edges (`const 0`, `const 1`, `δ_{m+2}`, `δ_0`) are universal and small-fibered!
  have hV0_ess : essImageProperty inp.yoneda
      (SSet.HomotopyCategory.mk (V_E.forget.app (op ⦋0⦌) (simplexOpVertex 0))) := by
    refine ⟨X_RTop.app (op ⦋0⦌) (simplexOpVertex 0), ⟨?_⟩⟩
    exact eqToIso (by
        change SSet.HomotopyCategory.mk (U_E.app (op ⦋0⦌) (simplexOpVertex 0)) =
          SSet.HomotopyCategory.mk (U_aug_E.app (op ⦋0⦌) (augmentedSimplexVertex 0))
        rw [augmentedSimplexVertex_zero_app U_aug_E, hU_aug_E.1]) ≪≫
      asIso (homMk ((f_E_edge.map (evalAtVertex (augmentedSimplexVertex 0)
        (lTopSheaves.{u} : SSet.{u + 2}))).ofEq
        (evalAtVertex_app_functionSpaceVertexEquiv _ _) (evalAtVertex_app_functionSpaceVertexEquiv _ _))) ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk (augmentedSimplexVertex_zero_app V_E))
  obtain ⟨hV_ess, hV_deg1, hV_faces⟩ :=
    cechDegrees_representable_and_universal_smallFibers inp V_E hV_E_grp.2 hV_E_cech
      hV0_ess hV_leg0_univ hV_leg0_small
  -- Step 4: Lift `V_E.forget` and `f_E ≫ forgetMap` along fully faithful `inp.yoneda` into `rTop.{u}`!
  have hAllEss : ∀ v : (simplexCategoryNerve.{u + 2}).op _⦋0⦌,
      essImageProperty inp.yoneda (SSet.HomotopyCategory.mk (V_E.forget.app (op ⦋0⦌) v)) := by
    intro v
    obtain ⟨n, rfl⟩ := exists_simplexOpVertex_eq v
    exact hV_ess n
  let f_E_simp : Edge (functionSpaceVertexEquiv _ _ (X_RTop ≫ inp.yoneda))
      (functionSpaceVertexEquiv _ _ V_E.forget) :=
    (f_E_edge.map (forgetMap (lTopSheaves.{u} : SSet.{u + 2}))).ofEq
      (by dsimp only [forgetMap]; rw [functionSpaceVertexEquiv_pre,
        ← AugmentedSimplicialObjectIn.forget_eq U_aug_E, hU_aug_E.1])
      (by dsimp only [forgetMap]; rw [functionSpaceVertexEquiv_pre,
        ← AugmentedSimplicialObjectIn.forget_eq V_E])
  obtain ⟨X'_RTop, α_RTop, e_V, hAreHom_V, hα_compat, hα_iso_iff⟩ :=
    exists_lift_arrow_of_essImage_isFullyFaithful inp.yoneda_isFullyFaithful
      X_RTop V_E.forget hAllEss f_E_simp
  -- Step 5: Prove every vertex edge `X'_RTop(const ⦋0⦌ ⦋n⦌ k) : X'_n ⟶ X'_0` lies in `rTopEt.{u}`!
  have hVertexEtale : ∀ (n : ℕ) (k : Fin (n + 1)),
      (X'_RTop.app (op ⦋1⦌) (simplexOpEdge (SimplexCategory.const ⦋0⦌ ⦋n⦌ k))) ∈
        rTopEt.{u}.obj (op ⦋1⦌) :=
    vertexEdges_mem_rTopEt_of_cech_univ_small inp X'_RTop V_E e_V hV_deg1 hV_faces
  -- Step 6: Lift `X'_RTop` and `α_RTop` strictly into `rTopEt.{u}` via Section 1!
  obtain ⟨X', hX'_eq⟩ := simplicialObject_factorsThrough_rTopEt_of_vertex_edges X'_RTop hVertexEtale
  have hα_deg0_iso : IsIso (homMk (α_RTop.map (evalAtVertex (simplexOpVertex 0)
      (rTop.{u} : SSet.{u + 2})))) := by
    rw [hα_iso_iff (simplexOpVertex 0)]
    have hEqEdge : (f_E_simp.map (evalAtVertex (simplexOpVertex 0)
        (lTopSheaves.{u} : SSet.{u + 2}))).edge =
        (f_E_edge.map (evalAtVertex (augmentedSimplexVertex 0)
        (lTopSheaves.{u} : SSet.{u + 2}))).edge := by
      change (evalAtVertex (simplexOpVertex 0) (lTopSheaves.{u} : SSet.{u + 2})).app (op ⦋1⦌)
        ((forgetMap (lTopSheaves.{u} : SSet.{u + 2})).app (op ⦋1⦌) f_E_edge.edge) =
        (evalAtVertex (augmentedSimplexVertex 0) (lTopSheaves.{u} : SSet.{u + 2})).app (op ⦋1⦌) f_E_edge.edge
      exact congrArg (fun f : (augmentedSimplicialObjectCategory (lTopSheaves.{u} : SSet.{u + 2})) ⟶ _ ↦
        f.app (op ⦋1⦌) f_E_edge.edge) (forgetMap_comp_evalZero (lTopSheaves.{u} : SSet.{u + 2}))
    exact isIso_homMk_of_edge_eq f0Edge _ hEqEdge.symm hf0_iso
  -- Lift `α_RTop` to `rTopEt.{u}` via `lift_simplicialEdge_to_rTopEt_of_degreeZero_equiv`!
  obtain ⟨α, hα_edge, hα_deg0_rTopEt⟩ :=
    lift_simplicialEdge_to_rTopEt_of_degreeZero_equiv X X' hX'_eq α_RTop hα_deg0_iso
  -- Reflect `IsGroupoidObject (X' ≫ rTopEt.ι)` in `RTop` (printed Clause (2)) and `IsGroupoidObject X'`
  -- in `RTop^ét` from `V_E.forget` along `hAreHom_V`, `inp.yoneda`, and `rTopEt.ι`!
  have hX'_grp_rTop : IsGroupoidObject (X' ≫ rTopEt.{u}.ι) :=
    hX'_eq ▸ isGroupoidObject_of_comp_isFullyFaithful inp.yoneda_isFullyFaithful X'_RTop
      (isGroupoidObject_of_areHomotopic hAreHom_V hV_E_grp.2)
  have hX'_grp : IsGroupoidObject X' :=
    isGroupoidObject_of_comp_rTopEt_ι X' hX'_grp_rTop
  refine ⟨X', α, hX'_grp_rTop, hX'_grp, hα_deg0_rTopEt, fun U_aug V_aug hU_aug hV_aug ↦ ?_⟩
  -- Step 7: Lift `α_RTop` to an augmented comparison `β : U_aug ⟶ V_aug` in `rTop` via our
  -- polymorphic helper `exists_augmentedComparison_of_lift`!
  obtain ⟨β, hβ_forget, hβ_aug_iso, hβ_deg0_iso⟩ :=
    exists_augmentedComparison_of_lift inp.yoneda_isFullyFaithful α_RTop U_aug V_aug
      hU_aug ⟨hV_aug.1.trans hX'_eq, hV_aug.2⟩ U_aug_E V_E hU_aug_E hV_E_grp.1 f_E_edge e_V
      hα_compat (isIso_homMk_of_edge_eq fAugEdge _ rfl hfAug_iso) hα_deg0_iso
  have hβ_forget_α : (SSet.mapHomotopyCategory (forgetMap (rTop.{u} : SSet.{u + 2}))).map (homMk β) =
      eqToHom (by
        change SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ U_aug)) =
          SSet.HomotopyCategory.mk (((ihom _).map rTopEt.{u}.ι).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ _ X))
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
          ← AugmentedSimplicialObjectIn.forget_eq U_aug]
        exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ _) hU_aug.1)) ≫
      (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι)).map
        (homMk α) ≫
      eqToHom (by
        change SSet.HomotopyCategory.mk (((ihom _).map rTopEt.{u}.ι).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ _ X')) =
          SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ V_aug))
        dsimp only [forgetMap]
        rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
          ← AugmentedSimplicialObjectIn.forget_eq V_aug]
        exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ _) hV_aug.1.symm)) := by
    rw [hβ_forget, SSet.mapHomotopyCategory_map_homMk]
    have hαEq := homMk_eq_of_edge_eq_local α_RTop
      (α.map ((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι))
      (ihom_map_functionSpaceVertexEquiv _ _).symm
      (by rw [ihom_map_functionSpaceVertexEquiv, hX'_eq]) hα_edge.symm
    rw [hαEq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact ⟨β, hβ_forget_α, hβ_aug_iso, hβ_deg0_iso⟩

end

end HigherToposTheory.EtaleGroupoidResolution
