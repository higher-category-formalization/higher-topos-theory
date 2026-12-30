module

public import HigherToposTheory.Chapter7.BandedGerbeBaseChange

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.HomotopyGroupFunctors
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

/-!
# Coherent slice-pullback homotopies and arrow-level banding invariance

This module proves pullback invariance of the slice endomorphism `inducedSliceEndOfBanding`
across equivalent arrow-category pullback squares in `Fun(Δ¹, X)` (honoring Hub `#3662` even
when `π₁(Map_X(S, Y), h)` is nontrivial), providing the well-defined `#3662` arrow-level
identity-band predicate for HTT Lemma 7.2.2.25.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_eq boundaryLastVertex
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.BandedGerbeArrowInvariance

noncomputable section

/-! ## Section 4: Coherent slice-pullback homotopies and arrow-level banding invariance -/

section ArrowIdentityBandInvariance

private theorem comp_arrowEndpoint {K C : SSet.{u}}
    (f : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    f ≫ arrowEndpoint C i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ uncurry f := by
  rw [← curry_uncurry f, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
  rfl

private theorem swapCylinder_comp_arrowEndpoint {K X : SSet.{u}}
    (g : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X) (i : Fin 2) :
    SliceClassification.swapCylinder g ≫ arrowEndpoint X i =
      uncurry (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ g) := by
  dsimp only [SliceClassification.swapCylinder]
  rw [comp_arrowEndpoint, uncurry_curry, uncurry_natural_left, ← Category.assoc]
  congr 1

private theorem delta_comp_curry_snd {K X : SSet.{u}} {m n : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (g : (Δ[n] : SSet.{u}) ⟶ X) :
    f ≫ curry (snd K (Δ[n] : SSet.{u}) ≫ g) = curry (snd K (Δ[m] : SSet.{u}) ≫ f ≫ g) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
    Category.assoc]

private theorem ihom_map_comp_arrowEndpoint {A B : SSet.{u}} (f : A ⟶ B) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowEndpoint B i = arrowEndpoint A i ≫ f := by
  rw [comp_arrowEndpoint,
    show arrowEndpoint A i = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj A) ≫ arrowEndpoint A i from
      (Category.id_comp _).symm,
    comp_arrowEndpoint, Category.assoc, ← uncurry_natural_right, Category.id_comp]

private theorem swapFamily_comp_arrowEndpoint {K C : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C) (i : Fin 2) :
    SliceClassification.swapFamily e ≫ arrowEndpoint C i =
      (functionSpaceVertexEquiv K C).symm (SSet.yonedaEquiv
        ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e)) := by
  apply (functionSpaceVertexEquiv K C).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change curry (fst K (Δ[0] : SSet.{u}) ≫ SliceClassification.swapFamily e ≫ arrowEndpoint C i) =
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, comp_arrowEndpoint]
  dsimp only [SliceClassification.swapFamily]
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1

set_option maxHeartbeats 400000 in
/-- **Composition law for `canonicalSphereHomotopyGroupTotalMap` in `hX`:**
if `homMk e₀ ≫ homMk e₁ = homMk e₂`, then `canonicalSphereHomotopyGroupTotalMap` composes
strictly on any pointwise-limit arrow cones `Q₀, Q₁, Q₂`. -/
theorem canonicalSphereHomotopyGroupTotalMap_comp {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {x y z : X _⦋0⦌}
    {e₀ : Edge x y} {e₁ : Edge y z} {e₂ : Edge x z}
    (hcomp : homMk e₀ ≫ homMk e₁ = homMk e₂)
    (piX : SphereHomotopyGroupData hX m x)
    (piY : SphereHomotopyGroupData hX m y)
    (piZ : SphereHomotopyGroupData hX m z)
    {Q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₀ : simplicialJoinInr _ _ ≫ Q₀ = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e₀))
    (hlim₀₀ : IsLimitDiagram (Q₀ ≫ arrowEndpoint X 0))
    (hlim₀₁ : IsLimitDiagram (Q₀ ≫ arrowEndpoint X 1))
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e₁))
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e₂))
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    canonicalSphereHomotopyGroupTotalMap hX piX piY hQ₀ hlim₀₀ hlim₀₁ ≫
        canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₁ hlim₁₀ hlim₁₁ =
      canonicalSphereHomotopyGroupTotalMap hX piX piZ hQ₂ hlim₂₀ hlim₂₁ := by
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm c.simplex
  let g : ((ihom (Δ[2] : SSet.{u + 1})).obj X) _⦋0⦌ :=
    functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X σ
  have : (Δ[2] : SSet.{u + 1}).Quasicategory := inferInstance
  let k := boundaryLastVertex (m + 1)
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily (m + 1) k g
  obtain ⟨q, κ, hκ, hlim_q, τ, -, hτ_conn, ht_trunc⟩ := hb
  have hq : simplicialJoinInr _ _ ≫ q = SSet.const g := hκ.inr_comp_target
  have hlim_pt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) : IsLimitDiagram (q ≫ evalAtVertex a X) := by
    have hEx : ∀ v : (Δ[2] : SSet.{u + 1}) _⦋0⦌,
        ∃ c' : simplicialLeftCone (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X,
          simplicialLeftConeDiagram.app _ ≫ c' =
            (simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex v X ∧
          IsLimitDiagram c' := fun v ↦
      hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[m + 1 + 1] : SSet.{u + 1})
        ((simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex v X)
    exact (isLimitDiagram_functor_iff q hEx).1 hlim_q a
  have hq_pt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
      simplicialJoinInr _ _ ≫ q ≫ evalAtVertex a X =
        SSet.const ((evalAtVertex a X).app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hloc_pt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt a τ (hq_pt a)).edge) := by
    let F := evalAtVertex a X
    let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    have hσ₁ : IsNConnective (connectivityDegreeOfInt (0 + 1))
        ((cotensorEdgeAt a τ (hq_pt a)).map (simplicialOvercategoryProjection _)) := by
      refine (isNConnective_iff_of_edge_eq ?_ _).1 (hτ_conn a)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection F g) (op ⦋1⦌))
        τ.edge).symm
    have ht' : IsTruncatedObject 0 (sliceValueAt a t) := by
      dsimp only [sliceValueAt]
      rw [← overcategoryVertex_overVertexEdgeStruct g t, pointSliceMap_overcategoryVertex]
      exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 (ht_trunc a)
    exact (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨ht', fun _ hz ↦ hX.connectivityAmbient.isIso_nativePrecomposition_overcategory _ hσ₁ hz⟩
  let v0 : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v1 : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let v2 : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
  have hσ_face (j : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ j ≫ σ) = X.δ j c.simplex := by
    dsimp only [σ]
    exact (stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm c.simplex) j).trans
      (congrArg (X.δ j) (Equiv.apply_symm_apply _ _))
  have hσ_v0 : (evalAtVertex v0 X).app (op ⦋0⦌) g = x := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₀.edge := by
      apply SSet.yonedaEquiv.injective; rw [hσ_face 2, Equiv.apply_symm_apply, c.d₂]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (2 : Fin 3) = SSet.const v0 := by
      rw [SSet.const_comp]; rfl
    have h3 := congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv u)
      (by rw [← h2, Category.assoc, h1, ← stdSimplex.δ_one_eq_const,
        e₀.δ_one_yonedaEquiv_symm] :
        (SSet.const v0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ σ = SSet.yonedaEquiv.symm x)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h3
  have hσ_v1 : (evalAtVertex v1 X).app (op ⦋0⦌) g = y := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₀.edge := by
      apply SSet.yonedaEquiv.injective; rw [hσ_face 2, Equiv.apply_symm_apply, c.d₂]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (2 : Fin 3) = SSet.const v1 := by
      rw [SSet.const_comp]; rfl
    have h3 := congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv u)
      (by rw [← h2, Category.assoc, h1, ← stdSimplex.δ_zero_eq_const,
        e₀.δ_zero_yonedaEquiv_symm] :
        (SSet.const v1 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ σ = SSet.yonedaEquiv.symm y)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h3
  have hσ_v2 : (evalAtVertex v2 X).app (op ⦋0⦌) g = z := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁.edge := by
      apply SSet.yonedaEquiv.injective; rw [hσ_face 0, Equiv.apply_symm_apply, c.d₀]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (0 : Fin 3) = SSet.const v2 := by
      rw [SSet.const_comp]; rfl
    have h3 := congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv u)
      (by rw [← h2, Category.assoc, h1, ← stdSimplex.δ_zero_eq_const,
        e₁.δ_zero_yonedaEquiv_symm] :
        (SSet.const v2 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ σ = SSet.yonedaEquiv.symm z)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h3
  let f2 : Edge v0 v1 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let f0 : Edge v1 v2 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let f1 : Edge v0 v2 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  have hf_comp : homMk f2 ≫ homMk f0 = homMk f1 :=
    HomotopyCategory.homMk_comp_homMk ⟨SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u + 1})), rfl, rfl, rfl⟩
  have hEdge_f (j : Fin 3) {a b : (Δ[2] : SSet.{u + 1}) _⦋0⦌} (fj : Edge a b)
      (hfj : SSet.yonedaEquiv.symm fj.edge = stdSimplex.δ j)
      {u w : X _⦋0⦌} (ej : Edge u w) (hej : X.δ j c.simplex = ej.edge) :
      ej.edge = (fj.map ((functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm g)).edge := by
    rw [Equiv.symm_apply_apply, Edge.map_edge]
    have h1 := hσ_face j
    rw [← hfj, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at h1
    exact hej.symm.trans h1.symm
  have hQ_f {a b : (Δ[2] : SSet.{u + 1}) _⦋0⦌} (fj : Edge a b)
      {u w : X _⦋0⦌} (ej : Edge u w)
      (he : ej.edge = (fj.map ((functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm g)).edge) :
      simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm fj.edge)).app X =
        SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge ej) := by
    rw [← Category.assoc, hq, SSet.const_comp, BandedGerbeEMAdapter.pre_edge_app_eq_arrowVertexOfEdge,
      LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq,
      LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq, he]
  have hlim_f {a b : (Δ[2] : SSet.{u + 1}) _⦋0⦌} (fj : Edge a b) (i : Fin 2) :
      IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm fj.edge)).app X) ≫
        arrowEndpoint X i) := by
    rw [Category.assoc, BandedGerbeEMAdapter.pre_edge_comp_arrowEndpoint fj i]
    exact hlim_pt (![a, b] i)
  have he_f2 := hEdge_f 2 f2 (Equiv.symm_apply_apply _ _) e₀ c.d₂
  have he_f0 := hEdge_f 0 f0 (Equiv.symm_apply_apply _ _) e₁ c.d₀
  have he_f1 := hEdge_f 1 f1 (Equiv.symm_apply_apply _ _) e₂ c.d₁
  let pi0 := BandedGerbeEMAdapter.castSphereHomotopyGroupData hσ_v0.symm piX
  let pi1 := BandedGerbeEMAdapter.castSphereHomotopyGroupData hσ_v1.symm piY
  let pi2 := BandedGerbeEMAdapter.castSphereHomotopyGroupData hσ_v2.symm piZ
  let e2' := e₀.ofEq hσ_v0.symm hσ_v1.symm
  let e0' := e₁.ofEq hσ_v1.symm hσ_v2.symm
  let e1' := e₂.ofEq hσ_v0.symm hσ_v2.symm
  have hTot2 := BandedGerbeEMAdapter.family_eval_totalMap hX hq τ f2 (hlim_pt v0) (hlim_pt v1)
    (hq_pt v0) (hq_pt v1) (hloc_pt v0) (hloc_pt v1) pi0 pi1 e2' he_f2
    (hQ_f f2 e2' he_f2) (hlim_f f2 0) (hlim_f f2 1)
  have hTot0 := BandedGerbeEMAdapter.family_eval_totalMap hX hq τ f0 (hlim_pt v1) (hlim_pt v2)
    (hq_pt v1) (hq_pt v2) (hloc_pt v1) (hloc_pt v2) pi1 pi2 e0' he_f0
    (hQ_f f0 e0' he_f0) (hlim_f f0 0) (hlim_f f0 1)
  have hTot1 := BandedGerbeEMAdapter.family_eval_totalMap hX hq τ f1 (hlim_pt v0) (hlim_pt v2)
    (hq_pt v0) (hq_pt v2) (hloc_pt v0) (hloc_pt v2) pi0 pi2 e1' he_f1
    (hQ_f f1 e1' he_f1) (hlim_f f1 0) (hlim_f f1 1)
  have hCast2 := BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_castBase hX
    hσ_v0.symm hσ_v1.symm piX piY
    (hQ_f f2 e₀ he_f2) (hQ_f f2 e2' he_f2) (hlim_f f2 0) (hlim_f f2 1)
  have hCast0 := BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_castBase hX
    hσ_v1.symm hσ_v2.symm piY piZ
    (hQ_f f0 e₁ he_f0) (hQ_f f0 e0' he_f0) (hlim_f f0 0) (hlim_f f0 1)
  have hCast1 := BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_castBase hX
    hσ_v0.symm hσ_v2.symm piX piZ
    (hQ_f f1 e₂ he_f1) (hQ_f f1 e1' he_f1) (hlim_f f1 0) (hlim_f f1 1)
  have hEq01 :
      canonicalSphereHomotopyGroupTotalMap hX pi0 pi1 (hQ_f f2 e2' he_f2) (hlim_f f2 0) (hlim_f f2 1) ≫
      canonicalSphereHomotopyGroupTotalMap hX pi1 pi2 (hQ_f f0 e0' he_f0) (hlim_f f0 0) (hlim_f f0 1) =
      canonicalSphereHomotopyGroupTotalMap hX pi0 pi2 (hQ_f f1 e1' he_f1) (hlim_f f1 0) (hlim_f f1 1) := by
    rw [hTot2, hTot0, hTot1]
    let Ft : (Δ[2] : SSet.{u + 1}) ⟶ X := (functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm
      ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)
    have hFt_comp : homMk (f2.map Ft) ≫ homMk (f0.map Ft) = homMk (f1.map Ft) := by
      have h := congrArg (SSet.mapHomotopyCategory Ft).map hf_comp
      rwa [CategoryTheory.Functor.map_comp] at h
    have hCancel1 :
        homotopyCategoryMap
            (simplicialOvercategoryProjection
              (SSet.const ((evalAtVertex v1 X).app (op ⦋0⦌) g)))
            (BandedGerbeEMAdapter.truncationComparisonIso (hq_pt v1) (hlim_pt v1) pi1.hq pi1.hlim
              (boundaryLastVertex (m + 1)) (cotensorEdgeAt v1 τ (hq_pt v1)) pi1.τ
              (hloc_pt v1) pi1.hτ).hom ≫
          homotopyCategoryMap
            (simplicialOvercategoryProjection
              (SSet.const ((evalAtVertex v1 X).app (op ⦋0⦌) g)))
            (BandedGerbeEMAdapter.truncationComparisonIso (hq_pt v1) (hlim_pt v1) pi1.hq pi1.hlim
              (boundaryLastVertex (m + 1)) (cotensorEdgeAt v1 τ (hq_pt v1)) pi1.τ
              (hloc_pt v1) pi1.hτ).inv = 𝟙 _ := by
      rw [← homotopyCategoryMap_comp, Iso.hom_inv_id]
      exact CategoryTheory.Functor.map_id _ _
    simp only [Category.assoc, reassoc_of% hCancel1, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl]
    rw [← Category.assoc (homMk (f2.map Ft)), hFt_comp]
  have hUnCast :
      canonicalSphereHomotopyGroupTotalMap hX piX piY (hQ_f f2 e₀ he_f2) (hlim_f f2 0) (hlim_f f2 1) ≫
      canonicalSphereHomotopyGroupTotalMap hX piY piZ (hQ_f f0 e₁ he_f0) (hlim_f f0 0) (hlim_f f0 1) =
      canonicalSphereHomotopyGroupTotalMap hX piX piZ (hQ_f f1 e₂ he_f1) (hlim_f f1 0) (hlim_f f1 1) := by
    rw [hCast2, hCast0, hCast1] at hEq01
    have hCancel {a₁ a₂ b₁ b₂ c₁ c₂ : X.HomotopyCategory}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
        (u : a₁ ⟶ b₁) (v : b₁ ⟶ c₁) (w : a₁ ⟶ c₁)
        (h : (eqToHom ha.symm ≫ u ≫ eqToHom hb) ≫ (eqToHom hb.symm ≫ v ≫ eqToHom hc) =
          eqToHom ha.symm ≫ w ≫ eqToHom hc) :
        u ≫ v = w := by
      subst ha hb hc
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
    exact hCancel
      (congrArg HomotopyCategory.mk (BandedGerbeEMAdapter.castSphereHomotopyGroupData_proj hσ_v0.symm piX)).symm
      (congrArg HomotopyCategory.mk (BandedGerbeEMAdapter.castSphereHomotopyGroupData_proj hσ_v1.symm piY)).symm
      (congrArg HomotopyCategory.mk (BandedGerbeEMAdapter.castSphereHomotopyGroupData_proj hσ_v2.symm piZ)).symm
      _ _ _ hEq01
  rw [BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_eq_of_cone hX piX piY
      hQ₀ hlim₀₀ hlim₀₁ (hQ_f f2 e₀ he_f2) (hlim_f f2 0) (hlim_f f2 1),
    BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_eq_of_cone hX piY piZ
      hQ₁ hlim₁₀ hlim₁₁ (hQ_f f0 e₁ he_f0) (hlim_f f0 0) (hlim_f f0 1),
    BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_eq_of_cone hX piX piZ
      hQ₂ hlim₂₀ hlim₂₁ (hQ_f f1 e₂ he_f1) (hlim_f f1 0) (hlim_f f1 1)]
  exact hUnCast

/-- The arrow-category pullback edge `Ph.functor g_slice ⟶ g_slice` in `Fun(Δ¹, X)`. -/
@[expose] def slicePullbackArrowEdge {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {h : Edge S Y}
    (Ph : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge))
    (v : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    Edge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (Ph.functor.app (op ⦋0⦌) v))
      ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) v) :=
  Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge v ≫ Ph.square))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge v =
          SSet.yonedaEquiv.symm v ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, stdSimplex.δ_one_eq_const]
      rw [h0, Category.assoc, Ph.square_zero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge v =
          SSet.yonedaEquiv.symm v ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, stdSimplex.δ_zero_eq_const]
      rw [h1, Category.assoc, Ph.square_one, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

set_option maxHeartbeats 400000 in
/-- Helper for `exists_slicePullback_homotopy_of_compStruct`: constructs the `2`-simplex
`t : Δ[2] ⟶ Fun(Δ¹, Fun(X_{/Y}, X))` realizing `σ : id_S ≫ h₂ = h₁` and its `0 → 1` cylinder
`f₀₁_fib : X_{/Y} ⊗ Δ[1] ⟶ FibS`. -/
private theorem exists_slicePullback_homotopy_triangle {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y : X _⦋0⦌} {h₁ h₂ : Edge S Y}
    (σ : Edge.CompStruct (Edge.id S) h₂ h₁)
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge)) :
    let K := simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let X_K := (ihom K).obj X
    let E_arr := (ihom (Δ[1] : SSet.{u + 1})).obj X_K
    let FibS := pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
    ∃ (t : (Δ[2] : SSet.{u + 1}) ⟶ E_arr)
      (f₀₁_fib : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ FibS),
      stdSimplex.δ (1 : Fin 3) ≫ t = curry (SliceClassification.swapCylinder Ph₁.square) ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = curry (SliceClassification.swapCylinder Ph₂.square) ∧
      t ≫ arrowEndpoint X_K 1 =
        curry (snd K (Δ[2] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm σ.simplex) ∧
      f₀₁_fib ≫ pullback.fst _ _ =
        SliceClassification.swapCylinder (uncurry (stdSimplex.δ (2 : Fin 3) ≫ t)) ∧
      SSet.ι₀ ≫ f₀₁_fib = Ph₁.functor ≫ overcategoryToFixedTargetArrowFiber (SSet.const S) ∧
      SSet.ι₁ ≫ f₀₁_fib = Ph₂.functor ≫ overcategoryToFixedTargetArrowFiber (SSet.const S) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let K := simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let X_K := (ihom K).obj X
  let : X_K.Quasicategory := functorSimplicialSet_quasicategory K X
  let E_arr := (ihom (Δ[1] : SSet.{u + 1})).obj X_K
  let p : E_arr ⟶ X_K := arrowEndpoint X_K 1
  let e₁ : (Δ[1] : SSet.{u + 1}) ⟶ E_arr := curry (SliceClassification.swapCylinder Ph₁.square)
  let e₂ : (Δ[1] : SSet.{u + 1}) ⟶ E_arr := curry (SliceClassification.swapCylinder Ph₂.square)
  have hEdgeProj (h : Edge S Y)
      (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge)) :
      curry (SliceClassification.swapCylinder P.square) ≫ p =
        curry (snd K (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm h.edge) := by
    have hcomp : curry (SliceClassification.swapCylinder P.square) ≫ p =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          SliceClassification.swapCylinder P.square := by
      dsimp only [p]
      rw [comp_arrowEndpoint, uncurry_curry]
    rw [hcomp]
    apply uncurry_injective
    rw [uncurry_curry]
    have h1 : uncurry (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ SliceClassification.swapCylinder P.square) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (K ⊗ Δ[1])) ≫
          uncurry P.square := by
      dsimp only [SliceClassification.swapCylinder]
      rw [← curry_natural_left, uncurry_curry, ← Category.assoc]
      congr 1
    rw [h1, ← comp_arrowEndpoint, P.square_target]
  have hEndOne (h : Edge S Y)
      (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge)) :
      stdSimplex.δ (0 : Fin 2) ≫ curry (SliceClassification.swapCylinder P.square) =
        curry (fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          SliceClassification.swapFamily (overcategoryArrow (SSet.const Y))) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hfac : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) =
        fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hfac, Category.assoc, SliceClassification.const_swapCylinder]
    have hι₁ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ P.square =
        overcategoryArrow (SSet.const Y) := P.square_one
    rw [hι₁]
  have hEndZero (h : Edge S Y)
      (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge)) :
      stdSimplex.δ (1 : Fin 2) ≫ curry (SliceClassification.swapCylinder P.square) =
        curry (fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          SliceClassification.swapFamily (P.functor ≫ overcategoryArrow (SSet.const S))) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hfac : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) =
        fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hfac, Category.assoc, SliceClassification.const_swapCylinder]
    have hι₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ P.square =
        P.functor ≫ overcategoryArrow (SSet.const S) := P.square_zero
    rw [hι₀]
  have he₂_cart : IsCartesianEdge p e₂ := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    dsimp only [e₂]
    rw [uncurry_curry]
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun k ↦ ?_
    rw [SliceClassification.swapCylinder_comp_evaluation]
    exact Ph₂.isPullbackSquare_objectSquare k
  let b : (Δ[2] : SSet.{u + 1}) ⟶ X_K :=
    curry (snd K (Δ[2] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm σ.simplex)
  have hb₁ : stdSimplex.δ (1 : Fin 3) ≫ b = e₁ ≫ p := by
    rw [hEdgeProj h₁ Ph₁]
    dsimp only [b]
    rw [delta_comp_curry_snd]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₁]
  have hb₀ : stdSimplex.δ (0 : Fin 3) ≫ b = e₂ ≫ p := by
    rw [hEdgeProj h₂ Ph₂]
    dsimp only [b]
    rw [delta_comp_curry_snd]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₀]
  obtain ⟨t, ht₁, ht₀, htp⟩ :=
    exists_triangle_of_cartesian_last he₂_cart ((hEndOne h₁ Ph₁).trans (hEndOne h₂ Ph₂).symm)
      b hb₁ hb₀
  let e₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ E_arr := stdSimplex.δ (2 : Fin 3) ≫ t
  let f₀₁_arr : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SliceClassification.swapCylinder (uncurry e₀₁)
  have hf₀₁_target : f₀₁_arr ≫ arrowEndpoint X 1 = SSet.const S := by
    have h3 : stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint X_K 1 =
        curry (snd K (Δ[1] : SSet.{u + 1}) ≫ (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X)) := by
      rw [htp]
      dsimp only [b]
      rw [delta_comp_curry_snd]
      congr 2
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, σ.d₂, Edge.id_edge,
        ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) S, stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
    have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        uncurry (stdSimplex.δ (2 : Fin 3) ≫ t) =
        curry (snd K (Δ[1] : SSet.{u + 1}) ≫ (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X)) :=
      (comp_arrowEndpoint (stdSimplex.δ (2 : Fin 3) ≫ t) 1).symm.trans
        ((Category.assoc (stdSimplex.δ (2 : Fin 3)) t (arrowEndpoint X_K 1)).trans h3)
    calc
      f₀₁_arr ≫ arrowEndpoint X 1 =
          uncurry (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
            uncurry (stdSimplex.δ (2 : Fin 3) ≫ t)) :=
        swapCylinder_comp_arrowEndpoint (uncurry e₀₁) 1
      _ = uncurry (curry (snd K (Δ[1] : SSet.{u + 1}) ≫ (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X))) :=
        congrArg uncurry h2
      _ = SSet.const S := by rw [uncurry_curry, SSet.comp_const]
  let FibS := pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let f₀₁_fib : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ FibS :=
    pullback.lift f₀₁_arr (stdSimplex.isTerminalObj₀.from _)
      (by rw [hf₀₁_target, SSet.comp_const])
  have hf₀₁_zero : SSet.ι₀ ≫ f₀₁_fib =
      Ph₁.functor ≫ overcategoryToFixedTargetArrowFiber (SSet.const S) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      have hι : overcategoryToFixedTargetArrowFiber (SSet.const S) ≫ pullback.fst _ _ =
          overcategoryArrow (SSet.const S) := rfl
      rw [hι]
      change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          SliceClassification.swapCylinder (uncurry e₀₁) = _
      rw [SliceClassification.const_swapCylinder]
      have h0 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          uncurry e₀₁ =
          SliceClassification.swapFamily (Ph₁.functor ≫ overcategoryArrow (SSet.const S)) := by
        have hδ : stdSimplex.δ (1 : Fin 2) ≫ e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ e₁ := by
          dsimp only [e₀₁, e₁]
          rw [← ht₁, ← Category.assoc, ← Category.assoc]
          congr 1
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          ext i; fin_cases i; rfl
        have h := congrArg uncurry (hδ.trans (hEndZero h₁ Ph₁))
        rw [uncurry_natural_left, uncurry_curry] at h
        have hfac : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) =
            fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
              lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [hfac, Category.assoc] at h
        have hsec : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
            fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) = 𝟙 _ := lift_fst _ _
        have h' := congrArg (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫ ·) h
        simpa only [← Category.assoc, hsec, Category.id_comp] using h'
      rw [h0, SliceClassification.swapFamily_swapFamily]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hf₀₁_one : SSet.ι₁ ≫ f₀₁_fib =
      Ph₂.functor ≫ overcategoryToFixedTargetArrowFiber (SSet.const S) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      have hι : overcategoryToFixedTargetArrowFiber (SSet.const S) ≫ pullback.fst _ _ =
          overcategoryArrow (SSet.const S) := rfl
      rw [hι]
      change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
          SliceClassification.swapCylinder (uncurry e₀₁) = _
      rw [SliceClassification.const_swapCylinder]
      have h1 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
          uncurry e₀₁ =
          SliceClassification.swapFamily (Ph₂.functor ≫ overcategoryArrow (SSet.const S)) := by
        have hδ : stdSimplex.δ (0 : Fin 2) ≫ e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ e₂ := by
          dsimp only [e₀₁]
          rw [← ht₀, ← Category.assoc, ← Category.assoc]
          congr 1
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          ext i; fin_cases i; rfl
        have h := congrArg uncurry (hδ.trans (hEndZero h₂ Ph₂))
        rw [uncurry_natural_left, uncurry_curry] at h
        have hfac : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) =
            fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
              lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [hfac, Category.assoc] at h
        have hsec : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
            fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) = 𝟙 _ := lift_fst _ _
        have h' := congrArg (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫ ·) h
        simpa only [← Category.assoc, hsec, Category.id_comp] using h'
      rw [h1, SliceClassification.swapFamily_swapFamily]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨t, f₀₁_fib, ht₁, ht₀, htp, pullback.lift_fst _ _ _, hf₀₁_zero, hf₀₁_one⟩

/-- An endomorphism of `Δ[1]` fixing both endpoints is the identity. -/
private theorem eq_id_interval_of_endpoints {f : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]}
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2)) :
    f = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  · have h0' := congrArg (fun u ↦ stdSimplex.objEquiv (SSet.yonedaEquiv u)) h0
    rw [stdSimplex.yonedaEquiv_δ_comp] at h0'
    exact congrArg (fun u : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ (u.toOrderHom 0).val) h0'
  · have h1' := congrArg (fun u ↦ stdSimplex.objEquiv (SSet.yonedaEquiv u)) h1
    rw [stdSimplex.yonedaEquiv_δ_comp] at h1'
    exact congrArg (fun u : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ (u.toOrderHom 0).val) h1'

/-- Any edge in `ArrowsOver h` from an `ofSource h` vertex to an `ofTarget h` vertex projects to
`𝟙 Δ[1]` along `ArrowsOver.toInterval h`. -/
private theorem arrowsOver_edge_toInterval {X : SSet.{u + 1}} [X.Quasicategory] {S Y : X _⦋0⦌}
    (h : Edge S Y)
    {x : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {y : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (c : Edge ((ArrowsOver.ofSource h).app (op ⦋0⦌) x) ((ArrowsOver.ofTarget h).app (op ⦋0⦌) y)) :
    SSet.yonedaEquiv.symm c.edge ≫ ArrowsOver.toInterval h = 𝟙 (Δ[1] : SSet.{u + 1}) :=
  eq_id_interval_of_endpoints
    (by
      rw [← Category.assoc, c.δ_one_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc, ArrowsOver.ofSource_toInterval, SSet.comp_const, stdSimplex.δ_one_eq_const])
    (by
      rw [← Category.assoc, c.δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc, ArrowsOver.ofTarget_toInterval, SSet.comp_const, stdSimplex.δ_zero_eq_const])

/-- `SSet.yonedaEquiv.symm (Edge.id S).edge = SSet.const S`. -/
private theorem yonedaEquiv_symm_edge_id {X : SSet.{u + 1}} (S : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id S).edge = SSet.const S := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) S,
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

set_option maxHeartbeats 300000 in
/-- Diagonal composition in `ArrowsOver (Edge.id S)` for any edge `u` in `FibS`:
mapping `u` into `ArrowsOver (Edge.id S)` at `0` and composing with `idArrowOverId S x₂`
equals the diagonal lift `(u ≫ fst, 𝟙 Δ[1])`. -/
private theorem diag_comp_idArrowOverId {X : SSet.{u + 1}} [X.Quasicategory] (S : X _⦋0⦌)
    (x₁ x₂ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (u : Edge ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) x₁)
      ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) x₂)) :
    let FibS := pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let j0 : FibS ⟶ ArrowsOver (Edge.id S) :=
      pullback.lift (pullback.fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (by
          rw [pullback.condition, SSet.comp_const, SSet.const_comp]
          congr 1
          have h0 : (SSet.yonedaEquiv.symm (Edge.id S).edge).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = S := by
            have h1 := congrArg SSet.yonedaEquiv ((Edge.id S).δ_one_yonedaEquiv_symm)
            rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
              Equiv.apply_symm_apply] at h1
            exact h1
          exact h0.symm)
    let hj0 : overcategoryToFixedTargetArrowFiber (SSet.const S) ≫ j0 =
        ArrowsOver.ofSource (Edge.id S) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        exact (ArrowsOver.ofSource_toArrow (Edge.id S)).symm
      · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
        exact (ArrowsOver.ofSource_toInterval (Edge.id S)).symm
    let diag : Edge ((ArrowsOver.ofSource (Edge.id S)).app (op ⦋0⦌) x₁)
        ((ArrowsOver.ofTarget (Edge.id S)).app (op ⦋0⦌) x₂) :=
      Edge.mk (SSet.yonedaEquiv (pullback.lift
          (SSet.yonedaEquiv.symm u.edge ≫ pullback.fst _ _) (𝟙 (Δ[1] : SSet.{u + 1}))
          (by
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, Category.id_comp,
              yonedaEquiv_symm_edge_id])))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, u.δ_one_yonedaEquiv_symm,
              ← SSet.yonedaEquiv_symm_comp, Category.assoc]
            change SSet.yonedaEquiv.symm x₁ ≫ overcategoryArrow (SSet.const S) = _
            rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
            exact congrArg (SSet.yonedaEquiv.symm x₁ ≫ ·) (ArrowsOver.ofSource_toArrow (Edge.id S)).symm
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const,
              ← SSet.yonedaEquiv_symm_comp, Category.assoc]
            change _ = SSet.yonedaEquiv.symm x₁ ≫
              ArrowsOver.ofSource (Edge.id S) ≫ ArrowsOver.toInterval (Edge.id S)
            rw [ArrowsOver.ofSource_toInterval, SSet.comp_const])
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, u.δ_zero_yonedaEquiv_symm,
              ← SSet.yonedaEquiv_symm_comp, Category.assoc]
            change SSet.yonedaEquiv.symm x₂ ≫ overcategoryArrow (SSet.const S) = _
            rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
            exact congrArg (SSet.yonedaEquiv.symm x₂ ≫ ·) (ArrowsOver.ofTarget_toArrow (Edge.id S)).symm
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const,
              ← SSet.yonedaEquiv_symm_comp, Category.assoc]
            change _ = SSet.yonedaEquiv.symm x₂ ≫
              ArrowsOver.ofTarget (Edge.id S) ≫ ArrowsOver.toInterval (Edge.id S)
            rw [ArrowsOver.ofTarget_toInterval, SSet.comp_const])
    homMk ((u.map j0).ofEq
      (ConcreteCategory.congr_hom (congr_app hj0 (op ⦋0⦌)) x₁)
      (ConcreteCategory.congr_hom (congr_app hj0 (op ⦋0⦌)) x₂)) ≫
      homMk (idArrowOverId S x₂) = homMk diag := by
  intro FibS j0 hj0 diag
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOver (Edge.id S) :=
    pullback.lift (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge ≫ pullback.fst _ _)
      (stdSimplex.σ (0 : Fin 2))
      (by
        rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          SSet.comp_const, yonedaEquiv_symm_edge_id, SSet.comp_const])
  have hcomp : Edge.CompStruct
      ((u.map j0).ofEq
        (ConcreteCategory.congr_hom (congr_app hj0 (op ⦋0⦌)) x₁)
        (ConcreteCategory.congr_hom (congr_app hj0 (op ⦋0⦌)) x₂))
      (idArrowOverId S x₂)
      diag := by
    refine Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        have hσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        rw [hσ, Category.id_comp]
        change SSet.yonedaEquiv.symm u.edge ≫ pullback.fst _ _ =
          SSet.yonedaEquiv.symm (u.map j0).edge ≫ pullback.fst _ _
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd]
        have hσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        rw [hσ]
        change _ = SSet.yonedaEquiv.symm (u.map j0).edge ≫ pullback.snd _ _
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd, SSet.comp_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        have hσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
            stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        rw [hσ, Category.assoc, ← Category.assoc (stdSimplex.δ 0), u.δ_zero_yonedaEquiv_symm]
        have hId : SSet.yonedaEquiv.symm (idArrowOverId S x₂).edge ≫
            pullback.fst _ _ = SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) x₂) := by
          have h := idArrowOverId_map_toArrow S x₂
          rw [Edge.map_edge] at h
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h, Edge.id_edge,
            ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) _, stdSimplex.yonedaEquiv_σ_comp,
            SSet.yonedaEquiv_const]
        rw [hId, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
        change stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm x₂ ≫ overcategoryArrow (SSet.const S) = _
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd]
        have hσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        rw [hσ]
        exact (arrowsOver_edge_toInterval (Edge.id S) (idArrowOverId S x₂)).symm
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ)) =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
          (SSet.yonedaEquiv.symm u.edge ≫ pullback.fst _ _) (𝟙 (Δ[1] : SSet.{u + 1})) _))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
        have hσ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext i; fin_cases i <;> rfl
        rw [hσ, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        ext i; fin_cases i <;> rfl
  exact SSet.HomotopyCategory.homMk_comp_homMk hcomp

/-- Quasicategory structure on the fixed-target arrow fiber `pullback (arrowEndpoint X 1) (const S)`. -/
private theorem fibSQuasicategory {X : SSet.{u + 1}} [X.Quasicategory] (S : X _⦋0⦌) :
    (pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (pullback.snd (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (SSet.innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((SSet.innerFibration_iff _).1 inferInstance))
  exact SSet.quasicategory_of_innerFibration
    (pullback.snd (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))

set_option maxHeartbeats 800000 in
/-- Pointwise vertex identification for `exists_slicePullback_homotopy_of_compStruct`: given the
`2`-simplex `t`, cylinder `f₀₁_fib`, and lifted homotopy edge `H_edge` in `Fun(X_{/Y}, X_{/S})`,
each vertex evaluation `H'(v)` represents `(compIso σ P_id Ph₂ Ph₁ v).inv ≫ (P_id.idIso _).hom`. -/
private theorem homMk_slicePullback_homotopy_vertex {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y : X _⦋0⦌} {h₁ h₂ : Edge S Y}
    (σ : Edge.CompStruct (Edge.id S) h₂ h₁)
    (P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge))
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge))
    (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
      ((ihom (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj X))
    (f₀₁_fib : simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (ht₁ : stdSimplex.δ (1 : Fin 3) ≫ t = curry (SliceClassification.swapCylinder Ph₁.square))
    (ht₀ : stdSimplex.δ (0 : Fin 3) ≫ t = curry (SliceClassification.swapCylinder Ph₂.square))
    (htp : t ≫ arrowEndpoint ((ihom (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj X) 1 =
      curry (snd _ (Δ[2] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm σ.simplex))
    (hf₀₁_fst : f₀₁_fib ≫ pullback.fst _ _ =
      SliceClassification.swapCylinder (uncurry (stdSimplex.δ (2 : Fin 3) ≫ t)))
    (H_edge : Edge
      (functionSpaceVertexEquiv (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) Ph₁.functor)
      (functionSpaceVertexEquiv (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) Ph₂.functor))
    (E_fib : Edge
      (((ihom (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
        (overcategoryToFixedTargetArrowFiber (SSet.const S))).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) Ph₁.functor))
      (((ihom (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
        (overcategoryToFixedTargetArrowFiber (SSet.const S))).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) Ph₂.functor)))
    (hE_fib : E_fib.edge = SSet.yonedaEquiv (curry f₀₁_fib))
    (hH_map :
      letI := fibSQuasicategory S
      letI := functorSimplicialSet_quasicategory
        (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      homMk (H_edge.map
        ((ihom (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
          (overcategoryToFixedTargetArrowFiber (SSet.const S)))) =
        homMk E_fib)
    (H' : simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hH'_eq : H' = SliceClassification.swapFamily (SSet.yonedaEquiv.symm H_edge.edge))
    (v : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (h0 : H' ≫ arrowEndpoint _ 0 = Ph₁.functor)
    (h1 : H' ≫ arrowEndpoint _ 1 = Ph₂.functor) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk ((arrowVertexEdge (H'.app (op ⦋0⦌) v)).ofEq
      (ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) v)
      (ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) v)) =
    (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
      (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom := by
  let hH0 := h0
  let hH1 := h1
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let K := simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let X_S := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let X_K := (ihom K).obj X
  let E_arr := (ihom (Δ[1] : SSet.{u + 1})).obj X_K
  let FibS := pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : FibS.Quasicategory := fibSQuasicategory S
  let ιS : X_S ⟶ FibS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let : ((ihom K).obj X_S).Quasicategory := functorSimplicialSet_quasicategory K X_S
  let : ((ihom K).obj FibS).Quasicategory := functorSimplicialSet_quasicategory K FibS
  let e₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ E_arr := stdSimplex.δ (2 : Fin 3) ≫ t
  let f₀₁_arr : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SliceClassification.swapCylinder (uncurry e₀₁)
  let v₁ : ((ihom K).obj X_S) _⦋0⦌ := functionSpaceVertexEquiv K X_S Ph₁.functor
  let v₂ : ((ihom K).obj X_S) _⦋0⦌ := functionSpaceVertexEquiv K X_S Ph₂.functor
  have hv_map (F : K ⟶ X_S) :
      ((ihom K).map ιS).app (op ⦋0⦌) (functionSpaceVertexEquiv K X_S F) =
        functionSpaceVertexEquiv K FibS (F ≫ ιS) := by
    apply (functionSpaceVertexEquiv K FibS).symm.injective
    rw [Equiv.symm_apply_apply]
    change lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (SSet.yonedaEquiv.symm (((ihom K).map ιS).app (op ⦋0⦌)
          (functionSpaceVertexEquiv K X_S F))) = F ≫ ιS
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, ← Category.assoc]
    have hF : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K X_S F)) = F :=
      (functionSpaceVertexEquiv K X_S).symm_apply_apply F
    rw [hF]
  have hH_map' : homMk (H_edge.map ((ihom K).map ιS)) = homMk E_fib := hH_map
  -- Lift `t` evaluated at `v` into `ArrowsOverTriangle σ` and compare with `compIso`.
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle σ) :=
    (SSet.innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((SSet.innerFibration_iff _).1 inferInstance))
  let : (ArrowsOverTriangle σ).Quasicategory :=
    SSet.quasicategory_of_innerFibration (ArrowsOverTriangle.toTriangle σ)
  let t_v : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    t ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex v X)
  have ht_v_base : t_v ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm σ.simplex := by
    dsimp only [t_v]
    rw [Category.assoc, ihom_map_comp_arrowEndpoint, ← Category.assoc, htp,
      comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp]
  let t_tri : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOverTriangle σ :=
    pullback.lift t_v (𝟙 (Δ[2] : SSet.{u + 1})) (by rw [ht_v_base, Category.id_comp])
  -- Check the three faces of `t_tri`.
  have hFace₀ : stdSimplex.δ (0 : Fin 3) ≫ t_tri =
      SSet.yonedaEquiv.symm (Ph₂.overEdge v).edge ≫ ArrowsOverTriangle.ofEdge₁₂ σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofEdge₁₂_toArrow,
        Ph₂.yonedaEquiv_symm_overEdge, Category.assoc, SlicePullback.overMap, pullback.lift_fst]
      dsimp only [t_v]
      rw [← Category.assoc (stdSimplex.δ 0) t, ht₀]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, SliceClassification.swapCylinder_comp_evaluation]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toTriangle, ← Category.assoc, Ph₂.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, Category.assoc,
        ← Category.assoc (pullback.lift _ _ _)]
      have hsnd : pullback.lift Ph₂.square (snd K (Δ[1] : SSet.{u + 1})) Ph₂.square_target ≫
          ArrowsOver.toInterval h₂ = snd K (Δ[1] : SSet.{u + 1}) := pullback.lift_snd _ _ _
      rw [hsnd, ← Category.assoc]
      have h1 : IntervalCorrespondence.intervalEdge v ≫ snd K (Δ[1] : SSet.{u + 1}) = 𝟙 _ :=
        lift_snd _ _
      rw [h1, Category.id_comp]
  have hFace₁ : stdSimplex.δ (1 : Fin 3) ≫ t_tri =
      SSet.yonedaEquiv.symm (Ph₁.overEdge v).edge ≫ ArrowsOverTriangle.ofEdge₀₂ σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofEdge₀₂_toArrow,
        Ph₁.yonedaEquiv_symm_overEdge, Category.assoc, SlicePullback.overMap, pullback.lift_fst]
      dsimp only [t_v]
      rw [← Category.assoc (stdSimplex.δ 1) t, ht₁]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, SliceClassification.swapCylinder_comp_evaluation]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toTriangle, ← Category.assoc, Ph₁.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, Category.assoc,
        ← Category.assoc (pullback.lift _ _ _)]
      have hsnd : pullback.lift Ph₁.square (snd K (Δ[1] : SSet.{u + 1})) Ph₁.square_target ≫
          ArrowsOver.toInterval h₁ = snd K (Δ[1] : SSet.{u + 1}) := pullback.lift_snd _ _ _
      rw [hsnd, ← Category.assoc]
      have h1 : IntervalCorrespondence.intervalEdge v ≫ snd K (Δ[1] : SSet.{u + 1}) = 𝟙 _ :=
        lift_snd _ _
      rw [h1, Category.id_comp]
  -- Evaluate `hH_map` at vertex `v` to relate `arrowVertexEdge (H'.app (op ⦋0⦌) v)` to `δ 2 ≫ t_tri`.
  let eHv : Edge (Ph₁.functor.app (op ⦋0⦌) v) (Ph₂.functor.app (op ⦋0⦌) v) :=
    (arrowVertexEdge (H'.app (op ⦋0⦌) v)).ofEq
      (ConcreteCategory.congr_hom (congr_app hH0 (op ⦋0⦌)) v)
      (ConcreteCategory.congr_hom (congr_app hH1 (op ⦋0⦌)) v)
  have heHv_eq_eval : eHv.edge = (H_edge.map (evalAtVertex v X_S)).edge := by
    change (arrowVertexEdge (H'.app (op ⦋0⦌) v)).edge = _
    rw [hH'_eq, arrowVertexEdge_edge_eq, Edge.map_edge]
    have h2 := SliceClassification.swapFamily_app (SSet.yonedaEquiv.symm H_edge.edge) v
    rw [h2]
    have h3 : (arrowVertexEquiv X_S)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) X_S
          (SSet.yonedaEquiv.symm H_edge.edge ≫ evalAtVertex v X_S)) =
        SSet.yonedaEquiv.symm H_edge.edge ≫ evalAtVertex v X_S := by
      dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
      change uncurry' ((SSet.unitHomEquiv _).symm (SSet.unitHomEquiv _ (curry' _))) = _
      rw [Equiv.symm_apply_apply, uncurry'_curry']
    rw [h3, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have heFib_v_eq : (E_fib.map (evalAtVertex v FibS)).edge =
      SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge v ≫ f₀₁_fib) := by
    rw [Edge.map_edge, hE_fib, ← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry]
  -- Compare `eHv.map ιS` with `E_fib.map (evalAtVertex v FibS)` in `h(FibS)`.
  have hFib_hom : homMk ((eHv.map ιS).ofEq rfl rfl) =
      homMk ((E_fib.map (evalAtVertex v FibS)).ofEq
        (by
          change (evalAtVertex v FibS).app (op ⦋0⦌) (((ihom K).map ιS).app (op ⦋0⦌) v₁) = _
          rw [hv_map, evalAtVertex_app_functionSpaceVertexEquiv]; rfl)
        (by
          change (evalAtVertex v FibS).app (op ⦋0⦌) (((ihom K).map ιS).app (op ⦋0⦌) v₂) = _
          rw [hv_map, evalAtVertex_app_functionSpaceVertexEquiv]; rfl)) := by
    have h := congrArg (SSet.mapHomotopyCategory (evalAtVertex v FibS)).map hH_map'
    have hcomm : (ihom K).map ιS ≫ evalAtVertex v FibS = evalAtVertex v X_S ≫ ιS :=
      ihom_map_comp_evalAtVertex v ιS
    -- Transport `h` along `hcomm` and `heHv_eq_eval`.
    have h1 : (SSet.mapHomotopyCategory (evalAtVertex v FibS)).map
        (homMk (H_edge.map ((ihom K).map ιS))) =
        homMk ((H_edge.map ((ihom K).map ιS)).map (evalAtVertex v FibS)) := rfl
    have h2 : (SSet.mapHomotopyCategory (evalAtVertex v FibS)).map (homMk E_fib) =
        homMk (E_fib.map (evalAtVertex v FibS)) := rfl
    rw [h1, h2] at h
    have hEqEdge : ((H_edge.map ((ihom K).map ιS)).map (evalAtVertex v FibS)).edge =
        (eHv.map ιS).edge := by
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, heHv_eq_eval, Edge.map_edge]
      exact ConcreteCategory.congr_hom (congr_app hcomm (op ⦋1⦌)) H_edge.edge
    have hKey2 {a a' b b' : FibS _⦋0⦌} (ha : a = a') (hb : b = b')
        {u : Edge a b} {v' : Edge a b} (huv : homMk u = homMk v')
        {u' : Edge a' b'} (hu : u.edge = u'.edge) :
        homMk u' = homMk (v'.ofEq ha hb) := by
      subst ha hb
      rw [show v'.ofEq rfl rfl = v' from Edge.ext rfl, ← Edge.ext hu]
      exact huv
    exact hKey2 _ _ h hEqEdge
  -- Map `hFib_hom` into `ArrowsOver (Edge.id S)` over `0 → 1` via the diagonal map `e ↦ (e, 𝟙 Δ[1])`,
  -- and compare via the explicit `2`-simplex `(σ₁ e, σ₀)` with `ofSource(eHv) ≫ idArrowOverId (Ph₂ v)`.
  let j0 : FibS ⟶ ArrowsOver (Edge.id S) :=
    pullback.lift (pullback.fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      (by
        rw [pullback.condition, SSet.comp_const, SSet.const_comp]
        congr 1
        have h0 : (SSet.yonedaEquiv.symm (Edge.id S).edge).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = S := by
          have h1 := congrArg SSet.yonedaEquiv ((Edge.id S).δ_one_yonedaEquiv_symm)
          rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
            Equiv.apply_symm_apply] at h1
          exact h1
        exact h0.symm)
  have hj0_ofSource : ιS ≫ j0 = ArrowsOver.ofSource (Edge.id S) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact (ArrowsOver.ofSource_toArrow (Edge.id S)).symm
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
      exact (ArrowsOver.ofSource_toInterval (Edge.id S)).symm
  have hDiag_eq := diag_comp_idArrowOverId S (Ph₁.functor.app (op ⦋0⦌) v) (Ph₂.functor.app (op ⦋0⦌) v)
  -- Now compare `stdSimplex.δ 2 ≫ t_tri` with `diag (E_fib @ v)` and use `hFib_hom` + `hDiag_eq`!
  let uE := (E_fib.map (evalAtVertex v FibS)).ofEq
    (by
      change (evalAtVertex v FibS).app (op ⦋0⦌) (((ihom K).map ιS).app (op ⦋0⦌) v₁) = _
      rw [hv_map, evalAtVertex_app_functionSpaceVertexEquiv])
    (by
      change (evalAtVertex v FibS).app (op ⦋0⦌) (((ihom K).map ιS).app (op ⦋0⦌) v₂) = _
      rw [hv_map, evalAtVertex_app_functionSpaceVertexEquiv])
  have hFace₂_eq : stdSimplex.δ (2 : Fin 3) ≫ t_tri =
      pullback.lift (SSet.yonedaEquiv.symm uE.edge ≫ pullback.fst _ _) (𝟙 (Δ[1] : SSet.{u + 1}))
        (by
          rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, Category.id_comp,
            yonedaEquiv_symm_edge_id]) ≫
        ArrowsOverTriangle.ofEdge₀₁ σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofEdge₀₁_toArrow,
        pullback.lift_fst]
      have huE : SSet.yonedaEquiv.symm uE.edge ≫ pullback.fst _ _ =
          IntervalCorrespondence.intervalEdge v ≫ f₀₁_arr := by
        change SSet.yonedaEquiv.symm (E_fib.map (evalAtVertex v FibS)).edge ≫ pullback.fst _ _ = _
        rw [heFib_v_eq, Equiv.symm_apply_apply, Category.assoc, hf₀₁_fst]
      rw [huE]
      dsimp only [t_v, f₀₁_arr, e₀₁]
      rw [← Category.assoc]
      apply uncurry_injective
      rw [uncurry_natural_right, comp_evalAtVertex, SliceClassification.swapCylinder,
        ← curry_natural_left, uncurry_curry, ← Category.assoc]
      refine congrArg (· ≫ uncurry (uncurry (stdSimplex.δ (2 : Fin 3) ≫ t))) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
        dsimp only [IntervalCorrespondence.intervalEdge]
        rw [lift_fst, SSet.comp_const]
      · rw [lift_snd, Category.assoc, lift_snd]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.id_comp, Category.assoc, lift_fst, CartesianMonoidalCategory.whiskerLeft_fst]
        · rw [Category.id_comp, Category.assoc, lift_snd, ← Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
          dsimp only [IntervalCorrespondence.intervalEdge]
          rw [lift_snd, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₁_toTriangle, ← Category.assoc]
      change stdSimplex.δ (2 : Fin 3) =
        (pullback.lift _ (𝟙 (Δ[1] : SSet.{u + 1})) _ ≫ pullback.snd _ _) ≫ stdSimplex.δ (2 : Fin 3)
      rw [pullback.lift_snd, Category.id_comp]
  -- Assemble the triangle equation in `h(ArrowsOverTriangle σ)`!
  let diagU : Edge ((ArrowsOver.ofSource (Edge.id S)).app (op ⦋0⦌) (Ph₁.functor.app (op ⦋0⦌) v))
      ((ArrowsOver.ofTarget (Edge.id S)).app (op ⦋0⦌) (Ph₂.functor.app (op ⦋0⦌) v)) :=
    Edge.mk (SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm uE.edge ≫ pullback.fst _ _) (𝟙 (Δ[1] : SSet.{u + 1}))
      (by
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, Category.id_comp,
          yonedaEquiv_symm_edge_id])))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, uE.δ_one_yonedaEquiv_symm,
            ← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
            ← Category.assoc _ Ph₁.functor, SSet.yonedaEquiv_symm_comp]
          change SSet.yonedaEquiv.symm (Ph₁.functor.app (op ⦋0⦌) v) ≫
              overcategoryArrow (SSet.const S) = _
          conv_rhs => rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
          exact congrArg (SSet.yonedaEquiv.symm (Ph₁.functor.app (op ⦋0⦌) v) ≫ ·)
            (ArrowsOver.ofSource_toArrow (Edge.id S)).symm
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const,
            ← SSet.yonedaEquiv_symm_comp, Category.assoc]
          change _ = SSet.yonedaEquiv.symm (Ph₁.functor.app (op ⦋0⦌) v) ≫
            ArrowsOver.ofSource (Edge.id S) ≫ ArrowsOver.toInterval (Edge.id S)
          rw [ArrowsOver.ofSource_toInterval, SSet.comp_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, uE.δ_zero_yonedaEquiv_symm,
            ← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
            ← Category.assoc _ Ph₂.functor, SSet.yonedaEquiv_symm_comp]
          change SSet.yonedaEquiv.symm (Ph₂.functor.app (op ⦋0⦌) v) ≫
              overcategoryArrow (SSet.const S) = _
          conv_rhs => rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
          exact congrArg (SSet.yonedaEquiv.symm (Ph₂.functor.app (op ⦋0⦌) v) ≫ ·)
            (ArrowsOver.ofTarget_toArrow (Edge.id S)).symm
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const,
            ← SSet.yonedaEquiv_symm_comp, Category.assoc]
          change _ = SSet.yonedaEquiv.symm (Ph₂.functor.app (op ⦋0⦌) v) ≫
            ArrowsOver.ofTarget (Edge.id S) ≫ ArrowsOver.toInterval (Edge.id S)
          rw [ArrowsOver.ofTarget_toInterval, SSet.comp_const])
  have hTri_eq :
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ σ) (homMk eHv) ≫
        ArrowsOverTriangle.map₀₁ σ (homMk (idArrowOverId S (Ph₂.functor.app (op ⦋0⦌) v))) ≫
        ArrowsOverTriangle.map₁₂ σ (homMk (Ph₂.overEdge v)) =
      ArrowsOverTriangle.map₀₂ σ (homMk (Ph₁.overEdge v)) := by
    have h1 : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (homMk eHv) ≫
        homMk (idArrowOverId S (Ph₂.functor.app (op ⦋0⦌) v)) = homMk diagU := by
      have hsrc : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (homMk eHv) =
          homMk (((eHv.map ιS).ofEq rfl rfl |>.map j0).ofEq
            (ConcreteCategory.congr_hom (congr_app hj0_ofSource (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hj0_ofSource (op ⦋0⦌)) _)) := by
        rw [homotopyCategoryMap_homMk]
        apply congrArg homMk; apply Edge.ext
        change ((ArrowsOver.ofSource (Edge.id S)).app (op ⦋1⦌)) eHv.edge =
          ((ιS ≫ j0).app (op ⦋1⦌)) eHv.edge
        rw [hj0_ofSource]
      rw [hsrc]
      have hj0_eq : homMk (((eHv.map ιS).ofEq rfl rfl |>.map j0).ofEq
            (ConcreteCategory.congr_hom (congr_app hj0_ofSource (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hj0_ofSource (op ⦋0⦌)) _)) =
          homMk ((uE.map j0).ofEq
            (ConcreteCategory.congr_hom (congr_app hj0_ofSource (op ⦋0⦌)) _)
            (ConcreteCategory.congr_hom (congr_app hj0_ofSource (op ⦋0⦌)) _)) := by
        have hm := congrArg (homotopyCategoryMap j0) hFib_hom
        rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at hm
        have hKey {a₁ a₂ b₁ b₂ : (ArrowsOver (Edge.id S)) _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
            {f₁ f₂ : Edge a₁ b₁} (h : homMk f₁ = homMk f₂) :
            homMk (f₁.ofEq ha hb) = homMk (f₂.ofEq ha hb) := by
          subst ha hb
          rw [show f₁.ofEq rfl rfl = f₁ from Edge.ext rfl, show f₂.ofEq rfl rfl = f₂ from Edge.ext rfl]
          exact h
        exact hKey _ _ hm
      rw [hj0_eq]
      exact hDiag_eq uE
    have hmap := congrArg (ArrowsOverTriangle.map₀₁ σ) h1
    rw [ArrowsOverTriangle.map₀₁_comp_ofSource] at hmap
    rw [← Category.assoc, hmap]
    -- Now `map₀₁ (diag uE) ≫ map₁₂ (Ph₂.overEdge v) = map₀₂ (Ph₁.overEdge v)` via `t_tri`!
    let e01 : Edge ((ArrowsOverTriangle.ofVertex₀ σ).app (op ⦋0⦌) (Ph₁.functor.app (op ⦋0⦌) v))
        ((ArrowsOverTriangle.ofVertex₁ σ).app (op ⦋0⦌) (Ph₂.functor.app (op ⦋0⦌) v)) :=
      (diagU.map (ArrowsOverTriangle.ofEdge₀₁ σ)).ofEq
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ σ) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ σ) (op ⦋0⦌)) _)
    let e12 : Edge ((ArrowsOverTriangle.ofVertex₁ σ).app (op ⦋0⦌) (Ph₂.functor.app (op ⦋0⦌) v))
        ((ArrowsOverTriangle.ofVertex₂ σ).app (op ⦋0⦌) v) :=
      ((Ph₂.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ σ)).ofEq
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ σ) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ σ) (op ⦋0⦌)) _)
    let e02 : Edge ((ArrowsOverTriangle.ofVertex₀ σ).app (op ⦋0⦌) (Ph₁.functor.app (op ⦋0⦌) v))
        ((ArrowsOverTriangle.ofVertex₂ σ).app (op ⦋0⦌) v) :=
      ((Ph₁.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ σ)).ofEq
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
    have he01 : ArrowsOverTriangle.map₀₁ σ (homMk diagU) = homMk e01 := by
      dsimp only [e01, ArrowsOverTriangle.map₀₁]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    have he12 : ArrowsOverTriangle.map₁₂ σ (homMk (Ph₂.overEdge v)) = homMk e12 := by
      dsimp only [e12, ArrowsOverTriangle.map₁₂]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    have he02 : ArrowsOverTriangle.map₀₂ σ (homMk (Ph₁.overEdge v)) = homMk e02 := by
      dsimp only [e02, ArrowsOverTriangle.map₀₂]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    change ArrowsOverTriangle.map₀₁ σ (homMk diagU) ≫
        ArrowsOverTriangle.map₁₂ σ (homMk (Ph₂.overEdge v)) =
      ArrowsOverTriangle.map₀₂ σ (homMk (Ph₁.overEdge v))
    rw [he01, he12, he02]
    have hcomp : Edge.CompStruct e01 e12 e02 := by
      refine Edge.CompStruct.mk (SSet.yonedaEquiv t_tri) ?_ ?_ ?_
      · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace₂_eq]
        change SSet.yonedaEquiv (_ ≫ ArrowsOverTriangle.ofEdge₀₁ σ) =
          ((ArrowsOverTriangle.ofEdge₀₁ σ).app (op ⦋1⦌)) diagU.edge
        rw [SSet.yonedaEquiv_comp]; rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace₀]
        change SSet.yonedaEquiv (_ ≫ ArrowsOverTriangle.ofEdge₁₂ σ) =
          ((ArrowsOverTriangle.ofEdge₁₂ σ).app (op ⦋1⦌)) (Ph₂.overEdge v).edge
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace₁]
        change SSet.yonedaEquiv (_ ≫ ArrowsOverTriangle.ofEdge₀₂ σ) =
          ((ArrowsOverTriangle.ofEdge₀₂ σ).app (op ⦋1⦌)) (Ph₁.overEdge v).edge
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact SSet.HomotopyCategory.homMk_comp_homMk hcomp
  -- Deduce `homMk eHv = (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫ (P_id.idIso (Ph₂ v)).hom`!
  have hId_inv : homMk (idArrowOverId S (Ph₂.functor.app (op ⦋0⦌) v)) =
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))
        (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).inv ≫
        homMk (P_id.overEdge (Ph₂.functor.app (op ⦋0⦌) v)) :=
    (P_id.idIso_inv_comp_overEdge (Ph₂.functor.app (op ⦋0⦌) v)).symm
  rw [hId_inv, ArrowsOverTriangle.map₀₁_comp_ofSource,
    Category.assoc, ← SlicePullback.compIso_hom_spec σ P_id Ph₂ Ph₁ v,
    ← Category.assoc, ← Category.assoc, ← homotopyCategoryMap_comp, ← homotopyCategoryMap_comp] at hTri_eq
  let e1 : Edge ((ArrowsOverTriangle.ofVertex₀ σ).app (op ⦋0⦌) (Ph₁.functor.app (op ⦋0⦌) v))
      ((ArrowsOverTriangle.ofVertex₂ σ).app (op ⦋0⦌) v) :=
    ((Ph₁.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ σ)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
  have he1_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle σ) (SSet.yonedaEquiv.symm e1.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm ((Ph₁.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ σ)).edge ≫
        ArrowsOverTriangle.toArrow σ)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, Ph₁.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Ph₁.isCartesianEdge_square v
  have hB := (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle σ)
      e1 he1_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle σ _ _)).comp
    (ArrowsOverTriangle.bijective_map_ofVertex₀ σ (Ph₁.functor.app (op ⦋0⦌) v)
      (Ph₁.functor.app (op ⦋0⦌) v))
  have hProd : (homMk eHv ≫ (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).inv) ≫
      (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).hom = 𝟙 _ := by
    apply hB.1
    change homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ σ)
        ((homMk eHv ≫ (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).inv) ≫
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).hom) ≫ homMk e1 =
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ σ) (𝟙 _) ≫ homMk e1
    have he1_eq : homMk e1 = ArrowsOverTriangle.map₀₂ σ (homMk (Ph₁.overEdge v)) := by
      dsimp only [e1, ArrowsOverTriangle.map₀₂]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    rw [he1_eq, homotopyCategoryMap_id_law, Category.id_comp]
    exact hTri_eq
  calc
    homMk eHv = homMk eHv ≫
        (((P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).inv ≫
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).hom) ≫
          ((SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
            (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom)) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = ((homMk eHv ≫ (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).inv) ≫
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).hom) ≫
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
            (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom := by
      simp only [Category.assoc]
    _ = (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
          (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom := by
      rw [hProd, Category.id_comp]

/-- Coherent simplicial homotopy `H' : X_{/Y} ⟶ Fun(Δ¹, X_{/S})` from `Ph₁.functor` to
`Ph₂.functor` realized by a `2`-simplex `σ : Edge.CompStruct (Edge.id S) h₂ h₁`, whose component
at every `v : X_{/Y}` matches `(SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫ (P_id.idIso _).hom`. -/
theorem exists_slicePullback_homotopy_of_compStruct {X : SSet.{u + 1}} [X.Quasicategory]
    (_hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌} {h₁ h₂ : Edge S Y}
    (σ : Edge.CompStruct (Edge.id S) h₂ h₁)
    (P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge))
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ H' : simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj
          (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)),
      ∃ (h0 : H' ≫ arrowEndpoint _ 0 = Ph₁.functor)
        (h1 : H' ≫ arrowEndpoint _ 1 = Ph₂.functor),
      ∀ v : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌,
        homMk ((arrowVertexEdge (H'.app (op ⦋0⦌) v)).ofEq
          (ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) v)
          (ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) v)) =
        (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
          (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let K := simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let X_S := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let FibS := pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : FibS.Quasicategory := fibSQuasicategory S
  obtain ⟨t, f₀₁_fib, ht₁, ht₀, htp, hf₀₁_fst, hf₀₁_zero, hf₀₁_one⟩ :=
    exists_slicePullback_homotopy_triangle σ Ph₁ Ph₂
  let ιS : X_S ⟶ FibS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let : ((ihom K).obj X_S).Quasicategory := functorSimplicialSet_quasicategory K X_S
  let : ((ihom K).obj FibS).Quasicategory := functorSimplicialSet_quasicategory K FibS
  have hCatEq : SSet.categoricalEquivalences ((ihom K).map ιS) :=
    PresheafToposCotensors.categoricalEquivalences_ihom_map
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
  obtain ⟨ffK⟩ := (isFullyFaithful_of_categoricalEquivalences_law hCatEq).ordinary
  let v₁ : ((ihom K).obj X_S) _⦋0⦌ := functionSpaceVertexEquiv K X_S Ph₁.functor
  let v₂ : ((ihom K).obj X_S) _⦋0⦌ := functionSpaceVertexEquiv K X_S Ph₂.functor
  have hv_map (F : K ⟶ X_S) :
      ((ihom K).map ιS).app (op ⦋0⦌) (functionSpaceVertexEquiv K X_S F) =
        functionSpaceVertexEquiv K FibS (F ≫ ιS) := by
    apply (functionSpaceVertexEquiv K FibS).symm.injective
    rw [Equiv.symm_apply_apply]
    change lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (SSet.yonedaEquiv.symm (((ihom K).map ιS).app (op ⦋0⦌)
          (functionSpaceVertexEquiv K X_S F))) = F ≫ ιS
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, ← Category.assoc]
    have hF : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K X_S F)) = F :=
      (functionSpaceVertexEquiv K X_S).symm_apply_apply F
    rw [hF]
  let E_fib : Edge (((ihom K).map ιS).app (op ⦋0⦌) v₁) (((ihom K).map ιS).app (op ⦋0⦌) v₂) :=
    Edge.mk (SSet.yonedaEquiv (curry f₀₁_fib))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hv_map]
        apply (functionSpaceVertexEquiv K FibS).symm.injective
        rw [Equiv.symm_apply_apply]
        change lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
            uncurry (stdSimplex.δ (1 : Fin 2) ≫ curry f₀₁_fib) = _
        rw [uncurry_natural_left, uncurry_curry]
        have hfac : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ stdSimplex.δ (1 : Fin 2)) =
            SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [← Category.assoc, hfac, hf₀₁_zero])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hv_map]
        apply (functionSpaceVertexEquiv K FibS).symm.injective
        rw [Equiv.symm_apply_apply]
        change lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
            uncurry (stdSimplex.δ (0 : Fin 2) ≫ curry f₀₁_fib) = _
        rw [uncurry_natural_left, uncurry_curry]
        have hfac : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ stdSimplex.δ (0 : Fin 2)) =
            SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [← Category.assoc, hfac, hf₀₁_one])
  obtain ⟨H_edge0, hH_edge0⟩ := exists_edge_of_homotopyCategory_hom
    (ffK.preimage (X := HomotopyCategory.mk v₁) (Y := HomotopyCategory.mk v₂) (homMk E_fib))
  let H_edge : Edge v₁ v₂ := H_edge0.ofEq rfl rfl
  have hH_edge : homMk H_edge =
      ffK.preimage (X := HomotopyCategory.mk v₁) (Y := HomotopyCategory.mk v₂) (homMk E_fib) := hH_edge0
  have hH_map : homMk (H_edge.map ((ihom K).map ιS)) = homMk E_fib := by
    have h := ffK.map_preimage (X := HomotopyCategory.mk v₁) (Y := HomotopyCategory.mk v₂) (homMk E_fib)
    rw [← hH_edge] at h
    exact h
  let H' : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X_S :=
    SliceClassification.swapFamily (SSet.yonedaEquiv.symm H_edge.edge)
  have hH0 : H' ≫ arrowEndpoint X_S 0 = Ph₁.functor := by
    dsimp only [H']
    rw [swapFamily_comp_arrowEndpoint, ← stdSimplex.δ_one_eq_const, H_edge.δ_one_yonedaEquiv_symm,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hH1 : H' ≫ arrowEndpoint X_S 1 = Ph₂.functor := by
    dsimp only [H']
    rw [swapFamily_comp_arrowEndpoint, ← stdSimplex.δ_zero_eq_const, H_edge.δ_zero_yonedaEquiv_symm,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  refine ⟨H', hH0, hH1, fun v ↦
    homMk_slicePullback_homotopy_vertex σ P_id Ph₁ Ph₂ t f₀₁_fib ht₁ ht₀ htp hf₀₁_fst H_edge
      E_fib rfl hH_map H' rfl v hH0 hH1⟩

/-- Shared auxiliary helper for `gerbeBanding_slicePullback` and its projection lemma, avoiding
tactic-block unfolding of `Eq.rec` across `φ_gm.inverseImage = F`. -/
private def gerbeBanding_slicePullback_aux {X_S X_Y : SSet.{u + 1}}
    [X_S.Quasicategory] [X_Y.Quasicategory]
    [CartesianMonoidalCategory X_S.HomotopyCategory]
    [CartesianMonoidalCategory X_Y.HomotopyCategory]
    {m : ℕ}
    (φ_gm : GeometricMorphism.{u, u + 1} X_S X_Y)
    (A_S : (truncatedObjects 0 X_S : SSet.{u + 1}) _⦋0⦌)
    (A_Y : (truncatedObjects 0 X_Y : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A_S.val)]
    [GrpObj (HomotopyCategory.mk A_Y.val)]
    (g_slice : X_Y _⦋0⦌)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X_Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg : GerbeBanding φ_gm.targetTopos m g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (F : X_Y ⟶ X_S)
    (hF : φ_gm.inverseImage = F)
    (eA : (SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk A_Y.val) ≅ HomotopyCategory.mk A_S.val)
    (heA :
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory F) :=
        hF ▸ preservesFiniteProducts_inverseImage φ_gm
      letI : (SSet.mapHomotopyCategory F).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory F).grpObjObj (G := HomotopyCategory.mk A_Y.val)
      IsMonHom eA.hom)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X_S}
    (hq : simplicialJoinInr _ _ ≫ q =
      coprod.desc (SSet.const (F.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlim : IsLimitDiagram q)
    {π₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
      (F.app (op ⦋0⦌) g_slice)}
    {π₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) A_S.val}
    (h₁ : SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
    [cart : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶ X_S)).HomotopyCategory] :
    GerbeBanding φ_gm.sourceTopos m (F.app (op ⦋0⦌) g_slice) A_S hq hlim h₁ h₂ := by
  subst hF
  exact gerbeBanding_inverseImage φ_gm hqgY hlimgY hgY₁ hgY₂ bandg A_S eA heA hq hlim h₁ h₂
    (cartSliceX := cart)

/-- Helper isomorphism identifying `Ph.functor(A_Y)` with `A_S` in `h(X_{/S})`. -/
private def slicePullbackConstantIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    {h : Edge S Y}
    (Ph : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge))
    {A : X _⦋0⦌}
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory Ph.functor).obj (HomotopyCategory.mk A_Y.val) ≅
      HomotopyCategory.mk A_S.val := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact eqToIso (congrArg (fun v ↦ (SSet.mapHomotopyCategory Ph.functor).obj
      (HomotopyCategory.mk v)) hAY) ≪≫
    eqToIso (SSet.mapHomotopyCategory_obj_mk Ph.functor (overcategoryVertex πY₁)) ≪≫
    pullbackConstantSliceIso hX Ph hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂ ≪≫
    eqToIso (congrArg HomotopyCategory.mk hAS.symm)

private theorem isMonHom_slicePullbackConstantIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {h : Edge S Y}
    (Ph : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge))
    (φ_gm : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Ph.functor) :=
      hφ ▸ preservesFiniteProducts_inverseImage φ_gm
    letI : (SSet.mapHomotopyCategory Ph.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := (SSet.mapHomotopyCategory Ph.functor).grpObjObj (G := HomotopyCategory.mk A_Y.val)
    IsMonHom (slicePullbackConstantIso hX Ph hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Ph.functor) :=
    hφ ▸ preservesFiniteProducts_inverseImage φ_gm
  let : (SSet.mapHomotopyCategory Ph.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have key : ∀ (aS : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (haS : aS = overcategoryVertex πS₁)
      (aY : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (haY : aY = overcategoryVertex πY₁),
      letI : GrpObj (HomotopyCategory.mk aS) := haS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      letI : GrpObj (HomotopyCategory.mk aY) := haY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      letI := (SSet.mapHomotopyCategory Ph.functor).grpObjObj (G := HomotopyCategory.mk aY)
      IsMonHom ((eqToIso (congrArg (fun v ↦ (SSet.mapHomotopyCategory Ph.functor).obj
          (HomotopyCategory.mk v)) haY) ≪≫
        eqToIso (SSet.mapHomotopyCategory_obj_mk Ph.functor (overcategoryVertex πY₁)) ≪≫
        pullbackConstantSliceIso hX Ph hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂ ≪≫
        eqToIso (congrArg HomotopyCategory.mk haS.symm)).hom) := by
    rintro _ rfl _ rfl
    simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    have hEq : (eqToIso (SSet.mapHomotopyCategory_obj_mk Ph.functor (overcategoryVertex πY₁)) ≪≫
        pullbackConstantSliceIso hX Ph hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂).hom =
        (pullbackConstantSliceIso hX Ph hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂).hom := by
      dsimp only [Iso.trans_hom, eqToIso.hom]
      exact Category.id_comp _
    rw [hEq]
    exact isMonHom_pullbackConstantSliceIso hX Ph hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂
  exact key A_S.val hAS A_Y.val hAY

/-- Pull back a `GerbeBanding` on `g_slice : X_{/Y}` along a slice-pullback geometric morphism
`(Ph, φ_gm, hφ)` over `h : Edge S Y`, landing directly on `Ph.functor g_slice` in `X_{/S}` with
coefficient `A_S = S × A`. -/
def gerbeBanding_slicePullback {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {m : ℕ} {h : Edge S Y}
    (Ph : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge))
    (φ_gm : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding φ_gm.targetTopos m g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    {πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice)}
    {πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS)) A_S.val}
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    [cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory] :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) :=
      hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    GerbeBanding φ_gm.sourceTopos m (Ph.functor.app (op ⦋0⦌) g_slice) A_S hqgS hlimgS hgS₁ hgS₂ := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  exact gerbeBanding_slicePullback_aux φ_gm A_S A_Y g_slice hqgY hlimgY hgY₁ hgY₂ bandg
    Ph.functor hφ
    (slicePullbackConstantIso hX Ph hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY)
    (isMonHom_slicePullbackConstantIso hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY)
    hqgS hlimgS hgS₁ hgS₂ (cart := cartSliceGS)

set_option maxHeartbeats 500000 in
/-- Projection of `gerbeBanding_inverseImage` onto `A'` equals `φ.inverseImage` applied to the
projection of `bandy` onto `A`, followed by `eA.hom`. -/
private theorem gerbeBanding_inverseImage_iso_proj {X' Y' : SSet.{u + 1}}
    [X'.Quasicategory] [Y'.Quasicategory]
    [CartesianMonoidalCategory X'.HomotopyCategory] [CartesianMonoidalCategory Y'.HomotopyCategory]
    (φ : GeometricMorphism.{u, u + 1} X' Y') {m : ℕ} {y : Y' _⦋0⦌}
    {A : (truncatedObjects 0 Y' : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y'}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (bandy : GerbeBanding φ.targetTopos m y A hqy hlimy hy₁ hy₂)
    (A' : (truncatedObjects 0 X' : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A'.val)]
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    (heA : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
        preservesFiniteProducts_inverseImage φ
      letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
      IsMonHom eA.hom)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X'}
    (hqx : simplicialJoinInr _ _ ≫ qx =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A'.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X')).HomotopyCategory] :
    let bandx := gerbeBanding_inverseImage φ hqy hlimy hy₁ hy₂ bandy A' eA heA hqx hlimx hx₁ hx₂
      (cartSliceX := cartSliceX)
    ∃ (hq_eq : bandx.piData.q = bandy.piData.q ≫ φ.inverseImage)
      (_ht_eq : (simplicialOvercategoryProjection
          (SSet.const (φ.inverseImage.app (op ⦋0⦌) y))).app (op ⦋0⦌) bandx.piData.t =
        φ.inverseImage.app (op ⦋0⦌)
          ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) bandy.piData.t)),
      homMk (bandx.piData.τ.map (simplicialOvercategoryProjection
          (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)))) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)))).map bandx.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
        homMk πx₂ =
      eqToHom (show HomotopyCategory.mk
          ((simplicialOvercategoryProjection
            (SSet.const (φ.inverseImage.app (op ⦋0⦌) y))).app (op ⦋0⦌)
            (cotensorEvaluation bandx.piData.q bandx.piData.hq (boundaryLastVertex (m + 1)))) =
          (SSet.mapHomotopyCategory φ.inverseImage).obj
            (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q))) from
        (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex, hq_eq, ← Category.assoc,
            SSet.yonedaEquiv_comp])).trans
        (SSet.mapHomotopyCategory_obj_mk φ.inverseImage _).symm) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map
          (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
              HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
                (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
            (congrArg HomotopyCategory.mk (by
              rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
                simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
            homMk (bandy.piData.τ.map (simplicialOvercategoryProjection (SSet.const y))) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
              bandy.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
            homMk πy₂) ≫
        eA.hom := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let bandx := gerbeBanding_inverseImage φ hqy hlimy hy₁ hy₂ bandy A' eA heA hqx hlimx hx₁ hx₂
    (cartSliceX := cartSliceX)
  have hq_eq : bandx.piData.q = bandy.piData.q ≫ φ.inverseImage := rfl
  have ht_eq : (simplicialOvercategoryProjection
      (SSet.const (φ.inverseImage.app (op ⦋0⦌) y))).app (op ⦋0⦌) bandx.piData.t =
      φ.inverseImage.app (op ⦋0⦌)
        ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) bandy.piData.t) :=
    ConcreteCategory.congr_hom
      (congr_app (pointSliceMap_projection φ.inverseImage y) (op ⦋0⦌)) bandy.piData.t
  refine ⟨hq_eq, ht_eq, ?_⟩
  let πFy := simplicialOvercategoryProjection
    (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ X')
  let πy := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y')
  let Φ := pointSliceMap φ.inverseImage y
  have hconst := constantSliceInverseImageIso_comp_proj φ hqy hlimy hy₁ hy₂ A' eA
    hqx hlimx hx₁ hx₂
  have hBandIso : (SSet.mapHomotopyCategory πFy).map bandx.iso.hom =
      (SSet.mapHomotopyCategory πFy).map ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom) ≫
        (SSet.mapHomotopyCategory πFy).map
          (constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqx hlimx hx₁ hx₂).hom := by
    change (SSet.mapHomotopyCategory πFy).map
      ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom ≫
        (constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqx hlimx hx₁ hx₂).hom) = _
    rw [CategoryTheory.Functor.map_comp]
  have hLhs :
      homMk (bandx.piData.τ.map πFy) ≫
        (SSet.mapHomotopyCategory πFy).map bandx.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
        homMk πx₂ =
      homMk (bandx.piData.τ.map πFy) ≫
        (SSet.mapHomotopyCategory πFy).map ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom) ≫
        eqToHom ((SSet.mapHomotopyCategory_obj_mk πFy _).trans
          ((congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection φ.inverseImage y) (op ⦋0⦌))
              (overcategoryVertex πy₁))).trans
            ((congrArg (fun v ↦ HomotopyCategory.mk (φ.inverseImage.app (op ⦋0⦌) v))
              (simplicialOvercategoryProjection_overcategoryVertex πy₁)).trans
              (SSet.mapHomotopyCategory_obj_mk φ.inverseImage _).symm))) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map (homMk πy₂) ≫
        eA.hom := by
    have hstep :
        (SSet.mapHomotopyCategory πFy).map bandx.iso.hom ≫
          eqToHom ((SSet.mapHomotopyCategory_obj_mk πFy _).trans
            (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πx₁))) ≫
          homMk πx₂ =
        (SSet.mapHomotopyCategory πFy).map ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom) ≫
          eqToHom ((SSet.mapHomotopyCategory_obj_mk πFy _).trans
            ((congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection φ.inverseImage y) (op ⦋0⦌))
                (overcategoryVertex πy₁))).trans
              ((congrArg (fun v ↦ HomotopyCategory.mk (φ.inverseImage.app (op ⦋0⦌) v))
                (simplicialOvercategoryProjection_overcategoryVertex πy₁)).trans
                (SSet.mapHomotopyCategory_obj_mk φ.inverseImage _).symm))) ≫
          (SSet.mapHomotopyCategory φ.inverseImage).map (homMk πy₂) ≫
          eA.hom :=
      (congrArg (· ≫ eqToHom ((SSet.mapHomotopyCategory_obj_mk πFy _).trans
          (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πx₁))) ≫
          homMk πx₂) hBandIso).trans
        ((Category.assoc ((SSet.mapHomotopyCategory πFy).map ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom))
            ((SSet.mapHomotopyCategory πFy).map
              (constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqx hlimx hx₁ hx₂).hom) _).trans
          (congrArg ((SSet.mapHomotopyCategory πFy).map ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom) ≫ ·)
            hconst))
    exact congrArg (homMk (bandx.piData.τ.map πFy) ≫ ·) hstep
  have hProj_iso := pointSliceMap_projection_map φ.inverseImage y bandy.iso.hom
  have hτ_map : homMk (bandx.piData.τ.map πFy) =
      eqToHom (show HomotopyCategory.mk
          (πFy.app (op ⦋0⦌) (cotensorEvaluation bandx.piData.q bandx.piData.hq (boundaryLastVertex (m + 1)))) =
        (SSet.mapHomotopyCategory φ.inverseImage).obj
          (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q))) from
        (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex, hq_eq, ← Category.assoc,
            SSet.yonedaEquiv_comp])).trans
        (SSet.mapHomotopyCategory_obj_mk φ.inverseImage _).symm) ≫
      (SSet.mapHomotopyCategory φ.inverseImage).map
        (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
            HomotopyCategory.mk (πy.app (op ⦋0⦌)
              (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
          (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
          homMk (bandy.piData.τ.map πy)) ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk φ.inverseImage _).trans
        (congrArg HomotopyCategory.mk ht_eq.symm)) := by
    have hEdge : (bandx.piData.τ.map πFy).edge = ((bandy.piData.τ.map πy).map φ.inverseImage).edge := by
      change (πFy.app (op ⦋1⦌)) ((Φ.app (op ⦋1⦌)) bandy.piData.τ.edge) =
        (φ.inverseImage.app (op ⦋1⦌)) ((πy.app (op ⦋1⦌)) bandy.piData.τ.edge)
      exact ConcreteCategory.congr_hom
        (congr_app (pointSliceMap_projection φ.inverseImage y) (op ⦋1⦌))
        bandy.piData.τ.edge
    have hKey {a₁ a₂ b₁ b₂ : X' _⦋0⦌}
        (ha : a₁ = a₂) (hb : b₁ = b₂) {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂} (he : e₁.edge = e₂.edge) :
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    rw [CategoryTheory.Functor.map_comp, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have ha : πFy.app (op ⦋0⦌) (cotensorEvaluation bandx.piData.q bandx.piData.hq (boundaryLastVertex (m + 1))) =
        φ.inverseImage.app (op ⦋0⦌) (πy.app (op ⦋0⦌)
          (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex,
        cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex, hq_eq, ← Category.assoc,
        SSet.yonedaEquiv_comp]
    exact hKey ha ht_eq hEdge
  rw [hLhs, hProj_iso, hτ_map]
  dsimp only [πy]
  have hQuad : ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D] (F : C ⥤ D)
      {a₀ a₁ a₂ a₃ a₄ : C} (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄),
      F.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄) = F.map f₁ ≫ F.map f₂ ≫ F.map f₃ ≫ F.map f₄ := by
    intro C D _ _ F a₀ a₁ a₂ a₃ a₄ f₁ f₂ f₃ f₄
    simp only [CategoryTheory.Functor.map_comp]
  have hCancel : ∀ {D : Type (u + 1)} [Category.{u + 1} D]
      {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : D}
      (p₀ : x₀ = x₁) (p₁ : x₁ = x₂) (p₂ : x₃ = x₄) (p₃ : x₄ = x₅)
      (p₄ : x₆ = x₇) (p₅ : x₇ = x₈)
      (q₀ : x₀ = x₁) (q₁ : x₁ = x₂) (q₂ : x₆ = x₈)
      (g₁ : x₂ ⟶ x₃) (g₂ : x₅ ⟶ x₆) (g₃ : x₈ ⟶ x₉) (g₄ : x₉ ⟶ x₁₀)
      (h35 : x₃ = x₅),
      (eqToHom p₀ ≫ (eqToHom p₁ ≫ g₁) ≫ eqToHom p₂) ≫
        (eqToHom p₃ ≫ g₂ ≫ eqToHom p₄) ≫ eqToHom p₅ ≫ g₃ ≫ g₄ =
      eqToHom q₀ ≫ (eqToHom q₁ ≫ g₁ ≫ (h35 ▸ g₂) ≫ eqToHom q₂ ≫ g₃) ≫ g₄ := by
    rintro D _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ g₁ g₂ g₃ g₄ _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  have hMapRhs :
      (SSet.mapHomotopyCategory φ.inverseImage).map
        (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
            HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
              (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
          (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
          homMk (bandy.piData.τ.map (simplicialOvercategoryProjection (SSet.const y))) ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
            bandy.iso.hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
          homMk πy₂) =
      eqToHom (congrArg (SSet.mapHomotopyCategory φ.inverseImage).obj
          (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
            HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
              (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
          (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex])).symm)) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map
          (homMk (bandy.piData.τ.map (simplicialOvercategoryProjection (SSet.const y)))) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map
          ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
            bandy.iso.hom) ≫
        eqToHom (congrArg (SSet.mapHomotopyCategory φ.inverseImage).obj
          (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map (homMk πy₂) := by
    have h1 := hQuad (SSet.mapHomotopyCategory φ.inverseImage)
      (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
          HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
            (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
        (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex])).symm))
      (homMk (bandy.piData.τ.map (simplicialOvercategoryProjection (SSet.const y))))
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        bandy.iso.hom)
      (eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂)
    have h2 : (SSet.mapHomotopyCategory φ.inverseImage).map
        (eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂) =
        eqToHom (congrArg (SSet.mapHomotopyCategory φ.inverseImage).obj
          (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map (homMk πy₂) :=
      (CategoryTheory.Functor.map_comp _ _ _).trans
        (congrArg (· ≫ (SSet.mapHomotopyCategory φ.inverseImage).map (homMk πy₂))
          (eqToHom_map (SSet.mapHomotopyCategory φ.inverseImage) _))
    exact h1.trans (by
      rw [eqToHom_map]
      exact congrArg (eqToHom _ ≫ _ ≫ _ ≫ ·) h2)
  have hMapLhs :
      (SSet.mapHomotopyCategory φ.inverseImage).map
        (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
            HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
              (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
          (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
          homMk (bandy.piData.τ.map (simplicialOvercategoryProjection (SSet.const y)))) =
      eqToHom (congrArg (SSet.mapHomotopyCategory φ.inverseImage).obj
          (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandy.piData.q)) =
            HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
              (cotensorEvaluation bandy.piData.q bandy.piData.hq (boundaryLastVertex (m + 1)))) from
          (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex])).symm)) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map
          (homMk (bandy.piData.τ.map (simplicialOvercategoryProjection (SSet.const y)))) :=
    (CategoryTheory.Functor.map_comp _ _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (SSet.mapHomotopyCategory φ.inverseImage) _))
  rw [hMapLhs, hMapRhs]
  exact hCancel _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

/-- Projection lemma for `gerbeBanding_slicePullback_aux` on arbitrary quasicategories `X_S, X_Y`. -/
private theorem gerbeBanding_slicePullback_aux_iso_proj {X_S X_Y : SSet.{u + 1}}
    [X_S.Quasicategory] [X_Y.Quasicategory]
    [CartesianMonoidalCategory X_S.HomotopyCategory]
    [CartesianMonoidalCategory X_Y.HomotopyCategory]
    {m : ℕ}
    (φ_gm : GeometricMorphism.{u, u + 1} X_S X_Y)
    (A_S : (truncatedObjects 0 X_S : SSet.{u + 1}) _⦋0⦌)
    (A_Y : (truncatedObjects 0 X_Y : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A_S.val)]
    [GrpObj (HomotopyCategory.mk A_Y.val)]
    (g_slice : X_Y _⦋0⦌)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X_Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg : GerbeBanding φ_gm.targetTopos m g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (F : X_Y ⟶ X_S)
    (hF : φ_gm.inverseImage = F)
    (eA : (SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk A_Y.val) ≅ HomotopyCategory.mk A_S.val)
    (heA :
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory F) :=
        hF ▸ preservesFiniteProducts_inverseImage φ_gm
      letI : (SSet.mapHomotopyCategory F).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory F).grpObjObj (G := HomotopyCategory.mk A_Y.val)
      IsMonHom eA.hom)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X_S}
    (hq : simplicialJoinInr _ _ ≫ q =
      coprod.desc (SSet.const (F.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlim : IsLimitDiagram q)
    {π₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
      (F.app (op ⦋0⦌) g_slice)}
    {π₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) A_S.val}
    (h₁ : SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
    [cart : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶ X_S)).HomotopyCategory] :
    let bandgS := gerbeBanding_slicePullback_aux φ_gm A_S A_Y g_slice hqgY hlimgY hgY₁ hgY₂ bandg
      F hF eA heA hq hlim h₁ h₂ (cart := cart)
    ∃ (hq_eq : bandgS.piData.q = bandg.piData.q ≫ F)
      (_ht_eq : (simplicialOvercategoryProjection
          (SSet.const (F.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌) bandgS.piData.t =
        F.app (op ⦋0⦌)
          ((simplicialOvercategoryProjection (SSet.const g_slice)).app (op ⦋0⦌) bandg.piData.t)),
      homMk (bandgS.piData.τ.map (simplicialOvercategoryProjection
          (SSet.const (F.app (op ⦋0⦌) g_slice)))) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (F.app (op ⦋0⦌) g_slice)))).map bandgS.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex π₁)) ≫
        homMk π₂ =
      eqToHom (show HomotopyCategory.mk
          ((simplicialOvercategoryProjection
            (SSet.const (F.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
            (cotensorEvaluation bandgS.piData.q bandgS.piData.hq (boundaryLastVertex (m + 1)))) =
          (SSet.mapHomotopyCategory F).obj
            (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) from
        (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex, hq_eq, ← Category.assoc,
            SSet.yonedaEquiv_comp])).trans
        (SSet.mapHomotopyCategory_obj_mk F _).symm) ≫
        (SSet.mapHomotopyCategory F).map
          (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)) =
              HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const g_slice)).app (op ⦋0⦌)
                (cotensorEvaluation bandg.piData.q bandg.piData.hq (boundaryLastVertex (m + 1)))) from
            (congrArg HomotopyCategory.mk (by
              rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
                simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
            homMk (bandg.piData.τ.map (simplicialOvercategoryProjection (SSet.const g_slice))) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const g_slice))).map
              bandg.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πgY₁)) ≫
            homMk πgY₂) ≫
        eA.hom := by
  subst hF
  exact gerbeBanding_inverseImage_iso_proj φ_gm hqgY hlimgY hgY₁ hgY₂ bandg A_S eA heA
    hq hlim h₁ h₂ (cartSliceX := cart)

/-- Compatibility of `pullbackConstantSliceIso` with the coherent comparison isomorphism
`(SlicePullback.compIso σ P_id Ph₂ Ph₁ _).inv ≫ (P_id.idIso _).hom`. -/
private theorem compIso_inv_idIso_pullbackConstantSliceIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {S Y : X _⦋0⦌} {h₁ h₂ : Edge S Y} (σ : Edge.CompStruct (Edge.id S) h₂ h₁)
    (P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge))
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge))
    {A : X _⦋0⦌}
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ((SlicePullback.compIso σ P_id Ph₂ Ph₁ (overcategoryVertex πY₁)).inv ≫
        (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) (overcategoryVertex πY₁))).hom) ≫
      (pullbackConstantSliceIso hX Ph₂ hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂).hom =
    (pullbackConstantSliceIso hX Ph₁ hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂).hom := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let v := overcategoryVertex πY₁
  apply (constantSliceRepresentableEquiv hqS hlimS hS₁ hS₂ _).injective
  rw [constantSliceRepresentableEquiv_eq, constantSliceRepresentableEquiv_eq]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  have hp1 : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
      (pullbackConstantSliceIso hX Ph₁ hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂).hom ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πS₁))) ≫
      homMk πS₂ =
      homMk (Ph₁.edge v) ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫ homMk πY₂ :=
    sliceSourceHom_pullbackConstantSliceMap_comp Ph₁ πY₁ πY₂ hqS hlimS hS₁ hS₂
  have hp2 : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
      (pullbackConstantSliceIso hX Ph₂ hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂).hom ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πS₁))) ≫
      homMk πS₂ =
      homMk (Ph₂.edge v) ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫ homMk πY₂ :=
    sliceSourceHom_pullbackConstantSliceMap_comp Ph₂ πY₁ πY₂ hqS hlimS hS₁ hS₂
  rw [hp1, hp2]
  have h1 : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
      (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom = homMk (P_id.edge (Ph₂.functor.app (op ⦋0⦌) v)) :=
    BandedGerbeSliceDescent.idIso_projection_eq_edge P_id (Ph₂.functor.app (op ⦋0⦌) v)
  have h2 : homMk (P_id.edge (Ph₂.functor.app (op ⦋0⦌) v)) ≫ homMk (Ph₂.edge v) =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).hom ≫ homMk (Ph₁.edge v) :=
    BandedGerbeSliceDescent.compIso_projection_comp_edge σ P_id Ph₂ Ph₁ v
  have h3 : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom ≫
      homMk (Ph₂.edge v) = homMk (Ph₁.edge v) := by
    rw [← h1] at h2
    have h2' := congrArg ((SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const S))).map
        (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫ ·) h2
    have hinv : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ v).hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact h2'.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ homMk (Ph₁.edge v)) hinv).trans (Category.id_comp _)))
  have h4 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫ homMk πY₂) h3
  exact (congrArg _ (Category.assoc _ (homMk (Ph₂.edge v)) _).symm).trans
    ((Category.assoc _ _ _).symm.trans h4)

/-- Naturality of `idArrowOverId S` with respect to any morphism `φ : x ⟶ y` in `h(X_{/S})`. -/
private theorem idArrowOverId_naturality {X : SSet.{u + 1}} [X.Quasicategory] (S : X _⦋0⦌)
    (P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge))
    {x y : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (φ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (idArrowOverId S x) ≫ homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id S)) φ =
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) φ ≫ homMk (idArrowOverId S y) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨eφ₀, heφ₀⟩ := exists_edge_of_homotopyCategory_hom φ
  let eφ : Edge x y := eφ₀.ofEq rfl rfl
  have heφ : homMk eφ = φ := heφ₀
  rw [(P_id.idIso_inv_comp_overEdge x).symm, (P_id.idIso_inv_comp_overEdge y).symm, Category.assoc]
  have hPnat : homMk (P_id.overEdge x) ≫
      homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id S)) φ =
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))
        ((SSet.mapHomotopyCategory P_id.functor).map φ) ≫
      homMk (P_id.overEdge y) := by
    subst heφ
    have h1 : (SSet.mapHomotopyCategory P_id.functor).map (homMk eφ) = homMk (eφ.map P_id.functor) := rfl
    have h2 : homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id S)) (homMk eφ) =
        homMk (eφ.map (ArrowsOver.ofTarget (Edge.id S))) := rfl
    have h3 : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (homMk (eφ.map P_id.functor)) =
        homMk ((eφ.map P_id.functor).map (ArrowsOver.ofSource (Edge.id S))) := rfl
    exact (congrArg (homMk (P_id.overEdge x) ≫ ·) h2).trans
      ((P_id.homMk_overEdge_naturality eφ).trans
        (congrArg (· ≫ homMk (P_id.overEdge y))
          (h3.symm.trans (congrArg (homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))) h1.symm))))
  have hNat1 : (P_id.idIso x).inv ≫ (SSet.mapHomotopyCategory P_id.functor).map φ =
      φ ≫ (P_id.idIso y).inv := by
    have hnat := BandedGerbeSliceDescent.idIso_naturality P_id φ
    have hL := congrArg ((P_id.idIso x).inv ≫ · ≫ (P_id.idIso y).inv) hnat
    have hlhs : (P_id.idIso x).inv ≫
        ((SSet.mapHomotopyCategory P_id.functor).map φ ≫ (P_id.idIso y).hom) ≫ (P_id.idIso y).inv =
        (P_id.idIso x).inv ≫ (SSet.mapHomotopyCategory P_id.functor).map φ :=
      congrArg ((P_id.idIso x).inv ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg ((SSet.mapHomotopyCategory P_id.functor).map φ ≫ ·) (Iso.hom_inv_id _)).trans
            (Category.comp_id _)))
    have hrhs : (P_id.idIso x).inv ≫ ((P_id.idIso x).hom ≫ φ) ≫ (P_id.idIso y).inv =
        φ ≫ (P_id.idIso y).inv :=
      (congrArg ((P_id.idIso x).inv ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ φ ≫ (P_id.idIso y).inv) (Iso.inv_hom_id _)).trans (Category.id_comp _)))
    exact hlhs.symm.trans (hL.trans hrhs)
  have hMapNat1 :
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (P_id.idIso x).inv ≫
        homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))
          ((SSet.mapHomotopyCategory P_id.functor).map φ) =
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (φ ≫ (P_id.idIso y).inv) :=
    (homotopyCategoryMap_comp (ArrowsOver.ofSource (Edge.id S)) _ _).symm.trans
      (congrArg (homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))) hNat1)
  calc
    homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (P_id.idIso x).inv ≫
        homMk (P_id.overEdge x) ≫ homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id S)) φ
        = homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (P_id.idIso x).inv ≫
            homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))
              ((SSet.mapHomotopyCategory P_id.functor).map φ) ≫
            homMk (P_id.overEdge y) :=
      congrArg (homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (P_id.idIso x).inv ≫ ·) hPnat
    _ = (homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (P_id.idIso x).inv ≫
          homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S))
            ((SSet.mapHomotopyCategory P_id.functor).map φ)) ≫
          homMk (P_id.overEdge y) :=
      (Category.assoc _ _ _).symm
    _ = homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (φ ≫ (P_id.idIso y).inv) ≫
          homMk (P_id.overEdge y) :=
      congrArg (· ≫ homMk (P_id.overEdge y)) hMapNat1
    _ = homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) φ ≫
          homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (P_id.idIso y).inv ≫
          homMk (P_id.overEdge y) :=
      (congrArg (· ≫ homMk (P_id.overEdge y))
        (homotopyCategoryMap_comp (ArrowsOver.ofSource (Edge.id S)) _ _)).trans
        (Category.assoc _ _ _)

/-- Helper: mapping an edge `c` in `ArrowsOver h` representing `ofSource(φ) ≫ Ph.overEdge g_slice`
along `ArrowsOver.toArrow h` yields `overcategoryArrow(φ) ≫ slicePullbackArrowEdge Ph g_slice`. -/
private theorem homMk_arrowsOver_toArrow_eq {X : SSet.{u + 1}} [X.Quasicategory] {S Y : X _⦋0⦌}
    (K_S : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (h : Edge S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge))
    (φ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (c : Edge ((ArrowsOver.ofSource h).app (op ⦋0⦌) K_S) ((ArrowsOver.ofTarget h).app (op ⦋0⦌) g_slice))
    (hc : homMk c = homotopyCategoryMap (ArrowsOver.ofSource h) φ ≫ homMk (Ph.overEdge g_slice)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk ((c.map (ArrowsOver.toArrow h)).ofEq
      (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋0⦌)) K_S)
      (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofTarget_toArrow h) (op ⦋0⦌)) g_slice)) =
      (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ ≫
        homMk (slicePullbackArrowEdge Ph g_slice) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hmap := congrArg (homotopyCategoryMap (ArrowsOver.toArrow h)) hc
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk] at hmap
  obtain ⟨eφ₀, heφ₀⟩ := exists_edge_of_homotopyCategory_hom φ
  let eφ : Edge K_S (Ph.functor.app (op ⦋0⦌) g_slice) := eφ₀.ofEq rfl rfl
  have heφ : homMk eφ = φ := heφ₀
  subst heφ
  have hφ_src : homotopyCategoryMap (ArrowsOver.ofSource h) (homMk eφ) =
      homMk (eφ.map (ArrowsOver.ofSource h)) := rfl
  rw [hφ_src, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at hmap
  have h1 : ((eφ.map (ArrowsOver.ofSource h)).map (ArrowsOver.toArrow h)).edge =
      (eφ.map (overcategoryArrow (SSet.const S))).edge := by
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    exact ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋1⦌)) eφ.edge
  have h2 : ((Ph.overEdge g_slice).map (ArrowsOver.toArrow h)).edge =
      (slicePullbackArrowEdge Ph g_slice).edge := by
    rw [Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, ArrowsOver.toArrow, pullback.lift_fst]
    exact (Equiv.symm_apply_apply _ _).symm
  have hKey {u₁ u₂ v₁ v₂ w₁ w₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
      {p₁ : Edge u₁ w₁} {q₁ : Edge u₁ v₁} {q₂ : Edge u₂ v₂}
      {r₁ : Edge v₁ w₁} {r₂ : Edge v₂ w₂}
      (hq : q₁.edge = q₂.edge) (hr : r₁.edge = r₂.edge)
      (heq : homMk p₁ = homMk q₁ ≫ homMk r₁) :
      homMk (p₁.ofEq hu hw) = homMk q₂ ≫ homMk r₂ := by
    subst hu hv hw
    rw [show p₁.ofEq rfl rfl = p₁ from Edge.ext rfl, ← Edge.ext hq, ← Edge.ext hr]
    exact heq
  exact hKey _ (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋0⦌)) _)
    _ h1 h2 hmap

set_option maxHeartbeats 400000 in
/-- Step 1 of `inducedSliceEndOfBanding_eq_of_arrowComp_eq`: from equality of arrow-category
composites `φ₁ ≫ Ph₁ = φ₂ ≫ Ph₂` in `h(Fun(Δ¹, X))`, extract a `2`-simplex
`σ : Edge.CompStruct (Edge.id S) h₂ h₁` in `X` and the coherent slice relation
`φ₁ ≫ (compIso σ P_id Ph₂ Ph₁ g_slice).inv ≫ (P_id.idIso _).hom = φ₂`. -/
private theorem exists_compStruct_and_slice_relation_of_arrowComp_eq {X : SSet.{u + 1}}
    [X.Quasicategory] {S Y : X _⦋0⦌}
    (K_S : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    {h₁ h₂ : Edge S Y}
    (P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge))
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge))
    (φ₁ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph₁.functor.app (op ⦋0⦌) g_slice))
    (φ₂ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph₂.functor.app (op ⦋0⦌) g_slice))
    (hArrowEq :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ₁ ≫
          homMk (slicePullbackArrowEdge Ph₁ g_slice) =
        (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ₂ ≫
          homMk (slicePullbackArrowEdge Ph₂ g_slice)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ σ : Edge.CompStruct (Edge.id S) h₂ h₁,
      φ₁ ≫ ((SlicePullback.compIso σ P_id Ph₂ Ph₁ g_slice).inv ≫
          (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) g_slice)).hom) = φ₂ := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let f_arr := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S
  let g_arr := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  obtain ⟨c₁₀, hc₁₀⟩ :=
    exists_edge_of_homotopyCategory_hom
      (homotopyCategoryMap (ArrowsOver.ofSource h₁) φ₁ ≫ homMk (Ph₁.overEdge g_slice))
  obtain ⟨c₂₀, hc₂₀⟩ :=
    exists_edge_of_homotopyCategory_hom
      (homotopyCategoryMap (ArrowsOver.ofSource h₂) φ₂ ≫ homMk (Ph₂.overEdge g_slice))
  let c₁ : Edge ((ArrowsOver.ofSource h₁).app (op ⦋0⦌) K_S)
      ((ArrowsOver.ofTarget h₁).app (op ⦋0⦌) g_slice) := c₁₀.ofEq rfl rfl
  let c₂ : Edge ((ArrowsOver.ofSource h₂).app (op ⦋0⦌) K_S)
      ((ArrowsOver.ofTarget h₂).app (op ⦋0⦌) g_slice) := c₂₀.ofEq rfl rfl
  have hc₁ : homMk c₁ = homotopyCategoryMap (ArrowsOver.ofSource h₁) φ₁ ≫ homMk (Ph₁.overEdge g_slice) :=
    hc₁₀
  have hc₂ : homMk c₂ = homotopyCategoryMap (ArrowsOver.ofSource h₂) φ₂ ≫ homMk (Ph₂.overEdge g_slice) :=
    hc₂₀
  have hSrcToArr (h : Edge S Y) (v : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      (ArrowsOver.toArrow h).app (op ⦋0⦌) ((ArrowsOver.ofSource h).app (op ⦋0⦌) v) =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋0⦌)) v
  have hTgtToArr (h : Edge S Y) (v : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      (ArrowsOver.toArrow h).app (op ⦋0⦌) ((ArrowsOver.ofTarget h).app (op ⦋0⦌) v) =
        (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofTarget_toArrow h) (op ⦋0⦌)) v
  let a₁ : Edge f_arr g_arr :=
    (c₁.map (ArrowsOver.toArrow h₁)).ofEq (hSrcToArr h₁ K_S) (hTgtToArr h₁ g_slice)
  let a₂ : Edge f_arr g_arr :=
    (c₂.map (ArrowsOver.toArrow h₂)).ofEq (hSrcToArr h₂ K_S) (hTgtToArr h₂ g_slice)
  have ha12 : homMk (Edge.id f_arr) ≫ homMk a₂ = homMk a₁ := by
    dsimp only [a₁, a₂]
    rw [HomotopyCategory.homMk_id, Category.id_comp,
      homMk_arrowsOver_toArrow_eq K_S g_slice h₁ Ph₁ φ₁ c₁ hc₁,
      homMk_arrowsOver_toArrow_eq K_S g_slice h₂ Ph₂ φ₂ c₂ hc₂]
    exact hArrowEq.symm
  obtain ⟨cS⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq ha12
  have hc_toInt (h : Edge S Y)
      (c : Edge ((ArrowsOver.ofSource h).app (op ⦋0⦌) K_S) ((ArrowsOver.ofTarget h).app (op ⦋0⦌) g_slice)) :
      SSet.yonedaEquiv.symm c.edge ≫ ArrowsOver.toInterval h = 𝟙 (Δ[1] : SSet.{u + 1}) := by
    refine eq_id_interval_of_endpoints ?_ ?_
    · rw [← Category.assoc, c.δ_one_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc, ArrowsOver.ofSource_toInterval, SSet.comp_const, stdSimplex.δ_one_eq_const]
    · rw [← Category.assoc, c.δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc, ArrowsOver.ofTarget_toInterval, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  have ha_proj (h : Edge S Y)
      (c : Edge ((ArrowsOver.ofSource h).app (op ⦋0⦌) K_S) ((ArrowsOver.ofTarget h).app (op ⦋0⦌) g_slice)) :
      (arrowEndpoint X 1).app (op ⦋1⦌) ((c.map (ArrowsOver.toArrow h)).edge) = h.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
    have hpb : ArrowsOver.toArrow h ≫ arrowEndpoint X 1 =
        ArrowsOver.toInterval h ≫ SSet.yonedaEquiv.symm h.edge := pullback.condition
    rw [hpb, ← Category.assoc, hc_toInt h c, Category.id_comp]
  let σ : Edge.CompStruct (Edge.id S) h₂ h₁ :=
    { simplex := (arrowEndpoint X 1).app (op ⦋2⦌) cS.simplex
      d₂ := by
        have hnat := ConcreteCategory.congr_hom
          ((arrowEndpoint X 1).naturality (SimplexCategory.δ (2 : Fin 3)).op) cS.simplex
        change (arrowEndpoint X 1).app (op ⦋1⦌) ((((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 2) cS.simplex) =
          X.δ 2 ((arrowEndpoint X 1).app (op ⦋2⦌) cS.simplex) at hnat
        refine hnat.symm.trans ?_
        rw [cS.d₂]
        have hf1 : (arrowEndpoint X 1).app (op ⦋0⦌) f_arr = S := by
          have h1 : overcategoryArrow (SSet.const S) ≫ arrowEndpoint X 1 = SSet.const S :=
            (Category.assoc (overcategoryToFixedTargetArrowFiber (SSet.const S)) _ _).trans
              ((congrArg (overcategoryToFixedTargetArrowFiber (SSet.const S) ≫ ·)
                pullback.condition).trans (SSet.comp_const _ _))
          have h2 := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) K_S
          exact h2.trans (by
            rw [SSet.const_app]
            change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op S = S
            rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id,
              X.map_id, types_id_apply])
        have hmap : ((Edge.id f_arr).map (arrowEndpoint X 1)).edge =
            (Edge.id ((arrowEndpoint X 1).app (op ⦋0⦌) f_arr)).edge := by rw [Edge.map_id]
        rw [← Edge.map_edge, hmap, hf1]; rfl
      d₀ := by
        have hnat := ConcreteCategory.congr_hom
          ((arrowEndpoint X 1).naturality (SimplexCategory.δ (0 : Fin 3)).op) cS.simplex
        change (arrowEndpoint X 1).app (op ⦋1⦌) ((((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 0) cS.simplex) =
          X.δ 0 ((arrowEndpoint X 1).app (op ⦋2⦌) cS.simplex) at hnat
        exact hnat.symm.trans (by rw [cS.d₀]; exact ha_proj h₂ c₂)
      d₁ := by
        have hnat := ConcreteCategory.congr_hom
          ((arrowEndpoint X 1).naturality (SimplexCategory.δ (1 : Fin 3)).op) cS.simplex
        change (arrowEndpoint X 1).app (op ⦋1⦌) ((((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 1) cS.simplex) =
          X.δ 1 ((arrowEndpoint X 1).app (op ⦋2⦌) cS.simplex) at hnat
        exact hnat.symm.trans (by rw [cS.d₁]; exact ha_proj h₁ c₁) }
  refine ⟨σ, ?_⟩
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle σ) :=
    (SSet.innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((SSet.innerFibration_iff _).1 inferInstance))
  let : (ArrowsOverTriangle σ).Quasicategory :=
    SSet.quasicategory_of_innerFibration (ArrowsOverTriangle.toTriangle σ)
  let cS_tri : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOverTriangle σ :=
    pullback.lift (SSet.yonedaEquiv.symm cS.simplex) (𝟙 (Δ[2] : SSet.{u + 1}))
      (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp]; rfl)
  let t01 : Edge ((ArrowsOverTriangle.ofVertex₀ σ).app (op ⦋0⦌) K_S)
      ((ArrowsOverTriangle.ofVertex₁ σ).app (op ⦋0⦌) K_S) :=
    ((idArrowOverId S K_S).map (ArrowsOverTriangle.ofEdge₀₁ σ)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ σ) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ σ) (op ⦋0⦌)) _)
  let t12 : Edge ((ArrowsOverTriangle.ofVertex₁ σ).app (op ⦋0⦌) K_S)
      ((ArrowsOverTriangle.ofVertex₂ σ).app (op ⦋0⦌) g_slice) :=
    (c₂.map (ArrowsOverTriangle.ofEdge₁₂ σ)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ σ) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ σ) (op ⦋0⦌)) _)
  let t02 : Edge ((ArrowsOverTriangle.ofVertex₀ σ).app (op ⦋0⦌) K_S)
      ((ArrowsOverTriangle.ofVertex₂ σ).app (op ⦋0⦌) g_slice) :=
    (c₁.map (ArrowsOverTriangle.ofEdge₀₂ σ)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
  have hcS_tri_eq :
      ArrowsOverTriangle.map₀₁ σ (homMk (idArrowOverId S K_S)) ≫
        ArrowsOverTriangle.map₁₂ σ (homMk c₂) =
      ArrowsOverTriangle.map₀₂ σ (homMk c₁) := by
    have h01 : ArrowsOverTriangle.map₀₁ σ (homMk (idArrowOverId S K_S)) = homMk t01 := by
      dsimp only [t01, ArrowsOverTriangle.map₀₁]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    have h12 : ArrowsOverTriangle.map₁₂ σ (homMk c₂) = homMk t12 := by
      dsimp only [t12, ArrowsOverTriangle.map₁₂]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    have h02 : ArrowsOverTriangle.map₀₂ σ (homMk c₁) = homMk t02 := by
      dsimp only [t02, ArrowsOverTriangle.map₀₂]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    rw [h01, h12, h02]
    have hcomp : Edge.CompStruct t01 t12 t02 := by
      refine Edge.CompStruct.mk (SSet.yonedaEquiv cS_tri) ?_ ?_ ?_
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm cS.simplex =
            SSet.yonedaEquiv.symm ((idArrowOverId S K_S).map (ArrowsOverTriangle.ofEdge₀₁ σ)).edge ≫
              ArrowsOverTriangle.toArrow σ
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            ArrowsOverTriangle.ofEdge₀₁_toArrow]
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cS.d₂,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact (idArrowOverId_map_toArrow S K_S).symm
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
          change stdSimplex.δ (2 : Fin 3) =
            SSet.yonedaEquiv.symm ((idArrowOverId S K_S).map (ArrowsOverTriangle.ofEdge₀₁ σ)).edge ≫
              ArrowsOverTriangle.toTriangle σ
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            ArrowsOverTriangle.ofEdge₀₁_toTriangle, ← Category.assoc,
            arrowsOver_edge_toInterval (Edge.id S) (idArrowOverId S K_S), Category.id_comp]
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm cS.simplex =
            SSet.yonedaEquiv.symm (c₂.map (ArrowsOverTriangle.ofEdge₁₂ σ)).edge ≫
              ArrowsOverTriangle.toArrow σ
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            ArrowsOverTriangle.ofEdge₁₂_toArrow]
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cS.d₀,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
          change stdSimplex.δ (0 : Fin 3) =
            SSet.yonedaEquiv.symm (c₂.map (ArrowsOverTriangle.ofEdge₁₂ σ)).edge ≫
              ArrowsOverTriangle.toTriangle σ
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            ArrowsOverTriangle.ofEdge₁₂_toTriangle, ← Category.assoc]
          change stdSimplex.δ (0 : Fin 3) =
            (SSet.yonedaEquiv.symm c₂.edge ≫ ArrowsOver.toInterval h₂) ≫ stdSimplex.δ (0 : Fin 3)
          rw [hc_toInt h₂ c₂, Category.id_comp]
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm cS.simplex =
            SSet.yonedaEquiv.symm (c₁.map (ArrowsOverTriangle.ofEdge₀₂ σ)).edge ≫
              ArrowsOverTriangle.toArrow σ
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            ArrowsOverTriangle.ofEdge₀₂_toArrow]
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cS.d₁,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
          change stdSimplex.δ (1 : Fin 3) =
            SSet.yonedaEquiv.symm (c₁.map (ArrowsOverTriangle.ofEdge₀₂ σ)).edge ≫
              ArrowsOverTriangle.toTriangle σ
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            ArrowsOverTriangle.ofEdge₀₂_toTriangle, ← Category.assoc]
          change stdSimplex.δ (1 : Fin 3) =
            (SSet.yonedaEquiv.symm c₁.edge ≫ ArrowsOver.toInterval h₁) ≫ stdSimplex.δ (1 : Fin 3)
          rw [hc_toInt h₁ c₁, Category.id_comp]
    exact SSet.HomotopyCategory.homMk_comp_homMk hcomp
  have hNatId := idArrowOverId_naturality S P_id φ₂
  rw [hc₁, hc₂, ArrowsOverTriangle.map₁₂_comp_ofSource, ArrowsOverTriangle.map₀₂_comp_ofSource,
    ← Category.assoc _ (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₁ σ) φ₂)] at hcS_tri_eq
  have hNatTri := congrArg (ArrowsOverTriangle.map₀₁ σ) hNatId
  rw [ArrowsOverTriangle.map₀₁_comp_ofTarget, ArrowsOverTriangle.map₀₁_comp_ofSource] at hNatTri
  rw [hNatTri, Category.assoc,
    (P_id.idIso_inv_comp_overEdge (Ph₂.functor.app (op ⦋0⦌) g_slice)).symm,
    ArrowsOverTriangle.map₀₁_comp_ofSource,
    Category.assoc, ← SlicePullback.compIso_hom_spec σ P_id Ph₂ Ph₁ g_slice,
    ← Category.assoc, ← Category.assoc, ← homotopyCategoryMap_comp,
    ← homotopyCategoryMap_comp] at hcS_tri_eq
  let e1 : Edge ((ArrowsOverTriangle.ofVertex₀ σ).app (op ⦋0⦌) (Ph₁.functor.app (op ⦋0⦌) g_slice))
      ((ArrowsOverTriangle.ofVertex₂ σ).app (op ⦋0⦌) g_slice) :=
    ((Ph₁.overEdge g_slice).map (ArrowsOverTriangle.ofEdge₀₂ σ)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ σ) (op ⦋0⦌)) _)
  have he1_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle σ) (SSet.yonedaEquiv.symm e1.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm ((Ph₁.overEdge g_slice).map (ArrowsOverTriangle.ofEdge₀₂ σ)).edge ≫
        ArrowsOverTriangle.toArrow σ)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, Ph₁.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Ph₁.isCartesianEdge_square g_slice
  have hB := (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle σ)
      e1 he1_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle σ _ _)).comp
    (ArrowsOverTriangle.bijective_map_ofVertex₀ σ K_S (Ph₁.functor.app (op ⦋0⦌) g_slice))
  have hProd : (φ₂ ≫ (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) g_slice)).inv) ≫
      (SlicePullback.compIso σ P_id Ph₂ Ph₁ g_slice).hom = φ₁ := by
    apply hB.1
    have he1_eq : homMk e1 = ArrowsOverTriangle.map₀₂ σ (homMk (Ph₁.overEdge g_slice)) := by
      dsimp only [e1, ArrowsOverTriangle.map₀₂]
      rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
    change homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ σ)
        ((φ₂ ≫ (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) g_slice)).inv) ≫
          (SlicePullback.compIso σ P_id Ph₂ Ph₁ g_slice).hom) ≫ homMk e1 =
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ σ) φ₁ ≫ homMk e1
    rw [he1_eq]
    exact hcS_tri_eq
  rw [← hProd]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of `(compIso σ P_id Ph₂ Ph₁ v).inv ≫ (P_id.idIso (Ph₂ v)).hom` with explicit
`mapHomotopyCategory_obj_mk` endpoint transports. -/
private theorem compIso_inv_idIso_naturality {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y : X _⦋0⦌} {h₁ h₂ : Edge S Y} (σ : Edge.CompStruct (Edge.id S) h₂ h₁)
    (P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge))
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge))
    {v w : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (ψ : letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor v) ≫
      ((SlicePullback.compIso σ P_id Ph₂ Ph₁ v).inv ≫
        (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor v).symm) ≫
    (SSet.mapHomotopyCategory Ph₂.functor).map ψ =
    (SSet.mapHomotopyCategory Ph₁.functor).map ψ ≫
    (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor w) ≫
      ((SlicePullback.compIso σ P_id Ph₂ Ph₁ w).inv ≫
        (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) w)).hom) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor w).symm) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let ψ₂ : HomotopyCategory.mk (Ph₂.functor.app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk (Ph₂.functor.app (op ⦋0⦌) w) :=
    eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor v).symm ≫
      (SSet.mapHomotopyCategory Ph₂.functor).map ψ ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor w)
  have h1 := BandedGerbeSliceDescent.compIso_naturality σ P_id Ph₂ Ph₁ ψ
  have h2 := BandedGerbeSliceDescent.idIso_naturality P_id ψ₂
  have hmap : (SSet.mapHomotopyCategory P_id.functor).map ψ₂ =
      eqToHom (congrArg (SSet.mapHomotopyCategory P_id.functor).obj
        (SSet.mapHomotopyCategory_obj_mk Ph₂.functor v).symm) ≫
      (SSet.mapHomotopyCategory P_id.functor).map ((SSet.mapHomotopyCategory Ph₂.functor).map ψ) ≫
      eqToHom (congrArg (SSet.mapHomotopyCategory P_id.functor).obj
        (SSet.mapHomotopyCategory_obj_mk Ph₂.functor w)) := by
    dsimp only [ψ₂]
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rw [hmap] at h2
  have hCombine : ∀ {C : Type (u + 1)} [Category.{u + 1} C]
      {a₁ a₂ b₁ b₂ c₁ c₂ : C}
      (ha : a₁ = a₁) (hb : b₁ = b₁) (hc : c₁ = c₁)
      (ha₂ : a₂ = a₂) (hb₂ : b₂ = b₂) (hb₂' : b₂ = b₂) (hc₂ : c₂ = c₂)
      (i₁ : c₁ ≅ a₁) (i₂ : c₂ ≅ a₂)
      (j₁ : c₁ ⟶ b₁) (j₂ : c₂ ⟶ b₂)
      (f₁ : a₁ ⟶ a₂) (f₂ : b₁ ⟶ b₂) (f₃ : c₁ ⟶ c₂),
      f₃ ≫ i₂.hom = i₁.hom ≫ f₁ →
      (eqToHom hc ≫ f₃ ≫ eqToHom hc₂) ≫ j₂ = j₁ ≫ (eqToHom hb ≫ f₂ ≫ eqToHom hb₂) →
      (eqToHom ha ≫ (i₁.inv ≫ j₁) ≫ eqToHom hb) ≫ f₂ =
        f₁ ≫ (eqToHom ha₂ ≫ (i₂.inv ≫ j₂) ≫ eqToHom hb₂') := by
    rintro C _ _ _ _ _ _ _ _ _ _ _ _ _ _ i₁ i₂ j₁ j₂ f₁ f₂ f₃ h₁' h₂'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂' ⊢
    rw [Category.assoc, ← h₂', Iso.inv_comp_eq, ← Category.assoc, ← h₁',
      Category.assoc, Iso.hom_inv_id_assoc]
  exact hCombine
    (SSet.mapHomotopyCategory_obj_mk Ph₁.functor v)
    (SSet.mapHomotopyCategory_obj_mk Ph₂.functor v).symm
    (congrArg (SSet.mapHomotopyCategory P_id.functor).obj
      (SSet.mapHomotopyCategory_obj_mk Ph₂.functor v).symm)
    (SSet.mapHomotopyCategory_obj_mk Ph₁.functor w)
    (SSet.mapHomotopyCategory_obj_mk Ph₂.functor w)
    (SSet.mapHomotopyCategory_obj_mk Ph₂.functor w).symm
    (congrArg (SSet.mapHomotopyCategory P_id.functor).obj
      (SSet.mapHomotopyCategory_obj_mk Ph₂.functor w))
    (SlicePullback.compIso σ P_id Ph₂ Ph₁ v)
    (SlicePullback.compIso σ P_id Ph₂ Ph₁ w)
    (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) v)).hom
    (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) w)).hom
    ((SSet.mapHomotopyCategory Ph₁.functor).map ψ)
    ((SSet.mapHomotopyCategory Ph₂.functor).map ψ)
    ((SSet.mapHomotopyCategory P_id.functor).map ((SSet.mapHomotopyCategory Ph₂.functor).map ψ))
    h1 h2

set_option maxHeartbeats 800000 in
/-- **Pullback invariance of `inducedSliceEndOfBanding` for arrow-category squares (`#3662`)**:
If two slice morphisms `φ₁ : K_S ⟶ Ph₁.functor g_slice` and `φ₂ : K_S ⟶ Ph₂.functor g_slice` in
`h(X_{/S})` compose with the Cartesian pullback squares `Ph₁`, `Ph₂` to the same morphism in
`h(Fun(Δ¹, X))`, then they induce the **same** slice endomorphism of `K_S × A_S` in
`h((X_{/S})_{/K_S})`, even when `π₁(Map_X(S, Y), h)` is nontrivial. -/
theorem inducedSliceEndOfBanding_eq_of_arrowComp_eq {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {m : ℕ} {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (K_S : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqKS : simplicialJoinInr _ _ ≫ qKS = coprod.desc (SSet.const K_S) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS)) K_S}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS)) A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    {h₁ h₂ : Edge S Y}
    (Ph₁ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₁.edge))
    (φ₁_gm : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hφ₁ : φ₁_gm.inverseImage = Ph₁.functor)
    (Ph₂ : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h₂.edge))
    (φ₂_gm : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hφ₂ : φ₂_gm.inverseImage = Ph₂.functor)
    (bandK :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding φ₁_gm.sourceTopos m K_S A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding φ₁_gm.targetTopos m g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {qg₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqg₁ : simplicialJoinInr _ _ ≫ qg₁ =
      coprod.desc (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimg₁ : IsLimitDiagram qg₁)
    {πg₁₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qg₁))
      (Ph₁.functor.app (op ⦋0⦌) g_slice)}
    {πg₁₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qg₁)) A_S.val}
    (hg₁₁ : SSet.yonedaEquiv.symm πg₁₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg₁)
    (hg₁₂ : SSet.yonedaEquiv.symm πg₁₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg₁)
    {qg₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqg₂ : simplicialJoinInr _ _ ≫ qg₂ =
      coprod.desc (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimg₂ : IsLimitDiagram qg₂)
    {πg₂₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qg₂))
      (Ph₂.functor.app (op ⦋0⦌) g_slice)}
    {πg₂₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qg₂)) A_S.val}
    (hg₂₁ : SSet.yonedaEquiv.symm πg₂₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg₂)
    (hg₂₂ : SSet.yonedaEquiv.symm πg₂₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg₂)
    [cartSliceG1 : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    [cartSliceG2 : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    (φ₁ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph₁.functor.app (op ⦋0⦌) g_slice))
    (φ₂ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph₂.functor.app (op ⦋0⦌) g_slice))
    (hArrowEq :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ₁ ≫
          homMk (slicePullbackArrowEdge Ph₁ g_slice) =
        (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ₂ ≫
          homMk (slicePullbackArrowEdge Ph₂ g_slice)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) :=
      hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    let bandg₁ := gerbeBanding_slicePullback hX Ph₁ φ₁_gm hφ₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg hqg₁ hlimg₁ hg₁₁ hg₁₂
      (cartSliceGS := cartSliceG1)
    let bandg₂ := gerbeBanding_slicePullback hX Ph₂ φ₂_gm hφ₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg hqg₂ hlimg₂ hg₂₁ hg₂₂
      (cartSliceGS := cartSliceG2)
    inducedSliceEndOfBanding φ₁_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂ hqg₁ hlimg₁ hg₁₁ hg₁₂
      bandK bandg₁ φ₁ =
    inducedSliceEndOfBanding φ₁_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂ hqg₂ hlimg₂ hg₂₁ hg₂₂
      bandK bandg₂ φ₂ := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  let hXS := φ₁_gm.sourceTopos
  let bandg₁ := gerbeBanding_slicePullback hX Ph₁ φ₁_gm hφ₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
    A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg hqg₁ hlimg₁ hg₁₁ hg₁₂
    (cartSliceGS := cartSliceG1)
  let bandg₂ := gerbeBanding_slicePullback hX Ph₂ φ₂_gm hφ₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
    A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg hqg₂ hlimg₂ hg₂₁ hg₂₂
    (cartSliceGS := cartSliceG2)
  let P_id : SlicePullback (SSet.const S) (SSet.const S) (SSet.yonedaEquiv.symm (Edge.id S).edge) :=
    (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (Edge.id S)).some
  obtain ⟨σ, hφ_relation⟩ :=
    exists_compStruct_and_slice_relation_of_arrowComp_eq K_S g_slice P_id Ph₁ Ph₂ φ₁ φ₂ hArrowEq
  -- Step 2: Obtain the coherent homotopy `H' : X_{/Y} ⟶ Fun(Δ¹, X_{/S})` and deduce equality of
  -- `inducedSliceEndOfBanding` via `canonicalSphereHomotopyGroupTotalMap_comp`!
  obtain ⟨H', hH0, hH1, hHv⟩ := exists_slicePullback_homotopy_of_compStruct hX σ P_id Ph₁ Ph₂
  let eH (v : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      Edge (Ph₁.functor.app (op ⦋0⦌) v) (Ph₂.functor.app (op ⦋0⦌) v) :=
    (arrowVertexEdge (H'.app (op ⦋0⦌) v)).ofEq
      (ConcreteCategory.congr_hom (congr_app hH0 (op ⦋0⦌)) v)
      (ConcreteCategory.congr_hom (congr_app hH1 (op ⦋0⦌)) v)
  let Q_H : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    bandg.piData.q ≫ H'
  have hQ_H : simplicialJoinInr _ _ ≫ Q_H =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (eH g_slice)) := by
    dsimp only [Q_H]
    rw [← Category.assoc, bandg.piData.hq, SSet.const_comp]
    congr 1
    rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq]
    change H'.app (op ⦋0⦌) g_slice =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) _ (SSet.yonedaEquiv.symm (arrowVertexEdge (H'.app (op ⦋0⦌) g_slice)).edge)
    rw [arrowVertexEdge_edge_eq]
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨hq1_eq0, _, hProj10⟩ :=
    gerbeBanding_slicePullback_aux_iso_proj φ₁_gm A_S A_Y g_slice hqgY hlimgY hgY₁ hgY₂ bandg
      Ph₁.functor hφ₁
      (slicePullbackConstantIso hX Ph₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY)
      (isMonHom_slicePullbackConstantIso hX Ph₁ φ₁_gm hφ₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
        A_S hAS A_Y hAY)
      hqg₁ hlimg₁ hg₁₁ hg₁₂ (cart := cartSliceG1)
  obtain ⟨hq2_eq0, _, hProj20⟩ :=
    gerbeBanding_slicePullback_aux_iso_proj φ₂_gm A_S A_Y g_slice hqgY hlimgY hgY₁ hgY₂ bandg
      Ph₂.functor hφ₂
      (slicePullbackConstantIso hX Ph₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY)
      (isMonHom_slicePullbackConstantIso hX Ph₂ φ₂_gm hφ₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
        A_S hAS A_Y hAY)
      hqg₂ hlimg₂ hg₂₁ hg₂₂ (cart := cartSliceG2)
  have hq1_eq : bandg₁.piData.q = bandg.piData.q ≫ Ph₁.functor := hq1_eq0
  have hq2_eq : bandg₂.piData.q = bandg.piData.q ≫ Ph₂.functor := hq2_eq0
  have hProj1 :
      homMk (bandg₁.piData.τ.map (simplicialOvercategoryProjection
          (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))).map bandg₁.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πg₁₁)) ≫
        homMk πg₁₂ =
      eqToHom (show HomotopyCategory.mk
          ((simplicialOvercategoryProjection
            (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
            (cotensorEvaluation bandg₁.piData.q bandg₁.piData.hq (boundaryLastVertex (m + 1)))) =
          (SSet.mapHomotopyCategory Ph₁.functor).obj
            (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) from
        (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex, hq1_eq, ← Category.assoc,
            SSet.yonedaEquiv_comp])).trans
        (SSet.mapHomotopyCategory_obj_mk Ph₁.functor _).symm) ≫
        (SSet.mapHomotopyCategory Ph₁.functor).map
          (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)) =
              HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const g_slice)).app (op ⦋0⦌)
                (cotensorEvaluation bandg.piData.q bandg.piData.hq (boundaryLastVertex (m + 1)))) from
            (congrArg HomotopyCategory.mk (by
              rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
                simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
            homMk (bandg.piData.τ.map (simplicialOvercategoryProjection (SSet.const g_slice))) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const g_slice))).map
              bandg.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πgY₁)) ≫
            homMk πgY₂) ≫
        (slicePullbackConstantIso hX Ph₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom :=
    hProj10
  have hProj2 :
      homMk (bandg₂.piData.τ.map (simplicialOvercategoryProjection
          (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))).map bandg₂.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πg₂₁)) ≫
        homMk πg₂₂ =
      eqToHom (show HomotopyCategory.mk
          ((simplicialOvercategoryProjection
            (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
            (cotensorEvaluation bandg₂.piData.q bandg₂.piData.hq (boundaryLastVertex (m + 1)))) =
          (SSet.mapHomotopyCategory Ph₂.functor).obj
            (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) from
        (congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex, hq2_eq, ← Category.assoc,
            SSet.yonedaEquiv_comp])).trans
        (SSet.mapHomotopyCategory_obj_mk Ph₂.functor _).symm) ≫
        (SSet.mapHomotopyCategory Ph₂.functor).map
          (eqToHom (show HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)) =
              HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const g_slice)).app (op ⦋0⦌)
                (cotensorEvaluation bandg.piData.q bandg.piData.hq (boundaryLastVertex (m + 1)))) from
            (congrArg HomotopyCategory.mk (by
              rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
                simplicialOvercategoryProjection_overcategoryVertex])).symm) ≫
            homMk (bandg.piData.τ.map (simplicialOvercategoryProjection (SSet.const g_slice))) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const g_slice))).map
              bandg.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πgY₁)) ≫
            homMk πgY₂) ≫
        (slicePullbackConstantIso hX Ph₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom :=
    hProj20
  have hQH0 : Q_H ≫ arrowEndpoint _ 0 = bandg₁.piData.q := by
    dsimp only [Q_H]; rw [Category.assoc, hH0, hq1_eq]
  have hQH1 : Q_H ≫ arrowEndpoint _ 1 = bandg₂.piData.q := by
    dsimp only [Q_H]; rw [Category.assoc, hH1, hq2_eq]
  have hlimQH0 : IsLimitDiagram (Q_H ≫ arrowEndpoint _ 0) := hQH0 ▸ bandg₁.piData.hlim
  have hlimQH1 : IsLimitDiagram (Q_H ≫ arrowEndpoint _ 1) := hQH1 ▸ bandg₂.piData.hlim
  -- Compare `bandg₁` and `bandg₂` along `Q_H` by precomposing with `bandg₁.piData.τ.map πg₁`!
  have hBandTransport :
      canonicalSphereHomotopyGroupTotalMap hXS bandg₁.piData bandg₂.piData hQ_H hlimQH0 hlimQH1 ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))).map bandg₂.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πg₂₁)) ≫
        homMk πg₂₂ =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))).map bandg₁.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πg₁₁)) ≫
        homMk πg₁₂ := by
    have h1conn : IsNConnective (connectivityDegreeOfInt (0 + 1))
        (bandg₁.piData.τ.map (simplicialOvercategoryProjection
          (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))) :=
      hXS.isNConnective_map_of_isLocalizationMorphism_zero bandg₁.piData.τ bandg₁.piData.hτ
    have hbij := bijective_homMk_comp_of_isIso_nativePrecomposition
      (bandg₁.piData.τ.map (simplicialOvercategoryProjection
        (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))))
      (hXS.connectivityAmbient.isIso_nativePrecomposition _ h1conn (isTruncatedObject_zero_val A_S))
    apply hbij.1
    dsimp only
    have hτ_comp :
        homMk (bandg₁.piData.τ.map (simplicialOvercategoryProjection
            (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))) ≫
          canonicalSphereHomotopyGroupTotalMap hXS bandg₁.piData bandg₂.piData hQ_H hlimQH0 hlimQH1 =
        eqToHom (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex, hq1_eq, ← Category.assoc,
              SSet.yonedaEquiv_comp])) ≫
          homMk (eH (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          eqToHom (congrArg HomotopyCategory.mk (by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex, hq2_eq, ← Category.assoc,
              SSet.yonedaEquiv_comp])).symm ≫
          homMk (bandg₂.piData.τ.map (simplicialOvercategoryProjection
            (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))) := by
      -- Specialize `sphereHomotopyGroupTotalMap_comp_τ` using `hQH0` and `hQH1`!
      have hτ0 := sphereHomotopyGroupTotalMap_comp_τ hXS hQ_H (boundaryLastVertex (m + 1))
        (bandg₁.piData.transportedTruncation (sphereCotensorArrowCone_base_zero hQ_H) hlimQH0)
        (bandg₂.piData.transportedTruncation (sphereCotensorArrowCone_base_one hQ_H) hlimQH1)
        (bandg₁.piData.isLocalizationMorphism_transportedTruncation _ hlimQH0)
        bandg₂.piData.isTruncatedObject
      have hKey {q₁' q₂' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
            simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
          (hq1 : q₁' = bandg₁.piData.q) (hq2 : q₂' = bandg₂.piData.q)
          (h1 : simplicialJoinInr _ _ ≫ q₁' = SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))
          (h2 : simplicialJoinInr _ _ ≫ q₂' = SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice))
          (hl1 : IsLimitDiagram q₁') (hl2 : IsLimitDiagram q₂') :
          homMk ((bandg₁.piData.transportedTruncation h1 hl1).map
            (simplicialOvercategoryProjection (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))) =
          eqToHom (by subst hq1; rfl) ≫
            homMk (bandg₁.piData.τ.map
              (simplicialOvercategoryProjection (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))) ∧
          homMk ((bandg₂.piData.transportedTruncation h2 hl2).map
            (simplicialOvercategoryProjection (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))) =
          eqToHom (by subst hq2; rfl) ≫
            homMk (bandg₂.piData.τ.map
              (simplicialOvercategoryProjection (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))) := by
        subst hq1 hq2
        constructor
        · rw [eqToHom_refl, Category.id_comp]
          have htr := congrArg (homotopyCategoryMap (simplicialOvercategoryProjection
              (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))))
            (SphereHomotopyGroupData.homMk_transportedTruncation bandg₁.piData h1 hl1)
          have hproj := cotensorComparisonIso_projection h1 hl1 bandg₁.piData.hq bandg₁.piData.hlim
            (boundaryLastVertex (m + 1))
          rw [limitConeApexIso_refl] at hproj
          have hcot1 : (simplicialOvercategoryProjection
              (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
              (cotensorEvaluation bandg₁.piData.q h1 (boundaryLastVertex (m + 1))) =
              SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg₁.piData.q) := by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex]
          have hIsoId : homotopyCategoryMap (simplicialOvercategoryProjection
              (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice)))
              (cotensorComparisonIso h1 hl1 bandg₁.piData.hq bandg₁.piData.hlim
                (boundaryLastVertex (m + 1))).hom = 𝟙 _ := by
            have hL := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk hcot1) ≫ k ≫
              eqToHom (congrArg HomotopyCategory.mk hcot1).symm) hproj
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id] using hL
          rw [homotopyCategoryMap_comp, hIsoId, Category.id_comp] at htr
          exact htr
        · rw [eqToHom_refl, Category.id_comp]
          have htr := congrArg (homotopyCategoryMap (simplicialOvercategoryProjection
              (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice))))
            (SphereHomotopyGroupData.homMk_transportedTruncation bandg₂.piData h2 hl2)
          have hproj := cotensorComparisonIso_projection h2 hl2 bandg₂.piData.hq bandg₂.piData.hlim
            (boundaryLastVertex (m + 1))
          rw [limitConeApexIso_refl] at hproj
          have hcot2 : (simplicialOvercategoryProjection
              (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
              (cotensorEvaluation bandg₂.piData.q h2 (boundaryLastVertex (m + 1))) =
              SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg₂.piData.q) := by
            rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
              simplicialOvercategoryProjection_overcategoryVertex]
          have hIsoId : homotopyCategoryMap (simplicialOvercategoryProjection
              (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))
              (cotensorComparisonIso h2 hl2 bandg₂.piData.hq bandg₂.piData.hlim
                (boundaryLastVertex (m + 1))).hom = 𝟙 _ := by
            have hL := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk hcot2) ≫ k ≫
              eqToHom (congrArg HomotopyCategory.mk hcot2).symm) hproj
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id] using hL
          rw [homotopyCategoryMap_comp, hIsoId, Category.id_comp] at htr
          exact htr
      obtain ⟨ht1', ht2'⟩ := hKey hQH0 hQH1 (sphereCotensorArrowCone_base_zero hQ_H)
        (sphereCotensorArrowCone_base_one hQ_H) hlimQH0 hlimQH1
      rw [ht1', ht2'] at hτ0
      have hApexEdge : (sphereCotensorApexEdge Q_H).edge =
          (eH (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))).edge := by
        change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q ≫ H'))).edge =
          (arrowVertexEdge (H'.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)))).edge
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hEdgeKey {a₁ a₂ b₁ b₂ :
            (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (ha : a₁ = a₂) (hb : b₁ = b₂)
          {e1 : Edge a₁ b₁} {e2 : Edge a₂ b₂} (he : e1.edge = e2.edge) :
          homMk e1 = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e2 ≫
            eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
        subst ha hb
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
      have hSp := hEdgeKey
        (by rw [hQH0, hq1_eq, ← Category.assoc, SSet.yonedaEquiv_comp])
        (by rw [hQH1, hq2_eq, ← Category.assoc, SSet.yonedaEquiv_comp])
        hApexEdge
      rw [hSp] at hτ0
      have hCotEq0 :
          HomotopyCategory.mk ((simplicialOvercategoryProjection
              (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
            (cotensorEvaluation bandg₁.piData.q bandg₁.piData.hq (boundaryLastVertex (m + 1)))) =
          HomotopyCategory.mk ((simplicialOvercategoryProjection
              (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
            (cotensorEvaluation (Q_H ≫ arrowEndpoint _ 0) (sphereCotensorArrowCone_base_zero hQ_H)
              (boundaryLastVertex (m + 1)))) :=
        congrArg HomotopyCategory.mk (by
          rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex,
            cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
            simplicialOvercategoryProjection_overcategoryVertex, hQH0])
      have hLeft := congrArg (eqToHom hCotEq0 ≫ ·) hτ0
      dsimp only [canonicalSphereHomotopyGroupTotalMap]
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hLeft
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))).map bandg₂.iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πg₂₁)) ≫
      homMk πg₂₂) hτ_comp).trans ?_
    refine Eq.trans ?_ hProj1.symm
    have hq1_cot :
        (simplicialOvercategoryProjection
            (SSet.const (Ph₁.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
          (cotensorEvaluation bandg₁.piData.q bandg₁.piData.hq (boundaryLastVertex (m + 1))) =
        Ph₁.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex, hq1_eq, ← Category.assoc,
        SSet.yonedaEquiv_comp]
    have hq2_cot :
        (simplicialOvercategoryProjection
            (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice))).app (op ⦋0⦌)
          (cotensorEvaluation bandg₂.piData.q bandg₂.piData.hq (boundaryLastVertex (m + 1))) =
        Ph₂.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex, hq2_eq, ← Category.assoc,
        SSet.yonedaEquiv_comp]
    have hL2 :
        (eqToHom (congrArg HomotopyCategory.mk hq1_cot) ≫
          homMk (eH (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          eqToHom (congrArg HomotopyCategory.mk hq2_cot).symm ≫
          homMk (bandg₂.piData.τ.map (simplicialOvercategoryProjection
            (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice))))) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
            (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))).map bandg₂.iso.hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πg₂₁)) ≫
          homMk πg₂₂ =
        eqToHom (congrArg HomotopyCategory.mk hq1_cot) ≫
          homMk (eH (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          eqToHom (congrArg HomotopyCategory.mk hq2_cot).symm ≫
          (homMk (bandg₂.piData.τ.map (simplicialOvercategoryProjection
              (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))) ≫
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
              (SSet.const (Ph₂.functor.app (op ⦋0⦌) g_slice)))).map bandg₂.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πg₂₁)) ≫
            homMk πg₂₂) := by
      simp only [Category.assoc]
    -- Naturality of `v ↦ homMk (eH v)` on `w` combined with `compIso_inv_idIso_pullbackConstantSliceIso`!
    let w : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q)) ⟶
        HomotopyCategory.mk A_Y.val :=
      eqToHom (congrArg HomotopyCategory.mk (by
        rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
          simplicialOvercategoryProjection_overcategoryVertex])).symm ≫
      homMk (bandg.piData.τ.map (simplicialOvercategoryProjection (SSet.const g_slice))) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const g_slice))).map
        bandg.iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πgY₁)) ≫
      homMk πgY₂
    have hNat_obj :
        (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          homMk (eH (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))).symm) ≫
        (SSet.mapHomotopyCategory Ph₂.functor).map w =
        (SSet.mapHomotopyCategory Ph₁.functor).map w ≫
        (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor A_Y.val) ≫
          homMk (eH A_Y.val) ≫
          eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor A_Y.val).symm) := by
      have hStep := compIso_inv_idIso_naturality σ P_id Ph₁ Ph₂ w
      exact (congrArg (fun u ↦ (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor _) ≫
        u ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor _).symm) ≫
        (SSet.mapHomotopyCategory Ph₂.functor).map w) (hHv _)).trans
        (hStep.trans (congrArg (fun u ↦ (SSet.mapHomotopyCategory Ph₁.functor).map w ≫
          (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor A_Y.val) ≫
            u ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor A_Y.val).symm))
          (hHv A_Y.val).symm))
    have hEnd_A :
        (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor A_Y.val) ≫
          homMk (eH A_Y.val) ≫
          eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor A_Y.val).symm) ≫
        (slicePullbackConstantIso hX Ph₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom =
        (slicePullbackConstantIso hX Ph₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom := by
      have key : ∀ (aS : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
          (haS : aS = overcategoryVertex πS₁)
          (aY : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
          (haY : aY = overcategoryVertex πY₁),
          (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor aY) ≫
            ((SlicePullback.compIso σ P_id Ph₂ Ph₁ aY).inv ≫
              (P_id.idIso (Ph₂.functor.app (op ⦋0⦌) aY)).hom) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor aY).symm) ≫
          (eqToIso (congrArg (fun v ↦ (SSet.mapHomotopyCategory Ph₂.functor).obj
              (HomotopyCategory.mk v)) haY) ≪≫
            eqToIso (SSet.mapHomotopyCategory_obj_mk Ph₂.functor (overcategoryVertex πY₁)) ≪≫
            pullbackConstantSliceIso hX Ph₂ hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂ ≪≫
            eqToIso (congrArg HomotopyCategory.mk haS.symm)).hom =
          (eqToIso (congrArg (fun v ↦ (SSet.mapHomotopyCategory Ph₁.functor).obj
              (HomotopyCategory.mk v)) haY) ≪≫
            eqToIso (SSet.mapHomotopyCategory_obj_mk Ph₁.functor (overcategoryVertex πY₁)) ≪≫
            pullbackConstantSliceIso hX Ph₁ hqY hlimY hY₁ hY₂ hqS hlimS hS₁ hS₂ ≪≫
            eqToIso (congrArg HomotopyCategory.mk haS.symm)).hom := by
        rintro _ rfl _ rfl
        have hSub : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {x₁ x₂ y₁ y₂ z : C}
            (hx : x₁ = x₂) (hy : y₁ = y₂) (f : x₂ ⟶ y₂) (g : y₂ ⟶ z) (h : x₂ ⟶ z),
            f ≫ g = h →
            (eqToHom hx ≫ f ≫ eqToHom hy.symm) ≫ eqToHom hy ≫ g = eqToHom hx ≫ h := by
          rintro C _ _ _ _ _ _ rfl rfl f g h hfg
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, hfg]
        simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.trans_hom, eqToIso.hom]
        exact hSub (SSet.mapHomotopyCategory_obj_mk Ph₁.functor (overcategoryVertex πY₁))
          (SSet.mapHomotopyCategory_obj_mk Ph₂.functor (overcategoryVertex πY₁)) _ _ _
          (compIso_inv_idIso_pullbackConstantSliceIso hX σ P_id Ph₁ Ph₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂)
      dsimp only [slicePullbackConstantIso]
      exact (congrArg (fun u ↦ (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor A_Y.val) ≫
        u ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor A_Y.val).symm) ≫ _)
        (hHv A_Y.val)).trans (key A_S.val hAS A_Y.val hAY)
    have hMain :
        (eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₁.functor
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          homMk (eH (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))) ≫
          eqToHom (SSet.mapHomotopyCategory_obj_mk Ph₂.functor
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ bandg.piData.q))).symm) ≫
        (SSet.mapHomotopyCategory Ph₂.functor).map w ≫
        (slicePullbackConstantIso hX Ph₂ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom =
        (SSet.mapHomotopyCategory Ph₁.functor).map w ≫
        (slicePullbackConstantIso hX Ph₁ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY).hom := by
      rw [← Category.assoc, hNat_obj, Category.assoc, hEnd_A]
    refine hL2.trans ?_
    rw [hProj2]
    have hEqClose : ∀ {C : Type (u + 1)} [Category.{u + 1} C]
        {a b b' c c' d e : C}
        (p₁ : a = b) (p₂ : c = d) (p₃ : d = c') (p₄ : a = b')
        (q₁ : b' = b) (q₂ : c = c')
        (f : b ⟶ c) (g : c' ⟶ e) (h : b' ⟶ e),
        (eqToHom q₁ ≫ f ≫ eqToHom q₂) ≫ g = h →
        eqToHom p₁ ≫ f ≫ eqToHom p₂ ≫ eqToHom p₃ ≫ g = eqToHom p₄ ≫ h := by
      rintro C _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _ f g h hfg
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfg ⊢
      exact hfg
    exact hEqClose _ _ _ _ _ _ _ _ _ hMain
  -- Now finish via `constantSliceRepresentableEquiv.injective` + `sliceSourceHom_inducedSliceEndOfEdge_comp`
  -- + `canonicalSphereHomotopyGroupTotalMap_comp`!
  apply (constantSliceRepresentableEquiv hqKS hlimKS hKS₁ hKS₂
    (HomotopyCategory.mk (overcategoryVertex πKS₁))).injective
  rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply]
  let e₁ : Edge K_S (Ph₁.functor.app (op ⦋0⦌) g_slice) :=
    (exists_edge_of_homotopyCategory_hom φ₁).choose
  let e₂ : Edge K_S (Ph₂.functor.app (op ⦋0⦌) g_slice) :=
    (exists_edge_of_homotopyCategory_hom φ₂).choose
  let P₁ := (nonempty_slicePullback hXS.connectivityAmbient.isCartesianFibration e₁).some
  let P₂ := (nonempty_slicePullback hXS.connectivityAmbient.isCartesianFibration e₂).some
  let hQ₁ := (exists_sphereCotensorArrowCone hXS (m + 1) e₁).choose_spec
  let hQ₂ := (exists_sphereCotensorArrowCone hXS (m + 1) e₂).choose_spec
  have hEnd₁ := sliceSourceHom_inducedSliceEndOfEdge_comp hXS A_S hqKS hlimKS hKS₁ hKS₂
    hqg₁ hlimg₁ hg₁₁ hg₁₂ bandK bandg₁ P₁ hQ₁.1 hQ₁.2.2.1 hQ₁.2.2.2
  have hEnd₂ := sliceSourceHom_inducedSliceEndOfEdge_comp hXS A_S hqKS hlimKS hKS₁ hKS₂
    hqg₂ hlimg₂ hg₂₁ hg₂₂ bandK bandg₂ P₂ hQ₂.1 hQ₂.2.2.1 hQ₂.2.2.2
  refine Eq.trans hEnd₁ (Eq.trans ?_ hEnd₂.symm)
  have hcomp_edges : homMk e₁ ≫ homMk (eH g_slice) = homMk e₂ := by
    have h1 : homMk e₁ = φ₁ := (exists_edge_of_homotopyCategory_hom φ₁).choose_spec
    have h2 : homMk e₂ = φ₂ := (exists_edge_of_homotopyCategory_hom φ₂).choose_spec
    rw [h1, h2, hHv]
    exact hφ_relation
  refine congrArg ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const K_S))).map bandK.iso.inv ≫ ·) ?_
  have hComp := canonicalSphereHomotopyGroupTotalMap_comp hXS hcomp_edges bandK.piData bandg₁.piData
    bandg₂.piData hQ₁.1 hQ₁.2.2.1 hQ₁.2.2.2 hQ_H hlimQH0 hlimQH1 hQ₂.1 hQ₂.2.2.1 hQ₂.2.2.2
  exact (congrArg (canonicalSphereHomotopyGroupTotalMap hXS bandK.piData bandg₁.piData
      hQ₁.1 hQ₁.2.2.1 hQ₁.2.2.2 ≫ ·) hBandTransport.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hComp))

end ArrowIdentityBandInvariance

end

end HigherToposTheory.BandedGerbeArrowInvariance
