module

public import HigherToposTheory.Chapter6.LocalModelStructure.DiagonalFibration
public import HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse
public import HigherToposTheory.Chapter6.LocalModelStructure.SheafRestriction
public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.InfinityConnectiveLifting
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-!
# Local equivalences, `∞`-connective morphisms, and HTT Proposition 6.5.2.14

This module discharges the final remaining hypothesis `hconn` of
`exists_categoricalEquivalence_hypercompletion_localModel_injective` and proves
[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688)
unconditionally:

1. **Strict diagrams in `N(A'°)` and pointwise evaluation**
   (`strictBifibrantNerve`, `strictBifibrantNerve_comp_theta_evalAtVertex`): any ordinary
   diagram `D : A ⥤ Cᵒᵖ ⥤ SSet.{u}` of `I`-bifibrant presheaves induces a map
   `ULift (N(A)) ⟶ bifibrantNerve I` whose postcomposition with `θ = injectivePresheafComparison`
   and evaluation at a vertex `v` of `N(C)ᵒᵖ` agrees on the nose with `strictKanDiagramNerve`
   applied to the pointwise evaluation of `D`.
2. **Representing the diagonal in `Shv(N(C))`**
   (`exists_sheafEdge_fibrantDiagonal`): for any injective fibration `p : E ⟶ B` between
   `I`-bifibrant sheaves, the strict pullback square of `p` against itself evaluates pointwise
   to a strict pullback square of Kan complexes along Kan fibrations, hence is a pullback in
   `P(N(C))` (`isPullbackSquare_strictKanSquareNerve`, `isLimitDiagram_functorSpaces_iff`) and
   represents the diagonal of `θ(p)` in `Shv(N(C))`. Comparing with `fibrantDiagonal p` via the
   objectwise weak equivalences `constPathMap` and `diagTargetComp` shows that `θ(fibrantDiagonal p)`
   lies in `Shv(N(C))` and represents the diagonal of `θ(p)` in `Shv(N(C))`.
3. **Connectivity comparison (`hconn`)**
   (`mem_localEquivalenceEdges_iff_mem_infinityConnectiveEdges`): combining the degree-0
   characterization (`LocallySurjectiveConverse`), the fibrant-diagonal lifting induction
   (`DiagonalFibration`), and HTT Proposition 6.5.1.18 (`ConnectivityAmbient.isNConnective_succ_iff`,
   `ConnectivityAmbient.isNConnective_top_diagonal`), an edge `s` of `N(A'°)` over `Shv(N(C))` is
   a local equivalence if and only if its image in `Shv(N(C))` is `∞`-connective.
4. **Unconditional HTT Proposition 6.5.2.14**:
   - `exists_categoricalEquivalence_hypercompletion_localModel_unconditional`
   - `isInfinityTopos_bifibrantNerve_localModel`
   - `hypercompletion_bifibrantNerve_localModel_eq_top`
   - `exists_localModelStructure_hypercompletion`
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet MonoidalClosed MonoidalCategory
  CartesianMonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams
  HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.SiteSheaves
  HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
open scoped Simplicial SimplicialSelfEnrichment CategoryTheory.Prod

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherToposTheory.LocalModelStructure

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable {C : Type u} [SmallCategory C]

/-! ### Section 1: Strict diagrams in `bifibrantNerve I` and pointwise evaluation -/

section StrictBifibrantNerve

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))

/-- View a strict diagram of `I`-bifibrant simplicial presheaves as an ordinary functor into the
underlying category of `BifibrantSubcategory I`. -/
def strictBifibrantFunctor {A : Type u} [SmallCategory A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    A ⥤ ForgetEnrichment SSet.{u} (BifibrantSubcategory I) where
  obj a := ForgetEnrichment.of SSet.{u} ⟨D.obj a, hD a⟩
  map f := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (D.map f))
  map_id a := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (𝟙 _), ForgetEnrichment.homTo_id]
    congr 1
    change eHomEquiv SSet.{u} (D.map (𝟙 a)) = eId SSet.{u} (D.obj a)
    rw [D.map_id, eHomEquiv_id]
  map_comp f g := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (_ ≫ _), ForgetEnrichment.homTo_comp,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    congr 1
    change eHomEquiv SSet.{u} (D.map (f ≫ g)) =
      (λ_ (𝟙_ SSet.{u})).inv ≫ (eHomEquiv SSet.{u} (D.map f) ⊗ₘ eHomEquiv SSet.{u} (D.map g)) ≫
        eComp SSet.{u} (D.obj _) (D.obj _) (D.obj _)
    rw [D.map_comp, eHomEquiv_comp]

/-- The ordinary nerve map induced by a strict diagram of `I`-bifibrant simplicial presheaves. -/
def strictBifibrantOrdinaryNerve {A : Type u} [SmallCategory A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) ⟶
      nerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I)) where
  app _ := ↾fun c ↦ c.down ⋙ strictBifibrantFunctor I D hD
  naturality _ _ _ := rfl

/-- The coherent nerve map induced by a strict diagram of `I`-bifibrant simplicial presheaves. -/
def strictBifibrantNerve {A : Type u} [SmallCategory A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) ⟶ bifibrantNerve I :=
  strictBifibrantOrdinaryNerve I D hD ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))

/-- `strictBifibrantNerve` is compatible with reindexing along a functor `G : A' ⥤ A`. -/
@[reassoc]
theorem strictBifibrantNerve_restrict {A A' : Type u} [SmallCategory A] [SmallCategory A']
    (G : A' ⥤ A) (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫ strictBifibrantNerve I D hD =
      strictBifibrantNerve I (G ⋙ D) (fun a ↦ hD (G.obj a)) := by
  ext _ _
  rfl

/-- The vertex of `bifibrantNerve I` corresponding to an `I`-bifibrant presheaf `F`. -/
def strictBifibrantVertex (F : Cᵒᵖ ⥤ SSet.{u}) (hF : BifibrantFor I F) :
    (bifibrantNerve I) _⦋0⦌ :=
  (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{u} ⟨F, hF⟩)

theorem strictBifibrantNerve_vertex {A : Type u} [SmallCategory A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a)) (a : A) :
    (strictBifibrantNerve I D hD).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a)) =
      strictBifibrantVertex I (D.obj a) (hD a) := by
  apply (simplicialNerveVertexEquiv _).injective
  rw [strictBifibrantVertex, Equiv.apply_symm_apply]
  rfl

/-- The walking-arrow functor `ULift (Fin 2) ⥤ Cᵒᵖ ⥤ SSet.{u}` picking out a morphism `p : E ⟶ B`. -/
def arrPresheafFunctor {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    ULift.{u} (Fin 2) ⥤ Cᵒᵖ ⥤ SSet.{u} where
  obj k := match k.down with
    | 0 => E
    | 1 => B
  map {a b} h := match a, b with
    | ⟨0⟩, ⟨0⟩ => 𝟙 E
    | ⟨1⟩, ⟨1⟩ => 𝟙 B
    | ⟨0⟩, ⟨1⟩ => p
    | ⟨1⟩, ⟨0⟩ => absurd (ULift.up_le.{u, 0}.1 (leOfHom h)) (by decide)
  map_id a := by obtain ⟨a⟩ := a; fin_cases a <;> rfl
  map_comp {a b c} h₁ h₂ := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    have h₁' := ULift.up_le.{u, 0}.1 (leOfHom h₁)
    have h₂' := ULift.up_le.{u, 0}.1 (leOfHom h₂)
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      first
      | exact absurd h₁' (by decide)
      | exact absurd h₂' (by decide)
      | exact (Category.id_comp _).symm

theorem arrPresheafFunctor_bifibrant {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E)
    (hB : BifibrantFor I B) (p : E ⟶ B) (k : ULift.{u} (Fin 2)) :
    BifibrantFor I ((arrPresheafFunctor p).obj k) := by
  obtain ⟨k⟩ := k; fin_cases k
  · exact hE
  · exact hB

/-- Canonical nerve map `Δ[1] ⟶ ULift (N(ULift (Fin 2)))`. -/
def uliftFin2NerveLift :
    (Δ[1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
  (stdSimplex.isoNerve 1).hom ≫
    { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙
        { obj k := ⟨k.down⟩
          map h := homOfLE (X := ULift.{u} (Fin 2)) (leOfHom (X := ULift.{u + 1} (Fin 2)) h) })
      naturality _ _ _ := rfl }

/-- The edge `Δ[1] ⟶ bifibrantNerve I` associated to a morphism `p : E ⟶ B` between
`I`-bifibrant presheaves. -/
def strictBifibrantArrow {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    (p : E ⟶ B) : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I :=
  uliftFin2NerveLift ≫
    strictBifibrantNerve I (arrPresheafFunctor p) (arrPresheafFunctor_bifibrant I hE hB p)

theorem strictBifibrantArrow_source {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E)
    (hB : BifibrantFor I B) (p : E ⟶ B) :
    edgeSource (strictBifibrantArrow I hE hB p) = strictBifibrantVertex I E hE := by
  apply (simplicialNerveVertexEquiv _).injective
  rw [strictBifibrantVertex, Equiv.apply_symm_apply]
  rfl

theorem strictBifibrantArrow_target {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E)
    (hB : BifibrantFor I B) (p : E ⟶ B) :
    edgeTarget (strictBifibrantArrow I hE hB p) = strictBifibrantVertex I B hB := by
  apply (simplicialNerveVertexEquiv _).injective
  rw [strictBifibrantVertex, Equiv.apply_symm_apply]
  rfl

theorem edgePresheafMap_strictBifibrantArrow {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E)
    (hB : BifibrantFor I B) (p : E ⟶ B) :
    edgePresheafMap I (strictBifibrantArrow I hE hB p) = p := by
  unfold edgePresheafMap
  apply (eHomEquiv SSet.{u}).injective
  rw [Equiv.apply_symm_apply]
  have h1 : ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom (SSet.yonedaEquiv (strictBifibrantArrow I hE hB p))) =
      eHomEquiv SSet.{u} thickenedIntervalPath ≫
        (SSet.yonedaEquiv (strictBifibrantArrow I hE hB p)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    eHomEquiv_thickeningFunctorHom _ _
  refine h1.trans ?_
  have hmap : (SSet.yonedaEquiv (strictBifibrantArrow I hE hB p)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} p := by
    change (ordinaryChainSimplex _).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = _
    exact ordinaryChainSimplex_map _ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide)
  rw [hmap, ← Category.assoc]
  have hunit : eHomEquiv SSet.{u} thickenedIntervalPath ≫
      CartesianMonoidalCategory.toUnit ((SimplicialThickening.mk (ULift.up (0 : Fin 2))) ⟶[SSet.{u}]
        SimplicialThickening.mk (ULift.up (1 : Fin 2))) = 𝟙 (𝟙_ SSet.{u}) :=
    toUnit_unique _ _
  rw [hunit, Category.id_comp]
  rfl

private theorem subsingleton_path_fin2 (k l : Fin 2) :
    Subsingleton (SimplicialThickening.Path (ULift.up.{u} k) (ULift.up l)) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₁ h₂ ↦ by
    have h1 : k < i := h₁
    have h2 : i < l := h₂
    omega

/-- Every edge `s : Δ[1] ⟶ bifibrantNerve I` is literally `strictBifibrantArrow` of its
underlying morphism `edgePresheafMap I s`. -/
theorem strictBifibrantArrow_edgePresheafMap (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) :
    strictBifibrantArrow I
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property
      (edgePresheafMap I s) = s := by
  let h0 := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property
  let h1 := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property
  let t := strictBifibrantArrow I h0 h1 (edgePresheafMap I s)
  change t = s
  apply SSet.yonedaEquiv.injective
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) (fun i j ↦ ?_)
  · obtain ⟨⟨k⟩⟩ := i
    fin_cases k <;> rfl
  · obtain ⟨⟨k⟩⟩ := i
    obtain ⟨⟨l⟩⟩ := j
    have : Subsingleton (SimplicialThickening.Path (ULift.up.{u} k) (ULift.up l)) :=
      subsingleton_path_fin2 k l
    fin_cases k <;> fin_cases l
    · ext d : 2; ext p
      let p' : ComposableArrows (SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2))
        (ULift.up (0 : Fin 2))) d.unop.len := p
      have hp : p' = (eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} (0 : Fin 2)))).app d
          PUnit.unit :=
        CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      change ((SSet.yonedaEquiv t).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app d p' =
        ((SSet.yonedaEquiv s).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app d p'
      rw [hp]
      have hm1 := congr($(EnrichedFunctor.map_id (SSet.yonedaEquiv t) ⟨⟨0⟩⟩).app d PUnit.unit)
      have hm2 := congr($(EnrichedFunctor.map_id (SSet.yonedaEquiv s) ⟨⟨0⟩⟩).app d PUnit.unit)
      exact hm1.trans hm2.symm
    · ext d : 2; ext p
      let p' : ComposableArrows (SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2))
        (ULift.up (1 : Fin 2))) d.unop.len := p
      have : Subsingleton (SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2))
          (ULift.up (1 : Fin 2))) := subsingleton_path_fin2 0 1
      have hp : p' = (eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app d PUnit.unit :=
        CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      change ((SSet.yonedaEquiv t).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d p' =
        ((SSet.yonedaEquiv s).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d p'
      rw [hp]
      have hm1 : (SSet.yonedaEquiv t).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
          CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (edgePresheafMap I s) :=
        ordinaryChainSimplex_map _ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide)
      have hm2 : eHomEquiv SSet.{u} (edgePresheafMap I s) =
          eHomEquiv SSet.{u} thickenedIntervalPath.{u} ≫
            (SSet.yonedaEquiv s).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
        unfold edgePresheafMap
        rw [Equiv.apply_symm_apply]
        exact eHomEquiv_thickeningFunctorHom (SSet.yonedaEquiv s) thickenedIntervalPath.{u}
      have hm1' := congr($(hm1).app d ((eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app d PUnit.unit))
      have hm2' := congr($(hm2).app d PUnit.unit)
      exact hm1'.trans hm2'
    · ext d : 2; ext p
      let p' : ComposableArrows (SimplicialThickening.Path (ULift.up.{u} (1 : Fin 2))
        (ULift.up (0 : Fin 2))) d.unop.len := p
      have hle : (1 : Fin 2) ≤ (0 : Fin 2) :=
        pathDownLE (i := ⟨⟨1⟩⟩) (j := ⟨⟨0⟩⟩) (p'.obj 0)
      exact absurd hle (by decide)
    · ext d : 2; ext p
      let p' : ComposableArrows (SimplicialThickening.Path (ULift.up.{u} (1 : Fin 2))
        (ULift.up (1 : Fin 2))) d.unop.len := p
      have hp : p' = (eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} (1 : Fin 2)))).app d
          PUnit.unit :=
        CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      change ((SSet.yonedaEquiv t).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩).app d p' =
        ((SSet.yonedaEquiv s).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩).app d p'
      rw [hp]
      have hm1 := congr($(EnrichedFunctor.map_id (SSet.yonedaEquiv t) ⟨⟨1⟩⟩).app d PUnit.unit)
      have hm2 := congr($(EnrichedFunctor.map_id (SSet.yonedaEquiv s) ⟨⟨1⟩⟩).app d PUnit.unit)
      exact hm1.trans hm2.symm

/-- The edge in `bifibrantNerve I` between `strictBifibrantVertex I X hX` and
`strictBifibrantVertex I Y hY` associated to `f : X ⟶ Y`. -/
def strictBifibrantEdge {X Y : Cᵒᵖ ⥤ SSet.{u}}
    (hX : BifibrantFor I X) (hY : BifibrantFor I Y) (f : X ⟶ Y) :
    (bifibrantNerve I).Edge (strictBifibrantVertex I X hX) (strictBifibrantVertex I Y hY) where
  edge := SSet.yonedaEquiv (strictBifibrantArrow I hX hY f)
  src_eq := by
    apply (simplicialNerveVertexEquiv _).injective
    rw [strictBifibrantVertex, Equiv.apply_symm_apply]
    rfl
  tgt_eq := by
    apply (simplicialNerveVertexEquiv _).injective
    rw [strictBifibrantVertex, Equiv.apply_symm_apply]
    rfl

/-- Composition in `Ho(bifibrantNerve I)` of two strict edges equals the strict edge of their
composition in `Cᵒᵖ ⥤ SSet.{u}`. -/
theorem homMk_strictBifibrantEdge_comp {X Y Z : Cᵒᵖ ⥤ SSet.{u}}
    (hX : BifibrantFor I X) (hY : BifibrantFor I Y) (hZ : BifibrantFor I Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.HomotopyCategory.homMk (strictBifibrantEdge I hX hY f) ≫
        SSet.HomotopyCategory.homMk (strictBifibrantEdge I hY hZ g) =
      SSet.HomotopyCategory.homMk (strictBifibrantEdge I hX hZ (f ≫ g)) := by
  let x' : ForgetEnrichment SSet.{u} (BifibrantSubcategory I) :=
    ForgetEnrichment.of SSet.{u} ⟨X, hX⟩
  let y' : ForgetEnrichment SSet.{u} (BifibrantSubcategory I) :=
    ForgetEnrichment.of SSet.{u} ⟨Y, hY⟩
  let z' : ForgetEnrichment SSet.{u} (BifibrantSubcategory I) :=
    ForgetEnrichment.of SSet.{u} ⟨Z, hZ⟩
  let f' : x' ⟶ y' := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)
  let g' : y' ⟶ z' := ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} g)
  have hfg : f' ≫ g' = ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (f ≫ g)) := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (f' ≫ g'), ForgetEnrichment.homTo_comp,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    exact congrArg (ForgetEnrichment.homOf SSet.{u}) (eHomEquiv_comp SSet.{u} f g).symm
  let τ : ComposableArrows (ForgetEnrichment SSet.{u} (BifibrantSubcategory I)) 2 :=
    ComposableArrows.mk₂ f' g'
  let σ : (bifibrantNerve I) _⦋2⦌ :=
    (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋2⦌) τ
  have hface (k : Fin 3) (harrow : ComposableArrows (ForgetEnrichment SSet.{u}
      (BifibrantSubcategory I)) 1) (hk : (nerve _).δ k τ = harrow) :
      (bifibrantNerve I).δ k σ =
        (ordinaryToSimplicialNerve _).app (op ⦋1⦌) harrow := by
    have hnat := ConcreteCategory.congr_hom
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).naturality
        (SimplexCategory.δ k).op) τ
    exact hnat.symm.trans (congrArg
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋1⦌))
      hk)
  have hArrowEq {A B : Cᵒᵖ ⥤ SSet.{u}} (hA : BifibrantFor I A) (hB : BifibrantFor I B)
      (k : A ⟶ B) :
      (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (BifibrantSubcategory I))).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := ForgetEnrichment.of SSet.{u} ⟨A, hA⟩)
          (X₁ := ForgetEnrichment.of SSet.{u} ⟨B, hB⟩)
          (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} k))) =
        SSet.yonedaEquiv (strictBifibrantArrow I hA hB k) := by
    change ordinaryChainSimplex _ = ordinaryChainSimplex _
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    change ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} k) =
      eqToHom rfl ≫ ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} k) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h2 : (bifibrantNerve I).δ 2 σ = (strictBifibrantEdge I hX hY f).edge :=
    (hface 2 (ComposableArrows.mk₁ f') (nerve.δ₂_mk₂_eq f' g')).trans (hArrowEq hX hY f)
  have h0 : (bifibrantNerve I).δ 0 σ = (strictBifibrantEdge I hY hZ g).edge :=
    (hface 0 (ComposableArrows.mk₁ g') (nerve.δ₀_mk₂_eq f' g')).trans (hArrowEq hY hZ g)
  have h1 : (bifibrantNerve I).δ 1 σ = (strictBifibrantEdge I hX hZ (f ≫ g)).edge := by
    refine (hface 1 (ComposableArrows.mk₁ (f' ≫ g')) (nerve.δ₁_mk₂_eq f' g')).trans ?_
    rw [hfg]
    exact hArrowEq hX hZ (f ≫ g)
  have cs : Edge.CompStruct
      (strictBifibrantEdge I hX hY f) (strictBifibrantEdge I hY hZ g)
      (strictBifibrantEdge I hX hZ (f ≫ g)) :=
    Edge.CompStruct.mk σ h2 h0 h1
  exact SSet.HomotopyCategory.homMk_comp_homMk cs

/-- Objectwise weak equivalences between `I`-bifibrant presheaves become equivalence edges in
`P(N(C))` under `θ = injectivePresheafComparison`. -/
theorem isEquivalenceEdge_strictBifibrantArrow_comp_theta
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {X Y : Cᵒᵖ ⥤ SSet.{u}} (hX : BifibrantFor I X) (hY : BifibrantFor I Y)
    {f : X ⟶ Y} (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    IsEquivalenceEdge (strictBifibrantArrow I hX hY f ≫ injectivePresheafComparison C I hIcof hIw) := by
  let s := strictBifibrantArrow I hX hY f
  let a : (Δ[1] : SSet.{u + 1}) ⟶ enrichedNerve (objectwiseKan C).FullSubcategory :=
    s ≫ toObjectwiseKan I hIcof hIw
  have heq : s ≫ injectivePresheafComparison C I hIcof hIw =
      (a ≫ objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom := by
    rw [injectivePresheafComparison_eq]
    simp only [a, Category.assoc]
  rw [heq]
  apply isEquivalenceEdge_comp
  apply isEquivalenceEdge_objectwiseRestriction
  intro c_op
  have hya : SSet.yonedaEquiv a = (SSet.yonedaEquiv s).comp SSet.{u}
      ((fullSubcategoryMap (fun F hF ↦ (bifibrant_second_iff C I F).1 hF)).comp SSet.{u}
        ((letI := presheafFirstModel C
          ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)).comp
          SSet.{u} (eitherToKan C I hIcof hIw))) := by
    change SSet.yonedaEquiv (s ≫ toObjectwiseKan I hIcof hIw) = _
    rw [SSet.yonedaEquiv_comp]
    rfl
  have htr : ∀ s₁ s₂ : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋1⦌, s₁ = s₂ →
      simplicialGeometricWeakEquivalences (strictEdgeComponent C s₂ c_op) →
      simplicialGeometricWeakEquivalences (strictEdgeComponent C s₁ c_op) := by
    rintro _ _ rfl h; exact h
  refine htr _ _ hya ?_
  have hcomp : strictEdgeComponent C ((SSet.yonedaEquiv s).comp SSet.{u}
      ((fullSubcategoryMap (fun F hF ↦ (bifibrant_second_iff C I F).1 hF)).comp SSet.{u}
        ((letI := presheafFirstModel C
          ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)).comp
          SSet.{u} (eitherToKan C I hIcof hIw)))) c_op = (edgePresheafMap I s).app c_op := by
    rw [strictEdgeComponent_eq, simplicialNerveEdgeHom_comp']
    have hf1 : ForgetEnrichment.homTo SSet.{u}
        ((((fullSubcategoryMap (fun F hF ↦ (bifibrant_second_iff C I F).1 hF)).comp SSet.{u}
          ((letI := presheafFirstModel C
            ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)).comp
            SSet.{u} (eitherToKan C I hIcof hIw)))).forget.map
          (simplicialNerveEdgeHom (SSet.yonedaEquiv s))) =
        ForgetEnrichment.homTo SSet.{u}
          ((presheafToStrict C).forget.map
            (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (edgePresheafMap I s)))) := by
      change ((ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (SSet.yonedaEquiv s)) ≫
          𝟙 _) ≫ (𝟙 _ ≫ ((𝟙 _ ≫ (presheafToStrict C).map _ _) ≫ 𝟙 _))) =
        (eHomEquiv SSet.{u} (edgePresheafMap I s)) ≫ (presheafToStrict C).map _ _
      simp only [Category.id_comp, Category.comp_id]
      unfold edgePresheafMap
      rw [Equiv.apply_symm_apply]
      rfl
    exact (congrArg (fun k ↦ component ((eHomEquiv SSet.{u}).symm k) c_op) hf1).trans
      (component_presheafToStrict_forget_map _ c_op)
  rw [hcomp]
  have hf_eq : edgePresheafMap I s = f := edgePresheafMap_strictBifibrantArrow I hX hY f
  change simplicialGeometricWeakEquivalences ((edgePresheafMap I s).app c_op)
  rw [hf_eq]
  rw [diagramWeakEquivalences_iff] at hf
  exact (weakEquivalence_iff _).1 (hf c_op)

private theorem eHomEquiv_app_eq_diagramHomIso {F G : Cᵒᵖ ⥤ SSet.{u}} (α : F ⟶ G) (c_op : Cᵒᵖ) :
    eHomEquiv SSet.{u} (α.app c_op) =
      (eHomEquiv SSet.{u} α ≫ (presheafToStrict C).map F G) ≫
        (diagramHomIso ((presheafToStrict C).obj F) ((presheafToStrict C).obj G)).hom ≫
        homApp ((presheafToStrict C).obj F) ((presheafToStrict C).obj G) c_op := by
  have hc1 := component_presheafToStrict_forget_map
    (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} α)) c_op
  have hc2 := diagram_eHomEquiv_π
    ((eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} α ≫ (presheafToStrict C).map F G)) c_op
  have hc3 : component ((eHomEquiv SSet.{u}).symm
      (eHomEquiv SSet.{u} α ≫ (presheafToStrict C).map F G)) c_op = α.app c_op := hc1
  exact (congrArg (eHomEquiv SSet.{u}) hc3.symm).trans
    (hc2.symm.trans (by rw [Equiv.apply_symm_apply]; rfl))

private theorem strictBifibrantNerve_eval_main
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : Type u} [SmallCategory A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a))
    (w : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)) _⦋0⦌)
    (Q : ObjectProperty SSet.{u}) (hQ : Q = fun X ↦ X.KanComplex)
    (hD' : ∀ a, Q ((D.obj a).obj (w.down.obj 0)))
    (n : SimplexCategoryᵒᵖ) (τ : ComposableArrows A n.unop.len) :
    let eQ : enrichedNerve Q.FullSubcategory ≅ spaces.{u} :=
      eqToIso ((congrArg (fun P : ObjectProperty SSet.{u} ↦ enrichedNerve P.FullSubcategory)
        hQ).trans (by with_unfolding_all rfl))
    eQ.hom.app n
      (evaluate (presheafIndex C) (objectwiseKan C) Q
        (fun F X ↦ (congrFun hQ _).mpr ((congrFun bifibrantObjects_top_eq _).mp (F.property X)))
        ((strictBifibrantNerve I D hD ≫ toObjectwiseKan I hIcof hIw).app n (ULift.up τ))
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n
          (SSet.yonedaEquiv (SSet.const w : stdSimplex.obj n.unop ⟶ _)).down)) =
    (strictKanDiagramNerve (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj (w.down.obj 0))
      (fun a ↦ (congrFun hQ _).mp (hD' a))).app n (ULift.up τ) := by
  let c_op : Cᵒᵖ := w.down.obj 0
  let f : (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) ⟶
      enrichedNerve (objectwiseKan C).FullSubcategory :=
    strictBifibrantNerve I D hD ≫ toObjectwiseKan I hIcof hIw
  subst hQ
  let lhs := evaluate (presheafIndex C) (objectwiseKan C)
    (fun X : SSet.{u} ↦ X.KanComplex)
    (fun F X ↦ (congrFun bifibrantObjects_top_eq _).mp (F.property X))
    (f.app n (ULift.up τ))
    ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n
      (SSet.yonedaEquiv (SSet.const w : stdSimplex.obj n.unop ⟶ _)).down)
  let lhs' : spaces.{u}.obj n := by with_unfolding_all exact lhs
  let rhs : spaces.{u}.obj n :=
    (strictKanDiagramNerve (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op) hD').app n (ULift.up τ)
  have hEq : lhs' = rhs := by
    refine @EnrichedFunctor.ext SSet.{u} _ _ _ _ _
      (@EnrichedOrdinaryCategory.toEnrichedCategory SSet.{u} _ _ KanCat.{u} _
        (@instEnrichedOrdinaryCategoryFullSubcategory SSet.{u} _ _ SSet.{u} _
          SimplicialObject.instSimplicialCategorySSet _))
      lhs' rhs (fun i ↦ ?_) (fun i j ↦ ?_)
    · rfl
    · ext d : 2
      ext p
      let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
      by_cases hle : i.as.down ≤ j.as.down
      · have hL := evaluate_map_app (presheafIndex C) (objectwiseKan C)
          (fun X : SSet.{u} ↦ X.KanComplex)
          (fun F X ↦ (congrFun bifibrantObjects_top_eq _).mp (F.property X))
          (f.app n (ULift.up τ))
          ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n
            (SSet.yonedaEquiv (SSet.const w : stdSimplex.obj n.unop ⟶ _)).down) i j d p
        have hR : ((ordinaryChainSimplex (τ ⋙ strictKanDiagram
            (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op) hD')).map i j).app d p =
            (eHomEquiv SSet.{u} ((D.map (τ.map (homOfLE hle))).app c_op)).app d PUnit.unit := by
          have hm := ordinaryChainSimplex_map (τ ⋙ strictKanDiagram
            (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op) hD') i j hle
          exact congr($(hm).app d p)
        trans (compAt ((diagramHomIso _ _).hom.app d (((f.app n (ULift.up τ)).map i j).app d p) |>.app c_op)
            (((ForgetEnrichment.to SSet.{u} ((f.app n (ULift.up τ)).obj j)).obj.toEnrichedFunctor.map
              c_op c_op).app d
              ((((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n
                (SSet.yonedaEquiv (SSet.const w : stdSimplex.obj n.unop ⟶ _)).down).map i j).app d p)))
        · with_unfolding_all exact hL
        refine Eq.trans ?_ hR.symm
        have hb : (((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n
            (SSet.yonedaEquiv (SSet.const w : stdSimplex.obj n.unop ⟶ _)).down).map i j).app d p =
            idAt (B := presheafIndex C) c_op d := by
          change w.down.map _ = 𝟙 c_op
          exact w.down.map_id _
        let G := (ForgetEnrichment.to SSet.{u} ((f.app n (ULift.up τ)).obj j)).obj.toEnrichedFunctor
        have hG : (G.map c_op c_op).app d (idAt (B := presheafIndex C) c_op d) =
            (eId SSet.{u} (G.obj c_op)).app d PUnit.unit :=
          congr($(G.map_id c_op).app d PUnit.unit)
        have hc : ∀ (B : SSet.{u}) (a : (EnrichedCategory.Hom (V := SSet.{u}) B (G.obj c_op)).obj d),
            compAt a ((eId SSet.{u} (G.obj c_op)).app d PUnit.unit) = a :=
          fun B a ↦ congr($(e_comp_id SSet.{u} B (G.obj c_op)).app d a)
        rw [hb, hG, hc]
        have hf_map : ((f.app n (ULift.up τ)).map i j).app d p =
            ((eHomEquiv SSet.{u} (D.map (τ.map (homOfLE hle))) ≫
              (presheafToStrict C).map _ _).app d PUnit.unit) := by
          have hord := ordinaryChainSimplex_map (τ ⋙ strictBifibrantFunctor I D hD) i j hle
          have hord' := congr($(hord).app d p)
          change (((((ordinaryChainSimplex (τ ⋙ strictBifibrantFunctor I D hD)).map i j ≫ 𝟙 _) ≫
            𝟙 _) ≫ (𝟙 _ ≫ (presheafToStrict C).map _ _) ≫ 𝟙 _).app d p) = _
          simp only [Category.id_comp, Category.comp_id]
          exact congrArg (fun x ↦ ((presheafToStrict C).map _ _).app d x) hord'
        rw [hf_map]
        have hdiag := congr($(diagramHomIso_hom_app
          ((presheafToStrict C).obj (D.obj (τ.obj i.as.down)))
          ((presheafToStrict C).obj (D.obj (τ.obj j.as.down))) c_op).app d
            ((eHomEquiv SSet.{u} (D.map (τ.map (homOfLE hle))) ≫
              (presheafToStrict C).map _ _).app d PUnit.unit))
        refine hdiag.symm.trans ?_
        exact (congr($(eHomEquiv_app_eq_diagramHomIso (D.map (τ.map (homOfLE hle))) c_op).app d
          PUnit.unit)).symm
      · exact (hle (pathDownLE (i := i) (j := j) (p.obj 0))).elim
  with_unfolding_all exact hEq

/-- **Pointwise evaluation of `strictBifibrantNerve ≫ θ`.** For every ordinary small diagram
`D : A ⥤ Cᵒᵖ ⥤ SSet.{u}` of `I`-bifibrant presheaves and every vertex `v` of `N(C)ᵒᵖ`, evaluating
`strictBifibrantNerve I D hD ≫ injectivePresheafComparison` at `v` recovers `strictKanDiagramNerve`
of the pointwise evaluation of `D` at the corresponding object of `Cᵒᵖ`. -/
theorem strictBifibrantNerve_comp_theta_evalAtVertex
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : Type u} [SmallCategory A]
    (D : A ⥤ Cᵒᵖ ⥤ SSet.{u}) (hD : ∀ a, BifibrantFor I (D.obj a))
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) _⦋0⦌) :
    strictBifibrantNerve I D hD ≫ injectivePresheafComparison C I hIcof hIw ≫
        evalAtVertex v spaces.{u} =
      strictKanDiagramNerve
        (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj
          (((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋0⦌) v).down.obj 0))
        (fun a ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw (hD a) _) := by
  let w : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)) _⦋0⦌ :=
    (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋0⦌) v
  let c_op : Cᵒᵖ := w.down.obj 0
  let f : (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) ⟶
      enrichedNerve (objectwiseKan C).FullSubcategory :=
    strictBifibrantNerve I D hD ≫ toObjectwiseKan I hIcof hIw
  have h1 : strictBifibrantNerve I D hD ≫ injectivePresheafComparison C I hIcof hIw ≫
      evalAtVertex v spaces.{u} =
      (CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫
        uncurry (f ≫ objectwiseRestriction C)) ≫ kanBifibrantNerveIso.hom := by
    rw [← Category.assoc, injectivePresheafComparison_eq]
    have hθeq : strictBifibrantNerve I D hD ≫
        ((toObjectwiseKan I hIcof hIw ≫ objectwiseRestriction C) ≫
          (projectivePresheafTargetIso C).hom) =
        (f ≫ objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom := by
      simp only [f, Category.assoc]
    rw [hθeq, evalAtVertex_comp_eq]
    let Y := enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory
    have hproj : uncurry ((f ≫ objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom) =
        ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ 𝟙 _) ≫
          uncurry (f ≫ objectwiseRestriction C) ≫ kanBifibrantNerveIso.hom := by
      change uncurry (((f ≫ objectwiseRestriction C) ≫
          ((internalHom.mapIso (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).symm.op).app Y).hom) ≫
          (ihom _).map kanBifibrantNerveIso.hom) = _
      rw [uncurry_natural_right, uncurry_natural_left]
      have hpre : uncurry (((internalHom.mapIso
          (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).symm.op).app Y).hom) =
          ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ 𝟙 _) ≫
            (ihom.ev _).app Y := uncurry_pre _ Y
      rw [hpre]
      have hsw : (Opposite.unop (Opposite.op (SSet.uliftFunctor.{u + 1, u}.obj (nerve C).op)) ◁
            (f ≫ objectwiseRestriction C)) ≫
          ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ
            𝟙 ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Cᵒᵖ))).obj Y)) =
          ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ 𝟙 _) ≫
            (SSet.uliftFunctor.{u + 1, u}.obj (nerve Cᵒᵖ) ◁ (f ≫ objectwiseRestriction C)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id]
        exact congrArg (_ ⊗ₘ ·) (Category.comp_id _)
      rw [← Category.assoc, ← Category.assoc, hsw, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (uncurry_eq _).symm))
    rw [hproj, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
      exact SSet.const_comp _ _
    · simp only [Category.assoc, lift_snd, tensorHom_snd, Category.comp_id]
  rw [h1]
  -- Evaluate `uncurry (f ≫ objectwiseRestriction C)` at every simplex `ULift.up τ`
  have hEv : ∀ (n : SimplexCategoryᵒᵖ) (τ : ComposableArrows A n.unop.len),
      (CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫
        uncurry (f ≫ objectwiseRestriction C)).app n (ULift.up τ) =
      evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤) (fun F X ↦ F.property X)
        (f.app n (ULift.up τ))
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n
          (SSet.yonedaEquiv (SSet.const w : stdSimplex.obj n.unop ⟶ _)).down) := by
    intro n τ
    have hcomp : SSet.yonedaEquiv.symm (ULift.up τ) ≫
        CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫
          uncurry (f ≫ objectwiseRestriction C) =
        CartesianMonoidalCategory.lift (SSet.const w) (SSet.yonedaEquiv.symm (ULift.up τ)) ≫
          uncurry (f ≫ objectwiseRestriction C) := by
      rw [← Category.assoc]
      refine congrArg (· ≫ _) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id]
    have hy := congrArg SSet.yonedaEquiv hcomp
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hy
    refine hy.trans ?_
    rw [uncurry_natural_left, objectwiseRestriction, uncurry_restriction]
    have hu : coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOrdinaryAugmentation Cᵒᵖ) =
        nerveToDiscreteSimplicialNerve Cᵒᵖ := Equiv.apply_symm_apply _ _
    rw [hu]
    simp only [SSet.yonedaEquiv_comp]
    rfl
  ext n ⟨τ⟩
  change kanBifibrantNerveIso.hom.app n
    ((CartesianMonoidalCategory.lift (SSet.const w) (𝟙 _) ≫
      uncurry (f ≫ objectwiseRestriction C)).app n (ULift.up τ)) = _
  rw [hEv n τ]
  exact strictBifibrantNerve_eval_main I hIcof hIw D hD w
    (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) bifibrantObjects_top_eq
    (fun a ↦ (congrFun bifibrantObjects_top_eq _).mpr
      (pointwise_kanComplex_of_bifibrantFor I hIcof hIw (hD a) c_op)) n τ

end StrictBifibrantNerve

/-! ### Section 2: Representing the diagonal of an injective fibration in `Shv(N(C))` -/

section DiagonalInSheaves

-- Poset and join chart machinery mirroring `SpacesConnectivityInduction` for arbitrary `p : E ⟶ B`

private def twoPointsIsoNerveBool :
    (twoPoints : SSet.{u}) ≅ nerve (Discrete (ULift.{u} Bool)) := by
  let pt0 : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    nerveEquiv.symm (Discrete.mk (ULift.up false))
  let pt1 : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    nerveEquiv.symm (Discrete.mk (ULift.up true))
  let hom : (twoPoints : SSet.{u}) ⟶ nerve (Discrete (ULift.{u} Bool)) :=
    coprod.desc (SSet.const pt0) (SSet.const pt1)
  let ptΔ (n : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj n :=
    stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
  have hptΔ {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
      (Δ[0] : SSet.{u}).map φ (ptΔ m) = ptΔ n := by
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  let inv : nerve (Discrete (ULift.{u} Bool)) ⟶ twoPoints :=
    { app n := TypeCat.ofHom fun σ ↦
        if (σ.obj 0).as.down then
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n)
        else
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n)
      naturality m n φ := by
        ext σ
        have hconst : (σ.obj (φ.unop.toOrderHom 0)).as.down = (σ.obj 0).as.down := by
          have h0 : (0 : Fin (m.unop.len + 1)) ≤ φ.unop.toOrderHom 0 := Fin.zero_le _
          exact congrArg ULift.down (Discrete.eq_of_hom (σ.map (homOfLE h0))).symm
        change (if (σ.obj (φ.unop.toOrderHom 0)).as.down then _ else _) =
          twoPoints.map φ (if (σ.obj 0).as.down then _ else _)
        rw [hconst]
        cases (σ.obj 0).as.down
        · change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) =
            twoPoints.map φ ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m (ptΔ m))
          rw [← hptΔ φ]
          exact ConcreteCategory.congr_hom
            ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) (ptΔ m)
        · change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) =
            twoPoints.map φ ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m (ptΔ m))
          rw [← hptΔ φ]
          exact ConcreteCategory.congr_hom
            ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) (ptΔ m) }
  refine ⟨hom, inv, ?_, ?_⟩
  · apply coprod.hom_ext
    · ext n x
      have hx : x = ptΔ n := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hx
      have h : (coprod.inl ≫ hom).app n (ptΔ n) = (SSet.const pt0).app n (ptΔ n) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj n ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inl_desc (SSet.const pt0) (SSet.const pt1)) n)) (ptΔ n)
      change inv.app n ((coprod.inl ≫ hom).app n (ptΔ n)) = _
      rw [h]; rfl
    · ext n x
      have hx : x = ptΔ n := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hx
      have h : (coprod.inr ≫ hom).app n (ptΔ n) = (SSet.const pt1).app n (ptΔ n) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj n ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inr_desc (SSet.const pt0) (SSet.const pt1)) n)) (ptΔ n)
      change inv.app n ((coprod.inr ≫ hom).app n (ptΔ n)) = _
      rw [h]; rfl
  · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro σ
    change hom.app (op ⦋d⦌) (inv.app (op ⦋d⦌) σ) = σ
    have hobj (k : Fin (d + 1)) : σ.obj k = σ.obj 0 :=
      Discrete.ext (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le k)))).symm
    cases hb : (σ.obj 0).as.down
    · have hinv : inv.app (op ⦋d⦌) σ =
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) := by
        change (if (σ.obj 0).as.down then _ else _) = _; rw [hb]; rfl
      rw [hinv]
      have h : hom.app (op ⦋d⦌) ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌)
          (ptΔ (op ⦋d⦌))) = (SSet.const pt0).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj (op ⦋d⦌) ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inl_desc (SSet.const pt0) (SSet.const pt1)) (op ⦋d⦌)))
          (ptΔ (op ⦋d⦌))
      rw [h]
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [hobj k]; exact Discrete.ext (ULift.ext hb.symm)
    · have hinv : inv.app (op ⦋d⦌) σ =
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) := by
        change (if (σ.obj 0).as.down then _ else _) = _; rw [hb]; rfl
      rw [hinv]
      have h : hom.app (op ⦋d⦌) ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌)
          (ptΔ (op ⦋d⦌))) = (SSet.const pt1).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj (op ⦋d⦌) ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inr_desc (SSet.const pt0) (SSet.const pt1)) (op ⦋d⦌)))
          (ptΔ (op ⦋d⦌))
      rw [h]
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [hobj k]; exact Discrete.ext (ULift.ext hb.symm)

private def joinBoolPUnitToCospan :
    Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1}) ⥤ CospanPoset.{u} where
  obj x := match x with
    | Join.left ⟨⟨false⟩⟩ => ⟨⟨(1, 0), by decide⟩⟩
    | Join.left ⟨⟨true⟩⟩ => ⟨⟨(0, 1), by decide⟩⟩
    | Join.right _ => ⟨⟨(1, 1), by decide⟩⟩
  map {x y} f := match x, y, f with
    | Join.left ⟨⟨false⟩⟩, Join.left ⟨⟨false⟩⟩, _ => 𝟙 _
    | Join.left ⟨⟨true⟩⟩, Join.left ⟨⟨true⟩⟩, _ => 𝟙 _
    | Join.left ⟨⟨false⟩⟩, Join.left ⟨⟨true⟩⟩, ⟨g⟩ =>
        absurd (congrArg ULift.down (Discrete.eq_of_hom g)) (by decide)
    | Join.left ⟨⟨true⟩⟩, Join.left ⟨⟨false⟩⟩, ⟨g⟩ =>
        absurd (congrArg ULift.down (Discrete.eq_of_hom g)) (by decide)
    | Join.left ⟨⟨false⟩⟩, Join.right _, _ => homOfLE (by change (1 : Fin 2) ≤ 1 ∧ (0 : Fin 2) ≤ 1; decide)
    | Join.left ⟨⟨true⟩⟩, Join.right _, _ => homOfLE (by change (0 : Fin 2) ≤ 1 ∧ (1 : Fin 2) ≤ 1; decide)
    | Join.right _, Join.right _, _ => 𝟙 _
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def cospanToJoinBoolPUnit :
    CospanPoset.{u} ⥤ Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1}) where
  obj x :=
    match x.down.val.1.val, x.down.val.2.val with
    | 1, 0 => Join.left ⟨⟨false⟩⟩
    | 0, 1 => Join.left ⟨⟨true⟩⟩
    | _, _ => Join.right ⟨PUnit.unit⟩
  map {x y} f :=
    match hx : x.down.val.1.val, hx' : x.down.val.2.val,
          hy : y.down.val.1.val, hy' : y.down.val.2.val with
    | 1, 0, 1, 0 => 𝟙 _
    | 0, 1, 0, 1 => 𝟙 _
    | 1, 0, 1, 1 => PUnit.unit
    | 0, 1, 1, 1 => PUnit.unit
    | 1, 1, 1, 1 => 𝟙 _
    | 0, 0, _, _ => absurd (Prod.ext (Fin.ext hx) (Fin.ext hx')) x.down.property
    | _, _, 0, 0 => absurd (Prod.ext (Fin.ext hy) (Fin.ext hy')) y.down.property
    | 1, 0, 0, 1 => False.elim (by
        have h1 : x.down.val.1.val ≤ y.down.val.1.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).1
        omega)
    | 0, 1, 1, 0 => False.elim (by
        have h2 : x.down.val.2.val ≤ y.down.val.2.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).2
        omega)
    | 1, 1, 1, 0 => False.elim (by
        have h2 : x.down.val.2.val ≤ y.down.val.2.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).2
        omega)
    | 1, 1, 0, 1 => False.elim (by
        have h1 : x.down.val.1.val ≤ y.down.val.1.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).1
        omega)
    | _ + 2, _, _, _ => absurd x.down.val.1.isLt (by omega)
    | _, _ + 2, _, _ => absurd x.down.val.2.isLt (by omega)
    | _, _, _ + 2, _ => absurd y.down.val.1.isLt (by omega)
    | _, _, _, _ + 2 => absurd y.down.val.2.isLt (by omega)
  map_id x := by
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := x
    fin_cases a₁ <;> fin_cases a₂
    · exact absurd rfl ha
    · rfl
    · rfl
    · rfl
  map_comp {x y z} f g := by
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := x
    obtain ⟨⟨⟨b₁, b₂⟩, hb⟩⟩ := y
    obtain ⟨⟨⟨c₁, c₂⟩, hc⟩⟩ := z
    have hf : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := ULift.up_le.{u, 0}.1 (leOfHom f)
    have hg : b₁ ≤ c₁ ∧ b₂ ≤ c₂ := ULift.up_le.{u, 0}.1 (leOfHom g)
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂
    all_goals
      first
      | exact absurd rfl ha
      | exact absurd rfl hb
      | exact absurd rfl hc
      | exact absurd hf.1 (by decide)
      | exact absurd hf.2 (by decide)
      | exact absurd hg.1 (by decide)
      | exact absurd hg.2 (by decide)
      | rfl

private theorem joinBoolPUnitToCospan_comp :
    joinBoolPUnitToCospan.{u} ⋙ cospanToJoinBoolPUnit = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x with
    | left b => obtain ⟨⟨b⟩⟩ := b; cases b <;> rfl
    | right u => obtain ⟨⟨⟩⟩ := u; rfl
  · cases x with
    | left bx =>
      obtain ⟨⟨bx⟩⟩ := bx
      cases y with
      | left by' =>
        obtain ⟨⟨by'⟩⟩ := by'
        cases bx <;> cases by'
        · rfl
        · exact absurd (congrArg ULift.down (Discrete.eq_of_hom f.down)) (by decide)
        · exact absurd (congrArg ULift.down (Discrete.eq_of_hom f.down)) (by decide)
        · rfl
      | right _ => cases bx <;> rfl
    | right _ =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right _ => rfl

private theorem cospanToJoinBoolPUnit_comp :
    cospanToJoinBoolPUnit.{u} ⋙ joinBoolPUnitToCospan = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := x
  fin_cases a₁ <;> fin_cases a₂
  · exact absurd rfl ha
  · rfl
  · rfl
  · rfl

private def twoPointsJoinPointIsoHorn22 :
    simplicialJoin (twoPoints : SSet.{u}) (Δ[0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit) ≪≫
    (nerveJoinIso (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})).symm ≪≫
    { hom := nerveMap joinBoolPUnitToCospan
      inv := nerveMap cospanToJoinBoolPUnit
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
        change (σ ⋙ joinBoolPUnitToCospan) ⋙ cospanToJoinBoolPUnit = σ
        exact (Functor.assoc _ _ _).trans ((congrArg (σ ⋙ ·) joinBoolPUnitToCospan_comp).trans
          (Functor.comp_id σ))
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
        change (σ ⋙ cospanToJoinBoolPUnit) ⋙ joinBoolPUnitToCospan = σ
        exact (Functor.assoc _ _ _).trans ((congrArg (σ ⋙ ·) cospanToJoinBoolPUnit_comp).trans
          (Functor.comp_id σ)) } ≪≫
    horn22IsoNerveCospan.symm

private abbrev DiagPoset : Type u := Join (ULift.{u} (Fin 2)) CospanPoset.{u}

private instance diagPosetHomSubsingleton (x y : DiagPoset.{u}) : Subsingleton (x ⟶ y) := by
  cases x <;> cases y
  · exact ⟨fun (f g : ULift (_ ⟶ _)) ↦ congrArg ULift.up (Subsingleton.elim f.down g.down)⟩
  · exact ⟨fun _ _ ↦ rfl⟩
  · exact ⟨fun f ↦ PEmpty.elim f⟩
  · exact ⟨fun (f g : ULift (_ ⟶ _)) ↦ congrArg ULift.up (Subsingleton.elim f.down g.down)⟩

private def diagPosetDown : DiagPoset.{u + 1} ⥤ DiagPoset.{u} where
  obj x := match x with
    | Join.left ⟨k⟩ => Join.left ⟨k⟩
    | Join.right ⟨c⟩ => Join.right ⟨c⟩
  map {x y} f := match x, y, f with
    | Join.left ⟨_⟩, Join.left ⟨_⟩, ⟨h⟩ =>
        ⟨homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))⟩
    | Join.left _, Join.right _, _ => PUnit.unit
    | Join.right ⟨_⟩, Join.right ⟨_⟩, ⟨h⟩ =>
        ⟨homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))⟩
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · rfl
    · rfl
    · exact PEmpty.elim g
    · rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · rfl

private def diagPosetNerveLift :
    nerve DiagPoset.{u + 1} ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve DiagPoset.{u}) where
  app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ diagPosetDown)
  naturality _ _ _ := rfl

private abbrev stdOneIsoNerveULiftFin2 :
    (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) :=
  stdSimplex.isoNerve 1

private def diagBaseIso :
    simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≅
      nerve CospanPoset.{u + 1} :=
  twoPointsJoinPointIsoHorn22 ≪≫ horn22IsoNerveCospan

private def diagChart :
    simplicialJoin (Δ[1] : SSet.{u + 1})
      (simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve DiagPoset.{u}) :=
  simplicialJoinBifunctor.map (stdOneIsoNerveULiftFin2.hom ×ₘ diagBaseIso.hom) ≫
    (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv ≫ diagPosetNerveLift

private def arrProj : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ ULift.{u} (Fin 2) where
  obj x := match x with
    | Join.left _ => ⟨0⟩
    | Join.right c =>
        match c.down.val.1.val, c.down.val.2.val with
        | 1, 1 => ⟨1⟩
        | _, _ => ⟨0⟩
  map {x y} h := match x, y, h with
    | Join.left _, Join.left _, _ => 𝟙 _
    | Join.left _, Join.right c, _ => homOfLE (by
        dsimp only
        split <;> exact ULift.up_le.{0, u}.2 (Fin.zero_le _))
    | Join.right _, Join.left _, h => PEmpty.elim h
    | Join.right ⟨⟨⟨a₁, a₂⟩, ha⟩⟩, Join.right ⟨⟨⟨b₁, b₂⟩, hb⟩⟩, h => homOfLE (by
        have hh' : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := leOfHom h.down
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
        all_goals
          first
          | exact absurd rfl ha
          | exact absurd rfl hb
          | exact absurd hh'.1 (by decide)
          | exact absurd hh'.2 (by decide)
          | exact le_rfl
          | exact ULift.up_le.{0, u}.2 (by decide))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def diagIncl0 : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ DiagPoset.{u} :=
  Join.mapPair (Functor.const _ |>.obj ⟨(0 : Fin 2)⟩) (𝟭 CospanPoset.{u})

private def diagIncl1 : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ DiagPoset.{u} :=
  Join.mapPair (Functor.const _ |>.obj ⟨(1 : Fin 2)⟩) (𝟭 CospanPoset.{u})

private theorem inl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  inl_simplicialJoinAssocIso_hom X Y Z

private theorem joinAssoc_naturality_left {X X' : SSet.{u}} (f : X ⟶ X') (Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) ×ₘ 𝟙 Z) ≫
        (joinAssoc X' Y Z).hom =
      (joinAssoc X Y Z).hom ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (simplicialJoin Y Z)) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, joinAssoc_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private def joinCospanToSquareObj (x : Join (Discrete PUnit.{u + 1}) CospanPoset.{u}) :
    SquarePoset.{u} :=
  match x with
  | Join.left _ => ⟨(0, 0)⟩
  | Join.right c => ⟨c.down.val⟩

private def joinCospanToSquare : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ SquarePoset.{u} where
  obj := joinCospanToSquareObj
  map {x y} f := homOfLE (X := SquarePoset.{u}) (by
    cases x with
    | left _ => exact ⟨Fin.zero_le _, Fin.zero_le _⟩
    | right cx =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right cy => exact leOfHom (X := CospanPoset.{u}) f.down)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem joinCospanNerveIsoSquare_hom_eq :
    joinCospanNerveIsoSquare.{u}.hom = nerveMap joinCospanToSquare := by
  unfold joinCospanNerveIsoSquare joinRemoveBotNerveIso
  dsimp only
  congr 1
  exact CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem joinCospanNerveIsoSquare_hom_app_obj {n : SimplexCategory}
    (σ : (nerve (Join (Discrete PUnit.{u + 1}) CospanPoset.{u})).obj (op n)) (k : Fin (n.len + 1)) :
    (joinCospanNerveIsoSquare.hom.app (op n) σ).obj k = joinCospanToSquareObj (σ.obj k) := by
  rw [joinCospanNerveIsoSquare_hom_eq]
  rfl

/-- The strict pullback square `SquarePoset ⥤ Cᵒᵖ ⥤ SSet.{u}` for `p : E ⟶ B` against itself. -/
private def strictPresheafSquare {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    SquarePoset.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ (pullback.fst p p) p
    (pullback.condition (f := p) (g := p)).symm :
      ComposableArrows.mk₁ (pullback.snd p p) ⟶ ComposableArrows.mk₁ p))

/-- The 5-object diagram `DiagPoset ⥤ Cᵒᵖ ⥤ SSet.{u}` encoding the strict diagonal
`E ⟶ pullback p p` over `B` for a morphism `p : E ⟶ B`. -/
private def diagPresheafFunctor {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    DiagPoset.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} where
  obj x := match x with
    | Join.left ⟨0⟩ => E
    | Join.left ⟨1⟩ => pullback p p
    | Join.right c => (strictPresheafSquare p).obj ⟨c.down.val⟩
  map {x y} f := match x, y, f with
    | Join.left ⟨0⟩, Join.left ⟨0⟩, _ => 𝟙 E
    | Join.left ⟨1⟩, Join.left ⟨1⟩, _ => 𝟙 (pullback p p)
    | Join.left ⟨0⟩, Join.left ⟨1⟩, _ => pullback.lift (𝟙 E) (𝟙 E) rfl
    | Join.left ⟨1⟩, Join.left ⟨0⟩, ⟨h⟩ =>
        absurd (ULift.up_le.{u, 0}.1 (leOfHom h)) (by decide)
    | Join.left ⟨0⟩, Join.right ⟨⟨(1, 0), _⟩⟩, _ => 𝟙 E
    | Join.left ⟨0⟩, Join.right ⟨⟨(0, 1), _⟩⟩, _ => 𝟙 E
    | Join.left ⟨0⟩, Join.right ⟨⟨(1, 1), _⟩⟩, _ => p
    | Join.left ⟨0⟩, Join.right ⟨⟨(0, 0), h⟩⟩, _ => absurd rfl h
    | Join.left ⟨1⟩, Join.right ⟨⟨(1, 0), _⟩⟩, _ => pullback.fst p p
    | Join.left ⟨1⟩, Join.right ⟨⟨(0, 1), _⟩⟩, _ => pullback.snd p p
    | Join.left ⟨1⟩, Join.right ⟨⟨(1, 1), _⟩⟩, _ => pullback.fst p p ≫ p
    | Join.left ⟨1⟩, Join.right ⟨⟨(0, 0), h⟩⟩, _ => absurd rfl h
    | Join.right c₁, Join.right c₂, ⟨h⟩ =>
        (strictPresheafSquare p).map
          (homOfLE (ULift.up_le.{u, 0}.2 (ULift.up_le.{u, 0}.1 (leOfHom h))))
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id x := by
    cases x with
    | left k => obtain ⟨k⟩ := k; fin_cases k <;> rfl
    | right c => exact (strictPresheafSquare p).map_id ⟨c.down.val⟩
  map_comp {x y z} f g := by
    cases x with
    | left kx =>
      obtain ⟨kx⟩ := kx
      cases y with
      | left ky =>
        obtain ⟨ky⟩ := ky
        cases z with
        | left kz =>
          obtain ⟨kz⟩ := kz
          have hf' := ULift.up_le.{u, 0}.1 (leOfHom f.down)
          have hg' := ULift.up_le.{u, 0}.1 (leOfHom g.down)
          fin_cases kx <;> fin_cases ky <;> fin_cases kz
          all_goals
            first
            | exact absurd hf' (by decide)
            | exact absurd hg' (by decide)
            | exact (Category.id_comp _).symm
        | right cz =>
          obtain ⟨⟨⟨z₁, z₂⟩, hz⟩⟩ := cz
          have hf' := ULift.up_le.{u, 0}.1 (leOfHom f.down)
          fin_cases kx <;> fin_cases ky <;> fin_cases z₁ <;> fin_cases z₂
          all_goals
            first
            | exact absurd rfl hz
            | exact absurd hf' (by decide)
            | exact (Category.id_comp _).symm
            | exact (pullback.lift_fst _ _ _).symm
            | exact (pullback.lift_snd _ _ _).symm
            | exact (by
                change p = pullback.lift (𝟙 E) (𝟙 E) rfl ≫ pullback.fst p p ≫ p
                rw [pullback.lift_fst_assoc, Category.id_comp])
      | right cy =>
        obtain ⟨⟨⟨y₁, y₂⟩, hy⟩⟩ := cy
        cases z with
        | left _ => exact PEmpty.elim g
        | right cz =>
          obtain ⟨⟨⟨z₁, z₂⟩, hz⟩⟩ := cz
          have hg' : y₁ ≤ z₁ ∧ y₂ ≤ z₂ := ULift.up_le.{u, 0}.1 (leOfHom g.down)
          fin_cases kx <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases z₁ <;> fin_cases z₂
          all_goals
            first
            | exact absurd rfl hy
            | exact absurd rfl hz
            | exact absurd hg'.1 (by decide)
            | exact absurd hg'.2 (by decide)
            | exact (Category.id_comp _).symm
            | exact (pullback.condition (f := p) (g := p))
    | right cx =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right cy =>
        cases z with
        | left _ => exact PEmpty.elim g
        | right cz =>
          exact (strictPresheafSquare p).map_comp _ _

private theorem diagPresheafFunctor_bifibrant
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    {p : E ⟶ B} (hp : letI := I; Fibration p) (x : DiagPoset.{u}) :
    BifibrantFor I ((diagPresheafFunctor p).obj x) := by
  cases x with
  | left k =>
    obtain ⟨k⟩ := k
    fin_cases k
    · exact hE
    · exact bifibrantFor_pullback_self I hIcof hE hp
  | right c =>
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := c
    fin_cases a₁ <;> fin_cases a₂
    · exact absurd rfl ha
    · exact hE
    · exact hE
    · exact hB

private theorem diagIncl0_comp_diagPresheafFunctor {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) :
    diagIncl0.{u} ⋙ diagPresheafFunctor p = arrProj.{u} ⋙ arrPresheafFunctor p := by
  have hobj : ∀ x, (diagIncl0.{u} ⋙ diagPresheafFunctor p).obj x =
      (arrProj.{u} ⋙ arrPresheafFunctor p).obj x := by
    intro x
    cases x with
    | left _ => rfl
    | right c =>
      obtain ⟨⟨⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩, ha⟩⟩ := c
      match a₁, a₂ with
      | 0, 0 => exact absurd rfl ha
      | 1, 0 => rfl
      | 0, 1 => rfl
      | 1, 1 => rfl
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
  cases x with
  | left _ =>
    cases y with
    | left _ =>
      change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.comp_id]
    | right c =>
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := c
      match b₁, b₂ with
      | 0, 0 => exact absurd rfl hb
      | 1, 0 =>
        change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 0, 1 =>
        change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 1, 1 =>
        change p = eqToHom rfl ≫ p ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  | right cx =>
    cases y with
    | left _ => exact PEmpty.elim f
    | right cy =>
      obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := cx
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := cy
      have hf' : (⟨a₁, ha₁⟩ : Fin 2) ≤ ⟨b₁, hb₁⟩ ∧ (⟨a₂, ha₂⟩ : Fin 2) ≤ ⟨b₂, hb₂⟩ :=
        leOfHom f.down
      have h1 : a₁ ≤ b₁ := hf'.1
      have h2 : a₂ ≤ b₂ := hf'.2
      match a₁, a₂, b₁, b₂ with
      | 0, 0, _, _ => exact absurd rfl ha
      | _, _, 0, 0 => exact absurd rfl hb
      | 1, 0, 1, 0 =>
        change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 0, 1, 0, 1 =>
        change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 1, 1, 1, 1 =>
        change 𝟙 B = eqToHom rfl ≫ 𝟙 B ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 1, 0, 1, 1 =>
        change p = eqToHom rfl ≫ p ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 0, 1, 1, 1 =>
        change p = eqToHom rfl ≫ p ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 1, 0, 0, 1 => omega
      | 0, 1, 1, 0 => omega
      | 1, 1, 1, 0 => omega
      | 1, 1, 0, 1 => omega
      | _ + 2, _, _, _ => omega
      | _, _ + 2, _, _ => omega
      | _, _, _ + 2, _ => omega
      | _, _, _, _ + 2 => omega

/-- Helper to compute `overcategoryJoinDiagram` of a constant diagram at `overcategoryVertex (edgeOfMap e)`
without unfolding `e`. -/
private theorem overcategoryJoinDiagram_const_edgeOfMap {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ X) (K : SSet.{u + 1}) :
    overcategoryJoinDiagram (SSet.const (edgeTarget e) : (Δ[0] : SSet.{u + 1}) ⟶ X)
      (SSet.const (overcategoryVertex (edgeOfMap e)) : K ⟶ _) =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 0 0).hom ≫ e := by
  have hconst : (SSet.const (overcategoryVertex (edgeOfMap e)) : K ⟶ _) =
      stdSimplex.isTerminalObj₀.from K ≫ SSet.yonedaEquiv.symm (overcategoryVertex (edgeOfMap e)) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hconst, overcategoryJoinDiagram_comp]
  refine congrArg (_ ≫ ·) ?_
  change (simplicialOvercategoryVertexEquiv _ (overcategoryVertex (edgeOfMap e))).val = _
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  exact congrArg (_ ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv e)

private def diagDownCospan : CospanPoset.{u + 1} ⥤ CospanPoset.{u} where
  obj c := ⟨c.down⟩
  map h := homOfLE (X := CospanPoset.{u}) (leOfHom (X := CospanPoset.{u + 1}) h)

private def diagDownJoin : Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1} ⥤
    Join (Discrete PUnit.{u + 1}) CospanPoset.{u} :=
  Join.mapPair (Functor.const (Discrete PUnit.{u + 2}) |>.obj ⟨PUnit.unit⟩) diagDownCospan

private def diagMapL : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ⟶
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
  (joinAssoc (Δ[0] : SSet.{u + 1}) twoPoints (Δ[0] : SSet.{u + 1})).hom ≫
    simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
    (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
    { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ (diagDownJoin ⋙ arrProj.{u}))
      naturality _ _ _ := rfl }

private def diagMapR : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ⟶
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
    (simplicialJoinStdIso 0 0).hom ≫ uliftFin2NerveLift

private theorem diagMapL_eq_diagMapR_inl
    (a : (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) _⦋0⦌) :
    diagMapL.{u}.app (op ⦋0⦌)
      ((simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0]).app (op ⦋0⦌) a) =
    diagMapR.{u}.app (op ⦋0⦌)
      ((simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0]).app (op ⦋0⦌) a) := by
  let p₀ : Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1} ⥤ ULift.{u} (Fin 2) :=
    diagDownJoin ⋙ arrProj.{u}
  have hnj_inl_p : simplicialJoinInl (nerve (Discrete PUnit.{u + 2})) (nerve CospanPoset.{u + 1}) ≫
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
      nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) :=
    nerveJoinIso_inl _ _
  have hnj_inr_p : simplicialJoinInr (nerve (Discrete PUnit.{u + 2})) (nerve CospanPoset.{u + 1}) ≫
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
      nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) :=
    nerveJoinIso_inr _ _
  have hnj_inl_b : simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) (nerve (Discrete PUnit.{u + 2})) ≫
      (nerveJoinIso (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})).inv =
      nerveMap (Join.inclLeft (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) :=
    nerveJoinIso_inl _ _
  have hR : diagMapR.{u}.app (op ⦋0⦌) ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌) a) =
      ULift.up (ComposableArrows.mk₀ ⟨(0 : Fin 2)⟩) := by
    have h1 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫ diagMapR.{u} =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) ≫ uliftFin2NerveLift := by
      dsimp only [diagMapR]
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc (stdSimplex.isTerminalObj₀.from _),
        simplicialJoinStdIso_zero_zero_inl, Category.assoc]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) a
    exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
  rw [hR]
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) twoPoints a with ⟨a₀, rfl⟩ | ⟨a₁, rfl⟩
  · have h1 : simplicialJoinInl Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫
        (joinAssoc Δ[0] twoPoints Δ[0]).hom = simplicialJoinInl Δ[0] (simplicialJoin twoPoints Δ[0]) := by
      rw [inl_joinAssoc, simplicialJoinInl_naturality, Category.id_comp]
    have h2 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (simplicialJoin twoPoints Δ[0]) ≫
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
        (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hnj_inl_p]
    have h3 : simplicialJoinInl Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫ diagMapL.{u} =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
          { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
            naturality _ _ _ := rfl } := by
      dsimp only [diagMapL]
      rw [reassoc_of% h1, reassoc_of% h2]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) a₀
    exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
  · have h1 : simplicialJoinInr Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫
        (joinAssoc Δ[0] twoPoints Δ[0]).hom =
        simplicialJoinInl twoPoints Δ[0] ≫ simplicialJoinInr Δ[0] (simplicialJoin twoPoints Δ[0]) := by
      rw [← Category.assoc, ← simplicialJoinInl_naturality (simplicialJoinInr Δ[0] twoPoints)
        (𝟙 Δ[0]), Category.assoc, mapInr_joinAssoc]
    have h2 : simplicialJoinInl twoPoints (Δ[0] : SSet.{u + 1}) ≫ diagBaseIso.hom =
        twoPointsIsoNerveBool.hom ≫
          nerveMap (Join.inclLeft (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
          nerveMap joinBoolPUnitToCospan := by
      dsimp only [diagBaseIso, twoPointsJoinPointIsoHorn22]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc (simplicialJoinInl _ _),
        show (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit).hom =
          twoPointsIsoNerveBool.hom ×ₘ stdZeroIsoNerveDiscretePUnit.hom from rfl,
        simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), hnj_inl_b]
    have h3 : simplicialJoinInr Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫ diagMapL.{u} =
        twoPointsIsoNerveBool.hom ≫
          nerveMap (Join.inclLeft (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
          nerveMap joinBoolPUnitToCospan ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
          { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
            naturality _ _ _ := rfl } := by
      dsimp only [diagMapL]
      rw [reassoc_of% h1,
        ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _),
        simplicialJoinInr_naturality, Category.assoc,
        reassoc_of% hnj_inr_p, reassoc_of% h2]
    have hval := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) a₁
    refine hval.trans (ULift.ext (ComposableArrows.ext₀ ?_))
    change (p₀.obj (Join.right (joinBoolPUnitToCospan.obj
      (Join.left ((twoPointsIsoNerveBool.hom.app (op ⦋0⦌) a₁).obj 0))))) = ⟨(0 : Fin 2)⟩
    cases h0 : (twoPointsIsoNerveBool.hom.app (op ⦋0⦌) a₁).obj 0 with
    | mk x =>
      rcases x with ⟨b⟩
      cases b <;> rfl

private theorem diagMapL_eq_diagMapR_inr (b : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    diagMapL.{u}.app (op ⦋0⦌)
      ((simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0]).app (op ⦋0⦌) b) =
    diagMapR.{u}.app (op ⦋0⦌)
      ((simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0]).app (op ⦋0⦌) b) := by
  let p₀ : Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1} ⥤ ULift.{u} (Fin 2) :=
    diagDownJoin ⋙ arrProj.{u}
  have hnj_inr_p : simplicialJoinInr (nerve (Discrete PUnit.{u + 2})) (nerve CospanPoset.{u + 1}) ≫
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
      nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) :=
    nerveJoinIso_inr _ _
  have hnj_inr_b : simplicialJoinInr (nerve (Discrete (ULift.{u + 1} Bool))) (nerve (Discrete PUnit.{u + 2})) ≫
      (nerveJoinIso (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})).inv =
      nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) :=
    nerveJoinIso_inr _ _
  have hR : diagMapR.{u}.app (op ⦋0⦌)
      ((simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0]).app (op ⦋0⦌) b) =
      ULift.up (ComposableArrows.mk₀ ⟨(1 : Fin 2)⟩) := by
    have h1 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫ diagMapR.{u} =
        stdSimplex.δ (0 : Fin 2) ≫ uliftFin2NerveLift := by
      dsimp only [diagMapR]
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        simplicialJoinStdIso_zero_zero_inr]
    obtain rfl : b = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
  have hL : diagMapL.{u}.app (op ⦋0⦌)
      ((simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0]).app (op ⦋0⦌) b) =
      ULift.up (ComposableArrows.mk₀ ⟨(1 : Fin 2)⟩) := by
    have h1 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫
        (joinAssoc Δ[0] twoPoints Δ[0]).hom =
        simplicialJoinInr twoPoints Δ[0] ≫ simplicialJoinInr Δ[0] (simplicialJoin twoPoints Δ[0]) := by
      rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    have h2 : simplicialJoinInr twoPoints (Δ[0] : SSet.{u + 1}) ≫ diagBaseIso.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
          nerveMap joinBoolPUnitToCospan := by
      dsimp only [diagBaseIso, twoPointsJoinPointIsoHorn22]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc (simplicialJoinInr _ _),
        show (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit).hom =
          twoPointsIsoNerveBool.hom ×ₘ stdZeroIsoNerveDiscretePUnit.hom from rfl,
        simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), hnj_inr_b]
    have h3 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫ diagMapL.{u} =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
          nerveMap joinBoolPUnitToCospan ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
          { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
            naturality _ _ _ := rfl } := by
      dsimp only [diagMapL]
      rw [reassoc_of% h1,
        ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _),
        simplicialJoinInr_naturality, Category.assoc,
        reassoc_of% hnj_inr_p, reassoc_of% h2]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) b
    exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
  exact hL.trans hR.symm

private theorem diagMapL_eq_diagMapR : diagMapL.{u} = diagMapR.{u} := by
  have hposet {T : SSet.{u + 1}}
      (f g : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))))
      (hv : ∀ x : T _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
    ext ⟨⟨d⟩⟩ x
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    let φ : op ⦋d⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op
    have hf := ConcreteCategory.congr_hom (f.naturality φ) x
    have hg := ConcreteCategory.congr_hom (g.naturality φ) x
    have h0 := hv (T.map φ x)
    have h1 : (f.app (op ⦋d⦌) x).down.obj k = (f.app (op ⦋0⦌) (T.map φ x)).down.obj 0 :=
      congrArg (fun s : ULift (ComposableArrows (ULift.{u} (Fin 2)) 0) ↦ s.down.obj 0) hf.symm
    have h2 : (g.app (op ⦋d⦌) x).down.obj k = (g.app (op ⦋0⦌) (T.map φ x)).down.obj 0 :=
      congrArg (fun s : ULift (ComposableArrows (ULift.{u} (Fin 2)) 0) ↦ s.down.obj 0) hg.symm
    exact h1.trans ((congrArg (fun s ↦ s.down.obj 0) h0).trans h2.symm)
  apply hposet
  intro x
  rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact diagMapL_eq_diagMapR_inl a
  · exact diagMapL_eq_diagMapR_inr b

private def diagDownJoinNerve : nerve (Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ⟶
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Join (Discrete PUnit.{u + 1}) CospanPoset.{u})) where
  app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ diagDownJoin)
  naturality _ _ _ := rfl

private theorem diagChart_step0 :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
        diagChart.{u} =
      simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
        (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
        diagDownJoinNerve ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap diagIncl0.{u}) := by
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ stdOneIsoNerveULiftFin2.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫ nerveMap (Functor.const _ |>.obj ⟨(0 : Fin 2)⟩) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact ComposableArrows.ext₀ rfl
  dsimp only [diagChart]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp]
  have hp' : ((stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫
      (stdOneIsoNerveULiftFin2.hom ×ₘ diagBaseIso.hom)) =
      (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
        (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj
          (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) :=
    Prod.ext hδ1 (by simp)
  rw [hp', Functor.map_comp]
  simp only [Category.assoc]
  refine whisker_eq _ ?_
  have hnat := nerveJoinIso_naturality
    (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
    (𝟭 CospanPoset.{u + 1})
  have hnat' : simplicialJoinBifunctor.map
      (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj
        (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
        nerveMap (Join.mapPair
          (Functor.const (Discrete PUnit.{u + 2}) |>.obj
            (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) (𝟭 CospanPoset.{u + 1})) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg ((nerveJoinIso _ _).inv ≫ ·) hnat).trans
      ((Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.nerveJoinIso
        (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) _).trans
        (by rw [nerveMap_id']; rfl))).symm
  rw [← Category.assoc, hnat', Category.assoc]
  refine whisker_eq _ ?_
  ext ⟨⟨n⟩⟩ σ
  apply ULift.ext
  exact CategoryTheory.Functor.ext (fun x ↦ by
    change diagPosetDown.obj ((Join.mapPair
        (Functor.const (Discrete PUnit.{u + 2}) |>.obj
          (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
        (𝟭 CospanPoset.{u + 1})).obj (σ.obj x)) = diagIncl0.obj (diagDownJoin.obj (σ.obj x))
    cases σ.obj x <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem diagChart_step1 :
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
        diagChart.{u} =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ twoPointsJoinPointIsoHorn22.hom) ≫
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
        (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
        diagDownJoinNerve ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap diagIncl1.{u}) := by
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ stdOneIsoNerveULiftFin2.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫ nerveMap (Functor.const _ |>.obj ⟨(1 : Fin 2)⟩) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact ComposableArrows.ext₀ rfl
  dsimp only [diagChart, diagBaseIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp]
  have hp' : ((stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫
      (stdOneIsoNerveULiftFin2.hom ×ₘ (twoPointsJoinPointIsoHorn22.hom ≫ horn22IsoNerveCospan.hom))) =
      (𝟙 Δ[0] ×ₘ twoPointsJoinPointIsoHorn22.hom) ≫
        (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
        (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj
          (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) :=
    Prod.ext (hδ0.trans (Category.id_comp _).symm) (by simp)
  rw [hp', Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  have hnat := nerveJoinIso_naturality
    (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
    (𝟭 CospanPoset.{u + 1})
  have hnat' : simplicialJoinBifunctor.map
      (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj
        (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
        nerveMap (Join.mapPair
          (Functor.const (Discrete PUnit.{u + 2}) |>.obj
            (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) (𝟭 CospanPoset.{u + 1})) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg ((nerveJoinIso _ _).inv ≫ ·) hnat).trans
      ((Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.nerveJoinIso
        (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) _).trans
        (by rw [nerveMap_id']; rfl))).symm
  rw [← Category.assoc, hnat', Category.assoc]
  refine whisker_eq _ ?_
  ext ⟨⟨n⟩⟩ σ
  apply ULift.ext
  exact CategoryTheory.Functor.ext (fun x ↦ by
    change diagPosetDown.obj ((Join.mapPair
        (Functor.const (Discrete PUnit.{u + 2}) |>.obj
          (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
        (𝟭 CospanPoset.{u + 1})).obj (σ.obj x)) = diagIncl1.obj (diagDownJoin.obj (σ.obj x))
    cases σ.obj x <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem strictBifibrantNerve_congr {J : Type u} [SmallCategory J]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) {D₁ D₂ : J ⥤ (Cᵒᵖ ⥤ SSet.{u})}
    (hD₁ : ∀ j, BifibrantFor I (D₁.obj j)) (hD₂ : ∀ j, BifibrantFor I (D₂.obj j))
    (h : D₁ = D₂) :
    strictBifibrantNerve I D₁ hD₁ = strictBifibrantNerve I D₂ hD₂ := by
  subst h; rfl

private theorem strictKanDiagramNerve_congr {J : Type u} [SmallCategory J]
    {D₁ D₂ : J ⥤ SSet.{u}} (hD₁ : ∀ j, (D₁.obj j).KanComplex)
    (hD₂ : ∀ j, (D₂.obj j).KanComplex) (h : D₁ = D₂) :
    strictKanDiagramNerve D₁ hD₁ = strictKanDiagramNerve D₂ hD₂ := by
  subst h; rfl

private theorem diagChart_inr_eq :
    SSet.yonedaEquiv (simplicialJoinInr twoPoints (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinInr (Δ[1] : SSet.{u + 1}) (simplicialJoin twoPoints Δ[0]) ≫ diagChart.{u}) =
      ULift.up (nerveEquiv.symm (Join.right ⟨⟨(1, 1), by decide⟩⟩)) := by
  have hr : simplicialJoinInr (Δ[1] : SSet.{u + 1}) (simplicialJoin twoPoints Δ[0]) ≫
      diagChart.{u} =
      diagBaseIso.hom ≫ nerveMap (Join.inclRight (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
        diagPosetNerveLift := by
    dsimp only [diagChart]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    congr 1; rw [← Category.assoc]; congr 1
    exact nerveJoinIso_inr (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}
  have h0 : simplicialJoinInr twoPoints (Δ[0] : SSet.{u + 1}) ≫ diagBaseIso.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫
        nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
        nerveMap joinBoolPUnitToCospan := by
    dsimp only [diagBaseIso, twoPointsJoinPointIsoHorn22]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc (simplicialJoinInr _ _),
      show (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit).hom =
        twoPointsIsoNerveBool.hom ×ₘ stdZeroIsoNerveDiscretePUnit.hom from rfl,
      simplicialJoinInr_naturality, Category.assoc]
    congr 1; rw [← Category.assoc]; congr 1
    exact nerveJoinIso_inr (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})
  rw [hr, ← Category.assoc, h0, Category.assoc, Category.assoc]
  apply ULift.ext
  exact ComposableArrows.ext₀ rfl

private theorem diagKappa_isConstantConeMorphism
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {X : SSet.{u + 1}} (θ : bifibrantNerve I ⟶ X)
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    {p : E ⟶ B} (hp : letI := I; Fibration p)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (edgeTarget (strictBifibrantArrow I hE hB p ≫ θ)) :
        (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        diagChart.{u} ≫ strictBifibrantNerve I (diagPresheafFunctor p)
          (diagPresheafFunctor_bifibrant I hIcof hE hB hp) ≫ θ) :
    IsConstantConeMorphism
      (overcategoryVertex (edgeOfMap (strictBifibrantArrow I hE hB p ≫ θ)))
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ)
      κ := by
  refine ⟨?_, rfl⟩
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
  have hlhs : overcategoryJoinDiagram _
      (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) =
      (joinAssoc Δ[0] twoPoints Δ[0]).hom ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
          diagChart.{u} ≫ strictBifibrantNerve I (diagPresheafFunctor p)
            (diagPresheafFunctor_bifibrant I hIcof hE hB hp) ≫ θ := by
    rw [overcategoryJoinDiagram_comp, hκ_diag, ← Category.assoc, joinAssoc_naturality_left,
      Category.assoc]
  have hrhs : overcategoryJoinDiagram _
      (SSet.const (overcategoryVertex (edgeOfMap (strictBifibrantArrow I hE hB p ≫ θ))) :
        simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ _) =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 0 0).hom ≫ strictBifibrantArrow I hE hB p ≫ θ :=
    overcategoryJoinDiagram_const_edgeOfMap (strictBifibrantArrow I hE hB p ≫ θ)
      (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints)
  have hmL : (joinAssoc (Δ[0] : SSet.{u + 1}) twoPoints (Δ[0] : SSet.{u + 1})).hom ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
        diagChart.{u} ≫ strictBifibrantNerve I (diagPresheafFunctor p)
          (diagPresheafFunctor_bifibrant I hIcof hE hB hp) ≫ θ =
      diagMapL.{u} ≫ strictBifibrantNerve I (arrPresheafFunctor p)
        (arrPresheafFunctor_bifibrant I hE hB p) ≫ θ := by
    rw [← Category.assoc (simplicialJoinBifunctor.map _), diagChart_step0]
    simp only [Category.assoc]
    rw [strictBifibrantNerve_restrict_assoc]
    have hD0' : strictBifibrantNerve I (diagIncl0.{u} ⋙ diagPresheafFunctor p)
        (fun a ↦ diagPresheafFunctor_bifibrant I hIcof hE hB hp (diagIncl0.obj a)) =
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap arrProj.{u}) ≫
          strictBifibrantNerve I (arrPresheafFunctor p)
            (arrPresheafFunctor_bifibrant I hE hB p) := by
      rw [strictBifibrantNerve_restrict]
      exact strictBifibrantNerve_congr I _ _ (diagIncl0_comp_diagPresheafFunctor p)
    rw [hD0']
    dsimp only [diagMapL]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
    ext ⟨⟨n⟩⟩ σ
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [hlhs, hrhs, hmL, diagMapL_eq_diagMapR]
  dsimp only [diagMapR, strictBifibrantArrow]
  simp only [Category.assoc]

private theorem diagIncl1_comp_eval {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B) (c_op : Cᵒᵖ)
    (w : (pullback.fst p p).app c_op ≫ p.app c_op = (pullback.snd p p).app c_op ≫ p.app c_op) :
    diagIncl1.{u} ⋙ (diagPresheafFunctor p ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op) =
      joinCospanToSquare ⋙ strictSquareDiagram ((pullback.fst p p).app c_op)
        ((pullback.snd p p).app c_op) (p.app c_op) (p.app c_op) w := by
  have hobj : ∀ x,
      (diagIncl1.{u} ⋙ (diagPresheafFunctor p ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op)).obj x =
      (joinCospanToSquare ⋙ strictSquareDiagram ((pullback.fst p p).app c_op)
        ((pullback.snd p p).app c_op) (p.app c_op) (p.app c_op) w).obj x := by
    intro x
    cases x with
    | left _ => rfl
    | right c =>
      obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := c
      match a₁, a₂ with
      | 0, 0 => exact absurd rfl ha
      | 1, 0 => rfl
      | 0, 1 => rfl
      | 1, 1 => rfl
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
  rcases x with ⟨⟨⟨⟩⟩⟩ | cx
  · rcases y with ⟨⟨⟨⟩⟩⟩ | c
    · rcases f with ⟨⟨⟩⟩
      simp [diagIncl1, diagPresheafFunctor, joinCospanToSquare, joinCospanToSquareObj,
        strictSquareDiagram, squarePosetDiagram]
    · obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := c
      match b₁, b₂ with
      | 0, 0 => exact absurd rfl hb
      | 1, 0 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram]
      | 0, 1 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram]
      | 1, 1 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram]
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  · rcases y with ⟨⟨⟨⟩⟩⟩ | cy
    · exact PEmpty.elim f
    · obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := cx
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := cy
      rcases f with ⟨h⟩
      have hf' : (⟨a₁, ha₁⟩ : Fin 2) ≤ ⟨b₁, hb₁⟩ ∧ (⟨a₂, ha₂⟩ : Fin 2) ≤ ⟨b₂, hb₂⟩ :=
        leOfHom h
      have h1 : a₁ ≤ b₁ := hf'.1
      have h2 : a₂ ≤ b₂ := hf'.2
      match a₁, a₂, b₁, b₂ with
      | 0, 0, _, _ => exact absurd rfl ha
      | _, _, 0, 0 => exact absurd rfl hb
      | 1, 0, 1, 0 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram, Join.mapPair,
          Join.inclRight, Join.mkFunctor, Join.homInduction]
      | 0, 1, 0, 1 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram, Join.mapPair,
          Join.inclRight, Join.mkFunctor, Join.homInduction]
      | 1, 1, 1, 1 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram, Join.mapPair,
          Join.inclRight, Join.mkFunctor, Join.homInduction]
      | 1, 0, 1, 1 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram, Join.mapPair,
          Join.inclRight, Join.mkFunctor, Join.homInduction]
      | 0, 1, 1, 1 =>
        simp [diagIncl1, diagPresheafFunctor, strictPresheafSquare, joinCospanToSquare,
          joinCospanToSquareObj, strictSquareDiagram, squarePosetDiagram, Join.mapPair,
          Join.inclRight, Join.mkFunctor, Join.homInduction]
      | 1, 0, 0, 1 => omega
      | 0, 1, 1, 0 => omega
      | 1, 1, 1, 0 => omega
      | 1, 1, 0, 1 => omega
      | _ + 2, _, _, _ => omega
      | _, _ + 2, _, _ => omega
      | _, _, _ + 2, _ => omega
      | _, _, _, _ + 2 => omega

private theorem diagQ_isLimitDiagram
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    {p : E ⟶ B} (hp : letI := I; Fibration p)
    {b0 : (presheaves (nerve C)) _⦋0⦌}
    (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C)))
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        diagChart.{u} ≫ strictBifibrantNerve I (diagPresheafFunctor p)
          (diagPresheafFunctor_bifibrant I hIcof hE hB hp) ≫
          injectivePresheafComparison C I hIcof hIw) :
    IsLimitDiagram (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) := by
  let D := diagPresheafFunctor p
  let hD := diagPresheafFunctor_bifibrant I hIcof hE hB hp
  rw [isLimitDiagram_overcategory_iff]
  refine (@RelativeHomotopyBoundary.isLimitDiagram_functorSpaces_iff _ _
    (SSet.finite_of_iso twoPointsJoinPointIsoHorn22.symm) _).2 fun v ↦ ?_
  let c_op : Cᵒᵖ :=
    ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋0⦌) v).down.obj 0
  have : (E.obj c_op).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hE c_op
  have : (B.obj c_op).KanComplex := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hB c_op
  have : ((pullback p p).obj c_op).KanComplex :=
    pointwise_kanComplex_of_bifibrantFor I hIcof hIw (bifibrantFor_pullback_self I hIcof hE hp) c_op
  have : Fibration (p.app c_op) := pointwise_fibration_of_injectiveFibration I hIcof hIw hp c_op
  have hpb_c : IsPullback ((pullback.fst p p).app c_op) ((pullback.snd p p).app c_op)
      (p.app c_op) (p.app c_op) :=
    (IsPullback.of_hasPullback p p).map ((evaluation Cᵒᵖ SSet.{u}).obj c_op)
  let S_pb := strictKanSquareNerve ((pullback.fst p p).app c_op) ((pullback.snd p p).app c_op)
    (p.app c_op) (p.app c_op) hpb_c.w
  have hS_lim : IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ S_pb) :=
    isPullbackSquare_strictKanSquareNerve ((pullback.fst p p).app c_op)
      ((pullback.snd p p).app c_op) (p.app c_op) (p.app c_op) hpb_c
  have hcone_eq : overcategoryAmbientCone _
        (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) ≫
        evalAtVertex v spaces.{u} =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ twoPointsJoinPointIsoHorn22.hom) ≫
        horn22LeftConeIsoSquare.hom ≫ S_pb := by
    have h1 : overcategoryAmbientCone _
          (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
          diagChart.{u} ≫ strictBifibrantNerve I D hD ≫
            injectivePresheafComparison C I hIcof hIw := by
      rw [overcategoryAmbientCone, overcategoryJoinDiagram_comp, hκ_diag,
        ← Category.assoc _ (joinAssoc Δ[1] twoPoints Δ[0]).hom,
        joinAssoc_naturality_left, Category.assoc, Iso.inv_hom_id_assoc]
    rw [h1, Category.assoc]
    have hev_amb : (diagChart.{u} ≫ strictBifibrantNerve I D hD ≫
          injectivePresheafComparison C I hIcof hIw) ≫ evalAtVertex v spaces.{u} =
        diagChart.{u} ≫ strictKanDiagramNerve (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op)
          (fun a ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw (hD a) c_op) := by
      rw [Category.assoc, Category.assoc]
      congr 1
      exact strictBifibrantNerve_comp_theta_evalAtVertex I hIcof hIw D hD v
    rw [hev_amb]
    dsimp only [S_pb]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), diagChart_step1, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc, strictKanDiagramNerve_restrict,
      strictKanSquareNerve_eq]
    have hsq : horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
          (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [horn22LeftConeIsoSquare]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rfl
    rw [← Category.assoc (horn22LeftConeIsoSquare.hom), hsq, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    have hD1' : strictKanDiagramNerve (diagIncl1.{u} ⋙ (D ⋙ (evaluation Cᵒᵖ SSet.{u}).obj c_op))
        (fun a ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw (hD (diagIncl1.obj a)) c_op) =
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap joinCospanToSquare) ≫
          strictKanDiagramNerve (strictSquareDiagram ((pullback.fst p p).app c_op)
            ((pullback.snd p p).app c_op) (p.app c_op) (p.app c_op) hpb_c.w)
            (strictSquareDiagram_kanComplex _ _ _ _ _) := by
      rw [strictKanDiagramNerve_restrict]
      exact strictKanDiagramNerve_congr _ _ (diagIncl1_comp_eval p c_op hpb_c.w)
    rw [hD1', ← Category.assoc, ← Category.assoc joinCospanNerveIsoSquare.hom]
    refine congrArg (· ≫ strictKanDiagramNerve _ _) ?_
    ext ⟨⟨n⟩⟩ σ
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change joinCospanToSquare.obj (diagDownJoin.obj (σ.obj k)) =
      ((joinCospanNerveIsoSquare.hom.app (op ⦋n⦌) σ ⋙ squarePosetDown).obj k)
    refine Eq.trans ?_
      (congrArg squarePosetDown.obj (joinCospanNerveIsoSquare_hom_app_obj σ k)).symm
    cases σ.obj k <;> rfl
  rw [hcone_eq]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map twoPointsJoinPointIsoHorn22.hom))
    (horn22LeftConeIsoSquare.hom ≫ S_pb)).1 hS_lim

private theorem diagKappa_apexEdge
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {X : SSet.{u + 1}} (θ : bifibrantNerve I ⟶ X)
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    {p : E ⟶ B} (hp : letI := I; Fibration p)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    {b0 : X _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    {v : (simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hκ : IsConstantConeMorphism v q κ)
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        diagChart.{u} ≫ strictBifibrantNerve I (diagPresheafFunctor p)
          (diagPresheafFunctor_bifibrant I hIcof hE hB hp) ≫ θ) :
    (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge =
      SSet.yonedaEquiv
        (strictBifibrantArrow I hE (bifibrantFor_pullback_self I hIcof hE hp)
          (pullback.lift (𝟙 E) (𝟙 E) rfl) ≫ θ) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    hκ.yonedaEquiv_symm_apexEdge_edge, Category.assoc]
  have hproj : κ ≫ simplicialOvercategoryProjection _ =
      simplicialJoinInl (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
        (joinAssoc Δ[1] twoPoints Δ[0]).hom ≫
          diagChart.{u} ≫ strictBifibrantNerve I (diagPresheafFunctor p)
            (diagPresheafFunctor_bifibrant I hIcof hE hB hp) ≫ θ :=
    (simplicialOvercategoryProjection_homEquiv _ _).trans (congrArg _ hκ_diag)
  rw [hproj, ← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _),
    inl_joinAssoc, simplicialJoinInl_naturality, Category.id_comp]
  have hinl : simplicialJoinInl (nerve (ULift.{u + 1} (Fin 2))) (nerve CospanPoset.{u + 1}) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
      nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) :=
    nerveJoinIso_inl (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}
  dsimp only [diagChart, strictBifibrantArrow]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc (stdOneIsoNerveULiftFin2.hom),
    Category.assoc (stdOneIsoNerveULiftFin2.hom),
    ← Category.assoc (simplicialJoinInl (nerve (ULift.{u + 1} (Fin 2))) _),
    hinl, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ θ) ?_
  have hD_left : Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u} ⋙ diagPresheafFunctor p =
      arrPresheafFunctor (pullback.lift (f := p) (g := p) (𝟙 E) (𝟙 E) rfl) := by
    refine CategoryTheory.Functor.ext (fun k ↦ by obtain ⟨k⟩ := k; fin_cases k <;> rfl)
      (fun a b f ↦ ?_)
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    have hf' := ULift.up_le.{u, 0}.1 (leOfHom f)
    fin_cases a <;> fin_cases b
    · change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl; simp
    · change pullback.lift (𝟙 E) (𝟙 E) rfl =
        eqToHom rfl ≫ pullback.lift (𝟙 E) (𝟙 E) rfl ≫ eqToHom rfl; simp
    · exact absurd hf' (by decide)
    · change 𝟙 (pullback p p) = eqToHom rfl ≫ 𝟙 (pullback p p) ≫ eqToHom rfl; simp
  let uliftDown : nerve (ULift.{u + 1} (Fin 2)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
    { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙
        { obj k := ⟨k.down⟩
          map h := homOfLE (X := ULift.{u} (Fin 2)) (leOfHom (X := ULift.{u + 1} (Fin 2)) h) })
      naturality _ _ _ := rfl }
  have hcomp : nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
      diagPosetNerveLift ≫ strictBifibrantNerve I (diagPresheafFunctor p)
        (diagPresheafFunctor_bifibrant I hIcof hE hB hp) =
      uliftDown ≫
      strictBifibrantNerve I (arrPresheafFunctor (pullback.lift (𝟙 E) (𝟙 E) rfl))
        (arrPresheafFunctor_bifibrant I hE (bifibrantFor_pullback_self I hIcof hE hp) _) := by
    have h1 : nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
        diagPosetNerveLift =
        uliftDown ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (nerveMap (Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u})) := by
      ext ⟨⟨n⟩⟩ σ
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [← Category.assoc, h1, Category.assoc, strictBifibrantNerve_restrict]
    congr 1
    exact strictBifibrantNerve_congr I _ _ hD_left
  simp only [Category.assoc]
  rw [hcomp, ← Category.assoc]
  rfl

/-- For any injective fibration `p : E ⟶ B` between `I`-bifibrant presheaves, the strict
diagonal `E ⟶ pullback p p` represents the diagonal of `θ(p)` in `P(N(C))`, and hence is
homotopic in `P(N(C))` to `θ(fibrantDiagonal p)`. -/
private theorem exists_strictDiagonal_cone
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    {p : E ⟶ B} (hp : letI := I; Fibration p) :
    let θ := injectivePresheafComparison C I hIcof hIw
    let s_p := strictBifibrantArrow I hE hB p
    let b0 := edgeTarget (s_p ≫ θ)
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
        simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C)))
      (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
        simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C)))
      (hκ : IsConstantConeMorphism (overcategoryVertex (edgeOfMap (s_p ≫ θ))) q κ),
      IsLimitDiagram q ∧
        (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge =
          SSet.yonedaEquiv
            (strictBifibrantArrow I hE (bifibrantFor_pullback_self I hIcof hE hp)
              (pullback.lift (𝟙 E) (𝟙 E) rfl) ≫ θ) := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let s_p := strictBifibrantArrow I hE hB p
  let b0 := edgeTarget (s_p ≫ θ)
  let D := diagPresheafFunctor p
  let hD := diagPresheafFunctor_bifibrant I hIcof hE hB hp
  let κ_amb : simplicialJoin (Δ[1] : SSet.{u + 1})
      (simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ⟶ presheaves (nerve C) :=
    diagChart.{u} ≫ strictBifibrantNerve I D hD ≫ θ
  have hb0_eq : θ.app (op ⦋0⦌) (strictBifibrantVertex I B hB) = b0 := by
    have ht := strictBifibrantArrow_target I hE hB p
    change θ.app (op ⦋0⦌) (strictBifibrantVertex I B hB) =
      θ.app (op ⦋0⦌) (edgeTarget s_p)
    rw [ht]
  have hκ_inr : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫ κ_amb = SSet.const b0 := by
    have h1 : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
        (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom =
        simplicialJoinInr twoPoints Δ[0] ≫ simplicialJoinInr Δ[1] (simplicialJoin twoPoints Δ[0]) := by
      rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    rw [← Category.assoc, h1, Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← Category.assoc (simplicialJoinInr twoPoints Δ[0]),
      ← Category.assoc _ diagChart.{u} (strictBifibrantNerve I D hD ≫ θ),
      SSet.yonedaEquiv_comp, Category.assoc, diagChart_inr_eq]
    change θ.app (op ⦋0⦌) ((strictBifibrantNerve I D hD).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm (Join.right ⟨⟨(1, 1), by decide⟩⟩)))) = b0
    rw [strictBifibrantNerve_vertex]
    exact hb0_eq
  let κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C)) :=
    (simplicialOvercategoryHomEquiv _ _).symm
      ⟨(joinAssoc Δ[1] twoPoints Δ[0]).hom ≫ κ_amb, hκ_inr⟩
  have hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫ κ_amb :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply _)
  let q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C)) :=
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ
  have hκ : IsConstantConeMorphism (overcategoryVertex (edgeOfMap (s_p ≫ θ))) q κ :=
    diagKappa_isConstantConeMorphism I θ hE hB hp hIcof κ hκ_diag
  have hlim : IsLimitDiagram q :=
    diagQ_isLimitDiagram I hIcof hIw hE hB hp κ hκ_diag
  have hapex : (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge =
      SSet.yonedaEquiv
        (strictBifibrantArrow I hE (bifibrantFor_pullback_self I hIcof hE hp)
          (pullback.lift (𝟙 E) (𝟙 E) rfl) ≫ θ) :=
    diagKappa_apexEdge I θ hE hB hp hIcof hκ hκ_diag
  exact ⟨q, κ, hκ, hlim, hapex⟩

/-- Homotopic maps `Δ[1] ⟶ X` induce isomorphic arrows in `Ho(X)`. -/
private theorem arrowIso_of_areHomotopic {X : SSet.{u + 1}} [X.Quasicategory]
    {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ X} (h : AreHomotopic f₁ f₂) :
    Nonempty (CategoryTheory.Arrow.mk (SSet.HomotopyCategory.homMk (edgeOfMap f₁)) ≅
      CategoryTheory.Arrow.mk (SSet.HomotopyCategory.homMk (edgeOfMap f₂))) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  have hv (f : (Δ[1] : SSet.{u + 1}) ⟶ X) :
      arrowVertexOfEdge (edgeOfMap f) = SSet.functionSpaceVertexEquiv _ X f := by
    rw [arrowVertexOfEdge_eq]
    change SSet.functionSpaceVertexEquiv _ X (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)) = _
    rw [Equiv.symm_apply_apply]
  have he' : HomotopyCategory.mk (arrowVertexOfEdge (edgeOfMap f₁)) ≅
      HomotopyCategory.mk (arrowVertexOfEdge (edgeOfMap f₂)) := by
    rw [hv f₁, hv f₂]
    exact e
  have hcomp := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison X).mapIso he'
  have hEq (f : (Δ[1] : SSet.{u + 1}) ⟶ X) :
      Nonempty ((LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison X).obj
        (HomotopyCategory.mk (arrowVertexOfEdge (edgeOfMap f))) ≅
          CategoryTheory.Arrow.mk (SSet.HomotopyCategory.homMk (edgeOfMap f))) := by
    have h1 := homMk_evaluatedEdge_arrowVertexOfEdge (edgeOfMap f)
    have h2 : SSet.HomotopyCategory.homMk (edgeOfMap f) =
        eqToHom rfl ≫ SSet.HomotopyCategory.homMk (edgeOfMap f) ≫ eqToHom rfl := by simp
    exact nonempty_arrowIso_of_eq h1 h2 (Iso.refl _) (Iso.refl _) (by simp)
  obtain ⟨e₁⟩ := hEq f₁
  obtain ⟨e₂⟩ := hEq f₂
  exact ⟨e₁.symm ≪≫ hcomp ≪≫ e₂⟩

/-- Being valued in `sheavesOnSite (nerveTopology J)` is invariant under `AreHomotopic` for
edges `Δ[1] ⟶ presheaves (nerve C)`. -/
private theorem range_le_sheavesOnSite_of_areHomotopic
    (J : GrothendieckTopology C)
    {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)}
    (h : AreHomotopic f₁ f₂)
    (hf₁ : Subcomplex.range f₁ ≤ SiteSheaves.sheavesOnSite (nerveTopology J)) :
    Subcomplex.range f₂ ≤ SiteSheaves.sheavesOnSite (nerveTopology J) := by
  rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)] at hf₁ ⊢
  refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
  obtain ⟨eA⟩ := arrowIso_of_areHomotopic h
  have hv₁ : ∀ w : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      IsSiteSheaf (nerveTopology J) (f₁.app (op ⦋0⦌) w) := fun w ↦
    (mem_fullSubcategory_obj_zero _ _).1 (hf₁ (op ⦋0⦌) ⟨w, rfl⟩)
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact isLocal_of_iso (Arrow.leftFunc.mapIso eA) (hv₁ _)
  · exact isLocal_of_iso (Arrow.rightFunc.mapIso eA) (hv₁ _)

/-- `AreHomotopic` for edges in a full subcategory is reflected by its inclusion. -/
private theorem areHomotopic_of_comp_fullSubcategory_ι {X : SSet.{u + 1}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory)
    {g₁ g₂ : (Δ[1] : SSet.{u + 1}) ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (h : AreHomotopic (g₁ ≫ (fullSubcategory X P).ι) (g₂ ≫ (fullSubcategory X P).ι)) :
    AreHomotopic g₁ g₂ := by
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let ι := (fullSubcategory X P).ι
  obtain ⟨eA⟩ := arrowIso_of_areHomotopic h
  obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  let e₀ : (mapHomotopyCategory ι).obj (HomotopyCategory.mk (edgeSource g₁)) ≅
      (mapHomotopyCategory ι).obj (HomotopyCategory.mk (edgeSource g₂)) :=
    Arrow.leftFunc.mapIso eA
  let e₁ : (mapHomotopyCategory ι).obj (HomotopyCategory.mk (edgeTarget g₁)) ≅
      (mapHomotopyCategory ι).obj (HomotopyCategory.mk (edgeTarget g₂)) :=
    Arrow.rightFunc.mapIso eA
  let i₀ : HomotopyCategory.mk (edgeSource g₁) ≅ HomotopyCategory.mk (edgeSource g₂) :=
    hFF.preimageIso e₀
  let i₁ : HomotopyCategory.mk (edgeTarget g₁) ≅ HomotopyCategory.mk (edgeTarget g₂) :=
    hFF.preimageIso e₁
  have hw : HomotopyCategory.homMk (edgeOfMap g₁) ≫ i₁.hom =
      i₀.hom ≫ HomotopyCategory.homMk (edgeOfMap g₂) := by
    apply hFF.map_injective
    rw [Functor.map_comp, Functor.map_comp,
      show i₀.hom = hFF.preimage e₀.hom from rfl,
      show i₁.hom = hFF.preimage e₁.hom from rfl,
      hFF.map_preimage, hFF.map_preimage,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    have hEdge (g : (Δ[1] : SSet.{u + 1}) ⟶ (fullSubcategory X P : SSet.{u + 1})) :
        HomotopyCategory.homMk ((edgeOfMap g).map ι) = HomotopyCategory.homMk (edgeOfMap (g ≫ ι)) :=
      congrArg HomotopyCategory.homMk (Edge.ext (by
        rw [Edge.map_edge]
        exact (SSet.yonedaEquiv_comp g ι).symm))
    rw [hEdge g₁, hEdge g₂]
    exact eA.hom.w.symm
  have hret := areHomotopic_of_commSq i₀ i₁ hw
  change AreHomotopic (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g₁))
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g₂)) at hret
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hret

/-- **Diagonal representation in `Shv(N(C))`.** Let `p : E ⟶ B` be an injective fibration between
`I`-bifibrant presheaves whose `θ`-image lifts to an edge `g` of `Shv(N(C))`. Then
`θ(fibrantDiagonal p)` also lifts to an edge `g_diag` of `Shv(N(C))` representing the diagonal of
`g` in `Shv(N(C))`, so HTT Proposition 6.5.1.18 applies directly to `(g, g_diag)`. -/
theorem exists_sheafEdge_fibrantDiagonal
    (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
    {p : E ⟶ B} (hp : letI := I; Fibration p)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))
    (hg : g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
      strictBifibrantArrow I hE hB p ≫ injectivePresheafComparison C I hIcof hIw) :
    ∃ g_diag : (Δ[1] : SSet.{u + 1}) ⟶
        (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}),
      g_diag ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
        strictBifibrantArrow I
          (bifibrantFor_cotensorObj I hIcof hIw (Δ[1] : SSet.{u}) hE)
          (bifibrantFor_fibrantDiagonalTarget I hIcof hIw hB hp)
          (fibrantDiagonal p) ≫ injectivePresheafComparison C I hIcof hIw ∧
      (∀ m : ℕ,
        IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (edgeOfMap g) ↔
          IsEffectiveEpimorphism (edgeOfMap g) ∧
            IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (edgeOfMap g_diag)) ∧
      (IsNConnective ⊤ (edgeOfMap g) → IsNConnective ⊤ (edgeOfMap g_diag)) := by
  let Shv : SSet.{u + 1} := SiteSheaves.sheavesOnSite (nerveTopology J)
  let ι : Shv ⟶ presheaves (nerve C) := (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  let θ := injectivePresheafComparison C I hIcof hIw
  have : Shv.Quasicategory := fullSubcategory_quasicategory _
  have hShvTopos : IsInfinityTopos.{u, u + 1} Shv := by
    change IsInfinityTopos.{u, u + 1} (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
    exact isInfinityTopos_siteSheaves (nerveTopology J)
  let hShv : ConnectivityAmbient Shv := hShvTopos.connectivityAmbient
  let s_p := strictBifibrantArrow I hE hB p
  let hP := bifibrantFor_pullback_self I hIcof hE hp
  let hCot := bifibrantFor_cotensorObj I hIcof hIw (Δ[1] : SSet.{u}) hE
  let hTgt := bifibrantFor_fibrantDiagonalTarget I hIcof hIw hB hp
  let s_δ := strictBifibrantArrow I hE hP (pullback.lift (𝟙 E) (𝟙 E) rfl)
  let s_fib := strictBifibrantArrow I hCot hTgt (fibrantDiagonal p)
  -- Step 1: Compare `s_δ ≫ θ` and `s_fib ≫ θ` in `presheaves (nerve C)` via `strictDiagonal_comp_diagTargetComp`
  have hδ_fib : AreHomotopic (s_δ ≫ θ) (s_fib ≫ θ) := by
    let s_cE := strictBifibrantArrow I hE hCot (constPathMap E)
    let s_dt := strictBifibrantArrow I hP hTgt (diagTargetComp p)
    have hcE_iso : IsIso (SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hE hCot (constPathMap E)).map θ)) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (s_cE ≫ θ))) _
        (by rw [Edge.map_edge, SSet.yonedaEquiv_comp]; rfl)
        (isEquivalenceEdge_strictBifibrantArrow_comp_theta I hIcof hIw hE hCot
          (diagramWeakEquivalences_constPathMap (fun c ↦
            pointwise_kanComplex_of_bifibrantFor I hIcof hIw hE c)))
    have hdt_iso : IsIso (SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hP hTgt (diagTargetComp p)).map θ)) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (s_dt ≫ θ))) _
        (by rw [Edge.map_edge, SSet.yonedaEquiv_comp]; rfl)
        (isEquivalenceEdge_strictBifibrantArrow_comp_theta I hIcof hIw hP hTgt
          (diagramWeakEquivalences_diagTargetComp
            (fun c ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw hB c)
            (fun c ↦ pointwise_fibration_of_injectiveFibration I hIcof hIw hp c)))
    have hcomp1 := homMk_strictBifibrantEdge_comp I hE hP hTgt
      (pullback.lift (𝟙 E) (𝟙 E) rfl) (diagTargetComp p)
    have hcomp2 := homMk_strictBifibrantEdge_comp I hE hCot hTgt
      (constPathMap E) (fibrantDiagonal p)
    have hsq_N : SSet.HomotopyCategory.homMk (strictBifibrantEdge I hE hP (pullback.lift (𝟙 E) (𝟙 E) rfl)) ≫
        SSet.HomotopyCategory.homMk (strictBifibrantEdge I hP hTgt (diagTargetComp p)) =
        SSet.HomotopyCategory.homMk (strictBifibrantEdge I hE hCot (constPathMap E)) ≫
        SSet.HomotopyCategory.homMk (strictBifibrantEdge I hCot hTgt (fibrantDiagonal p)) := by
      rw [hcomp1, hcomp2, strictDiagonal_comp_diagTargetComp p]
    have hsq_P := congrArg (mapHomotopyCategory θ).map hsq_N
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hsq_P
    have hret := areHomotopic_of_commSq
      (@asIso _ _ _ _ (SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hE hCot (constPathMap E)).map θ)) hcE_iso)
      (@asIso _ _ _ _ (SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hP hTgt (diagTargetComp p)).map θ)) hdt_iso)
      hsq_P
    have he1 : SSet.yonedaEquiv.symm
        ((strictBifibrantEdge I hE hP (pullback.lift (𝟙 E) (𝟙 E) rfl)).map θ).edge = s_δ ≫ θ := by
      rw [Edge.map_edge]
      change SSet.yonedaEquiv.symm (θ.app (op ⦋1⦌) (SSet.yonedaEquiv s_δ)) = s_δ ≫ θ
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    have he2 : SSet.yonedaEquiv.symm
        ((strictBifibrantEdge I hCot hTgt (fibrantDiagonal p)).map θ).edge = s_fib ≫ θ := by
      rw [Edge.map_edge]
      change SSet.yonedaEquiv.symm (θ.app (op ⦋1⦌) (SSet.yonedaEquiv s_fib)) = s_fib ≫ θ
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rwa [he1, he2] at hret
  -- Step 2: Construct the diagonal `(q_sh, κ_sh)` of `g` in `Shv` and push forward along `ι`
  let π_sh := simplicialOvercategoryProjection
    (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  have hfin_tp : (simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).Finite :=
    SSet.finite_of_iso twoPointsJoinPointIsoHorn22.symm
  obtain ⟨q_sh, hq_sh, hlim_sh⟩ := hShv.exists_isLimitDiagram_overcategory (edgeTarget g) twoPoints
    (SSet.const (overcategoryVertex (edgeOfMap g)))
  obtain ⟨κ_sh, hκ_sh⟩ := hlim_sh.exists_isConstantConeMorphism hq_sh
  let Ψ := pointSliceMap ι (edgeTarget g)
  have hκ_sh' := hκ_sh.comp Ψ
  rw [pointSliceMap_overcategoryVertex ι (edgeOfMap g)] at hκ_sh'
  have hlim_sh' : IsLimitDiagram (q_sh ≫ Ψ) :=
    isLimitDiagram_comp_pointSliceMap ι (edgeTarget g) hlim_sh fun r hr ↦
      (isLeftExact_sheavesOnSite_ι (nerveTopology J)).isLimitDiagram_postcomp hfin_tp hr
  -- Step 3: Compare with `exists_strictDiagonal_cone` in `P(N(C))_{/ι(edgeTarget g)}`
  obtain ⟨q_st, κ_st, hκ_st, hlim_st, hapex_st⟩ := exists_strictDiagonal_cone I hIcof hIw hE hB hp
  have hTarget_eq : ι.app (op ⦋0⦌) (edgeTarget g) = edgeTarget (s_p ≫ θ) := by
    change (g ≫ ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [hg]
  have hEdge_g : ((edgeOfMap g).map ι).edge = (edgeOfMap (s_p ≫ θ)).edge := by
    rw [Edge.map_edge]
    change ι.app (op ⦋1⦌) (SSet.yonedaEquiv g) = SSet.yonedaEquiv (s_p ≫ θ)
    rw [← SSet.yonedaEquiv_comp, hg]
  have hSh_st : AreHomotopic
      (SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge) (s_δ ≫ θ) := by
    have hApex_eq : SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge =
        SSet.yonedaEquiv.symm (hκ_sh'.apexEdge.map (simplicialOvercategoryProjection _)).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hκ_sh.yonedaEquiv_symm_apexEdge_edge,
        hκ_sh'.yonedaEquiv_symm_apexEdge_edge]
      simp only [Category.assoc]
      exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u + 1}) _ ≫ κ_sh ≫ f)
        (pointSliceMap_projection ι (edgeTarget g)).symm
    rw [hApex_eq]
    have hst_eq : s_δ ≫ θ =
        SSet.yonedaEquiv.symm (hκ_st.apexEdge.map (simplicialOvercategoryProjection _)).edge := by
      rw [hapex_st, Equiv.symm_apply_apply]
    rw [hst_eq]
    -- Align basepoints `ι(edgeTarget g) = edgeTarget (s_p ≫ θ)` and vertices
    have key : ∀ {b₁ b₂ : (presheaves (nerve C)) _⦋0⦌} (hb : b₁ = b₂)
        {a₁ a₂ : (presheaves (nerve C)) _⦋0⦌}
        {e₁ : (presheaves (nerve C)).Edge a₁ b₁} {e₂ : (presheaves (nerve C)).Edge a₂ b₂}
        (he : e₁.edge = e₂.edge)
        {q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
          simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C))}
        {κ₁ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
          simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C))}
        (h₁ : IsConstantConeMorphism (overcategoryVertex e₁) q₁ κ₁) (hl₁ : IsLimitDiagram q₁)
        {q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
          simplicialOvercategory (SSet.const b₂ : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C))}
        {κ₂ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
          simplicialOvercategory (SSet.const b₂ : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C))}
        (h₂ : IsConstantConeMorphism (overcategoryVertex e₂) q₂ κ₂) (hl₂ : IsLimitDiagram q₂),
        AreHomotopic
          (SSet.yonedaEquiv.symm (h₁.apexEdge.map (simplicialOvercategoryProjection _)).edge)
          (SSet.yonedaEquiv.symm (h₂.apexEdge.map (simplicialOvercategoryProjection _)).edge) := by
      rintro b₁ _ rfl a₁ a₂ e₁ e₂ he q₁ κ₁ h₁ hl₁ q₂ κ₂ h₂ hl₂
      have hv : overcategoryVertex e₁ = overcategoryVertex e₂ := by
        apply (simplicialOvercategoryVertexEquiv _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
          simplicialOvercategoryVertexEquiv_overcategoryVertex, he]
      have key2 : ∀ {v₁ v₂ : (simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶
            presheaves (nerve C))) _⦋0⦌} (_hv : v₁ = v₂)
          (h₁ : IsConstantConeMorphism v₁ q₁ κ₁) (h₂ : IsConstantConeMorphism v₂ q₂ κ₂),
          AreHomotopic
            (SSet.yonedaEquiv.symm (h₁.apexEdge.map (simplicialOvercategoryProjection _)).edge)
            (SSet.yonedaEquiv.symm (h₂.apexEdge.map (simplicialOvercategoryProjection _)).edge) := by
        rintro v₁ _ rfl h₁ h₂
        let : (simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ presheaves (nerve C))).Quasicategory :=
          quasicategory_simplicialOvercategory _
        have hh := (h₁.areHomotopic_apexEdge h₂ hl₁ hl₂).comp_right (simplicialOvercategoryProjection _)
        rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hh
      exact key2 hv h₁ h₂
    exact key hTarget_eq hEdge_g hκ_sh' hlim_sh' hκ_st hlim_st
  have hSh_fib : AreHomotopic
      (SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge) (s_fib ≫ θ) :=
    hSh_st.trans hδ_fib
  -- Step 4: Lift `s_fib ≫ θ` to `g_diag : Δ[1] ⟶ Shv`
  have hrange : Subcomplex.range (s_fib ≫ θ) ≤ SiteSheaves.sheavesOnSite (nerveTopology J) := by
    refine range_le_sheavesOnSite_of_areHomotopic J hSh_fib ?_
    have h1 : SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge =
        SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge ≫ ι :=
      (SSet.yonedaEquiv_symm_comp _ ι).symm
    rw [h1]
    rintro n _ ⟨x, rfl⟩
    exact ((SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge).app n x).2
  let g_diag : (Δ[1] : SSet.{u + 1}) ⟶ Shv := Subcomplex.lift (s_fib ≫ θ) hrange
  have hg_diag : g_diag ≫ ι = s_fib ≫ θ := Subcomplex.lift_ι (s_fib ≫ θ) hrange
  -- Step 5: Reflect `AreHomotopic` into `Shv` and apply HTT Proposition 6.5.1.18
  have hare_sh : AreHomotopic (SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge) g_diag := by
    apply areHomotopic_of_comp_fullSubcategory_ι
    change AreHomotopic (SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge ≫ ι) (g_diag ≫ ι)
    rw [hg_diag, SSet.yonedaEquiv_symm_comp]
    exact hSh_fib
  have hare_sh' : AreHomotopic (SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge)
      (SSet.yonedaEquiv.symm (edgeOfMap g_diag).edge) := by
    have hgd : SSet.yonedaEquiv.symm (edgeOfMap g_diag).edge = g_diag :=
      Equiv.symm_apply_apply SSet.yonedaEquiv g_diag
    rwa [hgd]
  refine ⟨g_diag, hg_diag, fun m ↦ ?_, fun htop ↦ ?_⟩
  · rw [hShv.isNConnective_succ_iff hκ_sh hlim_sh m]
    exact and_congr_right fun _ ↦ isNConnective_iff_of_areHomotopic hare_sh' _
  · exact (isNConnective_iff_of_areHomotopic hare_sh' ⊤).1
      (hShv.isNConnective_top_diagonal htop hκ_sh hlim_sh)

end DiagonalInSheaves

/-! ### Section 3: Discharging `hconn` (`localEquivalenceEdges ↔ infinityConnectiveEdges`) -/

section ConnectivityEquivalence

private theorem isNConnective_top_iff' {X : SSet.{u + 1}} {x y : X _⦋0⦌} {f : X.Edge x y} :
    IsNConnective ⊤ f ↔ ∀ m : ℕ, IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  ⟨fun ⟨heff, h⟩ m ↦ ⟨heff, fun k _ ↦ h k (WithTop.coe_lt_top k)⟩,
   fun h ↦ ⟨(h 0).1, fun k _ ↦ (h (k + 1)).2 k (by exact_mod_cast Nat.lt_succ_self k)⟩⟩

variable (J : GrothendieckTopology C) (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

private theorem isLocallySurjective_iff_of_edge_eq {S : SSet.{u}} [S.Quasicategory]
    (K : InfinityGrothendieckTopology S)
    {x y x' y' : (presheaves S) _⦋0⦌}
    (e : (presheaves S).Edge x y) (e' : (presheaves S).Edge x' y') (h : e.edge = e'.edge) :
    IsLocallySurjective K e ↔ IsLocallySurjective K e' := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨e', rfl, rfl⟩ := e'
  cases h
  rfl

include hIcof hIw in
/-- Degree-`m` forward induction: for any injective fibration `p : E ⟶ B` between `I`-bifibrant
sheaves, if `p` has local simplicial boundary lifts then `θ(p)` is `m`-connective in `Shv(N(C))`. -/
private theorem isNConnective_of_hasLocalSimplicialLifts (m : ℕ) :
    ∀ {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
      {p : E ⟶ B} (_hp : letI := I; Fibration p)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
        strictBifibrantArrow I hE hB p ≫ injectivePresheafComparison C I hIcof hIw →
      HasLocalSimplicialLifts J p →
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (edgeOfMap g) := by
  induction m with
  | zero =>
    intro E B hE hB p hp g hg hlifts
    let s := strictBifibrantArrow I hE hB p
    have hfib_p : ∀ c : C, Fibration ((edgePresheafMap I s).app (op c)) := fun c ↦ by
      rw [edgePresheafMap_strictBifibrantArrow]
      exact pointwise_fibration_of_injectiveFibration I hIcof hIw hp (op c)
    have hzero : HasLocalZeroLifts J (edgePresheafMap I s) := by
      rw [edgePresheafMap_strictBifibrantArrow, hasLocalZeroLifts_iff_strictLiftSieve_zero]
      intro c u v hsq
      exact hlifts c 0 u v hsq
    have hsurj : IsLocallySurjective (nerveTopology J)
        (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw)) :=
      (hasLocalZeroLifts_iff_isLocallySurjective I hIcof hIw J s hfib_p).1 hzero
    have heq : ((edgeOfMap g).map (SiteSheaves.sheavesOnSite (nerveTopology J)).ι).edge =
        (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw)).edge := by
      rw [Edge.map_edge]
      change ((SiteSheaves.sheavesOnSite (nerveTopology J)).ι).app (op ⦋1⦌) (SSet.yonedaEquiv g) =
        SSet.yonedaEquiv (s ≫ injectivePresheafComparison C I hIcof hIw)
      rw [← SSet.yonedaEquiv_comp, hg]
    have heff : IsEffectiveEpimorphism (edgeOfMap g) :=
      (isEffectiveEpimorphism_iff_isLocallySurjective (edgeOfMap g)).2
        ((isLocallySurjective_iff_of_edge_eq (nerveTopology J) _ _ heq).2 hsurj)
    exact (isNConnective_zero_iff (edgeOfMap g)).2 heff
  | succ m ih =>
    intro E B hE hB p hp g hg hlifts
    obtain ⟨g_diag, hg_diag, hsucc, -⟩ :=
      exists_sheafEdge_fibrantDiagonal J I hIcof hIw hE hB hp g hg
    have h0 : IsEffectiveEpimorphism (edgeOfMap g) := by
      let s := strictBifibrantArrow I hE hB p
      have hfib_p : ∀ c : C, Fibration ((edgePresheafMap I s).app (op c)) := fun c ↦ by
        rw [edgePresheafMap_strictBifibrantArrow]
        exact pointwise_fibration_of_injectiveFibration I hIcof hIw hp (op c)
      have hzero : HasLocalZeroLifts J (edgePresheafMap I s) := by
        rw [edgePresheafMap_strictBifibrantArrow, hasLocalZeroLifts_iff_strictLiftSieve_zero]
        intro c u v hsq
        exact hlifts c 0 u v hsq
      have heq : ((edgeOfMap g).map (SiteSheaves.sheavesOnSite (nerveTopology J)).ι).edge =
          (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw)).edge := by
        rw [Edge.map_edge]
        change ((SiteSheaves.sheavesOnSite (nerveTopology J)).ι).app (op ⦋1⦌) (SSet.yonedaEquiv g) =
          SSet.yonedaEquiv (s ≫ injectivePresheafComparison C I hIcof hIw)
        rw [← SSet.yonedaEquiv_comp, hg]
      exact (isEffectiveEpimorphism_iff_isLocallySurjective (edgeOfMap g)).2
        ((isLocallySurjective_iff_of_edge_eq (nerveTopology J) _ _ heq).2
          ((hasLocalZeroLifts_iff_isLocallySurjective I hIcof hIw J s hfib_p).1 hzero))
    exact (hsucc m).2 ⟨h0,
      ih (bifibrantFor_cotensorObj I hIcof hIw (Δ[1] : SSet.{u}) hE)
        (bifibrantFor_fibrantDiagonalTarget I hIcof hIw hB hp)
        (fibration_fibrantDiagonal I hIcof hIw hp) g_diag hg_diag
        (hasLocalSimplicialLifts_fibrantDiagonal J hlifts)⟩

include hIcof hIw in
/-- Dimension-`k` backward induction: for any injective fibration `p : E ⟶ B` between
`I`-bifibrant sheaves, if `θ(p)` is `∞`-connective in `Shv(N(C))` then `p` has local
`∂Δ[k] ↪ Δ[k]` lifts. -/
private theorem strictLiftSieve_mem_of_isNConnective_top (k : ℕ) :
    ∀ {E B : Cᵒᵖ ⥤ SSet.{u}} (hE : BifibrantFor I E) (hB : BifibrantFor I B)
      {p : E ⟶ B} (_hp : letI := I; Fibration p)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
        strictBifibrantArrow I hE hB p ≫ injectivePresheafComparison C I hIcof hIw →
      IsNConnective ⊤ (edgeOfMap g) →
      ∀ (c : C) (u : (∂Δ[k] : SSet.{u}) ⟶ E.obj (op c)) (v : (Δ[k] : SSet.{u}) ⟶ B.obj (op c)),
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v = u ≫ p.app (op c) →
        strictLiftSieve p u v ∈ J c := by
  induction k with
  | zero =>
    intro E B hE hB p hp g hg htop c u v hsq
    let s := strictBifibrantArrow I hE hB p
    have hfib_p : ∀ c : C, Fibration ((edgePresheafMap I s).app (op c)) := fun c ↦ by
      rw [edgePresheafMap_strictBifibrantArrow]
      exact pointwise_fibration_of_injectiveFibration I hIcof hIw hp (op c)
    have heff : IsEffectiveEpimorphism (edgeOfMap g) :=
      (isNConnective_zero_iff (edgeOfMap g)).1 (isNConnective_top_iff'.1 htop 0)
    have heq : ((edgeOfMap g).map (SiteSheaves.sheavesOnSite (nerveTopology J)).ι).edge =
        (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw)).edge := by
      rw [Edge.map_edge]
      change ((SiteSheaves.sheavesOnSite (nerveTopology J)).ι).app (op ⦋1⦌) (SSet.yonedaEquiv g) =
        SSet.yonedaEquiv (s ≫ injectivePresheafComparison C I hIcof hIw)
      rw [← SSet.yonedaEquiv_comp, hg]
    have hsurj : IsLocallySurjective (nerveTopology J)
        (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw)) :=
      (isLocallySurjective_iff_of_edge_eq (nerveTopology J) _ _ heq).1
        ((isEffectiveEpimorphism_iff_isLocallySurjective (edgeOfMap g)).1 heff)
    have hzero : HasLocalZeroLifts J p := by
      rw [← edgePresheafMap_strictBifibrantArrow I hE hB p]
      exact (hasLocalZeroLifts_iff_isLocallySurjective I hIcof hIw J s hfib_p).2 hsurj
    exact (hasLocalZeroLifts_iff_strictLiftSieve_zero J p).1 hzero c u v hsq
  | succ k ih =>
    intro E B hE hB p hp g hg htop
    obtain ⟨g_diag, hg_diag, -, hdiag_top⟩ :=
      exists_sheafEdge_fibrantDiagonal J I hIcof hIw hE hB hp g hg
    exact strictLiftSieve_succ_mem_of_fibrantDiagonal J
      (fun c ↦ pointwise_fibration_of_injectiveFibration I hIcof hIw hp c) k
      (ih (bifibrantFor_cotensorObj I hIcof hIw (Δ[1] : SSet.{u}) hE)
        (bifibrantFor_fibrantDiagonalTarget I hIcof hIw hB hp)
        (fibration_fibrantDiagonal I hIcof hIw hp) g_diag hg_diag (hdiag_top htop))

include hIcof hIw in
/-- **Discharge of `hconn` (HTT Proposition 6.5.2.14).** An edge `s` of `N(A'°)` whose image under
`θ = injectivePresheafComparison` lies in `Shv(N(C))` is a local equivalence if and only if its
image in `Shv(N(C))` is `∞`-connective. -/
theorem mem_localEquivalenceEdges_iff_mem_infinityConnectiveEdges
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))
    (hg : g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
      s ≫ injectivePresheafComparison C I hIcof hIw) :
    s ∈ localEquivalenceEdges J I ↔ g ∈ infinityConnectiveEdges _ := by
  let Shv : SSet.{u + 1} := SiteSheaves.sheavesOnSite (nerveTopology J)
  let ι : Shv ⟶ presheaves (nerve C) := (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  let θ := injectivePresheafComparison C I hIcof hIw
  have : Shv.Quasicategory := fullSubcategory_quasicategory _
  let X := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).val
  let Y := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val
  have hX : BifibrantFor I X :=
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property
  have hY : BifibrantFor I Y :=
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property
  let f : X ⟶ Y := edgePresheafMap I s
  have hs_eq : strictBifibrantArrow I hX hY f = s := strictBifibrantArrow_edgePresheafMap I s
  -- Factor `f = i ≫ p` in `I` with `i` a trivial cofibration and `p` a fibration
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := I
  let d := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})) f
  let E := d.Z
  let i := d.i
  let p := d.p
  have hfac : i ≫ p = f := d.fac
  have hi_trivCof : trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}) i := d.hi
  have hp_fib : fibrations (Cᵒᵖ ⥤ SSet.{u}) p := d.hp
  have hi_cof : Cofibration i := (cofibration_iff _).2 hi_trivCof.1
  have hi_weq : WeakEquivalence i := (weakEquivalence_iff _).2 hi_trivCof.2
  have hp_f : Fibration p := (fibration_iff _).2 hp_fib
  have hE : BifibrantFor I E := by
    refine ⟨?_, ?_⟩
    · have : IsCofibrant X := hX.1
      exact isCofibrant_of_cofibration i
    · have : IsFibrant Y := hY.2
      exact isFibrant_of_fibration p
  have hi_diagWeq : diagramWeakEquivalences Cᵒᵖ SSet.{u} i := by
    rw [← hIw]
    exact hi_trivCof.2
  -- Show `θ(i)` is an equivalence edge, so `θ(E) ∈ Shv` and `g` is homotopic to `g_p`
  let s_i := strictBifibrantArrow I hX hE i
  let s_p := strictBifibrantArrow I hE hY p
  have hi_iso : IsIso (SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hX hE i).map θ)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (s_i ≫ θ))) _
      (by rw [Edge.map_edge, SSet.yonedaEquiv_comp]; rfl)
      (isEquivalenceEdge_strictBifibrantArrow_comp_theta I hIcof hIw hX hE hi_diagWeq)
  have hcomp_N := homMk_strictBifibrantEdge_comp I hX hE hY i p
  have hcomp_P := congrArg (mapHomotopyCategory θ).map hcomp_N
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hcomp_P
  have hsp_are : AreHomotopic (s ≫ θ) (s_p ≫ θ) := by
    have hsq : SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hX hY f).map θ) ≫ 𝟙 _ =
        SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hX hE i).map θ) ≫
          SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hE hY p).map θ) := by
      rw [Category.comp_id, hcomp_P, hfac]
    have hret := areHomotopic_of_commSq
      (@asIso _ _ _ _ (SSet.HomotopyCategory.homMk ((strictBifibrantEdge I hX hE i).map θ)) hi_iso)
      (Iso.refl _) hsq
    have he1 : SSet.yonedaEquiv.symm ((strictBifibrantEdge I hX hY f).map θ).edge = s ≫ θ := by
      rw [Edge.map_edge]
      change SSet.yonedaEquiv.symm (θ.app (op ⦋1⦌) (SSet.yonedaEquiv (strictBifibrantArrow I hX hY f))) = s ≫ θ
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, hs_eq]
    have he2 : SSet.yonedaEquiv.symm ((strictBifibrantEdge I hE hY p).map θ).edge = s_p ≫ θ := by
      rw [Edge.map_edge]
      change SSet.yonedaEquiv.symm (θ.app (op ⦋1⦌) (SSet.yonedaEquiv s_p)) = s_p ≫ θ
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rwa [he1, he2] at hret
  have hrange_p : Subcomplex.range (s_p ≫ θ) ≤ SiteSheaves.sheavesOnSite (nerveTopology J) := by
    refine range_le_sheavesOnSite_of_areHomotopic J hsp_are ?_
    rw [← hg]
    rintro n _ ⟨x, rfl⟩
    exact (g.app n x).2
  let g_p : (Δ[1] : SSet.{u + 1}) ⟶ Shv := Subcomplex.lift (s_p ≫ θ) hrange_p
  have hg_p : g_p ≫ ι = s_p ≫ θ := Subcomplex.lift_ι (s_p ≫ θ) hrange_p
  have hare_sh : AreHomotopic g g_p := by
    apply areHomotopic_of_comp_fullSubcategory_ι
    change AreHomotopic (g ≫ ι) (g_p ≫ ι)
    rw [hg, hg_p]
    exact hsp_are
  -- Local equivalence invariance along `f = i ≫ p` (since `i` is an objectwise weak equivalence)
  have hloc_iff : IsLocalEquivalence J f ↔ IsLocalEquivalence J p := by
    have hi_loc : localEquivalences J i := diagramWeakEquivalences_le_localEquivalences J i hi_diagWeq
    have h23 := localEquivalences_hasTwoOutOfThreeProperty J
    exact ⟨fun h ↦ h23.of_precomp i p hi_loc (hfac.symm ▸ h),
      fun h ↦ hfac ▸ h23.comp_mem i p hi_loc h⟩
  -- `∞`-connectivity invariance along `AreHomotopic g g_p`
  have hconn_iff : g ∈ infinityConnectiveEdges Shv ↔ IsNConnective ⊤ (edgeOfMap g_p) := by
    have hare_sh' : AreHomotopic (SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv g)).edge)
        (SSet.yonedaEquiv.symm (edgeOfMap g_p).edge) := by
      have hg1 : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv g)).edge = g :=
        Equiv.symm_apply_apply SSet.yonedaEquiv g
      have hg2 : SSet.yonedaEquiv.symm (edgeOfMap g_p).edge = g_p :=
        Equiv.symm_apply_apply SSet.yonedaEquiv g_p
      rwa [hg1, hg2]
    exact isNConnective_iff_of_areHomotopic hare_sh' ⊤
  -- Equivalence for the injective fibration `p`
  have hp_iff : IsLocalEquivalence J p ↔ IsNConnective ⊤ (edgeOfMap g_p) := by
    rw [isLocalEquivalence_iff_hasLocalSimplicialLifts J p
      (fun c ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw hE c)
      (fun c ↦ pointwise_kanComplex_of_bifibrantFor I hIcof hIw hY c)
      (fun c ↦ pointwise_fibration_of_injectiveFibration I hIcof hIw hp_f c)]
    constructor
    · intro hlifts
      exact isNConnective_top_iff'.2 fun m ↦
        isNConnective_of_hasLocalSimplicialLifts J I hIcof hIw m hE hY hp_f g_p hg_p hlifts
    · intro htop c k u v hsq
      exact strictLiftSieve_mem_of_isNConnective_top J I hIcof hIw k hE hY hp_f g_p hg_p htop
        c u v hsq
  change IsLocalEquivalence J f ↔ g ∈ infinityConnectiveEdges Shv
  rw [hloc_iff, hconn_iff, hp_iff]

end ConnectivityEquivalence

/-! ### Section 4: Unconditional HTT Proposition 6.5.2.14 -/

section Unconditional

/-- Hypercompleteness (`hypercompletion X = ⊤`) is invariant under categorical equivalences
between ∞-topoi. -/
theorem hypercompletion_eq_top_of_categoricalEquivalences {X Y : SSet.{u + 1}}
    [X.Quasicategory] {F : X ⟶ Y} (hF : SSet.categoricalEquivalences F)
    (hY : IsInfinityTopos.{u, u + 1} Y) (hYtop : hypercompletion Y = ⊤) :
    hypercompletion X = ⊤ := by
  let : Y.Quasicategory := hY.quasicategory
  have hX : IsInfinityTopos.{u, u + 1} X := hY.of_categoricalEquivalences_target hF
  obtain ⟨G, hFG, hGF⟩ := exists_homotopyInverse_cat hF
  have hAdj : IsQuasicategoryLeftAdjoint F G :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hFG hGF
  have hLF : IsLeftExact F := isLeftExact_of_categoricalEquivalences hF
  refine hypercompletion_eq_top_iff.2 fun f hf ↦ ?_
  let s : Edge _ _ := Edge.mk' (SSet.yonedaEquiv f)
  have hs_top : IsNConnective ⊤ (s.map F) :=
    isNConnective_top_iff'.2 fun m ↦
      hX.connectivityAmbient.isNConnective_map_of_isLeftExact hY.connectivityAmbient hLF
        (fun _ _ _ h ↦ hAdj.isEffectiveEpimorphism_map hLF h) m (isNConnective_top_iff'.1 hf m)
  have hFiso : IsIso (SSet.HomotopyCategory.homMk (s.map F)) := by
    have h1 : IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (s.map F).edge)))) :=
      hypercompletion_eq_top_iff.1 hYtop _ (by
        change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (s.map F).edge)))
        rw [Equiv.apply_symm_apply]
        exact (isNConnective_iff_of_areHomotopic (f := s.map F) (g := Edge.mk' (s.map F).edge)
          (AreHomotopic.refl _) ⊤).1 hs_top)
    exact isIso_homMk_of_edge_eq _ (s.map F) (Equiv.apply_symm_apply _ _) h1
  have : (mapHomotopyCategory F).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF).isEquivalence_mapHomotopyCategory
  have : IsIso ((mapHomotopyCategory F).map (SSet.HomotopyCategory.homMk s)) := by
    simpa [mapHomotopyCategory_map_homMk] using hFiso
  exact isIso_of_reflects_iso (SSet.HomotopyCategory.homMk s) (mapHomotopyCategory F)

/-- **HTT Proposition 6.5.2.14 (unconditional, given models `M` and `I`).** For any local model
structure `M` and injective model structure `I` on `Cᵒᵖ ⥤ SSet.{u}`, there is a categorical
equivalence `F : N(A°) ⟶ Shv(N(C))^∧` compatible with `θ = injectivePresheafComparison`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_unconditional
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
          SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
          bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫
            injectivePresheafComparison C I hIcof hIw ∧
        SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hconn J M I
    hMcof hMw hIcof hIw
    (fun s g hg ↦ mem_localEquivalenceEdges_iff_mem_infinityConnectiveEdges J I hIcof hIw s g hg)

/-- Helper: obtain an injective model structure `I` on `Cᵒᵖ ⥤ SSet.{u}` from
`exists_injectiveDiagramModelCategory`. -/
private theorem exists_injectiveModel_presheaves (C : Type u) [SmallCategory C] :
    ∃ I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}),
      (letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}) ∧
      (letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) := by
  let : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨I, _, _, _, _, hIcof, hIw, -, -, -, -⟩ :=
    exists_injectiveDiagramModelCategory Cᵒᵖ SSet.{u} SSet.modelCategoryQuillen.I
      SSet.modelCategoryQuillen.J hI SSet.modelCategoryQuillen.fibrations_eq.symm
  exact ⟨I, hIcof, hIw⟩

/-- The coherent nerve `N(A°)` of the bifibrant simplicial presheaves for the local model
structure `M` is a quasicategory. -/
theorem bifibrantNerve_localModel_quasicategory
    (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    (bifibrantNerve M).Quasicategory := by
  obtain ⟨I, hIcof, hIw⟩ := exists_injectiveModel_presheaves C
  have : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  have : (fullSubcategory (bifibrantNerve I)
      (fullNervePredicate (BifibrantFor M) (BifibrantFor I)) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let e := bifibrantNerveIso J M I hMcof hMw hIcof hIw
  exact quasicategory_of_iso e

/-- **HTT Proposition 6.5.2.14 (unconditional, for any local model structure `M`).**
Let `M` be a local model structure on `Cᵒᵖ ⥤ SSet.{u}`. Then `N(A°)` is categorically equivalent
to `Shv(N(C))^∧`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_of_site
    (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
          SSet.{u + 1}),
      SSet.categoricalEquivalences F := by
  obtain ⟨I, hIcof, hIw⟩ := exists_injectiveModel_presheaves C
  obtain ⟨F, -, hF⟩ := exists_categoricalEquivalence_hypercompletion_localModel_unconditional
    J M I hMcof hMw hIcof hIw
  exact ⟨F, hF⟩

/-- **HTT Proposition 6.5.2.14 (hypercomplete ∞-topos corollary, part 1).**
For any local model structure `M` on `Cᵒᵖ ⥤ SSet.{u}`, `N(A°)` is an ∞-topos. -/
theorem isInfinityTopos_bifibrantNerve_localModel
    (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    IsInfinityTopos.{u, u + 1} (bifibrantNerve M) := by
  have : (bifibrantNerve M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory J M hMcof hMw
  obtain ⟨F, hF⟩ := exists_categoricalEquivalence_hypercompletion_localModel_of_site J M hMcof hMw
  exact (isInfinityTopos_hypercompletion_sheavesOnSite C J).of_categoricalEquivalences_target hF

/-- **HTT Proposition 6.5.2.14 (hypercomplete ∞-topos corollary, part 2).**
For any local model structure `M` on `Cᵒᵖ ⥤ SSet.{u}`, `N(A°)` is hypercomplete. -/
theorem hypercompletion_bifibrantNerve_localModel_eq_top
    (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    hypercompletion (bifibrantNerve M) = ⊤ := by
  have : (bifibrantNerve M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory J M hMcof hMw
  obtain ⟨F, hF⟩ := exists_categoricalEquivalence_hypercompletion_localModel_of_site J M hMcof hMw
  exact hypercompletion_eq_top_of_categoricalEquivalences hF
    (isInfinityTopos_hypercompletion_sheavesOnSite C J)
    (hypercompletion_hypercompletion_sheavesOnSite_eq_top C J)

/-- **HTT Proposition 6.5.2.14 (complete printed statement).** For every small site `(C, J)`, the
category `Cᵒᵖ ⥤ SSet.{u}` carries the local model structure `M` of HTT Proposition 6.5.2.1, its
coherent nerve `N(A°)` of fibrant-cofibrant objects is categorically equivalent to the
hypercompletion `Shv(N(C))^∧`, and in particular `N(A°)` is a hypercomplete ∞-topos. -/
theorem exists_localModelStructure_hypercompletion (J : GrothendieckTopology C) :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    letI := diagramSimplicialEnrichment Cᵒᵖ
    ∃ M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}),
      (letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}) ∧
      (letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) ∧
      (letI := M; IsLeftProper (Cᵒᵖ ⥤ SSet.{u})) ∧
      (letI := M; IsCombinatorialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u})) ∧
      (letI := M; IsSimplicialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u})) ∧
      (∃ F : bifibrantNerve M ⟶
          (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
            SSet.{u + 1}),
        SSet.categoricalEquivalences F) ∧
      IsInfinityTopos.{u, u + 1} (bifibrantNerve M) ∧
      hypercompletion (bifibrantNerve M) = ⊤ := by
  obtain ⟨M, hMcof, hMw, hLP, hComb, hSimp⟩ := exists_localModelStructure J
  exact ⟨M, hMcof, hMw, hLP, hComb, hSimp,
    exists_categoricalEquivalence_hypercompletion_localModel_of_site J M hMcof hMw,
    isInfinityTopos_bifibrantNerve_localModel J M hMcof hMw,
    hypercompletion_bifibrantNerve_localModel_eq_top J M hMcof hMw⟩

end Unconditional

end HigherToposTheory.LocalModelStructure

end
