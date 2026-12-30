module

public import HigherToposTheory.Chapter5.ConnectedWallConverseAssembly
public import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
public import HigherToposTheory.Chapter5.KanClassifyingMap
public import HigherToposTheory.Chapter5.OriginalTargetClassifyingMap
public import HigherToposTheory.Chapter5.WallComponentGluing
public import HigherToposTheory.Chapter5.WallNormalizedObstruction

import HigherToposTheory.Chapter5.SimplicialCoverHomotopyLift
import HigherToposTheory.Chapter5.WallAttachmentSupport
import HigherToposTheory.Chapter5.WallCoverDiskKilling
import HigherToposTheory.Chapter5.WallTerminalBasisClosure

/-!
# Unconditional Wall finiteness converse for compact Kan complexes (HTT Remark 5.4.1.6)

This module assembles the final unconditional Wall finiteness converse for
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
(April 2017, printed pp. 422–423) on the original compact Kan complex `X : KanCat.{u}`:

1. **Inductive support bridge (`dominatedWallStepSupportProvider_of_le`):** discharges
   `DominatedWallStepSupportProvider β x₀ m N` for all `m + 2 ≤ N` directly from
   `RelativeDiskAttachment.retargetedAttachment_finiteFreeModel`.
2. **Connected fixed-classifier converse (`connectedWallConverse_of_fixedSingularClassifier`):**
   wires `WallCoverDiskKilling.dominatedWallStepAttachmentProvider_of_isCompactObject`,
   `dominatedWallStepSupportProvider_of_le`, and
   `ConnectedWallConverseAssembly.terminalClosure_of_boundedFreeCoverModel_of_obstructionZero`
   into `ConnectedWallConverseAssembly.connectedWallConverse_of_boundedStages_of_fixedClassifier`.
3. **Homotopy and classifier invariance (`normalizedCoverWallObstruction_eq_of_homotopy`,
   `exists_homotopy_toBG_of_iso_fundamentalGroupoid`,
   `exists_singularClassifier_homotopy_of_isEquivalence`):** upgrades the fixed singular-classifier
   statement to **any** universal-cover classifying map `α : X.obj ⟶ BG G` with
   `[(SSet.mapFundamentalGroupoid α).IsEquivalence]` (including `classifyingMap X.obj x₀`).
4. **Master connected and component-wise Wall finiteness characterizations:**
   - `connectedWallConverse` and `connectedWallConverse_iff`,
   - `connectedWallConverse_classifyingMap_iff` and `connectedWallConverse_finiteCW_iff`,
   - `wallFinitenessConverse_of_components`,
     `exists_finite_weakEquivalence_iff_component_wallObstruction_eq_zero`,
     `exists_finite_weakEquivalence_iff_component_classifyingMap_wallObstruction_eq_zero`, and
     `exists_finiteCW_homotopyEquiv_iff_component_wallObstruction_eq_zero`
     for arbitrary (possibly disconnected or empty) compact Kan complexes `X : KanCat.{u}`.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory.ConnectedWallConverseAssembly
open HigherToposTheory.RelativeDiskAttachment
open HigherToposTheory.WallCoverDiskKilling
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory Simplicial Topology

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Step-support bridge and fixed singular-classifier converse -/

/-- Unconditional discharge of `DominatedWallStepSupportProvider β x₀ m N` whenever `m + 2 ≤ N`,
directly from `RelativeDiskAttachment.retargetedAttachment_finiteFreeModel`. -/
theorem dominatedWallStepSupportProvider_of_le
    {G : Type u} [Group G] {X : SSet.{u}}
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (x₀ : X _⦋0⦌)
    {m N : ℕ} (h : m + 2 ≤ N) :
    DominatedWallStepSupportProvider β x₀ m N := by
  intro S hS J _ disks K _ e g hg
  obtain ⟨P, ⟨E⟩, hFin, hFree, hBound⟩ := hS
  obtain ⟨Q, hEQ, hQFin, hQFree, hQBound⟩ :=
    retargetedAttachment_finiteFreeModel disks S.model β e g hg E hFin hFree hBound
  exact ⟨Q, hEQ, hQFin, hQFree, fun k hk ↦ hQBound k ((max_eq_right h).symm ▸ hk)⟩

/-- **Unconditional connected Wall finiteness converse for a fixed singular classifier**:
for any compact connected Kan complex `X : KanCat.{u}`, basepoint `x₀ : X.obj _⦋0⦌`, and
singular classifying map `β : TopCat.toSSet.obj |X.obj| ⟶ BG G` inducing an equivalence of
fundamental groupoids, vanishing of the normalized covering Wall obstruction
`normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0` yields a
finite simplicial set `K` and a geometric weak equivalence `g : K ⟶ X.obj`. -/
theorem connectedWallConverse_of_fixedSingularClassifier
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌) (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence]
    (hWall : normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g :=
  connectedWallConverse_of_boundedStages_of_fixedClassifier X hCompact x₀ β hWall
    (fun m hm ↦ dominatedWallStepAttachmentProvider_of_isCompactObject X hCompact x₀ β m hm)
    (fun m n _ hmn ↦ dominatedWallStepSupportProvider_of_le β x₀ (by omega))
    (fun n hn P e hFin hProj hBound hW S hS ↦
      terminalClosure_of_boundedFreeCoverModel_of_obstructionZero X hCompact x₀ β n hn P e
        hFin hProj hBound hW S hS)

/-! ### Part 2: Homotopy invariance and arbitrary universal-cover classifiers -/

/-- The normalized cover Wall obstruction depends only on the simplicial homotopy class of the
classifying map `α : X.obj ⟶ BG G`. -/
theorem normalizedCoverWallObstruction_eq_of_homotopy
    {G : Type u} [Group G] (X : KanCat.{u})
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    {α₀ α₁ : X.obj ⟶ BG G} (H : SSet.Homotopy α₀ α₁) :
    normalizedCoverWallObstruction X hCompact α₀ =
      normalizedCoverWallObstruction X hCompact α₁ := by
  obtain ⟨P, N, ⟨e⟩, hFin, hProj, hBound⟩ :=
    exists_projective_normalizedCover_model_of_isCompactObject X hCompact α₀
  let := hFin
  let := hProj
  let eH := coverNormalizedChainComplexHomotopyIso H
  have hq : QuasiIso (e.hom ≫ eH.hom) := quasiIso_comp e.hom eH.hom
  calc
    normalizedCoverWallObstruction X hCompact α₀ = wallEulerChar P N :=
      (wallEulerChar_eq_normalizedCoverWallObstruction X hCompact α₀ N hBound
        e.hom e.quasiIso_hom).symm
    _ = normalizedCoverWallObstruction X hCompact α₁ :=
      wallEulerChar_eq_normalizedCoverWallObstruction X hCompact α₁ N hBound (e.hom ≫ eH.hom) hq

private def simplexVertexOf {X : SSet.{u}} {d : SimplexCategoryᵒᵖ} (σ : X.obj d)
    (i : Fin (d.unop.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ

private def simplexPairHom {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun k : Fin 2 ↦ if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hij
    · exact absurd hab (by decide)
    · exact le_rfl⟩

private def simplexPairEdge {X : SSet.{u}} {d : SimplexCategoryᵒᵖ} (σ : X.obj d)
    (i j : Fin (d.unop.len + 1)) (hij : i ≤ j) :
    X.Edge (simplexVertexOf σ i) (simplexVertexOf σ j) :=
  SSet.Edge.mk (X.map (simplexPairHom i j hij).op σ)
    (by
      change X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map (simplexPairHom i j hij).op σ) =
        X.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ
      rw [← Functor.map_comp_apply, ← op_comp]
      have h : SimplexCategory.δ (1 : Fin 2) ≫ simplexPairHom i j hij =
          SimplexCategory.const ⦋0⦌ d.unop i := by
        apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
      rw [h])
    (by
      change X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map (simplexPairHom i j hij).op σ) =
        X.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ
      rw [← Functor.map_comp_apply, ← op_comp]
      have h : SimplexCategory.δ (0 : Fin 2) ≫ simplexPairHom i j hij =
          SimplexCategory.const ⦋0⦌ d.unop j := by
        apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
      rw [h])

private lemma bgFunctor_map_simplexPairEdge {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) {d : SimplexCategoryᵒᵖ} (σ : X.obj d)
    (i j : Fin (d.unop.len + 1)) (hij : i ≤ j) :
    (SSet.mapFundamentalGroupoid α ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor).map
        (SSet.FundamentalGroupoid.homMk (simplexPairEdge σ i j hij)) =
      (α.app d σ).map (homOfLE hij) := by
  change (bgFundamentalGroupoidEquivSingleObj G).functor.map
      ((SSet.mapFundamentalGroupoid α).map
        (SSet.FundamentalGroupoid.homMk (simplexPairEdge σ i j hij))) = _
  rw [SSet.mapFundamentalGroupoid_map_homMk, bgFundamentalGroupoidEquivSingleObj_functor_map_homMk]
  let c : ComposableArrows (SingleObj G) 1 :=
    ((simplexPairEdge σ i j hij).map α).edge
  have hc : c = (BG G).map (simplexPairHom i j hij).op (α.app d σ) := by
    have hnat := congrArg (fun φ : X.obj d ⟶ (BG G) _⦋1⦌ ↦ φ σ)
      (α.naturality (simplexPairHom i j hij).op)
    exact hnat
  have hEdgeEq : ∀ {x y : (BG G) _⦋0⦌} (u : (BG G).Edge x y),
      u.edge = c → nerve.homEquiv u = c.map' 0 1 (Nat.zero_le _) le_rfl := by
    intro x y u hu
    have hx : x = nerveEquiv.symm (SingleObj.star G) := Subsingleton.elim _ _
    have hy : y = nerveEquiv.symm (SingleObj.star G) := Subsingleton.elim _ _
    subst hx; subst hy
    have hmk : u = nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G)
        (c.map' 0 1 (Nat.zero_le _) le_rfl) := by
      apply SSet.Edge.ext
      rw [hu]
      exact ComposableArrows.ext₁ (C := SingleObj G)
        (F := c) (G := (nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G)
          (c.map' 0 1 (Nat.zero_le _) le_rfl)).edge) rfl rfl (by simp)
    rw [hmk]
    exact nerve.homEquiv_edgeMk _
  rw [hEdgeEq ((simplexPairEdge σ i j hij).map α) rfl, hc]
  rfl

/-- Two simplicial maps `α₀, α₁ : X ⟶ BG G` whose induced functors
`X.FundamentalGroupoid ⥤ SingleObj G` are naturally isomorphic are simplicially homotopic. -/
theorem exists_homotopy_toBG_of_iso_fundamentalGroupoid
    {G : Type u} [Group G] {X : SSet.{u}} (α₀ α₁ : X ⟶ BG G)
    (τ : (SSet.mapFundamentalGroupoid α₀ ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor) ≅
      (SSet.mapFundamentalGroupoid α₁ ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor)) :
    Nonempty (SSet.Homotopy α₀ α₁) := by
  have hcomm : ∀ {d : SimplexCategoryᵒᵖ} (σ : X.obj d)
      (i j : Fin (d.unop.len + 1)) (hij : i ≤ j),
      (α₀.app d σ).map (homOfLE hij) ≫ τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf σ j)) =
        τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf σ i)) ≫
          (α₁.app d σ).map (homOfLE hij) := by
    intro d σ i j hij
    rw [← bgFunctor_map_simplexPairEdge α₀ σ i j hij,
      ← bgFunctor_map_simplexPairEdge α₁ σ i j hij]
    exact τ.hom.naturality (SSet.FundamentalGroupoid.homMk (simplexPairEdge σ i j hij))
  let hMap : X ⊗ Δ[1] ⟶ BG G :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨σ, t⟩ ↦
        { obj := fun _ ↦ SingleObj.star G
          map := fun {i j} hij ↦
            if stdSimplex.asOrderHom t i = 0 then
              if stdSimplex.asOrderHom t j = 0 then
                (α₀.app d σ).map hij
              else
                (α₀.app d σ).map hij ≫
                  τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf σ j))
            else
              (α₁.app d σ).map hij
          map_id := fun i ↦ by
            dsimp only
            split_ifs with hi
            · exact (α₀.app d σ).map_id i
            · exact (α₁.app d σ).map_id i
          map_comp := fun {i j k} hij hjk ↦ by
            dsimp only
            have hmono_ij : stdSimplex.asOrderHom t i ≤ stdSimplex.asOrderHom t j :=
              (stdSimplex.asOrderHom t).monotone (leOfHom hij)
            have hmono_jk : stdSimplex.asOrderHom t j ≤ stdSimplex.asOrderHom t k :=
              (stdSimplex.asOrderHom t).monotone (leOfHom hjk)
            by_cases hi : stdSimplex.asOrderHom t i = 0
            · by_cases hj : stdSimplex.asOrderHom t j = 0
              · by_cases hk : stdSimplex.asOrderHom t k = 0
                · simp only [hi, hj, hk, ↓reduceIte]
                  exact (α₀.app d σ).map_comp hij hjk
                · simp only [hi, hj, hk, ↓reduceIte]
                  rw [← Category.assoc, (α₀.app d σ).map_comp hij hjk]
              · have hk : stdSimplex.asOrderHom t k ≠ 0 := fun hk0 ↦
                  hj (le_antisymm (hk0 ▸ hmono_jk) (Fin.zero_le _))
                simp only [hi, hj, hk, ↓reduceIte]
                have hjk' : hjk = homOfLE (leOfHom hjk) := rfl
                rw [(α₀.app d σ).map_comp hij hjk, Category.assoc, hjk',
                  hcomm σ j k (leOfHom hjk), ← Category.assoc]
            · have hj : stdSimplex.asOrderHom t j ≠ 0 := fun hj0 ↦
                hi (le_antisymm (hj0 ▸ hmono_ij) (Fin.zero_le _))
              simp only [hi, hj, ↓reduceIte]
              exact (α₁.app d σ).map_comp hij hjk }
      naturality := fun d e θ ↦ by
        ext ⟨σ, t⟩
        apply Functor.hext
        · intro i; exact Subsingleton.elim _ _
        · intro i j hij
          refine heq_of_eq ?_
          have ht : ∀ a : Fin (e.unop.len + 1),
              stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ t) a =
                stdSimplex.asOrderHom t (θ.unop.toOrderHom a) := fun _ ↦ rfl
          have hv : ∀ a : Fin (e.unop.len + 1),
              simplexVertexOf (X.map θ σ) a = simplexVertexOf σ (θ.unop.toOrderHom a) := by
            intro a
            change X.map (SimplexCategory.const ⦋0⦌ e.unop a).op (X.map θ σ) =
              X.map (SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom a)).op σ
            rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
            have hθ : SimplexCategory.const ⦋0⦌ e.unop a ≫ θ.unop =
                SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom a) := by
              apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
            rw [hθ]; rfl
          have hα₀ : (α₀.app e (X.map θ σ)).map hij =
              (α₀.app d σ).map (homOfLE ((θ.unop.toOrderHom).monotone (leOfHom hij))) := by
            have hnat := congrArg (fun φ : X.obj d ⟶ (BG G).obj e ↦ (φ σ).map hij) (α₀.naturality θ)
            exact hnat
          have hα₁ : (α₁.app e (X.map θ σ)).map hij =
              (α₁.app d σ).map (homOfLE ((θ.unop.toOrderHom).monotone (leOfHom hij))) := by
            have hnat := congrArg (fun φ : X.obj d ⟶ (BG G).obj e ↦ (φ σ).map hij) (α₁.naturality θ)
            exact hnat
          change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ t) i = 0 then
              if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ t) j = 0 then
                (α₀.app e (X.map θ σ)).map hij
              else
                (α₀.app e (X.map θ σ)).map hij ≫
                  τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf (X.map θ σ) j))
            else
              (α₁.app e (X.map θ σ)).map hij) =
            (if stdSimplex.asOrderHom t (θ.unop.toOrderHom i) = 0 then
              if stdSimplex.asOrderHom t (θ.unop.toOrderHom j) = 0 then
                (α₀.app d σ).map (homOfLE ((θ.unop.toOrderHom).monotone (leOfHom hij)))
              else
                (α₀.app d σ).map (homOfLE ((θ.unop.toOrderHom).monotone (leOfHom hij))) ≫
                  τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf σ (θ.unop.toOrderHom j)))
            else
              (α₁.app d σ).map (homOfLE ((θ.unop.toOrderHom).monotone (leOfHom hij))))
          rw [ht i, ht j, hv j, hα₀, hα₁] }
  refine ⟨{
    h := hMap
    h₀ := by
      ext d σ
      apply Functor.hext
      · intro i; exact Subsingleton.elim _ _
      · intro i j hij
        refine heq_of_eq ?_
        have hc0 : ∀ a : Fin (d.unop.len + 1),
            stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm (SimplexCategory.const d.unop ⦋1⦌ 0)) a = 0 :=
          fun _ ↦ rfl
        change (if stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const d.unop ⦋1⦌ 0)) i = 0 then
            if stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const d.unop ⦋1⦌ 0)) j = 0 then
              (α₀.app d σ).map hij
            else
              (α₀.app d σ).map hij ≫
                τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf σ j))
          else (α₁.app d σ).map hij) = (α₀.app d σ).map hij
        rw [hc0 i, hc0 j]; simp
    h₁ := by
      ext d σ
      apply Functor.hext
      · intro i; exact Subsingleton.elim _ _
      · intro i j hij
        refine heq_of_eq ?_
        have hc1 : ∀ a : Fin (d.unop.len + 1),
            stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) a = 1 :=
          fun _ ↦ rfl
        change (if stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const d.unop ⦋1⦌ 1)) i = 0 then
            if stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const d.unop ⦋1⦌ 1)) j = 0 then
              (α₀.app d σ).map hij
            else
              (α₀.app d σ).map hij ≫
                τ.hom.app (SSet.FundamentalGroupoid.mk (simplexVertexOf σ j))
          else (α₁.app d σ).map hij) = (α₁.app d σ).map hij
        rw [hc1 i]; simp
    rel := by ext d ⟨x, _⟩; exact x.2.elim }⟩

/-- Every universal-cover classifying map `α : X ⟶ BG G` on a Kan complex `X` (with
`[(SSet.mapFundamentalGroupoid α).IsEquivalence]`) is simplicially homotopic to
`sSetTopAdj.unit.app X ≫ β` for a singular classifying map `β : TopCat.toSSet.obj |X| ⟶ BG G`
inducing an equivalence on fundamental groupoids. -/
theorem exists_singularClassifier_homotopy_of_isEquivalence
    {G : Type u} [Group G] (X : SSet.{u}) [X.KanComplex]
    (α : X ⟶ BG G) [(SSet.mapFundamentalGroupoid α).IsEquivalence] :
    ∃ (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G),
      (SSet.mapFundamentalGroupoid β).IsEquivalence ∧
      Nonempty (SSet.Homotopy α (sSetTopAdj.unit.app X ≫ β)) := by
  let : (TopCat.toSSet.obj (toTop.obj X)).KanComplex := singularSet_kanComplex (toTop.obj X)
  let : ((toTop ⋙ TopCat.toSSet).obj X).KanComplex := singularSet_kanComplex (toTop.obj X)
  let : (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_singularRealizationUnit X
  let eη := (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).asEquivalence
  let Fα := SSet.mapFundamentalGroupoid α ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor
  let Fβ := eη.inverse ⋙ Fα
  let β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G := mapToBGOfFundamentalGroupoidFunctor Fβ
  have hβF : SSet.mapFundamentalGroupoid β ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor = Fβ :=
    mapFundamentalGroupoid_mapToBGOfFundamentalGroupoidFunctor Fβ
  have hFβEq : Fβ.IsEquivalence := inferInstance
  have hβEq : (SSet.mapFundamentalGroupoid β).IsEquivalence := by
    let eBG := bgFundamentalGroupoidEquivSingleObj G
    have hIso : SSet.mapFundamentalGroupoid β ≅ Fβ ⋙ eBG.inverse :=
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft (SSet.mapFundamentalGroupoid β) eBG.unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso hβF) eBG.inverse
    exact Functor.isEquivalence_of_iso hIso.symm
  have hcomp :
      SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X ≫ β) ⋙
          (bgFundamentalGroupoidEquivSingleObj G).functor =
        eη.functor ⋙ eη.inverse ⋙ Fα := by
    rw [mapFundamentalGroupoid_comp_eq, Functor.assoc, hβF]
    rfl
  let τ : Fα ≅ SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X ≫ β) ⋙
      (bgFundamentalGroupoidEquivSingleObj G).functor :=
    (Functor.leftUnitor Fα).symm ≪≫
      Functor.isoWhiskerRight eη.unitIso Fα ≪≫
      (Functor.associator _ _ _) ≪≫
      eqToIso hcomp.symm
  exact ⟨β, hβEq, exists_homotopy_toBG_of_iso_fundamentalGroupoid α (sSetTopAdj.unit.app X ≫ β) τ⟩

/-! ### Part 3: Unconditional connected Wall finiteness converse (HTT Remark 5.4.1.6) -/

/-- **Unconditional connected Wall finiteness converse (HTT Remark 5.4.1.6)**:
a compact connected Kan complex `X : KanCat.{u}` whose normalized covering Wall finiteness
obstruction vanishes for any universal-cover classifying map `α : X.obj ⟶ BG G` receives a
geometric weak equivalence from a finite simplicial set `K`. -/
theorem connectedWallConverse
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) [(SSet.mapFundamentalGroupoid α).IsEquivalence]
    (hWall : normalizedCoverWallObstruction X hCompact α = 0) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  obtain ⟨x₀⟩ := ((SSet.isConnected_iff X.obj).1 inferInstance).2
  obtain ⟨β, hβEq, ⟨H⟩⟩ := exists_singularClassifier_homotopy_of_isEquivalence X.obj α
  let := hβEq
  have hWallβ : normalizedCoverWallObstruction X hCompact (sSetTopAdj.unit.app X.obj ≫ β) = 0 :=
    (normalizedCoverWallObstruction_eq_of_homotopy X hCompact H).symm.trans hWall
  exact connectedWallConverse_of_fixedSingularClassifier X hCompact x₀ β hWallβ

/-- **Exact Wall finiteness criterion for compact connected Kan complexes (HTT Remark 5.4.1.6)**:
a compact connected Kan complex `X : KanCat.{u}` receives a geometric weak equivalence from a
finite simplicial set if and only if its normalized universal-cover Wall obstruction vanishes. -/
theorem connectedWallConverse_iff
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) [(SSet.mapFundamentalGroupoid α).IsEquivalence] :
    (∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g) ↔
      normalizedCoverWallObstruction X hCompact α = 0 :=
  ⟨fun ⟨_, hK, g, hg⟩ ↦ by
      let := hK
      exact normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence X hCompact α g hg,
    connectedWallConverse X hCompact α⟩

/-- **Canonical connected Wall finiteness criterion** using `classifyingMap X.obj x₀` at any
vertex `x₀ : X.obj _⦋0⦌`. -/
theorem connectedWallConverse_classifyingMap_iff
    (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌) :
    let : X.obj.KanComplex := X.property
    (∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g) ↔
      normalizedCoverWallObstruction X hCompact (classifyingMap X.obj x₀) = 0 := by
  let : X.obj.KanComplex := X.property
  exact connectedWallConverse_iff X hCompact (classifyingMap X.obj x₀)

/-- **Finite CW homotopy-type criterion for compact connected Kan complexes (HTT Remark 5.4.1.6)**:
`|X.obj|` is homotopy equivalent to a finite CW complex if and only if the normalized
universal-cover Wall obstruction of `X` vanishes. -/
theorem connectedWallConverse_finiteCW_iff
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) [(SSet.mapFundamentalGroupoid α).IsEquivalence] :
    (∃ T : TopCat.{u}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T (toTop.obj X.obj))) ↔
      normalizedCoverWallObstruction X hCompact α = 0 := by
  let : X.obj.KanComplex := X.property
  exact (exists_finite_originalKan_model_iff_finiteCW X.obj).symm.trans
    (connectedWallConverse_iff X hCompact α)

/-! ### Part 4: Component-wise Wall finiteness criterion for arbitrary compact Kan complexes -/

/-- Restricting a continuous map from a connected space into a coproduct of topological spaces
to the summand containing one image point yields a continuous lift into that summand. -/
private theorem exists_continuous_factor_component
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {X : SSet.{u}}
    (φ : C(T, toTop.obj X)) (c : π₀ X) (t₀ : T)
    (ht₀ : ∃ y₀ : toTop.obj (componentSubcomplex (· = c) : SSet.{u}),
      toTop.map (componentSubcomplex (· = c)).ι y₀ = φ t₀) :
    ∃ ψ : C(T, toTop.obj (componentSubcomplex (· = c) : SSet.{u})),
      ∀ t, toTop.map (componentSubcomplex (· = c)).ι (ψ t) = φ t := by
  classical
  let e := TopCat.homeoOfIso (realizationComponentCoproductIso X)
  let σ : TopCat.{u} := ∐ fun d : π₀ X ↦ toTop.obj (componentSubcomplex (· = d) : SSet.{u})
  let hIso : (TopCat.of (Σ d : π₀ X, toTop.obj (componentSubcomplex (· = d) : SSet.{u}))) ≅ σ :=
    IsColimit.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit _) (colimit.isColimit _)
  let eSum : (Σ d : π₀ X, toTop.obj (componentSubcomplex (· = d) : SSet.{u})) ≃ₜ toTop.obj X :=
    (TopCat.homeoOfIso hIso).trans e
  have hSum_apply : ∀ (d : π₀ X) (y : toTop.obj (componentSubcomplex (· = d) : SSet.{u})),
      eSum ⟨d, y⟩ = toTop.map (componentSubcomplex (· = d)).ι y := by
    intro d y
    have hcomp : TopCat.ofHom ⟨Sigma.mk d, continuous_sigmaMk⟩ ≫ hIso.hom ≫
        (realizationComponentCoproductIso X).hom =
        toTop.map (componentSubcomplex (· = d)).ι := by
      have h1 : TopCat.ofHom ⟨Sigma.mk d, continuous_sigmaMk⟩ ≫ hIso.hom =
          Limits.Sigma.ι (fun d : π₀ X ↦ toTop.obj (componentSubcomplex (· = d) : SSet.{u})) d :=
        IsColimit.comp_coconePointUniqueUpToIso_hom (TopCat.sigmaCofanIsColimit _)
          (colimit.isColimit _) ⟨d⟩
      rw [← Category.assoc, h1, sigma_ι_realizationComponentCoproductIso_hom]
    exact ConcreteCategory.congr_hom hcomp y
  let Y : π₀ X → Type u := fun d ↦ toTop.obj (componentSubcomplex (· = d) : SSet.{u})
  let g : T → Σ d : π₀ X, Y d := eSum.symm ∘ φ
  have hg_cont : Continuous g := eSum.symm.continuous.comp φ.continuous
  let : TopologicalSpace (π₀ X) := ⊥
  have : DiscreteTopology (π₀ X) := ⟨rfl⟩
  have hfst_cont : Continuous (fun t ↦ (g t).1) := by
    have h1 : Continuous (Sigma.fst : (Σ d : π₀ X, Y d) → π₀ X) := by
      rw [continuous_def]
      intro s _
      rw [isOpen_sigma_iff]
      intro d
      by_cases hd : d ∈ s <;> simp [Set.preimage, hd]
    exact h1.comp hg_cont
  have ht₀_eq : (g t₀).1 = c := by
    obtain ⟨y₀, hy₀⟩ := ht₀
    have h1 : g t₀ = ⟨c, y₀⟩ := by
      apply eSum.injective
      change eSum (eSum.symm (φ t₀)) = eSum ⟨c, y₀⟩
      rw [eSum.apply_symm_apply, hSum_apply, hy₀]
    exact congrArg Sigma.fst h1
  have hconst : ∀ t : T, (g t).1 = c := fun t ↦
    (hfst_cont.isConst_of_preconnectedSpace t t₀).trans ht₀_eq
  let ψFun : T → Y c := fun t ↦ cast (congrArg Y (hconst t)) (g t).2
  have hψ_comp : ∀ t : T, eSum ⟨c, ψFun t⟩ = φ t := by
    intro t
    have hpair : (⟨c, ψFun t⟩ : Σ d : π₀ X, Y d) = g t := by
      rcases hgt : g t with ⟨d, y⟩
      have hd : d = c := (congrArg Sigma.fst hgt).symm.trans (hconst t)
      subst hd
      refine Sigma.ext rfl (heq_of_eq ?_)
      change cast _ (g t).2 = y
      have hcast : ∀ (p : Σ d : π₀ X, Y d) (hp : p.1 = d) (hq : p = ⟨d, y⟩),
          cast (congrArg Y hp) p.2 = y := by
        rintro _ _ rfl
        rfl
      exact hcast (g t) (hconst t) hgt
    rw [hpair]
    exact eSum.apply_symm_apply (φ t)
  have hψ_cont : Continuous ψFun := by
    have hEmb : Topology.IsInducing (Sigma.mk c : Y c → Σ d : π₀ X, Y d) :=
      (Topology.IsOpenEmbedding.sigmaMk (σ := Y) (i := c)).isInducing
    rw [hEmb.continuous_iff]
    have heq : (Sigma.mk c ∘ ψFun) = g := by
      funext t
      exact eSum.injective ((hψ_comp t).trans (eSum.apply_symm_apply (φ t)).symm)
    rw [heq]
    exact hg_cont
  exact ⟨⟨ψFun, hψ_cont⟩, fun t ↦ (hSum_apply c (ψFun t)).symm.trans (hψ_comp t)⟩

/-- A geometric weak equivalence `g : K ⟶ X` restricts on each connected component `c : π₀ X`
to a geometric weak equivalence from the corresponding connected component subcomplex of `K`. -/
private theorem exists_component_weakEquivalence_of_weakEquivalence
    {K X : SSet.{u}} (g : K ⟶ X) (hg : simplicialGeometricWeakEquivalences g) (c : π₀ X) :
    ∃ cK : π₀ K, ∃ g_c : (componentSubcomplex (· = cK) : SSet.{u}) ⟶
      (componentSubcomplex (· = c) : SSet.{u}),
      simplicialGeometricWeakEquivalences g_c := by
  have hbij : Function.Bijective (SSet.mapπ₀ g) :=
    (CategoryTheory.isIso_iff_bijective (SSet.π₀Functor.map g)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components g hg)
  obtain ⟨cK, hcK⟩ := hbij.surjective c
  let g_c : (componentSubcomplex (· = cK) : SSet.{u}) ⟶
      (componentSubcomplex (· = c) : SSet.{u}) :=
    Subcomplex.lift ((componentSubcomplex (· = cK)).ι ≫ g) (by
      intro d x hx
      obtain ⟨⟨σ, hσ⟩, rfl⟩ := hx
      have hσ' : π₀.mk (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ) = cK :=
        (mem_componentSubcomplex_iff (· = cK) σ (SimplexCategory.const ⦋0⦌ d.unop 0)).1 hσ
      refine (mem_componentSubcomplex_iff (· = c) (g.app d σ)
        (SimplexCategory.const ⦋0⦌ d.unop 0)).2 ?_
      have hnat : X.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (g.app d σ) =
          g.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ) :=
        (congrArg (fun φ : K.obj d ⟶ X _⦋0⦌ ↦ φ σ)
          (g.naturality (SimplexCategory.const ⦋0⦌ d.unop 0).op)).symm
      rw [hnat]
      change SSet.mapπ₀ g (π₀.mk (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ)) = c
      rw [hσ', hcK])
  have hgc_ι : g_c ≫ (componentSubcomplex (· = c)).ι = (componentSubcomplex (· = cK)).ι ≫ g :=
    Subcomplex.lift_ι _ _
  have hgc_top : toTop.map g_c ≫ toTop.map (componentSubcomplex (· = c)).ι =
      toTop.map (componentSubcomplex (· = cK)).ι ≫ toTop.map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, hgc_ι]
  let e := realizedWhitehead (toTop.map g) hg
  have heTo : e.toFun = (toTop.map g).hom := realizedWhitehead_toFun (toTop.map g) hg
  have : PathConnectedSpace (toTop.obj (componentSubcomplex (· = cK) : SSet.{u})) :=
    pathConnectedSpace_toTop_componentSubcomplex K cK
  have : PathConnectedSpace (toTop.obj (componentSubcomplex (· = c) : SSet.{u})) :=
    pathConnectedSpace_toTop_componentSubcomplex X c
  obtain ⟨k₀⟩ : Nonempty (toTop.obj (componentSubcomplex (· = cK) : SSet.{u})) := inferInstance
  let x₀ := toTop.map g_c k₀
  have hx₀ : toTop.map (componentSubcomplex (· = c)).ι x₀ =
      e.toFun (toTop.map (componentSubcomplex (· = cK)).ι k₀) := by
    rw [heTo]
    exact ConcreteCategory.congr_hom hgc_top k₀
  have hInvPt : ∃ y₀ : toTop.obj (componentSubcomplex (· = cK) : SSet.{u}),
      toTop.map (componentSubcomplex (· = cK)).ι y₀ =
        (e.invFun.comp (toTop.map (componentSubcomplex (· = c)).ι).hom) x₀ := by
    obtain ⟨Hleft⟩ := e.left_inv
    let γ : C(unitInterval, toTop.obj K) :=
      ⟨fun s ↦ Hleft (s, toTop.map (componentSubcomplex (· = cK)).ι k₀),
        Hleft.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hγ1 : toTop.map (componentSubcomplex (· = cK)).ι k₀ = γ (1 : unitInterval) :=
      (Hleft.apply_one _).symm
    obtain ⟨γ', hγ'⟩ := exists_continuous_factor_component γ cK (1 : unitInterval) ⟨k₀, hγ1⟩
    refine ⟨γ' (0 : unitInterval), (hγ' (0 : unitInterval)).trans ?_⟩
    change Hleft (0, toTop.map (componentSubcomplex (· = cK)).ι k₀) =
      e.invFun (toTop.map (componentSubcomplex (· = c)).ι x₀)
    rw [Hleft.apply_zero, hx₀]
    rfl
  obtain ⟨inv_c, hinv_c⟩ := exists_continuous_factor_component
    (e.invFun.comp (toTop.map (componentSubcomplex (· = c)).ι).hom) cK x₀ hInvPt
  have hMonoK : Function.Injective (toTop.map (componentSubcomplex (· = cK)).ι) :=
    (isClosedEmbedding_realization (componentSubcomplex (· = cK)).ι).injective
  have hMonoX : Function.Injective (toTop.map (componentSubcomplex (· = c)).ι) :=
    (isClosedEmbedding_realization (componentSubcomplex (· = c)).ι).injective
  obtain ⟨Hleft⟩ := e.left_inv
  let HleftTop : C(unitInterval × toTop.obj (componentSubcomplex (· = cK) : SSet.{u}), toTop.obj K) :=
    ⟨fun p ↦ Hleft (p.1, toTop.map (componentSubcomplex (· = cK)).ι p.2),
      Hleft.continuous.comp (continuous_fst.prodMk
        ((toTop.map (componentSubcomplex (· = cK)).ι).hom.continuous.comp continuous_snd))⟩
  obtain ⟨Hleft_c, hHleft_c⟩ := exists_continuous_factor_component HleftTop cK (1, k₀)
    ⟨k₀, (Hleft.apply_one _).symm⟩
  have hL : (inv_c.comp (toTop.map g_c).hom).Homotopic (ContinuousMap.id _) := by
    refine ⟨{
      toFun := Hleft_c
      continuous_toFun := Hleft_c.continuous
      map_zero_left := fun k ↦ hMonoK ?_
      map_one_left := fun k ↦ hMonoK ?_ }⟩
    · refine (hHleft_c (0, k)).trans ?_
      change Hleft (0, toTop.map (componentSubcomplex (· = cK)).ι k) =
        toTop.map (componentSubcomplex (· = cK)).ι (inv_c (toTop.map g_c k))
      rw [Hleft.apply_zero]
      have h2 := hinv_c (toTop.map g_c k)
      have h3 := ConcreteCategory.congr_hom hgc_top k
      change e.invFun (e.toFun (toTop.map (componentSubcomplex (· = cK)).ι k)) = _
      rw [heTo]
      exact (congrArg e.invFun h3.symm).trans h2.symm
    · exact (hHleft_c (1, k)).trans (Hleft.apply_one _)
  obtain ⟨Hright⟩ := e.right_inv
  let HrightTop : C(unitInterval × toTop.obj (componentSubcomplex (· = c) : SSet.{u}), toTop.obj X) :=
    ⟨fun p ↦ Hright (p.1, toTop.map (componentSubcomplex (· = c)).ι p.2),
      Hright.continuous.comp (continuous_fst.prodMk
        ((toTop.map (componentSubcomplex (· = c)).ι).hom.continuous.comp continuous_snd))⟩
  obtain ⟨Hright_c, hHright_c⟩ := exists_continuous_factor_component HrightTop c (1, x₀)
    ⟨x₀, (Hright.apply_one _).symm⟩
  have hR : ((toTop.map g_c).hom.comp inv_c).Homotopic (ContinuousMap.id _) := by
    refine ⟨{
      toFun := Hright_c
      continuous_toFun := Hright_c.continuous
      map_zero_left := fun x ↦ hMonoX ?_
      map_one_left := fun x ↦ hMonoX ?_ }⟩
    · refine (hHright_c (0, x)).trans ?_
      change Hright (0, toTop.map (componentSubcomplex (· = c)).ι x) =
        toTop.map (componentSubcomplex (· = c)).ι (toTop.map g_c (inv_c x))
      rw [Hright.apply_zero]
      have h2 := hinv_c x
      have h3 := ConcreteCategory.congr_hom hgc_top (inv_c x)
      change e.toFun (e.invFun (toTop.map (componentSubcomplex (· = c)).ι x)) = _
      rw [heTo]
      exact (congrArg (toTop.map g) h2.symm).trans h3.symm
    · exact (hHright_c (1, x)).trans (Hright.apply_one _)
  exact ⟨cK, g_c, isWeakHomotopyEquivalence_of_homotopyInverse (toTop.map g_c).hom inv_c hL.some hR.some⟩

/-- **Unconditional general Wall finiteness converse (HTT Remark 5.4.1.6)**:
an arbitrary (possibly disconnected or empty) compact Kan complex `X : KanCat.{u}` receives a
geometric weak equivalence from a finite simplicial set `K` whenever each connected component
`kanComponent X c` has vanishing normalized universal-cover Wall obstruction. -/
theorem wallFinitenessConverse_of_components
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (hComp : ∀ c : π₀ X.obj,
      let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
      ∃ (G : Type u) (_ : Group G) (α : (kanComponent X c).obj ⟶ BG G),
        (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
        normalizedCoverWallObstruction (kanComponent X c)
          (isCompactObject_spaces_ofKan_component X hCompact c) α = 0) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  refine exists_finite_originalKan_model_of_component_models X hCompact fun c ↦ ?_
  let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
  obtain ⟨G, _, α, hαEq, hWall⟩ := hComp c
  let := hαEq
  exact connectedWallConverse (kanComponent X c)
    (isCompactObject_spaces_ofKan_component X hCompact c) α hWall

/-- **Exact component-wise Wall finiteness criterion for arbitrary compact Kan complexes
(HTT Remark 5.4.1.6)**: a compact Kan complex `X : KanCat.{u}` (possibly disconnected or empty)
receives a geometric weak equivalence from a finite simplicial set if and only if each connected
component has vanishing normalized universal-cover Wall obstruction. -/
theorem exists_finite_weakEquivalence_iff_component_wallObstruction_eq_zero
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X)) :
    (∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g) ↔
      ∀ c : π₀ X.obj,
        let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
        ∃ (G : Type u) (_ : Group G) (α : (kanComponent X c).obj ⟶ BG G),
          (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
          normalizedCoverWallObstruction (kanComponent X c)
            (isCompactObject_spaces_ofKan_component X hCompact c) α = 0 := by
  constructor
  · rintro ⟨K, hK, g, hg⟩ c
    let : K.Finite := hK
    let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
    let : (kanComponent X c).obj.KanComplex := (kanComponent X c).property
    obtain ⟨x₀⟩ := ((SSet.isConnected_iff (kanComponent X c).obj).1 inferInstance).2
    obtain ⟨cK, g_c, hg_c⟩ := exists_component_weakEquivalence_of_weakEquivalence g hg c
    refine ⟨SimplicialHomotopyGroup (kanComponent X c).obj 1 x₀, inferInstance,
      classifyingMap (kanComponent X c).obj x₀, inferInstance, ?_⟩
    exact normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence
      (kanComponent X c) (isCompactObject_spaces_ofKan_component X hCompact c)
      (classifyingMap (kanComponent X c).obj x₀) g_c hg_c
  · exact wallFinitenessConverse_of_components X hCompact

/-- **Canonical component-wise Wall finiteness criterion**: a compact Kan complex `X : KanCat.{u}`
receives a geometric weak equivalence from a finite simplicial set if and only if for every
connected component `c : π₀ X.obj` and every vertex `x₀` in `kanComponent X c`, the canonical
Wall obstruction for `classifyingMap (kanComponent X c).obj x₀` vanishes. -/
theorem exists_finite_weakEquivalence_iff_component_classifyingMap_wallObstruction_eq_zero
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X)) :
    (∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g) ↔
      ∀ (c : π₀ X.obj) (x₀ : (kanComponent X c).obj _⦋0⦌),
        let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
        let : (kanComponent X c).obj.KanComplex := (kanComponent X c).property
        normalizedCoverWallObstruction (kanComponent X c)
          (isCompactObject_spaces_ofKan_component X hCompact c)
          (classifyingMap (kanComponent X c).obj x₀) = 0 := by
  constructor
  · rintro ⟨K, hK, g, hg⟩ c x₀
    let : K.Finite := hK
    let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
    let : (kanComponent X c).obj.KanComplex := (kanComponent X c).property
    obtain ⟨cK, g_c, hg_c⟩ := exists_component_weakEquivalence_of_weakEquivalence g hg c
    exact normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence
      (kanComponent X c) (isCompactObject_spaces_ofKan_component X hCompact c)
      (classifyingMap (kanComponent X c).obj x₀) g_c hg_c
  · intro h
    refine wallFinitenessConverse_of_components X hCompact fun c ↦ ?_
    let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
    let : (kanComponent X c).obj.KanComplex := (kanComponent X c).property
    obtain ⟨x₀⟩ := ((SSet.isConnected_iff (kanComponent X c).obj).1 inferInstance).2
    exact ⟨SimplicialHomotopyGroup (kanComponent X c).obj 1 x₀, inferInstance,
      classifyingMap (kanComponent X c).obj x₀, inferInstance, h c x₀⟩

/-- **Finite CW homotopy-type criterion for arbitrary compact Kan complexes (HTT Remark 5.4.1.6)**:
the geometric realization `|X.obj|` of a compact Kan complex `X : KanCat.{u}` has the homotopy
type of a finite CW complex if and only if each connected component has vanishing normalized
universal-cover Wall obstruction. -/
theorem exists_finiteCW_homotopyEquiv_iff_component_wallObstruction_eq_zero
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X)) :
    (∃ T : TopCat.{u}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T (toTop.obj X.obj))) ↔
      ∀ c : π₀ X.obj,
        let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
        ∃ (G : Type u) (_ : Group G) (α : (kanComponent X c).obj ⟶ BG G),
          (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
          normalizedCoverWallObstruction (kanComponent X c)
            (isCompactObject_spaces_ofKan_component X hCompact c) α = 0 := by
  let : X.obj.KanComplex := X.property
  exact (exists_finite_originalKan_model_iff_finiteCW X.obj).symm.trans
    (exists_finite_weakEquivalence_iff_component_wallObstruction_eq_zero X hCompact)

end

end HigherToposTheory
