module

public import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.ColimitTransformations
public import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter5.FactorizationSystems
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.Logic.Small.Set
import Mathlib.SetTheory.Cardinal.Regular
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# Pullback-stable strong saturation

The original edge classes and the compact-generator base-change argument from
[HTT Proposition 6.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=589),
April 2017, printed pp. 571–575.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w z

namespace HigherToposTheory.PullbackStableSaturation

open LocalEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false


/-- The actual edge at a vertex of a diagram in the arrow quasicategory. -/
abbrev arrowAt {C K : SSet.{u}} (q : K ⟶ ((ihom (Δ[1] : SSet.{u})).obj C)) (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  edgeOfArrowVertex (q.app (op ⦋0⦌) x)

/-- The endpoint of an original edge, with `0` denoting the source. -/
abbrev endpoint {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) : C _⦋0⦌ :=
  f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

theorem arrowAt_endpoint {C K : SSet.{u}} (q : K ⟶ ((ihom (Δ[1] : SSet.{u})).obj C)) (x : K _⦋0⦌)
    (i : Fin 2) :
    endpoint (arrowAt q x) i = (q ≫ arrowEndpoint C i).app (op ⦋0⦌) x := by
  change endpoint (edgeOfArrowVertex (q.app (op ⦋0⦌) x)) i =
    (arrowEndpoint C i).app (op ⦋0⦌) (q.app (op ⦋0⦌) x)
  generalize q.app (op ⦋0⦌) x = y
  obtain ⟨f, rfl⟩ : ∃ f, arrowVertex f = y :=
    ⟨edgeOfArrowVertex y, arrowVertex_edgeOfArrowVertex y⟩
  rw [edgeOfArrowVertex_arrowVertex, arrowVertex, ← yonedaEquiv_comp, curry_arrowEndpoint]
  rw [← Category.assoc, leftCylinderEndpoint]
  simp only [CartesianMonoidalCategory.lift_fst]
  rfl

private theorem arrowAt_comp_vertex {C K : SSet.{u}} (q : K ⟶ ((ihom (Δ[1] : SSet.{u})).obj C))
    (v : (Δ[0] : SSet.{u}) ⟶ K) :
    arrowAt q (SSet.yonedaEquiv v) = edgeOfArrowVertex (SSet.yonedaEquiv (v ≫ q)) := by
  rw [yonedaEquiv_comp]

private theorem yonedaEquiv_endpointFace (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ.{u} i) = stdSimplex.obj₀Equiv.symm i.rev := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

private theorem arrowAt_eq_arrowVertexEquiv {C K : SSet.{u}} (q : K ⟶ ((ihom (Δ[1] : SSet.{u})).obj C))
    (x : K _⦋0⦌) : arrowAt q x = arrowVertexEquiv C (q.app (op ⦋0⦌) x) := by
  change edgeOfArrowVertex _ = _
  rfl

/-- The least strongly saturated class containing the given original edges. -/
@[expose] def strongClosure {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | ∀ T : Set ((Δ[1] : SSet.{u}) ⟶ C), IsStronglySaturated.{u,w} T → S ⊆ T → f ∈ T}

/-- The least pullback-stable strongly saturated class containing the original edges. -/
@[expose] def pullbackStableClosure {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | ∀ T : Set ((Δ[1] : SSet.{u}) ⟶ C), IsStronglySaturated.{u,w} T →
    IsPullbackStableArrowClass T → S ⊆ T → f ∈ T}

theorem subset_strongClosure {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    S ⊆ strongClosure.{u,w} S :=
  fun _ hf _ _ hST ↦ hST hf

theorem subset_pullbackStableClosure {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    S ⊆ pullbackStableClosure.{u,w} S :=
  fun _ hf _ _ _ hST ↦ hST hf

theorem isStronglySaturated_strongClosure {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturated.{u,w} (strongClosure.{u,w} S) where
  pushout hq hf T hT hST := hT.pushout hq (hf T hT hST)
  colimit hK hq hf T hT hST := hT.colimit hK hq (fun x ↦ hf x T hT hST)
  twoOfThree s :=
    ⟨fun hf hg T hT hST ↦ (hT.twoOfThree s).1 (hf T hT hST) (hg T hT hST),
     fun hf hg T hT hST ↦ (hT.twoOfThree s).2.1 (hf T hT hST) (hg T hT hST),
     fun hf hg T hT hST ↦ (hT.twoOfThree s).2.2 (hf T hT hST) (hg T hT hST)⟩

theorem isStronglySaturated_pullbackStableClosure {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturated.{u,w} (pullbackStableClosure.{u,w} S) where
  pushout hq hf T hT hPb hST := hT.pushout hq (hf T hT hPb hST)
  colimit hK hq hf T hT hPb hST := hT.colimit hK hq (fun x ↦ hf x T hT hPb hST)
  twoOfThree s :=
    ⟨fun hf hg T hT hPb hST ↦ (hT.twoOfThree s).1 (hf T hT hPb hST) (hg T hT hPb hST),
     fun hf hg T hT hPb hST ↦ (hT.twoOfThree s).2.1 (hf T hT hPb hST) (hg T hT hPb hST),
     fun hf hg T hT hPb hST ↦ (hT.twoOfThree s).2.2 (hf T hT hPb hST) (hg T hT hPb hST)⟩

theorem isPullbackStableArrowClass_pullbackStableClosure {C : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : IsPullbackStableArrowClass (pullbackStableClosure.{u,w} S) :=
  fun q hq hf T hT hPb hST ↦ hPb q hq (hf T hT hPb hST)

/-- `strongClosure` is the Book's `stronglySaturatedClosure` (HTT Remark 5.5.4.7), presented as a
predicate on the original edges. -/
theorem strongClosure_eq_stronglySaturatedClosure {C : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    strongClosure.{u,w} S = stronglySaturatedClosure.{u,w} S :=
  Set.ext fun _ ↦ mem_stronglySaturatedClosure_iff.symm

/-- For a fixed original arrow, pullbacks along arrows with source satisfying `P`
have their original source edges in `S`. -/
@[expose] def IsClosedUnderPullbacksFrom {C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∀ F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
    IsLimitDiagram (arrowCoherentSquare F) →
    arrowAt F (stdSimplex.obj₀Equiv.symm 1) = f →
    P (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) →
    arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ S

private def coneLeg {K : SSet.{u}} (x : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 Δ[0])

private theorem coneLeg_source {K : SSet.{u}} (x : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneLeg x = SSet.const x ≫ simplicialJoinInl K Δ[0] := by
  have hFace : HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl
  rw [coneLeg, ← hFace, Category.assoc, Iso.hom_inv_id_assoc]
  exact HigherToposTheory.simplicialJoinInl_naturality
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) (𝟙 (Δ[0] : SSet.{u}))

private theorem coneLeg_target {K : SSet.{u}} (x : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneLeg x = simplicialJoinInr K Δ[0] := by
  have hFace : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
  rw [coneLeg, ← hFace, Category.assoc, Iso.hom_inv_id_assoc]
  have h := HigherToposTheory.simplicialJoinInr_naturality
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) (𝟙 (Δ[0] : SSet.{u}))
  rw [Category.id_comp] at h
  exact h

private theorem exists_triangle {C : SSet.{u}} [C.Quasicategory]
    (f g : (Δ[1] : SSet.{u}) ⟶ C)
    (h : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ t = f ∧ stdSimplex.δ (0 : Fin 3) ≫ t = g := by
  let b := horn₂₁.isPushout.desc f g h
  obtain ⟨t, ht⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide) b
  refine ⟨t, ?_, ?_⟩
  · rw [← show horn₂₁.ι₀₁.{u} ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) by simp,
      Category.assoc, ← ht]
    exact horn₂₁.isPushout.inl_desc _ _ _
  · rw [← show horn₂₁.ι₁₂.{u} ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) by simp,
      Category.assoc, ← ht]
    exact horn₂₁.isPushout.inr_desc _ _ _

/-- HTT 6.2.1.2, assertion `(*)`. A pullback of an original generator belongs to
the strong closure whenever the base of the pullback is exhibited as a small
colimit of the compact objects used to close the generators. The lifted
Cartesian diagram has the supplied pullback edge as its exact apex. -/
theorem pullback_mem_of_compact_colimit {C K : SSet.{u}} [C.Quasicategory]
    {P : C _⦋0⦌ → Prop} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hK : FunctorToTypes.Small.{w} K)
    (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hS : IsClosedUnderPullbacksFrom P S (arrowAt F (stdSimplex.obj₀Equiv.symm 1)))
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hP : ∀ x : K _⦋0⦌, P ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x))
    (hqApex : simplicialJoinInr K Δ[0] ≫ q =
      (stdSimplex.δ (1 : Fin 2) ≫ F) ≫ arrowEndpoint C 1) :
    arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ strongClosure.{u,w} S := by
  let p := arrowEndpoint C 1
  let a := stdSimplex.δ (1 : Fin 2) ≫ F
  obtain ⟨β, hβ, ht, ha, hs⟩ :=
    exists_isCartesianTransformation_isColimitDiagram hU hColim hq a hqApex.symm
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : InnerFibration p := hU.1.1
  have hb : IsColimitDiagram β := by
    apply colimit_of_arrowEndpoints β
    intro i
    fin_cases i
    · exact hs
    · exact ht.symm ▸ hq
  have hv₀ : SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
      stdSimplex.obj₀Equiv.symm 0 := yonedaEquiv_endpointFace.{u} 1
  have hv₁ : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
      stdSimplex.obj₀Equiv.symm 1 := yonedaEquiv_endpointFace.{u} 0
  have hmembers (x : K _⦋0⦌) : arrowAt (simplicialRightConeDiagram.app K ≫ β) x ∈ S := by
    let l := coneLeg x ≫ β
    have hl₀ : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const x ≫ simplicialJoinInl K Δ[0] ≫ β := by
      dsimp only [l]
      rw [← Category.assoc, coneLeg_source, Category.assoc]
    have hl₁ : stdSimplex.δ (0 : Fin 2) ≫ l = a := by
      dsimp only [l]
      rw [← Category.assoc, coneLeg_target, ha]
    obtain ⟨t, htl, htF⟩ := exists_triangle l F hl₁
    let G := stdSimplex.δ (1 : Fin 3) ≫ t
    have hG : IsLimitDiagram (arrowCoherentSquare G) := by
      apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
      have hct : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ t) :=
        htF.symm ▸ (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 hF
      have hcl : IsCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ t) :=
        htl.symm ▸ (isCartesianTransformation_iff_cartesianEdges β).1 hβ (coneLeg x)
      exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p t hct).1 hcl
    have hG₀ : stdSimplex.δ (1 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ l := by
      rw [← htl]
      dsimp only [G]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext j
      fin_cases j
      rfl
    have hG₁ : stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (0 : Fin 2) ≫ F := by
      rw [← htF]
      dsimp only [G]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    have hh₀ : arrowAt G (stdSimplex.obj₀Equiv.symm 0) =
        arrowAt (simplicialRightConeDiagram.app K ≫ β) x := by
      rw [← hv₀]
      rw [arrowAt_comp_vertex, hG₀, hl₀]
      rw [← Category.assoc, ← arrowAt_comp_vertex, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      rfl
    have hh₁ : arrowAt G (stdSimplex.obj₀Equiv.symm 1) =
        arrowAt F (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← hv₁]
      rw [arrowAt_comp_vertex, hG₁, ← arrowAt_comp_vertex]
    rw [← hh₀]
    apply hS G hG hh₁
    rw [hh₀, arrowAt_endpoint, Category.assoc, ht]
    exact hP x
  have ha' : arrowAt β (simplicialRightConeVertex K) =
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) := by
    change arrowAt β (SSet.yonedaEquiv (simplicialJoinInr K Δ[0])) = _
    rw [arrowAt_comp_vertex, ha]
    rw [← hv₀]
    rw [arrowAt_comp_vertex]
  rw [← ha']
  exact (isStronglySaturated_strongClosure S).colimit hK hb
    (fun x ↦ subset_strongClosure S (hmembers x))

private theorem arrowAt_curry {C : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i : Fin 2) :
    arrowAt (curry s) (stdSimplex.obj₀Equiv.symm i) =
      (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ s := by
  change edgeOfArrowVertex ((curry s).app (op ⦋0⦌) _) = _
  rw [edgeVertex_curry, edgeOfArrowVertex_arrowVertex]

private theorem arrowAt_transpose {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    arrowAt (arrowTranspose F) (stdSimplex.obj₀Equiv.symm i) = F ≫ arrowEndpoint C i := by
  rw [arrowTranspose, arrowAt_curry, ← Category.assoc]
  have h : (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      leftCylinderEndpoint i (Δ[1] : SSet.{u}) := by
    fin_cases i
    · exact ι₀_braiding_eq_leftCylinderEndpoint _
    · exact ι₁_braiding_eq_leftCylinderEndpoint _
  rw [h, ← curry_arrowEndpoint, curry_uncurry]

private def pushoutChart :
    simplicialRightCone (Λ[2, 0] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  fiberCofiberSquareShapeIso.symm ≪≫ cospanConeProductIso ≪≫ β_ _ _

private theorem pushoutChart_uncurry {C : SSet.{u}}
    (A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    pushoutChart.hom ≫ uncurry A = arrowCoherentPushoutSquare A := by
  simp only [pushoutChart, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    arrowCoherentPushoutSquare, arrowCoherentSquare_eq]

private theorem spanCoconeTriangle_base (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    stdSimplex.δ (2 : Fin 3) ≫ spanCoconeTriangle leg =
      leg ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] := by
  have h : stdSimplex.δ.{u} (2 : Fin 3) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  unfold spanCoconeTriangle
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality leg (𝟙 Δ[0])).trans
    (by rfl)

private theorem spanCoconeTriangle_chart_first :
    spanCoconeTriangle horn₂₀.ι₀₁ ≫ pushoutChart.{u}.hom =
      squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  have h := fiberCofiberSquareShapeIso_first_triangle.{u}
  rw [← Iso.eq_comp_inv] at h
  rw [pushoutChart, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    ← Category.assoc, ← h, cospanConeProductIso_triangleZero]

private theorem spanCoconeTriangle_chart_second :
    spanCoconeTriangle horn₂₀.ι₀₂ ≫ pushoutChart.{u}.hom =
      squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  have h := fiberCofiberSquareShapeIso_second_triangle.{u}
  rw [← Iso.eq_comp_inv] at h
  rw [pushoutChart, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    ← Category.assoc, ← h, cospanConeProductIso_triangleOne]

private theorem spanBase_chart_first :
    (horn₂₀.ι₀₁ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) ≫ pushoutChart.hom =
      SSet.ι₀ := by
  rw [← spanCoconeTriangle_base, Category.assoc, spanCoconeTriangle_chart_first]
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

private theorem spanBase_chart_second :
    (horn₂₀.ι₀₂ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) ≫ pushoutChart.hom =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
  rw [← spanCoconeTriangle_base, Category.assoc, spanCoconeTriangle_chart_second]
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

/-- Attach the original edge `f` along the original edge `a`. The first row
is exactly `f` and the source column is exactly `a` in the pushout square. -/
theorem exists_local_attachment_pushout {C : SSet.{u}}
    (hColim : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    (f a : (Δ[1] : SSet.{u}) ⟶ C)
    (hSource : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ a) :
    ∃ A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsColimitDiagram (arrowCoherentPushoutSquare A) ∧
      arrowAt A (stdSimplex.obj₀Equiv.symm 0) = f ∧ A ≫ arrowEndpoint C 0 = a := by
  let d := horn₂₀.isPushout.desc f a hSource
  obtain ⟨c, hc⟩ := hColim d
  let q := (simplicialUndercategoryVertexEquiv d).toFun c |>.val
  have hq : IsColimitDiagram q := (isInfinityColimit_iff_isColimitDiagram d c).1 hc
  have hqd : simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ q = d :=
    (simplicialUndercategoryVertexEquiv d c).property
  let A := curry (pushoutChart.inv ≫ q)
  have hA : arrowCoherentPushoutSquare A = q := by
    rw [← pushoutChart_uncurry, uncurry_curry, Iso.hom_inv_id_assoc]
  refine ⟨A, hA.symm ▸ hq, ?_, ?_⟩
  · rw [arrowAt_curry, ite_eq_left rfl, ← spanBase_chart_first, Category.assoc, Iso.hom_inv_id_assoc]
    rw [Category.assoc, hqd]
    exact horn₂₀.isPushout.inl_desc _ _ _
  · rw [curry_arrowEndpoint, ← spanBase_chart_second, Category.assoc, Iso.hom_inv_id_assoc]
    rw [Category.assoc, hqd]
    exact horn₂₀.isPushout.inr_desc _ _ _

private theorem local_attachment_source {C : SSet.{u}}
    (A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    stdSimplex.δ (1 : Fin 2) ≫ arrowAt A (stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.δ (0 : Fin 2) ≫ (A ≫ arrowEndpoint C 0) := by
  rw [delta_one_comp_eq_const_edgeSource, delta_zero_comp_eq_const_edgeTarget]
  exact congrArg SSet.const (arrowAt_endpoint A (stdSimplex.obj₀Equiv.symm 1) 0)

/-- An actual triangle with the specified short edges and long edge. -/
def IsCompositeTriangle {C : SSet.{u}} (f g h : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
    stdSimplex.δ (2 : Fin 3) ≫ t = f ∧ stdSimplex.δ (0 : Fin 3) ≫ t = g ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = h

private def typedEdgeOfFaces {C : SSet.{u}} {x y : C _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const x)
    (hy : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const y) : C.Edge x y :=
  ⟨SSet.yonedaEquiv f,
    by
      change C.δ (1 : Fin 2) (SSet.yonedaEquiv f) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_const],
    by
      change C.δ (0 : Fin 2) (SSet.yonedaEquiv f) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, hy, SSet.yonedaEquiv_const]⟩

/-- The typed edge of an original interval map. -/
def originalTypedEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    C.Edge (endpoint f 0) (endpoint f 1) :=
  typedEdgeOfFaces f (delta_one_comp_eq_const_edgeSource f) (delta_zero_comp_eq_const_edgeTarget f)

private theorem arrowComparison_obj_original {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (ArrowHomotopyComparison.comparison C).obj (HomotopyCategory.mk (arrowVertex f)) =
      Arrow.mk (HomotopyCategory.homMk (originalTypedEdge f)) := by
  rw [ArrowHomotopyComparison.comparison_obj_mk]
  apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
  rw [ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
  change SSet.yonedaEquiv (edgeOfArrowVertex (arrowVertex f)) = SSet.yonedaEquiv f
  rw [edgeOfArrowVertex_arrowVertex]

/-- Surjectivity on homotopy classes is unchanged when a chosen
representative is replaced by an equivalent original arrow. -/
theorem surjective_precomposition_of_arrow_iso {C : SSet.{u}} (z : C _⦋0⦌)
    {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (e : HomotopyCategory.mk (arrowVertex f) ≅ HomotopyCategory.mk (arrowVertex g))
    (hf : Function.Surjective (fun b : HomotopyCategory.mk (endpoint f 1) ⟶
      HomotopyCategory.mk z ↦ HomotopyCategory.homMk (originalTypedEdge f) ≫ b)) :
    Function.Surjective (fun b : HomotopyCategory.mk (endpoint g 1) ⟶
      HomotopyCategory.mk z ↦ HomotopyCategory.homMk (originalTypedEdge g) ≫ b) := by
  let F := ArrowHomotopyComparison.comparison C
  let A := Arrow.mk (HomotopyCategory.homMk (originalTypedEdge f))
  let B := Arrow.mk (HomotopyCategory.homMk (originalTypedEdge g))
  let i : A ≅ B := eqToIso (arrowComparison_obj_original f).symm ≪≫ F.mapIso e ≪≫
    eqToIso (arrowComparison_obj_original g)
  change Function.Surjective (fun b : B.right ⟶ HomotopyCategory.mk z ↦ B.hom ≫ b)
  intro k
  obtain ⟨b, hb⟩ := hf (i.hom.left ≫ k)
  change A.hom ≫ b = i.hom.left ≫ k at hb
  refine ⟨i.inv.right ≫ b, ?_⟩
  have hh : i.inv.left ≫ i.hom.left = 𝟙 B.left :=
    congrArg (fun m : B ⟶ B ↦ m.left) i.inv_hom_id
  calc
    B.hom ≫ (i.inv.right ≫ b) = i.inv.left ≫ (A.hom ≫ b) := by rw [← Category.assoc, ← i.inv.w, Category.assoc]
    _ = k := by
      rw [hb, ← Category.assoc, hh, Category.id_comp]

private theorem homMk_comp_of_compositeTriangle {C : SSet.{u}} {x y z : C _⦋0⦌}
    {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (T : IsCompositeTriangle (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)
      (SSet.yonedaEquiv.symm h.edge)) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = HomotopyCategory.homMk h := by
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := T
  apply HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv t) ?_ ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₂, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₁, Equiv.apply_symm_apply]

private theorem IsCompositeTriangle.source_eq {C : SSet.{u}} {f g h : (Δ[1] : SSet.{u}) ⟶ C}
    (T : IsCompositeTriangle f g h) : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ h := by
  obtain ⟨t, ht₂, _, ht₁⟩ := T
  rw [← ht₂, ← ht₁]
  simp only [← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem IsCompositeTriangle.target_eq {C : SSet.{u}} {f g h : (Δ[1] : SSet.{u}) ⟶ C}
    (T : IsCompositeTriangle f g h) : stdSimplex.δ (0 : Fin 2) ≫ g = stdSimplex.δ (0 : Fin 2) ≫ h := by
  obtain ⟨t, _, ht₀, ht₁⟩ := T
  rw [← ht₀, ← ht₁]
  simp only [← Category.assoc]
  congr 1

private theorem IsCompositeTriangle.middle_eq {C : SSet.{u}} {f g h : (Δ[1] : SSet.{u}) ⟶ C}
    (T : IsCompositeTriangle f g h) : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g := by
  obtain ⟨t, ht₂, ht₀, _⟩ := T
  rw [← ht₂, ← ht₀]
  simp only [← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem IsCompositeTriangle.id_left {C : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCompositeTriangle (SSet.const (endpoint g 0)) g g := by
  refine ⟨stdSimplex.σ (0 : Fin 2) ≫ g, ?_, ?_, ?_⟩
  · have h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [← Category.assoc, h, SSet.const_comp]
  · rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_self stdSimplex (i := (0 : Fin 2)), Category.id_comp]
  · rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (0 : Fin 2)), Category.id_comp]

private theorem IsCompositeTriangle.id_right {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCompositeTriangle f (SSet.const (endpoint f 1)) f := by
  refine ⟨stdSimplex.σ (1 : Fin 2) ≫ f, ?_, ?_, ?_⟩
  · rw [← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (1 : Fin 2)), Category.id_comp]
  · have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [← Category.assoc, h, SSet.const_comp]
  · rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_self stdSimplex (i := (1 : Fin 2)), Category.id_comp]

private theorem IsCompositeTriangle.assoc {C : SSet.{u}} [C.Quasicategory]
    {a b c ab bc abc : (Δ[1] : SSet.{u}) ⟶ C}
    (hab : IsCompositeTriangle a b ab) (habc : IsCompositeTriangle ab c abc)
    (hbc : IsCompositeTriangle b c bc) : IsCompositeTriangle a bc abc := by
  obtain ⟨f₃, h₃₂, h₃₀, h₃₁⟩ := hab
  obtain ⟨f₁, h₁₂, h₁₀, h₁₁⟩ := habc
  obtain ⟨f₀, h₀₂, h₀₀, h₀₁⟩ := hbc
  let bdy := horn₃₂.desc f₀ f₁ f₃ (h₁₂.trans h₃₁.symm)
    (h₀₂.trans h₃₀.symm) (h₀₀.trans h₁₀.symm)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := 3) (i := 2) (by decide) (by decide) bdy
  have hf₀ : stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ := by
    rw [← horn.ι_ι (i := (2 : Fin 4)) (j := (0 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₂.ι₀_desc ..
  have hf₁ : stdSimplex.δ (1 : Fin 4) ≫ σ = f₁ := by
    rw [← horn.ι_ι (i := (2 : Fin 4)) (j := (1 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₂.ι₁_desc ..
  have hf₃ : stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ := by
    rw [← horn.ι_ι (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₂.ι₃_desc ..
  have h₂ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have h₀ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have h₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  refine ⟨stdSimplex.δ (2 : Fin 4) ≫ σ, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₂, Category.assoc, hf₃, h₃₂]
  · rw [← Category.assoc, h₀, Category.assoc, hf₀, h₀₁]
  · rw [← Category.assoc, h₁, Category.assoc, hf₁, h₁₁]

private theorem IsCompositeTriangle.replace_left {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {a a' : C.Edge x y}
    {b d : (Δ[1] : SSet.{u}) ⟶ C}
    (T : IsCompositeTriangle (SSet.yonedaEquiv.symm a.edge) b d)
    (h : HomotopyCategory.homMk a' = HomotopyCategory.homMk a) :
    IsCompositeTriangle (SSet.yonedaEquiv.symm a'.edge) b d := by
  have e : HomotopyCategory.homMk a' ≫ HomotopyCategory.homMk (SSet.Edge.id y) =
      HomotopyCategory.homMk a := by
    rw [HomotopyCategory.homMk_id, Category.comp_id, h]
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq e
  have ht : IsCompositeTriangle (SSet.yonedaEquiv.symm a'.edge) (SSet.const y)
      (SSet.yonedaEquiv.symm a.edge) := by
    refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂, Equiv.apply_symm_apply]
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]
      have hh := SSet.yonedaEquiv_naturality (SimplexCategory.σ (0 : Fin 1))
        (SSet.yonedaEquiv.symm y)
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, SSet.comp_const] at hh
      exact (SSet.Edge.id_edge y).trans hh
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁, Equiv.apply_symm_apply]
  have hy : endpoint b 0 = y := by
    have hby := T.middle_eq
    rw [a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, delta_one_comp_eq_const_edgeSource] at hby
    have hby' := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hby
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hby'
    exact hby'.symm
  exact ht.assoc T (hy ▸ IsCompositeTriangle.id_left b)

private theorem IsCompositeTriangle.compare_long {C : SSet.{u}} [C.Quasicategory]
    {a b d e : (Δ[1] : SSet.{u}) ⟶ C}
    (T : IsCompositeTriangle a b d) (U : IsCompositeTriangle a b e) :
    IsCompositeTriangle d (SSet.const (endpoint b 1)) e := by
  obtain ⟨f₃, h₃₂, h₃₀, h₃₁⟩ := T
  obtain ⟨f₂, h₂₂, h₂₀, h₂₁⟩ := U
  obtain ⟨f₀, h₀₂, h₀₀, h₀₁⟩ := id_right b
  let bdy := horn₃₁.desc f₀ f₂ f₃ (h₀₂.trans h₃₀.symm)
    (h₀₁.trans h₂₀.symm) (h₂₂.trans h₃₂.symm)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := 3) (i := 1) (by decide) (by decide) bdy
  have hf₀ : stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ := by
    rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (0 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₁.ι₀_desc ..
  have hf₂ : stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ := by
    rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₁.ι₂_desc ..
  have hf₃ : stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ := by
    rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide), Category.assoc, ← hσ]
    exact horn₃₁.ι₃_desc ..
  have h₂ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have h₀ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have h₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  refine ⟨stdSimplex.δ (1 : Fin 4) ≫ σ, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₂, Category.assoc, hf₃, h₃₁]
  · rw [← Category.assoc, h₀, Category.assoc, hf₀, h₀₀]
  · rw [← Category.assoc, h₁, Category.assoc, hf₂, h₂₁]

private theorem exists_square_composite_triangles {C : SSet.{u}}
    (A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ C,
      IsCompositeTriangle (arrowAt A (stdSimplex.obj₀Equiv.symm 0)) (A ≫ arrowEndpoint C 1) d ∧
      IsCompositeTriangle (A ≫ arrowEndpoint C 0) (arrowAt A (stdSimplex.obj₀Equiv.symm 1)) d := by
  let flip := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
  let t (i : Fin 2) := squareTriangle i ≫ flip ≫ uncurry A
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ t 0 = stdSimplex.δ (1 : Fin 3) ≫ t 1 := by
    simp only [t, ← Category.assoc]
    rw [triangle_diagonal, triangle_diagonal]
  have h₀₂ : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 ≫ flip = SSet.ι₀ := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl
  have h₀₀ : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 0 ≫ flip =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl
  have h₁₂ : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 ≫ flip =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl
  have h₁₀ : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle 1 ≫ flip = SSet.ι₁ := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl
  have row (i : Fin 2) :
      arrowAt A (stdSimplex.obj₀Equiv.symm i) =
        (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ uncurry A := by
    rw [← arrowAt_curry, curry_uncurry]
  have column (i : Fin 2) : leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ uncurry A =
      A ≫ arrowEndpoint C i := by rw [← curry_arrowEndpoint, curry_uncurry]
  refine ⟨stdSimplex.δ (1 : Fin 3) ≫ t 0, ⟨t 0, ?_, ?_, rfl⟩,
    ⟨t 1, ?_, ?_, hDiag.symm⟩⟩
  · simp only [t, ← Category.assoc]
    rw [Category.assoc (stdSimplex.δ (2 : Fin 3)) _ flip, h₀₂, row]
    rfl
  · simp only [t, ← Category.assoc]
    rw [Category.assoc (stdSimplex.δ (0 : Fin 3)) _ flip, h₀₀, column]
  · simp only [t, ← Category.assoc]
    rw [Category.assoc (stdSimplex.δ (2 : Fin 3)) _ flip, h₁₂, column]
  · simp only [t, ← Category.assoc]
    rw [Category.assoc (stdSimplex.δ (0 : Fin 3)) _ flip, h₁₀, row]
    rfl

section AttachmentRound

open ContinuousOrdinalDiagrams

/-- A round of attachments along a well-order, with the actual initial diagram,
successor pushouts and colimit cocones. -/
structure AttachmentRound {C : SSet.{u}} {J : Type u} [LinearOrder J]
    [OrderBot J] [OrderTop J] [SuccOrder J] (x : C _⦋0⦌)
    (f a : ∀ j : J, ¬IsMax j → ((Δ[1] : SSet.{u}) ⟶ C)) where
  /-- The diagram including its last stage. -/
  diagram : nerve (Set.Iic (⊤ : J)) ⟶ C
  /-- The initial stage is the given vertex. -/
  initial : restrict bot_le diagram = SSet.const x
  /-- Each successor is the supplied generator pushed out along the
  transported attaching map. -/
  successor : ∀ (j : J) (hj : j < ⊤),
    ∃ A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsColimitDiagram (arrowCoherentPushoutSquare A) ∧
      arrowAt A (stdSimplex.obj₀Equiv.symm 0) = f j (not_isMax_iff.2 ⟨_, hj⟩) ∧
      arrowAt A (stdSimplex.obj₀Equiv.symm 1) =
        successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫ restrict (Order.succ_le_of_lt hj) diagram ∧
      ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
        stdSimplex.δ (2 : Fin 3) ≫ t = a j (not_isMax_iff.2 ⟨_, hj⟩) ∧
        stdSimplex.δ (0 : Fin 3) ≫ t = stagePath j ≫ restrict hj.le diagram ∧
        stdSimplex.δ (1 : Fin 3) ≫ t = A ≫ arrowEndpoint C 0
  /-- At a nonzero limit the indicated cone is colimiting. -/
  continuous : ∀ j : J, Order.IsSuccLimit j →
    IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top diagram)

/-- Attach a well-ordered list of original edges along maps into the original
starting object. The maps into each successor pushout are obtained by
composing the supplied maps with the actual transition from the first stage.
The same diagram supplies the colimits at the limit stages. -/
theorem exists_ordered_attachment_round {C : SSet.{u}} [C.Quasicategory]
    {J : Type u} [LinearOrder J] [OrderBot J] [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    [Small.{w} J] (x : C _⦋0⦌)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (f a : ∀ j : J, ¬IsMax j → ((Δ[1] : SSet.{u}) ⟶ C))
    (hSource : ∀ j hj, stdSimplex.δ (1 : Fin 2) ≫ f j hj = stdSimplex.δ (1 : Fin 2) ≫ a j hj)
    (hTarget : ∀ j hj, stdSimplex.δ (0 : Fin 2) ≫ a j hj = SSet.const x) :
    Nonempty (AttachmentRound x f a) := by
  have hSpan : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := by
    intro d
    let : Finite ((Δ[2] : SSet.{u}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    exact small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app d) Subtype.val_injective
  let P (j : J) (q : nerve (Set.Iic j) ⟶ C) (next : nerve (Set.Iic (Order.succ j)) ⟶ C) :=
    ∀ (hj : ¬ IsMax j), stagePoint (⊥ : J) ≫ restrict bot_le q = SSet.const x →
      ∃ A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
        IsColimitDiagram (arrowCoherentPushoutSquare A) ∧
        arrowAt A (stdSimplex.obj₀Equiv.symm 0) = f j hj ∧
        arrowAt A (stdSimplex.obj₀Equiv.symm 1) = successorEdge j hj ≫ next ∧
        ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
          stdSimplex.δ (2 : Fin 3) ≫ t = a j hj ∧
          stdSimplex.δ (0 : Fin 3) ≫ t = stagePath j ≫ q ∧
          stdSimplex.δ (1 : Fin 3) ≫ t = A ≫ arrowEndpoint C 0
  have hStep (j : J) (hj : ¬ IsMax j) (q : nerve (Set.Iic j) ⟶ C) :
      ∃ next, restrict (Order.le_succ j) next = q ∧ P j q next := by
    classical
    by_cases hx : stagePoint (⊥ : J) ≫ restrict bot_le q = SSet.const x
    · have hPath : stdSimplex.δ (0 : Fin 2) ≫ a j hj =
          stdSimplex.δ (1 : Fin 2) ≫ (stagePath j ≫ q) := by
        rw [stagePath_source, hx, hTarget]
      obtain ⟨t, ht₂, ht₀⟩ := exists_triangle (a j hj) (stagePath j ≫ q) hPath
      let b := stdSimplex.δ (1 : Fin 3) ≫ t
      have hb₀ : stdSimplex.δ (1 : Fin 2) ≫ f j hj = stdSimplex.δ (1 : Fin 2) ≫ b := by
        rw [hSource, ← ht₂]
        simp only [b, ← Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i
        rfl
      obtain ⟨A, hA, hf, ha⟩ := exists_local_attachment_pushout (hColim _ hSpan) _ b hb₀
      have hb₁ : stdSimplex.δ (0 : Fin 2) ≫ b = stagePoint j ≫ q := by
        rw [← stagePath_target j, Category.assoc (stdSimplex.δ (0 : Fin 2)), ← ht₀]
        simp only [b, ← Category.assoc]
        congr 1
      have he := (local_attachment_source A).trans (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) ha)
      obtain ⟨next, hnext, heq⟩ := exists_extend_successor j hj q _ (he.trans hb₁)
      exact ⟨next, hnext, fun _ _ ↦ ⟨A, hA, hf, heq.symm, t, ht₂, ht₀, ha.symm⟩⟩
    · let y := SSet.yonedaEquiv (stagePoint j ≫ q)
      have hy : stagePoint j ≫ q = SSet.const y :=
        (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero y)
      have he : stdSimplex.δ (1 : Fin 2) ≫ (SSet.const y : (Δ[1] : SSet.{u}) ⟶ C) =
          stagePoint j ≫ q := by
        rw [SSet.comp_const, hy]
      obtain ⟨next, hnext, _⟩ := exists_extend_successor j hj q _ he
      exact ⟨next, hnext, fun _ h ↦ (hx h).elim⟩
  obtain ⟨D, hD, hSteps, hLimits⟩ :=
    exists_continuous (SSet.const x) P hStep
      (fun j _ ↦ hColim _ (ContinuousOrdinalDiagrams.small_nerve (Set.Iio j)))
  refine ⟨⟨D, hD, fun j hj ↦ hSteps j hj _ ?_, hLimits⟩⟩
  rw [restrict_restrict, hD, SSet.comp_const]

/-- A continuous refinement of a small family of attachments, with exactly
one original attaching square for each member of the family. -/
structure SmallFamilyAttachmentRound {C : SSet.{u}} {I : Type u} (x : C _⦋0⦌)
    (f a : I → ((Δ[1] : SSet.{u}) ⟶ C)) where
  /-- The well-order including the final stage. -/
  stages : Type u
  [order : LinearOrder stages]
  [first : OrderBot stages]
  [last : OrderTop stages]
  [next : SuccOrder stages]
  [wellFounded : WellFoundedLT stages]
  [small : Small.{w} stages]
  /-- Each stage below the last is assigned to one input attachment. -/
  index : {j : stages // ¬ IsMax j} ≃ I
  /-- The actual sequence with the assigned inputs. -/
  round : AttachmentRound x (fun j hj ↦ f (index ⟨j, hj⟩)) (fun j hj ↦ a (index ⟨j, hj⟩))

/-- Well-order a small family of pairs of original edges and attach the
members one at a time. The added last stage also handles an empty family. -/
theorem exists_small_family_attachment_round {C : SSet.{u}} [C.Quasicategory]
    {I : Type u} [Small.{w} I] (x : C _⦋0⦌)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (f a : I → ((Δ[1] : SSet.{u}) ⟶ C))
    (hSource : ∀ i, stdSimplex.δ (1 : Fin 2) ≫ f i = stdSimplex.δ (1 : Fin 2) ≫ a i)
    (hTarget : ∀ i, stdSimplex.δ (0 : Fin 2) ≫ a i = SSet.const x) :
    Nonempty (SmallFamilyAttachmentRound.{u,w} x f a) := by
  classical
  obtain ⟨o, ho⟩ := exists_wellFoundedLT I
  let : LinearOrder I := o
  let : WellFoundedLT I := ho
  let J := WithTop I
  let : LinearOrder J := inferInstanceAs (LinearOrder (WithTop I))
  let : OrderTop J := inferInstanceAs (OrderTop (WithTop I))
  let : WellFoundedLT J := inferInstanceAs (WellFoundedLT (WithTop I))
  let : Nonempty J := ⟨⊤⟩
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
  let : Small.{w} J := Small.mk' (Equiv.optionCongr (equivShrink.{w} I))
  let index : {j : J // ¬ IsMax j} ≃ I :=
    { toFun := fun j ↦ WithTop.untop j.val (fun h ↦ j.property (h.symm ▸ isMax_top))
      invFun := fun i ↦ ⟨(i : WithTop I), fun h ↦ WithTop.coe_ne_top (isMax_iff_eq_top.1 h)⟩
      left_inv := fun j ↦ Subtype.ext (WithTop.coe_untop _ _)
      right_inv := fun i ↦ WithTop.untop_coe i }
  obtain ⟨D⟩ := exists_ordered_attachment_round (J := J) x hColim
    (fun j hj ↦ f (index ⟨j, hj⟩)) (fun j hj ↦ a (index ⟨j, hj⟩))
    (fun j hj ↦ hSource (index ⟨j, hj⟩)) (fun j hj ↦ hTarget (index ⟨j, hj⟩))
  exact ⟨{ stages := J, index := index, round := D }⟩

private theorem small_homotopy_hom {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌)
    (h : IsEssentiallySmallSpace.{w} (HigherToposTheory.rightMappingSpace x y)) :
    Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  obtain ⟨K, hK, _, f, hf⟩ := h
  let : Small.{w} (K _⦋0⦌) := hK (op ⦋0⦌)
  let e := HigherToposTheory.rightMappingSpaceIso x y
  let p := rightMappingSpaceToCylinderFiber x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  have hp : simplicialGeometricWeakEquivalences p :=
    (hasSimplicialHomotopyInverse_iff_geometric p).1
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  have hπf : Function.Surjective (SSet.mapπ₀ f) :=
    ((CategoryTheory.isIso_iff_bijective (SSet.π₀Functor.map f)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components f hf)).2
  have hπp : Function.Surjective (SSet.mapπ₀ p) :=
    ((CategoryTheory.isIso_iff_bijective (SSet.π₀Functor.map p)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components p hp)).2
  have hπe : Function.Surjective (SSet.mapπ₀ e.hom) := by
    intro c
    exact ⟨SSet.mapπ₀ e.inv c, by rw [← SSet.mapπ₀_comp_apply, Iso.inv_hom_id, SSet.mapπ₀_id_apply]⟩
  exact small_of_surjective ((cylinderMappingFiberComponentsEquiv x y).surjective.comp
    (hπp.comp (hπe.comp (hπf.comp SSet.π₀.mk_surjective))))

/-- The indices of one round are the generator and the homotopy class of its
attaching map into the actual starting vertex. -/
abbrev AttachmentRequests {C : SSet.{u}} {I : Type u}
    (s : I → ((Δ[1] : SSet.{u}) ⟶ C)) (x : C _⦋0⦌) :=
  Σ i : I, (HomotopyCategory.mk (endpoint (s i) 0) ⟶ HomotopyCategory.mk x)

/-- At a vertex, choose an original edge for each attaching class of each
generator. Attach all the representatives in one continuous round of actual
pushouts. Local smallness bounds the requests, including the attaching maps. -/
theorem exists_local_attachment_round {C : SSet.{u}} [C.Quasicategory]
    {I : Type u} [Small.{w} I] (s : I → ((Δ[1] : SSet.{u}) ⟶ C)) (x : C _⦋0⦌)
    (hSmall : ∀ i, IsEssentiallySmallSpace.{w} (HigherToposTheory.rightMappingSpace (endpoint (s i) 0) x))
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c) :
    ∃ a : ∀ r : AttachmentRequests s x, C.Edge (endpoint (s r.1) 0) x,
      (∀ r, HomotopyCategory.homMk (a r) = r.2) ∧
      Nonempty (SmallFamilyAttachmentRound.{u,w} x (fun r ↦ s r.1)
        (fun r ↦ SSet.yonedaEquiv.symm (a r).edge)) := by
  choose a ha using fun r : AttachmentRequests s x ↦ exists_edge_of_homotopyCategory_hom r.2
  let (i : I) : Small.{w} (HomotopyCategory.mk (endpoint (s i) 0) ⟶ HomotopyCategory.mk x) :=
    small_homotopy_hom _ _ (hSmall i)
  let : Small.{w} (AttachmentRequests s x) := inferInstanceAs (Small.{w} (Σ i : I, _))
  refine ⟨a, ha, exists_small_family_attachment_round x hColim
    (fun r ↦ s r.1) (fun r ↦ SSet.yonedaEquiv.symm (a r).edge) ?_ ?_⟩
  · intro r
    rw [(a r).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      delta_one_comp_eq_const_edgeSource]
    rfl
  · intro r
    rw [(a r).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rfl

/-- The actual edge from the starting vertex to the last stage of a round. -/
def AttachmentRound.terminalEdge {C : SSet.{u}} {J : Type u} [LinearOrder J]
    [OrderBot J] [OrderTop J] [SuccOrder J] {x : C _⦋0⦌}
    {f a : ∀ j : J, ¬IsMax j → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : AttachmentRound x f a) : (Δ[1] : SSet.{u}) ⟶ C :=
  stagePath (⊤ : J) ≫ R.diagram

theorem AttachmentRound.terminalEdge_source {C : SSet.{u}} {J : Type u} [LinearOrder J]
    [OrderBot J] [OrderTop J] [SuccOrder J] {x : C _⦋0⦌}
    {f a : ∀ j : J, ¬IsMax j → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : AttachmentRound x f a) :
    stdSimplex.δ (1 : Fin 2) ≫ R.terminalEdge = SSet.const x := by
  rw [AttachmentRound.terminalEdge, stagePath_source, R.initial, SSet.comp_const]

/-- The generator attached at a stage extends its input map into the
terminal vertex of the round. The two original composites have a common
long edge. -/
theorem AttachmentRound.exists_extension {C : SSet.{u}} [C.Quasicategory]
    {J : Type u} [LinearOrder J] [OrderBot J] [OrderTop J] [SuccOrder J] {x : C _⦋0⦌}
    {f a : ∀ j : J, ¬IsMax j → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : AttachmentRound x f a) (j : J) (hj : j < ⊤) :
    ∃ b d : (Δ[1] : SSet.{u}) ⟶ C,
      IsCompositeTriangle (f j (not_isMax_iff.2 ⟨_, hj⟩)) b d ∧
      IsCompositeTriangle (a j (not_isMax_iff.2 ⟨_, hj⟩)) R.terminalEdge d := by
  let hm := not_isMax_iff.2 ⟨⊤, hj⟩
  let hj' := Order.succ_le_of_lt hj
  let step := successorEdge j hm ≫ restrict hj' R.diagram
  let path := stagePath j ≫ restrict hj.le R.diagram
  let next := stagePath (Order.succ j) ≫ restrict hj' R.diagram
  let leg := segmentEdge hj' ≫ R.diagram
  have hNext : IsCompositeTriangle path step next := by
    simpa only [IsCompositeTriangle, path, step, next, stagePath, successorEdge_eq_segmentEdge,
      restrict_restrict] using exists_segment_triangle (bot_le : (⊥ : J) ≤ j)
        (Order.le_succ j) (restrict hj' R.diagram)
  have hEnd : IsCompositeTriangle next leg R.terminalEdge := by
    simpa only [IsCompositeTriangle, next, leg, AttachmentRound.terminalEdge, stagePath] using
      exists_segment_triangle (bot_le : (⊥ : J) ≤ Order.succ j) hj' R.diagram
  obtain ⟨A, _, hf, hstep, t, ht₂, ht₀, ht₁⟩ := R.successor j hj
  obtain ⟨d₀, hUpper, hLower⟩ := exists_square_composite_triangles A
  rw [hf] at hUpper
  have hBase : IsCompositeTriangle (a j hm) path (A ≫ arrowEndpoint C 0) :=
    ⟨t, ht₂, ht₀, ht₁⟩
  have hLower' : IsCompositeTriangle (A ≫ arrowEndpoint C 0) step d₀ := by
    change arrowAt A (stdSimplex.obj₀Equiv.symm 1) = step at hstep
    exact hstep ▸ hLower
  have hAttach := hBase.assoc hLower' hNext
  have hdLeg := hAttach.target_eq.symm.trans hEnd.middle_eq
  obtain ⟨tD, hD₂, hD₀⟩ := exists_triangle d₀ leg hdLeg
  let d := stdSimplex.δ (1 : Fin 3) ≫ tD
  have hD : IsCompositeTriangle d₀ leg d := ⟨tD, hD₂, hD₀, rfl⟩
  obtain ⟨tB, hB₂, hB₀⟩ := exists_triangle (A ≫ arrowEndpoint C 1) leg
    (hUpper.target_eq.trans hdLeg)
  let b := stdSimplex.δ (1 : Fin 3) ≫ tB
  have hB : IsCompositeTriangle (A ≫ arrowEndpoint C 1) leg b := ⟨tB, hB₂, hB₀, rfl⟩
  exact ⟨b, d, hUpper.assoc hD hB, hAttach.assoc hD hEnd⟩

/-- The terminal edge of the well-ordered refinement of a small family. -/
def SmallFamilyAttachmentRound.terminalEdge {C : SSet.{u}} {I : Type u}
    {x : C _⦋0⦌} {f a : I → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : SmallFamilyAttachmentRound.{u,w} x f a) : (Δ[1] : SSet.{u}) ⟶ C :=
  @AttachmentRound.terminalEdge C R.stages R.order R.first R.last R.next _ _ _ R.round

theorem SmallFamilyAttachmentRound.terminalEdge_source {C : SSet.{u}} {I : Type u}
    {x : C _⦋0⦌} {f a : I → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : SmallFamilyAttachmentRound.{u,w} x f a) :
    stdSimplex.δ (1 : Fin 2) ≫ R.terminalEdge = SSet.const x :=
  @AttachmentRound.terminalEdge_source C R.stages R.order R.first R.last R.next _ _ _ R.round

/-- Every input attaching map extends across its own generator into the
terminal vertex of the round, as witnessed by actual triangles. -/
theorem SmallFamilyAttachmentRound.exists_extension {C : SSet.{u}} [C.Quasicategory] {I : Type u}
    {x : C _⦋0⦌} {f a : I → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : SmallFamilyAttachmentRound.{u,w} x f a) (i : I) :
    ∃ b d : (Δ[1] : SSet.{u}) ⟶ C,
      IsCompositeTriangle (f i) b d ∧ IsCompositeTriangle (a i) R.terminalEdge d := by
  let := R.order
  let := R.first
  let := R.last
  let := R.next
  let j := R.index.symm i
  have hj : j.val < ⊤ := lt_of_le_of_ne le_top fun h ↦ j.property (h.symm ▸ isMax_top)
  simpa only [j, R.index.apply_symm_apply, SmallFamilyAttachmentRound.terminalEdge] using
    R.round.exists_extension j.val hj

/-- An original edge realized by a continuous round attaching all the
homotopy classes of maps from the sources of the generators. -/
def IsLocalAttachmentRoundEdge {C : SSet.{u}} {I : Type u}
    (s : I → ((Δ[1] : SSet.{u}) ⟶ C)) (x : C _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ a : ∀ r : AttachmentRequests s x, C.Edge (endpoint (s r.1) 0) x,
    (∀ r, HomotopyCategory.homMk (a r) = r.2) ∧
    ∃ R : SmallFamilyAttachmentRound.{u,w} x (fun r ↦ s r.1)
      (fun r ↦ SSet.yonedaEquiv.symm (a r).edge),
      R.terminalEdge = e

/-- A continuous outer tower of the single-pushout attachment rounds. -/
structure LocalAttachmentTower {C : SSet.{u}} {I J : Type u}
    [LinearOrder J] [OrderBot J] [OrderTop J] [SuccOrder J]
    (s : I → ((Δ[1] : SSet.{u}) ⟶ C)) (x : C _⦋0⦌) where
  /-- The entire tower including its terminal stage. -/
  diagram : nerve (Set.Iic (⊤ : J)) ⟶ C
  /-- The first stage is the original starting vertex. -/
  initial : restrict bot_le diagram = SSet.const x
  /-- Each outer successor is the endpoint edge of its own attachment round. -/
  successor : ∀ (j : J) (hj : j < ⊤), IsLocalAttachmentRoundEdge.{u,w} s
    (SSet.yonedaEquiv (stagePoint j ≫ restrict hj.le diagram))
    (successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫ restrict (Order.succ_le_of_lt hj) diagram)
  /-- The outer limit stages are colimits of their strict initial segments. -/
  continuous : ∀ j : J, Order.IsSuccLimit j →
    IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top diagram)

/-- The continuous iteration of attachment rounds. Every successor edge is
the original endpoint edge of its own continuous sequence of single
pushouts, and the outer limits are actual colimit cocones. -/
theorem exists_local_attachment_tower {C : SSet.{u}} [C.Quasicategory]
    {I J : Type u} [Small.{w} I] [Small.{w} J] [LinearOrder J] [OrderBot J]
    [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    (s : I → ((Δ[1] : SSet.{u}) ⟶ C)) (x : C _⦋0⦌)
    (hSmall : ∀ i y,
      IsEssentiallySmallSpace.{w} (HigherToposTheory.rightMappingSpace (endpoint (s i) 0) y))
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c) :
    Nonempty (LocalAttachmentTower.{u,w} (J := J) s x) := by
  let P (j : J) (q : nerve (Set.Iic j) ⟶ C) (next : nerve (Set.Iic (Order.succ j)) ⟶ C) :=
    ∀ hj : ¬ IsMax j, IsLocalAttachmentRoundEdge.{u,w} s
      (SSet.yonedaEquiv (stagePoint j ≫ q)) (successorEdge j hj ≫ next)
  have hStep (j : J) (hj : ¬ IsMax j) (q : nerve (Set.Iic j) ⟶ C) :
      ∃ next, restrict (Order.le_succ j) next = q ∧ P j q next := by
    let y := SSet.yonedaEquiv (stagePoint j ≫ q)
    have hy : stagePoint j ≫ q = SSet.const y :=
      (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero y)
    obtain ⟨a, ha, ⟨R⟩⟩ := exists_local_attachment_round s y (fun i ↦ hSmall i y) hColim
    obtain ⟨next, hnext, heq⟩ :=
      exists_extend_successor j hj q R.terminalEdge
        (R.terminalEdge_source.trans hy.symm)
    exact ⟨next, hnext, fun _ ↦ ⟨a, ha, R, heq.symm⟩⟩
  obtain ⟨D, hD, hSteps, hLimits⟩ :=
    exists_continuous (SSet.const x) P hStep
      (fun j _ ↦ hColim _ (ContinuousOrdinalDiagrams.small_nerve (Set.Iio j)))
  exact ⟨⟨D, hD, fun j hj ↦ hSteps j hj _, hLimits⟩⟩

/-- The original regular ordinal, with the terminal colimit stage adjoined.
The lift keeps the nerve in the ambient simplicial universe. -/
abbrev RegularAttachmentStages (κ : Cardinal.{w}) :=
  WithTop (ULift.{u} κ.ord.ToType)

private def regularStageIndex (κ : Cardinal.{w}) :
    Set.Iio (⊤ : RegularAttachmentStages.{u,w} κ) ≃o κ.ord.ToType where
  toFun j := (WithTop.untop j.val j.2.ne).down
  invFun k := ⟨(ULift.up k : ULift.{u} κ.ord.ToType), WithTop.coe_lt_top _⟩
  left_inv j := Subtype.ext (WithTop.coe_untop _ _)
  right_inv k := rfl
  map_rel_iff' := by
    intro j k
    change (WithTop.untop j.val j.2.ne : ULift.{u} κ.ord.ToType) ≤ WithTop.untop k.val k.2.ne ↔
      j.val ≤ k.val
    rw [← WithTop.coe_le_coe, WithTop.coe_untop, WithTop.coe_untop]

/-- Regularity gives the actual strict terminal segment its required
filteredness at the small rank, even in the larger simplicial universe. -/
theorem isKappaFiltered_regularAttachmentStages {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (Set.Iio (⊤ : RegularAttachmentStages.{u,w} κ))) κ := by
  apply (isKappaFiltered_nerve_iff hκ).2
  intro S hS
  let e := regularStageIndex.{u,w} κ
  have hImage : HasCardinalLT (e '' S : Set κ.ord.ToType) κ := by
    apply hS.of_surjective (fun j : S ↦ (⟨e j.val, ⟨j.val, j.2, rfl⟩⟩ : e '' S))
    rintro ⟨_, j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  have hBound : ∃ k : κ.ord.ToType, ∀ l ∈ (e '' S : Set κ.ord.ToType), l ≤ k := by
    by_contra! h
    have hc : _root_.IsCofinal (e '' S : Set κ.ord.ToType) :=
      fun k ↦ let ⟨l, hl, hkl⟩ := h k; ⟨l, hl, hkl.le⟩
    have hcof := Order.cof_le hc
    rw [Ordinal.cof_toType, hκ.cof_ord] at hcof
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hImage).not_ge hcof
  obtain ⟨k, hk⟩ := hBound
  refine ⟨e.symm k, fun j hj ↦ e.le_iff_le.1 ?_⟩
  rw [e.apply_symm_apply]
  exact hk (e j) ⟨j, hj, rfl⟩

/-- The bottom of the well-order of attachment stages. -/
@[instance_reducible]
def regularAttachmentBot (κ : Cardinal.{w}) : OrderBot (RegularAttachmentStages.{u,w} κ) :=
  WellFoundedLT.toOrderBot _

/-- At the regular rank, the last stage of the actual outer tower is a
colimit of the actual small filtered diagram of earlier rounds. -/
theorem exists_regular_local_attachment_tower {C : SSet.{max u w}} [C.Quasicategory]
    {I : Type (max u w)} [Small.{w} I] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (s : I → ((Δ[1] : SSet.{max u w}) ⟶ C)) (x : C _⦋0⦌)
    (hSmall : ∀ i y,
      IsEssentiallySmallSpace.{w} (HigherToposTheory.rightMappingSpace (endpoint (s i) 0) y))
    (hColim : ∀ (K : SSet.{max u w}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c) :
    letI := regularAttachmentBot.{u,w} κ
    letI : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∃ D : LocalAttachmentTower.{max u w,w} (J := RegularAttachmentStages.{u,w} κ) s x,
      IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D.diagram) := by
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  let : Small.{w} (RegularAttachmentStages.{u,w} κ) :=
    Small.mk' (Equiv.optionCongr (Equiv.ulift : ULift.{u} κ.ord.ToType ≃ κ.ord.ToType))
  obtain ⟨D⟩ := exists_local_attachment_tower (J := RegularAttachmentStages.{u,w} κ)
    s x hSmall hColim
  let : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType (ne_of_gt
    (Cardinal.aleph0_pos.trans_le hκ.aleph0_le))
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let : NoMaxOrder (ULift.{u} κ.ord.ToType) :=
    ⟨fun k ↦ let ⟨l, hl⟩ := exists_gt k.down; ⟨ULift.up l, hl⟩⟩
  have hTop : Order.IsSuccLimit (⊤ : RegularAttachmentStages.{u,w} κ) :=
    WithTop.isSuccLimit_top
  refine ⟨D, ?_⟩
  have hD := D.continuous ⊤ hTop
  rwa [restrict_refl] at hD

/-- A map from a compact source to the terminal colimit factors along the
actual leg from a strictly earlier stage. The original map is the long edge
of the resulting triangle. -/
theorem exists_compact_factor_at_regular_attachment_stage
    {C : SSet.{max u w}} [C.Quasicategory] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (D : nerve (Set.Iic (⊤ : RegularAttachmentStages.{u,w} κ)) ⟶ C)
    (hD : IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D))
    {x : C _⦋0⦌} (hx : IsKappaCompactObject.{max u w,w,w} κ x)
    (g : C.Edge x (SSet.yonedaEquiv (stagePoint (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D))) :
    ∃ (j : Set.Iio (⊤ : RegularAttachmentStages.{u,w} κ)) (t : (Δ[2] : SSet.{max u w}) ⟶ C),
      stdSimplex.δ (0 : Fin 3) ≫ t = segmentEdge j.2.le ≫ D ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm g.edge := by
  let J := RegularAttachmentStages.{u,w} κ
  let K := nerve (Set.Iio (⊤ : J))
  let q := (prefixCone (⊤ : J)).hom ≫ D
  let y := SSet.yonedaEquiv (stagePoint (⊤ : J) ≫ D)
  let : Small.{w} J :=
    Small.mk' (Equiv.optionCongr (Equiv.ulift : ULift.{u} κ.ord.ToType ≃ κ.ord.ToType))
  let : FunctorToTypes.Small.{w} K := ContinuousOrdinalDiagrams.small_nerve (Set.Iio (⊤ : J))
  have hy : simplicialRightConePoint.app K ≫ q = SSet.const y := by
    change simplicialRightConePoint.app K ≫ ((prefixCone (⊤ : J)).hom ≫ D) = _
    rw [← Category.assoc]
    change stagePoint (⊤ : J) ≫ D = SSet.const y
    rw [← SSet.yonedaEquiv_symm_zero, show y = SSet.yonedaEquiv (stagePoint (⊤ : J) ≫ D) from rfl,
      Equiv.symm_apply_apply]
  obtain ⟨k, t, ht₀, ht₁⟩ := hx.exists_triangle_along_filteredConeLeg
    (isKappaFiltered_regularAttachmentStages.{u,w} hκ) q hD hy g
  refine ⟨nerveEquiv k, t, ?_, ht₁⟩
  have h := congrArg (· ≫ D) (prefixCone_leg (⊤ : J) (nerveEquiv k))
  rw [Equiv.symm_apply_apply] at h
  exact ht₀.trans (by simpa only [q, Category.assoc] using h)

/-- At the terminal colimit of the regular tower, every map from the
compact source of a generator extends across that generator, with the
given map as the long edge of an actual triangle. -/
theorem exists_terminal_attachment_extension
    {C : SSet.{max u w}} [C.Quasicategory] {I : Type (max u w)}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (s : I → ((Δ[1] : SSet.{max u w}) ⟶ C)) (x : C _⦋0⦌)
    (hs : ∀ i, IsKappaCompactObject.{max u w,w,w} κ (endpoint (s i) 0)) :
    letI := regularAttachmentBot.{u,w} κ
    letI : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∀ (D : LocalAttachmentTower.{max u w,w} (J := RegularAttachmentStages.{u,w} κ) s x),
      IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D.diagram) →
      ∀ (i : I) (g : C.Edge (endpoint (s i) 0)
        (SSet.yonedaEquiv (stagePoint (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram))),
      ∃ b : (Δ[1] : SSet.{max u w}) ⟶ C, IsCompositeTriangle (s i) b (SSet.yonedaEquiv.symm g.edge) := by
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  intro D hD i g
  let J := RegularAttachmentStages.{u,w} κ
  obtain ⟨j, t, ht₀, ht₁⟩ := exists_compact_factor_at_regular_attachment_stage hκ D.diagram hD (hs i) g
  let p := stdSimplex.δ (2 : Fin 3) ≫ t
  let leg := segmentEdge j.2.le ≫ D.diagram
  let y := SSet.yonedaEquiv (stagePoint j.val ≫ restrict j.2.le D.diagram)
  let r := SSet.yonedaEquiv.symm g.edge
  have hOriginal : IsCompositeTriangle p leg r := ⟨t, rfl, ht₀, ht₁⟩
  have hp₀ : stdSimplex.δ (1 : Fin 2) ≫ p = SSet.const (endpoint (s i) 0) := by
    rw [hOriginal.source_eq, g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hp₁ : stdSimplex.δ (0 : Fin 2) ≫ p = SSet.const y := by
    rw [hOriginal.middle_eq, show leg = segmentEdge j.2.le ≫ D.diagram from rfl, segmentEdge_source]
    rw [← SSet.yonedaEquiv_symm_zero, show y = SSet.yonedaEquiv
      (stagePoint j.val ≫ restrict j.2.le D.diagram) from rfl, Equiv.symm_apply_apply]
  let a₀ := typedEdgeOfFaces p hp₀ hp₁
  obtain ⟨a, ha, R, hR⟩ := D.successor j.val j.2
  let req : AttachmentRequests s y := ⟨i, HomotopyCategory.homMk a₀⟩
  obtain ⟨b, d, hF, hA⟩ := R.exists_extension req
  let j' : Order.succ j.val ≤ (⊤ : J) := Order.succ_le_of_lt j.2
  let m := not_isMax_iff.2 ⟨(⊤ : J), j.2⟩
  let step := successorEdge j.val m ≫ restrict j' D.diagram
  let leg' := segmentEdge j' ≫ D.diagram
  have hStep :
      IsCompositeTriangle p step d := by
    have h := hA.replace_left (ha req).symm (a' := a₀)
    rw [show SSet.yonedaEquiv.symm a₀.edge = p from Equiv.symm_apply_apply _ _, hR] at h
    exact h
  have hOrdinal : IsCompositeTriangle step leg' leg := by
    simpa only [IsCompositeTriangle, step, leg', leg, successorEdge_eq_segmentEdge] using
      exists_segment_triangle (Order.le_succ j.val) j' D.diagram
  have hdLeg := hStep.target_eq.symm.trans hOrdinal.middle_eq
  obtain ⟨td, hd₂, hd₀⟩ := exists_triangle d leg' hdLeg
  let d' := stdSimplex.δ (1 : Fin 3) ≫ td
  have hd' : IsCompositeTriangle d leg' d' := ⟨td, hd₂, hd₀, rfl⟩
  obtain ⟨tb, hb₂, hb₀⟩ := exists_triangle b leg' (hF.target_eq.trans hdLeg)
  let b' := stdSimplex.δ (1 : Fin 3) ≫ tb
  have hB : IsCompositeTriangle b leg' b' := ⟨tb, hb₂, hb₀, rfl⟩
  have hF' := hF.assoc hd' hB
  have hA' := hStep.assoc hd' hOrdinal
  have heq := hA'.compare_long hOriginal
  have hEnd : endpoint b' 1 = endpoint leg 1 := by
    have h := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) (hF'.target_eq.trans hA'.target_eq.symm)
    rw [delta_zero_comp_eq_const_edgeTarget, delta_zero_comp_eq_const_edgeTarget,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  exact ⟨b', hF'.assoc heq (hEnd ▸ IsCompositeTriangle.id_right b')⟩

/-- The terminal extension triangles give surjectivity on the homotopy
classes of maps to that same terminal vertex. -/
theorem surjective_terminal_precomposition
    {C : SSet.{max u w}} [C.Quasicategory] {I : Type (max u w)}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (s : I → ((Δ[1] : SSet.{max u w}) ⟶ C)) (x : C _⦋0⦌)
    (hs : ∀ i, IsKappaCompactObject.{max u w,w,w} κ (endpoint (s i) 0)) :
    letI := regularAttachmentBot.{u,w} κ
    letI : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∀ (D : LocalAttachmentTower.{max u w,w} (J := RegularAttachmentStages.{u,w} κ) s x),
      IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D.diagram) →
      ∀ i, Function.Surjective (fun b : HomotopyCategory.mk (endpoint (s i) 1) ⟶
          HomotopyCategory.mk (SSet.yonedaEquiv
            (stagePoint (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram)) ↦
        HomotopyCategory.homMk (originalTypedEdge (s i)) ≫ b) := by
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  intro D hD i a
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom a
  obtain ⟨b, hb⟩ := exists_terminal_attachment_extension hκ s x hs D hD i g
  let z := SSet.yonedaEquiv (stagePoint (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram)
  have hb₀ : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const (endpoint (s i) 1) := by
    rw [← hb.middle_eq, delta_zero_comp_eq_const_edgeTarget]
  have hb₁ : stdSimplex.δ (0 : Fin 2) ≫ b = SSet.const z := by
    rw [hb.target_eq, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rfl
  let e := typedEdgeOfFaces b hb₀ hb₁
  refine ⟨HomotopyCategory.homMk e, ?_⟩
  have h := homMk_comp_of_compositeTriangle
    (f := originalTypedEdge (s i)) (g := e) (h := g) ?_
  · exact h.trans hg
  · change IsCompositeTriangle (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (s i)))
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv b)) (SSet.yonedaEquiv.symm g.edge)
    simpa only [Equiv.symm_apply_apply] using hb

end AttachmentRound

private theorem exists_cartesianSquareOverPushout {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (A F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hFA : arrowAt F (stdSimplex.obj₀Equiv.symm 1) =
      arrowAt A (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation T ∧ T ≫ arrowEndpoint C 1 = uncurry A ∧
        SSet.ι₁ ≫ T = arrowTranspose F := by
  let p := arrowEndpoint C 1
  have hCart : IsCartesianTransformation (arrowTranspose F) := by
    apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro e
    rcases stdSimplex_one_edge_cases e with he | rfl
    · exact hp.isCartesianEdge_comp_of_apply_eq e he _
    · rw [Category.id_comp]
      exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
        ((isLimitDiagram_arrowCoherentSquare_transpose _).2 hF)
  have hEdge : arrowTranspose F ≫ p = SSet.ι₁ ≫ uncurry A := by
    rw [← arrowAt_transpose (arrowTranspose F) 1, arrowTranspose_involutive, hFA,
      ← curry_uncurry A, arrowAt_curry]
    rfl
  have hi : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map (SSet.ι₁ (X := (Δ[1] : SSet.{u})))) :=
    MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
      (rightAnodyneExtensions_terminalCylinderEndpoint _)
  have hLift := MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hi
  let top : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⟶ MarkedSSet.natural p hp :=
    ⟨arrowTranspose F, fun {e} _ ↦ (isCartesianTransformation_iff_cartesianEdges _).1 hCart e⟩
  let sq : CommSq top (MarkedSSet.sharp.map SSet.ι₁) (MarkedSSet.naturalHom p hp)
      (MarkedSSet.sharp.map (uncurry A)) := ⟨MarkedSSet.hom_ext hEdge⟩
  let T := sq.lift.hom
  refine ⟨T, (isCartesianTransformation_iff_cartesianEdges _).2 (fun e ↦ sq.lift.map_mem (e := e) trivial),
    congrArg MarkedSSet.Hom.hom sq.fac_right, congrArg MarkedSSet.Hom.hom sq.fac_left⟩

/-- HTT 6.2.1.2, assertion `(*′)`. If every pullback of the initial edge of a
pushout square lies in a strongly saturated class, the same holds for its
pushout. The Cartesian cube extends the transpose of the supplied pullback
square along the terminal row of the original pushout. -/
theorem pullback_of_pushout_mem {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (hU : HasUniversalColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hColim : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    {A F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hA : IsColimitDiagram (arrowCoherentPushoutSquare A))
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hFA : arrowAt F (stdSimplex.obj₀Equiv.symm 1) =
      arrowAt A (stdSimplex.obj₀Equiv.symm 1))
    (hBase : IsClosedUnderPullbacksFrom (fun _ ↦ True) S (arrowAt A (stdSimplex.obj₀Equiv.symm 0))) :
    arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ S := by
  obtain ⟨T, hT, hT₁, hTF⟩ := exists_cartesianSquareOverPushout hU.1 A F hF hFA
  let A' := curry (T ≫ arrowEndpoint C 0)
  have hA' : IsColimitDiagram (arrowCoherentPushoutSquare A') := by
    have hChart (i : Fin 2) :
        arrowCoherentPushoutSquare (curry (T ≫ arrowEndpoint C i)) =
          (pushoutChart.hom ≫ T) ≫ arrowEndpoint C i := by
      rw [← pushoutChart_uncurry, uncurry_curry, Category.assoc]
    change IsColimitDiagram (arrowCoherentPushoutSquare (curry (T ≫ arrowEndpoint C 0)))
    rw [hChart]
    apply (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU
    · intro e
      rw [← Category.assoc]
      exact hT (e ≫ pushoutChart.hom)
    · rw [Category.assoc, hT₁, pushoutChart_uncurry]
      exact hA
  let G := arrowTranspose (SSet.ι₀ ≫ T)
  have hG : IsLimitDiagram (arrowCoherentSquare G) :=
    (isLimitDiagram_arrowCoherentSquare_transpose _).2 (hT SSet.ι₀)
  have hG₁ : arrowAt G (stdSimplex.obj₀Equiv.symm 1) = arrowAt A (stdSimplex.obj₀Equiv.symm 0) := by
    rw [show G = arrowTranspose (SSet.ι₀ ≫ T) from rfl, arrowAt_transpose, Category.assoc,
      hT₁, ← curry_uncurry A, arrowAt_curry]
    rfl
  have hGA' : arrowAt G (stdSimplex.obj₀Equiv.symm 0) = arrowAt A' (stdSimplex.obj₀Equiv.symm 0) := by
    rw [show G = arrowTranspose (SSet.ι₀ ≫ T) from rfl, arrowAt_transpose, Category.assoc,
      show A' = curry (T ≫ arrowEndpoint C 0) from rfl, arrowAt_curry]
    rfl
  have hA'₀ : arrowAt A' (stdSimplex.obj₀Equiv.symm 0) ∈ S :=
    hGA' ▸ hBase G hG hG₁ trivial
  have hA'₁ : arrowAt A' (stdSimplex.obj₀Equiv.symm 1) =
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) := by
    rw [show A' = curry (T ≫ arrowEndpoint C 0) from rfl, arrowAt_curry]
    change SSet.ι₁ ≫ T ≫ arrowEndpoint C 0 = _
    rw [← Category.assoc, hTF, ← arrowAt_transpose, arrowTranspose_involutive]
  exact hA'₁ ▸ hS.pushout hA' hA'₀

/-- The coherent square from the source identity to the original edge. -/
def selfPullbackComparison {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (HigherToposTheory.minEdge ≫ f)

private theorem selfPullbackComparison_end {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (i : Fin 2) : selfPullbackComparison f ≫ arrowEndpoint C i =
      if i = 0 then SSet.const (endpoint f 0) else f := by
  have h : leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ HigherToposTheory.minEdge =
      if i = 0 then SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) else 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro k
    fin_cases i <;> fin_cases k <;> rfl
  rw [selfPullbackComparison, curry_arrowEndpoint, ← Category.assoc, h]
  fin_cases i
  · change SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ f = SSet.const (endpoint f 0)
    rw [SSet.const_comp]
  · change 𝟙 _ ≫ f = f
    exact Category.id_comp _

private theorem selfPullbackComparison_arrow {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowAt (selfPullbackComparison f) (stdSimplex.obj₀Equiv.symm 1) = f := by
  have h : SSet.ι₁ ≫ HigherToposTheory.minEdge = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [selfPullbackComparison, arrowAt_curry]
  change SSet.ι₁ ≫ HigherToposTheory.minEdge ≫ f = f
  rw [← Category.assoc, h, Category.id_comp]

/-- The diagonal comparison in the actual self-pullback of `f`. The triangle
compares the canonical square from the identity of the source of `f` to `f`
with the supplied pullback square, over the degenerate triangle on `f`. -/
@[expose] def IsDiagonal {C : SSet.{u}} (f d : (Δ[1] : SSet.{u}) ⟶ C)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : Prop :=
  IsLimitDiagram (arrowCoherentSquare F) ∧
    arrowAt F (stdSimplex.obj₀Equiv.symm 1) = f ∧ F ≫ arrowEndpoint C 1 = f ∧
    ∃ t : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      stdSimplex.δ (0 : Fin 3) ≫ t = F ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = selfPullbackComparison f ∧
      t ≫ arrowEndpoint C 1 = stdSimplex.σ 0 ≫ f ∧
      stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint C 0 = d

/-- A self-pullback square of the original edge admits the diagonal comparison,
by the Cartesian lifting property of its supplied square. -/
theorem exists_diagonal {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hf : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = f)
    (hBase : F ≫ arrowEndpoint C 1 = f) :
    ∃ d, IsDiagonal f d F := by
  have hv : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
      stdSimplex.obj₀Equiv.symm 1 := yonedaEquiv_endpointFace.{u} 0
  have hVert : stdSimplex.δ (0 : Fin 2) ≫ F =
      stdSimplex.δ (0 : Fin 2) ≫ selfPullbackComparison f := by
    apply SSet.yonedaEquiv.injective
    apply (Function.LeftInverse.injective arrowVertex_edgeOfArrowVertex)
    rw [← arrowAt_comp_vertex, ← arrowAt_comp_vertex, hv, hf, selfPullbackComparison_arrow]
  have hE : selfPullbackComparison f ≫ arrowEndpoint C 1 = f := by
    rw [selfPullbackComparison_end, ite_eq_right (by decide)]
  obtain ⟨t, ht₀, ht₁, ht⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1)
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF) hVert (hBase.trans hE.symm)
  exact ⟨_, hF, hf, hBase, t, ht₀, ht₁, by rw [ht, hE], rfl⟩

private theorem diagonal_splitTriangle {C : SSet.{u}} {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (hd : IsDiagonal f d F) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ t = d ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = F ≫ arrowEndpoint C 0 ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = SSet.const (endpoint f 0) := by
  obtain ⟨_, _, _, t, ht₀, ht₁, _, ht₂⟩ := hd
  refine ⟨t ≫ arrowEndpoint C 0, ht₂, ?_, ?_⟩
  · rw [← Category.assoc, ht₀]
  · rw [← Category.assoc, ht₁, selfPullbackComparison_end, ite_eq_left rfl]

/-- The original diagonal of a map in a pullback-stable strongly saturated
class also belongs to the class. The applicable projection is itself the
pullback of the original edge, by transposing its self-pullback square. -/
theorem diagonal_mem {C : SSet.{u}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsStronglySaturated.{u,w} S) (hPb : IsPullbackStableArrowClass S)
    {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hd : IsDiagonal f d F) (hf : f ∈ S) (hInit : HasInitialObject C) : d ∈ S := by
  have hproj : F ≫ arrowEndpoint C 0 ∈ S := by
    rw [← arrowAt_transpose F 0, arrowAt_eq_arrowVertexEquiv]
    have hF : IsLimitDiagram (arrowCoherentSquare (arrowTranspose F)) :=
      (isLimitDiagram_arrowCoherentSquare_transpose F).2 hd.1
    apply hPb _ hF
    have hv : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 1 := yonedaEquiv_endpointFace.{u} 0
    rw [SSet.yonedaEquiv_comp, hv, ← arrowAt_eq_arrowVertexEquiv, arrowAt_transpose, hd.2.2.1]
    exact hf
  obtain ⟨t, hd', hp', hi'⟩ := diagonal_splitTriangle hd
  exact hd' ▸ (hS.twoOfThree t).2.2 (hp'.symm ▸ hproj)
    (hi'.symm ▸ identity_mem hS hInit (endpoint f 0))

private theorem mem_of_diagonal_of_pullbackEdge_mem {C : SSet.{u}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (twoOfThree : ∀ t : (Δ[2] : SSet.{u}) ⟶ C,
      (stdSimplex.δ 2 ≫ t ∈ S → stdSimplex.δ 0 ≫ t ∈ S → stdSimplex.δ 1 ≫ t ∈ S) ∧
      (stdSimplex.δ 0 ≫ t ∈ S → stdSimplex.δ 1 ≫ t ∈ S → stdSimplex.δ 2 ≫ t ∈ S))
    {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hd : IsDiagonal f d F) (hi : SSet.const (endpoint f 0) ∈ S)
    (hProj : arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ S) : d ∈ S := by
  obtain ⟨_, _, _, t, ht₀, ht₁, hp, ht₂⟩ := hd
  let l := stdSimplex.δ (2 : Fin 3) ≫ t
  let s := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry l
  let t₀ := squareTriangle.{u} 0 ≫ s
  let t₁ := squareTriangle.{u} 1 ≫ s
  have hFace₀ : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro k
    fin_cases k <;> rfl
  have hFace₁ : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 1 =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro k
    fin_cases k <;> rfl
  have hFace₂ : stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 = SSet.ι₁ := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro k
    fin_cases k <;> rfl
  have hFace₃ : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 = SSet.ι₀ := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro k
    fin_cases k <;> rfl
  have hVertical (i : Fin 2) :
      leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ s =
        arrowAt l (stdSimplex.obj₀Equiv.symm i) := by
    rw [← curry_arrowEndpoint, show curry s = arrowTranspose l from rfl,
      ← arrowAt_transpose, arrowTranspose_involutive]
  have hLeft : arrowAt l (stdSimplex.obj₀Equiv.symm 0) = SSet.const (endpoint f 0) := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ l =
        stdSimplex.δ (1 : Fin 2) ≫ selfPullbackComparison f := by
      rw [← ht₁]
      dsimp only [l]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
    have hv : SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 0 := yonedaEquiv_endpointFace.{u} 1
    rw [← hv, arrowAt_comp_vertex, h, ← arrowAt_comp_vertex, hv, selfPullbackComparison, arrowAt_curry]
    have hMin : SSet.ι₀ ≫ HigherToposTheory.minEdge =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    change SSet.ι₀ ≫ (HigherToposTheory.minEdge ≫ f) = _
    rw [← Category.assoc, hMin, SSet.const_comp]
  have hRight : arrowAt l (stdSimplex.obj₀Equiv.symm 1) =
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ l =
        stdSimplex.δ (1 : Fin 2) ≫ F := by
      rw [← ht₀]
      dsimp only [l]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
    have hv₀ : SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 0 := yonedaEquiv_endpointFace.{u} 1
    have hv₁ : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 1 := yonedaEquiv_endpointFace.{u} 0
    rw [← hv₁, arrowAt_comp_vertex, h, ← arrowAt_comp_vertex, hv₀]
  have hUpper : stdSimplex.δ (0 : Fin 3) ≫ t₀ = SSet.const (endpoint f 0) := by
    change stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 ≫ s = _
    rw [← Category.assoc, hFace₂]
    dsimp only [s]
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    change stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint C 1 = _
    rw [hp, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero]
    have hconst : stdSimplex.σ.{u} (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [hconst, SSet.const_comp]
  have hLower : stdSimplex.δ (2 : Fin 3) ≫ t₁ = d := by
    change stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 ≫ s = d
    rw [← Category.assoc, hFace₃]
    dsimp only [s]
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact ht₂
  have hm : stdSimplex.δ (1 : Fin 3) ≫ t₀ ∈ S := by
    apply (twoOfThree t₀).1 _ (hUpper.symm ▸ hi)
    change stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 ≫ s ∈ S
    rw [← Category.assoc, hFace₀, hVertical, hLeft]
    exact hi
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ t₀ = stdSimplex.δ (1 : Fin 3) ≫ t₁ := by
    change stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 0 ≫ s =
      stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 1 ≫ s
    simpa only [Category.assoc] using
      congrArg (· ≫ s) ((triangle_diagonal 0).trans (triangle_diagonal 1).symm)
  have hr : stdSimplex.δ (0 : Fin 3) ≫ t₁ ∈ S := by
    change stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 1 ≫ s ∈ S
    rw [← Category.assoc, hFace₁, hVertical, hRight]
    exact hProj
  exact hLower ▸ (twoOfThree t₁).2 hr (hDiag ▸ hm)


private theorem edgeOp_postcomp {C D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (g : C ⟶ D) :
    edgeOp (f ≫ g) = edgeOp f ≫ SSet.opFunctor.map g := by
  rw [edgeOp, edgeOp, SSet.opFunctor.map_comp, Category.assoc]

private def edgeUnop {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C.op) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  edgeOp f ≫ (SSet.opEquivalence.counitIso.app C).hom

private theorem edgeOp_edgeUnop {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C.op) :
    edgeOp (edgeUnop f) = f := by
  rw [edgeUnop, edgeOp_postcomp]
  have h : SSet.opFunctor.map (SSet.opEquivalence.counitIso.app C).hom =
      (SSet.opEquivalence.counitIso.app C.op).hom := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [h]
  exact edgeOp_edgeOp f

private theorem edgeOp_const {C : SSet.{u}} (x : C _⦋0⦌) :
    edgeOp (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) = SSet.const (SSet.opObjEquiv.symm x) := by
  let a := stdSimplex.isTerminalObj₀.{u}.from (Δ[1] : SSet.{u})
  have ha : a ≫ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) = SSet.const x := SSet.comp_const _ _
  rw [← ha, edgeOp_postcomp]
  have hEq : edgeOp a = a ≫ (SSet.stdSimplex.opIso ⦋0⦌).inv := by
    apply (cancel_mono (SSet.stdSimplex.opIso ⦋0⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hEq, Category.assoc, opPointIso_inv_comp_const, SSet.comp_const]

private theorem oppositeSquare_arrowAt {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    arrowAt (edgeOp F ≫ (arrowOpIso C).hom) (stdSimplex.obj₀Equiv.symm i.rev) =
      edgeOp (arrowAt F (stdSimplex.obj₀Equiv.symm i)) := by
  fin_cases i
  · change edgeOfArrowVertex ((arrowOpIso C).hom.app (op ⦋0⦌) (edgeTarget (edgeOp F))) =
      edgeOp (edgeOfArrowVertex (edgeSource F))
    rw [edgeOp_target, oppositeArrow_atPoint]
  · change edgeOfArrowVertex ((arrowOpIso C).hom.app (op ⦋0⦌) (edgeSource (edgeOp F))) =
      edgeOp (edgeOfArrowVertex (edgeTarget F))
    rw [edgeOp_source, oppositeArrow_atPoint]

private theorem oppositeSquare_endpoint {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (edgeOp F ≫ (arrowOpIso C).hom) ≫ arrowEndpoint C.op 1 =
      edgeOp (F ≫ arrowEndpoint C 0) := by
  rw [Category.assoc, show (arrowOpIso C).hom ≫ arrowEndpoint C.op 1 =
    SSet.opFunctor.map (arrowEndpoint C 0) from SliceAdjunction.arrowOp_end 0, edgeOp_postcomp]

/-- The codiagonal in an actual self-pushout, using the exact opposite
comparison of the supplied square and the two original edges. -/
def IsCodiagonal {C : SSet.{u}} (f d : (Δ[1] : SSet.{u}) ⟶ C)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : Prop :=
  IsDiagonal (edgeOp f) (edgeOp d) (edgeOp F ≫ (arrowOpIso C).hom)

theorem exists_codiagonal {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hf : arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f)
    (hBase : F ≫ arrowEndpoint C 0 = f) :
    ∃ d, IsCodiagonal f d F := by
  let : C.op.Quasicategory := quasicategory_op
  have hp := (isColimitDiagram_arrowCoherentPushoutSquare_iff_isLimitDiagram_op F).1 hF
  have hh : arrowAt (edgeOp F ≫ (arrowOpIso C).hom) (stdSimplex.obj₀Equiv.symm 1) = edgeOp f := by
    rw [show (1 : Fin 2) = (0 : Fin 2).rev from rfl, oppositeSquare_arrowAt, hf]
  obtain ⟨d, hd⟩ := exists_diagonal hp hh (by rw [oppositeSquare_endpoint, hBase])
  refine ⟨edgeUnop d, ?_⟩
  unfold IsCodiagonal
  rwa [edgeOp_edgeUnop]

private abbrev representedLift := SSet.uliftFunctor.{u + 1, u}

private def representedSquareMap {C : SSet.{u}} (z : C _⦋0⦌) :
    representedLift.obj ((ihom (Δ[1] : SSet.{u})).obj C.op) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  liftedStdExp ⦋1⦌ C.op ≫ (ihom (Δ[1] : SSet.{u + 1})).map (representedBy z)

private theorem representedSquareMap_endpoint {C : SSet.{u}} (z : C _⦋0⦌) (i : Fin 2) :
    representedSquareMap z ≫ arrowEndpoint spaces.{u} i =
      representedLift.map (arrowEndpoint C.op i) ≫ representedBy z := by
  change (liftedStdExp ⦋1⦌ C.op ≫ _) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) _ = _
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, LocalEquivalences.liftedArrow_eval]

private theorem representedSquareMap_diagram {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op}
    (hF : IsLimitDiagram (arrowCoherentSquare F)) :
    IsLimitDiagram (arrowCoherentSquare (uliftStdMapEquiv ⦋1⦌ _ F ≫ representedSquareMap z)) := by
  let G := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C.op
  have h : arrowCoherentSquare (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (representedBy z)) =
      arrowCoherentSquare G ≫ representedBy z := by
    rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, uncurry_natural_right]
    simp only [Category.assoc]
  rw [representedSquareMap, ← Category.assoc]
  change IsLimitDiagram (arrowCoherentSquare (G ≫ _))
  rw [h]
  dsimp only [G]
  rw [LocalEquivalences.liftedArrow_square]
  let e := (uliftHornIso.{u, u + 1} 2 2).symm
  change IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom) ≫
    (printedYonedaLiftedConeIso _).inv ≫ representedLift.map (arrowCoherentSquare F) ≫ representedBy z)
  exact (isLimitDiagram_iff_of_iso_left e _).2 (LocalEquivalences.representedBy_limit z hF)

private theorem representedSquareMap_at {C : SSet.{u}} (z : C _⦋0⦌)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op)
    (i : Fin 2) :
    arrowAt (uliftStdMapEquiv ⦋1⦌ _ F ≫ representedSquareMap z)
        (stdSimplex.obj₀Equiv.symm i) =
      uliftStdMapEquiv ⦋1⦌ C.op (arrowAt F (stdSimplex.obj₀Equiv.symm i)) ≫ representedBy z := by
  have hv : (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      ULift.up (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    rw [uliftStdMapEquiv_apply]
    fin_cases i <;> rfl
  change edgeOfArrowVertex (((ihom (Δ[1] : SSet.{u + 1})).map (representedBy z)).app (op ⦋0⦌)
    ((liftedStdExp.{u, u + 1} ⦋1⦌ C.op).app (op ⦋0⦌)
      ((uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))) = _
  rw [hv, LocalEquivalences.postcomp_arrow_vertex, LocalEquivalences.liftedArrow_atPoint]

private theorem liftedIntervalProduct_min :
    LocalEquivalences.liftedIntervalProduct.{u} ≫ representedLift.map HigherToposTheory.minEdge =
      HigherToposTheory.minEdge ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rcases x with ⟨a, b⟩
  change (representedLift.map HigherToposTheory.minEdge).app n
      ((Functor.LaxMonoidal.μ representedLift (Δ[1] : SSet.{u}) Δ[1]).app n
        ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app n a,
          (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app n b⟩) =
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app n (HigherToposTheory.minEdge.app n (a, b))
  rw [liftProduct_apply]
  rfl

private theorem representedSquareMap_selfPullback {C : SSet.{u}} (z : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C.op) :
    uliftStdMapEquiv ⦋1⦌ _ (selfPullbackComparison f) ≫ representedSquareMap z =
      selfPullbackComparison (uliftStdMapEquiv ⦋1⦌ _ f ≫ representedBy z) := by
  apply uncurry_injective
  rw [representedSquareMap, ← Category.assoc, uncurry_natural_right]
  have hF : uncurry (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (selfPullbackComparison f) ≫
      liftedStdExp.{u, u + 1} ⦋1⦌ C.op) =
      LocalEquivalences.liftedIntervalProduct.{u} ≫ representedLift.map (uncurry (selfPullbackComparison f)) := by
    simp only [uliftStdMapEquiv_apply, liftedStdExp, ← Category.assoc]
    rw [uncurry_pre_app, Category.assoc (uliftStdIso.{u, u + 1} ⦋1⦌).inv, uncurry_natural_left,
      uncurry_map_simplicialULiftExpComparison]
    simp only [LocalEquivalences.liftedIntervalProduct, tensorHom_def, Category.assoc]
  rw [hF]
  unfold selfPullbackComparison
  rw [uncurry_curry, uncurry_curry, Functor.map_comp, ← Category.assoc
    LocalEquivalences.liftedIntervalProduct, liftedIntervalProduct_min, uliftStdMapEquiv_apply]
  simp only [Category.assoc]

/-- The image of the original self-pushout square under the represented
presheaf in the reverse variance. -/
def representedCodiagonalSquare {C : SSet.{u}} (z : C _⦋0⦌)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  uliftStdMapEquiv ⦋1⦌ _ (edgeOp F ≫ (arrowOpIso C).hom) ≫ representedSquareMap z

/-- Contravariant representation sends the supplied self-pushout and its
actual codiagonal to a self-pullback and its actual diagonal in spaces. -/
theorem isDiagonal_representedEdge_of_isCodiagonal {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hd : IsCodiagonal f d F) :
    IsDiagonal (representedEdge z f) (representedEdge z d)
      (representedCodiagonalSquare z F) := by
  unfold representedCodiagonalSquare
  obtain ⟨hF, hf, hB, t, ht₀, ht₁, ht, ht₂⟩ := hd
  refine ⟨representedSquareMap_diagram z hF, ?_, ?_,
    uliftStdMapEquiv ⦋2⦌ _ t ≫ representedSquareMap z, ?_, ?_, ?_, ?_⟩
  · rw [representedSquareMap_at, hf]
    rfl
  · simp only [Category.assoc, representedSquareMap_endpoint, uliftStdMapEquiv_apply,
      ← Functor.map_comp_assoc, hB]
    rfl
  · have h : stdSimplex.δ (0 : Fin 3) ≫ uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ t =
        uliftStdMapEquiv ⦋1⦌ _ (stdSimplex.δ (0 : Fin 3) ≫ t) :=
      (uliftStdMapEquiv_pre (SimplexCategory.δ (0 : Fin 3)) t).symm
    rw [← Category.assoc, h, ht₀]
  · have h : stdSimplex.δ (1 : Fin 3) ≫ uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ t =
        uliftStdMapEquiv ⦋1⦌ _ (stdSimplex.δ (1 : Fin 3) ≫ t) :=
      (uliftStdMapEquiv_pre (SimplexCategory.δ (1 : Fin 3)) t).symm
    rw [← Category.assoc, h, ht₁, representedSquareMap_selfPullback]
    rfl
  · rw [Category.assoc, representedSquareMap_endpoint]
    have h : uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ t ≫ representedLift.map (arrowEndpoint C.op 1) =
        uliftStdMapEquiv ⦋2⦌ _ (t ≫ arrowEndpoint C.op 1) := by
      simp only [uliftStdMapEquiv_apply, Functor.map_comp, Category.assoc]
    have hσ : uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (stdSimplex.σ 0 ≫ edgeOp f) =
        stdSimplex.σ 0 ≫ uliftStdMapEquiv ⦋1⦌ _ (edgeOp f) :=
      uliftStdMapEquiv_pre (SimplexCategory.σ (0 : Fin 2)) (edgeOp f)
    rw [← Category.assoc, h, ht, hσ, Category.assoc]
    rfl
  · have h : stdSimplex.δ (2 : Fin 3) ≫ uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ t =
        uliftStdMapEquiv ⦋1⦌ _ (stdSimplex.δ (2 : Fin 3) ≫ t) :=
      (uliftStdMapEquiv_pre (SimplexCategory.δ (2 : Fin 3)) t).symm
    rw [Category.assoc]
    conv_lhs => rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), h]
    simp only [Category.assoc, representedSquareMap_endpoint, uliftStdMapEquiv_apply,
      ← Functor.map_comp_assoc, ht₂]
    rfl


private theorem opposite_triangle_face {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C.op)
    (i j : Fin 3) (hij : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ j) :
    stdSimplex.δ i ≫ ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map t ≫ (SSet.opEquivalence.counitIso.app C).hom) =
      edgeUnop (stdSimplex.δ j ≫ t) := by
  have h := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ i)
  rw [hij] at h
  change stdSimplex.map (SimplexCategory.δ i) ≫ (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map t ≫ (SSet.opEquivalence.counitIso.app C).hom =
    ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map (SimplexCategory.δ j) ≫ t)) ≫
      (SSet.opEquivalence.counitIso.app C).hom
  rw [← Category.assoc (stdSimplex.map (SimplexCategory.δ i)), h, SSet.opFunctor.map_comp]
  simp only [Category.assoc]

/-- The original codiagonal of an edge of a strongly saturated class belongs
to the class. Its opposite diagonal splits the projection opposite to the
actual pushout of the original edge. -/
theorem codiagonal_mem {C : SSet.{u}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsStronglySaturated.{u,w} S) {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hd : IsCodiagonal f d F) (hf : f ∈ S) (hInit : HasInitialObject C) : d ∈ S := by
  let S' : Set ((Δ[1] : SSet.{u}) ⟶ C.op) := {g | edgeUnop g ∈ S}
  have hop (g : (Δ[1] : SSet.{u}) ⟶ C) : edgeOp g ∈ S' ↔ g ∈ S := by
    change edgeOp (edgeOp g) ≫ (SSet.opEquivalence.counitIso.app C).hom ∈ S ↔ g ∈ S
    rw [show edgeOp (edgeOp g) ≫ (SSet.opEquivalence.counitIso.app C).hom = g from edgeOp_edgeOp g]
  apply (hop d).1
  refine mem_of_diagonal_of_pullbackEdge_mem (S := S') ?_ hd ?_ ?_
  · intro t
    let t' := (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map t ≫ (SSet.opEquivalence.counitIso.app C).hom
    have h₂ := opposite_triangle_face t 2 0 (by ext k; fin_cases k <;> rfl)
    have h₀ := opposite_triangle_face t 0 2 (by ext k; fin_cases k <;> rfl)
    have h₁ := opposite_triangle_face t 1 1 (by ext k; fin_cases k <;> rfl)
    change (edgeUnop (stdSimplex.δ 2 ≫ t) ∈ S → edgeUnop (stdSimplex.δ 0 ≫ t) ∈ S →
      edgeUnop (stdSimplex.δ 1 ≫ t) ∈ S) ∧
      (edgeUnop (stdSimplex.δ 0 ≫ t) ∈ S → edgeUnop (stdSimplex.δ 1 ≫ t) ∈ S →
      edgeUnop (stdSimplex.δ 2 ≫ t) ∈ S)
    rw [← h₂, ← h₀, ← h₁]
    exact ⟨fun h₂ h₀ ↦ (hS.twoOfThree t').1 h₀ h₂, (hS.twoOfThree t').2.1⟩
  · change SSet.const (edgeSource (edgeOp f)) ∈ S'
    rw [edgeOp_source, ← edgeOp_const]
    exact (hop _).2 (identity_mem hS hInit _)
  · rw [show (0 : Fin 2) = (1 : Fin 2).rev from rfl, oppositeSquare_arrowAt]
    apply (hop _).2
    have hF := (isColimitDiagram_arrowCoherentPushoutSquare_iff_isLimitDiagram_op F).2 hd.1
    have hh := hd.2.1
    rw [show (1 : Fin 2) = (0 : Fin 2).rev from rfl, oppositeSquare_arrowAt] at hh
    have hinj : Function.Injective (edgeOp (C := C)) := by
      intro a b h
      exact (edgeOp_edgeOp a).symm.trans
        ((congrArg (fun k ↦ edgeOp k ≫ (SSet.opEquivalence.counitIso.app C).hom) h).trans
          (edgeOp_edgeOp b))
    apply hS.pushout hF
    change arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ S
    rwa [hinj hh]


/-- Both ends of the given original edge are compact at the specified rank
and indexing universe. -/
@[expose] def HasCompactEndpoints {C : SSet.{u}} (κ : Cardinal.{v})
    (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∀ i : Fin 2, IsKappaCompactObject.{u,v,w} κ (endpoint f i)

/-- All four vertices of the actual square of arrows are compact. -/
@[expose] def HasCompactCorners {C : SSet.{u}} (κ : Cardinal.{v})
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : Prop :=
  ∀ i : Fin 2, HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm i))

private theorem diagonal_endpoints {C : SSet.{u}} {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (hd : IsDiagonal f d F) :
    endpoint d 0 = endpoint f 0 ∧
      endpoint d 1 = endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0 := by
  obtain ⟨t, h₂, h₀, h₁⟩ := diagonal_splitTriangle hd
  have hl : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hr : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  constructor
  · change edgeSource d = _
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← h₂,
      ← delta_one_comp_eq_const_edgeSource, ← Category.assoc, hl, Category.assoc, h₁, SSet.comp_const]
  · rw [arrowAt_endpoint]
    change edgeTarget d = edgeSource (F ≫ arrowEndpoint C 0)
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← h₂,
      ← delta_zero_comp_eq_const_edgeTarget, ← delta_one_comp_eq_const_edgeSource,
      ← Category.assoc, hr, Category.assoc, h₀]

private theorem diagonal_hasCompactEndpoints {C : SSet.{u}} {κ : Cardinal.{v}}
    {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hd : IsDiagonal f d F) (hf : HasCompactEndpoints.{u,v,w} κ f)
    (hF : HasCompactCorners.{u,v,w} κ F) : HasCompactEndpoints.{u,v,w} κ d := by
  have h := diagonal_endpoints hd
  intro i
  fin_cases i
  · exact h.1.symm ▸ hf 0
  · exact h.2.symm ▸ hF 0 0

private theorem codiagonal_hasCompactEndpoints {C : SSet.{u}} {κ : Cardinal.{v}}
    {f d : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hd : IsCodiagonal f d F) (hf : HasCompactEndpoints.{u,v,w} κ f)
    (hF : HasCompactCorners.{u,v,w} κ F) : HasCompactEndpoints.{u,v,w} κ d := by
  have h := diagonal_endpoints (show IsDiagonal (edgeOp f) (edgeOp d)
    (edgeOp F ≫ (arrowOpIso C).hom) from hd)
  have h₀ : endpoint d 0 = endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1 := by
    apply SSet.opObjEquiv.symm.injective
    change SSet.opObjEquiv.symm (edgeSource d) =
      SSet.opObjEquiv.symm (edgeTarget (arrowAt F (stdSimplex.obj₀Equiv.symm 1)))
    rw [← edgeOp_target d]
    change endpoint (edgeOp d) 1 = _
    rw [h.2, show (0 : Fin 2) = (1 : Fin 2).rev from rfl, oppositeSquare_arrowAt]
    exact edgeOp_source _
  have h₁ : endpoint d 1 = endpoint f 1 := by
    apply SSet.opObjEquiv.symm.injective
    change SSet.opObjEquiv.symm (edgeTarget d) = SSet.opObjEquiv.symm (edgeTarget f)
    rw [← edgeOp_source d, ← edgeOp_source f]
    exact h.1
  intro i
  fin_cases i
  · exact h₀.symm ▸ hF 1 1
  · exact h₁.symm ▸ hf 1

/-- The closure of the original generators under the four compact operations
in HTT 6.2.1.2(a)–(c). Each constructor takes the actual edge or square in the
ambient quasicategory. In the diagonal and codiagonal constructors the
witness records the compact corners of the defining square. -/
inductive CompactGenerators {C : SSet.{u}} (κ : Cardinal.{v})
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : ((Δ[1] : SSet.{u}) ⟶ C) → Prop where
  | generator : ∀ {f : (Δ[1] : SSet.{u}) ⟶ C}, f ∈ S →
      HasCompactEndpoints.{u,v,w} κ f → CompactGenerators κ S f
  /-- Base extension across an actual compact pushout. -/
  | ofPushout : ∀ {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
      IsColimitDiagram (arrowCoherentPushoutSquare F) → HasCompactCorners.{u,v,w} κ F →
      CompactGenerators κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) →
      CompactGenerators κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 1))
  /-- Base change across an actual compact pullback. -/
  | ofPullback : ∀ {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
      IsLimitDiagram (arrowCoherentSquare F) → HasCompactCorners.{u,v,w} κ F →
      CompactGenerators κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) →
      CompactGenerators κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 0))
  /-- The diagonal in its actual self-pullback. -/
  | diagonal : ∀ {f d : (Δ[1] : SSet.{u}) ⟶ C}
      {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
      IsDiagonal f d F → HasCompactCorners.{u,v,w} κ F →
      CompactGenerators κ S f → CompactGenerators κ S d
  /-- The codiagonal in its actual self-pushout. -/
  | codiagonal : ∀ {f d : (Δ[1] : SSet.{u}) ⟶ C}
      {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
      IsCodiagonal f d F → HasCompactCorners.{u,v,w} κ F →
      CompactGenerators κ S f → CompactGenerators κ S d

theorem CompactGenerators.hasCompactEndpoints {C : SSet.{u}} {κ : Cardinal.{v}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : CompactGenerators.{u,v,w} κ S f) :
    HasCompactEndpoints.{u,v,w} κ f := by
  induction hf
  case generator _ h =>
    exact h
  case ofPushout _ h _ _ =>
    exact h 1
  case ofPullback _ h _ _ =>
    exact h 0
  case diagonal =>
    rename_i hd hF _ ih
    exact diagonal_hasCompactEndpoints hd ih hF
  case codiagonal =>
    rename_i hd hF _ ih
    exact codiagonal_hasCompactEndpoints hd ih hF

theorem CompactGenerators.mem_pullbackStableClosure {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : CompactGenerators.{u,v,w} κ S f) (hInit : HasInitialObject C) :
    f ∈ pullbackStableClosure.{u,w} S := by
  intro T hT hPb hST
  induction hf
  case generator hf _ =>
    exact hST hf
  case ofPushout hF _ _ ih =>
    exact hT.pushout hF ih
  case ofPullback =>
    rename_i F hF _ _ ih
    have h (i : Fin 2) :
        arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) =
          arrowAt F (stdSimplex.obj₀Equiv.symm i.rev) := by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace, arrowAt_eq_arrowVertexEquiv]
    have hMember : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ∈ T := by
      rw [h]
      exact ih
    have hPulledBack := hPb F hF hMember
    rw [h] at hPulledBack
    exact hPulledBack
  case diagonal hd _ _ ih =>
    exact diagonal_mem hT hPb hd ih hInit
  case codiagonal hd _ _ ih =>
    exact codiagonal_mem hT hd ih hInit

/-- In a self-pushout of the original compact edge, the three corners of the
given span retain their compactness. Only the actual pushout apex needs a
new compactness proof. -/
theorem hasCompactCorners_selfPushout {C : SSet.{u}} {κ : Cardinal.{v}}
    {f : (Δ[1] : SSet.{u}) ⟶ C}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C}
    (hf : HasCompactEndpoints.{u,v,w} κ f)
    (hRow : arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f)
    (hSide : F ≫ arrowEndpoint C 0 = f)
    (hApex : IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1)) :
    HasCompactCorners.{u,v,w} κ F := by
  intro i
  fin_cases i
  · change HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 0))
    rw [hRow]
    exact hf
  · intro j
    fin_cases j
    · change IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 0)
      rw [arrowAt_endpoint, hSide]
      exact hf 1
    · exact hApex

/-- Iterating the original compact codiagonal construction gives an exact
sequence of diagonals of the represented precomposition edges. At each stage
the square is the image of that stage's actual self-pushout. -/
theorem exists_iterated_compactCodiagonal {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hColim : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit p c)
    (hCompact : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C),
      HasCompactEndpoints.{u,v,w} κ f → IsColimitDiagram (arrowCoherentPushoutSquare F) →
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f → F ≫ arrowEndpoint C 0 = f →
      IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1))
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : CompactGenerators.{u,v,w} κ S f) :
    ∃ (a : ℕ → ((Δ[1] : SSet.{u}) ⟶ C))
      (F : ℕ → ((Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)),
      a 0 = f ∧ ∀ n, CompactGenerators.{u,v,w} κ S (a n) ∧
        IsCodiagonal (a n) (a (n + 1)) (F n) ∧ ∀ z : C _⦋0⦌,
          IsDiagonal (representedEdge z (a n)) (representedEdge z (a (n + 1)))
            (representedCodiagonalSquare z (F n)) := by
  let A := {g : (Δ[1] : SSet.{u}) ⟶ C // CompactGenerators.{u,v,w} κ S g}
  have hStep (g : A) : ∃ (d : A) (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C),
      IsCodiagonal g.val d.val F := by
    obtain ⟨F, hF, hRow, hSide⟩ := exists_local_attachment_pushout hColim g.val g.val rfl
    obtain ⟨d, hd⟩ := exists_codiagonal hF hRow hSide
    have hEnds := g.property.hasCompactEndpoints
    have hCorners := hasCompactCorners_selfPushout hEnds hRow hSide
      (hCompact g.val F hEnds hF hRow hSide)
    exact ⟨⟨d, CompactGenerators.codiagonal hd hCorners g.property⟩, F, hd⟩
  let stage : ℕ → A := Nat.rec ⟨f, hf⟩ (fun _ g ↦ (hStep g).choose)
  let F (n : ℕ) := (hStep (stage n)).choose_spec.choose
  refine ⟨fun n ↦ (stage n).val, F, rfl, fun n ↦ ⟨(stage n).property, ?_, ?_⟩⟩
  · exact (hStep (stage n)).choose_spec.choose_spec
  · intro z
    exact isDiagonal_representedEdge_of_isCodiagonal z (hStep (stage n)).choose_spec.choose_spec


/-- Base change from a compact object closes the compact generating family
once the actual pullback apex of a compact cospan is compact. -/
theorem CompactGenerators.isClosedUnderPullbacksFrom {C : SSet.{u}} {κ : Cardinal.{v}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : CompactGenerators.{u,v,w} κ S f)
    (hCompactPullback : ∀ F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsLimitDiagram (arrowCoherentSquare F) →
      HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) →
      IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) →
      IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0)) :
    IsClosedUnderPullbacksFrom (IsKappaCompactObject.{u,v,w} κ) {g | CompactGenerators.{u,v,w} κ S g} f := by
  intro F hF hFf hX
  have hg : CompactGenerators.{u,v,w} κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) := hFf.symm ▸ hf
  change CompactGenerators.{u,v,w} κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 0))
  apply CompactGenerators.ofPullback hF _ hg
  intro i
  fin_cases i
  · intro j
    fin_cases j
    · exact hCompactPullback F hF hg.hasCompactEndpoints hX
    · exact hX
  · exact hg.hasCompactEndpoints

/-- The compact closure generates a class sandwiched between the given family
and its pullback-stable strong closure. This is the inclusion from
HTT 6.2.1.2 before proving pullback stability of the middle class. -/
theorem compactGenerators_strongClosure_le {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hInit : HasInitialObject C) :
    strongClosure.{u,w} {f | CompactGenerators.{u,v,w} κ S f} ⊆ pullbackStableClosure.{u,w} S :=
  fun _ hf ↦ hf _ (isStronglySaturated_pullbackStableClosure S)
    (fun _ hg ↦ CompactGenerators.mem_pullbackStableClosure hg hInit)


/-- Degreewise small presentations of the actual objects at the chosen
compactness rank. The entire colimit cocone takes values in the original
quasicategory and its apex is the specified vertex. -/
@[expose] def HasCompactPresentations (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ x : C _⦋0⦌, ∃ K : SSet.{u}, FunctorToTypes.Small.{w} K ∧ IsKappaFiltered K κ ∧
    ∃ q : simplicialRightCone K ⟶ C, IsColimitDiagram q ∧
      simplicialJoinInr K Δ[0] ≫ q = SSet.const x ∧
      ∀ k : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)

/-- The witness to a filtered diagram of pullback squares uses the actual
cospan cone at every vertex, including the colimit square. The hypothesis
expresses exactly commutation of filtered colimits with pullbacks. -/
@[expose] def HasPullbacksCommutingWithFilteredColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → HigherToposTheory.IsFiltered K →
    ∀ q : simplicialRightCone K ⟶ (ihom (simplicialLeftCone (Λ[2, 2] : SSet.{u}))).obj C,
      (∀ y, IsColimitDiagram (q ≫ evalAtVertex y C)) →
      (∀ x : K _⦋0⦌, IsLimitDiagram (uncurry'
        ((SSet.unitHomEquiv _).symm ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)))) →
      IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm (q.app (op ⦋0⦌) (simplicialRightConeVertex K))))

/-- Every base change of a compact generator is in its strong saturation.
The compact presentation is taken at the base of the supplied pullback. -/
theorem CompactGenerators.pullback_mem_strongClosure {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hU : HasSmallUniversalColimits.{u,w} C)
    (hPresentations : HasCompactPresentations.{u,v,w} C κ)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hCompactPullback : ∀ F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsLimitDiagram (arrowCoherentSquare F) →
      HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) →
      IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) →
      IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0))
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : CompactGenerators.{u,v,w} κ S f) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True)
      (strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g}) f := by
  intro F hF hFf _
  have hf' : CompactGenerators.{u,v,w} κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) :=
    hFf.symm ▸ hf
  obtain ⟨K, hK, _, q, hq, hqApex, hqCompact⟩ :=
    hPresentations (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1)
  let : FunctorToTypes.Small.{w} K := hK
  refine pullback_mem_of_compact_colimit hK (hU K) (hColim K hK) hF
    (hf'.isClosedUnderPullbacksFrom hCompactPullback) q hq hqCompact ?_
  rw [hqApex, arrowAt_endpoint, Category.assoc]
  exact (delta_one_comp_eq_const_edgeSource (F ≫ arrowEndpoint C 1)).symm


private theorem mem_of_arrow_equivalence {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (he : IsEquivalenceEdge e) (hs : arrowAt e (stdSimplex.obj₀Equiv.symm 0) ∈ S) :
    arrowAt e (stdSimplex.obj₀Equiv.symm 1) ∈ S := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let q : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ e
  have hEdges {L : SSet.{u}} (p : L ⟶ (Δ[1] : SSet.{u})) (z : L _⦋1⦌) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' ((p ≫ e).app (op ⦋1⦌) z))) := by
    let a := SSet.yonedaEquiv.symm z ≫ p
    have hz : IsEquivalenceEdge (a ≫ e) := by
      rcases intervalEdge_eq_id_or_const' a with ha | ⟨j, hj⟩
      · rwa [ha, Category.id_comp]
      · rw [hj, SSet.const_comp]
        exact isEquivalenceEdge_const _
    unfold IsEquivalenceEdge at hz
    simp only [a, SSet.yonedaEquiv_comp] at hz
    rw [show SSet.yonedaEquiv (SSet.yonedaEquiv.symm z) = z from Equiv.apply_symm_apply _ _] at hz
    exact hz
  have hq : IsColimitDiagram q := by
    apply (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
      (isWeaklyContractible_stdSimplex ⦋0⦌) q ?_).2
    · exact hEdges (HigherToposTheory.simplicialJoinStdIso 0 0).hom
    · intro z
      exact hEdges (HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom) z
  have hK : FunctorToTypes.Small.{w} (Δ[0] : SSet.{u}) := by
    intro n
    apply small_of_injective (f := fun _ ↦ PUnit.unit.{w+1})
    intro a b _
    apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (@Subsingleton.elim (Fin 1) inferInstance
      ((stdSimplex.objEquiv a).toOrderHom i) ((stdSimplex.objEquiv b).toOrderHom i))
  have hv₀ : SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
      stdSimplex.obj₀Equiv.symm 0 := yonedaEquiv_endpointFace.{u} 1
  have hv₁ : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
      stdSimplex.obj₀Equiv.symm 1 := yonedaEquiv_endpointFace.{u} 0
  have hBase : simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫ q =
      stdSimplex.δ (1 : Fin 2) ≫ e := by
    change HigherToposTheory.simplicialJoinInl Δ[0] Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ e = _
    rw [← Category.assoc, show HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) from
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
  have hApex : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ q =
      stdSimplex.δ (0 : Fin 2) ≫ e := by
    change HigherToposTheory.simplicialJoinInr Δ[0] Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ e = _
    rw [← Category.assoc, show HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) from
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]
  have h : arrowAt q (simplicialRightConeVertex (Δ[0] : SSet.{u})) ∈ S := by
    apply hS.colimit hK hq
    intro x
    change arrowAt (simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫ q) x ∈ S
    rw [hBase]
    have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hx]
    change edgeOfArrowVertex (((stdSimplex.δ (1 : Fin 2) ≫ e).app (op ⦋0⦌))
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ∈ S
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, ← arrowAt_comp_vertex, hv₀]
    exact hs
  change arrowAt q (SSet.yonedaEquiv (HigherToposTheory.simplicialJoinInr Δ[0] Δ[0])) ∈ S at h
  rwa [arrowAt_comp_vertex, hApex, ← arrowAt_comp_vertex, hv₁] at h

private theorem mem_of_arrow_iso {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (e : HomotopyCategory.mk (arrowVertex f) ≅ HomotopyCategory.mk (arrowVertex g))
    (hf : f ∈ S) : g ∈ S := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let p := SSet.yonedaEquiv.symm a.edge
  have hIso : IsIso (SSet.HomotopyCategory.homMk a) := by rw [ha]; infer_instance
  have compare {D : SSet.{u}} {x y : D _⦋0⦌} (b : D.Edge x y)
      (hb : IsIso (SSet.HomotopyCategory.homMk b)) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' b.edge)) := by
    obtain ⟨b, hx, hy⟩ := b
    subst x
    subst y
    exact hb
  have hp : IsEquivalenceEdge p := by
    unfold IsEquivalenceEdge
    rw [show SSet.yonedaEquiv p = a.edge from Equiv.apply_symm_apply _ _]
    exact compare a hIso
  have hEndpoints (i : Fin 2) :
      arrowAt p (stdSimplex.obj₀Equiv.symm i) = if i = 0 then f else g := by
    fin_cases i
    · change edgeOfArrowVertex (edgeSource p) = f
      rw [edgeSource_eq_d1, show SSet.yonedaEquiv p = a.edge from Equiv.apply_symm_apply _ _,
        a.src_eq]
      exact edgeOfArrowVertex_arrowVertex f
    · change edgeOfArrowVertex (edgeTarget p) = g
      rw [edgeTarget_eq_d0, show SSet.yonedaEquiv p = a.edge from Equiv.apply_symm_apply _ _,
        a.tgt_eq]
      exact edgeOfArrowVertex_arrowVertex g
  have h₀ : arrowAt p (stdSimplex.obj₀Equiv.symm 0) = f := hEndpoints 0
  have h₁ : arrowAt p (stdSimplex.obj₀Equiv.symm 1) = g := hEndpoints 1
  exact h₁ ▸ mem_of_arrow_equivalence hS p hp (h₀.symm ▸ hf)

/-- Choose a small subfamily of the original edges, using the given family
only to index their equivalence classes. Every chosen edge belongs to `S`. -/
theorem exists_small_subfamily_of_arrowRepresentatives {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) {ι : Type w} (g : ι → ((Δ[1] : SSet.{u}) ⟶ C))
    (h : ∀ f ∈ S, ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (g i)) ≅
      HomotopyCategory.mk (arrowVertex f))) :
    ∃ (J : Type w) (a : J → ((Δ[1] : SSet.{u}) ⟶ C)), Set.range a ⊆ S ∧
      ∀ f ∈ S, ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (a i)) ≅
        HomotopyCategory.mk (arrowVertex f)) := by
  let J := {i : ι // ∃ f ∈ S, Nonempty (HomotopyCategory.mk (arrowVertex (g i)) ≅
    HomotopyCategory.mk (arrowVertex f))}
  let a (i : J) := Classical.choose i.property
  have ha (i : J) := Classical.choose_spec i.property
  refine ⟨J, a, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (ha i).1
  · intro f hf
    obtain ⟨i, ⟨e⟩⟩ := h f hf
    let j : J := ⟨i, f, hf, ⟨e⟩⟩
    obtain ⟨e'⟩ := (ha j).2
    exact ⟨j, ⟨e'.symm ≪≫ e⟩⟩

private theorem strongClosure_eq_of_subfamily {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {J : Type w} {a : J → ((Δ[1] : SSet.{u}) ⟶ C)}
    (ha : Set.range a ⊆ S)
    (h : ∀ f ∈ S, ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (a i)) ≅
        HomotopyCategory.mk (arrowVertex f))) :
    strongClosure.{u,w} (Set.range a) = strongClosure.{u,w} S := by
  apply Set.Subset.antisymm
  · exact fun _ hf T hT hST ↦ hf T hT (ha.trans hST)
  · intro f hf
    apply hf _ (isStronglySaturated_strongClosure (Set.range a))
    intro s hs
    obtain ⟨i, ⟨e⟩⟩ := h s hs
    exact mem_of_arrow_iso (isStronglySaturated_strongClosure (Set.range a)) e
      (subset_strongClosure (Set.range a) ⟨i, rfl⟩)

/-- A small family of arrow representatives yields a small generating family
with the same strong saturation as the original class. -/
theorem exists_small_family_of_arrowRepresentatives {C : SSet.{u}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) {ι : Type w} (g : ι → ((Δ[1] : SSet.{u}) ⟶ C))
    (h : ∀ f ∈ S, ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (g i)) ≅
      HomotopyCategory.mk (arrowVertex f))) :
    ∃ (J : Type w) (a : J → ((Δ[1] : SSet.{u}) ⟶ C)),
      strongClosure.{u,w} (Set.range a) = strongClosure.{u,w} S := by
  obtain ⟨J, a, ha, hrep⟩ := exists_small_subfamily_of_arrowRepresentatives S g h
  exact ⟨J, a, strongClosure_eq_of_subfamily ha hrep⟩

/-- A small model of the full subcategory on the endpoints supplies a small
subfamily of the original edges which represents every arrow equivalence class. -/
theorem exists_small_subfamily_of_fullSubcategoryModel {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (hD : FunctorToTypes.Small.{w} D) (P : ObjectProperty C.HomotopyCategory)
    (p : D ⟶ (fullSubcategory C P : SSet.{u})) (hp : categoricalEquivalences p)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (hS : ∀ f ∈ S, ∀ i, P (HomotopyCategory.mk (endpoint f i))) :
    ∃ (J : Type w) (a : J → ((Δ[1] : SSet.{u}) ⟶ C)), Set.range a ⊆ S ∧
      ∀ f ∈ S, ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (a i)) ≅
        HomotopyCategory.mk (arrowVertex f)) := by
  let E := fullSubcategory C P
  let : (E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let I := (Δ[1] : SSet.{u})
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom I).obj (E : SSet.{u})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Small.{w} (D _⦋1⦌) := hD (op ⦋1⦌)
  let g (x : Shrink.{w} (D _⦋1⦌)) := SSet.yonedaEquiv.symm ((equivShrink _).symm x) ≫ p ≫ E.ι
  refine exists_small_subfamily_of_arrowRepresentatives S g ?_
  intro f hf
  have hRange : Subcomplex.range f ≤ E := by
    apply range_le_fullSubcategory_of_vertices P f
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact hS f hf i
  let f' := Subcomplex.lift f hRange
  have hf' : f' ≫ E.ι = f := Subcomplex.lift_ι f hRange
  let q := (ihom I).map p
  have hq : categoricalEquivalences q := hp.ihom_map I
  have hqSurj : (mapHomotopyCategory q).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff q).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q hq)).2
  obtain ⟨b, ⟨e⟩⟩ := hqSurj.mem_essImage (HomotopyCategory.mk (arrowVertex f'))
  let z := HomotopyCategory.objEquiv b
  let a := edgeOfArrowVertex z
  let x := equivShrink (D _⦋1⦌) (SSet.yonedaEquiv a)
  refine ⟨x, ⟨?_⟩⟩
  have ha : arrowVertex a = z := arrowVertex_edgeOfArrowVertex z
  have hb : HomotopyCategory.mk (arrowVertex a) = b := by
    rw [ha]
    exact HomotopyCategory.objEquiv.symm_apply_apply b
  have e' := (mapHomotopyCategory ((ihom I).map E.ι)).mapIso e
  have hx : g x = a ≫ p ≫ E.ι := by
    dsimp only [g, x]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hleft : (mapHomotopyCategory ((ihom I).map E.ι)).obj ((mapHomotopyCategory q).obj b) =
      HomotopyCategory.mk (arrowVertex (g x)) := by
    rw [← hb, hx]
    change HomotopyCategory.mk
      (((ihom I).map E.ι).app (op ⦋0⦌) (q.app (op ⦋0⦌) (arrowVertex a))) = _
    rw [show q = (ihom I).map p from rfl, arrowVertex_map, arrowVertex_map, Category.assoc]
  have hright : (mapHomotopyCategory ((ihom I).map E.ι)).obj
      (HomotopyCategory.mk (arrowVertex f')) = HomotopyCategory.mk (arrowVertex f) := by
    change HomotopyCategory.mk (((ihom I).map E.ι).app (op ⦋0⦌) (arrowVertex f')) = _
    rw [arrowVertex_map, hf']
  exact eqToIso hleft.symm ≪≫ e' ≪≫ eqToIso hright


/-- A degreewise small model of a full subcategory gives a small family of
actual edges generating the same strong saturation as any collection of
original edges with both endpoints in that full subcategory. -/
theorem exists_small_family_of_fullSubcategoryModel {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (hD : FunctorToTypes.Small.{w} D) (P : ObjectProperty C.HomotopyCategory)
    (p : D ⟶ (fullSubcategory C P : SSet.{u})) (hp : categoricalEquivalences p)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (hS : ∀ f ∈ S, ∀ i, P (HomotopyCategory.mk (endpoint f i))) :
    ∃ (J : Type w) (a : J → ((Δ[1] : SSet.{u}) ⟶ C)),
      strongClosure.{u,w} (Set.range a) = strongClosure.{u,w} S := by
  obtain ⟨J, a, ha, hrep⟩ := exists_small_subfamily_of_fullSubcategoryModel hD P p hp S hS
  exact ⟨J, a, strongClosure_eq_of_subfamily ha hrep⟩

/-- The terminal colimit of a tower for a small subfamily of compact
representatives has surjective precomposition on homotopy classes for every
original member of the compact closure. -/
theorem surjective_terminal_precomposition_of_compactGenerators
    {C : SSet.{max u w}} [C.Quasicategory] {I : Type (max u w)}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {S : Set ((Δ[1] : SSet.{max u w}) ⟶ C)}
    (s : I → ((Δ[1] : SSet.{max u w}) ⟶ C)) (x : C _⦋0⦌)
    (hs : ∀ i, CompactGenerators.{max u w,w,w} κ S (s i))
    (hRep : ∀ f, CompactGenerators.{max u w,w,w} κ S f →
      ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (s i)) ≅ HomotopyCategory.mk (arrowVertex f))) :
    letI := regularAttachmentBot.{u,w} κ
    letI : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∀ (D : LocalAttachmentTower.{max u w,w} (J := RegularAttachmentStages.{u,w} κ) s x),
      IsColimitDiagram ((ContinuousOrdinalDiagrams.prefixCone
        (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D.diagram) →
      ∀ f, CompactGenerators.{max u w,w,w} κ S f →
        Function.Surjective (fun b : HomotopyCategory.mk (endpoint f 1) ⟶
            HomotopyCategory.mk (SSet.yonedaEquiv (ContinuousOrdinalDiagrams.stagePoint
              (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram)) ↦
          HomotopyCategory.homMk (originalTypedEdge f) ≫ b) := by
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  intro D hD f hf
  obtain ⟨i, ⟨e⟩⟩ := hRep f hf
  exact surjective_precomposition_of_arrow_iso _ e
    (surjective_terminal_precomposition hκ s x (fun j ↦ (hs j).hasCompactEndpoints 0) D hD i)

section

open CategoryTheory.Limits

private abbrev attachmentMappingPoint := (Δ[0] : SSet.{u})

private abbrev mapsInto {C : SSet.{u}} (z : C _⦋0⦌) :=
  leftJoinExtensionsProjection (SSet.const z : attachmentMappingPoint ⟶ C)

private theorem sourceJoinFace :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ.{u} (1 : Fin 2) ×ₘ 𝟙 attachmentMappingPoint) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (1 : Fin 3) := by decide
  have natural := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  have hid : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 attachmentMappingPoint := stdSimplex.map_id _
  rw [hid, h] at natural
  exact natural


private theorem sectionSource_of_compositeTriangle {C : SSet.{u}}
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (r : attachmentMappingPoint ⟶ pullback (mapsInto z) (stdSimplex.δ (1 : Fin 2) ≫ f))
    (hExtend : ∀ g : C.Edge (endpoint f 0) z,
      ∃ b : (Δ[1] : SSet.{u}) ⟶ C, IsCompositeTriangle f b (SSet.yonedaEquiv.symm g.edge)) :
    ∃ s : attachmentMappingPoint ⟶ sectionSpace (mapsInto z) f, s ≫ edgeSectionEvaluation (mapsInto z) f 1 = r := by
  let p : attachmentMappingPoint ⟶ C := SSet.const z
  let P := mapsInto z
  let r₀ := r ≫ pullback.fst P (stdSimplex.δ (1 : Fin 2) ≫ f)
  have hr₀ : r₀ ≫ P = stdSimplex.δ (1 : Fin 2) ≫ f := by
    rw [show r₀ = r ≫ pullback.fst P _ from rfl, Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (r ≫ pullback.snd P _) (𝟙 attachmentMappingPoint), Category.id_comp]
  let a := leftJoinExtensionsSimplexEquiv p ⦋0⦌ (SSet.yonedaEquiv r₀)
  let j₀ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let g := j₀.inv ≫ a.val
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const (endpoint f 0) := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ j₀.inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl attachmentMappingPoint attachmentMappingPoint := by
      symm
      apply (Iso.eq_comp_inv j₀).2
      dsimp only [j₀]
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide :
        AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2))
    dsimp only [g]
    rw [← Category.assoc, h, ← delta_one_comp_eq_const_edgeSource f, ← hr₀]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    rfl
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const z := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ j₀.inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr attachmentMappingPoint attachmentMappingPoint := by
      symm
      apply (Iso.eq_comp_inv j₀).2
      dsimp only [j₀]
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide :
        AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2))
    dsimp only [g]
    rw [← Category.assoc, h]
    exact a.property
  let e := typedEdgeOfFaces g hg₀ hg₁
  obtain ⟨b, t, ht₂, ht₀, ht₁⟩ := hExtend e
  have htg : stdSimplex.δ (1 : Fin 3) ≫ t = g := ht₁.trans (Equiv.symm_apply_apply _ _)
  let j₁ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
  have hRight : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{u}) attachmentMappingPoint ≫
      j₁.hom ≫ t = p := by
    have h : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{u}) attachmentMappingPoint ≫ j₁.hom =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      dsimp only [j₁]
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ,
        CosimplicialObject.δ, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by decide :
        AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))
    rw [← Category.assoc, h, Category.assoc, htg, hg₁]
  let q := SSet.yonedaEquiv.symm
    ((leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm ⟨j₁.hom ≫ t, hRight⟩)
  have hq : q ≫ P = f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv q =
      (leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm ⟨j₁.hom ≫ t, hRight⟩ from Equiv.apply_symm_apply _ _]
    change SSet.yonedaEquiv
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) attachmentMappingPoint ≫ j₁.hom ≫ t) = _
    dsimp only [j₁]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    have hinl : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by decide
    rw [hinl]
    exact congrArg SSet.yonedaEquiv ht₂
  let s := (sectionSpaceHomEquiv P f attachmentMappingPoint).symm
    ⟨CartesianMonoidalCategory.fst _ _ ≫ q, by rw [Category.assoc, hq]⟩
  refine ⟨s, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, edgeSectionEvaluation_fst_eq_family]
  change _ = r₀
  rw [show ((sectionSpaceHomEquiv P f attachmentMappingPoint) s).val =
      CartesianMonoidalCategory.fst _ _ ≫ q from congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
  have hfirst : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 attachmentMappingPoint) ≫ (stdSimplex.δ (1 : Fin 2) ▷ attachmentMappingPoint) ≫
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) attachmentMappingPoint = stdSimplex.δ 1 := by
    rw [CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 attachmentMappingPoint), Category.id_comp]
  simp only [← Category.assoc]
  rw [show ((CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 attachmentMappingPoint) ≫ (stdSimplex.δ (1 : Fin 2) ▷ attachmentMappingPoint)) ≫
        CartesianMonoidalCategory.fst _ _) = stdSimplex.δ 1 from by simpa only [Category.assoc] using hfirst]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv q =
      (leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm ⟨j₁.hom ≫ t, hRight⟩ from Equiv.apply_symm_apply _ _]
  apply (leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
  apply Subtype.ext
  change (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ.{u} (1 : Fin 2) ×ₘ 𝟙 attachmentMappingPoint) ≫ j₁.hom ≫ t) = a.val
  dsimp only [j₁]
  rw [← Category.assoc, sourceJoinFace, Category.assoc, htg]
  dsimp only [g, j₀]
  rw [Iso.hom_inv_id_assoc]

/-- If all maps from the source extend through the given edge, reverse
transport on its native right mapping spaces is represented by a map
surjective on simplicial components. -/
theorem exists_nativePrecomposition_surjective_components {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hExtend : ∀ (g : C.Edge (endpoint f 0) z),
      ∃ b : (Δ[1] : SSet.{u}) ⟶ C, IsCompositeTriangle f b (SSet.yonedaEquiv.symm g.edge)) :
    let p := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)
    ∃ k : pullback p (stdSimplex.δ (0 : Fin 2) ≫ f) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ f),
      LocalEquivalences.nativePrecomposition z f = KanHomotopyCategory.classOf k ∧
      Function.Surjective (SSet.mapπ₀ k) := by
  let p := mapsInto z
  have hp : rightFibrations p := rightFibrations_leftJoinExtensionsProjection _
  let a := edgeSectionEvaluation p f 0
  let b := edgeSectionEvaluation p f 1
  have ha := rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp f
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms ha
  refine ⟨s ≫ b, KanHomotopyCategory.reverseEdgeTransport_eq_of_terminalSection p hp f s hs, ?_⟩
  have hinj : Function.Injective (SSet.mapπ₀ a) :=
    ((CategoryTheory.isIso_iff_bijective (SSet.π₀Functor.map a)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components a
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_of_rlp_monomorphisms a ha)))).1
  intro c
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c
  obtain ⟨q, hq⟩ := sectionSource_of_compositeTriangle z f (SSet.yonedaEquiv.symm v) hExtend
  let x : π₀ (sectionSpace p f) := π₀.mk (SSet.yonedaEquiv q)
  have hx : SSet.mapπ₀ b x = π₀.mk v := by
    change SSet.mapπ₀ b (π₀.mk (SSet.yonedaEquiv q)) = _
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hq, Equiv.apply_symm_apply]
  have hsx : SSet.mapπ₀ s (SSet.mapπ₀ a x) = x := by
    apply hinj
    rw [← SSet.mapπ₀_comp_apply, hs, SSet.mapπ₀_id_apply]
  exact ⟨SSet.mapπ₀ a x, by rw [SSet.mapπ₀_comp_apply, hsx, hx]⟩

/-- The terminal vertex of the actual attachment tower passes the
component-surjectivity test on the native right mapping spaces for every
original member of the compact closure. -/
theorem exists_terminal_nativePrecomposition_surjective_components
    {C : SSet.{max u w}} [C.Quasicategory] {I : Type (max u w)}
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {S : Set ((Δ[1] : SSet.{max u w}) ⟶ C)}
    (s : I → ((Δ[1] : SSet.{max u w}) ⟶ C)) (x : C _⦋0⦌)
    (hs : ∀ i, CompactGenerators.{max u w,w,w} κ S (s i))
    (hRep : ∀ f, CompactGenerators.{max u w,w,w} κ S f →
      ∃ i, Nonempty (HomotopyCategory.mk (arrowVertex (s i)) ≅ HomotopyCategory.mk (arrowVertex f))) :
    letI := regularAttachmentBot.{u,w} κ
    letI : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∀ (D : LocalAttachmentTower.{max u w,w} (J := RegularAttachmentStages.{u,w} κ) s x),
      IsColimitDiagram ((ContinuousOrdinalDiagrams.prefixCone
        (⊤ : RegularAttachmentStages.{u,w} κ)).hom ≫ D.diagram) →
      ∀ f, CompactGenerators.{max u w,w,w} κ S f →
        let z := SSet.yonedaEquiv (ContinuousOrdinalDiagrams.stagePoint
          (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram)
        let p := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)
        ∃ k : pullback p (stdSimplex.δ (0 : Fin 2) ≫ f) ⟶
            pullback p (stdSimplex.δ (1 : Fin 2) ≫ f),
          LocalEquivalences.nativePrecomposition z f = KanHomotopyCategory.classOf k ∧
          Function.Surjective (SSet.mapπ₀ k) := by
  let := regularAttachmentBot.{u,w} κ
  let : SuccOrder (ULift.{u} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  intro D hD f hf
  let z := SSet.yonedaEquiv (ContinuousOrdinalDiagrams.stagePoint
    (⊤ : RegularAttachmentStages.{u,w} κ) ≫ D.diagram)
  apply exists_nativePrecomposition_surjective_components z f
  intro g
  obtain ⟨b, hb⟩ :=
    surjective_terminal_precomposition_of_compactGenerators hκ s x hs hRep D hD f hf
      (HomotopyCategory.homMk g)
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom b
  rw [← he] at hb
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hb
  refine ⟨SSet.yonedaEquiv.symm e.edge, SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
    rfl
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀, Equiv.apply_symm_apply]
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁, Equiv.apply_symm_apply]


end

/-- Given the actual base-changed attachment sequence, induction puts its
composite edges in the strongly saturated class. A successor uses the
Cartesian cube for the supplied pushout square. A limit uses the colimit of
the supplied diagram in the literal undercategory of the initial object
of the sequence. -/
theorem mem_of_pullback_attachment_sequence {C : SSet.{u}} [C.Quasicategory]
    {J : Type z} {rel : J → J → Prop} (hWellFounded : WellFounded rel)
    {T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hT : IsStronglySaturated.{u,w} T)
    (hInit : HasInitialObject C) (x : C _⦋0⦌)
    (hUniversal : HasUniversalColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hColim : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit d c)
    (a : J → ((Δ[1] : SSet.{u}) ⟶ C))
    (hStages : ∀ j, a j = SSet.const x ∨
      (∃ i, rel i j ∧
        ∃ (A F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
          IsColimitDiagram (arrowCoherentPushoutSquare A) ∧
          IsLimitDiagram (arrowCoherentSquare F) ∧
          arrowAt F (stdSimplex.obj₀Equiv.symm 1) = arrowAt A (stdSimplex.obj₀Equiv.symm 1) ∧
          IsClosedUnderPullbacksFrom (fun _ ↦ True) T (arrowAt A (stdSimplex.obj₀Equiv.symm 0)) ∧
          ∃ t : (Δ[2] : SSet.{u}) ⟶ C,
            stdSimplex.δ (2 : Fin 3) ≫ t = a i ∧
            stdSimplex.δ (0 : Fin 3) ≫ t = arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∧
            stdSimplex.δ (1 : Fin 3) ≫ t = a j) ∨
      (∃ (K : SSet.{u}) (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x)),
        FunctorToTypes.Small.{w} K ∧ IsColimitDiagram q ∧
        undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) = a j ∧
        ∀ k : K _⦋0⦌, ∃ i, rel i j ∧
          undercategoryEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) = a i)) :
    ∀ j, a j ∈ T := by
  intro j
  refine hWellFounded.induction (C := fun j ↦ a j ∈ T) j (fun j ih ↦ ?_)
  rcases hStages j with h₀ | hStep | hLimit
  · rw [h₀]
    exact identity_mem hT hInit x
  · obtain ⟨i, hi, A, F, hA, hF, hFA, hBase, t, h₂, h₀, h₁⟩ := hStep
    have hp := pullback_of_pushout_mem hT hUniversal hColim hA hF hFA hBase
    rw [← h₁]
    exact (hT.twoOfThree t).1 (h₂.symm ▸ ih i hi) (h₀.symm ▸ hp)
  · obtain ⟨K, q, hK, hq, hApex, hBase⟩ := hLimit
    rw [← hApex]
    refine hT.undercategory_colimit hInit hK q hq (fun k ↦ ?_)
    obtain ⟨i, hi, hk⟩ := hBase k
    rw [hk]
    exact ih i hi


end

end HigherToposTheory.PullbackStableSaturation
