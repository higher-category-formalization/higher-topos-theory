module

public import HigherToposTheory.Chapter7.ClosedSubspaceGerms
public import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension

import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter7.SheafGerms

/-!
# Maps of germs which are surjective on path components

Let `f : F ⟶ G` be a morphism of sheaves of spaces on a topological space `X` and `Y ⊆ X` a subset.
We show that the map of germs `colim_{Y ⊆ V} F(V) ⟶ colim_{Y ⊆ V} G(V)` (`germEdge f Y`) is an
effective epimorphism of spaces, that is, surjective on path components, as soon as `f` lifts path
components of sections near `Y`: for every open neighbourhood `V` of `Y` and every section
`η₀ ∈ G(V)` there are a smaller open neighbourhood `W` of `Y` and a section `η ∈ F(W)` such that
`f(η)` and `η₀|_W` lie in the same path component of `G(W)`.

This is the form in which
[HTT Corollary 7.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725) enters the proof
of [HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726): it is the
case `n = 0` of the connectivity induction
(`ClosedGermDatum.isGermEquivalence_of_isFiberProductClosed`).

## Method

The map of germs is equivalent, as an object of `Fun(Δ¹, spaces)`, to the map of filtered colimits
of a strict model `K(-, 0) ⟶ K(-, 1)` of `f` by presheaves of Kan complexes, computed in simplicial
sets. Path components of a filtered colimit of simplicial sets are hit by the colimit inclusions.
The path-lifting condition is transported from `f` to the strict model `K` along the natural
isomorphism of functors on homotopy categories given by the homotopy between the two diagrams
`N(Opens X)ᵒᵖ × Δ¹ ⟶ spaces`, composed with `π₀`.

## Main results

- `areHomotopic_transformationEdge_of_isColimitDiagram`: maps of colimits induced by equivalent
  transformations are equivalent as objects of `Fun(Δ¹, spaces)`.
- `LiftsSectionComponents f Y`: `f` lifts path components of sections near `Y`.
- `isEffectiveEpimorphism_germEdge`: the map of germs is an effective epimorphism if `f` lifts path
  components of sections near `Y`.
- `ClosedGermDatum.isGermEquivalence_of_liftsSectionComponents`: HTT Corollary 7.1.5.6 with the
  case `n = 0` replaced by the path-lifting condition.
- `ClosedGermDatum.ExtendsSectionComponents`, `liftsSectionComponents_of_extendsSectionComponents`:
  the conclusion of HTT Corollary 7.1.5.5 (as stated in
  `exists_open_section_samePathComponent_of_cellularRepresentation`) implies the path-lifting
  condition; `ClosedGermDatum.extendsSectionComponents_mk` checks that it is that statement.
- `ClosedGermDatum.isGermEquivalence_of_extendsSectionComponents`: HTT Corollary 7.1.5.6 with the
  case `n = 0` given by the conclusion of HTT Corollary 7.1.5.5.
- `ClosedGermDatum.isGermEquivalence_of_cellularRepresentation`: HTT Corollary 7.1.5.6 for data
  with a cellular pullback representation (`CellularClosedPullbackRepresentation`), the case
  `n = 0` coming from `exists_open_section_samePathComponent_of_cellularRepresentation`. The only
  remaining hypothesis is closure under fibre products.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- **Maps of colimits are determined up to equivalence.** Let `Q` and `Q'` be transformations
between colimit cones of spaces. If their restrictions to the bases of the cones are equivalent,
then so are the edges at the cone points, as objects of `Fun(Δ¹, spaces)`. -/
theorem areHomotopic_transformationEdge_of_isColimitDiagram {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {Q Q' : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q)
      (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q'))
    (h₀ : IsColimitDiagram (ι₀ ≫ Q)) (h₁ : IsColimitDiagram (ι₁ ≫ Q))
    (h₀' : IsColimitDiagram (ι₀ ≫ Q')) (h₁' : IsColimitDiagram (ι₁ ≫ Q')) :
    AreHomotopic (transformationEdge Q (simplicialRightConeVertex K))
      (transformationEdge Q' (simplicialRightConeVertex K)) := by
  have := mono_whiskerRight_rightConeDiagram K
  obtain ⟨R, hR, hQR⟩ := exists_homotopic_extension
    (simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) Q h
  refine (hQR.comp_left (lift (SSet.const (simplicialRightConeVertex K))
    (𝟙 (Δ[1] : SSet.{u + 1})))).trans ?_
  replace h₀ := (isColimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₀
  replace h₁ := (isColimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₁
  -- Both transformations are cones in the category of arrows.
  let T (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ Δ[1] (simplicialRightCone K)).hom ≫ S)
  have hT (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
      (hS₀ : IsColimitDiagram (ι₀ ≫ S)) (hS₁ : IsColimitDiagram (ι₁ ≫ S)) :
      IsColimitDiagram (T S) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun i ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have h : T S ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S := by
      refine (comp_evalAtVertex _ _).trans ?_
      rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
    fin_cases i
    · exact h ▸ hS₀
    · exact h ▸ hS₁
  have hbase :
      simplicialRightConeDiagram.app K ≫ T R = simplicialRightConeDiagram.app K ≫ T Q' := by
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) hR
  have hapex (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ T S) = SSet.functionSpaceVertexEquiv _ _
        (transformationEdge S (simplicialRightConeVertex K)) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    refine Eq.trans ?_ (uncurry_functionSpaceVertex _).symm
    rw [uncurry_natural_left, uncurry_curry, transformationEdge, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst,
        SSet.comp_const]
      have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      exact (congrArg (snd _ _ ≫ ·) h).trans (SSet.comp_const _ _)
    · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd,
        Category.comp_id]
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := colimit_apices_iso hbase (hT R h₀ h₁) (hT Q' h₀' h₁')
  rw [hapex, hapex] at i
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨i⟩

/-! ### Path components of filtered colimits -/

/-- A map of colimits of simplicial sets is surjective on path components if every vertex of the
target diagram is, after a transition map, in the same path component as the image of a vertex of
the source diagram. -/
private theorem surjective_mapπ₀_colimMap {J : Type u} [SmallCategory J] {D₀ D₁ : J ⥤ SSet.{u}}
    (τ : D₀ ⟶ D₁) (hτ : ∀ (j : J) (z : (D₁.obj j) _⦋0⦌), ∃ (k : J) (g : j ⟶ k)
      (η : (D₀.obj k) _⦋0⦌), π₀.mk ((τ.app k).app _ η) = π₀.mk ((D₁.map g).app _ z)) :
    Function.Surjective (mapπ₀ (colimMap τ)) := by
  intro c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (colimit.isColimit D₁)) x
  obtain ⟨k, g, η, hη⟩ := hτ j z
  refine ⟨π₀.mk ((colimit.ι D₀ k).app _ η), ?_⟩
  rw [mapπ₀_mk]
  change π₀.mk ((colimit.ι D₀ k ≫ colimMap τ).app _ η) = π₀.mk ((colimit.ι D₁ j).app _ z)
  rw [ι_colimMap, ← colimit.w D₁ g]
  change π₀.mk ((colimit.ι D₁ k).app _ ((τ.app k).app _ η)) =
    π₀.mk ((colimit.ι D₁ k).app _ ((D₁.map g).app _ z))
  rw [← mapπ₀_mk, hη, mapπ₀_mk]

/-! ### Path components along edges of `spaces` -/

/-- Two edges of `spaces` with the same underlying simplex induce the same map on path components,
up to the identifications of their endpoints. -/
private theorem spacesπ₀_map_homMk_of_edge_eq {x y x' y' : spaces.{u} _⦋0⦌} (e : Edge x y)
    (e' : Edge x' y') (h : e.edge = e'.edge) (hx : x = x') (hy : y = y')
    (c : spacesπ₀.obj (HomotopyCategory.mk x)) :
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hy)) (spacesπ₀.map (homMk e) c) =
      spacesπ₀.map (homMk e') (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hx)) c) := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext h
  simp

/-- The map on path components of an isomorphism given by an equality is injective. -/
private theorem injective_spacesπ₀_map_eqToHom {x y : spaces.{u} _⦋0⦌} (h : x = y) :
    Function.Injective (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk h))) := by
  subst h
  intro a b hab
  simpa using hab

private theorem spacesπ₀_map_eqToHom_symm {x y : spaces.{u} _⦋0⦌} (h : x = y)
    (c : spacesπ₀.obj (HomotopyCategory.mk y)) :
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk h))
      (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk h.symm)) c) = c := by
  subst h
  simp

/-! ### Lifting path components of sections -/

/-- A morphism `f : F ⟶ G` of sheaves of spaces *lifts path components of sections near* `Y`: for
every open neighbourhood `V` of `Y` and every section `η₀ ∈ G(V)` there are an open neighbourhood
`W ⊆ V` of `Y` and a section `η ∈ F(W)` such that `f(η)` and `η₀|_W` lie in the same path
component of `G(W)`. -/
@[expose] def LiftsSectionComponents {Z : Type (u + 1)} [TopologicalSpace Z]
    {F G : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) (Y : Set Z) :
    Prop :=
  ∀ V : Opens Z, Y ⊆ V → ∀ η₀ : (sheafSections G V) _⦋0⦌,
    ∃ (W : Opens Z) (hWV : W ≤ V), Y ⊆ W ∧ ∃ η : (sheafSections F W) _⦋0⦌,
      π₀.mk ((spacesHom (sheafValueMap f W)).hom.app _ η) =
        π₀.mk ((spacesHom (sheafRestriction G hWV)).hom.app _ η₀)

section Lifting

variable {Z : Type (u + 1)} [TopologicalSpace Z]

/-- The vertex `(V, i)` of `N(Opens Z)ᵒᵖ × Δ¹`. -/
private abbrev cylVertex₀ (V : Opens Z) : (nerve (Opens Z)ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
  (ι₀ : nerve (Opens Z)ᵒᵖ ⟶ _ ⊗ (Δ[1] : SSet.{u + 1})).app _ (posetOpVertex V)

/-- The vertex `(V, 1)` of `N(Opens Z)ᵒᵖ × Δ¹`. -/
private abbrev cylVertex₁ (V : Opens Z) : (nerve (Opens Z)ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
  (ι₁ : nerve (Opens Z)ᵒᵖ ⟶ _ ⊗ (Δ[1] : SSet.{u + 1})).app _ (posetOpVertex V)

/-- The edge `{V} × Δ¹` of `N(Opens Z)ᵒᵖ × Δ¹`. -/
private def verticalEdge (V : Opens Z) : Edge (cylVertex₀ V) (cylVertex₁ V) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const (posetOpVertex V)) (𝟙 (Δ[1] : SSet.{u + 1}))))
    (Prod.ext (ComposableArrows.ext₀ rfl) (stdSimplex.obj₀Equiv.injective rfl))
    (Prod.ext (ComposableArrows.ext₀ rfl) (stdSimplex.obj₀Equiv.injective rfl))

/-- The edge `(V ⟶ W) × {1}` of `N(Opens Z)ᵒᵖ × Δ¹`, for `W ≤ V`. -/
private def horizontalEdge {W V : Opens Z} (h : W ≤ V) : Edge (cylVertex₁ V) (cylVertex₁ W) :=
  (nerve.edgeMk (homOfLE h).op).map ι₁

/-- The condition that a transformation `T` of diagrams of spaces on `N(Opens Z)ᵒᵖ` lifts path
components near `Y`: for every open neighbourhood `V` of `Y` and every path component `c` of the
target at `V`, there are a smaller open neighbourhood `W` and a path component `d` of the source at
`W` with `T_W(d) = c|_W`. -/
private def LiftsComponents (T : nerve (Opens Z)ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (Y : Set Z) : Prop :=
  ∀ V : Opens Z, Y ⊆ V →
    ∀ c : (mapHomotopyCategory T ⋙ spacesπ₀).obj (HomotopyCategory.mk (cylVertex₁ V)),
      ∃ (W : Opens Z) (h : W ≤ V), Y ⊆ W ∧
        ∃ d : (mapHomotopyCategory T ⋙ spacesπ₀).obj (HomotopyCategory.mk (cylVertex₀ W)),
          (mapHomotopyCategory T ⋙ spacesπ₀).map (homMk (verticalEdge W)) d =
            (mapHomotopyCategory T ⋙ spacesπ₀).map (homMk (horizontalEdge h)) c

/-- Lifting path components is invariant under equivalence of transformations. -/
private theorem LiftsComponents.of_areHomotopic
    {T T' : nerve (Opens Z)ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}} (h : AreHomotopic T T')
    {Y : Set Z} (hT : LiftsComponents T Y) : LiftsComponents T' Y := by
  obtain ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  let θ' := Functor.isoWhiskerRight θ spacesπ₀
  intro V hV c
  obtain ⟨W, hWV, hYW, d, hd⟩ := hT V hV (θ'.inv.app _ c)
  refine ⟨W, hWV, hYW, θ'.hom.app _ d, ?_⟩
  rw [← NatTrans.naturality_apply, hd, NatTrans.naturality_apply]
  exact congrArg _ (ConcreteCategory.congr_hom (θ'.inv_hom_id_app _) c)

/-- A morphism of sheaves which lifts path components of sections near `Y` gives a transformation
which lifts path components near `Y`. -/
private theorem liftsComponents_sheafTransformation
    {F G : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G} {Y : Set Z}
    (hf : LiftsSectionComponents f Y) : LiftsComponents (sheafTransformation f) Y := by
  have hF (V : Opens Z) : (sheafTransformation f).app _ (cylVertex₀ V) = sheafValue F V :=
    congrArg (fun g : nerve (Opens Z)ᵒᵖ ⟶ spaces.{u} ↦ g.app (op ⦋0⦌) (posetOpVertex V))
      (ι₀_sheafTransformation f)
  have hG (V : Opens Z) : (sheafTransformation f).app _ (cylVertex₁ V) = sheafValue G V :=
    congrArg (fun g : nerve (Opens Z)ᵒᵖ ⟶ spaces.{u} ↦ g.app (op ⦋0⦌) (posetOpVertex V))
      (ι₁_sheafTransformation f)
  intro V hV c
  obtain ⟨z, hz⟩ := π₀.mk_surjective
    (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hG V))) c)
  obtain ⟨W, hWV, hYW, η, hη⟩ := hf V hV z
  refine ⟨W, hWV, hYW,
    spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hF W).symm)) (π₀.mk η), ?_⟩
  apply injective_spacesπ₀_map_eqToHom (hG W)
  change spacesπ₀.map _ (spacesπ₀.map (homMk ((verticalEdge W).map (sheafTransformation f))) _) =
    spacesπ₀.map _ (spacesπ₀.map (homMk ((horizontalEdge hWV).map (sheafTransformation f))) c)
  have hv : ((verticalEdge W).map (sheafTransformation f)).edge = (sheafValueMap f W).edge := by
    have h := congrArg SSet.yonedaEquiv (transformationEdge_sheafTransformation f W)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hh : ((horizontalEdge hWV).map (sheafTransformation f)).edge =
      (sheafRestriction G hWV).edge :=
    congrArg (fun g : nerve (Opens Z)ᵒᵖ ⟶ spaces.{u} ↦
      g.app (op ⦋1⦌) (nerve.edgeMk (homOfLE hWV).op).edge) (ι₁_sheafTransformation f)
  rw [spacesπ₀_map_homMk_of_edge_eq _ _ hv (hF W) (hG W)]
  refine Eq.trans ?_ (spacesπ₀_map_homMk_of_edge_eq _ _ hh (hG V) (hG W) c).symm
  erw [spacesπ₀_map_eqToHom_symm (hF W) (π₀.mk η)]
  erw [← hz]
  refine (spacesπ₀_map_homMk (sheafValueMap f W) (π₀.mk η)).trans (Eq.trans ?_
    (spacesπ₀_map_homMk (sheafRestriction G hWV) (π₀.mk z)).symm)
  exact ((mapπ₀_mk _ _).trans hη).trans (mapπ₀_mk _ _).symm

end Lifting

variable {X : Type u} [TopologicalSpace X]
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}

section Strict

variable (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)

/-- The map of germs along `Y` is an effective epimorphism exactly when the map of colimits of the
strict model is surjective on path components. -/
private theorem isEffectiveEpimorphism_germEdge_iff_strict {f : Edge F G}
    (h : AreHomotopic (sheafTransformation f) (strictTransformation K hK))
    (Y : Set (ULift.{u + 1} X)) :
    IsEffectiveEpimorphism (germEdge f Y) ↔
      haveI := kanComplex_colimit_of_filtered
        (prodIntervalIncl _ 0 ⋙ (openNbhdsInclusion (ULift.up ⁻¹' Y)).prod
          (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _
      haveI := kanComplex_colimit_of_filtered
        (prodIntervalIncl _ 1 ⋙ (openNbhdsInclusion (ULift.up ⁻¹' Y)).prod
          (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _
      Function.Surjective (mapπ₀ (colimMap (prodIntervalTransformation
        ((openNbhdsInclusion (ULift.up ⁻¹' Y)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K)))) := by
  have := small_nbhds Y
  let K' := (openNbhdsInclusion (ULift.up ⁻¹' Y)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  have := kanComplex_colimit_of_filtered (prodIntervalIncl _ 0 ⋙ K') fun _ ↦ hK _
  have := kanComplex_colimit_of_filtered (prodIntervalIncl _ 1 ⋙ K') fun _ ↦ hK _
  have hhom : AreHomotopic (SSet.yonedaEquiv.symm (germEdge f Y).edge)
      (SSet.yonedaEquiv.symm (spacesEdge (colimMap (prodIntervalTransformation K'))).edge) := by
    have h₁ : SSet.yonedaEquiv.symm (germEdge f Y).edge =
        transformationEdge (exists_isGermTransformation f Y).choose
          (simplicialRightConeVertex _) := by
      rw [germEdge, Edge.mk'_edge, Equiv.symm_apply_apply]
    have h₂ : transformationEdge (strictGermCone K hK Y) (simplicialRightConeVertex _) =
        SSet.yonedaEquiv.symm (spacesEdge (colimMap (prodIntervalTransformation K'))).edge := by
      rw [spacesEdge_eq_spacesEdgeOfHom, transformationEdge, strictGermCone, ← Category.assoc,
        lift_whiskerRight, SSet.const_comp, simplicialRightConeVertex_map,
        lift_apex_strictKanArrowCone]
    rw [h₁, ← h₂]
    have hQ := (exists_isGermTransformation f Y).choose_spec
    refine areHomotopic_transformationEdge_of_isColimitDiagram ?_ hQ.2 hQ.3
      (isColimitDiagram_ι₀_strictGermCone K hK Y) (isColimitDiagram_ι₁_strictGermCone K hK Y)
    rw [hQ.base, strictGermCone_base]
    exact h.comp_left _
  rw [isEffectiveEpimorphism_iff_of_areHomotopic hhom,
    isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀]

/-- A strict model which lifts path components near `Y` lifts path components of its vertices. -/
private theorem liftsComponents_strict {Y : Set (ULift.{u + 1} X)}
    (h : LiftsComponents (strictTransformation K hK) Y) (V : Opens X) (hV : ULift.up ⁻¹' Y ⊆ V)
    (z : (K.obj (op V, ULift.up 1)) _⦋0⦌) :
    ∃ (W : Opens X) (hWV : W ≤ V), ULift.up ⁻¹' Y ⊆ W ∧ ∃ η : (K.obj (op W, ULift.up 0)) _⦋0⦌,
      π₀.mk ((K.map (prodIntervalArrow (op W))).app _ η) =
        π₀.mk ((K.map ((homOfLE hWV).op, 𝟙 (ULift.up 1))).app _ z) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  have h₀ (W : Opens (ULift.{u + 1} X)) : (strictTransformation K hK).app _ (cylVertex₀ W) =
      spaces.ofKan ((strictKanDiagram K hK).obj (op (φ W), ULift.up 0)) :=
    (congrArg (fun g : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ spaces.{u} ↦
      g.app (op ⦋0⦌) (posetOpVertex W)) (ι₀_strictTransformation K hK)).trans
        (strictPresheafDiagram_vertex _ _ _ W)
  have h₁ (W : Opens (ULift.{u + 1} X)) : (strictTransformation K hK).app _ (cylVertex₁ W) =
      spaces.ofKan ((strictKanDiagram K hK).obj (op (φ W), ULift.up 1)) :=
    (congrArg (fun g : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ spaces.{u} ↦
      g.app (op ⦋0⦌) (posetOpVertex W)) (ι₁_strictTransformation K hK)).trans
        (strictPresheafDiagram_vertex _ _ _ W)
  have hY : Y ⊆ φ.symm V := fun y hy ↦ hV (show ULift.up y.down ∈ Y from hy)
  obtain ⟨W, hWV, hYW, d, hd⟩ := h (φ.symm V) hY
    (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (h₁ (φ.symm V))).symm) (π₀.mk z))
  obtain ⟨η, hη⟩ := π₀.mk_surjective
    (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (h₀ W))) d)
  refine ⟨φ W, φ.monotone hWV, fun x hx ↦ hYW hx, η, ?_⟩
  have hv : ((verticalEdge W).map (strictTransformation K hK)).edge =
      (spacesEdgeOfHom ((strictKanDiagram K hK).map (prodIntervalArrow (op (φ W))))).edge := by
    have h := congrArg SSet.yonedaEquiv (transformationEdge_strictTransformation K hK W)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hh : ((horizontalEdge hWV).map (strictTransformation K hK)).edge =
      (spacesEdgeOfHom ((strictKanDiagram K hK).map
        (X := (op V, ULift.up 1)) (Y := (op (φ W), ULift.up 1))
        ((homOfLE (φ.monotone hWV)).op, 𝟙 _))).edge :=
    (congrArg (fun g : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ spaces.{u} ↦
      g.app (op ⦋1⦌) (nerve.edgeMk (homOfLE hWV).op).edge) (ι₁_strictTransformation K hK)).trans
        ((strictPresheafDiagram_edge _ _ _ hWV).trans
          (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
            (ComposableArrows.ext₁ rfl rfl rfl)))
  let g₁ := (strictKanDiagram K hK).map (prodIntervalArrow (op (φ W)))
  let g₂ := (strictKanDiagram K hK).map (X := (op V, ULift.up 1)) (Y := (op (φ W), ULift.up 1))
    ((homOfLE (φ.monotone hWV)).op, 𝟙 _)
  have hA := spacesπ₀_map_homMk_of_edge_eq _ (spacesEdgeOfHom g₁) hv (h₀ W) (h₁ W) d
  have hB := spacesπ₀_map_homMk_of_edge_eq _ (spacesEdgeOfHom g₂) hh (h₁ (φ.symm V)) (h₁ W)
    (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (h₁ (φ.symm V))).symm) (π₀.mk z))
  have hC := spacesπ₀_map_eqToHom_symm (h₁ (φ.symm V)) (π₀.mk z)
  have e₁ : spacesπ₀.map (homMk (spacesEdgeOfHom g₁)) (π₀.mk η) =
      π₀.mk ((K.map (prodIntervalArrow (op (φ W)))).app _ η) :=
    (spacesπ₀_map_homMk _ _).trans (by rw [spacesHom_spacesEdgeOfHom]; exact mapπ₀_mk _ _)
  have e₂ : spacesπ₀.map (homMk (spacesEdgeOfHom g₂)) (π₀.mk z) =
      π₀.mk ((K.map ((homOfLE (φ.monotone hWV)).op, 𝟙 (ULift.up 1))).app _ z) :=
    (spacesπ₀_map_homMk _ _).trans (by rw [spacesHom_spacesEdgeOfHom]; exact mapπ₀_mk _ _)
  refine e₁.symm.trans ?_
  refine (congrArg (fun x ↦ spacesπ₀.map (homMk (spacesEdgeOfHom g₁)) x) hη).trans ?_
  refine hA.symm.trans ?_
  refine (congrArg (fun x ↦ spacesπ₀.map (eqToHom
    (congrArg HomotopyCategory.mk (h₁ W))) x) hd).trans ?_
  refine hB.trans ?_
  refine (congrArg (fun x ↦ spacesπ₀.map (homMk (spacesEdgeOfHom g₂)) x) hC).trans ?_
  exact e₂

end Strict

/-- **Maps of germs which lift path components are effective epimorphisms.** Let `f : F ⟶ G` be a
morphism of sheaves of spaces and `Y` a subset. Suppose that for every open neighbourhood `V` of
`Y` and every section `η₀ ∈ G(V)` there are an open neighbourhood `W ⊆ V` of `Y` and a section
`η ∈ F(W)` such that `f(η)` and `η₀|_W` lie in the same path component of `G(W)`. Then the map of
germs `colim_{Y ⊆ V} F(V) ⟶ colim_{Y ⊆ V} G(V)` is an effective epimorphism of spaces, that is,
it is surjective on path components. -/
theorem isEffectiveEpimorphism_germEdge {f : Edge F G} {Y : Set (ULift.{u + 1} X)}
    (hf : LiftsSectionComponents f Y) : IsEffectiveEpimorphism (germEdge f Y) := by
  obtain ⟨K, hK, h⟩ := exists_strictTransformation_areHomotopic f
  have hs := liftsComponents_strict K hK
    ((liftsComponents_sheafTransformation hf).of_areHomotopic h)
  rw [isEffectiveEpimorphism_germEdge_iff_strict K hK h Y]
  refine surjective_mapπ₀_colimMap _ fun V z ↦ ?_
  obtain ⟨W, hWV, hYW, η, hη⟩ := hs V.unop.1 V.unop.2 z
  exact ⟨op ⟨W, hYW⟩, (homOfLE hWV : (⟨W, hYW⟩ : {V : Opens X // ULift.up ⁻¹' Y ⊆ V}) ⟶
    V.unop).op, η, hη⟩

/-- **HTT Corollary 7.1.5.6, with the case `n = 0` in the form of HTT Corollary 7.1.5.5.** Let `S`
be a class of data as in the corollary. Suppose that for every datum in `S` the morphism
`u : F ⟶ i_* G` lifts path components of sections near `Y` (the content of HTT Corollary 7.1.5.5),
and that the maps `α_F` for data in `S` are closed under fibre products. Then for every datum in
`S` the map `α_F : colim_{Y ⊆ U} F(U) ⟶ G(Y)` is an equivalence. -/
theorem ClosedGermDatum.isGermEquivalence_of_liftsSectionComponents (S : Set ClosedGermDatum.{u})
    (h0 : ∀ d ∈ S, LiftsSectionComponents d.u d.liftedY)
    (hstep : IsFiberProductClosed fun d : S ↦ d.1.α) {d : ClosedGermDatum.{u}} (hd : d ∈ S) :
    IsGermEquivalence d.u d.liftedY :=
  ClosedGermDatum.isGermEquivalence_of_isFiberProductClosed S
    (fun d hd ↦ isEffectiveEpimorphism_germEdge (h0 d hd)) hstep hd

/-! ### HTT Corollary 7.1.5.5 as path lifting -/

/-- An edge of `spaces` whose simplex is degenerate at `c` is, up to the identifications of its
endpoints with `c`, the identity. -/
private theorem spacesHom_app_of_edge_eq_id {a b c : spaces.{u} _⦋0⦌} (e : Edge a b)
    (h : e.edge = (Edge.id c).edge) (ha : a = c) (hb : b = c)
    (x : (spaces.vertexEquiv a).obj _⦋0⦌) :
    (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hb)).app _ ((spacesHom e).hom.app _ x) =
      (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) ha)).app _ x := by
  subst ha hb
  obtain rfl : e = Edge.id _ := Edge.ext h
  rw [spacesHom_id]
  rfl

/-- A sheaf takes a morphism `op A ⟶ op B` between two copies of the whole space to the identity
edge. -/
private theorem sheafDiagram_mk₁_eq_id {Z : Type v} [TopologicalSpace Z] {C : SSet.{v}}
    (G : (sheavesOfSpace Z C : SSet.{v}) _⦋0⦌) {A B : Opens Z} (g : op A ⟶ op B) (hA : A = ⊤)
    (hB : B = ⊤) :
    (sheafDiagram G).app (op ⦋1⦌) (ComposableArrows.mk₁ g) = (Edge.id (sheafValue G ⊤)).edge := by
  subst hA hB
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  exact congrArg Edge.edge ((congrArg (fun e ↦ Edge.map e (sheafDiagram G))
    (nerve.edgeMk_id (op (⊤ : Opens Z)))).trans (Edge.map_id _ _))

/-- Equal path components after an identification of simplicial sets. -/
private theorem π₀_mk_eq_of_eqToHom {A B : SSet.{u}} (p : A = B) {x y : A _⦋0⦌}
    (h : π₀.mk ((eqToHom p).app _ x) = π₀.mk ((eqToHom p).app _ y)) : π₀.mk x = π₀.mk y := by
  subst p
  exact h

namespace ClosedGermDatum

/-- The inclusion `i : Y ⟶ X` of a datum, on universe lifts. -/
abbrev incl (d : ClosedGermDatum.{u}) : C(ULift.{u + 1} d.Y, ULift.{u + 1} d.X) :=
  uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(d.Y, d.X))

/-- The conclusion of
[HTT Corollary 7.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725) for a datum:
every global section `η₀` of `G` is, up to a path, the image under `u` of a section `η ∈ F(U)` on
an open neighbourhood `U` of `Y`. Here `(i_* G)(U) = G(i⁻¹ U) = G(Y)`. This is
the conclusion of `exists_open_section_samePathComponent_of_cellularRepresentation`, which derives
it from a cellular pullback representation of `(F, G, u)` (the input that HTT Corollary 7.1.4.4 and
Proposition 7.1.5.1 provide in the printed proof). -/
@[expose] def ExtendsSectionComponents (d : ClosedGermDatum.{u}) : Prop :=
  ∀ η₀ : (sheafSections d.G ⊤) _⦋0⦌,
    ∃ (U : Opens (ULift.{u + 1} d.X)) (hpre : preimageOpens d.incl U = ⊤)
      (η : (sheafSections d.F U) _⦋0⦌),
      π₀.mk ((eqToHom (by rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
          sheafSections ((sheafDirectImage d.incl spaces.{u}).app (op ⦋0⦌) d.G) U ⟶
            sheafSections d.G ⊤).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap d.u U)).hom.app (op ⦋0⦌) η)) = π₀.mk η₀

private theorem preimageOpens_incl_eq_top (d : ClosedGermDatum.{u})
    {U : Opens (ULift.{u + 1} d.X)} (hU : d.liftedY ⊆ U) : preimageOpens d.incl U = ⊤ := by
  ext ⟨y⟩
  exact ⟨fun _ ↦ trivial, fun _ ↦ hU (show y.1 ∈ d.Y from y.2)⟩

private theorem liftedY_subset_of_preimageOpens_incl_eq_top (d : ClosedGermDatum.{u})
    {U : Opens (ULift.{u + 1} d.X)} (hU : preimageOpens d.incl U = ⊤) : d.liftedY ⊆ U :=
  fun x hx ↦ (show (⟨⟨x.down, hx⟩⟩ : ULift.{u + 1} d.Y) ∈ preimageOpens d.incl U from
    hU ▸ trivial)

/-- **HTT Corollary 7.1.5.5 gives path lifting near `Y`.** If every global section of `G` is, up
to a path, the image of a section of `F` near `Y`, then `u : F ⟶ i_* G` lifts path components of
sections near `Y`. -/
theorem liftsSectionComponents_of_extendsSectionComponents (d : ClosedGermDatum.{u})
    (h : d.ExtendsSectionComponents) : LiftsSectionComponents d.u d.liftedY := by
  let H := (sheafDirectImage d.incl spaces.{u}).app (op ⦋0⦌) d.G
  have hval {U : Opens (ULift.{u + 1} d.X)} (hU : preimageOpens d.incl U = ⊤) :
      sheafValue H U = sheafValue d.G ⊤ := by
    rw [sheafValue_sheafDirectImage, hU]
  have hres {W V : Opens (ULift.{u + 1} d.X)} (hWV : W ≤ V) (hV : preimageOpens d.incl V = ⊤)
      (hW : preimageOpens d.incl W = ⊤) (x : (sheafSections H V) _⦋0⦌) :
      (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) (hval hW))).app _
          ((spacesHom (sheafRestriction H hWV)).hom.app _ x) =
        (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) (hval hV))).app _ x := by
    refine spacesHom_app_of_edge_eq_id _ ?_ (hval hV) (hval hW) x
    change (sheafDiagram H).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hWV).op) = _
    rw [sheafDiagram_sheafDirectImage]
    let P := (preimageOpens d.incl).monotone.functor.op
    have e : (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hWV).op) =
        ComposableArrows.mk₁ (P.map (homOfLE hWV).op) :=
      ComposableArrows.ext₁ rfl rfl rfl
    exact (congrArg ((sheafDiagram d.G).app (op ⦋1⦌)) e).trans
      (sheafDiagram_mk₁_eq_id d.G (P.map (homOfLE hWV).op) hV hW)
  intro V hV η₀
  have hpreV := d.preimageOpens_incl_eq_top hV
  obtain ⟨U, hpre, η, hη⟩ := h ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
    (hval hpreV))).app _ η₀)
  have hYU := d.liftedY_subset_of_preimageOpens_incl_eq_top hpre
  have hYW : d.liftedY ⊆ (U ⊓ V : Opens (ULift.{u + 1} d.X)) := fun x hx ↦ ⟨hYU hx, hV hx⟩
  have hpreW := d.preimageOpens_incl_eq_top hYW
  refine ⟨U ⊓ V, inf_le_right, hYW,
    (sheafSectionsRestriction d.F (inf_le_left : U ⊓ V ≤ U)).app _ η, ?_⟩
  refine π₀_mk_eq_of_eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) (hval hpreW)) ?_
  rw [hres inf_le_right hpreV hpreW, ← hη, ← hres inf_le_left hpre hpreW, ← mapπ₀_mk,
    ← mapπ₀_mk (eqToHom _)]
  refine congrArg _ ?_
  have hnat := mapπ₀_sheafSectionsMap_restriction d.u (inf_le_left : U ⊓ V ≤ U) (π₀.mk η)
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk] at hnat
  exact hnat

/-- The conclusion of `exists_open_section_samePathComponent_of_cellularRepresentation` (HTT
Corollary 7.1.5.5), stated verbatim for its variables, is the condition
`ExtendsSectionComponents` for the corresponding datum. -/
theorem extendsSectionComponents_mk {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {iStarF : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {r : SSet.Edge F
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌) iStarF)}
    (h : ∀ η₀ : (sheafSections iStarF ⊤) _⦋0⦌,
      ∃ (U : Opens (ULift.{u + 1} X))
        (hpre : preimageOpens
          (uliftContinuousMap.{u, u + 1}
            (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X))) U = ⊤)
        (η : (sheafSections F U) _⦋0⦌),
        π₀.mk ((eqToHom (by
          rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
            sheafSections ((sheafDirectImage _ spaces.{u}).app (op ⦋0⦌) iStarF) U ⟶
              sheafSections iStarF ⊤).app (op ⦋0⦌)
          ((spacesHom (sheafValueMap r U)).hom.app (op ⦋0⦌) η)) = π₀.mk η₀) :
    (ClosedGermDatum.mk X Y hY F iStarF r).ExtendsSectionComponents :=
  h

/-- **HTT Corollary 7.1.5.6, with the case `n = 0` given by HTT Corollary 7.1.5.5.** Let `S` be a
class of data as in the corollary. Suppose that every datum in `S` satisfies the conclusion of HTT
Corollary 7.1.5.5 (`ExtendsSectionComponents`) and that the maps `α_F` for data in `S` are closed
under fibre products. Then for every datum in `S` the map `α_F : colim_{Y ⊆ U} F(U) ⟶ G(Y)` is an
equivalence. -/
theorem isGermEquivalence_of_extendsSectionComponents (S : Set ClosedGermDatum.{u})
    (h0 : ∀ d ∈ S, d.ExtendsSectionComponents)
    (hstep : IsFiberProductClosed fun d : S ↦ d.1.α) {d : ClosedGermDatum.{u}} (hd : d ∈ S) :
    IsGermEquivalence d.u d.liftedY :=
  isGermEquivalence_of_liftsSectionComponents S
    (fun d hd ↦ d.liftsSectionComponents_of_extendsSectionComponents (h0 d hd)) hstep hd

/-- A datum with a cellular pullback representation satisfies the conclusion of HTT Corollary
7.1.5.5, by `exists_open_section_samePathComponent_of_cellularRepresentation`. -/
theorem extendsSectionComponents_of_cellularRepresentation (d : ClosedGermDatum.{u})
    (R : CellularClosedPullbackRepresentation (X := TopCat.of d.X) d.isClosed d.F d.G d.u) :
    d.ExtendsSectionComponents :=
  extendsSectionComponents_mk (X := d.X) (Y := d.Y) d.isClosed (F := d.F) (iStarF := d.G)
    (r := d.u) (exists_open_section_samePathComponent_of_cellularRepresentation
      (X := TopCat.of d.X) d.isClosed R)

/-- **HTT Corollary 7.1.5.6 for data with a cellular pullback representation.** Let `S` be a class
of data as in the corollary. Suppose that every datum in `S` has a cellular pullback representation
(`CellularClosedPullbackRepresentation`, the hypothesis of the Book's form of HTT Corollary 7.1.5.5)
and that the maps `α_F` for data in `S` are closed under fibre products. Then for every datum in
`S` the map `α_F : colim_{Y ⊆ U} F(U) ⟶ G(Y)` is an equivalence. -/
theorem isGermEquivalence_of_cellularRepresentation (S : Set ClosedGermDatum.{u})
    (h0 : ∀ d ∈ S,
      Nonempty (CellularClosedPullbackRepresentation (X := TopCat.of d.X) d.isClosed d.F d.G d.u))
    (hstep : IsFiberProductClosed fun d : S ↦ d.1.α) {d : ClosedGermDatum.{u}} (hd : d ∈ S) :
    IsGermEquivalence d.u d.liftedY :=
  isGermEquivalence_of_extendsSectionComponents S
    (fun d hd ↦ d.extendsSectionComponents_of_cellularRepresentation (h0 d hd).some) hstep hd

end ClosedGermDatum

end

end HigherToposTheory
