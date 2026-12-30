module

public import HigherToposTheory.Chapter6.NativeRealizationArrow
import all HigherToposTheory.Chapter6.SpacesSliceChart
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport

/-!
# Realization of an arrow-category diagram

For the spaces step of HTT Lemma 6.5.3.10, extract the literal apex edge
of a transformation of colimit cones, with its represented Kan map.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

set_option backward.isDefEq.respectTransparency false in
/-- Every edge of spaces is represented on the specified endpoint complexes,
with equality of simplicial maps, not just equality in the homotopy category. -/
theorem exists_spacesEdge {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y) :
    ∃ f : (spaces.vertexEquiv x).obj ⟶ (spaces.vertexEquiv y).obj,
      SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm
        (@spacesEdge _ _ (spaces.vertexEquiv x).property (spaces.vertexEquiv y).property f).edge := by
  let D := simplicialEnrichmentULift.{u,u+1} KanCat.{u}
  let i := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}
  let X := spaces.vertexEquiv x
  let Y := spaces.vertexEquiv y
  have h (z : spaces.{u} _⦋0⦌) :
      coherentNerveVertexEquiv D (i.inv.app _ z) = spaces.vertexEquiv z := by
    apply (coherentNerveVertexEquiv D).symm.injective
    rw [Equiv.symm_apply_apply]
    apply (ConcreteCategory.bijective_of_isIso (i.hom.app _)).injective
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id,
      simplicialNerveEnrichmentULiftIso_ofObjects]
    exact (spaces.ofKan_vertexEquiv z).symm
  let a : CoherentNerveEdge (C := D) X Y := ⟨SSet.yonedaEquiv.symm e.edge ≫ i.inv, by
    constructor
    · change coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ _)) = _
      rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact h x
    · change coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ _)) = _
      rw [← Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact h y⟩
  let E := (eHomEquiv SSet.{u} (X := X) (Y := Y)).trans
    ((SplitUniverseQuillen.liftPointEquiv.{u,u+1} _).trans (SSet.unitHomEquiv _))
  let g : X ⟶ Y := E.symm (coherentNerveEdgeEquiv (C := D) X Y a)
  refine ⟨g.hom, ?_⟩
  rw [spacesEdge_eq_coherentNerveEdgeOfPoint, coherentNerveEdgeOfPoint_eq]
  change _ = ((coherentNerveEdgeEquiv (C := D) X Y).symm (E g)).val ≫ i.hom
  rw [show E g = _ from E.apply_symm_apply _, Equiv.symm_apply_apply]
  dsimp only [a]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {K : SSet.{u+1}}
  (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj spaces.{u})

/-- The actual transformation in right-cylinder convention. -/
@[expose] def conePrism := (β_ _ _).hom ≫ uncurry α

theorem conePrism_zero : SSet.ι₀ ≫ conePrism α = α ≫ arrowEndpoint _ 0 := by
  rw [conePrism, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
    ← curry_arrowEndpoint, curry_uncurry]

theorem conePrism_one : SSet.ι₁ ≫ conePrism α = α ≫ arrowEndpoint _ 1 := by
  rw [conePrism, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
    ← curry_arrowEndpoint, curry_uncurry]

/-- The apex side is the literal arrow vertex of the cone transformation. -/
theorem conePrism_apex :
    (simplicialRightConePoint.app K ▷ Δ[1]) ≫ conePrism α = snd _ _ ≫
      SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := K) α)).edge := by
  let j := simplicialRightConePoint.app K
  change _ = snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (j ≫ α)))))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_natural_left,
    conePrism, ← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
  have h : snd (Δ[0] : SSet.{u+1}) Δ[1] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) =
      (β_ _ _).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ((reassoc_of% h) _).symm

/-- The arrow of the native apex on the original, unlifted endpoint complexes. -/
theorem exists_apexSide :
    ∃ f : (coneKan (K := K) (α ≫ arrowEndpoint _ 0)).obj ⟶
        (coneKan (K := K) (α ≫ arrowEndpoint _ 1)).obj,
      (simplicialRightConePoint.app K ▷ Δ[1]) ≫ conePrism α =
        apexSide (K := K) (c := α ≫ arrowEndpoint _ 0) (e := α ≫ arrowEndpoint _ 1) f ∧
      SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := K) α)).edge =
        SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan (K := K) (α ≫ arrowEndpoint _ 0)).property
          (coneKan (K := K) (α ≫ arrowEndpoint _ 1)).property f).edge := by
  obtain ⟨f, hf⟩ := exists_spacesEdge (arrowVertexEdge (colimitConeApex (K := K) α))
  refine ⟨f, ?_, hf⟩
  rw [conePrism_apex, hf]
  rfl

variable [FunctorToTypes.Small.{u} K]
  (h₀ : IsColimitDiagram (α ≫ arrowEndpoint _ 0))
  (h₁ : IsColimitDiagram (α ≫ arrowEndpoint _ 1))

include h₀ h₁ in
/-- An arbitrary arrow-category colimit extension computes the same arrow
as a right prism extending the given transformation. Only the restrictions
to the diagram (not the apex arrows) need to agree. -/
theorem areHomotopic_arrowVertex_of_prism
    {c e : simplicialRightCone K ⟶ spaces.{u}}
    (hc : IsColimitDiagram c) (he : IsColimitDiagram e)
    (T : simplicialRightCone K ⊗ Δ[1] ⟶ spaces.{u})
    (t₀ : SSet.ι₀ ≫ T = c) (t₁ : SSet.ι₁ ≫ T = e)
    (hbase : (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ conePrism α =
      (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ T)
    (g : (coneKan c).obj ⟶ (coneKan e).obj)
    (hg : (simplicialRightConePoint.app K ▷ Δ[1]) ≫ T = apexSide (c := c) (e := e) g) :
    AreHomotopic (SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := K) α)).edge)
      (SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan c).property (coneKan e).property g).edge) := by
  obtain ⟨f, hf, h⟩ := exists_apexSide α
  rw [h]
  exact areHomotopic_apex_of_same_prism h₀ h₁ hc he (conePrism α) T
    (conePrism_zero α) (conePrism_one α) t₀ t₁ hbase f g hf hg

include h₀ h₁ in
/-- On a shared base transformation the actual apex edges agree in the
arrow ∞-category, without specifying any Kan representatives. -/
theorem areHomotopic_arrowVertex_of_same_base
    (γ : simplicialRightCone K ⟶ (ihom Δ[1]).obj spaces.{u})
    (g₀ : IsColimitDiagram (γ ≫ arrowEndpoint _ 0))
    (g₁ : IsColimitDiagram (γ ≫ arrowEndpoint _ 1))
    (hbase : simplicialRightConeDiagram.app K ≫ α = simplicialRightConeDiagram.app K ≫ γ) :
    AreHomotopic (SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := K) α)).edge)
      (SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := K) γ)).edge) := by
  obtain ⟨g, hg, h⟩ := exists_apexSide γ
  rw [h]
  refine areHomotopic_arrowVertex_of_prism α h₀ h₁ g₀ g₁ (conePrism γ)
    (conePrism_zero γ) (conePrism_one γ) ?_ g hg
  simp only [conePrism, ← Category.assoc, BraidedCategory.braiding_naturality_left]
  rw [Category.assoc, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left, hbase]

end HigherToposTheory.RealizationConnectivity
