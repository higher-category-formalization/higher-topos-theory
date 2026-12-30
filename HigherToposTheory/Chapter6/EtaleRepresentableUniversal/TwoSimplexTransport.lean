module

public import HigherToposTheory.Chapter1.CoherentTriangleHom
public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import HigherToposTheory.Chapter3.StraighteningJoinedSimplices
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter5.CoherentNerveTriangles
public import HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
public import HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter6.UniversalCartesianTransport

/-!
# Two-simplex straightening transport for the ambient universal fibration

This module provides the shared 2-simplex transport engine used by both `TautSlicePullback` and
`BaseChange` in the proof of HTT Remark 6.3.5.26:

Given any 2-simplex `τ : Δ[2] ⟶ ambientUniversalProjection.{u}.left` lying over
`σ : Δ[2] ⟶ ambientOppositeCatInfinity.{u}`, its straightening transpose under
`coherentStraighteningAdjunction` sends the 4-element path poset `Path (0 : Fin 4) 3` of
`cosimplicialThickening.obj ⦋3⦌` into the fiber `(ambientMarkedValue C₀).obj = C₀↑`.
The two 2-simplices `{0,3} ⊆ {0,2,3} ⊆ {0,1,2,3}` and `{0,3} ⊆ {0,1,3} ⊆ {0,1,2,3}` share the
diagonal `{0,3} ⊆ {0,1,2,3}` and immediately yield the homotopy-category square identity
`homMk e₀₂ ≫ homMk (α_σ)_{x₂} = homMk e₀₁ ≫ homMk (e₁₂.map F₀₁)` (`ambientUniversal_twoSimplex_square`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open SimplicialThickening
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev ambB : SmallSimplicialCategory.{u + 1} := ambientOppositeQuasicategories.{u}
abbrev ambS : SSet.{u + 1} := ambientOppositeCatInfinity.{u}
abbrev ambCounit : coherentRealization.obj ambS.{u} ⟶ ambB.{u} :=
  coherentRealizationAdjunction.counit.app ambB.{u}

/-- The ordinary coherent straightening transpose of a morphism `m : Over.mk p ⟶ ambientUniversalProjection.{u}`. -/
def ambientStraighteningTranspose {X : SSet.{u + 1}} {p : X ⟶ ambientOppositeCatInfinity.{u}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{u}) :
    (coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk p) ⟶
      ambientMarkedEvaluation.{u}.diagram :=
  ((coherentStraighteningAdjunction ambCounit.{u}).homEquiv
    (Over.mk p) ambientMarkedEvaluation.{u}.diagram).symm m

/-- The straightened label of a vertex `v : Δ[0] ⟶ ambientUniversalProjection.{u}.left` equals
the coherent nerve vertex of its projection `v ≫ ambientUniversalProjection.{u}.hom`. -/
theorem straighteningLabel_ambient_eq (v : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    straighteningLabel (v ≫ ambientUniversalProjection.{u}.hom) ambCounit.{u}
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (v ≫ ambientUniversalProjection.{u}.hom)) := by
  let σ₀ := v ≫ ambientUniversalProjection.{u}.hom
  have hGen := coherentRealizationAdjunction_generator (X := ambS.{u}) (C := ambB.{u})
    ambCounit.{u} σ₀
  have hAdj : coherentRealizationAdjunction.homEquiv ambS.{u} ambB.{u} ambCounit.{u} = 𝟙 ambS.{u} := by
    rw [Adjunction.homEquiv_unit]
    exact coherentRealizationAdjunction.right_triangle_components ambB.{u}
  rw [hAdj] at hGen
  have hApp : (𝟙 ambS.{u} : ambS.{u} ⟶ ambS.{u}).app (op ⦋0⦌) (SSet.yonedaEquiv σ₀) =
      SSet.yonedaEquiv σ₀ := rfl
  rw [hApp] at hGen
  rw [coherentNerveVertexEquiv_eval, hGen]
  rw [straighteningLabel_eq]
  change ambCounit.{u}.obj (RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (σ₀.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))))) =
    (coherentRealization.map σ₀ ≫ ambCounit.{u}).obj
      ((coherentRealizationStdSimplexIso.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩)
  change ambCounit.{u}.obj (RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (σ₀.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))))) =
    ambCounit.{u}.obj ((coherentRealization.map σ₀).obj
      ((coherentRealizationStdSimplexIso.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩))
  congr 1
  rw [← RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso σ₀
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))]
  congr 1
  have hInj : Function.Injective (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u + 1})) :=
    (coherentRealizationObjectsIso.app (Δ[0] : SSet.{u + 1})).toEquiv.injective
  apply hInj
  dsimp only [RightMappingComparison.vertex]
  have hInvId : (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u + 1}))
      ((coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 1}))
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app (Δ[0] : SSet.{u + 1}))
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
  refine Eq.trans hInvId ?_
  rw [coherentRealizationObjectsIso_stdSimplex]
  have hi := congrArg (fun g : cosimplicialThickening.obj ⦋0⦌ ⟶ cosimplicialThickening.obj ⦋0⦌ ↦
      g.obj ⟨⟨0⟩⟩) (coherentRealizationStdSimplexIso.app ⦋0⦌).inv_hom_id
  change (coherentRealizationStdSimplexIso.hom.app ⦋0⦌).obj
      ((coherentRealizationStdSimplexIso.inv.app ⦋0⦌).obj ⟨⟨0⟩⟩) = ⟨⟨0⟩⟩ at hi
  rw [hi]
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl

/-- For any `n`-simplex `σ : Δ[n] ⟶ ambientOppositeCatInfinity.{u}`, the functor
`coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫ coherentRealization.map σ ≫ ambCounit`
is strictly equal to `SSet.yonedaEquiv σ`. -/
theorem coherentRealization_comp_ambCounit_eq {n : ℕ}
    (σ : (Δ[n] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫ coherentRealization.map σ ≫ ambCounit.{u} =
      SSet.yonedaEquiv σ := by
  have hGen := coherentRealizationAdjunction_generator (X := ambS.{u}) (C := ambB.{u})
    ambCounit.{u} σ
  have hAdj : coherentRealizationAdjunction.homEquiv ambS.{u} ambB.{u} ambCounit.{u} = 𝟙 ambS.{u} := by
    rw [Adjunction.homEquiv_unit]
    exact coherentRealizationAdjunction.right_triangle_components ambB.{u}
  rw [hAdj] at hGen
  exact hGen.symm

/-- For any `n`-simplex `σ` and any `i : Fin (n + 1)`, the object of `straighteningJoinedOrdinalSimplex σ ambCounit (𝟙 Δ[n])`
at `⟨⟨i.castSucc⟩⟩` is `(coherentRelativeConeBase σ ambCounit).obj ((SSet.yonedaEquiv σ).obj ⟨⟨i⟩⟩)`. -/
theorem joinedOrdinal_obj_castSucc {n : ℕ}
    (σ : (Δ[n] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) (i : Fin (n + 1)) :
    (straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 (Δ[n] : SSet.{u + 1}))).obj
        ⟨⟨i.castSucc⟩⟩ =
      (coherentRelativeConeBase σ ambCounit.{u}).obj ((SSet.yonedaEquiv σ).obj ⟨⟨i⟩⟩) := by
  have hInl : (cosimplicialThickening.map (inl' ⦋n⦌ ⦋0⦌)).obj ⟨⟨i⟩⟩ =
      (⟨⟨i.castSucc⟩⟩ : cosimplicialThickening.obj ⦋n + 1⦌) := rfl
  rw [← hInl]
  change (cosimplicialThickening.map (inl' ⦋n⦌ ⦋0⦌) ≫
    straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[n])).obj ⟨⟨i⟩⟩ = _
  unfold straighteningJoinedOrdinalSimplex
  rw [← Category.assoc, coherentRealizationStdSimplexIso.inv.naturality, Category.assoc]
  change (coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫
    coherentRealization.map (stdSimplex.map (inl' ⦋n⦌ ⦋0⦌)) ≫
    straighteningJoinedSimplex σ ambCounit.{u} (𝟙 Δ[n])).obj ⟨⟨i⟩⟩ = _
  rw [straighteningJoinedSimplex_oldFace, Category.id_comp]
  have hEq : coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫
      coherentRealization.map σ ≫ ambCounit.{u} ≫ coherentRelativeConeBase σ ambCounit.{u} =
      SSet.yonedaEquiv σ ≫ coherentRelativeConeBase σ ambCounit.{u} := by
    rw [← Category.assoc, ← Category.assoc,
      Category.assoc (coherentRealizationStdSimplexIso.inv.app ⦋n⦌),
      coherentRealization_comp_ambCounit_eq σ]
  rw [hEq]
  rfl

/-- The last object of `straighteningJoinedOrdinalSimplex σ ambCounit (𝟙 Δ[n])` is the apex of the
relative cone. -/
theorem joinedOrdinal_obj_last {n : ℕ}
    (σ : (Δ[n] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 (Δ[n] : SSet.{u + 1}))).obj
        ⟨⟨Fin.last (n + 1)⟩⟩ =
      coherentRelativeConeApex σ ambCounit.{u} := by
  unfold straighteningJoinedOrdinalSimplex
  have hApex := straighteningJoinedSimplex_apex σ ambCounit.{u} (𝟙 (Δ[n] : SSet.{u + 1}))
  change (straighteningJoinedSimplex σ ambCounit.{u} (𝟙 (Δ[n] : SSet.{u + 1}))).obj
      ((coherentRealizationStdSimplexIso.inv.app ⦋n + 1⦌).obj ⟨⟨Fin.last (n + 1)⟩⟩) = _
  refine Eq.trans ?_ hApex
  congr 1
  have hInj : Function.Injective (coherentRealizationObjectsIso.hom.app (Δ[n + 1] : SSet.{u + 1})) :=
    (coherentRealizationObjectsIso.app (Δ[n + 1] : SSet.{u + 1})).toEquiv.injective
  apply hInj
  have hInvId : (coherentRealizationObjectsIso.hom.app (Δ[n + 1] : SSet.{u + 1}))
      ((coherentRealizationObjectsIso.inv.app (Δ[n + 1] : SSet.{u + 1}))
        (SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋0⦌)))) =
      SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋0⦌)) :=
    ConcreteCategory.congr_hom
      (coherentRealizationObjectsIso.inv_hom_id_app (Δ[n + 1] : SSet.{u + 1}))
      (SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋0⦌)))
  change (coherentRealizationObjectsIso.hom.app (Δ[n + 1] : SSet.{u + 1}))
      ((coherentRealizationStdSimplexIso.inv.app ⦋n + 1⦌).obj ⟨⟨Fin.last (n + 1)⟩⟩) =
    (coherentRealizationObjectsIso.hom.app (Δ[n + 1] : SSet.{u + 1}))
      ((coherentRealizationObjectsIso.inv.app (Δ[n + 1] : SSet.{u + 1}))
        (SSet.yonedaEquiv (stdSimplex.map (inr' ⦋n⦌ ⦋0⦌))))
  rw [hInvId, coherentRealizationObjectsIso_stdSimplex]
  have hi := congrArg (fun g : cosimplicialThickening.obj ⦋n + 1⦌ ⟶
      cosimplicialThickening.obj ⦋n + 1⦌ ↦ g.obj ⟨⟨Fin.last (n + 1)⟩⟩)
    (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv_hom_id
  change (coherentRealizationStdSimplexIso.hom.app ⦋n + 1⦌).obj
      ((coherentRealizationStdSimplexIso.inv.app ⦋n + 1⦌).obj ⟨⟨Fin.last (n + 1)⟩⟩) =
      ⟨⟨Fin.last (n + 1)⟩⟩ at hi
  rw [hi]
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j
  change Fin.last (n + 1) = (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0
  rfl

/-- The straightened vertex of `v : Δ[0] ⟶ ambientUniversalProjection.{u}.left` in the fiber
`(ambientMarkedValue ((SSet.yonedaEquiv (v ≫ p)).obj ⟨⟨0⟩⟩)).obj`. -/
def straightenedVertex (v : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    (Δ[0] : SSet.{u + 1}) ⟶
      (ambientMarkedValue ((SSet.yonedaEquiv (v ≫ ambientUniversalProjection.{u}.hom)).obj
        ⟨⟨0⟩⟩)).obj :=
  let σ₀ := v ≫ ambientUniversalProjection.{u}.hom
  let a := ambientStraighteningTranspose (Over.homMk v rfl : Over.mk σ₀ ⟶ ambientUniversalProjection.{u})
  let b := (SSet.yonedaEquiv σ₀).obj ⟨⟨0⟩⟩
  thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
      (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
    homMap (straighteningJoinedOrdinalSimplex σ₀ ambCounit.{u} (𝟙 Δ[0]))
      (joinedOrdinal_obj_castSucc σ₀ 0) (joinedOrdinal_obj_last σ₀) ≫
    SimplicialPresheafDiagram.component a b

/-- The straightened edge of `e : Δ[1] ⟶ ambientUniversalProjection.{u}.left` in the fiber
`(ambientMarkedValue ((SSet.yonedaEquiv (e ≫ p)).obj ⟨⟨0⟩⟩)).obj`. -/
def straightenedEdge (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    (Δ[1] : SSet.{u + 1}) ⟶
      (ambientMarkedValue ((SSet.yonedaEquiv (e ≫ ambientUniversalProjection.{u}.hom)).obj
        ⟨⟨0⟩⟩)).obj :=
  let σ₁ := e ≫ ambientUniversalProjection.{u}.hom
  let a := ambientStraighteningTranspose (Over.homMk e rfl : Over.mk σ₁ ⟶ ambientUniversalProjection.{u})
  let b := (SSet.yonedaEquiv σ₁).obj ⟨⟨0⟩⟩
  thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
      (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
    homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
      (joinedOrdinal_obj_castSucc σ₁ 0) (joinedOrdinal_obj_last σ₁) ≫
    SimplicialPresheafDiagram.component a b

/-- Naturality of `ambientStraighteningTranspose` with respect to restriction along a simplex
operator `u : ⦋m⦌ ⟶ ⦋n⦌`. -/
private theorem ambientStraighteningTranspose_precomp {m n : ℕ}
    (u : ⦋m⦌ ⟶ ⦋n⦌)
    (τ : (Δ[n] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    let σ := τ ≫ ambientUniversalProjection.{u}.hom
    let σ' := stdSimplex.map u ≫ σ
    (coherentStraighteningFunctor ambCounit.{u}).map
        (Over.homMk (stdSimplex.map u) rfl : Over.mk σ' ⟶ Over.mk σ) ≫
      ambientStraighteningTranspose (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u}) =
      ambientStraighteningTranspose
        (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _) :
          Over.mk σ' ⟶ ambientUniversalProjection.{u}) := by
  intro σ σ'
  unfold ambientStraighteningTranspose
  exact ((coherentStraighteningAdjunction ambCounit.{u}).homEquiv_naturality_left_symm
    (Over.homMk (stdSimplex.map u) rfl : Over.mk σ' ⟶ Over.mk σ)
    (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})).symm

/-- The value of `ambientMarkedEvaluation` at `x` is `(ambientMarkedValue x).obj`. -/
theorem ambientMarkedEvaluation_value_eq (x : ambientOppositeQuasicategories.{u}) :
    ambientMarkedEvaluation.{u}.diagram.presheaf.value x = (ambientMarkedValue x).obj := by
  rfl

/-- Action of `ambientMarkedEvaluation` equals the braided sharp evaluation. -/
private theorem ambientMarkedEvaluation_action_eq (x y : ambientOppositeQuasicategories.{u}) :
    ambientMarkedEvaluation.{u}.diagram.presheaf.action x y =
      (β_ (x ⟶[SSet.{u + 1}] y) (ambientMarkedValue y).obj).hom ≫
        uncurry (MarkedSSet.sharpHomInclusion (ambientMarkedValue y) (ambientMarkedValue x)) := by
  dsimp only [ambientMarkedEvaluation]
  rw [SimplicialPresheaf.ofAction_action]
  exact MarkedSSet.sharpEvaluation_hom (ambientMarkedValue y) (ambientMarkedValue x)

/-- Evaluating `ambientMarkedEvaluation.diagram.presheaf.action` on a vertex `g` of `x ⟶[SSet] y`
equals postcomposition with `SSet.uliftFunctor.map (catInfinity.homVertexEquiv ...)`. -/
theorem ambientMarkedEvaluation_action_vertex {x y : ambientOppositeQuasicategories.{u}}
    (g : (Δ[0] : SSet.{u + 1}) ⟶ (x ⟶[SSet.{u + 1}] y))
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ambientMarkedValue y).obj) :
    lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ g)
        (e ≫ eqToHom (ambientMarkedEvaluation_value_eq y).symm) ≫
        ambientMarkedEvaluation.{u}.diagram.presheaf.action x y ≫
        eqToHom (ambientMarkedEvaluation_value_eq x) =
      e ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (catInfinity.homVertexEquiv y.unop x.unop (SSet.yonedaEquiv g)) := by
  have hL : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ g)
        (e ≫ eqToHom (ambientMarkedEvaluation_value_eq y).symm) ≫
      ambientMarkedEvaluation.{u}.diagram.presheaf.action x y ≫
      eqToHom (ambientMarkedEvaluation_value_eq x) =
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ g) e ≫
        (β_ (x ⟶[SSet.{u + 1}] y) (ambientMarkedValue y).obj).hom ≫
        uncurry (MarkedSSet.sharpHomInclusion (ambientMarkedValue y) (ambientMarkedValue x)) := by
    rw [ambientMarkedEvaluation_action_eq]
    simp only [eqToHom_refl, Category.comp_id]
  rw [hL]
  have hInc : g ≫ MarkedSSet.sharpHomInclusion (ambientMarkedValue y) (ambientMarkedValue x) =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (ambientMarkedValue y).obj
        (ambientMarkedValue x).obj ((SSet.uliftFunctor.{u + 1, u}).map
          (catInfinity.homVertexEquiv y.unop x.unop (SSet.yonedaEquiv g)))) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    exact catInfinity.homInclusion_app_vertex (C := y.unop) (D := x.unop) (SSet.yonedaEquiv g)
  have hBr : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ g) e ≫
      (β_ (x ⟶[SSet.{u + 1}] y) (ambientMarkedValue y).obj).hom =
      lift e (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
  rw [← Category.assoc, hBr]
  have hWh : lift e (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ g) =
      lift e (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ≫
        ((ambientMarkedValue y).obj ◁ g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
  rw [hWh, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hInc]
  have hUnc : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv
      (ambientMarkedValue y).obj (ambientMarkedValue x).obj
      ((SSet.uliftFunctor.{u + 1, u}).map
        (catInfinity.homVertexEquiv y.unop x.unop (SSet.yonedaEquiv g))))) =
      fst (ambientMarkedValue y).obj (Δ[0] : SSet.{u + 1}) ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (catInfinity.homVertexEquiv y.unop x.unop (SSet.yonedaEquiv g)) := by
    have h : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv
        (ambientMarkedValue y).obj (ambientMarkedValue x).obj
        ((SSet.uliftFunctor.{u + 1, u}).map
          (catInfinity.homVertexEquiv y.unop x.unop (SSet.yonedaEquiv g)))) =
        curry (fst (ambientMarkedValue y).obj (Δ[0] : SSet.{u + 1}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map
            (catInfinity.homVertexEquiv y.unop x.unop (SSet.yonedaEquiv g))) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    rw [h, MonoidalClosed.uncurry_curry]
  rw [hUnc, ← Category.assoc, lift_fst]

/-- Restricting a simplex `σ : Δ[n] ⟶ ambientOppositeCatInfinity.{u}` along `u : ⦋m⦌ ⟶ ⦋n⦌`
evaluates `SSet.yonedaEquiv (stdSimplex.map u ≫ σ)` on objects via `u.toOrderHom`. -/
theorem yonedaEquiv_precomp_obj {m n : ℕ} (u : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (Δ[n] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) (i : Fin (m + 1)) :
    (SSet.yonedaEquiv (stdSimplex.map u ≫ σ)).obj ⟨⟨i⟩⟩ =
      (SSet.yonedaEquiv σ).obj ⟨⟨u.toOrderHom i⟩⟩ := by
  have h1 : SSet.yonedaEquiv (stdSimplex.map u ≫ σ) =
      cosimplicialThickening.map u ≫ SSet.yonedaEquiv σ := by
    have hNat : cosimplicialThickening.map u ≫ coherentRealizationStdSimplexIso.inv.app ⦋n⦌ =
        coherentRealizationStdSimplexIso.inv.app ⦋m⦌ ≫
          coherentRealization.map (stdSimplex.map u) :=
      coherentRealizationStdSimplexIso.inv.naturality u
    rw [← coherentRealization_comp_ambCounit_eq, ← coherentRealization_comp_ambCounit_eq,
      coherentRealization.map_comp, ← Category.assoc, ← Category.assoc, ← hNat]
    simp only [Category.assoc]
  rw [h1]
  rfl

private theorem homMap_eComp {C D : SmallSimplicialCategory.{u + 1}} (F : C ⟶ D)
    {x y z : C} {a b c : D} (hx : F.obj x = a) (hy : F.obj y = b) (hz : F.obj z = c) :
    eComp SSet.{u + 1} x y z ≫ homMap F hx hz =
      (homMap F hx hy ⊗ₘ homMap F hy hz) ≫ eComp SSet.{u + 1} a b c := by
  subst hx hy hz
  simpa only [homMap, eqToHom_refl, Category.comp_id, tensorHom_id, id_tensorHom] using
    F.map_comp x y z

private abbrev tV0 : SimplicialThickening (ULift.{u + 1} (Fin 4)) := ⟨⟨0⟩⟩
private abbrev tV1 : SimplicialThickening (ULift.{u + 1} (Fin 4)) := ⟨⟨1⟩⟩
private abbrev tV2 : SimplicialThickening (ULift.{u + 1} (Fin 4)) := ⟨⟨2⟩⟩
private abbrev tV3 : SimplicialThickening (ULift.{u + 1} (Fin 4)) := ⟨⟨3⟩⟩

private abbrev tP00 : tV0.{u} ⟶ tV3.{u} :=
  thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide)

private abbrev tP10 : tV0.{u} ⟶ tV3.{u} :=
  (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 4)) ⟨1⟩ (by decide) : tV0.{u} ⟶ tV1.{u}) ≫
    (thickeningEndpointPath (⟨1⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV1.{u} ⟶ tV3.{u})

private abbrev tP01 : tV0.{u} ⟶ tV3.{u} :=
  (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 4)) ⟨2⟩ (by decide) : tV0.{u} ⟶ tV2.{u}) ≫
    (thickeningEndpointPath (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u})

private abbrev tP11 : tV0.{u} ⟶ tV3.{u} :=
  (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 4)) ⟨1⟩ (by decide) : tV0.{u} ⟶ tV1.{u}) ≫
    (thickeningEndpointPath (⟨1⟩ : ULift.{u + 1} (Fin 4)) ⟨2⟩ (by decide) : tV1.{u} ⟶ tV2.{u}) ≫
    (thickeningEndpointPath (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u})

private theorem ambientUniversal_twoSimplex_face
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left)
    (u : ⦋1⦌ ⟶ ⦋2⦌) (iu : Fin 3) (hiu : u.toOrderHom 0 = iu) :
    let σ := τ ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let a := ambientStraighteningTranspose (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
    let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[2])
    let bU := (SSet.yonedaEquiv (stdSimplex.map u ≫ σ)).obj ⟨⟨0⟩⟩
    have hbU : bU = G.obj ⟨⟨iu⟩⟩ :=
      (yonedaEquiv_precomp_obj u σ 0).trans (congrArg (fun k : Fin 3 ↦ G.obj ⟨⟨k⟩⟩) hiu)
    thickeningTriangleEdge (x := (⟨⟨u.toOrderHom 0 |>.castSucc⟩⟩ : cosimplicialThickening.obj ⦋3⦌))
        (y := ⟨⟨u.toOrderHom 1 |>.castSucc⟩⟩) (z := (⟨⟨3⟩⟩ : cosimplicialThickening.obj ⦋3⦌))
        (by change u.toOrderHom 0 ≤ u.toOrderHom 1; exact u.toOrderHom.monotone (by decide))
        (by exact Fin.le_last _) ≫
      homMap J (joinedOrdinal_obj_castSucc σ (u.toOrderHom 0)) (joinedOrdinal_obj_last σ) ≫
      SimplicialPresheafDiagram.component a (G.obj ⟨⟨u.toOrderHom 0⟩⟩) =
      straightenedEdge (stdSimplex.map u ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) (hbU.trans
          (congrArg (fun k : Fin 3 ↦ G.obj ⟨⟨k⟩⟩) hiu.symm))) := by
  intro σ G a J bU hbU
  let v3 : cosimplicialThickening.obj ⦋3⦌ := ⟨⟨3⟩⟩
  let σ' := (stdSimplex.map u ≫ τ) ≫ ambientUniversalProjection.{u}.hom
  have hσ' : σ' = stdSimplex.map u ≫ σ := Category.assoc _ _ _
  have hNat := congrArg (fun t ↦ SimplicialPresheafDiagram.component t bU)
    (ambientStraighteningTranspose_precomp u τ)
  rw [SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component] at hNat
  have hJoinNat := straighteningJoinedSimplex_naturality (p := stdSimplex.map u ≫ σ) (q := σ)
    ambCounit.{u} (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.map u) rfl
  rw [Category.id_comp] at hJoinNat
  have hOrdNat : straighteningJoinedOrdinalSimplex (stdSimplex.map u ≫ σ) ambCounit.{u} (𝟙 Δ[1]) ≫
      coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u} =
      cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫ J := by
    unfold straighteningJoinedOrdinalSimplex
    rw [Category.assoc, hJoinNat]
    dsimp only [J, straighteningJoinedOrdinalSimplex]
    have hNatIso : cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫
        coherentRealizationStdSimplexIso.inv.app ⦋2 + 1⦌ =
        coherentRealizationStdSimplexIso.inv.app ⦋1 + 1⦌ ≫
          coherentRealization.map (stdSimplex.map (tensorHomOf u (𝟙 ⦋0⦌))) :=
      coherentRealizationStdSimplexIso.inv.naturality (tensorHomOf u (𝟙 ⦋0⦌))
    rw [← Category.assoc (cosimplicialThickening.map _), hNatIso, Category.assoc,
      straighteningJoinedSimplex_restrict, Category.comp_id]
  have hEdgeNat := thickeningTriangleEdge_naturality
    (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌)) (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩)
    (tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap
    (show (⟨0⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨1⟩ by decide)
    (show (⟨1⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨2⟩ by decide)
  have hbU' : bU = G.obj ⟨⟨u.toOrderHom 0⟩⟩ :=
    hbU.trans (congrArg (fun k : Fin 3 ↦ G.obj ⟨⟨k⟩⟩) hiu.symm)
  have hCompEq : ∀ (c : ambB.{u}) (hc : bU = c),
      SimplicialPresheafDiagram.component
        (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _)))
        bU ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hc) =
      eqToHom (congrArg (coherentStraighteningPresheaf (stdSimplex.map u ≫ σ) ambCounit.{u}).value hc) ≫
        homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
          (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj c)
            (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) ≫
        SimplicialPresheafDiagram.component a c := by
    rintro _ rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hNat.symm
  have hSE : straightenedEdge (stdSimplex.map u ≫ τ) =
      thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
        homMap (straighteningJoinedOrdinalSimplex (stdSimplex.map u ≫ σ) ambCounit.{u} (𝟙 Δ[1]))
          (joinedOrdinal_obj_castSucc (stdSimplex.map u ≫ σ) 0)
          (joinedOrdinal_obj_last (stdSimplex.map u ≫ σ)) ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _)))
          bU := by
    dsimp only [straightenedEdge, bU]
    have hTrans : ∀ {s₁ s₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
        (hs : s₁ = s₂) (m : Over.mk s₁ ⟶ ambientUniversalProjection.{u})
        (m' : Over.mk s₂ ⟶ ambientUniversalProjection.{u}),
        m.left = m'.left →
        (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex s₁ ambCounit.{u} (𝟙 Δ[1]))
            (joinedOrdinal_obj_castSucc s₁ 0) (joinedOrdinal_obj_last s₁) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m)
            ((SSet.yonedaEquiv s₁ : cosimplicialThickening.obj ⦋1⦌ ⟶ ambB.{u}).obj ⟨⟨0⟩⟩)) =
        (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex s₂ ambCounit.{u} (𝟙 Δ[1]))
            (joinedOrdinal_obj_castSucc s₂ 0) (joinedOrdinal_obj_last s₂) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m')
            ((SSet.yonedaEquiv s₂ : cosimplicialThickening.obj ⦋1⦌ ⟶ ambB.{u}).obj ⟨⟨0⟩⟩)) ≫
          eqToHom (congrArg (fun s : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} ↦
            (ambientMarkedValue ((SSet.yonedaEquiv s : cosimplicialThickening.obj ⦋1⦌ ⟶ ambB.{u}).obj
              ⟨⟨0⟩⟩)).obj) hs.symm) := by
      rintro s _ rfl m m' hm
      have : m = m' := Over.OverMorphism.ext hm
      subst this; rw [eqToHom_refl, Category.comp_id]
    have h := hTrans (Category.assoc (stdSimplex.map u) τ ambientUniversalProjection.{u}.hom)
      (Over.homMk (stdSimplex.map u ≫ τ) rfl)
      (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _)) rfl
    rw [eqToHom_refl, Category.comp_id] at h
    exact h
  rw [hSE, Category.assoc, Category.assoc, hCompEq _ hbU']
  have hHM_gen : ∀ (c : ambB.{u}) (hc : bU = c),
      homMap (straighteningJoinedOrdinalSimplex (stdSimplex.map u ≫ σ) ambCounit.{u} (𝟙 Δ[1]))
        (joinedOrdinal_obj_castSucc (stdSimplex.map u ≫ σ) 0)
        (joinedOrdinal_obj_last (stdSimplex.map u ≫ σ)) ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (stdSimplex.map u ≫ σ) ambCounit.{u}).value hc) ≫
      homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj c)
          (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
        (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      homMap (straighteningJoinedOrdinalSimplex (stdSimplex.map u ≫ σ) ambCounit.{u} (𝟙 Δ[1]) ≫
        coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (by
          rw [← hc]
          exact (congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
            (joinedOrdinal_obj_castSucc (stdSimplex.map u ≫ σ) 0)).trans
            (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj bU)
              (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u})))
        ((congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
            (joinedOrdinal_obj_last (stdSimplex.map u ≫ σ))).trans
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl)) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.id_comp]
    exact homMap_comp rfl _ _ _ _ _ _
  have hHM : homMap (straighteningJoinedOrdinalSimplex (stdSimplex.map u ≫ σ) ambCounit.{u} (𝟙 Δ[1]))
        (joinedOrdinal_obj_castSucc (stdSimplex.map u ≫ σ) 0)
        (joinedOrdinal_obj_last (stdSimplex.map u ≫ σ)) ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (stdSimplex.map u ≫ σ) ambCounit.{u}).value hbU') ≫
      homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj (G.obj ⟨⟨u.toOrderHom 0⟩⟩))
          (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
        (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      homMap (cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)))
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := ⟨⟨(u.toOrderHom 0).castSucc⟩⟩) (d := v3) rfl rfl ≫
      homMap J (joinedOrdinal_obj_castSucc σ (u.toOrderHom 0)) (joinedOrdinal_obj_last σ) := by
    refine (hHM_gen _ hbU').trans ?_
    exact (homMap_comp hOrdNat.symm (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := ⟨⟨(u.toOrderHom 0).castSucc⟩⟩)
      (d := v3) rfl rfl (joinedOrdinal_obj_castSucc σ (u.toOrderHom 0)) (joinedOrdinal_obj_last σ) _ _).symm
  have hHMa := congrArg (· ≫ SimplicialPresheafDiagram.component a (G.obj ⟨⟨u.toOrderHom 0⟩⟩)) hHM
  simp only [Category.assoc] at hHMa
  rw [hHMa, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ homMap J (joinedOrdinal_obj_castSucc σ (u.toOrderHom 0)) (joinedOrdinal_obj_last σ) ≫
    SimplicialPresheafDiagram.component a (G.obj ⟨⟨u.toOrderHom 0⟩⟩)) hEdgeNat.symm

private theorem ambientUniversal_twoSimplex_vert2
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    let σ := τ ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let b₂ := G.obj ⟨⟨2⟩⟩
    let a := ambientStraighteningTranspose (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
    let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[2])
    let x₂ : (Δ[0] : SSet.{u + 1}) ⟶ (ambientMarkedValue b₂).obj :=
      straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) σ 0))
    thickeningVertexOfPath (thickeningEndpointPath
        (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) :
        (⟨⟨2⟩⟩ : cosimplicialThickening.obj ⦋3⦌) ⟶ ⟨⟨3⟩⟩) ≫
      homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ) ≫
      SimplicialPresheafDiagram.component a b₂ = x₂ := by
  intro σ G b₂ a J x₂
  let v2 : cosimplicialThickening.obj ⦋3⦌ := ⟨⟨2⟩⟩
  let v3 : cosimplicialThickening.obj ⦋3⦌ := ⟨⟨3⟩⟩
  let u : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2
  let σ' := stdSimplex.map u ≫ σ
  let bU := (SSet.yonedaEquiv σ').obj ⟨⟨0⟩⟩
  have hbU : bU = b₂ := yonedaEquiv_precomp_obj u σ 0
  have hNat := congrArg (fun t ↦ SimplicialPresheafDiagram.component t bU)
    (ambientStraighteningTranspose_precomp u τ)
  rw [SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component] at hNat
  have hJoinNat := straighteningJoinedSimplex_naturality (p := σ') (q := σ) ambCounit.{u}
    (𝟙 (Δ[0] : SSet.{u + 1})) (stdSimplex.map u) rfl
  rw [Category.id_comp] at hJoinNat
  have hOrdNat : straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]) ≫
      coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u} =
      cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫ J := by
    unfold straighteningJoinedOrdinalSimplex
    rw [Category.assoc, hJoinNat]
    dsimp only [J, straighteningJoinedOrdinalSimplex]
    have hNatIso : cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫
        coherentRealizationStdSimplexIso.inv.app ⦋2 + 1⦌ =
        coherentRealizationStdSimplexIso.inv.app ⦋0 + 1⦌ ≫
          coherentRealization.map (stdSimplex.map (tensorHomOf u (𝟙 ⦋0⦌))) :=
      coherentRealizationStdSimplexIso.inv.naturality (tensorHomOf u (𝟙 ⦋0⦌))
    rw [← Category.assoc (cosimplicialThickening.map _), hNatIso, Category.assoc,
      straighteningJoinedSimplex_restrict, Category.comp_id]
  have hCompEq : ∀ (c : ambB.{u}) (hc : bU = c),
      SimplicialPresheafDiagram.component
        (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _)))
        bU ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hc) =
      eqToHom (congrArg (coherentStraighteningPresheaf σ' ambCounit.{u}).value hc) ≫
        homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
          (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj c)
            (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) ≫
        SimplicialPresheafDiagram.component a c := by
    rintro _ rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hNat.symm
  have hSV : straightenedVertex (stdSimplex.map u ≫ τ) =
      thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
          (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _)))
          bU := by
    dsimp only [straightenedVertex, bU, σ']
    have hTrans : ∀ {s₁ s₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
        (hs : s₁ = s₂) (m : Over.mk s₁ ⟶ ambientUniversalProjection.{u})
        (m' : Over.mk s₂ ⟶ ambientUniversalProjection.{u}),
        m.left = m'.left →
        (thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (straighteningJoinedOrdinalSimplex s₁ ambCounit.{u} (𝟙 Δ[0]))
            (joinedOrdinal_obj_castSucc s₁ 0) (joinedOrdinal_obj_last s₁) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m)
            ((SSet.yonedaEquiv s₁ : cosimplicialThickening.obj ⦋0⦌ ⟶ ambB.{u}).obj ⟨⟨0⟩⟩)) =
        (thickeningVertexOfPath (thickeningEndpointPath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (straighteningJoinedOrdinalSimplex s₂ ambCounit.{u} (𝟙 Δ[0]))
            (joinedOrdinal_obj_castSucc s₂ 0) (joinedOrdinal_obj_last s₂) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m')
            ((SSet.yonedaEquiv s₂ : cosimplicialThickening.obj ⦋0⦌ ⟶ ambB.{u}).obj ⟨⟨0⟩⟩)) ≫
          eqToHom (congrArg (fun s : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} ↦
            (ambientMarkedValue ((SSet.yonedaEquiv s : cosimplicialThickening.obj ⦋0⦌ ⟶ ambB.{u}).obj
              ⟨⟨0⟩⟩)).obj) hs.symm) := by
      rintro s _ rfl m m' hm
      have : m = m' := Over.OverMorphism.ext hm
      subst this; rw [eqToHom_refl, Category.comp_id]
    have h := hTrans (Category.assoc (stdSimplex.map u) τ ambientUniversalProjection.{u}.hom)
      (Over.homMk (stdSimplex.map u ≫ τ) rfl)
      (Over.homMk (stdSimplex.map u ≫ τ) (Category.assoc _ _ _)) rfl
    rw [eqToHom_refl, Category.comp_id] at h
    exact h
  dsimp only [x₂]
  rw [hSV, Category.assoc, Category.assoc, hCompEq b₂ hbU]
  have hHM_gen : ∀ (c : ambB.{u}) (hc : bU = c),
      homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
        (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
      eqToHom (congrArg (coherentStraighteningPresheaf σ' ambCounit.{u}).value hc) ≫
      homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj c)
          (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
        (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]) ≫
        coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (by
          rw [← hc]
          exact (congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
            (joinedOrdinal_obj_castSucc σ' 0)).trans
            (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj bU)
              (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u})))
        ((congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
            (joinedOrdinal_obj_last σ')).trans
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl)) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.id_comp]
    exact homMap_comp rfl _ _ _ _ _ _
  have hHM : homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
        (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
      eqToHom (congrArg (coherentStraighteningPresheaf σ' ambCounit.{u}).value hbU) ≫
      homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (congrArg (fun k : ambB.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦ k.obj b₂)
          (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
        (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      homMap (cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)))
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := v2) (d := v3) rfl rfl ≫
      homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ) := by
    refine (hHM_gen b₂ hbU).trans ?_
    exact (homMap_comp hOrdNat.symm (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := v2) (d := v3)
      rfl rfl (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ) _ _).symm
  have hHMa := congrArg (· ≫ SimplicialPresheafDiagram.component a b₂) hHM
  simp only [Category.assoc] at hHMa
  rw [hHMa, ← Category.assoc, ← Category.assoc]
  have hVertNat : thickeningVertexOfPath (thickeningEndpointPath
        (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u}) =
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      homMap (cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)))
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := tV2.{u}) (d := tV3.{u}) rfl rfl := by
    have : Quiver.IsThin (tV2.{u} ⟶ tV3.{u}) :=
      fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    apply nerve.ext_of_isThin (C := tV2.{u} ⟶ tV3.{u}) (n := op ⦋0⦌)
    funext i; fin_cases i
    apply SimplicialThickening.Path.ext
    ext ⟨t⟩
    simp only [thickeningVertexOfPath, Equiv.apply_symm_apply, ComposableArrows.mk₀,
      thickeningEndpointPath]
    constructor
    · rintro (h | h) <;> [exact ⟨⟨0⟩, Or.inl rfl, by cases h; rfl⟩; exact ⟨⟨1⟩, Or.inr rfl, by cases h; rfl⟩]
    · rintro ⟨⟨s⟩, hs | hs, ht⟩
      · cases hs; cases ht; exact Or.inl rfl
      · cases hs; cases ht; exact Or.inr rfl
  exact congrArg (· ≫ homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ) ≫
    SimplicialPresheafDiagram.component a b₂) hVertNat

private theorem ambientUniversal_twoSimplex_oldMap
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) (i j : Fin 3) :
    let G : cosimplicialThickening.obj ⦋2⦌ ⟶ ambB.{u} := SSet.yonedaEquiv σ
    let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[2])
    homMap (cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌))
        (a := ⟨⟨i⟩⟩) (b := ⟨⟨j⟩⟩) (c := ⟨⟨i.castSucc⟩⟩) (d := ⟨⟨j.castSucc⟩⟩) rfl rfl ≫
      homMap J (joinedOrdinal_obj_castSucc σ i) (joinedOrdinal_obj_castSucc σ j) =
    G.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ≫
      (coherentRelativeConeBase σ ambCounit.{u}).map (G.obj ⟨⟨i⟩⟩) (G.obj ⟨⟨j⟩⟩) := by
  intro G J
  have hOld : cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌) ≫ J =
      G ≫ coherentRelativeConeBase σ ambCounit.{u} := by
    dsimp only [J, straighteningJoinedOrdinalSimplex]
    have hNat : cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌) ≫
        coherentRealizationStdSimplexIso.inv.app ⦋3⦌ =
        coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫
          coherentRealization.map (stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) :=
      coherentRealizationStdSimplexIso.inv.naturality (inl' ⦋2⦌ ⦋0⦌)
    rw [← Category.assoc, hNat, Category.assoc,
      straighteningJoinedSimplex_oldFace, Category.id_comp, ← Category.assoc,
      ← Category.assoc,
      Category.assoc (coherentRealizationStdSimplexIso.inv.app ⦋2⦌) (coherentRealization.map σ)
        ambCounit.{u},
      coherentRealization_comp_ambCounit_eq σ]
  have h1 := homMap_comp hOld (a := ⟨⟨i⟩⟩) (b := ⟨⟨j⟩⟩)
    (c := ⟨⟨i.castSucc⟩⟩) (d := ⟨⟨j.castSucc⟩⟩)
    rfl rfl (joinedOrdinal_obj_castSucc σ i) (joinedOrdinal_obj_castSucc σ j)
    rfl rfl
  have h2 := homMap_comp (rfl : G ≫ coherentRelativeConeBase σ ambCounit.{u} = _)
    (a := ⟨⟨i⟩⟩) (b := ⟨⟨j⟩⟩) (c := G.obj ⟨⟨i⟩⟩) (d := G.obj ⟨⟨j⟩⟩)
    rfl rfl rfl rfl rfl rfl
  rw [h1, ← h2]
  simp only [homMap, eqToHom_refl, Category.comp_id]

private theorem yonedaEquiv_lift_eComp_obj_I {P : Type (u + 1)} [LinearOrder P]
    (x y z : SimplicialThickening P)
    (a : (Δ[1] : SSet.{u + 1}) ⟶ (x ⟶[SSet.{u + 1}] y))
    (b : (Δ[1] : SSet.{u + 1}) ⟶ (y ⟶[SSet.{u + 1}] z)) (i : Fin 2) :
    ((SSet.yonedaEquiv (lift a b ≫ eComp SSet.{u + 1} x y z)).obj i).I =
      ((SSet.yonedaEquiv a).obj i).I ∪ ((SSet.yonedaEquiv b).obj i).I := by
  rw [SSet.yonedaEquiv_comp]
  rfl

private theorem ambientUniversal_twoSimplex_edgeα
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left)
    (h01_11 : tP01.{u}.I ⊆ tP11.{u}.I) :
    let σ := τ ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let b₀ := G.obj ⟨⟨0⟩⟩
    let b₂ := G.obj ⟨⟨2⟩⟩
    let C₀ := (ambientMarkedValue b₀).obj
    let C₂ := (ambientMarkedValue b₂).obj
    let x₂ : (Δ[0] : SSet.{u + 1}) ⟶ C₂ :=
      straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) σ 0))
    let α_x₂ : (Δ[1] : SSet.{u + 1}) ⟶ C₀ :=
      lift (triangleHomotopy G rfl rfl)
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ x₂ ≫ eqToHom (ambientMarkedEvaluation_value_eq b₂).symm) ≫
        ambientMarkedEvaluation.{u}.diagram.presheaf.action b₀ b₂ ≫
        eqToHom (ambientMarkedEvaluation_value_eq b₀)
    let a := ambientStraighteningTranspose (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
    let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[2])
    let Φ : (tV0.{u} ⟶[SSet.{u + 1}] tV3.{u}) ⟶ C₀ :=
      homMap J (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_last σ) ≫
        SimplicialPresheafDiagram.component a b₀
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h01_11) : tP01.{u} ⟶ tP11.{u})) ≫ Φ =
      α_x₂ := by
  intro σ G b₀ b₂ C₀ C₂ x₂ α_x₂ a J Φ
  have : Quiver.IsThin (tV0.{u} ⟶ tV3.{u}) :=
    fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  let f01_11 : tP01.{u} ⟶ tP11.{u} := InducedCategory.homMk (homOfLE h01_11)
  have hFac : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f01_11) =
      lift (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌))
            (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := tV0.{u}) (d := tV2.{u}) rfl rfl)
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫
          thickeningVertexOfPath (thickeningEndpointPath
            (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u})) ≫
      eComp SSet.{u + 1} tV0.{u} tV2.{u} tV3.{u} := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin (C := tV0.{u} ⟶ tV3.{u}) (n := op ⦋1⦌)
    funext i
    apply SimplicialThickening.Path.ext
    rw [yonedaEquiv_lift_eComp_obj_I]
    ext ⟨t⟩
    fin_cases i
    · simp only [ComposableArrows.mk₁, tP01, thickeningEndpointPath, SimplicialThickening.comp_I,
        SSet.yonedaEquiv_comp, thickeningTriangleEdge, thickeningVertexOfPath, homMap,
        Set.mem_union]
      constructor
      · rintro ((h | h) | (h | h))
        · cases h; exact Or.inl ⟨⟨0⟩, Or.inl rfl, rfl⟩
        · cases h; exact Or.inl ⟨⟨2⟩, Or.inr rfl, rfl⟩
        · cases h; exact Or.inr (Or.inl rfl)
        · cases h; exact Or.inr (Or.inr rfl)
      · rintro (⟨⟨s⟩, hs | hs, ht⟩ | (h | h))
        · cases hs; cases ht; exact Or.inl (Or.inl rfl)
        · cases hs; cases ht; exact Or.inl (Or.inr rfl)
        · cases h; exact Or.inr (Or.inl rfl)
        · cases h; exact Or.inr (Or.inr rfl)
    · simp only [ComposableArrows.mk₁, tP11, thickeningEndpointPath, SimplicialThickening.comp_I,
        SSet.yonedaEquiv_comp, thickeningTriangleEdge, thickeningVertexOfPath, homMap,
        Set.mem_union]
      constructor
      · rintro ((h | h) | ((h | h) | (h | h)))
        · cases h; exact Or.inl ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
        · cases h; exact Or.inl ⟨⟨1⟩, Or.inl (Or.inr rfl), rfl⟩
        · cases h; exact Or.inl ⟨⟨1⟩, Or.inr (Or.inl rfl), rfl⟩
        · cases h; exact Or.inl ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩
        · cases h; exact Or.inr (Or.inl rfl)
        · cases h; exact Or.inr (Or.inr rfl)
      · rintro (⟨⟨s⟩, (hs | hs) | (hs | hs), ht⟩ | (h | h))
        · cases hs; cases ht; exact Or.inl (Or.inl rfl)
        · cases hs; cases ht; exact Or.inl (Or.inr rfl)
        · cases hs; cases ht; exact Or.inr (Or.inl (Or.inl rfl))
        · cases hs; cases ht; exact Or.inr (Or.inl (Or.inr rfl))
        · cases h; exact Or.inr (Or.inr (Or.inl rfl))
        · cases h; exact Or.inr (Or.inr (Or.inr rfl))
  rw [hFac]
  dsimp only [Φ]
  rw [Category.assoc, ← Category.assoc (eComp _ _ _ _)]
  have hJcomp := homMap_eComp J (x := tV0.{u}) (y := tV2.{u}) (z := tV3.{u})
    (joinedOrdinal_obj_castSucc σ 0)
    (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ)
  rw [hJcomp, Category.assoc, ← Category.assoc (lift _ _), lift_map,
    Category.assoc (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
      (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) _ _),
    ambientUniversal_twoSimplex_oldMap σ 0 2,
    Category.assoc (stdSimplex.isTerminalObj₀.from Δ[1])]
  have haNat := SimplicialPresheaf.Transformation.action_naturality a b₀ b₂
  have hAct : lift (triangleHomotopy G rfl rfl ≫
        (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₂)
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u}) ≫
        homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ)) ≫
      eComp SSet.{u + 1} _ _ _ ≫ SimplicialPresheafDiagram.component a b₀ =
      lift (triangleHomotopy G rfl rfl) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ x₂) ≫
        ambientMarkedEvaluation.{u}.diagram.presheaf.action b₀ b₂ := by
    have hL : lift (triangleHomotopy G rfl rfl ≫
          (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₂)
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫
          thickeningVertexOfPath (thickeningEndpointPath
            (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u}) ≫
          homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ)) ≫
        eComp SSet.{u + 1} _ _ _ =
        lift (triangleHomotopy G rfl rfl) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
          thickeningVertexOfPath (thickeningEndpointPath
            (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u}) ≫
          homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ)) ≫
        ((coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk σ)).presheaf.action b₀ b₂ := by
      rw [← lift_whiskerRight_assoc]
      exact congrArg (_ ≫ ·) (enrichedHomPresheaf_action (coherentRelativeConeBase σ ambCounit.{u})
        (coherentRelativeConeApex σ ambCounit.{u}) b₀ b₂).symm
    rw [← Category.assoc, hL, Category.assoc]
    change _ ≫ ((coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk σ)).presheaf.action b₀ b₂ ≫
      SimplicialPresheaf.Transformation.mapValue a b₀ = _
    rw [haNat, ← Category.assoc, lift_whiskerLeft]
    have hV2 := ambientUniversal_twoSimplex_vert2 τ
    change lift (triangleHomotopy G rfl rfl) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        (thickeningVertexOfPath (thickeningEndpointPath
          (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u}) ≫
        homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ)) ≫
        SimplicialPresheafDiagram.component a b₂) ≫
      ambientMarkedEvaluation.{u}.diagram.presheaf.action b₀ b₂ = _
    rw [Category.assoc (thickeningVertexOfPath _), hV2]
  rw [← Category.assoc (thickeningTriangleEdge _ _)]
  change lift (triangleHomotopy G rfl rfl ≫
        (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₂)
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨2⟩ : ULift.{u + 1} (Fin 4)) ⟨3⟩ (by decide) : tV2.{u} ⟶ tV3.{u}) ≫
        homMap J (joinedOrdinal_obj_castSucc σ 2) (joinedOrdinal_obj_last σ)) ≫
      eComp SSet.{u + 1} _ _ _ ≫ SimplicialPresheafDiagram.component a b₀ = α_x₂
  rw [hAct]
  dsimp only [α_x₂]
  simp only [eqToHom_refl, Category.comp_id]

private theorem ambientUniversal_twoSimplex_edge12
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left)
    (h10_11 : tP10.{u}.I ⊆ tP11.{u}.I) :
    let σ := τ ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let b₀ := G.obj ⟨⟨0⟩⟩
    let b₁ := G.obj ⟨⟨1⟩⟩
    let C₀ := (ambientMarkedValue b₀).obj
    let C₁ := (ambientMarkedValue b₁).obj
    let e₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ C₁ :=
      straightenedEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 3)) σ 0))
    let F₀₁ : C₁ ⟶ C₀ :=
      (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv b₁.unop b₀.unop
        (SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
          G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)))
    let a := ambientStraighteningTranspose (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
    let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[2])
    let Φ : (tV0.{u} ⟶[SSet.{u + 1}] tV3.{u}) ⟶ C₀ :=
      homMap J (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_last σ) ≫
        SimplicialPresheafDiagram.component a b₀
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h10_11) : tP10.{u} ⟶ tP11.{u})) ≫ Φ =
      e₁₂ ≫ F₀₁ := by
  intro σ G b₀ b₁ C₀ C₁ e₁₂ F₀₁ a J Φ
  have : Quiver.IsThin (tV0.{u} ⟶ tV3.{u}) :=
    fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  let f10_11 : tP10.{u} ⟶ tP11.{u} := InducedCategory.homMk (homOfLE h10_11)
  have hFac : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f10_11) =
      lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫
          thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌))
            (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := tV0.{u}) (d := tV1.{u}) rfl rfl)
        (thickeningTriangleEdge (x := tV1.{u}) (y := tV2.{u}) (z := tV3.{u}) (by decide) (by decide)) ≫
      eComp SSet.{u + 1} tV0.{u} tV1.{u} tV3.{u} := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin (C := tV0.{u} ⟶ tV3.{u}) (n := op ⦋1⦌)
    funext i
    apply SimplicialThickening.Path.ext
    rw [yonedaEquiv_lift_eComp_obj_I]
    ext ⟨t⟩
    fin_cases i
    · simp only [ComposableArrows.mk₁, tP10, thickeningEndpointPath, SimplicialThickening.comp_I,
        SSet.yonedaEquiv_comp, thickeningTriangleEdge, thickeningVertexOfPath, homMap,
        Set.mem_union]
      constructor
      · rintro ((h | h) | (h | h))
        · cases h; exact Or.inl ⟨⟨0⟩, Or.inl rfl, rfl⟩
        · cases h; exact Or.inl ⟨⟨1⟩, Or.inr rfl, rfl⟩
        · cases h; exact Or.inr (Or.inl rfl)
        · cases h; exact Or.inr (Or.inr rfl)
      · rintro (⟨⟨s⟩, hs | hs, ht⟩ | (h | h))
        · cases hs; cases ht; exact Or.inl (Or.inl rfl)
        · cases hs; cases ht; exact Or.inl (Or.inr rfl)
        · cases h; exact Or.inr (Or.inl rfl)
        · cases h; exact Or.inr (Or.inr rfl)
    · simp only [ComposableArrows.mk₁, tP11, thickeningEndpointPath, SimplicialThickening.comp_I,
        SSet.yonedaEquiv_comp, thickeningTriangleEdge, thickeningVertexOfPath, homMap,
        Set.mem_union]
      constructor
      · rintro ((h | h) | ((h | h) | (h | h)))
        · cases h; exact Or.inl ⟨⟨0⟩, Or.inl rfl, rfl⟩
        · cases h; exact Or.inl ⟨⟨1⟩, Or.inr rfl, rfl⟩
        · cases h; exact Or.inr (Or.inl (Or.inl rfl))
        · cases h; exact Or.inr (Or.inl (Or.inr rfl))
        · cases h; exact Or.inr (Or.inr (Or.inl rfl))
        · cases h; exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (⟨⟨s⟩, hs | hs, ht⟩ | ((h | h) | (h | h)))
        · cases hs; cases ht; exact Or.inl (Or.inl rfl)
        · cases hs; cases ht; exact Or.inl (Or.inr rfl)
        · cases h; exact Or.inr (Or.inl (Or.inl rfl))
        · cases h; exact Or.inr (Or.inl (Or.inr rfl))
        · cases h; exact Or.inr (Or.inr (Or.inl rfl))
        · cases h; exact Or.inr (Or.inr (Or.inr rfl))
  rw [hFac]
  dsimp only [Φ]
  rw [Category.assoc, ← Category.assoc (eComp _ _ _ _)]
  have hJcomp := homMap_eComp J (x := tV0.{u}) (y := tV1.{u}) (z := tV3.{u})
    (joinedOrdinal_obj_castSucc σ 0)
    (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)
  rw [hJcomp, Category.assoc, ← Category.assoc (lift _ _), lift_map,
    Category.assoc (stdSimplex.isTerminalObj₀.from Δ[1]),
    Category.assoc (thickeningVertexOfPath _), ambientUniversal_twoSimplex_oldMap σ 0 1]
  have hf0 := ambientUniversal_twoSimplex_face τ (SimplexCategory.δ (0 : Fin 3)) 1 rfl
  have haNat := SimplicialPresheaf.Transformation.action_naturality a b₀ b₁
  have hL : lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₁)
      (thickeningTriangleEdge (x := tV1.{u}) (y := tV2.{u}) (z := tV3.{u}) (by decide) (by decide) ≫
        homMap J (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)) ≫
      eComp SSet.{u + 1} _ _ _ =
      lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
        (thickeningTriangleEdge (x := tV1.{u}) (y := tV2.{u}) (z := tV3.{u}) (by decide) (by decide) ≫
          homMap J (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)) ≫
        ((coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk σ)).presheaf.action b₀ b₁ := by
    rw [← Category.assoc (thickeningVertexOfPath _), ← Category.assoc (stdSimplex.isTerminalObj₀.from Δ[1]),
      ← lift_whiskerRight_assoc]
    exact congrArg (_ ≫ ·) (enrichedHomPresheaf_action (coherentRelativeConeBase σ ambCounit.{u})
      (coherentRelativeConeApex σ ambCounit.{u}) b₀ b₁).symm
  rw [← Category.assoc, hL, Category.assoc]
  change _ ≫ ((coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk σ)).presheaf.action b₀ b₁ ≫
    SimplicialPresheaf.Transformation.mapValue a b₀ = _
  rw [haNat, ← Category.assoc, lift_whiskerLeft]
  have hEdge12 : (thickeningTriangleEdge (x := tV1.{u}) (y := tV2.{u}) (z := tV3.{u})
        (by decide) (by decide) ≫
      homMap J (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)) ≫
      SimplicialPresheaf.Transformation.mapValue a b₁ = e₁₂ := by
    rw [Category.assoc]
    exact hf0
  rw [hEdge12]
  exact ambientMarkedEvaluation_action_vertex _ e₁₂

private theorem app_eq_yonedaEquiv_comp {A B : SSet.{u + 1}} (Φ : A ⟶ B) (x : A _⦋1⦌) :
    Φ.app (op ⦋1⦌) x = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ Φ) := by
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem thin_poset_square_comm {C₀ : SSet.{u + 1}} [C₀.Quasicategory]
    (Φ : (tV0.{u} ⟶[SSet.{u + 1}] tV3.{u}) ⟶ C₀)
    (h00_01 : tP00.{u}.I ⊆ tP01.{u}.I) (h01_11 : tP01.{u}.I ⊆ tP11.{u}.I)
    (h00_10 : tP00.{u}.I ⊆ tP10.{u}.I) (h10_11 : tP10.{u}.I ⊆ tP11.{u}.I)
    {e₀₂ eα e₀₁ e₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ C₀}
    (h₀₂ : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h00_01) : tP00.{u} ⟶ tP01.{u})) ≫ Φ = e₀₂)
    (hα : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h01_11) : tP01.{u} ⟶ tP11.{u})) ≫ Φ = eα)
    (h₀₁ : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h00_10) : tP00.{u} ⟶ tP10.{u})) ≫ Φ = e₀₁)
    (h₁₂ : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h10_11) : tP10.{u} ⟶ tP11.{u})) ≫ Φ = e₁₂) :
    ∃ (a b c d : C₀ _⦋0⦌)
      (E₀₂ : C₀.Edge a c) (Eα : C₀.Edge c d)
      (E₀₁ : C₀.Edge a b) (E₁₂ : C₀.Edge b d),
      E₀₂.edge = SSet.yonedaEquiv e₀₂ ∧
      Eα.edge = SSet.yonedaEquiv eα ∧
      E₀₁.edge = SSet.yonedaEquiv e₀₁ ∧
      E₁₂.edge = SSet.yonedaEquiv e₁₂ ∧
      SSet.HomotopyCategory.homMk E₀₂ ≫ SSet.HomotopyCategory.homMk Eα =
        SSet.HomotopyCategory.homMk E₀₁ ≫ SSet.HomotopyCategory.homMk E₁₂ := by
  let f00_01 : tP00.{u} ⟶ tP01.{u} := InducedCategory.homMk (homOfLE h00_01)
  let f01_11 : tP01.{u} ⟶ tP11.{u} := InducedCategory.homMk (homOfLE h01_11)
  let f00_10 : tP00.{u} ⟶ tP10.{u} := InducedCategory.homMk (homOfLE h00_10)
  let f10_11 : tP10.{u} ⟶ tP11.{u} := InducedCategory.homMk (homOfLE h10_11)
  have : Quiver.IsThin (tV0.{u} ⟶ tV3.{u}) :=
    fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  let sA : (nerve (tV0.{u} ⟶ tV3.{u})) _⦋2⦌ := ComposableArrows.mk₂ f00_01 f01_11
  let sB : (nerve (tV0.{u} ⟶ tV3.{u})) _⦋2⦌ := ComposableArrows.mk₂ f00_10 f10_11
  have hDiag : (nerve (tV0.{u} ⟶ tV3.{u})).δ 1 sA = (nerve (tV0.{u} ⟶ tV3.{u})).δ 1 sB := by
    apply nerve.ext_of_isThin (C := tV0.{u} ⟶ tV3.{u}) (n := op ⦋1⦌)
    funext i; fin_cases i <;> rfl
  let w00 : C₀ _⦋0⦌ := Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ tP00.{u})
  let w01 : C₀ _⦋0⦌ := Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ tP01.{u})
  let w10 : C₀ _⦋0⦌ := Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ tP10.{u})
  let w11 : C₀ _⦋0⦌ := Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ tP11.{u})
  have hSrc {a b : tV0.{u} ⟶ tV3.{u}} (f : a ⟶ b) :
      C₀.δ 1 (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ a) :=
    (NatTrans.naturality_apply Φ (SimplexCategory.δ 1).op (ComposableArrows.mk₁ f)).symm.trans
      (congrArg (Φ.app (op ⦋0⦌)) (nerve.ext_of_isThin (by funext i; fin_cases i; rfl)))
  have hTgt {a b : tV0.{u} ⟶ tV3.{u}} (f : a ⟶ b) :
      C₀.δ 0 (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ b) :=
    (NatTrans.naturality_apply Φ (SimplexCategory.δ 0).op (ComposableArrows.mk₁ f)).symm.trans
      (congrArg (Φ.app (op ⦋0⦌)) (nerve.ext_of_isThin (by funext i; fin_cases i; rfl)))
  let E₀₂ : SSet.Edge w00 w01 :=
    SSet.Edge.mk (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f00_01)) (hSrc f00_01) (hTgt f00_01)
  let Eα : SSet.Edge w01 w11 :=
    SSet.Edge.mk (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f01_11)) (hSrc f01_11) (hTgt f01_11)
  let E₀₁ : SSet.Edge w00 w10 :=
    SSet.Edge.mk (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f00_10)) (hSrc f00_10) (hTgt f00_10)
  let E₁₂ : SSet.Edge w10 w11 :=
    SSet.Edge.mk (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f10_11)) (hSrc f10_11) (hTgt f10_11)
  let Ediag : SSet.Edge w00 w11 :=
    SSet.Edge.mk (Φ.app (op ⦋1⦌) ((nerve (tV0.{u} ⟶ tV3.{u})).δ 1 sA))
      ((NatTrans.naturality_apply Φ (SimplexCategory.δ 1).op _).symm.trans
        (congrArg (Φ.app (op ⦋0⦌)) (nerve.ext_of_isThin (by funext i; fin_cases i; rfl))))
      ((NatTrans.naturality_apply Φ (SimplexCategory.δ 0).op _).symm.trans
        (congrArg (Φ.app (op ⦋0⦌)) (nerve.ext_of_isThin (by funext i; fin_cases i; rfl))))
  have hCompA : SSet.HomotopyCategory.homMk E₀₂ ≫ SSet.HomotopyCategory.homMk Eα =
      SSet.HomotopyCategory.homMk Ediag := by
    refine SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (Φ.app (op ⦋2⦌) sA) ?_ ?_ ?_)
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ 2).op sA).symm.trans
        (congrArg (Φ.app (op ⦋1⦌))
          (show (nerve (tV0.{u} ⟶ tV3.{u})).δ 2 sA = ComposableArrows.mk₁ f00_01 from
            nerve.ext_of_isThin (by funext i; fin_cases i <;> rfl)))
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ 0).op sA).symm.trans
        (congrArg (Φ.app (op ⦋1⦌))
          (show (nerve (tV0.{u} ⟶ tV3.{u})).δ 0 sA = ComposableArrows.mk₁ f01_11 from
            nerve.ext_of_isThin (by funext i; fin_cases i <;> rfl)))
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ 1).op sA).symm
  have hCompB : SSet.HomotopyCategory.homMk E₀₁ ≫ SSet.HomotopyCategory.homMk E₁₂ =
      SSet.HomotopyCategory.homMk Ediag := by
    refine SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (Φ.app (op ⦋2⦌) sB) ?_ ?_ ?_)
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ 2).op sB).symm.trans
        (congrArg (Φ.app (op ⦋1⦌))
          (show (nerve (tV0.{u} ⟶ tV3.{u})).δ 2 sB = ComposableArrows.mk₁ f00_10 from
            nerve.ext_of_isThin (by funext i; fin_cases i <;> rfl)))
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ 0).op sB).symm.trans
        (congrArg (Φ.app (op ⦋1⦌))
          (show (nerve (tV0.{u} ⟶ tV3.{u})).δ 0 sB = ComposableArrows.mk₁ f10_11 from
            nerve.ext_of_isThin (by funext i; fin_cases i <;> rfl)))
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ 1).op sB).symm.trans
        (congrArg (Φ.app (op ⦋1⦌)) hDiag.symm)
  exact ⟨_, _, _, _, E₀₂, Eα, E₀₁, E₁₂,
    (app_eq_yonedaEquiv_comp Φ _).trans (congrArg SSet.yonedaEquiv h₀₂),
    (app_eq_yonedaEquiv_comp Φ _).trans (congrArg SSet.yonedaEquiv hα),
    (app_eq_yonedaEquiv_comp Φ _).trans (congrArg SSet.yonedaEquiv h₀₁),
    (app_eq_yonedaEquiv_comp Φ _).trans (congrArg SSet.yonedaEquiv h₁₂),
    hCompA.trans hCompB.symm⟩

/-- The 4-path square identity for `straightenedEdge` of a 2-simplex
`τ : Δ[2] ⟶ ambientUniversalProjection.{u}.left`. -/
theorem ambientUniversal_twoSimplex_square
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    let σ := τ ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let b₀ := G.obj ⟨⟨0⟩⟩
    let b₁ := G.obj ⟨⟨1⟩⟩
    let b₂ := G.obj ⟨⟨2⟩⟩
    let C₀ := (ambientMarkedValue b₀).obj
    let C₁ := (ambientMarkedValue b₁).obj
    let C₂ := (ambientMarkedValue b₂).obj
    have : C₀.Quasicategory := (quasicategory_ulift_iff b₀.unop.1).2 b₀.unop.2
    let e₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ C₀ :=
      straightenedEdge (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by rw [Category.assoc]; exact yonedaEquiv_precomp_obj (SimplexCategory.δ (2 : Fin 3)) σ 0))
    let e₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ C₁ :=
      straightenedEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by rw [Category.assoc]; exact yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 3)) σ 0))
    let e₀₂ : (Δ[1] : SSet.{u + 1}) ⟶ C₀ :=
      straightenedEdge (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by rw [Category.assoc]; exact yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 3)) σ 0))
    let x₂ : (Δ[0] : SSet.{u + 1}) ⟶ C₂ :=
      straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by rw [Category.assoc]; exact yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) σ 0))
    let α_x₂ : (Δ[1] : SSet.{u + 1}) ⟶ C₀ :=
      lift (triangleHomotopy G rfl rfl)
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ x₂ ≫
          eqToHom (ambientMarkedEvaluation_value_eq b₂).symm) ≫
        ambientMarkedEvaluation.{u}.diagram.presheaf.action b₀ b₂ ≫
        eqToHom (ambientMarkedEvaluation_value_eq b₀)
    let F₀₁ : C₁ ⟶ C₀ :=
      (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv b₁.unop b₀.unop
        (SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)))
    ∃ (a b c d : C₀ _⦋0⦌)
      (E₀₂ : C₀.Edge a c) (Eα : C₀.Edge c d)
      (E₀₁ : C₀.Edge a b) (E₁₂ : C₀.Edge b d),
      E₀₂.edge = SSet.yonedaEquiv e₀₂ ∧
      Eα.edge = SSet.yonedaEquiv α_x₂ ∧
      E₀₁.edge = SSet.yonedaEquiv e₀₁ ∧
      E₁₂.edge = SSet.yonedaEquiv (e₁₂ ≫ F₀₁) ∧
      SSet.HomotopyCategory.homMk E₀₂ ≫ SSet.HomotopyCategory.homMk Eα =
        SSet.HomotopyCategory.homMk E₀₁ ≫ SSet.HomotopyCategory.homMk E₁₂ := by
  intro σ G b₀ b₁ b₂ C₀ C₁ C₂ e₀₁ e₁₂ e₀₂ x₂ α_x₂ F₀₁
  have : C₀.Quasicategory := (quasicategory_ulift_iff b₀.unop.1).2 b₀.unop.2
  let a := ambientStraighteningTranspose (Over.homMk τ rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
  let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 (Δ[2] : SSet.{u + 1}))
  let Φ : (tV0.{u} ⟶[SSet.{u + 1}] tV3.{u}) ⟶ C₀ :=
    homMap J (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_last σ) ≫
      SimplicialPresheafDiagram.component a b₀
  have h00_01 : tP00.{u}.I ⊆ tP01.{u}.I := by
    intro t ht; rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact Or.inl (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp ht]; exact Or.inr (Or.inr rfl)
  have h01_11 : tP01.{u}.I ⊆ tP11.{u}.I := by
    intro t ht
    rcases ht with (rfl | ht) | (rfl | ht)
    · exact Or.inl (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp ht]; exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp ht]; exact Or.inr (Or.inr (Or.inr rfl))
  have h00_10 : tP00.{u}.I ⊆ tP10.{u}.I := by
    intro t ht; rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact Or.inl (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp ht]; exact Or.inr (Or.inr rfl)
  have h10_11 : tP10.{u}.I ⊆ tP11.{u}.I := by
    intro t ht
    rcases ht with (rfl | ht) | (rfl | ht)
    · exact Or.inl (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp ht]; exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp ht]; exact Or.inr (Or.inr (Or.inr rfl))
  have : Quiver.IsThin (tV0.{u} ⟶ tV3.{u}) :=
    fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  refine thin_poset_square_comm Φ h00_01 h01_11 h00_10 h10_11 ?_
    (ambientUniversal_twoSimplex_edgeα τ h01_11) ?_
    (ambientUniversal_twoSimplex_edge12 τ h10_11)
  · have hEq : SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h00_01) : tP00.{u} ⟶ tP01.{u})) =
        thickeningTriangleEdge (x := tV0.{u}) (y := tV2.{u}) (z := tV3.{u}) (by decide) (by decide) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      apply nerve.ext_of_isThin (C := tV0.{u} ⟶ tV3.{u}) (n := op ⦋1⦌)
      funext i; fin_cases i <;> rfl
    exact (congrArg (· ≫ Φ) hEq).trans
      (ambientUniversal_twoSimplex_face τ (SimplexCategory.δ (1 : Fin 3)) 0 rfl)
  · have hEq : SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE h00_10) : tP00.{u} ⟶ tP10.{u})) =
        thickeningTriangleEdge (x := tV0.{u}) (y := tV1.{u}) (z := tV3.{u}) (by decide) (by decide) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      apply nerve.ext_of_isThin (C := tV0.{u} ⟶ tV3.{u}) (n := op ⦋1⦌)
      funext i; fin_cases i <;> rfl
    exact (congrArg (· ≫ Φ) hEq).trans
      (ambientUniversal_twoSimplex_face τ (SimplexCategory.δ (2 : Fin 3)) 0 rfl)

/-- Any edge `e : Δ[1] ⟶ M.obj` lying in `M.marked` extends to a marked map `sharp Δ[1] ⟶ M`. -/
private def sharpEdgeHom {M : MarkedSSet.{u + 1}} (e : (Δ[1] : SSet.{u + 1}) ⟶ M.obj)
    (he : e ∈ M.marked) : MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) ⟶ M :=
  ⟨e, fun {a} _ ↦ by
    have ha : a = 𝟙 (Δ[1] : SSet.{u + 1}) ∨
        a = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ∨
        a = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
      have h : ∀ f : ⦋1⦌ ⟶ ⦋1⦌, f = 𝟙 ⦋1⦌ ∨ f = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
          f = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
        intro f
        have hle := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
        generalize h0 : f.toOrderHom 0 = i0 at hle
        generalize h1 : f.toOrderHom 1 = i1 at hle
        fin_cases i0 <;> fin_cases i1
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]))
        · exact Or.inl (by ext i; fin_cases i <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1])
        · exact absurd hle (by decide)
        · exact Or.inr (Or.inr (by ext i; fin_cases i <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]))
      let f : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv a)
      have haEq : a = stdSimplex.map f := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_map]
        exact (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv (SSet.yonedaEquiv a)).symm
      rcases h f with hf | hf | hf
      · left; rw [haEq, hf]; exact CategoryTheory.Functor.map_id stdSimplex ⦋1⦌
      · right; left; rw [haEq, hf, Functor.map_comp]; rfl
      · right; right; rw [haEq, hf, Functor.map_comp]; rfl
    rcases ha with rfl | rfl | rfl
    · simpa only [Category.id_comp] using he
    · rw [Category.assoc]
      have hσ : stdSimplex.σ (0 : Fin 1) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hc : stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ e =
          SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
        rw [hσ]
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ e =
            SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
          apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const _).symm
        exact (congrArg (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ ·) h0).trans
          (SSet.comp_const _ _)
      rw [hc]; exact M.const_mem _
    · rw [Category.assoc]
      have hσ : stdSimplex.σ (0 : Fin 1) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hc : stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ e =
          SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
        rw [hσ]
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ e =
            SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
          apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const _).symm
        exact (congrArg (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ ·) h0).trans
          (SSet.comp_const _ _)
      rw [hc]; exact M.const_mem _⟩

/-- **Cartesian-edge straightening criterion.** If `e : Δ[1] ⟶ ambientUniversalProjection.{u}.left`
is a Cartesian edge of `ambientUniversalProjection.{u}.hom`, then its straightened edge
`straightenedEdge e` is an isomorphism in the homotopy category of its fiber. -/
theorem isIso_homMk_straightenedEdge_of_isCartesian
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left)
    (he : IsCartesianEdge ambientUniversalProjection.{u}.hom e) :
    let b₀ := (SSet.yonedaEquiv (e ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩
    let C₀ := (ambientMarkedValue b₀).obj
    have : C₀.Quasicategory := (quasicategory_ulift_iff b₀.unop.1).2 b₀.unop.2
    IsIso (SSet.HomotopyCategory.homMk (X := C₀) (SSet.Edge.mk' (SSet.yonedaEquiv (straightenedEdge e)))) := by
  intro b₀ C₀
  have : C₀.Quasicategory := (quasicategory_ulift_iff b₀.unop.1).2 b₀.unop.2
  let σ₁ := e ≫ ambientUniversalProjection.{u}.hom
  have heMarked : e ∈ ambientMarkedUniversalProjection.{u}.left.marked := by
    have hMem : ∀ {M₁ M₂ : MarkedSSet.{u + 1}} (h : M₁ = M₂) {e' : (Δ[1] : SSet.{u + 1}) ⟶ M₁.obj},
        e' ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ M₂.marked → e' ∈ M₁.marked := by
      rintro _ _ rfl e' h'; simpa using h'
    exact hMem ambientMarkedUniversalProjection_eq_natural.{u}
      (by rw [eqToHom_refl, Category.comp_id]; exact he)
  let mSharp : Over.mk (MarkedSSet.sharp.map σ₁) ⟶ ambientMarkedUniversalProjection.{u} :=
    Over.homMk (sharpEdgeHom e heMarked) (MarkedSSet.hom_ext rfl)
  let aM := ((coherentMarkedStraighteningAdjunction ambCounit.{u}).homEquiv
    (Over.mk (MarkedSSet.sharp.map σ₁)) ambientMarkedEvaluation.{u}).symm mSharp
  have haM_hom : aM.hom = ambientStraighteningTranspose (Over.homMk e rfl) :=
    coherentMarkedStraighteningAdjunction_homEquiv_symm_hom ambCounit.{u}
      (Over.mk (MarkedSSet.sharp.map σ₁)) ambientMarkedEvaluation.{u} mSharp
  have hMem : straightenedEdge e ∈ (ambientMarkedValue b₀).marked := by
    let lbl := straighteningEdgeLabel σ₁ ambCounit.{u} (𝟙 Δ[1])
    have hLbl : lbl = b₀ := by
      have h1 := straighteningLabel_ambient_eq (stdSimplex.δ (1 : Fin 2) ≫ e)
      have h2 : (stdSimplex.δ (1 : Fin 2) ≫ e) ≫ ambientUniversalProjection.{u}.hom =
          stdSimplex.δ (1 : Fin 2) ≫ σ₁ := Category.assoc _ _ _
      have h3 : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ σ₁)) = b₀ := by
        rw [coherentNerveVertexEquiv_eval]
        exact yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 2)) σ₁ 0
      refine Eq.trans ?_ (h1.trans (by rw [h2]; exact h3))
      dsimp only [lbl, straighteningEdgeLabel]
      rw [straighteningLabel_eq, straighteningLabel_eq, Category.comp_id, h2]
      congr 2
    have hJoined : straighteningJoinedEdge σ₁ ambCounit.{u} (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        SimplicialPresheafDiagram.component aM.hom lbl ∈ (ambientMarkedValue lbl).marked :=
      aM.map_mem lbl (straighteningJoinedEdge_mem (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) σ₁
        ambCounit.{u} (f := 𝟙 (Δ[1] : SSet.{u + 1})) trivial)
    rw [haM_hom] at hJoined
    have hS : (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1])).obj ⟨⟨0⟩⟩ =
        (coherentRelativeConeBase σ₁ ambCounit.{u}).obj lbl :=
      (joinedOrdinal_obj_castSucc σ₁ 0).trans
        (congrArg (coherentRelativeConeBase σ₁ ambCounit.{u}).obj hLbl.symm)
    have hTrans : ∀ (b' : ambB.{u}) (hb' : b' = b₀)
        (hSb : (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1])).obj ⟨⟨0⟩⟩ =
          (coherentRelativeConeBase σ₁ ambCounit.{u}).obj b'),
        (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
            hSb (joinedOrdinal_obj_last σ₁) ≫
          SimplicialPresheafDiagram.component
            (ambientStraighteningTranspose (Over.homMk e rfl)) b') ∈
          (ambientMarkedValue b').marked →
        straightenedEdge e ∈ (ambientMarkedValue b₀).marked := by
      rintro _ rfl hSb h
      exact h
    refine hTrans lbl hLbl hS ?_
    have hEqEdge :
        thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
            hS (joinedOrdinal_obj_last σ₁) =
        straighteningJoinedEdge σ₁ ambCounit.{u} (𝟙 Δ[1]) := by
      dsimp only [straighteningJoinedEdge, coherentTriangleHomEdge]
      have h1 := homMap_comp (rfl : straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) = _)
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := coherentTriangleVertex 0) (d := coherentTriangleVertex 2)
        rfl rfl (straighteningJoinedEdge_obj_source σ₁ ambCounit.{u} (𝟙 Δ[1]))
        (straighteningJoinedEdge_obj_target σ₁ ambCounit.{u} (𝟙 Δ[1]))
        hS (joinedOrdinal_obj_last σ₁)
      rw [Category.assoc]
      exact congrArg (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫ ·)
        (by simpa only [homMap, eqToHom_refl, Category.comp_id] using h1.symm)
    rw [← Category.assoc, hEqEdge]
    exact hJoined
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ((mem_naturalOverPoint_iff C₀ (straightenedEdge e)).1 hMem)

end

end HigherToposTheory.EtaleRepresentableUniversal
