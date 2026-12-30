module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraightening
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraightening
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter6.LTopCoherentNerve
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import HigherToposTheory.Chapter3.MarkedCoherentStraightening

/-!
# Straightened fiber homotopy-category functor and finality invariance

For any vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` classifying a quasicategory
`b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)`
(`M := ambientMarkedValue b`), this module constructs the straightened fiber functor

```
straightenedFiberFunctor x :
  (pullback ambientUniversalProjection.{u}.hom x).HomotopyCategory ⥤ M.obj.HomotopyCategory
```

and proves:
- `δ1_comp_straightenedEdge` and `δ0_comp_straightenedEdge_fiber` (endpoints of straightened edges),
- `mapHomotopyCategory_fiberComparison_comp_straightenedFiberFunctor`:
  `SSet.mapHomotopyCategory (ambientUniversalFiberComparison x) ⋙ straightenedFiberFunctor x = 𝟭 _`,
- `isEquivalence_straightenedFiberFunctor`: `straightenedFiberFunctor x` is an equivalence of
  categories,
- `isFinal_straightenedFiberObj_iff`: `straightenedFiberObj x` preserves and reflects final objects
  of the fiber `pullback ambientUniversalProjection.{u}.hom x`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open SimplicialThickening
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Canonical map `Δ[0] ⟶ 𝟙_ SSet` into the terminal tensor unit. -/
private def ptToUnit : (Δ[0] : SSet.{u + 1}) ⟶ 𝟙_ SSet.{u + 1} :=
  (isTerminalTensorUnit (C := SSet.{u + 1})).from (Δ[0] : SSet.{u + 1})

/-- Helper: `SSet.yonedaEquiv (stdSimplex.map u ≫ σ) = cosimplicialThickening.map u ≫ SSet.yonedaEquiv σ`. -/
private theorem yonedaEquiv_precomp {m n : ℕ} (u : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (Δ[n] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    SSet.yonedaEquiv (stdSimplex.map u ≫ σ) =
      cosimplicialThickening.{u + 1}.map u ≫ SSet.yonedaEquiv σ := by
  have hNat : cosimplicialThickening.{u + 1}.map u ≫ coherentRealizationStdSimplexIso.inv.app ⦋n⦌ =
      coherentRealizationStdSimplexIso.inv.app ⦋m⦌ ≫
        coherentRealization.map (stdSimplex.map u) :=
    coherentRealizationStdSimplexIso.inv.naturality u
  rw [← coherentRealization_comp_ambCounit_eq, ← coherentRealization_comp_ambCounit_eq,
    coherentRealization.map_comp, ← Category.assoc, ← Category.assoc, ← hNat]
  simp only [Category.assoc]

/-- Helper: `catInfinity.homVertexEquiv` sends `ptToUnit ≫ eId SSet b` to `𝟙 b.unop.1`. -/
private theorem homVertexEquiv_ptToUnit_eId (b : ambientOppositeQuasicategories.{u}) :
    catInfinity.homVertexEquiv b.unop b.unop
      (SSet.yonedaEquiv (ptToUnit.{u} ≫ eId SSet.{u + 1} b)) = 𝟙 b.unop.1 := by
  have hY : SSet.yonedaEquiv (ptToUnit.{u} ≫ eId SSet.{u + 1} b) =
      SSet.unitHomEquiv _ (eId SSet.{u + 1} b.unop) := by
    change ((eId SSet.{u + 1} b).app (op ⦋0⦌)) (ptToUnit.{u}.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      ((eId SSet.{u + 1} b.unop).app (op ⦋0⦌)) PUnit.unit
    rfl
  exact (congrArg (catInfinity.homVertexEquiv b.unop b.unop) hY).trans (homVertexEquiv_eId b.unop)

/-- Helper: `homMap` on a degenerate simplex `stdSimplex.isTerminalObj₀.from Δ[n] ≫ x` sends every
endpoint path `i ⟶ j` (`i ≤ j`) in `cosimplicialThickening.obj ⦋n⦌` to `ptToUnit ≫ eId SSet b`. -/
private theorem yonedaEquiv_const_map_endpoint {n : ℕ}
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
    let G := SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u + 1}) ≫ x)
    thickeningVertexOfPath (thickeningEndpointPath (⟨i⟩ : ULift.{u + 1} (Fin (n + 1))) ⟨j⟩ hij :
        (⟨⟨i⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋n⦌) ⟶ ⟨⟨j⟩⟩) ≫
      G.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ≫
      eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦ (p ⟶[SSet.{u + 1}] q))
        (yonedaEquiv_const_vertex_obj x i) (yonedaEquiv_const_vertex_obj x j)) =
      ptToUnit.{u} ≫ eId SSet.{u + 1} b := by
  intro b G
  let u : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  have hu : stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u + 1}) = stdSimplex.map u :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hG : G = cosimplicialThickening.{u + 1}.map u ≫ SSet.yonedaEquiv x := by
    dsimp only [G]; rw [hu]; exact yonedaEquiv_precomp u x
  have hIdPath : thickeningVertexOfPath (thickeningEndpointPath
      (⟨i⟩ : ULift.{u + 1} (Fin (n + 1))) ⟨j⟩ hij :
      (⟨⟨i⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋n⦌) ⟶ ⟨⟨j⟩⟩) ≫
      (cosimplicialThickening.{u + 1}.map u).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ =
      ptToUnit.{u} ≫ eId SSet.{u + 1} (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    apply SimplicialThickening.Path.ext
    ext ⟨t⟩
    fin_cases t
    simp only [thickeningVertexOfPath, thickeningEndpointPath, cosimplicialThickening,
      SimplicialThickening.functor, eId, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      CategoryTheory.nerveMap]
    change (⟨0⟩ : ULift.{u + 1} (Fin 1)) ∈ (u.toOrderHom.uliftMap '' {⟨i⟩, ⟨j⟩}) ↔
      (⟨0⟩ : ULift.{u + 1} (Fin 1)) ∈ ({⟨0⟩} : Set _)
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨i⟩, Or.inl rfl, rfl⟩⟩
  have hMapEq : ∀ (F₁ F₂ : cosimplicialThickening.{u + 1}.obj ⦋n⦌ ⟶ ambientOppositeQuasicategories.{u})
      (hF : F₁ = F₂) (hi : F₁.obj ⟨⟨i⟩⟩ = b) (hj : F₁.obj ⟨⟨j⟩⟩ = b),
      F₁.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
          (p ⟶[SSet.{u + 1}] q)) hi hj) =
      F₂.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
          (p ⟶[SSet.{u + 1}] q)) (hF ▸ hi) (hF ▸ hj)) := by
    rintro F _ rfl _ _; rfl
  rw [hMapEq G _ hG (yonedaEquiv_const_vertex_obj x i) (yonedaEquiv_const_vertex_obj x j)]
  change thickeningVertexOfPath _ ≫
    ((cosimplicialThickening.{u + 1}.map u).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ≫
      (SSet.yonedaEquiv x).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩) ≫ eqToHom _ = _
  rw [← Category.assoc (thickeningVertexOfPath _), ← Category.assoc (thickeningVertexOfPath _),
    hIdPath, Category.assoc, Category.assoc]
  have hIdX : eId SSet.{u + 1} (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋0⦌) ≫
      (SSet.yonedaEquiv x).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ =
      eId SSet.{u + 1} ((SSet.yonedaEquiv x).obj ⟨⟨0⟩⟩) :=
    (SSet.yonedaEquiv x).map_id ⟨⟨0⟩⟩
  rw [← Category.assoc (eId _ _), hIdX]
  have hEqB : (SSet.yonedaEquiv x).obj ⟨⟨0⟩⟩ = b :=
    (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm
  have hIdCast : ∀ {c₁ c₂ : ambientOppositeQuasicategories.{u}} (hc : c₁ = c₂),
      eId SSet.{u + 1} c₁ ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
        (p ⟶[SSet.{u + 1}] q)) hc hc) = eId SSet.{u + 1} c₂ := by
    rintro _ _ rfl; exact Category.comp_id _
  rw [hIdCast hEqB]

/-- Naturality of `straightenedVertex` with respect to restricting a 1-simplex `e` along a face
`δ j : ⦋0⦌ ⟶ ⦋1⦌`. -/
private theorem straightenedVertex_of_edge_face
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) (j : Fin 2) :
    let σ := e ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let u : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ j
    let i : Fin 2 := u.toOrderHom 0
    let a := ambientStraighteningTranspose (Over.homMk e rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
    let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[1])
    thickeningVertexOfPath (thickeningEndpointPath
        (⟨i.castSucc⟩ : ULift.{u + 1} (Fin 3)) ⟨2⟩ (Fin.le_last _) :
        (⟨⟨i.castSucc⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) ≫
      homMap J (joinedOrdinal_obj_castSucc σ i) (joinedOrdinal_obj_last σ) ≫
      SimplicialPresheafDiagram.component a (G.obj ⟨⟨i⟩⟩) =
      straightenedVertex (stdSimplex.map u ≫ e) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by rw [Category.assoc]; exact yonedaEquiv_precomp_obj u σ 0)) := by
  intro σ G u i a J
  let σ' := stdSimplex.map u ≫ σ
  let bU := (SSet.yonedaEquiv σ').obj ⟨⟨0⟩⟩
  have hbU : bU = G.obj ⟨⟨i⟩⟩ := yonedaEquiv_precomp_obj u σ 0
  have hNat := congrArg (fun t ↦ SimplicialPresheafDiagram.component t bU)
    (ambientStraighteningTranspose_precomp u e)
  rw [SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component] at hNat
  have hJoinNat := straighteningJoinedSimplex_naturality (p := σ') (q := σ) ambCounit.{u}
    (𝟙 (Δ[0] : SSet.{u + 1})) (stdSimplex.map u) rfl
  rw [Category.id_comp] at hJoinNat
  have hOrdNat : straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]) ≫
      coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u} =
      cosimplicialThickening.{u + 1}.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫ J := by
    unfold straighteningJoinedOrdinalSimplex
    rw [Category.assoc, hJoinNat]
    dsimp only [J, straighteningJoinedOrdinalSimplex]
    have hNatIso : cosimplicialThickening.{u + 1}.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫
        coherentRealizationStdSimplexIso.inv.app ⦋1 + 1⦌ =
        coherentRealizationStdSimplexIso.inv.app ⦋0 + 1⦌ ≫
          coherentRealization.map (stdSimplex.map (tensorHomOf u (𝟙 ⦋0⦌))) :=
      coherentRealizationStdSimplexIso.inv.naturality (tensorHomOf u (𝟙 ⦋0⦌))
    rw [← Category.assoc (cosimplicialThickening.{u + 1}.map _), hNatIso, Category.assoc,
      straighteningJoinedSimplex_restrict, Category.comp_id]
  have hCompEq : ∀ (c : ambientOppositeQuasicategories.{u}) (hc : bU = c),
      SimplicialPresheafDiagram.component
        (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ e) (Category.assoc _ _ _)))
        bU ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hc) =
      eqToHom (congrArg (coherentStraighteningPresheaf σ' ambCounit.{u}).value hc) ≫
        homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
          (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦
              k.obj c)
            (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) ≫
        SimplicialPresheafDiagram.component a c := by
    rintro _ rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hNat.symm
  have hAssocEq : (stdSimplex.map u ≫ e) ≫ ambientUniversalProjection.{u}.hom = σ' :=
    Category.assoc (stdSimplex.map u) e ambientUniversalProjection.{u}.hom
  have hSV : straightenedVertex (stdSimplex.map u ≫ e) ≫
      eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) (congrArg (fun s ↦
        (SSet.yonedaEquiv s : cosimplicialThickening.{u + 1}.obj ⦋0⦌ ⟶
          ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩) hAssocEq)) =
      thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
          (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ e) (Category.assoc _ _ _)))
          bU := by
    have hTrans : ∀ {s₁ s₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
        (hs : s₁ = s₂) (m : Over.mk s₁ ⟶ ambientUniversalProjection.{u})
        (m' : Over.mk s₂ ⟶ ambientUniversalProjection.{u}), m.left = m'.left →
        (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (straighteningJoinedOrdinalSimplex s₁ ambCounit.{u} (𝟙 Δ[0]))
            (joinedOrdinal_obj_castSucc s₁ 0) (joinedOrdinal_obj_last s₁) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m)
            ((SSet.yonedaEquiv s₁ : cosimplicialThickening.{u + 1}.obj ⦋0⦌ ⟶
              ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩)) ≫
          eqToHom (congrArg (fun s : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} ↦
            (ambientMarkedValue ((SSet.yonedaEquiv s : cosimplicialThickening.{u + 1}.obj ⦋0⦌ ⟶
              ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩)).obj) hs) =
        thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (straighteningJoinedOrdinalSimplex s₂ ambCounit.{u} (𝟙 Δ[0]))
            (joinedOrdinal_obj_castSucc s₂ 0) (joinedOrdinal_obj_last s₂) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m')
            ((SSet.yonedaEquiv s₂ : cosimplicialThickening.{u + 1}.obj ⦋0⦌ ⟶
              ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩) := by
      rintro s _ rfl m m' hm
      have hmm : m = m' := Over.OverMorphism.ext hm
      subst hmm; exact Category.comp_id _
    exact hTrans hAssocEq (Over.homMk (stdSimplex.map u ≫ e) rfl)
      (Over.homMk (stdSimplex.map u ≫ e) (Category.assoc _ _ _)) rfl
  have hHM_gen : ∀ (c : ambientOppositeQuasicategories.{u}) (hc : bU = c),
      homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
        (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
        eqToHom (congrArg (coherentStraighteningPresheaf σ' ambCounit.{u}).value hc) ≫
        homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
          (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦
              k.obj c)
            (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]) ≫
          coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (by
          rw [← hc]
          exact (congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
            (joinedOrdinal_obj_castSucc σ' 0)).trans
            (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦
                k.obj bU)
              (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u})))
        ((congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
            (joinedOrdinal_obj_last σ')).trans
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl)) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.id_comp]
    exact homMap_comp rfl _ _ _ _ _ _
  have hMapComp : homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
        (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
      eqToHom (congrArg (coherentStraighteningPresheaf σ' ambCounit.{u}).value hbU) ≫
      homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶ coherentRelativeCone σ ambCounit.{u} ↦
            k.obj (G.obj ⟨⟨i⟩⟩))
          (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
        (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      homMap (cosimplicialThickening.{u + 1}.map (tensorHomOf u (𝟙 ⦋0⦌)))
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨i.castSucc⟩⟩) (d := ⟨⟨2⟩⟩) rfl rfl ≫
        homMap J (joinedOrdinal_obj_castSucc σ i) (joinedOrdinal_obj_last σ) := by
    refine (hHM_gen _ hbU).trans ?_
    exact (homMap_comp hOrdNat.symm (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨i.castSucc⟩⟩) (d := ⟨⟨2⟩⟩)
      rfl rfl (joinedOrdinal_obj_castSucc σ i) (joinedOrdinal_obj_last σ) _ _).symm
  have hVNat : thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      homMap (cosimplicialThickening.{u + 1}.map (tensorHomOf u (𝟙 ⦋0⦌)))
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨i.castSucc⟩⟩) (d := ⟨⟨2⟩⟩) rfl rfl =
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨i.castSucc⟩ : ULift.{u + 1} (Fin 3)) ⟨2⟩ (Fin.le_last _) :
        (⟨⟨i.castSucc⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    apply SimplicialThickening.Path.ext
    ext ⟨t⟩
    simp only [thickeningVertexOfPath, thickeningEndpointPath, homMap, eqToHom_refl,
      Category.comp_id, cosimplicialThickening, SimplicialThickening.functor,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CategoryTheory.nerveMap]
    change (⟨t⟩ : ULift.{u + 1} (Fin 3)) ∈ ((tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap ''
        {⟨0⟩, ⟨1⟩}) ↔ (⟨t⟩ : ULift.{u + 1} (Fin 3)) ∈ ({⟨i.castSucc⟩, ⟨2⟩} : Set _)
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨s⟩, hs | hs, ht⟩
      · cases hs; left; exact ht.symm
      · cases hs; right; exact ht.symm
    · rintro (ht | ht)
      · exact ⟨⟨0⟩, Or.inl rfl, ht.symm⟩
      · exact ⟨⟨1⟩, Or.inr rfl, ht.symm⟩
  symm
  have hEqJoin : straightenedVertex (stdSimplex.map u ≫ e) ≫
      eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
        (by rw [Category.assoc]; exact yonedaEquiv_precomp_obj u σ 0)) =
      (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (straighteningJoinedOrdinalSimplex σ' ambCounit.{u} (𝟙 Δ[0]))
          (joinedOrdinal_obj_castSucc σ' 0) (joinedOrdinal_obj_last σ') ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ e) (Category.assoc _ _ _)))
          bU) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hbU) :=
    (congrArg (_ ≫ ·) (eqToHom_trans _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hSV))
  refine hEqJoin.trans ?_
  rw [Category.assoc, Category.assoc, hCompEq (G.obj ⟨⟨i⟩⟩) hbU,
    ← Category.assoc (homMap _ _ _), ← Category.assoc (homMap _ _ _ ≫ eqToHom _),
    Category.assoc (homMap _ _ _), hMapComp]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hVNat))).trans ?_
  exact Category.assoc _ _ _

/-- The source vertex (`δ 1`) of `straightenedEdge e` is `straightenedVertex (stdSimplex.δ 1 ≫ e)`. -/
theorem δ1_comp_straightenedEdge
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    stdSimplex.δ (1 : Fin 2) ≫ straightenedEdge e =
      straightenedVertex (stdSimplex.δ (1 : Fin 2) ≫ e) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 2))
              (e ≫ ambientUniversalProjection.{u}.hom) 0)) := by
  dsimp only [straightenedEdge]
  rw [← Category.assoc, thickeningTriangleEdge_source]
  exact straightenedVertex_of_edge_face e 1

/-- Action formula for `δ 0 ≫ straightenedEdge e_tot` on any 1-simplex
`e_tot : Δ[1] ⟶ ambientUniversalProjection.left`. -/
private theorem δ0_comp_straightenedEdge_action
    (e_tot : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    let σ := e_tot ≫ ambientUniversalProjection.{u}.hom
    let G := SSet.yonedaEquiv σ
    let b₀ := G.obj ⟨⟨0⟩⟩
    let b₁ := G.obj ⟨⟨1⟩⟩
    let v₁ := stdSimplex.δ (0 : Fin 2) ≫ e_tot
    have hv₁Eq : (SSet.yonedaEquiv (v₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b₁ := by
      dsimp only [v₁, b₁, G, σ]
      rw [Category.assoc]
      exact yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 2)) σ 0
    stdSimplex.δ (0 : Fin 2) ≫ straightenedEdge e_tot =
      lift (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
          ((straightenedVertex v₁ ≫
            eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hv₁Eq)) ≫
            eqToHom (ambientMarkedEvaluation_value_eq b₁).symm) ≫
        ambientMarkedEvaluation.{u}.diagram.presheaf.action b₀ b₁ ≫
        eqToHom (ambientMarkedEvaluation_value_eq b₀) := by
  intro σ G b₀ b₁ v₁ hv₁Eq
  let a := ambientStraighteningTranspose (Over.homMk e_tot rfl : Over.mk σ ⟶ ambientUniversalProjection.{u})
  let J := straighteningJoinedOrdinalSimplex σ ambCounit.{u} (𝟙 Δ[1])
  dsimp only [straightenedEdge]
  rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), thickeningTriangleEdge_target,
    ← thickeningVertexOfPath_comp]
  have hJcomp := homMap_eComp J (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌))
    (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩)
    (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hJcomp))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [lift_map]
  have hOld : thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
      homMap J (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_castSucc σ 1) =
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₁ := by
    have h01 : thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) =
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (cosimplicialThickening.{u + 1}.map (inl' ⦋1⦌ ⦋0⦌))
          (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨0⟩⟩) (d := ⟨⟨1⟩⟩) rfl rfl := by
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₀
      apply SimplicialThickening.Path.ext
      ext ⟨t⟩
      simp only [thickeningVertexOfPath, thickeningEndpointPath, homMap, eqToHom_refl,
        Category.comp_id, cosimplicialThickening, SimplicialThickening.functor,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CategoryTheory.nerveMap]
      change (⟨t⟩ : ULift.{u + 1} (Fin 3)) ∈ ({⟨0⟩, ⟨1⟩} : Set _) ↔
        (⟨t⟩ : ULift.{u + 1} (Fin 3)) ∈ ((inl' ⦋1⦌ ⦋0⦌).toOrderHom.uliftMap '' {⟨0⟩, ⟨1⟩})
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (ht | ht)
        · exact ⟨⟨0⟩, Or.inl rfl, ht.symm⟩
        · exact ⟨⟨1⟩, Or.inr rfl, ht.symm⟩
      · rintro ⟨⟨s⟩, hs | hs, ht⟩
        · cases hs; exact Or.inl ht.symm
        · cases hs; exact Or.inr ht.symm
    rw [h01, Category.assoc]
    have hOldMap : homMap (cosimplicialThickening.{u + 1}.map (inl' ⦋1⦌ ⦋0⦌))
          (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨0⟩⟩) (d := ⟨⟨1⟩⟩) rfl rfl ≫
        homMap J (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_castSucc σ 1) =
        G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₁ := by
      have hComp : cosimplicialThickening.{u + 1}.map (inl' ⦋1⦌ ⦋0⦌) ≫ J =
          G ≫ coherentRelativeConeBase σ ambCounit.{u} := by
        dsimp only [J, straighteningJoinedOrdinalSimplex]
        have hNatIso : cosimplicialThickening.{u + 1}.map (inl' ⦋1⦌ ⦋0⦌) ≫
            coherentRealizationStdSimplexIso.inv.app ⦋1 + 1⦌ =
            coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫
              coherentRealization.map (stdSimplex.map (inl' ⦋1⦌ ⦋0⦌)) :=
          coherentRealizationStdSimplexIso.inv.naturality (inl' ⦋1⦌ ⦋0⦌)
        rw [← Category.assoc, hNatIso, Category.assoc, straighteningJoinedSimplex_oldFace,
          Category.id_comp, ← Category.assoc, ← Category.assoc _ ambCounit.{u},
          Category.assoc (coherentRealizationStdSimplexIso.inv.app ⦋1⦌),
          coherentRealization_comp_ambCounit_eq σ]
      exact (homMap_comp hComp (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨0⟩⟩) (d := ⟨⟨1⟩⟩) rfl rfl
        (joinedOrdinal_obj_castSucc σ 0) (joinedOrdinal_obj_castSucc σ 1) rfl rfl).trans (by
          dsimp only [homMap]; simp only [eqToHom_refl, Category.comp_id]; rfl)
    rw [hOldMap]
  rw [hOld]
  have haNat := SimplicialPresheaf.Transformation.action_naturality a b₀ b₁
  have hL : lift (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ (coherentRelativeConeBase σ ambCounit.{u}).map b₀ b₁)
      (thickeningVertexOfPath (thickeningEndpointPath
          (⟨1⟩ : ULift.{u + 1} (Fin 3)) ⟨2⟩ (by decide) :
          (⟨⟨1⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) ≫
        homMap J (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)) ≫
      eComp SSet.{u + 1} _ _ _ =
      lift (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
        (thickeningVertexOfPath (thickeningEndpointPath
          (⟨1⟩ : ULift.{u + 1} (Fin 3)) ⟨2⟩ (by decide) :
          (⟨⟨1⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) ≫
          homMap J (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)) ≫
        ((coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk σ)).presheaf.action b₀ b₁ := by
    rw [← Category.assoc (thickeningVertexOfPath _), ← lift_whiskerRight_assoc]
    exact congrArg (_ ≫ ·) (enrichedHomPresheaf_action (coherentRelativeConeBase σ ambCounit.{u})
      (coherentRelativeConeApex σ ambCounit.{u}) b₀ b₁).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL).trans
    ((Category.assoc _ _ _).trans ?_))
  change _ ≫ ((coherentStraighteningFunctor ambCounit.{u}).obj (Over.mk σ)).presheaf.action b₀ b₁ ≫
    SimplicialPresheaf.Transformation.mapValue a b₀ = _
  rw [haNat]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [lift_whiskerLeft]
  have hV1 := straightenedVertex_of_edge_face e_tot 0
  have hV1' : (thickeningVertexOfPath (thickeningEndpointPath
        (⟨1⟩ : ULift.{u + 1} (Fin 3)) ⟨2⟩ (by decide) :
        (⟨⟨1⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) ≫
      homMap J (joinedOrdinal_obj_castSucc σ 1) (joinedOrdinal_obj_last σ)) ≫
      SimplicialPresheaf.Transformation.mapValue a b₁ =
      straightenedVertex v₁ ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hv₁Eq) := by
    rw [Category.assoc]; exact hV1
  rw [hV1']
  have hVal : ∀ (b' : ambientOppositeQuasicategories.{u}),
      eqToHom (ambientMarkedEvaluation_value_eq b').symm = 𝟙 _ ∧
      eqToHom (ambientMarkedEvaluation_value_eq b') = 𝟙 _ := fun _ ↦ ⟨rfl, rfl⟩
  rw [(hVal b₁).1, (hVal b₀).2, Category.comp_id, Category.comp_id]

/-- Action of `ptToUnit ≫ eId SSet b` in `ambientMarkedEvaluation` is the identity on vertices. -/
private theorem ambientMarkedEvaluation_action_eId_vertex
    (b c₀ c₁ : ambientOppositeQuasicategories.{u}) (hc₀ : c₀ = b) (hc₁ : c₁ = b)
    (g : (Δ[0] : SSet.{u + 1}) ⟶ (c₀ ⟶[SSet.{u + 1}] c₁))
    (hg : g ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
        (p ⟶[SSet.{u + 1}] q)) hc₀ hc₁) = ptToUnit.{u} ≫ eId SSet.{u + 1} b)
    (w : (Δ[0] : SSet.{u + 1}) ⟶ (ambientMarkedValue c₁).obj) :
    lift g (w ≫ eqToHom (ambientMarkedEvaluation_value_eq c₁).symm) ≫
      ambientMarkedEvaluation.{u}.diagram.presheaf.action c₀ c₁ ≫
      eqToHom (ambientMarkedEvaluation_value_eq c₀) ≫
      eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hc₀) =
    w ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hc₁) := by
  cases hc₀; cases hc₁
  simp only [eqToHom_refl, Category.comp_id] at hg ⊢
  rw [hg]
  have hAct := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·)
    (ambientMarkedEvaluation_action_vertex (x := b) (y := b)
      (ptToUnit.{u} ≫ eId SSet.{u + 1} b)
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ w))
  have hδ0t : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
      𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hLift : stdSimplex.δ (0 : Fin 2) ≫
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ ptToUnit.{u} ≫ eId SSet.{u + 1} b)
        ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ w) ≫
          eqToHom (ambientMarkedEvaluation_value_eq b).symm) =
      lift (ptToUnit.{u} ≫ eId SSet.{u + 1} b)
        (w ≫ eqToHom (ambientMarkedEvaluation_value_eq b).symm) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, hδ0t, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc, ← Category.assoc, hδ0t,
        Category.id_comp]
  have hAct' : lift (ptToUnit.{u} ≫ eId SSet.{u + 1} b)
        (w ≫ eqToHom (ambientMarkedEvaluation_value_eq b).symm) ≫
      ambientMarkedEvaluation.{u}.diagram.presheaf.action b b ≫
      eqToHom (ambientMarkedEvaluation_value_eq b) =
      w ≫ (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv b.unop b.unop
        (SSet.yonedaEquiv (ptToUnit.{u} ≫ eId SSet.{u + 1} b))) := by
    rw [← hLift, Category.assoc]
    exact hAct.trans (by rw [← Category.assoc, ← Category.assoc, hδ0t, Category.id_comp])
  refine hAct'.trans ?_
  exact (congrArg (w ≫ ·) ((congrArg (SSet.uliftFunctor.{u + 1, u}).map
    (homVertexEquiv_ptToUnit_eId b)).trans (SSet.uliftFunctor.{u + 1, u}.map_id b.unop.1))).trans
    (Category.comp_id w)

/-- The target vertex (`δ 0`) of `straightenedEdge (e ≫ pullback.fst)` for an edge `e` in the
fiber over `x` is `straightenedVertex (stdSimplex.δ 0 ≫ e ≫ pullback.fst)`. -/
theorem δ0_comp_straightenedEdge_fiber
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ pullback ambientUniversalProjection.{u}.hom x) :
    let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
    let e_tot := e ≫ pullback.fst ambientUniversalProjection.{u}.hom x
    let v₁ := stdSimplex.δ (0 : Fin 2) ≫ e_tot
    have hσ : e_tot ≫ ambientUniversalProjection.{u}.hom =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ x := by
      dsimp only [e_tot]
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hσ₁ : v₁ ≫ ambientUniversalProjection.{u}.hom = x := by
      dsimp only [v₁]
      rw [Category.assoc, hσ, ← Category.assoc]
      have hT : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
          𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hT, Category.id_comp]
    stdSimplex.δ (0 : Fin 2) ≫ straightenedEdge e_tot ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
          (show (SSet.yonedaEquiv (e_tot ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b by
            rw [hσ]; exact yonedaEquiv_const_vertex_obj x 0)) =
      straightenedVertex v₁ ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
          (show (SSet.yonedaEquiv (v₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b by
            rw [hσ₁]; exact (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm)) := by
  intro b e_tot v₁ hσ hσ₁
  let σ := e_tot ≫ ambientUniversalProjection.{u}.hom
  let G := SSet.yonedaEquiv σ
  let b₀ := G.obj ⟨⟨0⟩⟩
  let b₁ := G.obj ⟨⟨1⟩⟩
  have hb₀ : b₀ = b := by dsimp only [b₀, G, σ]; rw [hσ]; exact yonedaEquiv_const_vertex_obj x 0
  have hb₁ : b₁ = b := by dsimp only [b₁, G, σ]; rw [hσ]; exact yonedaEquiv_const_vertex_obj x 1
  have hSrc := δ0_comp_straightenedEdge_action e_tot
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hSrc).trans ?_)
  have hgId : thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
      eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦ (p ⟶[SSet.{u + 1}] q))
        hb₀ hb₁) = ptToUnit.{u} ≫ eId SSet.{u + 1} b := by
    have hTransG : ∀ (s₁ s₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) (hs : s₁ = s₂)
        (h0 : (SSet.yonedaEquiv s₁).obj ⟨⟨0⟩⟩ = b) (h1 : (SSet.yonedaEquiv s₁).obj ⟨⟨1⟩⟩ = b),
        (SSet.yonedaEquiv s₁).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
          eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦ (p ⟶[SSet.{u + 1}] q))
            h0 h1) =
        (SSet.yonedaEquiv s₂).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
          eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦ (p ⟶[SSet.{u + 1}] q))
            (hs ▸ h0) (hs ▸ h1)) := by
      rintro s _ rfl _ _; rfl
    refine (congrArg (_ ≫ ·) (hTransG σ _ hσ hb₀ hb₁)).trans ?_
    exact yonedaEquiv_const_map_endpoint x 0 1 (by decide)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (ambientMarkedEvaluation_action_eId_vertex b b₀ b₁ hb₀ hb₁ _
    ((Category.assoc _ _ _).trans hgId) _).trans ?_
  rw [Category.assoc, eqToHom_trans]

/-- Quasicategory instance on the strict fiber `pullback ambientUniversalProjection.{u}.hom x`. -/
instance quasicategory_ambientUniversalFiber
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (pullback ambientUniversalProjection.{u}.hom x).Quasicategory :=
  have : InnerFibration (pullback.snd ambientUniversalProjection.{u}.hom x) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_ambientUniversalProjection.{u}).1
  SSet.quasicategory_of_innerFibration (pullback.snd ambientUniversalProjection.{u}.hom x)

/-- Quasicategory instance on `(ambientMarkedValue b).obj`. -/
instance quasicategory_ambientMarkedValue
    (b : ambientOppositeQuasicategories.{u}) :
    (ambientMarkedValue b).obj.Quasicategory :=
  (quasicategory_ulift_iff b.unop.1).2 b.unop.2

/-- Helper proof that `v ≫ pullback.fst ≫ p` classifies `b`. -/
private theorem fiberVertex_base_eq
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (v : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌) :
    (SSet.yonedaEquiv ((SSet.yonedaEquiv.symm v ≫
        pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) := by
  have hσ : (SSet.yonedaEquiv.symm v ≫ pullback.fst ambientUniversalProjection.{u}.hom x) ≫
      ambientUniversalProjection.{u}.hom = x := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hT : SSet.yonedaEquiv.symm v ≫ pullback.snd ambientUniversalProjection.{u}.hom x =
        𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (congrArg (· ≫ x) hT).trans (Category.id_comp x)
  rw [hσ]
  exact (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm

/-- Straightened vertex of `v` in the strict fiber `pullback ambientUniversalProjection.{u}.hom x`. -/
def straightenedFiberObj
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (v : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌) :
    (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv x))).obj _⦋0⦌ :=
  SSet.yonedaEquiv (straightenedVertex (SSet.yonedaEquiv.symm v ≫
      pullback.fst ambientUniversalProjection.{u}.hom x) ≫
    eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x v)))

/-- `straightenedFiberObj x` is a left inverse to `(ambientUniversalFiberComparison x).app (op ⦋0⦌)`. -/
theorem straightenedFiberObj_ambientUniversalFiberComparison
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (m : (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv x))).obj _⦋0⦌) :
    straightenedFiberObj x ((ambientUniversalFiberComparison x).app (op ⦋0⦌) m) = m := by
  dsimp only [straightenedFiberObj]
  have hY : SSet.yonedaEquiv.symm ((ambientUniversalFiberComparison x).app (op ⦋0⦌) m) =
      SSet.yonedaEquiv.symm m ≫ ambientUniversalFiberComparison x :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have hAssoc : SSet.yonedaEquiv.symm ((ambientUniversalFiberComparison x).app (op ⦋0⦌) m) ≫
      pullback.fst ambientUniversalProjection.{u}.hom x =
      SSet.yonedaEquiv.symm m ≫ ambientUniversalFiberComparison x ≫
        pullback.fst ambientUniversalProjection.{u}.hom x := by
    rw [hY, Category.assoc]
  have hTrans : ∀ {v₁ v₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
      (hv : v₁ = v₂)
      (h1 : (SSet.yonedaEquiv (v₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x))
      (h2 : (SSet.yonedaEquiv (v₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)),
      straightenedVertex v₁ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h1) =
        straightenedVertex v₂ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h2) := by
    rintro v _ rfl _ _; rfl
  have h2 : (SSet.yonedaEquiv ((SSet.yonedaEquiv.symm m ≫ ambientUniversalFiberComparison x ≫
      pullback.fst ambientUniversalProjection.{u}.hom x) ≫
      ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) := by
    have hσ : (SSet.yonedaEquiv.symm m ≫ ambientUniversalFiberComparison x ≫
        pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        ambientUniversalProjection.{u}.hom = x := by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      have hT : (SSet.yonedaEquiv.symm m ≫ ambientUniversalFiberComparison x) ≫
          pullback.snd ambientUniversalProjection.{u}.hom x = 𝟙 (Δ[0] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact (congrArg (· ≫ x) hT).trans (Category.id_comp x)
    rw [hσ]
    exact (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm
  have hSV : straightenedVertex (SSet.yonedaEquiv.symm
        ((ambientUniversalFiberComparison x).app (op ⦋0⦌) m) ≫
      pullback.fst ambientUniversalProjection.{u}.hom x) ≫
      eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
        (fiberVertex_base_eq x ((ambientUniversalFiberComparison x).app (op ⦋0⦌) m))) =
      SSet.yonedaEquiv.symm m :=
    (hTrans hAssoc (fiberVertex_base_eq x _) h2).trans
      (straightenedVertex_ambientUniversalFiberComparison x (SSet.yonedaEquiv.symm m))
  exact (congrArg SSet.yonedaEquiv hSV).trans (Equiv.apply_symm_apply _ m)

/-- Helper proof that `e ≫ pullback.fst ≫ p` classifies `b` at vertex `0`. -/
private theorem fiberEdge_base_eq
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ pullback ambientUniversalProjection.{u}.hom x) :
    (SSet.yonedaEquiv ((e ≫ pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) := by
  have hσ : (e ≫ pullback.fst ambientUniversalProjection.{u}.hom x) ≫
      ambientUniversalProjection.{u}.hom =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ x := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hσ]
  exact yonedaEquiv_const_vertex_obj x 0

/-- Straightened edge of an edge `e` in the strict fiber
`pullback ambientUniversalProjection.{u}.hom x`. -/
def straightenedFiberEdge
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    {v w : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌}
    (e : (pullback ambientUniversalProjection.{u}.hom x).Edge v w) :
    (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv x))).obj.Edge (straightenedFiberObj x v) (straightenedFiberObj x w) := by
  let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
  let e_tot := SSet.yonedaEquiv.symm e.edge ≫ pullback.fst ambientUniversalProjection.{u}.hom x
  let eStr : (Δ[1] : SSet.{u + 1}) ⟶ (ambientMarkedValue b).obj :=
    straightenedEdge e_tot ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
      (fiberEdge_base_eq x (SSet.yonedaEquiv.symm e.edge)))
  refine SSet.Edge.mk (SSet.yonedaEquiv eStr) ?_ ?_
  · have hSrcE : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]; exact congrArg SSet.yonedaEquiv.symm e.src_eq
    have hV : stdSimplex.δ (1 : Fin 2) ≫ e_tot =
        SSet.yonedaEquiv.symm v ≫ pullback.fst ambientUniversalProjection.{u}.hom x := by
      dsimp only [e_tot]; rw [← Category.assoc, hSrcE]
    have hTrans : ∀ {v₁ v₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
        (hv : v₁ = v₂)
        (h1 : (SSet.yonedaEquiv (v₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b)
        (h2 : (SSet.yonedaEquiv (v₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b),
        straightenedVertex v₁ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h1) =
          straightenedVertex v₂ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h2) := by
      rintro _ _ rfl _ _; rfl
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ eStr =
        straightenedVertex (SSet.yonedaEquiv.symm v ≫
          pullback.fst ambientUniversalProjection.{u}.hom x) ≫
          eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x v)) := by
      dsimp only [eStr]
      rw [← Category.assoc, δ1_comp_straightenedEdge e_tot, Category.assoc, eqToHom_trans]
      exact hTrans hV (by rw [hV]; exact fiberVertex_base_eq x v) (fiberVertex_base_eq x v)
    have hY := congrArg SSet.yonedaEquiv hSrc
    exact (stdSimplex.yonedaEquiv_δ_comp eStr (1 : Fin 2)).symm.trans hY
  · have hTgtE : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]; exact congrArg SSet.yonedaEquiv.symm e.tgt_eq
    have hV : stdSimplex.δ (0 : Fin 2) ≫ e_tot =
        SSet.yonedaEquiv.symm w ≫ pullback.fst ambientUniversalProjection.{u}.hom x := by
      dsimp only [e_tot]; rw [← Category.assoc, hTgtE]
    have hTrans : ∀ {v₁ v₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
        (hv : v₁ = v₂)
        (h1 : (SSet.yonedaEquiv (v₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b)
        (h2 : (SSet.yonedaEquiv (v₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b),
        straightenedVertex v₁ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h1) =
          straightenedVertex v₂ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h2) := by
      rintro _ _ rfl _ _; rfl
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ eStr =
        straightenedVertex (SSet.yonedaEquiv.symm w ≫
          pullback.fst ambientUniversalProjection.{u}.hom x) ≫
          eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x w)) := by
      refine (δ0_comp_straightenedEdge_fiber x (SSet.yonedaEquiv.symm e.edge)).trans ?_
      exact hTrans hV (by rw [hV]; exact fiberVertex_base_eq x w) (fiberVertex_base_eq x w)
    have hY := congrArg SSet.yonedaEquiv hTgt
    exact (stdSimplex.yonedaEquiv_δ_comp eStr (0 : Fin 2)).symm.trans hY

/-- `straightenedFiberEdge x` sends every `e.map (ambientUniversalFiberComparison x)` back to `e`
in `HomotopyCategory`. -/
theorem homMk_straightenedFiberEdge_ambientUniversalFiberComparison
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    {m₁ m₂ : (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv x))).obj _⦋0⦌}
    (e : (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv x))).obj.Edge m₁ m₂) :
    SSet.HomotopyCategory.homMk (straightenedFiberEdge x (e.map (ambientUniversalFiberComparison x))) =
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (straightenedFiberObj_ambientUniversalFiberComparison x m₁)) ≫
      SSet.HomotopyCategory.homMk e ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (straightenedFiberObj_ambientUniversalFiberComparison x m₂).symm) := by
  have hEdge : (straightenedFiberEdge x (e.map (ambientUniversalFiberComparison x))).edge = e.edge := by
    dsimp only [straightenedFiberEdge]
    have hY : SSet.yonedaEquiv.symm (e.map (ambientUniversalFiberComparison x)).edge =
        SSet.yonedaEquiv.symm e.edge ≫ ambientUniversalFiberComparison x :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
    have hAssoc : SSet.yonedaEquiv.symm (e.map (ambientUniversalFiberComparison x)).edge ≫
        pullback.fst ambientUniversalProjection.{u}.hom x =
        SSet.yonedaEquiv.symm e.edge ≫ ambientUniversalFiberComparison x ≫
          pullback.fst ambientUniversalProjection.{u}.hom x := by
      rw [hY, Category.assoc]
    have hTrans : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
        (hf : f₁ = f₂)
        (h1 : (SSet.yonedaEquiv (f₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
          coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x))
        (h2 : (SSet.yonedaEquiv (f₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
          coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)),
        straightenedEdge f₁ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h1) =
          straightenedEdge f₂ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h2) := by
      rintro _ _ rfl _ _; rfl
    have h2 : (SSet.yonedaEquiv ((SSet.yonedaEquiv.symm e.edge ≫ ambientUniversalFiberComparison x ≫
        pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) := by
      have hσ : (SSet.yonedaEquiv.symm e.edge ≫ ambientUniversalFiberComparison x ≫
          pullback.fst ambientUniversalProjection.{u}.hom x) ≫
          ambientUniversalProjection.{u}.hom =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ x := by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
        congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hσ]; exact yonedaEquiv_const_vertex_obj x 0
    have hSE : straightenedEdge (SSet.yonedaEquiv.symm
          (e.map (ambientUniversalFiberComparison x)).edge ≫
        pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
          (fiberEdge_base_eq x (SSet.yonedaEquiv.symm (e.map (ambientUniversalFiberComparison x)).edge))) =
        SSet.yonedaEquiv.symm e.edge :=
      (hTrans hAssoc (fiberEdge_base_eq x _) h2).trans
        (straightenedEdge_ambientUniversalFiberComparison x (SSet.yonedaEquiv.symm e.edge))
    exact (congrArg SSet.yonedaEquiv hSE).trans (Equiv.apply_symm_apply _ e.edge)
  have hGen : ∀ {C : SSet.{u + 1}} [C.Quasicategory] {a₁ a₂ b₁ b₂ : C _⦋0⦌}
      (ha : a₁ = b₁) (hb : a₂ = b₂) (e₁ : C.Edge a₁ a₂) (e₂ : C.Edge b₁ b₂),
      e₁.edge = e₂.edge →
      SSet.HomotopyCategory.homMk e₁ =
        eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫ SSet.HomotopyCategory.homMk e₂ ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) := by
    rintro C _ _ _ _ _ rfl rfl e₁ e₂ he
    have : e₁ = e₂ := by cases e₁; cases e₂; cases he; rfl
    subst this; simp
  exact hGen (straightenedFiberObj_ambientUniversalFiberComparison x m₁)
    (straightenedFiberObj_ambientUniversalFiberComparison x m₂) _ e hEdge

/-- Identity preservation for `straightenedFiberFunctor`. -/
theorem straightenedFiber_id
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (v : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌) :
    SSet.HomotopyCategory.homMk (straightenedFiberEdge x
      (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v))) =
      𝟙 (SSet.HomotopyCategory.mk (straightenedFiberObj x v)) := by
  let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
  have hEdge : (straightenedFiberEdge x (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v))).edge =
      (SSet.Edge.id (straightenedFiberObj x v)).edge := by
    dsimp only [straightenedFiberEdge, straightenedFiberObj]
    have hIdE : SSet.yonedaEquiv.symm (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v)).edge =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm v := by
      have hσ0 : stdSimplex.σ (0 : Fin 1) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hσ0, stdSimplex.σ_comp_yonedaEquiv_symm]; rfl
    have hAssoc : SSet.yonedaEquiv.symm (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v)).edge ≫
        pullback.fst ambientUniversalProjection.{u}.hom x =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
          (SSet.yonedaEquiv.symm v ≫ pullback.fst ambientUniversalProjection.{u}.hom x) := by
      rw [hIdE, Category.assoc]
    have hTrans : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
        (hf : f₁ = f₂)
        (h1 : (SSet.yonedaEquiv (f₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b)
        (h2 : (SSet.yonedaEquiv (f₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b),
        straightenedEdge f₁ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h1) =
          straightenedEdge f₂ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h2) := by
      rintro _ _ rfl _ _; rfl
    have hConst := straightenedEdge_const_vertex
      (SSet.yonedaEquiv.symm v ≫ pullback.fst ambientUniversalProjection.{u}.hom x)
    have h2 : (SSet.yonedaEquiv ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
        (SSet.yonedaEquiv.symm v ≫ pullback.fst ambientUniversalProjection.{u}.hom x)) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b := by
      have hu : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [Category.assoc, hu]
      exact (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) _ 0).trans
        (fiberVertex_base_eq x v)
    have hMid : (SSet.yonedaEquiv ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
        (SSet.yonedaEquiv.symm v ≫ pullback.fst ambientUniversalProjection.{u}.hom x)) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
        (SSet.yonedaEquiv ((SSet.yonedaEquiv.symm v ≫
          pullback.fst ambientUniversalProjection.{u}.hom x) ≫
          ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ := by
      have hu : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [Category.assoc, hu]
      exact yonedaEquiv_precomp_obj (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) _ 0
    have hComb : straightenedEdge (SSet.yonedaEquiv.symm
          (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v)).edge ≫
        pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberEdge_base_eq x _)) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
          straightenedVertex (SSet.yonedaEquiv.symm v ≫
            pullback.fst ambientUniversalProjection.{u}.hom x) ≫
          eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x v)) := by
      refine (hTrans hAssoc (fiberEdge_base_eq x _) h2).trans ?_
      have hSplit : eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) h2) =
          eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hMid) ≫
          eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x v)) :=
        (eqToHom_trans (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hMid)
          (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x v))).symm
      rw [hSplit, ← Category.assoc, hConst, Category.assoc]
    have hσ0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) = stdSimplex.σ (0 : Fin 1) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hσ0] at hComb
    refine (congrArg SSet.yonedaEquiv hComb).trans ?_
    have hRHS : SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫
        (straightenedVertex (SSet.yonedaEquiv.symm v ≫
          pullback.fst ambientUniversalProjection.{u}.hom x) ≫
          eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (fiberVertex_base_eq x v)))) =
        (SSet.Edge.id (straightenedFiberObj x v)).edge := by
      dsimp only [straightenedFiberObj]
      rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (straightenedVertex _ ≫ _),
        stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    exact hRHS
  have hEq : straightenedFiberEdge x (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v)) =
      SSet.Edge.id (straightenedFiberObj x v) := by
    cases h1 : straightenedFiberEdge x (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v))
    cases h2 : SSet.Edge.id (straightenedFiberObj x v)
    rw [h1, h2] at hEdge; cases hEdge; rfl
  rw [hEq, SSet.HomotopyCategory.homMk_id]

/-- Composition preservation for `straightenedFiberFunctor`. -/
theorem straightenedFiber_comp
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    {v₀ v₁ v₂ : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌}
    {e₀₁ : (pullback ambientUniversalProjection.{u}.hom x).Edge v₀ v₁}
    {e₁₂ : (pullback ambientUniversalProjection.{u}.hom x).Edge v₁ v₂}
    {e₀₂ : (pullback ambientUniversalProjection.{u}.hom x).Edge v₀ v₂}
    (hFull : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    SSet.HomotopyCategory.homMk (straightenedFiberEdge x e₀₁) ≫
      SSet.HomotopyCategory.homMk (straightenedFiberEdge x e₁₂) =
    SSet.HomotopyCategory.homMk (straightenedFiberEdge x e₀₂) := by
  let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
  let C := (ambientMarkedValue b).obj
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left :=
    SSet.yonedaEquiv.symm hFull.simplex ≫ pullback.fst ambientUniversalProjection.{u}.hom x
  have hσ : τ ≫ ambientUniversalProjection.{u}.hom =
      stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u + 1}) ≫ x := by
    dsimp only [τ]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨a, c₁, c₂, d, E₀₂, Eα, E₀₁, E₁₂, hE₀₂, hEα, hE₀₁, hE₁₂, hSq⟩ :=
    ambientUniversal_twoSimplex_square τ
  let b₀ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩
  let b₁ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨1⟩⟩
  let b₂ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨2⟩⟩
  have hb₀ : b₀ = b := by dsimp only [b₀]; rw [hσ]; exact yonedaEquiv_const_vertex_obj x 0
  have hb₁ : b₁ = b := by dsimp only [b₁]; rw [hσ]; exact yonedaEquiv_const_vertex_obj x 1
  have hb₂ : b₂ = b := by dsimp only [b₂]; rw [hσ]; exact yonedaEquiv_const_vertex_obj x 2
  have hCast : ∀ (b' : ambientOppositeQuasicategories.{u}) (hb' : b' = b)
      {a' c₁' c₂' d' : (ambientMarkedValue b').obj _⦋0⦌}
      (E₀₂' : (ambientMarkedValue b').obj.Edge a' c₂')
      (Eα' : (ambientMarkedValue b').obj.Edge c₂' d')
      (E₀₁' : (ambientMarkedValue b').obj.Edge a' c₁')
      (E₁₂' : (ambientMarkedValue b').obj.Edge c₁' d'),
      SSet.HomotopyCategory.homMk E₀₂' ≫ SSet.HomotopyCategory.homMk Eα' =
        SSet.HomotopyCategory.homMk E₀₁' ≫ SSet.HomotopyCategory.homMk E₁₂' →
      (E₀₂'.map (eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb'))).edge =
        (straightenedFiberEdge x e₀₂).edge →
      (E₀₁'.map (eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb'))).edge =
        (straightenedFiberEdge x e₀₁).edge →
      (E₁₂'.map (eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb'))).edge =
        (straightenedFiberEdge x e₁₂).edge →
      (∃ w, (Eα'.map (eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb'))).edge =
        (SSet.Edge.id w).edge) →
      SSet.HomotopyCategory.homMk (straightenedFiberEdge x e₀₁) ≫
        SSet.HomotopyCategory.homMk (straightenedFiberEdge x e₁₂) =
      SSet.HomotopyCategory.homMk (straightenedFiberEdge x e₀₂) := by
    rintro _ rfl a' c₁' c₂' d' E₀₂' Eα' E₀₁' E₁₂' hSq' h2 h01 h12 ⟨w, hw⟩
    have hw' : Eα'.edge = (SSet.Edge.id w).edge := by simpa using hw
    have hSrcW : c₂' = w := Eα'.src_eq.symm.trans ((congrArg (C.map (SimplexCategory.δ 1).op) hw').trans
      (SSet.Edge.id w).src_eq)
    have hTgtW : d' = w := Eα'.tgt_eq.symm.trans ((congrArg (C.map (SimplexCategory.δ 0).op) hw').trans
      (SSet.Edge.id w).tgt_eq)
    subst hSrcW; subst hTgtW
    have hIdα : Eα' = SSet.Edge.id d' := by cases Eα'; cases hw'; rfl
    have hSq'' := hSq'
    subst hIdα
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hSq''
    have hEqEdge : ∀ {p q p' q' : C _⦋0⦌} (f : C.Edge p q) (g : C.Edge p' q'),
        f.edge = g.edge → p = p' ∧ q = q' := fun f g hfg ↦
      ⟨f.src_eq.symm.trans ((congrArg (C.map (SimplexCategory.δ 1).op) hfg).trans g.src_eq),
       f.tgt_eq.symm.trans ((congrArg (C.map (SimplexCategory.δ 0).op) hfg).trans g.tgt_eq)⟩
    have h2' : E₀₂'.edge = (straightenedFiberEdge x e₀₂).edge := by simpa using h2
    have h01' : E₀₁'.edge = (straightenedFiberEdge x e₀₁).edge := by simpa using h01
    have h12' : E₁₂'.edge = (straightenedFiberEdge x e₁₂).edge := by simpa using h12
    obtain ⟨ha0, hc20⟩ := hEqEdge E₀₂' _ h2'
    obtain ⟨_, hc10⟩ := hEqEdge E₀₁' _ h01'
    subst ha0; subst hc10; subst hc20
    have heq02 : E₀₂' = straightenedFiberEdge x e₀₂ := by cases E₀₂'; cases h2'; rfl
    have heq01 : E₀₁' = straightenedFiberEdge x e₀₁ := by cases E₀₁'; cases h01'; rfl
    have heq12 : E₁₂' = straightenedFiberEdge x e₁₂ := by cases E₁₂'; cases h12'; rfl
    rw [← heq01, ← heq12, ← heq02]
    exact hSq''.symm
  have hTransEdge : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
      (hf : f₁ = f₂)
      (h1 : (SSet.yonedaEquiv (f₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b)
      (h2 : (SSet.yonedaEquiv (f₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b),
      straightenedEdge f₁ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) h1) =
        straightenedEdge f₂ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) h2) := by
    rintro _ _ rfl _ _; rfl
  refine hCast b₀ hb₀ E₀₂ Eα E₀₁ E₁₂ hSq ?_ ?_ ?_ ?_
  · have hd1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm e₀₂.edge ≫
          pullback.fst ambientUniversalProjection.{u}.hom x := by
      dsimp only [τ]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (· ≫ _) (congrArg SSet.yonedaEquiv.symm hFull.d₁)
    rw [SSet.Edge.map_edge, hE₀₂, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans]
    dsimp only [straightenedFiberEdge]
    exact congrArg SSet.yonedaEquiv (hTransEdge hd1 (by rw [hd1]; exact fiberEdge_base_eq x _)
      (fiberEdge_base_eq x _))
  · have hd2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm e₀₁.edge ≫
          pullback.fst ambientUniversalProjection.{u}.hom x := by
      dsimp only [τ]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (· ≫ _) (congrArg SSet.yonedaEquiv.symm hFull.d₂)
    rw [SSet.Edge.map_edge, hE₀₁, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans]
    dsimp only [straightenedFiberEdge]
    exact congrArg SSet.yonedaEquiv (hTransEdge hd2 (by rw [hd2]; exact fiberEdge_base_eq x _)
      (fiberEdge_base_eq x _))
  · have hd0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm e₁₂.edge ≫
          pullback.fst ambientUniversalProjection.{u}.hom x := by
      dsimp only [τ]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (· ≫ _) (congrArg SSet.yonedaEquiv.symm hFull.d₀)
    rw [SSet.Edge.map_edge, hE₁₂, ← SSet.yonedaEquiv_comp, Category.assoc]
    have hF01 : (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv b₁.unop b₀.unop
        (SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
          (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩))) ≫
        eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb₀) =
        eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb₁) := by
      have hg01 : thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 3)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
          (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
          eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
            (p ⟶[SSet.{u + 1}] q)) hb₀ hb₁) = ptToUnit.{u} ≫ eId SSet.{u + 1} b := by
        have hTransG : ∀ (s₁ s₂ : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
            (hs : s₁ = s₂)
            (h0 : (SSet.yonedaEquiv s₁).obj ⟨⟨0⟩⟩ = b)
            (h1 : (SSet.yonedaEquiv s₁).obj ⟨⟨1⟩⟩ = b),
            (SSet.yonedaEquiv s₁).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
              eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
                (p ⟶[SSet.{u + 1}] q)) h0 h1) =
            (SSet.yonedaEquiv s₂).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
              eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
                (p ⟶[SSet.{u + 1}] q)) (hs ▸ h0) (hs ▸ h1)) := by
          rintro s _ rfl _ _; rfl
        refine (congrArg (_ ≫ ·) (hTransG _ _ hσ hb₀ hb₁)).trans ?_
        exact yonedaEquiv_const_map_endpoint x 0 1 (by decide)
      have hSub : ∀ (c₀ c₁ : ambientOppositeQuasicategories.{u}) (hc₀ : c₀ = b) (hc₁ : c₁ = b)
          (g : (Δ[0] : SSet.{u + 1}) ⟶ (c₀ ⟶[SSet.{u + 1}] c₁)),
          g ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
            (p ⟶[SSet.{u + 1}] q)) hc₀ hc₁) = ptToUnit.{u} ≫ eId SSet.{u + 1} b →
          (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv c₁.unop c₀.unop
            (SSet.yonedaEquiv g)) ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hc₀) =
          eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hc₁) := by
        rintro _ _ rfl rfl g hg
        rw [eqToHom_refl, Category.comp_id] at hg ⊢
        rw [hg]
        exact (congrArg (SSet.uliftFunctor.{u + 1, u}).map (homVertexEquiv_ptToUnit_eId b)).trans
          (SSet.uliftFunctor.{u + 1, u}.map_id b.unop.1)
      exact hSub b₀ b₁ hb₀ hb₁ _ (by rw [Category.assoc]; exact hg01)
    dsimp only [straightenedFiberEdge]
    refine congrArg SSet.yonedaEquiv ?_
    refine (congrArg (_ ≫ ·) hF01).trans ?_
    rw [Category.assoc, eqToHom_trans]
    exact hTransEdge hd0 (by rw [hd0]; exact fiberEdge_base_eq x _) (fiberEdge_base_eq x _)
  · let x₂ : (Δ[0] : SSet.{u + 1}) ⟶ (ambientMarkedValue b₂).obj :=
      straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj)
          (by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
              (τ ≫ ambientUniversalProjection.{u}.hom) 0))
    refine ⟨SSet.yonedaEquiv (x₂ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb₂)), ?_⟩
    rw [SSet.Edge.map_edge, hEα, ← SSet.yonedaEquiv_comp]
    have hTri : triangleHomotopy (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom)) rfl rfl ≫
        eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
          (p ⟶[SSet.{u + 1}] q)) hb₀ hb₂) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ ptToUnit.{u} ≫ eId SSet.{u + 1} b := by
      let u : ⦋2⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0
      have hu : stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u + 1}) = stdSimplex.map u :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hG : SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u}.hom) =
          cosimplicialThickening.{u + 1}.map u ≫ SSet.yonedaEquiv x := by
        rw [hσ, hu]; exact yonedaEquiv_precomp u x
      have hEdgeId : thickeningTriangleEdge
          (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          (cosimplicialThickening.{u + 1}.map u).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
            ptToUnit.{u} ≫ eId SSet.{u + 1} (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋0⦌) := by
        have hNat := thickeningTriangleEdge_naturality
          (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) u.toOrderHom.uliftMap
          (show (⟨0⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨1⟩ by decide)
          (show (⟨1⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨2⟩ by decide)
        refine hNat.trans ?_
        refine (thickeningTriangleEdge_degenerate _ _ (Or.inl rfl)).trans ?_
        have hEqP : thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 1} (Fin 1)) ⟨0⟩ (le_refl _) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋0⦌) ⟶ ⟨⟨0⟩⟩) =
            ptToUnit.{u} ≫ eId SSet.{u + 1} (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋0⦌) := by
          apply SSet.yonedaEquiv.injective
          apply ComposableArrows.ext₀
          apply SimplicialThickening.Path.ext
          ext ⟨t⟩
          fin_cases t
          simp only [thickeningVertexOfPath, thickeningEndpointPath, eId,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact ⟨fun _ ↦ Set.mem_singleton _, fun _ ↦ Or.inl rfl⟩
        exact (congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) hEqP).trans
          (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      have hSub : ∀ (F₁ F₂ : cosimplicialThickening.{u + 1}.obj ⦋2⦌ ⟶
            ambientOppositeQuasicategories.{u}) (hF : F₁ = F₂)
          (h0 : F₁.obj ⟨⟨0⟩⟩ = b) (h2 : F₁.obj ⟨⟨2⟩⟩ = b),
          triangleHomotopy F₁ rfl rfl ≫ eqToHom (congrArg₂ (fun p q :
            ambientOppositeQuasicategories.{u} ↦ (p ⟶[SSet.{u + 1}] q)) h0 h2) =
          triangleHomotopy F₂ rfl rfl ≫ eqToHom (congrArg₂ (fun p q :
            ambientOppositeQuasicategories.{u} ↦ (p ⟶[SSet.{u + 1}] q)) (hF ▸ h0) (hF ▸ h2)) := by
        rintro F _ rfl _ _; rfl
      rw [hSub _ _ hG hb₀ hb₂]
      change (thickeningTriangleEdge _ _ ≫
          (cosimplicialThickening.{u + 1}.map u).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ ≫
          (SSet.yonedaEquiv x).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩) ≫ eqToHom _ = _
      rw [← Category.assoc, hEdgeId, Category.assoc, Category.assoc, Category.assoc]
      have hIdX : eId SSet.{u + 1} (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋0⦌) ≫
          (SSet.yonedaEquiv x).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ =
          eId SSet.{u + 1} ((SSet.yonedaEquiv x).obj ⟨⟨0⟩⟩) :=
        (SSet.yonedaEquiv x).map_id ⟨⟨0⟩⟩
      rw [← Category.assoc (eId _ _), hIdX]
      have hIdCast : ∀ {c₁ c₂ : ambientOppositeQuasicategories.{u}} (hc : c₁ = c₂),
          eId SSet.{u + 1} c₁ ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
            (p ⟶[SSet.{u + 1}] q)) hc hc) = eId SSet.{u + 1} c₂ := by
        rintro _ _ rfl; exact Category.comp_id _
      rw [hIdCast (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm]
    have hActConst : ∀ (c₀ c₂ : ambientOppositeQuasicategories.{u}) (hc₀ : c₀ = b) (hc₂ : c₂ = b)
        (g : (Δ[1] : SSet.{u + 1}) ⟶ (c₀ ⟶[SSet.{u + 1}] c₂)),
        g ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u} ↦
          (p ⟶[SSet.{u + 1}] q)) hc₀ hc₂) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ ptToUnit.{u} ≫ eId SSet.{u + 1} b →
        ∀ (w : (Δ[0] : SSet.{u + 1}) ⟶ (ambientMarkedValue c₂).obj),
        (lift g (stdSimplex.isTerminalObj₀.from Δ[1] ≫ w ≫
            eqToHom (ambientMarkedEvaluation_value_eq c₂).symm) ≫
          ambientMarkedEvaluation.{u}.diagram.presheaf.action c₀ c₂ ≫
          eqToHom (ambientMarkedEvaluation_value_eq c₀)) ≫
          eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hc₀) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
          w ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hc₂) := by
      rintro _ _ rfl rfl g hg w
      simp only [eqToHom_refl, Category.comp_id] at hg ⊢
      rw [hg]
      have hAct := ambientMarkedEvaluation_action_vertex (x := b) (y := b)
        (ptToUnit.{u} ≫ eId SSet.{u + 1} b)
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ w)
      have hAct' : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
            ptToUnit.{u} ≫ eId SSet.{u + 1} b)
          (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ w ≫
            eqToHom (ambientMarkedEvaluation_value_eq b).symm) ≫
        ambientMarkedEvaluation.{u}.diagram.presheaf.action b b ≫
        eqToHom (ambientMarkedEvaluation_value_eq b) =
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ w) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv b.unop b.unop
            (SSet.yonedaEquiv (ptToUnit.{u} ≫ eId SSet.{u + 1} b))) := by
        simpa only [Category.assoc] using hAct
      refine hAct'.trans ?_
      rw [Category.assoc]
      exact congrArg (_ ≫ ·)
        ((congrArg (w ≫ ·) ((congrArg (SSet.uliftFunctor.{u + 1, u}).map
          (homVertexEquiv_ptToUnit_eId b)).trans (SSet.uliftFunctor.{u + 1, u}.map_id b.unop.1))).trans
          (Category.comp_id w))
    rw [hActConst b₀ b₂ hb₀ hb₂ _ hTri x₂]
    have hσ0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) = stdSimplex.σ (0 : Fin 1) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    let z : C _⦋0⦌ := SSet.yonedaEquiv (x₂ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb₂))
    have hz : x₂ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hb₂) =
        SSet.yonedaEquiv.symm z := (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    rw [hσ0, hz, stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

/-- The straightened fiber functor on homotopy categories
`F_x.HomotopyCategory ⥤ (ambientMarkedValue b).obj.HomotopyCategory`. -/
@[expose] def straightenedFiberFunctor
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (pullback ambientUniversalProjection.{u}.hom x).HomotopyCategory ⥤
      (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv x))).obj.HomotopyCategory :=
  Truncated.HomotopyCategory.lift
    (fun v ↦ SSet.HomotopyCategory.mk (straightenedFiberObj x v))
    (fun e ↦ SSet.HomotopyCategory.homMk (straightenedFiberEdge x (SSet.Edge.ofTruncated e)))
    (straightenedFiber_id x)
    (fun h ↦ straightenedFiber_comp x (SSet.Edge.CompStruct.ofTruncated h))

@[simp]
theorem straightenedFiberFunctor_obj
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (v : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌) :
    (straightenedFiberFunctor x).obj (SSet.HomotopyCategory.mk v) =
      SSet.HomotopyCategory.mk (straightenedFiberObj x v) :=
  rfl

@[simp]
theorem straightenedFiberFunctor_map_homMk
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    {v w : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌}
    (e : (pullback ambientUniversalProjection.{u}.hom x).Edge v w) :
    (straightenedFiberFunctor x).map (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk (straightenedFiberEdge x e) :=
  Category.id_comp _

/-- **Left-inverse identity on homotopy categories:**
`SSet.mapHomotopyCategory (ambientUniversalFiberComparison x) ⋙ straightenedFiberFunctor x = 𝟭 _`. -/
theorem mapHomotopyCategory_fiberComparison_comp_straightenedFiberFunctor
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    SSet.mapHomotopyCategory (ambientUniversalFiberComparison x) ⋙ straightenedFiberFunctor x =
      𝟭 (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv x))).obj.HomotopyCategory := by
  refine SSet.Truncated.HomotopyCategory.functor_ext
    (fun m ↦ congrArg SSet.HomotopyCategory.mk
      (straightenedFiberObj_ambientUniversalFiberComparison x m)) ?_
  intro m₁ m₂ e
  change (straightenedFiberFunctor x).map
      (SSet.HomotopyCategory.homMk ((SSet.Edge.ofTruncated e).map
        (ambientUniversalFiberComparison x))) = _
  rw [straightenedFiberFunctor_map_homMk]
  exact homMk_straightenedFiberEdge_ambientUniversalFiberComparison x (SSet.Edge.ofTruncated e)

/-- `straightenedFiberFunctor x` is an equivalence of homotopy categories. -/
theorem isEquivalence_straightenedFiberFunctor
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (straightenedFiberFunctor x).IsEquivalence := by
  have : (SSet.mapHomotopyCategory (ambientUniversalFiberComparison x)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_ambientUniversalFiberComparison x)
  have : (SSet.mapHomotopyCategory (ambientUniversalFiberComparison x) ⋙
      straightenedFiberFunctor x).IsEquivalence := by
    rw [mapHomotopyCategory_fiberComparison_comp_straightenedFiberFunctor x]
    infer_instance
  exact Functor.isEquivalence_of_comp_left
    (SSet.mapHomotopyCategory (ambientUniversalFiberComparison x)) (straightenedFiberFunctor x)

/-- Generic finality invariance for any functor `G : D.HomotopyCategory ⥤ C.HomotopyCategory`
that is a left inverse to `SSet.mapHomotopyCategory f` for a categorical equivalence `f : C ⟶ D`. -/
private theorem isFinal_iff_of_leftInverse_homotopyFunctor
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : categoricalEquivalences f)
    {G : D.HomotopyCategory ⥤ C.HomotopyCategory}
    (hFG : SSet.mapHomotopyCategory f ⋙ G = 𝟭 C.HomotopyCategory)
    (v : D _⦋0⦌) (w : C _⦋0⦌) (hw : G.obj (SSet.HomotopyCategory.mk v) = SSet.HomotopyCategory.mk w) :
    LeanFormalizations.Quasicategories.IsFinal C w ↔
      LeanFormalizations.Quasicategories.IsFinal D v := by
  have : (SSet.mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  let m0 := (SSet.mapHomotopyCategory f).objPreimage (SSet.HomotopyCategory.mk v)
  have hIso0 : (SSet.mapHomotopyCategory f).obj m0 ≅ SSet.HomotopyCategory.mk v :=
    (SSet.mapHomotopyCategory f).objObjPreimageIso _
  obtain ⟨m, hm⟩ : ∃ m : C _⦋0⦌, m0 = SSet.HomotopyCategory.mk m := by
    cases m0 with | mk m => exact ⟨m, rfl⟩
  have hIso : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) m) ≅ SSet.HomotopyCategory.mk v :=
    eqToIso (by rw [hm]; rfl) ≪≫ hIso0
  have hIso' : SSet.HomotopyCategory.mk m ≅ SSet.HomotopyCategory.mk w :=
    eqToIso (Functor.congr_obj hFG.symm (SSet.HomotopyCategory.mk m)) ≪≫
      G.mapIso hIso ≪≫ eqToIso hw
  have h1 : LeanFormalizations.Quasicategories.IsFinal C w ↔
      LeanFormalizations.Quasicategories.IsFinal C m := by
    rw [← SimplicialMap.isHFinal_iff_isFinal, ← SimplicialMap.isHFinal_iff_isFinal]
    exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso hIso').symm
  have h2 : LeanFormalizations.Quasicategories.IsFinal C m ↔
      LeanFormalizations.Quasicategories.IsFinal D (f.app (op ⦋0⦌) m) :=
    ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hf m
  have h3 : LeanFormalizations.Quasicategories.IsFinal D (f.app (op ⦋0⦌) m) ↔
      LeanFormalizations.Quasicategories.IsFinal D v := by
    rw [← SimplicialMap.isHFinal_iff_isFinal, ← SimplicialMap.isHFinal_iff_isFinal]
    exact SimplicialMap.isHFinal_iff_of_homotopyCategoryIso hIso
  exact h1.trans (h2.trans h3)

/-- **Finality invariance of `straightenedFiberObj x`**: a vertex `v` of the strict fiber
`pullback ambientUniversalProjection.{u}.hom x` is final if and only if its straightened vertex
`straightenedFiberObj x v` is final in `(ambientMarkedValue b).obj`. -/
theorem isFinal_straightenedFiberObj_iff
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (v : (pullback ambientUniversalProjection.{u}.hom x) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal
        (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
          (SSet.yonedaEquiv x))).obj
        (straightenedFiberObj x v) ↔
      LeanFormalizations.Quasicategories.IsFinal
        (pullback ambientUniversalProjection.{u}.hom x) v :=
  isFinal_iff_of_leftInverse_homotopyFunctor
    (categoricalEquivalences_ambientUniversalFiberComparison x)
    (mapHomotopyCategory_fiberComparison_comp_straightenedFiberFunctor x)
    v (straightenedFiberObj x v) (straightenedFiberFunctor_obj x v)

end

end HigherToposTheory.EtaleRepresentableUniversal
