module

import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter5.CompactNonFiniteSpace
import HigherToposTheory.Chapter5.FiniteFundamentalGroup
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.WallFinitenessConverse
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Moving witnesses for the unconditional Wall finiteness converse (HTT Remark 5.4.1.6)

Exercises `HigherToposTheory.Chapter5.WallFinitenessConverse` across three genuinely moving,
non-simply-connected compact Kan regimes:

1. **Connected infinite non-simply-connected compact Kan circle (`circleKan_wallConverse_witness`):**
   `circleKan.{0}` is infinite (`¬ circleKan.{0}.obj.Finite`), compact, connected, and has
   nontrivial `π₁ ≃ ℤ`, with vanishing universal-cover Wall obstruction. Applying the
   unconditional `connectedWallConverse`, `connectedWallConverse_classifyingMap_iff`, and
   `connectedWallConverse_finiteCW_iff` directly yields a finite simplicial model and finite CW
   homotopy type on the original Kan target.
2. **Disconnected infinite non-simply-connected compact Kan double circle
   (`doubleCircleKan_componentWallConverse_witness`):**
   `doubleCircleKan` is the singular Kan complex of two disjoint circles (`|π₀| = 2`, infinite,
   compact, disconnected, each component having vanishing universal-cover Wall obstruction).
   Applying `wallFinitenessConverse_of_components` and
   `exists_finiteCW_homotopyEquiv_iff_component_wallObstruction_eq_zero` recovers a finite
   simplicial model and finite CW homotopy type directly from component-wise vanishing.
3. **Sharpness / nonzero-obstruction witness (`wallCounterexample_wallObstruction_nonzero_witness`):**
   combining `exists_finite_weakEquivalence_iff_component_classifyingMap_wallObstruction_eq_zero`
   with `not_exists_finite_weakEquivalence_wallCounterexample` certifies that the canonical
   universal-cover Wall obstruction of `wallCounterexample` is strictly nonzero.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.ConnectedWallConverseAssembly
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

namespace HigherToposTheory.Examples.WallCapstoneAssembly

noncomputable section

private abbrev Deck := Multiplicative ℤ

private theorem circleLoop_finite : simplicialLoopCircle.{0}.Finite := by
  let p : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} :=
    coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))
  let : Epi p := epi_of_isColimit_cofork (colimit.isColimit _)
  exact SSet.finite_of_epi p

private theorem circleLoop_pathConnected : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := by
  let d₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let d₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let f : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} := coequalizer.π d₀ d₁
  have hf : Epi (toTop.map f) :=
    epi_of_isColimit_cofork (isColimitOfHasCoequalizerOfPreservesColimit toTop d₀ d₁)
  let : PathConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.pathConnectedSpace
  exact ((TopCat.epi_iff_surjective _).1 hf).pathConnectedSpace (toTop.map f).hom.continuous

private theorem circleKan_pathConnected : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := by
  let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) := circleLoop_pathConnected
  obtain ⟨g, hg⟩ := exists_geometricWeakEquivalence_circleKan.{0}
  change IsWeakHomotopyEquivalence (toTop.map g).hom at hg
  let e := Equiv.ofBijective _ hg.1
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨Nonempty.map e inferInstance, e.symm.injective.subsingleton⟩

private theorem circleKan_isConnected : circleKan.{0}.obj.IsConnected :=
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  isConnected_of_pathConnectedSpace_realization circleKan.{0}.obj

private theorem circleKan_not_finite : ¬ circleKan.{0}.obj.Finite := by
  intro h
  let := circleKan.{0}.property
  exact (isEmpty_retract_circleKan_of_finite_kanComplex circleKan.{0}.obj).false (Retract.refl _)

private def circleWeakEquiv : simplicialLoopCircle.{0} ⟶ circleKan.{0}.obj :=
  (exists_geometricWeakEquivalence_circleKan.{0}).choose

private theorem circleWeakEquiv_spec : simplicialGeometricWeakEquivalences circleWeakEquiv :=
  (exists_geometricWeakEquivalence_circleKan.{0}).choose_spec

private def circleLoopVertex : simplicialLoopCircle.{0} _⦋0⦌ :=
  (coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

private def circleKanVertex : circleKan.{0}.obj _⦋0⦌ :=
  circleWeakEquiv.app (op ⦋0⦌) circleLoopVertex

private def circleKanPiOneIso (x : toTop.obj circleKan.{0}.obj) :
    FundamentalGroup (toTop.obj circleKan.{0}.obj) x ≃* Deck := by
  have hg : IsWeakHomotopyEquivalence (toTop.map circleWeakEquiv).hom := circleWeakEquiv_spec
  let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv (0 : AddCircle (1 : ℝ))
  have hCircle := isWeakHomotopyEquivalence_of_isIso realizedCircleIso.hom
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circleKan_pathConnected
  exact
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (toTop.map circleWeakEquiv a) x).symm.trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
        ((hg.groupIso a 0).symm.trans
          ((hCircle.groupIso a 0).trans
            (HomotopyGroup.pi1MulEquivFundamentalGroup.trans
              (AddCircle.windingNumberIso (realizedCircleIso.hom a))))))

private def circleKanEndIso :
    End (SSet.FundamentalGroupoid.mk circleKanVertex) ≃* Deck :=
  (realizedFundamentalGroupMulEquiv circleKan.{0}.obj circleKanVertex).trans
    (circleKanPiOneIso (realizedVertex circleKanVertex))

private abbrev circleClassifier : circleKan.{0}.obj ⟶ BG Deck :=
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  originalClassifyingMapOfEndIso circleKan.{0}.obj circleKanVertex circleKanEndIso

/-- **Witness 1 (connected infinite non-simply-connected compact Kan circle)**:
`circleKan.{0}` is infinite, compact, connected with nontrivial `π₁ ≃ ℤ`, and has vanishing
normalized universal-cover Wall obstruction. Applying the unconditional `connectedWallConverse`,
`connectedWallConverse_classifyingMap_iff`, and `connectedWallConverse_finiteCW_iff` directly
produces a finite simplicial model and finite CW homotopy type. -/
theorem circleKan_wallConverse_witness :
    ¬ circleKan.{0}.obj.Finite ∧
    Nontrivial (FundamentalGroup (toTop.obj circleKan.{0}.obj) (realizedVertex circleKanVertex)) ∧
    normalizedCoverWallObstruction circleKan.{0} isCompactObject_circleKan circleClassifier = 0 ∧
    (∃ K : SSet.{0}, K.Finite ∧ ∃ g : K ⟶ circleKan.{0}.obj,
      simplicialGeometricWeakEquivalences g) ∧
    (∃ T : TopCat.{0}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T (toTop.obj circleKan.{0}.obj))) := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  let : circleKan.{0}.obj.IsConnected := circleKan_isConnected
  let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
  have hNontriv : Nontrivial
      (FundamentalGroup (toTop.obj circleKan.{0}.obj) (realizedVertex circleKanVertex)) :=
    (circleKanPiOneIso (realizedVertex circleKanVertex)).symm.injective.nontrivial
  have hWall : normalizedCoverWallObstruction circleKan.{0} isCompactObject_circleKan
      circleClassifier = 0 :=
    normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence
      circleKan.{0} isCompactObject_circleKan circleClassifier circleWeakEquiv circleWeakEquiv_spec
  have hModel := connectedWallConverse circleKan.{0} isCompactObject_circleKan circleClassifier hWall
  have hCW := (connectedWallConverse_finiteCW_iff circleKan.{0} isCompactObject_circleKan
    circleClassifier).2 hWall
  exact ⟨circleKan_not_finite, hNontriv, hWall, hModel, hCW⟩

/-! ### Witness 2: Disconnected infinite compact Kan double circle -/

private abbrev doubleCircleSource : SSet.{0} :=
  ∐ fun _ : Bool ↦ simplicialLoopCircle.{0}

private theorem doubleCircleSource_finite : doubleCircleSource.Finite := by
  let : simplicialLoopCircle.{0}.Finite := circleLoop_finite
  infer_instance

/-- The singular Kan complex of two disjoint circles: infinite, compact, disconnected
(`|π₀| = 2`), with each component non-simply-connected (`π₁ ≃ ℤ`). -/
private def doubleCircleKan : KanCat.{0} :=
  ⟨TopCat.toSSet.obj (toTop.obj doubleCircleSource), singularSet_kanComplex _⟩

private theorem isCompactObject_doubleCircleKan :
    IsCompactObject.{1, 0} (spaces.ofKan doubleCircleKan) := by
  let : doubleCircleSource.Finite := doubleCircleSource_finite
  let η : doubleCircleSource ⟶ doubleCircleKan.obj := sSetTopAdj.unit.app doubleCircleSource
  have hη : simplicialGeometricWeakEquivalences η :=
    simplicialGeometricWeakEquivalences_unit doubleCircleSource
  have : IsIso (toKanHomotopyCategory.map η) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map η).1 hη
  let e := asIso (toKanHomotopyCategory.map η)
  exact isCompactObject_spaces_of_retract_finite doubleCircleKan doubleCircleSource
    ⟨e.inv, e.hom, e.inv_hom_id⟩

private theorem doubleCircleKan_not_finite : ¬ doubleCircleKan.obj.Finite := by
  intro hFin
  let : doubleCircleKan.obj.KanComplex := doubleCircleKan.property
  let L := toKanHomotopyCategory.{0}
  let η : doubleCircleSource ⟶ doubleCircleKan.obj := sSetTopAdj.unit.app doubleCircleSource
  have : IsIso (L.map η) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map η).1
      (simplicialGeometricWeakEquivalences_unit doubleCircleSource)
  have : IsIso (L.map circleWeakEquiv) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map circleWeakEquiv).1
      circleWeakEquiv_spec
  let ι : simplicialLoopCircle.{0} ⟶ doubleCircleSource :=
    Limits.Sigma.ι (fun _ : Bool ↦ simplicialLoopCircle.{0}) false
  let ρ : doubleCircleSource ⟶ simplicialLoopCircle.{0} :=
    Limits.Sigma.desc fun _ : Bool ↦ 𝟙 simplicialLoopCircle.{0}
  have hιρ : ι ≫ ρ = 𝟙 simplicialLoopCircle.{0} := Limits.Sigma.ι_comp_desc _ false
  let ret : Retract (L.obj circleKan.{0}.obj) (L.obj doubleCircleKan.obj) :=
    { i := inv (L.map circleWeakEquiv) ≫ L.map ι ≫ L.map η
      r := inv (L.map η) ≫ L.map ρ ≫ L.map circleWeakEquiv
      retract := by
        simp only [Category.assoc, IsIso.hom_inv_id_assoc]
        rw [← L.map_comp_assoc, hιρ, L.map_id, Category.id_comp, IsIso.inv_hom_id] }
  exact (isEmpty_retract_circleKan_of_finite_kanComplex doubleCircleKan.obj).false ret

private theorem doubleCircleKan_disconnected :
    ∃ c₁ c₂ : π₀ doubleCircleKan.obj, c₁ ≠ c₂ := by
  let η : doubleCircleSource ⟶ doubleCircleKan.obj := sSetTopAdj.unit.app doubleCircleSource
  have hη : simplicialGeometricWeakEquivalences η :=
    simplicialGeometricWeakEquivalences_unit doubleCircleSource
  have hbij : Function.Bijective (SSet.mapπ₀ η) :=
    (CategoryTheory.isIso_iff_bijective (SSet.π₀Functor.map η)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components η hη)
  let iF : simplicialLoopCircle.{0} ⟶ doubleCircleSource :=
    Limits.Sigma.ι (fun _ : Bool ↦ simplicialLoopCircle.{0}) false
  let iT : simplicialLoopCircle.{0} ⟶ doubleCircleSource :=
    Limits.Sigma.ι (fun _ : Bool ↦ simplicialLoopCircle.{0}) true
  let vF : doubleCircleSource _⦋0⦌ := iF.app (op ⦋0⦌) circleLoopVertex
  let vT : doubleCircleSource _⦋0⦌ := iT.app (op ⦋0⦌) circleLoopVertex
  let boolSSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
  let branch (b : Bool) : simplicialLoopCircle.{0} ⟶ boolSSet :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ b
      naturality := fun _ _ _ ↦ rfl }
  let proj : doubleCircleSource ⟶ boolSSet := Limits.Sigma.desc branch
  have hboolEq : ∀ {a b : boolSSet _⦋0⦌},
      Relation.EqvGen (SSet.π₀Rel (X := boolSSet)) a b → a = b := by
    intro a b h
    induction h with
    | rel x y hxy =>
      obtain ⟨e, hx, hy⟩ := hxy
      exact hx.symm.trans hy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hne : π₀.mk vF ≠ π₀.mk vT := by
    intro h
    have hp := congrArg (SSet.mapπ₀ proj) h
    have hF : proj.app (op ⦋0⦌) vF = false :=
      congrArg (fun φ : simplicialLoopCircle.{0} ⟶ boolSSet ↦ φ.app (op ⦋0⦌) circleLoopVertex)
        (Limits.Sigma.ι_comp_desc branch false)
    have hT : proj.app (op ⦋0⦌) vT = true :=
      congrArg (fun φ : simplicialLoopCircle.{0} ⟶ boolSSet ↦ φ.app (op ⦋0⦌) circleLoopVertex)
        (Limits.Sigma.ι_comp_desc branch true)
    have hmk : (π₀.mk (X := boolSSet) false) = π₀.mk (X := boolSSet) true := by
      rw [← hF, ← hT]
      exact hp
    exact Bool.false_ne_true (hboolEq ((SSet.π₀.mk_eq_mk_iff _ _).1 hmk))
  exact ⟨SSet.mapπ₀ η (π₀.mk vF), SSet.mapπ₀ η (π₀.mk vT), fun h ↦ hne (hbij.injective h)⟩

/-- **Witness 2 (disconnected infinite non-simply-connected compact Kan double circle)**:
`doubleCircleKan` is infinite, compact, and disconnected (`∃ c₁ c₂, c₁ ≠ c₂`). Every connected
component has vanishing universal-cover Wall obstruction, and applying
`wallFinitenessConverse_of_components` and
`exists_finiteCW_homotopyEquiv_iff_component_wallObstruction_eq_zero` produces a finite
simplicial model and finite CW homotopy type on the original disconnected Kan target. -/
theorem doubleCircleKan_componentWallConverse_witness :
    ¬ doubleCircleKan.obj.Finite ∧
    (∃ c₁ c₂ : π₀ doubleCircleKan.obj, c₁ ≠ c₂) ∧
    (∀ c : π₀ doubleCircleKan.obj,
      let : (kanComponent doubleCircleKan c).obj.IsConnected :=
        isConnected_kanComponent doubleCircleKan c
      ∃ (G : Type 0) (_ : Group G) (α : (kanComponent doubleCircleKan c).obj ⟶ BG G),
        (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
        normalizedCoverWallObstruction (kanComponent doubleCircleKan c)
          (isCompactObject_spaces_ofKan_component doubleCircleKan
            isCompactObject_doubleCircleKan c) α = 0) ∧
    (∃ K : SSet.{0}, K.Finite ∧ ∃ g : K ⟶ doubleCircleKan.obj,
      simplicialGeometricWeakEquivalences g) ∧
    (∃ T : TopCat.{0}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
      Nonempty (ContinuousMap.HomotopyEquiv T (toTop.obj doubleCircleKan.obj))) := by
  have hComp : ∀ c : π₀ doubleCircleKan.obj,
      let : (kanComponent doubleCircleKan c).obj.IsConnected :=
        isConnected_kanComponent doubleCircleKan c
      ∃ (G : Type 0) (_ : Group G) (α : (kanComponent doubleCircleKan c).obj ⟶ BG G),
        (SSet.mapFundamentalGroupoid α).IsEquivalence ∧
        normalizedCoverWallObstruction (kanComponent doubleCircleKan c)
          (isCompactObject_spaces_ofKan_component doubleCircleKan
            isCompactObject_doubleCircleKan c) α = 0 :=
    (exists_finite_weakEquivalence_iff_component_wallObstruction_eq_zero doubleCircleKan
      isCompactObject_doubleCircleKan).1
      ⟨doubleCircleSource, doubleCircleSource_finite,
        sSetTopAdj.unit.app doubleCircleSource,
        simplicialGeometricWeakEquivalences_unit doubleCircleSource⟩
  exact ⟨doubleCircleKan_not_finite, doubleCircleKan_disconnected, hComp,
    wallFinitenessConverse_of_components doubleCircleKan isCompactObject_doubleCircleKan hComp,
    (exists_finiteCW_homotopyEquiv_iff_component_wallObstruction_eq_zero doubleCircleKan
      isCompactObject_doubleCircleKan).2 hComp⟩

/-! ### Witness 3: Nonzero canonical Wall obstruction on `wallCounterexample` -/

/-- **Witness 3 (sharpness of the Wall finiteness biconditional)**:
combining `exists_finite_weakEquivalence_iff_component_classifyingMap_wallObstruction_eq_zero`
with `not_exists_finite_weakEquivalence_wallCounterexample` certifies that the canonical
universal-cover Wall obstruction of `wallCounterexample` is strictly nonzero. -/
theorem wallCounterexample_wallObstruction_nonzero_witness :
    ∃ (c : π₀ wallCounterexample.obj) (x₀ : (kanComponent wallCounterexample c).obj _⦋0⦌),
      let : (kanComponent wallCounterexample c).obj.IsConnected :=
        isConnected_kanComponent wallCounterexample c
      let : (kanComponent wallCounterexample c).obj.KanComplex :=
        (kanComponent wallCounterexample c).property
      normalizedCoverWallObstruction (kanComponent wallCounterexample c)
        (isCompactObject_spaces_ofKan_component wallCounterexample
          isCompactObject_wallCounterexample c)
        (classifyingMap (kanComponent wallCounterexample c).obj x₀) ≠ 0 := by
  by_contra hAll
  push Not at hAll
  obtain ⟨K, hK, g, hg⟩ :=
    (exists_finite_weakEquivalence_iff_component_classifyingMap_wallObstruction_eq_zero
      wallCounterexample isCompactObject_wallCounterexample).2 fun c x₀ ↦
        of_not_not (hAll c x₀)
  let : K.Finite := hK
  exact not_exists_finite_weakEquivalence_wallCounterexample ⟨K, inferInstance, g, hg⟩

end

end HigherToposTheory.Examples.WallCapstoneAssembly
