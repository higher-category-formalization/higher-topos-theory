module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictTransformationPrism
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-! The three specified original source cone triangles are faces of one
tetrahedron on the original composable pair of strict refinements. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison CoherentHypercoverIndex HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev joinApex {T : SSet.{u}} {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ T) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).inv ≫
    simplicialJoinBifunctor.map (s ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem joinApex_face {T : SSet.{u}} (s : (Δ[2] : SSet.{u}) ⟶ T) (i : Fin 3) :
    stdSimplex.δ i.castSucc ≫ joinApex s = joinApex (stdSimplex.δ i ≫ s) := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u}
  let j := simplicialJoinBifunctor.{u}
  have hi : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  have h : j.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (e 2 0).hom =
      (e 1 0).hom ≫ stdSimplex.δ i.castSucc := by
    have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id, hi] at h
    exact h
  have h' : stdSimplex.δ i.castSucc ≫ (e 2 0).inv =
      (e 1 0).inv ≫ j.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    apply (cancel_mono (e 2 0).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  change stdSimplex.δ i.castSucc ≫ (e 2 0).inv ≫ j.map (s ×ₘ 𝟙 _) =
    (e 1 0).inv ≫ j.map ((stdSimplex.δ i ≫ s) ×ₘ 𝟙 _)
  calc
    _ = ((e 1 0).inv ≫ j.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        j.map (s ×ₘ 𝟙 _) := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h')
    _ = _ := by rw [Category.assoc, ← j.map_comp, prod_comp, Category.id_comp]

private theorem joinApex_last {T : SSet.{u}} (s : (Δ[2] : SSet.{u}) ⟶ T) :
    stdSimplex.δ (3 : Fin 4) ≫ joinApex s = s ≫ simplicialRightConeDiagram.app T := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u}
  have hc : AugmentedSimplexCategory.inl' ⦋2⦌ ⦋0⦌ = SimplexCategory.δ (3 : Fin 4) := by decide
  have h := simplicialJoinStdIso_inl.{u} 2 0
  rw [hc, ← Iso.eq_comp_inv] at h
  change stdSimplex.δ (3 : Fin 4) ≫ (e 2 0).inv ≫
    simplicialJoinBifunctor.map (s ×ₘ 𝟙 (Δ[0] : SSet.{u})) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h.symm).trans (simplicialJoinInl_naturality _ _))

private theorem originalTriangle_simplex {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X : C} (K : KanCat.{u}) {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b) :
    (originalSourceConeTriangle K r).simplex =
      SSet.yonedaEquiv (joinApex (SSet.yonedaEquiv.symm (sourceRefinement r).edge) ≫ sourceCone K) := by
  have transport {I Y : SSet.{u + 2}} (q : simplicialRightCone I ⟶ Y) (D : I ⟶ Y) (z : Y _⦋0⦌)
      (hb : colimitConeDiagram q = D) (hz : colimitConeApex q = z)
      {i j : I _⦋0⦌} (e : Edge i j) :
      (show Edge.CompStruct (e.map D)
        ((colimitConeLeg q j).ofEq (congrArg (fun f : I ⟶ Y => f.app (op ⦋0⦌) j) hb) hz)
        ((colimitConeLeg q i).ofEq (congrArg (fun f : I ⟶ Y => f.app (op ⦋0⦌) i) hb) hz)
        from hb ▸ hz ▸ coneTriangle q e).simplex =
      SSet.yonedaEquiv (joinApex (SSet.yonedaEquiv.symm e.edge) ≫ q) := by
    subst D z
    rfl
  exact transport (sourceCone K) (largeStrictDiagram K) (originalComparisonSource K)
    (sourceCone_base K) (spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)).2.2.symm (sourceRefinement r)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b) (s : b ⟶ c)

private abbrev N := (KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ

private def refinementPair :
    (largeComparisonIndex J X) _⦋2⦌ :=
  ULift.up ((ordinaryIndexMap (J := J) (X := X)).app (op ⦋2⦌)
    (ComposableArrows.mk₂ (show op (complete c) ⟶ op (complete b) from Quiver.Hom.op s)
      (show op (complete b) ⟶ op (complete a) from Quiver.Hom.op r)))

private theorem refinementPair_face (i : Fin 3) :
    (largeComparisonIndex J X).δ i (refinementPair r s) =
      if i = 0 then (sourceRefinement r).edge
      else if i = 1 then (sourceRefinement (r ≫ s)).edge
      else (sourceRefinement s).edge := by
  let F : nerve (N (J := J) (X := X)) ⟶ comparisonIndex J X := ordinaryIndexMap
  let f : op (complete c) ⟶ op (complete b) := Quiver.Hom.op s
  let g : op (complete b) ⟶ op (complete a) := Quiver.Hom.op r
  have h := congrArg ULift.up (SSet.δ_naturality_apply F i
    (show (nerve (N (J := J) (X := X))) _⦋2⦌ from ComposableArrows.mk₂ f g)).symm
  refine h.trans ?_
  fin_cases i
  · change ULift.up (F.app _ ((nerve (N (J := J) (X := X))).δ 0 (ComposableArrows.mk₂ f g))) =
      (sourceRefinement r).edge
    exact congrArg (ULift.up ∘ F.app _) (nerve.δ₀_mk₂_eq f g)
  · change ULift.up (F.app _ ((nerve (N (J := J) (X := X))).δ 1 (ComposableArrows.mk₂ f g))) =
      (sourceRefinement (r ≫ s)).edge
    exact congrArg (ULift.up ∘ F.app _) (nerve.δ₁_mk₂_eq f g)
  · change ULift.up (F.app _ ((nerve (N (J := J) (X := X))).δ 2 (ComposableArrows.mk₂ f g))) =
      (sourceRefinement s).edge
    exact congrArg (ULift.up ∘ F.app _) (nerve.δ₂_mk₂_eq f g)

/-- The face on the three source stages remains an ordinary chain after
the actual Kan value lift. -/
private theorem refinementPair_value_strict (K : KanCat.{u}) :
    ∃ d : ComposableArrows KanCat.{u + 1} 2,
      (largeStrictDiagram K).app (op ⦋2⦌) (refinementPair r s) =
      (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
  let f : op (complete c) ⟶ op (complete b) := Quiver.Hom.op s
  let g : op (complete b) ⟶ op (complete a) := Quiver.Hom.op r
  let d := ComposableArrows.mk₂ f g
  let F := mappingDiagram (A := HypercoverIndex.ObjectClass.split J X) (constantCoefficient K.obj)
  let E := simplicialNerveOppositeIso (KanIndex (HypercoverIndex.ObjectClass.split J X))
  let j := ordinaryToSimplicialNerve (N (J := J) (X := X))
  have h :
      (mappingSpaces (A := HypercoverIndex.ObjectClass.split J X) (constantCoefficient K.obj)).app (op ⦋2⦌)
        (E.inv.app (op ⦋2⦌) (j.app (op ⦋2⦌) d)) =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) (d ⋙ underlyingFunctor F) := by
    change (SimplicialNerve.map F).app (op ⦋2⦌)
      (E.hom.app (op ⦋2⦌) (E.inv.app (op ⦋2⦌) (j.app (op ⦋2⦌) d))) = _
    rw [Iso.inv_hom_id_app_apply]
    exact congrArg (fun k : nerve (N (J := J) (X := X)) ⟶ spaces.{u} => k.app (op ⦋2⦌) d)
      (ordinaryToSimplicialNerve_comp_map F)
  exact ⟨_, (congrArg (fun v => spacesValueUniverseLift.{u}.app (op ⦋2⦌) (ULift.up v)) h).trans
    (spacesValueUniverseLift_strict (d ⋙ underlyingFunctor F))⟩

/-- The actual source cone on the two original strict refinement arrows,
with the same specified triangle on every side. -/
theorem exists_originalSourceConeTetrahedron (K : KanCat.{u}) :
    ∃ σ : spaces.{u + 1} _⦋3⦌,
      (spaces.{u + 1}).δ 0 σ = (originalSourceConeTriangle K r).simplex ∧
      (spaces.{u + 1}).δ 1 σ = (originalSourceConeTriangle K (r ≫ s)).simplex ∧
      (spaces.{u + 1}).δ 2 σ = (originalSourceConeTriangle K s).simplex ∧
      (spaces.{u + 1}).δ 3 σ =
        (largeStrictDiagram K).app (op ⦋2⦌) (refinementPair r s) := by
  let t := SSet.yonedaEquiv.symm (refinementPair r s)
  let σ := SSet.yonedaEquiv (joinApex t ≫ sourceCone K)
  have side (i : Fin 3) :
      (spaces.{u + 1}).δ i.castSucc σ =
        SSet.yonedaEquiv (joinApex (SSet.yonedaEquiv.symm
          ((largeComparisonIndex J X).δ i (refinementPair r s))) ≫ sourceCone K) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, joinApex_face]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · simpa only [show (0 : Fin 3).castSucc = 0 by decide, refinementPair_face, ite_true, originalTriangle_simplex] using side 0
  · simpa only [show (1 : Fin 3).castSucc = 1 by decide, refinementPair_face, show (1 : Fin 3) ≠ 0 by decide,
      ite_false, ite_true, originalTriangle_simplex] using side 1
  · simpa only [show (2 : Fin 3).castSucc = 2 by decide, refinementPair_face, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, originalTriangle_simplex] using side 2
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, joinApex_last, Category.assoc]
    change SSet.yonedaEquiv (t ≫ colimitConeDiagram (sourceCone K)) = _
    rw [sourceCone_base, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
