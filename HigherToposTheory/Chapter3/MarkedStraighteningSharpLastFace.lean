module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexEndpointEquivalences
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# The sharp last-coface leg in the marked mapping simplex attachment

After evaluating at a vertex of the last face, both original probes
straighten to objects Cartesian equivalent to the point. This follows by
comparing each probe to its final vertex and using the path-poset model of
its coherent Hom. The two-out-of-three property then applies to the actual
straightened last-coface map.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MorphismProperty MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev CartesianContractible (X : MarkedSSet.{u}) : Prop :=
  absoluteCartesianEquivalences (isTerminalSharpPoint.from X)

private theorem cartesianContractible_of_map {X Y : MarkedSSet.{u}} (f : X ⟶ Y)
    (hf : absoluteCartesianEquivalences f) (hY : CartesianContractible Y) : CartesianContractible X := by
  change absoluteCartesianEquivalences (isTerminalSharpPoint.from X)
  rw [isTerminalSharpPoint.hom_ext (isTerminalSharpPoint.from X) (f ≫ isTerminalSharpPoint.from Y)]
  exact absoluteCartesianEquivalences.comp_mem _ _ hf hY

private theorem cartesianContractible_target_of_map {X Y : MarkedSSet.{u}} (f : X ⟶ Y)
    (hf : absoluteCartesianEquivalences f) (hX : CartesianContractible X) : CartesianContractible Y := by
  apply absoluteCartesianEquivalences.of_precomp f _ hf
  exact isTerminalSharpPoint.hom_ext (isTerminalSharpPoint.from X) (f ≫ isTerminalSharpPoint.from Y) ▸ hX

private theorem absoluteCartesianEquivalences_of_contractible {X Y : MarkedSSet.{u}} (f : X ⟶ Y)
    (hX : CartesianContractible X) (hY : CartesianContractible Y) : absoluteCartesianEquivalences f := by
  apply absoluteCartesianEquivalences.of_postcomp f _ hY
  exact isTerminalSharpPoint.hom_ext (isTerminalSharpPoint.from X) (f ≫ isTerminalSharpPoint.from Y) ▸ hX

private theorem abs_of_iso {X Y : MarkedSSet.{u}} (f : X ⟶ Y) [IsIso f] : absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_isIso (overPointFunctor.map f)

private theorem sharp_hom_contractible_path {J : Type u} [LinearOrder J]
    (a b : SimplicialThickening J) (hab : a.as ≤ b.as) :
    CartesianContractible (sharp.obj (nerve (a ⟶ b))) := by
  let q : a ⟶ b := SimplicialThickening.Path.Icc hab
  have hq : IsTerminal q := by
    refine IsTerminal.ofUniqueHom (fun p ↦ InducedCategory.homMk (homOfLE ?_)) (fun p f ↦ ?_)
    · intro x hx
      change x ∈ (SimplicialThickening.Path.Icc hab).I
      rw [SimplicialThickening.Path.Icc_I]
      exact ⟨p.left_le x hx, p.le_right x hx⟩
    · apply InducedCategory.hom_ext
      exact Subsingleton.elim _ _
  have hfin := (isFinal_nerve_iff_nonempty_isTerminal q).2 ⟨hq⟩
  let e : (Δ[0] : SSet.{u}) ⟶ nerve (a ⟶ b) := SSet.const (nerveEquiv.symm q)
  have he := absoluteCartesianEquivalences_of_markedAnodyne (sharp.map e)
    (markedAnodyne_sharp_map_of_rightAnodyne hfin.rightAnodyneExtensions_point)
  apply cartesianContractible_target_of_map (sharp.map e) he
  change absoluteCartesianEquivalences (isTerminalSharpPoint.from (sharp.obj Δ[0]))
  rw [isTerminalSharpPoint.hom_ext (isTerminalSharpPoint.from _) (𝟙 _)]
  exact abs_of_iso (𝟙 _)

/-- The coherent realization label of a vertex of a standard simplex. -/
abbrev coherentLabel {n : ℕ} (i : Fin (n + 1)) : coherentRealization.obj (Δ[n] : SSet.{u}) :=
  coherentRealizationObjectsIso.{u}.inv.app Δ[n] (stdSimplex.obj₀Equiv.symm i)

set_option maxHeartbeats 1100000 in
private theorem sharp_coherentHom_contractible {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    CartesianContractible (sharp.obj (coherentLabel.{u} i ⟶[SSet.{u}] coherentLabel j)) := by
  let E := coherentRealizationStdSimplexIso.{u}.app ⦋n⦌
  let a := coherentLabel.{u} i
  let b := coherentLabel.{u} j
  let : IsIso (E.hom.map a b) := EndpointChain.homMap_isIso E a b
  have hw : absoluteCartesianEquivalences (sharp.map (E.hom.map a b)) :=
    abs_of_iso ((sharp.mapIso (asIso (E.hom.map a b))).hom)
  apply cartesianContractible_of_map (sharp.map (E.hom.map a b)) hw
  let a' : SimplicialThickening (ULift.{u} (Fin (n + 1))) := E.hom.obj a
  let b' : SimplicialThickening (ULift.{u} (Fin (n + 1))) := E.hom.obj b
  change CartesianContractible (sharp.obj (nerve (a' ⟶ b')))
  apply sharp_hom_contractible_path
  change ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj a).as ≤
    ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj b).as
  rw [coherentRealizationStdSimplexIso_obj_vertex, coherentRealizationStdSimplexIso_obj_vertex]
  exact h

private abbrev U := flat.obj (Δ[0] : SSet.{u})

private theorem cartesianContractible_pointStraightened :
    CartesianContractible (markedPointStraighteningFunctor.obj U.{u}) := by
  apply cartesianContractible_of_map _ (markedPointStraighteningComparison_cartesianEquivalence U)
  exact abs_of_iso (isTerminalFlatStdSimplexZero.uniqueUpToIso isTerminalSharpPoint).hom

private theorem cartesianContractible_tensor_pointStraightened {H : MarkedSSet.{u}}
    (h : CartesianContractible H) : CartesianContractible (H ⊗ markedPointStraighteningFunctor.obj U.{u}) := by
  apply cartesianContractible_of_map (H ◁ markedPointStraighteningComparison U)
    (absolute_whiskerLeft H (markedPointStraighteningComparison_cartesianEquivalence U))
  let e : H ⊗ U ≅ H :=
    { hom := fst _ _
      inv := lift (𝟙 _) (isTerminalFlatStdSimplexZero.from H)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact isTerminalFlatStdSimplexZero.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  let := e.isIso_hom
  exact cartesianContractible_of_map e.hom (abs_of_iso e.hom) h

private abbrev finalVertexOver {n : ℕ} {S : SSet.{u}} (σ : (Δ[n] : SSet.{u}) ⟶ S) :=
  (markedFinalVertex n).hom ≫ σ

private theorem cartesianContractible_sharpStraightening {n : ℕ} {S : SSet.{u}}
    (σ : (Δ[n] : SSet.{u}) ⟶ S) (b : coherentRealization.obj S)
    (hHom : CartesianContractible (sharp.obj (b ⟶[SSet.{u}]
      (coherentRealization.map (finalVertexOver σ)).obj straighteningPointObject))) :
    CartesianContractible (((coherentMarkedStraighteningFunctor (𝟙 _)).obj
       (MarkedSSetOver.mk (sharp.obj _) σ)).value b) := by
  let s := finalVertexOver σ
  let F := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))
  let V := MarkedSSetOver.mk U s
  let T := (Over.map (sharp.map s)).obj (pointProbe.obj U)
  let E := evaluate b
  let d : T ≅ V := Over.isoMk (Iso.refl _) (by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫ s = ((pointProbe.obj U).hom).hom ≫ s
    rw [Category.id_comp, show ((pointProbe.obj U).hom).hom = 𝟙 (Δ[0] : SSet.{u})
      from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (Category.id_comp s).symm)
  have hV : CartesianContractible ((F.obj V).value b) := by
    apply cartesianContractible_target_of_map ((F ⋙ E).map d.hom) (abs_of_iso _)
    let e := markedStraighteningVertexProductValueIso s (𝟙 _) U b
    apply cartesianContractible_of_map e.hom (abs_of_iso _)
    apply cartesianContractible_tensor_pointStraightened
    change CartesianContractible (sharp.obj (b ⟶[SSet.{u}]
      (coherentRealization.map s ≫ 𝟙 _).obj straighteningPointObject))
    rw [Category.comp_id]
    exact hHom
  exact cartesianContractible_target_of_map
    (component (F.map (sliceCell (markedFinalVertex n) σ)) b)
    (markedStraighteningSharpProduct_finalVertex_equivalences U σ b).1 hV

private theorem finalVertexOver_id (n : ℕ) :
    finalVertexOver (𝟙 (Δ[n] : SSet.{u})) = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  rfl

private theorem finalVertexOver_lastFace (n : ℕ) :
    finalVertexOver (stdSimplex.δ.{u} (Fin.last (n + 1))) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n).castSucc) := by
  change SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ stdSimplex.δ (Fin.last (n + 1)) = _
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  change (Fin.last (n + 1)).succAbove (Fin.last n) = (Fin.last n).castSucc
  exact congrFun Fin.succAbove_last _

private theorem coherentLabel_const {n : ℕ} (i : Fin (n + 1)) :
    (coherentRealization.map (SSet.const (stdSimplex.obj₀Equiv.symm i))).obj
      straighteningPointObject = coherentLabel.{u} i := by
  simp only [pointObject_map, SSet.yonedaEquiv_const]
  rfl

/-- For each vertex in the last face, the actual straightened inclusion of the
last sharply marked coface is an absolute Cartesian equivalence on that value. -/
theorem absoluteCartesianEquivalences_markedStraighteningSharpLastFace
    (n : ℕ) (i : Fin (n + 1)) :
    absoluteCartesianEquivalences (component ((coherentMarkedStraighteningFunctor (𝟙 _)).map
      (sliceCell (sharp.map (stdSimplex.δ.{u} (Fin.last (n + 1)))) (𝟙 (Δ[n + 1] : SSet.{u}))))
      (coherentLabel i.castSucc)) := by
  let j := stdSimplex.δ.{u} (Fin.last (n + 1))
  let b := coherentLabel.{u} i.castSucc
  let L := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u}))) ⋙ evaluate b
  let e : MarkedSSetOver.mk (sharp.obj Δ[n]) j ≅ MarkedSSetOver.mk (sharp.obj Δ[n]) (j ≫ 𝟙 _) :=
    Over.isoMk (Iso.refl _) (MarkedSSet.hom_ext (by simp))
  have hX : CartesianContractible (L.obj (MarkedSSetOver.mk (sharp.obj _) j)) := by
    apply cartesianContractible_sharpStraightening
    dsimp only [j]
    rw [finalVertexOver_lastFace, coherentLabel_const]
    exact sharp_coherentHom_contractible (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
  have hY : CartesianContractible (L.obj (MarkedSSetOver.mk (sharp.obj _) (𝟙 _))) := by
    apply cartesianContractible_sharpStraightening
    rw [finalVertexOver_id, coherentLabel_const]
    exact sharp_coherentHom_contractible (Fin.le_last _)
  exact absoluteCartesianEquivalences_of_contractible _
    (cartesianContractible_target_of_map (L.map e.hom) (abs_of_iso _) hX) hY


/-- At every original vertex of the last face, the actual inclusion of the
old part of the marked mapping simplex is an absolute Cartesian equivalence
under straightening. -/
theorem absoluteCartesianEquivalences_straightening_oldPartInclusion_lastFace
    {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :
    absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map
        (markedMappingSimplexOldPartInclusion D (stdSimplex.δ (Fin.last (n + 1)))))
        (coherentLabel i.castSucc)) :=
  absoluteCartesianEquivalences_straightening_oldPartInclusion_of_sharpFace D _
    (stdSimplex.range_δ _).ge _ (absoluteCartesianEquivalences_markedStraighteningSharpLastFace n i)

end

end HigherToposTheory
