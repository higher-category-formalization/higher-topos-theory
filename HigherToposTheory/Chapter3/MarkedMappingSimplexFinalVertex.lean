module

public import HigherToposTheory.Chapter3.MarkedStraighteningSharpLastFace
public import HigherToposTheory.Chapter3.MarkedMappingSimplexFiberArrow
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
import all HigherToposTheory.Chapter3.MarkedMappingSimplexFinalAttachment
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpLastFace
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MorphismProperty
  MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open LeanFormalizations.Quasicategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def isInitialMarkedOfNoVertices (A : MarkedSSet.{u}) (h : IsEmpty (A.obj _⦋0⦌)) :
    IsInitial A := by
  have empty (d : SimplexCategoryᵒᵖ) : IsEmpty (A.obj.obj d) :=
    ⟨fun x ↦ h.false (A.obj.map (SimplexCategory.const ⦋0⦌ d.unop (0 : Fin (d.unop.len + 1))).op x)⟩
  refine IsInitial.ofUniqueHom (fun X ↦ ⟨{
    app d := ↾fun x ↦ (empty d).elim x
    naturality d e a := by
      apply ConcreteCategory.hom_ext
      exact fun x ↦ (empty d).elim x }, fun {e} _ ↦ h.elim ((e.app (op ⦋0⦌))
        ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
          (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1))))⟩) (fun X f ↦ ?_)
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  exact fun x ↦ (empty d).elim x

private def isInitial_hom_final_to_old {n : ℕ} (i : Fin (n + 2)) (hi : i < Fin.last (n + 1)) :
    IsInitial (coherentLabel.{u} (Fin.last (n + 1)) ⟶[SSet.{u}] coherentLabel i) := by
  let E := coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌
  let a := coherentLabel.{u} (Fin.last (n + 1))
  let b := coherentLabel.{u} i
  have : IsIso (E.hom.map a b) := EndpointChain.homMap_isIso E a b
  let a' : SimplicialThickening (ULift.{u} (Fin (n + 2))) := E.hom.obj a
  let b' : SimplicialThickening (ULift.{u} (Fin (n + 2))) := E.hom.obj b
  have h : b'.as < a'.as := by
    change ((coherentRealizationStdSimplexIso.{u}.hom.app _).obj b).as <
      ((coherentRealizationStdSimplexIso.{u}.hom.app _).obj a).as
    rw [coherentRealizationStdSimplexIso_obj_vertex, coherentRealizationStdSimplexIso_obj_vertex]
    exact hi
  exact (simplicialThickening_isInitial_of_lt a' b' h).ofIso (asIso (E.hom.map a b)).symm

/-- At the final label the straightening of any marked simplex supported
on the last face has initial value. -/
def isInitial_markedStraighteningValue_of_lastFace {n : ℕ} (X : MarkedSSetOver (Δ[n + 1] : SSet.{u}))
    (p : X.left.obj ⟶ Δ[n])
    (hp : X.hom.hom = p ≫ stdSimplex.δ (Fin.last (n + 1))) :
    IsInitial (((coherentMarkedStraighteningFunctor (𝟙 _)).obj X).value
      (coherentLabel.{u} (Fin.last (n + 1)))) := by
  apply isInitialMarkedOfNoVertices
  constructor
  intro v
  obtain ⟨s, g, _⟩ := straighteningVertex_translate X.hom.hom (𝟙 _)
    (coherentLabel.{u} (Fin.last (n + 1))) (SSet.yonedaEquiv.symm v)
  let j := stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (SSet.yonedaEquiv s))
  have hlabel : straighteningLabel X.hom.hom (𝟙 _) (SSet.yonedaEquiv s) =
      coherentLabel.{u} j.castSucc := by
    rw [straighteningLabel_eq, hp]
    change coherentRealizationObjectsIso.inv.app Δ[n + 1]
        ((stdSimplex.δ (Fin.last (n + 1))).app (op ⦋0⦌)
          (p.app (op ⦋0⦌) (SSet.yonedaEquiv s))) =
      coherentRealizationObjectsIso.inv.app Δ[n + 1] (stdSimplex.obj₀Equiv.symm j.castSucc)
    congr 1
    apply stdSimplex.obj₀Equiv.injective
    change (Fin.last (n + 1)).succAbove j = stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.{u}.symm j.castSucc)
    rw [Equiv.apply_symm_apply]
    exact congrFun Fin.succAbove_last j
  let H : SSet.{u} := coherentLabel.{u} (Fin.last (n + 1)) ⟶[SSet.{u}] coherentLabel j.castSucc
  have hH := isInitial_hom_final_to_old j.castSucc (Fin.castSucc_lt_last j)
  have hh : IsInitial (H.obj (op ⦋0⦌)) :=
    hH.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
  have g' : (Δ[0] : SSet.{u}) ⟶ H := by
    change (Δ[0] : SSet.{u}) ⟶ (coherentLabel (Fin.last (n + 1)) ⟶[SSet.{u}] coherentLabel j.castSucc)
    rw [← hlabel]
    exact g
  have hEmpty : IsEmpty (H.obj (op ⦋0⦌)) := by
    have hN : Nonempty (IsInitial (H.obj (op ⦋0⦌))) := ⟨hh⟩
    rwa [Types.initial_iff_empty] at hN
  exact hEmpty.false (SSet.yonedaEquiv g')

/-- At the last label, the final product supplies the entire value of the
original marked straightening pushout. -/
theorem isIso_straightening_finalProductToSimplex_lastVertex {n : ℕ}
    (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) :
    IsIso (component ((coherentMarkedStraighteningFunctor (𝟙 _)).map
      (markedMappingSimplexFinalProductToSimplex D)) (coherentLabel.{u} (Fin.last (n + 1)))) := by
  let j : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1] := stdSimplex.δ (Fin.last (n + 1))
  let b := coherentLabel.{u} (Fin.last (n + 1))
  let A := flat.obj (D.obj (op (Fin.last (n + 1))))
  let X := (markedAttachmentProduct A).obj (MarkedSSetOver.mk (sharp.obj _) j)
  let Y := markedMappingSimplexOldPart D j
  let F := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u})))
  let E := evaluate b
  let : PreservesColimits E := (cofreeMarkedEvaluationAdjunction b).leftAdjoint_preservesColimits
  let hX := isInitial_markedStraighteningValue_of_lastFace X (snd _ _) (by
    change snd _ _ ≫ j = _
    rfl)
  let hY := isInitial_markedStraighteningValue_of_lastFace Y (pullback.snd _ _) (by
    change pullback.fst (cartesianMappingSimplexProjection D) j ≫ _ = _
    exact pullback.condition)
  have hface : stdSimplex.face {Fin.last (n + 1)}ᶜ ≤ Subcomplex.range j := by
    dsimp only [j]
    rw [stdSimplex.range_δ]
  have hIsIso : IsIso (E.map (F.map (markedMappingSimplexFinalProductToOldPart D j))) :=
    isIso_of_isInitial hX hY _
  exact ((isPushout_straightenedMarkedMappingSimplexFinalAttachment D j hface).map E).isIso_inr_of_isIso


private abbrev finalVertexMap (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  cartesianMappingSimplexVertexMap (Fin.last n)

private abbrev pointFlat := flat.obj (Δ[0] : SSet.{u})

private def tensorFlatPointIso (A : MarkedSSet.{u}) : A ≅ A ⊗ pointFlat.{u} where
  hom := lift (𝟙 A) (isTerminalFlatStdSimplexZero.from A)
  inv := fst _ _
  hom_inv_id := lift_fst _ _
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
    (isTerminalFlatStdSimplexZero.hom_ext _ _)

private theorem finalVertexMap_eq_hom (n : ℕ) :
    finalVertexMap.{u} n = (markedFinalVertex n).hom := by
  change finalVertexMap.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  rfl

private def finalFiberSourceIso (A : MarkedSSet.{u}) (n : ℕ) :
    (Over.map (sharp.map (finalVertexMap.{u} n))).obj (pointProbe.obj A) ≅
      (markedAttachmentProduct A).obj
        (MarkedSSetOver.mk pointFlat ((markedFinalVertex n).hom ≫ 𝟙 (Δ[n] : SSet.{u}))) :=
  Over.isoMk (tensorFlatPointIso A) (by
    change lift (𝟙 A) (isTerminalFlatStdSimplexZero.from A) ≫ snd _ _ ≫ _ = _
    rw [lift_snd_assoc]
    apply MarkedSSet.hom_ext
    change _ ≫ (markedFinalVertex n).hom ≫ 𝟙 (Δ[n] : SSet.{u}) = _ ≫ finalVertexMap n
    rw [Category.comp_id, finalVertexMap_eq_hom]
    exact congrArg (· ≫ (markedFinalVertex n).hom) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem finalFiberArrow_factors {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    mappingSimplexStraighteningFiberArrow D (Fin.last n) =
      (finalFiberSourceIso (flat.obj (D.obj (op (Fin.last n)))) n).hom ≫
      (markedAttachmentProduct (flat.obj (D.obj (op (Fin.last n))))).map
        (sliceCell (markedFinalVertex n) (𝟙 (Δ[n] : SSet.{u}))) ≫
      markedMappingSimplexFinalProductToSimplex D := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let A := flat.obj (D.obj (op (Fin.last n)))
  let x' : (D.obj (op (Fin.last n))).obj d :=
    cast (congrArg (fun Y : MarkedSSet.{u} ↦ Y.obj.obj d) (pointProbe_left_obj A)) x
  let v := (isTerminalFlatStdSimplexZero.from A).hom.app d x'
  have hx := mappingSimplexStraighteningFiberArrow_left_hom_app D (Fin.last n) d x'
  have hEq : cast (congrArg (fun Y : MarkedSSet.{u} ↦ Y.obj.obj d)
        (pointProbe_left_obj A).symm) x' = x := by
    dsimp only [x']
    exact cast_cast _ _ _
  rw [hEq] at hx
  rw [hx]
  change (⟨SimplexCategory.const d.unop ⦋n⦌ (Fin.last n), x'⟩ : (cartesianMappingSimplex D).obj d) =
    (cartesianMappingSimplexFinalProductMap D).app d
      (x', (markedFinalVertex n).hom.app d v)
  rw [cartesianMappingSimplexFinalProductMap_app]
  have hbase : stdSimplex.objEquiv ((markedFinalVertex n).hom.app d v) =
      SimplexCategory.const d.unop ⦋n⦌ (Fin.last n) := by
    rw [← finalVertexMap_eq_hom]
    change stdSimplex.objEquiv
      ((stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).app d v) = _
    rfl
  rw [hbase]
  apply congrArg (Sigma.mk (SimplexCategory.const d.unop ⦋n⦌ (Fin.last n)))
  let t := (homOfLE (Fin.le_last (Fin.last n))).op
  change x' = (D.map t).app d x'
  have ht : t = 𝟙 (op (Fin.last n)) := Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg D.map ht).trans (D.map_id _)) d) x').symm

/-- The original fiber comparison at the final label is an absolute
Cartesian equivalence. -/
theorem absoluteCartesianEquivalences_markedMappingSimplexFinalVertex
    {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) :
    absoluteCartesianEquivalences (markedCartesianMappingSimplexStraighteningComparison D
      (Fin.last (n + 1))) := by
  let b := coherentLabel.{u} (Fin.last (n + 1))
  let A := flat.obj (D.obj (op (Fin.last (n + 1))))
  let F := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n + 1] : SSet.{u})))
  let E := evaluate b
  let W := absoluteCartesianEquivalences.{u}
  rw [absoluteCartesianEquivalences_markedMappingSimplexFiberArrow_iff, finalFiberArrow_factors]
  have hLabel : (coherentRealization.map (finalVertexMap.{u} (n + 1))).obj straighteningPointObject = b := by
    rw [finalVertexMap_eq_hom]
    exact coherentLabel_const _
  change W (component (F.map _) ((coherentRealization.map (finalVertexMap.{u} (n + 1))).obj
    straighteningPointObject))
  rw [hLabel]
  change W (E.map (F.map _))
  simp only [Functor.map_comp]
  have : IsIso (E.map (F.map (markedMappingSimplexFinalProductToSimplex D))) :=
    isIso_straightening_finalProductToSimplex_lastVertex D
  exact W.comp_mem _ _ (abs_of_iso _)
    (W.comp_mem _ _ (markedStraighteningSharpProduct_finalVertex_equivalences A (𝟙 _) b).2
      (abs_of_iso _))


end

end HigherToposTheory
