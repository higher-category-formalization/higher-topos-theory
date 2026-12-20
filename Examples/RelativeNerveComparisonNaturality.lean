module

import HigherToposTheory.Chapter3.RelativeNerveComparisonNaturality

open CategoryTheory EnrichedCategory Opposite SSet HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial MonoidalCategory

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev T : SSet.{0} := Δ[2]
private abbrev v : P ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev e : I ⟶ T := stdSimplex.δ (2 : Fin 3)
private abbrev F : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ v
private abbrev G : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ e

-- Both ordinary diagrams are nonconstant, and both components of η are face inclusions.
private def η : F ⟶ G := ComposableArrows.homMk₁ v e (by rfl)

set_option backward.isDefEq.respectTransparency false in
private def a : SimplicialPresheafDiagram.mk (ordinaryOppositePresheaf F) ⟶
    SimplicialPresheafDiagram.mk (ordinaryOppositePresheaf G) :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ SSet.opFunctor.map (η.app (show (Fin 2)ᵒᵖ from x).unop))
    (fun x y ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨k, z⟩
      let i := (show (Fin 2)ᵒᵖ from x).unop
      let j := (show (Fin 2)ᵒᵖ from y).unop
      let f : j ⟶ i := (show (op i : (Fin 2)ᵒᵖ) ⟶ op j from k).unop
      change (opFunctor.map (η.app i)).app d
        (((ordinaryOppositePresheaf F).action (op i) (op j)).app d ⟨f.op, z⟩) =
          ((ordinaryOppositePresheaf G).action (op i) (op j)).app d
            ⟨f.op, (opFunctor.map (η.app j)).app d z⟩
      rw [ordinaryOppositePresheaf_action_app, ordinaryOppositePresheaf_action_app]
      have h : opFunctor.map (F.map f) ≫ opFunctor.map (η.app i) =
          opFunctor.map (η.app j) ≫ opFunctor.map (G.map f) := by
        simpa only [Functor.map_comp] using congrArg opFunctor.map (η.naturality f)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z)

private theorem a_component (i : Fin 2) :
    SimplicialPresheafDiagram.component a (op i) = SSet.opFunctor.map (η.app i) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def edgeValue (j : Fin 2) : (Δ[j.val] : SSet.{0}) ⟶ F.obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ F.obj j) (𝟙 P)
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact 𝟙 I) j

set_option backward.isDefEq.respectTransparency false in
private def relativeEdge : Simplex F 1 where
  base := 𝟭 (Fin 2)
  value := edgeValue
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hmap : SSet.stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) :=
        stdSimplex.map_id _
      have hF : F.map (𝟙 i) = 𝟙 (F.obj i) := F.map_id i
      rw [hin, hmap, Category.id_comp, hId, hF]
      exact (Category.comp_id (edgeValue i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := i.isLt
        omega
      subst i
      subst j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫ 𝟙 I = 𝟙 P ≫ v
      rw [Category.comp_id, Category.id_comp]
      congr 1
      decide

private abbrev readEdge : I ⟶ (relativeNerve F).op := SSet.yonedaEquiv.symm (opObjEquiv.symm relativeEdge)
private abbrev image : Simplex G 1 := (relativeNerveMap η).app (op ⦋1⦌) relativeEdge

set_option backward.isDefEq.respectTransparency false in
-- On the actual edge over the arrow 0 → 1, the image terminal value is the
-- nondegenerate 0 → 1 edge in Δ² and the comparison square commutes.
example : image.base.obj 0 ≠ image.base.obj 1 ∧ image.value 1 = e ∧
    readEdge ≫ (relativeNerveToCoherentUnstraightening F).left ≫
      ((coherentUnstraighteningFunctor (ordinaryOppositeAugmentation (Fin 2))).map a).left =
    (SSet.yonedaEquiv.symm (opObjEquiv.symm image) : I ⟶ (relativeNerve G).op) ≫
      (relativeNerveToCoherentUnstraightening G).left := by
  refine ⟨by decide, ?_, ?_⟩
  · change (𝟙 I) ≫ e = e
    exact Category.id_comp _
  · have h := congrArg Over.Hom.left (relativeNerveToCoherentUnstraightening_naturality η a a_component)
    have hEdge : readEdge ≫ opFunctor.map (relativeNerveMap η) = SSet.yonedaEquiv.symm (opObjEquiv.symm image) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    change (relativeNerveToCoherentUnstraightening F).left ≫
      ((coherentUnstraighteningFunctor (ordinaryOppositeAugmentation (Fin 2))).map a).left =
        opFunctor.map (relativeNerveMap η) ≫ (relativeNerveToCoherentUnstraightening G).left at h
    rw [h, ← Category.assoc, hEdge]
