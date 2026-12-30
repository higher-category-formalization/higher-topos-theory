module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointPullback

/-!
# Transport of the joint cone test

HTT Remark 6.5.1.5, p. 660. Glue the sphere to the arrow at its target.
The retained last-vertex triangle and the sphere family give a single
coherent cylinder on the fat cone of this diagram.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Shape

variable {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ)

private abbrev jointShape := pushout (sphereLast.{u} i) (stdSimplex.δ (0 : Fin 2))
private abbrev jointLeft := pushout.inl (sphereLast.{u} i) (stdSimplex.δ (0 : Fin 2))
private abbrev jointRight := pushout.inr (sphereLast.{u} i) (stdSimplex.δ (0 : Fin 2))

private def jointDiagram : jointShape i ⟶ D :=
  pushout.desc (SSet.const y) (edgeSimplex e)
    ((SSet.comp_const _ y).trans (edgeSimplex_target e).symm)

private theorem jointJoinPushout (A : SSet.{u}) :
    IsPushout (fatJoin.map (𝟙 A) (sphereLast i))
      (fatJoin.map (𝟙 A) (stdSimplex.δ (0 : Fin 2)))
      (fatJoin.map (𝟙 A) (jointLeft i)) (fatJoin.map (𝟙 A) (jointRight i)) := by
  have := fatJoinFixedLeft_preservesConnectedColimits A WalkingSpan
  exact (IsPushout.of_hasPushout (sphereLast.{u} i) (stdSimplex.δ (0 : Fin 2))).map (fatJoinFixedLeft A)

private def jointSplit : fatOvercategory (jointDiagram e i) ⟶ fatEvaluatedSource e i :=
  pullback.lift (fatRestrict (jointLeft i) (pushout.inl_desc _ _ _))
    (fatRestrict (jointRight i) (pushout.inr_desc _ _ _)) (by
      rw [fatSphereEvaluation, fatEdgeTarget, fatRestrict_comp, fatRestrict_comp]
      exact fatRestrict_congr pushout.condition _ _)

private def jointGlue {A : SSet.{u}} (v : A ⟶ fatEvaluatedSource e i) :
    fatJoin A (jointShape i) ⟶ D :=
  (jointJoinPushout i A).desc
    (fatOvercategoryHomEquiv _ _ (v ≫ pullback.fst _ _)).val
    (fatOvercategoryHomEquiv _ _ (v ≫ pullback.snd _ _)).val (by
      rw [← fatRestrict_probe (sphereLast i) (SSet.comp_const _ y),
        ← fatRestrict_probe (stdSimplex.δ (0 : Fin 2)) (edgeSimplex_target e), Category.assoc,
        Category.assoc]
      exact congrArg (fun t ↦ (fatOvercategoryHomEquiv _ _ (v ≫ t)).val)
        (pullback.condition (f := fatSphereEvaluation i) (g := fatEdgeTarget e)))

private theorem jointGlue_base {A : SSet.{u}} (v : A ⟶ fatEvaluatedSource e i) :
    fatJoinInr _ _ ≫ jointGlue e i v = jointDiagram e i := by
  apply pushout.hom_ext
  · rw [← fatJoin.inr_map_assoc (𝟙 A), jointGlue, IsPushout.inl_desc,
      (fatOvercategoryHomEquiv _ _ _).property, jointDiagram, pushout.inl_desc]
  · rw [← fatJoin.inr_map_assoc (𝟙 A), jointGlue, IsPushout.inr_desc,
      (fatOvercategoryHomEquiv _ _ _).property, jointDiagram, pushout.inr_desc]

private theorem jointSplit_ext {A : SSet.{u}} {f g : A ⟶ fatOvercategory (jointDiagram e i)}
    (h : f ≫ jointSplit e i = g ≫ jointSplit e i) : f = g := by
  apply (fatOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  apply (jointJoinPushout i A).hom_ext
  · have he := congrArg (· ≫ pullback.fst _ _) h
    rw [jointSplit, Category.assoc, Category.assoc, pullback.lift_fst] at he
    rw [← fatRestrict_probe (p := jointDiagram e i) (jointLeft i) (pushout.inl_desc _ _ _),
      ← fatRestrict_probe (p := jointDiagram e i) (jointLeft i) (pushout.inl_desc _ _ _), he]
  · have he := congrArg (· ≫ pullback.snd _ _) h
    rw [jointSplit, Category.assoc, Category.assoc, pullback.lift_snd] at he
    rw [← fatRestrict_probe (p := jointDiagram e i) (jointRight i) (pushout.inr_desc _ _ _),
      ← fatRestrict_probe (p := jointDiagram e i) (jointRight i) (pushout.inr_desc _ _ _), he]

private theorem jointGlue_split {A : SSet.{u}} (v : A ⟶ fatEvaluatedSource e i) :
    (fatOvercategoryHomEquiv _ _).symm ⟨jointGlue e i v, jointGlue_base e i v⟩ ≫
      jointSplit e i = v := by
  apply pullback.hom_ext
  · apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [Category.assoc, jointSplit, pullback.lift_fst, fatRestrict_probe,
      Equiv.apply_symm_apply]
    exact (jointJoinPushout i A).inl_desc _ _ _
  · apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [Category.assoc, jointSplit, pullback.lift_snd, fatRestrict_probe,
      Equiv.apply_symm_apply]
    exact (jointJoinPushout i A).inr_desc _ _ _

/-- A joint cone is literally a sphere family and a triangle with equal
restriction to the last leg, also on simplices of positive dimension. -/
private def jointConeIso : fatOvercategory (jointDiagram e i) ≅ fatEvaluatedSource e i where
  hom := jointSplit e i
  inv := (fatOvercategoryHomEquiv _ _).symm ⟨_, jointGlue_base e i (𝟙 _)⟩
  hom_inv_id := by
    apply jointSplit_ext e i
    rw [Category.assoc, jointGlue_split, Category.comp_id, Category.id_comp]
  inv_hom_id := jointGlue_split e i (𝟙 _)

private theorem jointConeIso_apex :
    (jointConeIso e i).hom ≫ jointApex e i = fatOvercategoryProjection _ := by
  change jointSplit e i ≫ jointApex e i = _
  rw [jointSplit, jointApex, pullback.lift_fst_assoc, fatRestrict,
    fatOvercategoryChange_projection, Category.comp_id]

private def jointConeFiberIso (a : D _⦋0⦌) :
    fatOvercategoryFiber (jointDiagram e i) (pointClass a) ≅
      pullback (jointApex e i) (pointClass a) where
  hom := kanPullbackMapOver _ (jointConeIso_apex e i) _
  inv := kanPullbackMapOver (jointConeIso e i).inv (by
    rw [← jointConeIso_apex e i, Iso.inv_hom_id_assoc]) _
  hom_inv_id := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [kanPullbackMapOver, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [kanPullbackMapOver, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The extension test lands in the same fixed-apex pullback as the
strict product comparison. Its domain consists of cones over the whole
joint cone, not just over the sphere part. -/
private def jointExtensionMap (v : (Δ[0] : SSet.{u}) ⟶ fatEvaluatedSource e i) (a : D _⦋0⦌) :
    fatOvercategoryFiber (jointGlue e i v) (pointClass a) ⟶
      pullback (jointApex e i) (pointClass a) :=
  fatOvercategoryFiberRestrictTo (jointGlue e i v) (fatJoinInr _ _)
    (jointDiagram e i) (jointGlue_base e i v) (pointClass a) ≫ (jointConeFiberIso e i a).hom

private theorem jointExtensionMap_test
    (v : (Δ[0] : SSet.{u}) ⟶ fatEvaluatedSource e i) (a : D _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (jointExtensionMap e i v a)) ↔
      IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrict
        (jointGlue e i v) (fatJoinInr _ _) (pointClass a))) := by
  have aux {B K : SSet.{u}} (p : B ⟶ D) (j : K ⟶ B) (r : K ⟶ D) (w : j ≫ p = r) :
      IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrictTo p j r w (pointClass a))) ↔
        IsIso (toKanHomotopyCategory.map (fatOvercategoryFiberRestrict p j (pointClass a))) := by
    subst r
    rfl
  rw [jointExtensionMap, Functor.map_comp, isIso_comp_right_iff, aux]

private abbrev jointCylinderPushout :=
  (jointJoinPushout i (Δ[0] : SSet.{u})).map (tensorRight coherentIso.{u})

/-- The actual glued cylinder has the specified ends on both summands. -/
private theorem jointCylinder_end
    (G : fatJoin (Δ[0] : SSet.{u}) (Sphere i) ⊗ coherentIso ⟶ D)
    (T : (Δ[2] : SSet.{u}) ⊗ coherentIso ⟶ D)
    (hg : (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u}) ≫
          (fatLastTriangle ▷ coherentIso.{u}) ≫ T)
    (w : coherentIso.{u} _⦋0⦌) (v : (Δ[0] : SSet.{u}) ⟶ fatEvaluatedSource e i)
    (hG : transportEnd _ w ≫ G = (fatOvercategoryHomEquiv _ _ (v ≫ pullback.fst _ _)).val)
    (hT : fatLastTriangle ≫ transportEnd _ w ≫ T =
      (fatOvercategoryHomEquiv _ _ (v ≫ pullback.snd _ _)).val) :
    transportEnd _ w ≫ (jointCylinderPushout i).desc G ((fatLastTriangle ▷ _) ≫ T) hg =
      jointGlue e i v := by
  apply (jointJoinPushout i _).hom_ext
  · rw [← transportEnd_natural_assoc, jointGlue, IsPushout.inl_desc]
    rw [IsPushout.inl_desc, hG]
  · rw [← transportEnd_natural_assoc, jointGlue, IsPushout.inr_desc]
    rw [IsPushout.inr_desc, transportEnd_natural_assoc, hT]

/-- Transport the joint mapping-space test, keeping the same test apex `a`
while the diagram and the cone vertex move together. -/
theorem jointExtensionMap_iff_of_cylinder [D.Quasicategory]
    {x' y' : D _⦋0⦌} (e' : Edge x' y')
    (v : (Δ[0] : SSet.{u}) ⟶ fatEvaluatedSource e i)
    (v' : (Δ[0] : SSet.{u}) ⟶ fatEvaluatedSource e' i)
    (G : fatJoin (Δ[0] : SSet.{u}) (Sphere i) ⊗ coherentIso ⟶ D)
    (T : (Δ[2] : SSet.{u}) ⊗ coherentIso ⟶ D)
    (hg : (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u}) ≫
          (fatLastTriangle ▷ coherentIso.{u}) ≫ T)
    (hG : transportEnd _ coherentIso.x₀ ≫ G =
      (fatOvercategoryHomEquiv _ _ (v ≫ pullback.fst _ _)).val)
    (hT : fatLastTriangle ≫ transportEnd _ coherentIso.x₀ ≫ T =
      (fatOvercategoryHomEquiv _ _ (v ≫ pullback.snd _ _)).val)
    (hG' : transportEnd _ coherentIso.x₁ ≫ G =
      (fatOvercategoryHomEquiv _ _ (v' ≫ pullback.fst _ _)).val)
    (hT' : fatLastTriangle ≫ transportEnd _ coherentIso.x₁ ≫ T =
      (fatOvercategoryHomEquiv _ _ (v' ≫ pullback.snd _ _)).val)
    (a : D _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (jointExtensionMap e i v a)) ↔
      IsIso (toKanHomotopyCategory.map (jointExtensionMap e' i v' a)) := by
  rw [jointExtensionMap_test, jointExtensionMap_test,
    ← jointCylinder_end e i G T hg _ v hG hT, ← jointCylinder_end e' i G T hg _ v' hG' hT']
  exact fatOvercategoryFiberRestrict_isIso_iff_of_coherentCylinder _ _ _

private abbrev jointEnd (a : (boundarySlice e) _⦋0⦌)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    (Δ[0] : SSet.{u}) ⟶ fatEvaluatedSource e i :=
  s.left ≫ fatSourceUnbased e i ≫ fatSourcePair e i

private theorem jointEnd_sphere (a : (boundarySlice e) _⦋0⦌)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    jointEnd e i a s ≫ pullback.fst _ _ = sphereCoordinate e i a s := by
  rw [jointEnd, Category.assoc, Category.assoc, fatSourcePair, pullback.lift_fst]

private theorem jointEnd_triangle (a : (boundarySlice e) _⦋0⦌)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    jointEnd e i a s ≫ pullback.snd _ _ = pointClass a ≫ fatBoundaryBaseMap e := by
  rw [jointEnd, Category.assoc, Category.assoc, fatSourcePair, pullback.lift_snd,
    pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ fatBoundaryBaseMap _) (Over.w s)

end Shape

open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen

section Strict

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev jointStart : (Δ[0] : SSet.{u+1}) ⟶ fatEvaluatedSource (jointChartEdge p q J) i :=
  jointIdentityPoint p q i ≫ jointFixedComparison p q (universalSource p q i) i J ≫ pullback.fst _ _

set_option maxHeartbeats 1400000 in
/-- On the retained cylinder the test at the transported source is exactly
that at the strict comparison point. No independent choice of cone or
comparison at the last vertex is made. -/
theorem jointExtensionMap_iff_of_retained [D.Quasicategory]
    {x y : D _⦋0⦌} (e : Edge x y)
    (a₀ : (boundarySlice (jointChartEdge p q J)) _⦋0⦌)
    (ha₀ : strictHemisphereLastPoint p q i J a₀)
    (a : (boundarySlice e) _⦋0⦌)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (G : fatJoin (Δ[0] : SSet.{u+1}) (Sphere i) ⊗ coherentIso ⟶ D)
    (T : (Δ[2] : SSet.{u+1}) ⊗ coherentIso ⟶ D)
    (hg : (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u+1}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u+1}) ≫
          (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T)
    (hG : transportEnd _ coherentIso.x₀ ≫ G =
      coherentFamilyCone (A := universalSource p q i) (C := midBoundaryObj q) J
        ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i+1))
          (strictSphereEnriched p q (universalSource p q i) i (fst _ (Δ[0] : SSet.{u})) rfl)))
    (hT : transportEnd _ coherentIso.x₀ ≫ T = nativeLastTriangle (jointChartEdge p q J) a₀)
    (hG' : transportEnd _ coherentIso.x₁ ≫ G =
      (fatOvercategoryHomEquiv _ _ (sphereCoordinate e i a s)).val)
    (hT' : transportEnd _ coherentIso.x₁ ≫ T = nativeLastTriangle e a)
    (b : D _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
      (jointExtensionMap (jointChartEdge p q J) i (jointStart p q i J) b)) ↔
      IsIso (toKanHomotopyCategory.map (jointExtensionMap e i (jointEnd e i a s) b)) := by
  obtain ⟨hs, ht⟩ := jointFixedComparison_identity p q i J a₀ ha₀
  refine jointExtensionMap_iff_of_cylinder _ _ _ _ _ G T hg (hG.trans hs.symm) ?_ ?_ ?_ b
  · rw [hT]
    exact ht.symm
  · rw [jointEnd_sphere]
    exact hG'
  · rw [jointEnd_triangle, hT', (fatBoundaryBaseMap_identity_triangle e a).2]

end Strict

end
end HigherToposTheory.RelativeHomotopyBoundary
