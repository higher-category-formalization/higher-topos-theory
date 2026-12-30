module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointArrow

/-!
# The prescribed opposite face of the joint cone

HTT Remark 6.5.1.5, p. 660. Glue the composition prism of the upper
sphere family to the arrow prism of the actual last-vertex triangle.
The resulting extension exhibits the original strict comparison on its
long face, hence gives the joint extension test at chart objects.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory
open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen

section Gluing

variable {T M K K' D : SSet.{u}} (i : ℕ)

private abbrev prismAlong (T M : SSet.{u}) (j : K' ⟶ K) (n : ℕ) :=
  (T ◁ (M ◁ j)) ▷ (Δ[n] : SSet.{u})

private theorem prismPushout (T M : SSet.{u}) (n : ℕ) :
    IsPushout (prismAlong T M (sphereLast i) n) (prismAlong T M (stdSimplex.δ (0 : Fin 2)) n)
      (prismAlong T M (jointLeft i) n) (prismAlong T M (jointRight i) n) :=
  (((IsPushout.of_hasPushout (sphereLast.{u} i) (stdSimplex.δ (0 : Fin 2))).map (tensorLeft M)).map
    (tensorLeft T)).map (tensorRight _)

private def prismFaces (l : fatJoin T M ⟶ D) (b : fatJoin M K ⟶ D) (r : fatJoin T K ⟶ D)
    (P : (T ⊗ (M ⊗ K)) ⊗ Δ[2] ⟶ D) : Prop :=
    ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P =
      ((T ◁ fst M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ l ∧
    ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P =
      ((T ◁ snd M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ r ∧
    ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
      (snd T (M ⊗ K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ b

private theorem prismAlong_faces (j : K' ⟶ K)
    (l : fatJoin T M ⟶ D) (b : fatJoin M K ⟶ D) (r : fatJoin T K ⟶ D)
    (P : (T ⊗ (M ⊗ K)) ⊗ Δ[2] ⟶ D) :
    prismFaces l (fatJoin.map (𝟙 M) j ≫ b) (fatJoin.map (𝟙 T) j ≫ r) (prismAlong T M j 2 ≫ P) ↔
    (prismAlong T M j 1 ≫ ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P =
     prismAlong T M j 1 ≫ ((T ◁ fst M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ l ∧
     prismAlong T M j 1 ≫ ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P =
     prismAlong T M j 1 ≫ ((T ◁ snd M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ r ∧
     prismAlong T M j 1 ≫ ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
     prismAlong T M j 1 ≫ (snd T (M ⊗ K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ b) := by
  simp only [prismFaces, prismAlong, whisker_exchange_assoc, fatJoin.cylinder_map_assoc,
    id_tensorHom, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, whiskerLeft_fst, whiskerLeft_snd]

private theorem prismGlue {l : fatJoin T M ⟶ D} {b : fatJoin M (jointShape i) ⟶ D}
    {r : fatJoin T (jointShape i) ⟶ D}
    {P : (T ⊗ (M ⊗ Sphere i)) ⊗ Δ[2] ⟶ D} {Q : (T ⊗ (M ⊗ Δ[1])) ⊗ Δ[2] ⟶ D}
    (h : prismAlong T M (sphereLast i) 2 ≫ P = prismAlong T M (stdSimplex.δ (0 : Fin 2)) 2 ≫ Q)
    (hp : prismFaces l (fatJoin.map (𝟙 M) (jointLeft i) ≫ b) (fatJoin.map (𝟙 T) (jointLeft i) ≫ r) P)
    (hq : prismFaces l (fatJoin.map (𝟙 M) (jointRight i) ≫ b) (fatJoin.map (𝟙 T) (jointRight i) ≫ r) Q) :
    prismFaces l b r ((prismPushout i T M 2).desc P Q h) := by
  rw [← (prismPushout i T M 2).inl_desc P Q h, prismAlong_faces] at hp
  rw [← (prismPushout i T M 2).inr_desc P Q h, prismAlong_faces] at hq
  exact ⟨(prismPushout i T M 1).hom_ext hp.1 hq.1,
    (prismPushout i T M 1).hom_ext hp.2.1 hq.2.1,
    (prismPushout i T M 1).hom_ext hp.2.2 hq.2.2⟩

end Gluing

open JointArrow

private theorem liftTriangle {V : SmallSimplicialCategory.{u}} {A B C : V}
    {D T : SSet.{u}} (J : simplicialNerveFunctor.obj V ⟶ D)
    (e : CoherentNerveEdge B C) (k : T ⟶ (A ⟶[SSet] B)) :
    fatJoinCylinder _ _ ≫ fatJoin.map (𝟙 T) edgeParameter ≫
      (fatOvercategoryHomEquiv _ _ (coherentLiftClassifier J e (fst _ Δ[0] ≫ k))).val =
    toTriangle (param T 1) (ord T) ≫ coherentCompositionPrism k
      (SSet.const (X := Δ[0]) (coherentNerveEdgeEquiv _ _ e)) ≫ J := by
  rw [fatJoin.cylinder_map_assoc, coherentLiftClassifier, Equiv.apply_symm_apply]
  dsimp only [ArrowExtensionPrism.extension]
  rw [fatJoin.cylinder_desc]
  let h := SSet.const (X := Δ[0]) (coherentNerveEdgeEquiv _ _ e)
  have hn := jointCompositionPrism_natural (V := V) (a := A) (b := B) (c := C)
    (𝟙 _) h k (𝟙 _)
  rw [Category.comp_id, Category.id_comp] at hn
  change _ ≫ _ ≫ compositionPrism (V := V) (A := A) (B := B) (C := C) J h =
    _ ≫ coherentCompositionPrism k h ≫ J
  rw [← hn, compositionPrism, Category.assoc (_ ▷ Δ[2]) (coherentCompositionPrism _ _) J,
    ← Category.assoc, ← Category.assoc, ← Category.assoc (toTriangle _ _)]
  congr 1

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev postFirst := probePostcompose (V := C Z) (A := A)
  (B := universalSource p q i) (C := preBoundaryObj p q) (firstLeg p q i)

private theorem firstPost_eq :
    L.map (jointStrictFirst p q A i (𝟙 _ ≫ jointMapping p q A i)) = postFirst p q A i := by
  have e : jointStrictFirst p q A i (𝟙 _ ≫ jointMapping p q A i) =
      𝟙 _ ≫ strictEnrichedPostcompose A.val (universalLast p q i) := by
    apply jointPost_ext A
    rw [jointStrictFirst, Equiv.apply_symm_apply, jointPost]
    change (sliceSimplicialMappingHomEquiv _ _ _ (𝟙 _ ≫ jointMapping p q A i)).left ≫
      pullback.snd (normalizedSphereEvaluation q i) p = _
    rw [jointMapping_apply, Over.comp_left, Over.comp_left]
    change (_ ≫ (strictSourcePullbackComparison p q i).left) ≫
        pullback.snd (normalizedSphereEvaluation q i) p = _ ≫ (universalLast p q i).left
    rw [Category.assoc, show (strictSourcePullbackComparison p q i).left ≫
        pullback.snd (normalizedSphereEvaluation q i) p = (universalLast p q i).left from
      Over.w (strictSourcePullbackComparison p q i)]
  rw [e, Category.id_comp, liftEnrichedPostcompose (A := A) (U := universalSource p q i)
    (V := preBoundaryObj p q)]

private theorem probeTriangle :
    let T := largeHom A (universalSource p q i)
    fatJoinCylinder _ _ ≫ fatJoin.map (𝟙 T) (jointRight i) ≫ jointProbeCone p q A i J =
      toTriangle (param T 1) (ord T) ≫ coherentCompositionPrism (C := C Z) (a := A)
        (b := preBoundaryObj p q) (c := midBoundaryObj q) (postFirst p q A i) (nextLeg p q) ≫ J := by
  intro T
  rw [jointProbeCone, jointGlue, IsPushout.inr_desc, jointSourceFamily, jointProbe_triangle,
    jointStrictFirst_lift p q A i (𝟙 _), firstPost_eq, fatRestrict_probe]
  exact liftTriangle (V := C Z) (A := A) (B := preBoundaryObj p q) (C := midBoundaryObj q)
    J _ (postFirst p q A i)

private theorem initialTriangle :
    let M := (Δ[0] : SSet.{u+1})
    fatJoinCylinder _ _ ≫ fatJoin.map (𝟙 M) (jointRight i) ≫ jointInitialCone p q i J =
      toTriangle (param M 1) (ord M) ≫ coherentCompositionPrism (C := C Z) (a := universalSource p q i)
        (b := preBoundaryObj p q) (c := midBoundaryObj q) (firstLeg p q i) (nextLeg p q) ≫ J := by
  intro M
  rw [jointInitialCone, jointGlue, IsPushout.inr_desc, jointStart, jointIdentityPoint_apply,
    Category.assoc, jointProbe_triangle, ← Category.assoc, jointLift_parameter, fatRestrict_probe]
  have hh := lastStart p q i
  unfold universalLastFamily at hh
  rw [hh]
  exact liftTriangle (V := C Z) (A := universalSource p q i) (B := preBoundaryObj p q) (C := midBoundaryObj q)
    J _ (firstLeg p q i)

private abbrev arrowParam (T : SSet.{u}) := T ◁ snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})

private abbrev jointArrowPrism :=
  (arrowParam (largeHom A (universalSource p q i)) ▷ Δ[2]) ≫
    arrowPrism (V := C Z) (A := A) (B := universalSource p q i) (C := preBoundaryObj p q)
      (D := midBoundaryObj q) (𝟙 _) (firstLeg p q i) (nextLeg p q) ≫ J

private theorem prismOverlap :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    prismAlong T M (sphereLast i) 2 ≫ jointSpherePrism p q A i J =
      prismAlong T M (stdSimplex.δ (0 : Fin 2)) 2 ≫ jointArrowPrism p q A i J := by
  intro T M
  have h : (T ◁ (M ◁ stdSimplex.δ (0 : Fin 2))) ≫ arrowParam T =
      fst T (M ⊗ M) ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [arrowParam]
      rfl
    · apply stdSimplex_hom_ext_on_vertices
      rintro ⟨t,x,y⟩
      obtain ⟨x,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      obtain ⟨y,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      fin_cases x; fin_cases y; rfl
  rw [prismAlong, jointSpherePrism_last, prismAlong, jointArrowPrism, ← comp_whiskerRight_assoc,
    h, comp_whiskerRight_assoc, ← Category.assoc (ι₁ ▷ _), arrow_upper, Category.assoc]
  rfl

private theorem jointArrowPrism_faces :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    prismFaces (jointConeOf (fixedPointFamily J A (universalSource p q i)))
      (fatJoin.map (𝟙 M) (jointRight i) ≫ jointInitialCone p q i J)
      (fatJoin.map (𝟙 T) (jointRight i) ≫ jointProbeCone p q A i J)
      (jointArrowPrism p q A i J) := by
  intro T M
  unfold jointArrowPrism
  refine ⟨?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _), arrow_start, Category.comp_id,
      jointPoint_cylinder, Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      arrowParam, whiskerLeft_fst, whiskerLeft_fst]
  · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _), arrow_long, Category.id_comp,
      probeTriangle, Category.assoc]
  · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _), arrow_base,
      initialTriangle, Category.assoc]
    rw [← Category.assoc, ← Category.assoc (snd _ _ ▷ _)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, toTriangle, lift_fst]
      rw [← Category.assoc, ← Category.assoc (snd _ _ ▷ _)]
      conv_rhs => rw [← Category.assoc]
      exact congrArg (· ≫ secondParam M) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rfl

/-- Both coherent prisms agree at the common vertex and give the three
prescribed cone faces on the joint diagram. -/
theorem jointPrism_faces :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    prismFaces (jointConeOf (fixedPointFamily J A (universalSource p q i)))
      (jointInitialCone p q i J) (jointProbeCone p q A i J)
      ((prismPushout i T M 2).desc _ _ (prismOverlap p q A i J)) := by
  intro T M
  exact prismGlue i (prismOverlap p q A i J) (jointSpherePrism_faces p q A i J)
    (jointArrowPrism_faces p q A i J)

/-- An extension with both the strict Hom cylinder and the *specified*
joint probe on its opposite face. -/
theorem exists_jointDoubleCone :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    ∃ F : fatJoin T (fatJoin M (jointShape i)) ⟶ D,
      fatJoinInl _ _ ≫ F = SSet.const (chartVertex J A) ∧
      fatJoinInr _ _ ≫ F = jointInitialCone p q i J ∧
      fatJoin.map (𝟙 T) (fatJoinInl _ _) ≫ F =
        jointConeOf (fixedPointFamily J A (universalSource p q i)) ∧
      fatJoin.map (𝟙 T) (fatJoinInr _ _) ≫ F = jointProbeCone p q A i J := by
  intro T M
  let m := stdSimplex.obj₀Equiv.{u+1}.symm (0 : Fin 1)
  obtain ⟨h₂, h₁, h₀⟩ := jointPrism_faces p q A i J
  refine exists_doubleCone_of_prism m ((sphereLast i ≫ jointLeft i).app _ m)
    (SSet.const (chartVertex J A)) (jointConeOf (fixedPointFamily J A (universalSource p q i)))
    (jointInitialCone p q i J) (jointProbeCone p q A i J)
    (jointPoint_apex A J _) (jointProbeCone_apex p q A i J) ?_ ?_ _ h₂ h₁ h₀
  · rw [jointConeOf, (fatOvercategoryHomEquiv _ _ _).property, jointInitialCone_apex]
  · rw [jointProbeCone, jointInitialCone, jointGlue_base, jointGlue_base]

/-- The initial joint test is invertible for every strict probe object. -/
theorem jointLongTest_isIso [D.Quasicategory] (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (jointLongTest p q A i J)) := by
  obtain ⟨F, ha, hb, hs, hl⟩ := exists_jointDoubleCone p q A i J
  let f := (fatOvercategoryHomEquiv _ _).symm ⟨F, hb⟩
  let m := pullback.lift f (stdSimplex.isTerminalObj₀.from _) (show
      f ≫ fatOvercategoryProjection _ = _ ≫ pointClass (chartVertex J A) by
    rw [fatOvercategoryProjection_homEquiv, show f = _ from rfl, Equiv.apply_symm_apply,
      ha, pointClass, SSet.comp_const])
  have h : jointConeOf m = F := by
    rw [jointConeOf, show m = _ from rfl, pullback.lift_fst, show f = _ from rfl, Equiv.apply_symm_apply]
  apply jointLongTest_of_faces p q A i J hJ m
  · rw [h, hs]
  · rw [h]; exact hl

/-- The retained cylinder transfers the joint extension test to the
transported source, at every object of the given chart. -/
theorem jointExtensionMap_isIso_of_retained [D.Quasicategory] (hJ : categoricalEquivalences J)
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
    : IsIso (toKanHomotopyCategory.map (jointExtensionMap e i (jointEnd e i a s) (chartVertex J A))) :=
  (jointExtensionMap_iff_of_retained p q i J e a₀ ha₀ a s G T hg hG hT hG' hT' _).mp
    (jointLongTest_isIso p q A i J hJ)

end

end HigherToposTheory.RelativeHomotopyBoundary
