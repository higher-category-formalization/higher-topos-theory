module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointExtension

/-!
# Double fat cones from coherent composition prisms

HTT Remark 6.5.1.5, p. 660. Construct both faces simultaneously using
the ordinal square of the composition triangle.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MonoidalClosed

section DoubleCone

variable {T K M D : SSet.{u}}

private abbrev packPrism (c : (T ⊗ K) ⊗ Δ[1] ⟶ D) :=
  curry (curry ((β_ (Δ[1] : SSet.{u}) (T ⊗ K)).hom ≫ c))

private theorem packPrism_natural (j : M ⟶ K) (c : (T ⊗ K) ⊗ Δ[1] ⟶ D) :
    j ≫ packPrism c = packPrism (((T ◁ j) ▷ Δ[1]) ≫ c) := by
  rw [packPrism, packPrism, ← curry_natural_left, ← curry_natural_left, ← Category.assoc]
  rfl

private theorem packPrism_injective {c d : (T ⊗ K) ⊗ Δ[1] ⟶ D} (h : packPrism c = packPrism d) :
    c = d := (cancel_epi (β_ _ _).hom).mp (curry_injective (curry_injective h))

private theorem exists_joinCylinder
    (l : (T ⊗ M) ⊗ Δ[1] ⟶ D) (c : (T ⊗ ((M ⊗ K) ⊗ Δ[1])) ⊗ Δ[1] ⟶ D)
    (r : (T ⊗ K) ⊗ Δ[1] ⟶ D)
    (h₀ : ((T ◁ SSet.ι₀) ▷ Δ[1]) ≫ c = ((T ◁ fst M K) ▷ Δ[1]) ≫ l)
    (h₁ : ((T ◁ SSet.ι₁) ▷ Δ[1]) ≫ c = ((T ◁ snd M K) ▷ Δ[1]) ≫ r) :
    ∃ f : (T ⊗ fatJoin M K) ⊗ Δ[1] ⟶ D,
      ((T ◁ fatJoinInl _ _) ▷ Δ[1]) ≫ f = l ∧
      ((T ◁ fatJoinCylinder _ _) ▷ Δ[1]) ≫ f = c ∧
      ((T ◁ fatJoinInr _ _) ▷ Δ[1]) ≫ f = r := by
  let g := fatJoin.desc (packPrism l) (packPrism c) (packPrism r)
    (by rw [packPrism_natural, packPrism_natural, h₀])
    (by rw [packPrism_natural, packPrism_natural, h₁])
  let f := (β_ (Δ[1] : SSet.{u}) (T ⊗ fatJoin M K)).inv ≫ uncurry (uncurry g)
  have h : packPrism f = g := by
    rw [packPrism, show f = _ from rfl, Iso.hom_inv_id_assoc, curry_uncurry, curry_uncurry]
  refine ⟨f, ?_, ?_, ?_⟩ <;> apply packPrism_injective <;>
    rw [← packPrism_natural, h] <;> simp only [g, fatJoin.inl_desc, fatJoin.cylinder_desc, fatJoin.inr_desc]

private theorem joinCylinder_ext (m : M _⦋0⦌) (k : K _⦋0⦌) {a b : T ⊗ fatJoin M K ⟶ D}
    (h : (T ◁ fatJoinCylinder _ _) ≫ a = (T ◁ fatJoinCylinder _ _) ≫ b) : a = b := by
  apply curry_injective
  apply fatJoin.hom_ext_of_cylinder m k
  rw [← curry_natural_left, ← curry_natural_left, h]

private abbrev squareParam (T B : SSet.{u}) :=
  arrowPrismCoordinates (𝟙 (T ⊗ B))

private theorem squareParam_at (T B : SSet.{u}) (j : Fin 2) :
    ((T ◁ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j))) ▷ Δ[1]) ≫ squareParam T B =
      (T ⊗ B) ◁ stdSimplex.δ (if j = 0 then (2 : Fin 3) else 1) := by
  rw [squareParam, arrowPrismCoordinates]
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst]; simp
  · rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd, ← arrowOrdinal_at,
      ← Category.assoc (snd _ _)]
    congr 1

private theorem squareParam_start (T B : SSet.{u}) :
    SSet.ι₀ ≫ squareParam T B =
      lift (fst _ _) (snd T (B ⊗ Δ[1]) ≫ fst _ _) ≫ SSet.ι₀ ≫
        ((T ⊗ B) ◁ stdSimplex.δ (2 : Fin 3)) := by
  rw [squareParam, arrowPrismCoordinates_zero, Category.id_comp]
  congr 1

private theorem squareParam_end (T B : SSet.{u}) :
    SSet.ι₁ ≫ squareParam T B = (α_ T B (Δ[1] : SSet.{u})).inv ≫
        ((T ⊗ B) ◁ stdSimplex.δ (0 : Fin 3)) := by
  rw [squareParam, arrowPrismCoordinates_one, Category.comp_id]
  rfl

/-- Fill a nested fat cone with *specified* short and opposite faces. The
composition prism varies jointly in the probe and both base parameters. -/
theorem exists_doubleCone_of_prism (m : M _⦋0⦌) (k : K _⦋0⦌)
    (a : T ⟶ D) (l : fatJoin T M ⟶ D) (b : fatJoin M K ⟶ D) (r : fatJoin T K ⟶ D)
    (hl : fatJoinInl _ _ ≫ l = a) (hr : fatJoinInl _ _ ≫ r = a)
    (hl' : fatJoinInr _ _ ≫ l = fatJoinInl _ _ ≫ b)
    (hr' : fatJoinInr _ _ ≫ r = fatJoinInr _ _ ≫ b)
    (P : (T ⊗ (M ⊗ K)) ⊗ Δ[2] ⟶ D)
    (h₂ : ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P =
      ((T ◁ fst M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ l)
    (h₁ : ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P =
      ((T ◁ snd M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ r)
    (h₀ : ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
      (snd T (M ⊗ K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ b) :
    ∃ F : fatJoin T (fatJoin M K) ⟶ D,
      fatJoinInl _ _ ≫ F = a ∧ fatJoinInr _ _ ≫ F = b ∧
      fatJoin.map (𝟙 T) (fatJoinInl _ _) ≫ F = l ∧
      fatJoin.map (𝟙 T) (fatJoinInr _ _) ≫ F = r := by
  obtain ⟨f, lf, cf, rf⟩ := exists_joinCylinder (fatJoinCylinder _ _ ≫ l)
    (squareParam T (M ⊗ K) ≫ P) (fatJoinCylinder _ _ ≫ r)
    (by rw [← Category.assoc, show ((T ◁ SSet.ι₀) ▷ Δ[1]) ≫ squareParam T (M ⊗ K) = _
          from squareParam_at T (M ⊗ K) 0]; exact h₂)
    (by rw [← Category.assoc, show ((T ◁ SSet.ι₁) ▷ Δ[1]) ≫ squareParam T (M ⊗ K) = _
          from squareParam_at T (M ⊗ K) 1]; exact h₁)
  have f₀ : SSet.ι₀ ≫ f = fst _ _ ≫ a := by
    apply joinCylinder_ext m k
    rw [← SSet.ι₀_comp_assoc, cf, ← Category.assoc, squareParam_start, Category.assoc,
      Category.assoc, h₂, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc, hl,
      whiskerLeft_fst_assoc, whiskerLeft_fst_assoc, lift_fst_assoc]
  have f₁ : SSet.ι₁ ≫ f = snd _ _ ≫ b := by
    apply joinCylinder_ext m k
    rw [← SSet.ι₁_comp_assoc, cf, ← Category.assoc, squareParam_end, Category.assoc, h₀,
      whiskerLeft_snd_assoc]
    rfl
  refine ⟨fatJoin.desc a f b f₀ f₁, fatJoin.inl_desc .., fatJoin.inr_desc .., ?_, ?_⟩
  · apply fatJoin.hom_ext
    · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, Category.id_comp, hl]
    · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, id_tensorHom, lf]
    · rw [fatJoin.inr_map_assoc, fatJoin.inr_desc, hl']
  · apply fatJoin.hom_ext
    · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, Category.id_comp, hr]
    · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc, id_tensorHom, rf]
    · rw [fatJoin.inr_map_assoc, fatJoin.inr_desc, hr']

end DoubleCone

section Sphere

open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen
open scoped SimplicialUnstraightening

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)
private abbrev jointSphereStart :=
  (pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i+1))
    (strictSphereEnriched p q (universalSource p q i) i (fst _ (Δ[0] : SSet.{u})) rfl)
private abbrev jointSphereProbe :=
  let v := sliceSimplicialMappingHomEquiv A.val (universalSource p q i).val _ (𝟙 _)
  liftEnrichedFamily (equatorUniverseIso (i+1)) (strictSphereEnriched p q A i v.left (Over.w v))

set_option maxHeartbeats 1400000 in
/-- Precomposition of the strict identity sphere family with the whole
enriched Hom, including the change of universe on both parameters. -/
theorem jointSphere_comp :
    ((𝟙 (largeHom A (universalSource p q i)) ⊗ₘ jointSphereStart p q i) ≫
        eComp SSet.{u+1} (C := C Z) A (universalSource p q i) (midBoundaryObj q)) =
      (largeHom A (universalSource p q i) ◁ snd _ _) ≫ jointSphereProbe p q A i := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨f₀⟩, z, k⟩
  let B := universalSource p q i
  let f : (sliceEnrichedMapping A.val B.val).obj n := f₀
  let v := sliceSimplicialMappingHomEquiv A.val B.val _ (𝟙 _)
  let w := (pointRelabel.app n z).down
  let s := ((equatorUniverseIso (i+1)).inv.app n k).down
  let g := strictSphereEnriched p q B i (fst _ (Δ[0] : SSet.{u})) rfl
  let h := strictSphereEnriched p q A i v.left (Over.w v)
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (eComp SSet.{u} A.val B.val (midBoundaryObj q).val)).app n
      (ULift.up f, (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫ L.map g).app n
        (ULift.up w, ULift.up s)) =
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫ L.map h).app n (ULift.up f, ULift.up s)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  apply ULift.ext
  apply Subtype.ext
  change (SliceParameterizedMap.comp f ((strictSphereEnriched p q B i (fst _ (Δ[0] : SSet.{u})) rfl).app n (w,s))).val = _
  change _ = ((strictSphereEnriched p q A i v.left (Over.w v)).app n (f,s)).val
  dsimp only [SliceParameterizedMap.comp]
  have hf : f.val = (A.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left := by
    simpa only [v, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app A.val B.val v f)
  unfold strictSphereEnriched strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app, hf]
  rfl

private theorem jointPoint_cylinder (B : KanSlice Z) :
    fatJoinCylinder _ _ ≫ jointConeOf (fixedPointFamily J A B) =
      (fst (largeHom A B) (Δ[0] : SSet.{u+1}) ▷ Δ[1]) ≫ coherentHomCylinder (C := C Z) A B ≫ J := by
  apply (cancel_epi (fatOverFiberReorder (Δ[0] : SSet.{u+1}) (largeHom A B)).hom).mp
  rw [jointConeOf, ← constantFatOverFiberIso_cylinder, fixedPointFamily, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, uncurry_curry]
  apply (cancel_epi (β_ ((Δ[0] : SSet.{u+1}) ⊗ largeHom A B) (Δ[1] : SSet.{u+1})).hom).mp
  change cylinderFamilyPrism (_ ≫ strictChartMappingCylinder J A B) = _
  rw [cylinderFamilyPrism_precomp, strictChartMappingCylinder_prism]
  dsimp only [fatOverFiberReorder, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  rw [Category.assoc, SymmetricCategory.symmetry_assoc, tensorHom_id, ← comp_whiskerRight_assoc,
    braiding_hom_fst]

private abbrev jointProbeCone :=
  jointGlue (jointChartEdge p q J) i (jointSourceFamily p q A i J)

private theorem jointInitialCone_sphere :
    fatJoin.map (𝟙 _) (jointLeft i) ≫ jointInitialCone p q i J =
      coherentFamilyCone (A := universalSource p q i) (C := midBoundaryObj q) J
        (jointSphereStart p q i) := by
  rw [jointInitialCone, jointGlue, IsPushout.inl_desc, jointStart, jointIdentityPoint_apply,
    Category.assoc, jointProbe, Category.assoc, fatSourcePair, pullback.lift_fst,
    coherentHemisphereSource, pullback.lift_fst, jointFamily_parameter,
    coherentFamilyClassifier, Equiv.apply_symm_apply]

private theorem jointProbeCone_sphere :
    fatJoin.map (𝟙 _) (jointLeft i) ≫ jointProbeCone p q A i J =
      coherentFamilyCone (A := A) (C := midBoundaryObj q) J (jointSphereProbe p q A i) := by
  rw [jointProbeCone, jointGlue, IsPushout.inl_desc, jointSourceFamily, jointProbe,
    Category.assoc, fatSourcePair, pullback.lift_fst, coherentHemisphereSource,
    pullback.lift_fst]
  change (fatOvercategoryHomEquiv _ _ (coherentFamilyClassifier (A := A) (C := midBoundaryObj q) J
    (jointSphereProbe p q A i))).val = _
  rw [coherentFamilyClassifier, Equiv.apply_symm_apply]

private abbrev jointSpherePrism :=
  coherentCompositionPrism (C := C Z) (a := A) (b := universalSource p q i) (c := midBoundaryObj q)
    (𝟙 _) (jointSphereStart p q i) ≫ J

set_option maxHeartbeats 1400000 in
/-- The three exact faces on the sphere part of the joint shape. In
particular, the long edge is the restriction of the prescribed cone. -/
theorem jointSpherePrism_faces :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    let K := Sphere.{u+1} i
    let P := jointSpherePrism p q A i J
    ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P =
      ((T ◁ fst M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫ jointConeOf
        (fixedPointFamily J A (universalSource p q i)) ∧
    ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P =
      ((T ◁ snd M K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫
        fatJoin.map (𝟙 T) (jointLeft i) ≫ jointProbeCone p q A i J ∧
    ((T ⊗ (M ⊗ K)) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
      (snd T (M ⊗ K) ▷ Δ[1]) ≫ fatJoinCylinder _ _ ≫
        fatJoin.map (𝟙 M) (jointLeft i) ≫ jointInitialCone p q i J := by
  dsimp only [jointSpherePrism]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, coherentCompositionPrism_first, Category.comp_id, Category.assoc,
      jointPoint_cylinder, ← comp_whiskerRight_assoc, whiskerLeft_fst]
  · rw [← Category.assoc, coherentCompositionPrism_long, jointSphere_comp, jointProbeCone_sphere]
    dsimp only [coherentFamilyCone]
    rw [fatJoin.cylinder_desc, comp_whiskerRight_assoc, Category.assoc, Category.assoc]
  · rw [← Category.assoc, coherentCompositionPrism_second, jointInitialCone_sphere]
    dsimp only [coherentFamilyCone]
    rw [fatJoin.cylinder_desc, comp_whiskerRight_assoc, Category.assoc, Category.assoc]

private theorem jointPoint_apex (B : KanSlice Z) :
    fatJoinInl _ _ ≫ jointConeOf (fixedPointFamily J A B) = SSet.const (chartVertex J A) := by
  rw [jointConeOf, ← fatOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
    SSet.comp_const, SSet.comp_const]

private theorem jointProbeCone_apex :
    fatJoinInl _ _ ≫ jointProbeCone p q A i J = SSet.const (chartVertex J A) := by
  rw [← Category.id_comp (fatJoinInl _ _), ← fatJoin.inl_map (𝟙 _) (jointLeft i),
    Category.assoc, jointProbeCone_sphere]
  dsimp only [coherentFamilyCone]
  rw [fatJoin.inl_desc]

set_option maxHeartbeats 1200000 in
/-- The extension on the entire sphere has the specified opposite face,
not merely the specified apex. -/
theorem exists_jointSphereDoubleCone :
    let T := largeHom A (universalSource p q i)
    let M := (Δ[0] : SSet.{u+1})
    let K := Sphere.{u+1} i
    ∃ F : fatJoin T (fatJoin M K) ⟶ D,
      fatJoinInl _ _ ≫ F = SSet.const (chartVertex J A) ∧
      fatJoinInr _ _ ≫ F = fatJoin.map (𝟙 M) (jointLeft i) ≫ jointInitialCone p q i J ∧
      fatJoin.map (𝟙 T) (fatJoinInl _ _) ≫ F =
        jointConeOf (fixedPointFamily J A (universalSource p q i)) ∧
      fatJoin.map (𝟙 T) (fatJoinInr _ _) ≫ F =
        fatJoin.map (𝟙 T) (jointLeft i) ≫ jointProbeCone p q A i J := by
  intro T M K
  let m := stdSimplex.obj₀Equiv.{u+1}.symm (0 : Fin 1)
  obtain ⟨h₂, h₁, h₀⟩ := jointSpherePrism_faces p q A i J
  refine exists_doubleCone_of_prism m ((sphereLast i).app _ m) (SSet.const (chartVertex J A))
    (jointConeOf (fixedPointFamily J A (universalSource p q i)))
    (fatJoin.map (𝟙 M) (jointLeft i) ≫ jointInitialCone p q i J)
    (fatJoin.map (𝟙 T) (jointLeft i) ≫ jointProbeCone p q A i J)
    (jointPoint_apex A J _) ?_ ?_ ?_ (jointSpherePrism p q A i J) h₂ h₁ h₀
  · rw [fatJoin.inl_map_assoc, Category.id_comp, jointProbeCone_apex]
  · rw [jointConeOf, (fatOvercategoryHomEquiv _ _ _).property, fatJoin.inl_map_assoc,
      Category.id_comp, jointInitialCone_apex]
  · rw [fatJoin.inr_map_assoc, fatJoin.inr_map_assoc, jointProbeCone, jointInitialCone,
      jointGlue_base, jointGlue_base]

end Sphere

end

end HigherToposTheory.RelativeHomotopyBoundary
