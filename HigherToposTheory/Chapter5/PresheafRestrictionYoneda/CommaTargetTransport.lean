module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaCone
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter2.RightMappingSpaces
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌)

private abbrev imagePoint := printedYonedaEvaluationVertex (imageVertex f x)
private abbrev targetPoint := printedYonedaEvaluationVertex d

private abbrev imageFiberProjection : strictCommaFiber f x d ⟶
    simplicialOvercategory (SSet.const (targetPoint d) : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
  pullback.snd ((SSet.const (printedYonedaEvaluationVertex x) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ oppositeLift f) (targetOver d)

private theorem pullbackEqIso_comp_fst {U V S : SSet.{u}} (p : U ⟶ S)
    {g h : V ⟶ S} (e : g = h) :
    (eqToIso (congrArg (fun k : V ⟶ S ↦ pullback p k) e)).hom ≫ pullback.fst p h =
      pullback.fst p g := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
theorem commaImageFiberIso_projection :
    (commaImageFiberIso f x d).hom ≫ pullback.fst (targetOver d) (SSet.const (imagePoint f x) : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      imageFiberProjection f x d := by
  rw [commaImageFiberIso, Iso.trans_hom, Category.assoc]
  rw [pullbackEqIso_comp_fst (e := (SSet.const_comp _ _).trans
    (congrArg SSet.const (imageEvaluationVertex f x)))]
  exact pullbackSymmetry_hom_comp_fst _ _

private abbrev inputToComma : strictCommaFiber f x d ⟶ originalComma f d :=
  commaIdentityInclusion f x d ≫ printedYonedaCommaBase f x d ≫
    pullback.snd pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x)

set_option backward.isDefEq.respectTransparency false in
theorem inputToComma_target :
    inputToComma f x d ≫ pullback.snd (oppositeLift f) (targetOver d) = imageFiberProjection f x d := by
  let p := targetOver d
  let e := (Over.pullback p).mapIso (strictSliceOverIso f x)
  let m := (Over.pullback p).map (printedYonedaStrictOver f x)
  have hi : (classifiedCommaIso f x d).hom ≫
        pullback.snd pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x) ≫
        pullback.snd (oppositeLift f) p =
      pullback.snd (classifierProjection x ≫ oppositeLift f) p := by
    rw [← Category.assoc]
    unfold classifiedCommaIso
    rw [pullback.lift_snd, pullback.lift_snd]
  change commaIdentityInclusion f x d ≫
    (e.hom.left ≫ m.left ≫ (classifiedCommaIso f x d).hom) ≫
      pullback.snd pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x) ≫
      pullback.snd (oppositeLift f) p = _
  simp only [Category.assoc]
  rw [hi]
  have hm : m.left ≫ pullback.snd (classifierProjection x ≫ oppositeLift f) p =
      pullback.snd (printedYonedaStrictProjection x ≫ oppositeLift f) p := Over.w m
  have he : e.hom.left ≫ pullback.snd (printedYonedaStrictProjection x ≫ oppositeLift f) p =
      pullback.snd ((joinExtensionsProjection (SSet.const (printedYonedaEvaluationVertex x))) ≫ oppositeLift f) p :=
    Over.w e.hom
  rw [hm, he, representableCommaIdentityInclusion_snd]

set_option backward.isDefEq.respectTransparency false in
/-- On the literal image fiber, the original second short face is the
right mapping cylinder followed by evaluation of the target representable. -/
theorem printedCommaShortTarget_imageFiber :
    (inputToComma f x d ▷ I) ≫ printedCommaShortTarget f x d =
      cylinderFamilyPrism ((commaImageFiberIso f x d).hom ≫
        rightMappingSpaceCylinderInclusion (imagePoint f x) (targetPoint d)) ≫
        printedYonedaPresheaf (imageVertex f x) := by
  let j := pullback.snd (oppositeLift f) (targetOver d)
  have ht : printedCommaShortTarget f x d =
      (j ▷ I) ≫ pointOvercategoryArrowPrism (targetPoint d) ≫ printedYonedaPresheaf (imageVertex f x) := by
    rw [← Category.assoc, pointOvercategoryArrowPrism_probe]
    rfl
  rw [ht, ← MonoidalCategory.comp_whiskerRight_assoc, inputToComma_target,
    ← commaImageFiberIso_projection]
  rw [← Category.assoc, pointOvercategoryArrowPrism_rightMapping]

private abbrev P₀ := (Δ[0] : SSet.{v})
private abbrev J := (Δ[1] : SSet.{v})
private abbrev sharedSlice {C : SSet.{v}} (z : C _⦋0⦌) :=
  (joinExtensionsArrow P₀ ⋙ Arrow.leftFunc).obj (Under.mk (SSet.const (X := P₀) z))

private abbrev sharedIdentity {T C : SSet.{v}} (z : C _⦋0⦌) : T ⟶ sharedSlice z :=
  SSet.const (pointUndercategoryIdentity z)

set_option backward.isDefEq.respectTransparency false in
private theorem sharedIdentity_arrow {C : SSet.{v}} (z : C _⦋0⦌) :
    (fixedSourceArrowsHomEquiv z (sharedIdentity (T := P₀) z ≫
      pointUndercategoryToFixedSourceArrows z)).val = SSet.const z := by
  rw [pointUndercategoryToFixedSourceArrows_computation]
  let p := Under.mk (SSet.const (X := P₀) z)
  let E := (simplicialJoinUnderLeftAdjunction P₀).homEquiv P₀ p
  let g : P₀ ⟶ (joinExtensionsArrow P₀ ⋙ Arrow.leftFunc).obj p := sharedIdentity z
  let a := E.symm g
  have ha := simplicialJoinUnderLeft_homEquiv_app_right a (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 P₀))
  rw [show E a = g from E.apply_symm_apply _, Equiv.symm_apply_apply] at ha
  have hg : g.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P₀)) = pointUndercategoryIdentity z := by
    have h := SSet.yonedaEquiv_comp (𝟙 P₀) g
    rw [Category.id_comp] at h
    rw [← h]
    exact SSet.yonedaEquiv_const _
  have he := (congrArg Under.Hom.right hg).symm.trans ha
  change SSet.const z = simplicialJoinBifunctor.map (𝟙 (P₀, P₀)) ≫ a.right at he
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at he
  change _ ≫ a.right = _
  rw [← he, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem sharedIdentity_arrow_family {T C : SSet.{v}} (z : C _⦋0⦌) :
    (fixedSourceArrowsHomEquiv z (sharedIdentity (T := T) z ≫
      pointUndercategoryToFixedSourceArrows z)).val = SSet.const z := by
  let t := stdSimplex.isTerminalObj₀.from T
  change (fixedSourceArrowsHomEquiv z (SSet.const (pointUndercategoryIdentity z) ≫
    pointUndercategoryToFixedSourceArrows z)).val = _
  rw [← SSet.comp_const t (pointUndercategoryIdentity z), Category.assoc,
    fixedSourceArrowsHomEquiv_naturality, sharedIdentity_arrow, SSet.comp_const]

private def identityCylinder (T : SSet.{v}) {C : SSet.{v}} (z : C _⦋0⦌) :
    T ⟶ cylinderMappingFiber z z :=
  (cylinderMappingFiberHomEquiv z z).symm ⟨SSet.const z, SSet.comp_const _ _, SSet.comp_const _ _⟩

private theorem identityCylinder_val (T : SSet.{v}) {C : SSet.{v}} (z : C _⦋0⦌) :
    (cylinderMappingFiberHomEquiv z z (identityCylinder T z)).val = SSet.const z := by
  rw [identityCylinder, Equiv.apply_symm_apply]

private theorem identityCylinder_prism (T : SSet.{v}) {C : SSet.{v}} (z : C _⦋0⦌) :
    cylinderFamilyPrism (identityCylinder T z) = SSet.const z := by
  rw [cylinderFamilyPrism, identityCylinder_val, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem sharedIdentity_fixedSource {T C : SSet.{v}} (z : C _⦋0⦌) :
    sharedIdentity (T := T) z ≫ pointUndercategoryToFixedSourceArrows z =
      identityCylinder T z ≫ cylinderToFixedSource z z := by
  apply (fixedSourceArrowsHomEquiv z).injective
  apply Subtype.ext
  rw [sharedIdentity_arrow_family, cylinderToFixedSource_probe, identityCylinder_val]

private def identityCylinderTriangle {T C : SSet.{v}} {z w : C _⦋0⦌}
    (b : T ⟶ cylinderMappingFiber z w) :
    CylinderFamilyTriangle (identityCylinder T z) b b where
  triangle := (T ◁ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ cylinderFamilyPrism b
  edge₀₁ := by
    rw [identityCylinder_prism, ← whiskerLeft_comp_assoc]
    change (T ◁ (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map _)) ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp]
    have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
      exact SimplexCategory.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
    rw [h, CategoryTheory.Functor.map_comp, whiskerLeft_comp_assoc]
    change (T ◁ stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) ≫
      (T ◁ stdSimplex.δ (1 : Fin 2)) ≫ cylinderFamilyPrism b = _
    have he : T ◁ stdSimplex.δ (1 : Fin 2) =
        fst T P₀ ≫ (SSet.ι₀ : T ⟶ T ⊗ J) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
        rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [he, Category.assoc, cylinderFamilyPrism_zero, SSet.comp_const, SSet.comp_const]
  edge₁₂ := by
    rw [← whiskerLeft_comp_assoc]
    change (T ◁ (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map _)) ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_self' (by rfl),
      CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp]
  edge₀₂ := by
    rw [← whiskerLeft_comp_assoc]
    change (T ◁ (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map _)) ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_succ' (by rfl),
      CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp]

private abbrev sharedProjection {C : SSet.{v}} (z : C _⦋0⦌) :=
  joinExtensionsProjection (SSet.const (X := P₀) z)

set_option backward.isDefEq.respectTransparency false in
private theorem leftCylinderToFixedSource {T C : SSet.{v}} {z w : C _⦋0⦌}
    (t : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace z w) :
    (t ≫ leftMappingSpaceToCylinderFiber z w) ≫ cylinderToFixedSource z w =
      t ≫ pullback.fst (sharedProjection z) (SSet.const (X := P₀) w) ≫
        pointUndercategoryToFixedSourceArrows z := by
  rw [Category.assoc, ← pointUndercategoryToFixedSourceArrowsFiber_comp_iso,
    cylinderToFixedSource]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h : pointUndercategoryToFixedSourceArrowsFiber z w ≫
      pullback.fst (fixedSourceArrowsTarget z) (SSet.const (X := P₀) w) =
        pullback.fst (sharedProjection z) (SSet.const (X := P₀) w) ≫
          pointUndercategoryToFixedSourceArrows z := pullback.lift_fst _ _ _
  rw [h]

set_option backward.isDefEq.respectTransparency false in
theorem exists_targetSliceTransport {T C : SSet.{v}} [C.Quasicategory] {z w : C _⦋0⦌}
    (b : T ⟶ cylinderMappingFiber z w) :
    ∃ (l : T ⊗ J ⟶ sharedSlice z)
      (t : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace z w),
      l ≫ sharedProjection z = cylinderFamilyPrism b ∧
      SSet.ι₀ ≫ l = sharedIdentity z ∧
      SSet.ι₁ ≫ l = t ≫ pullback.fst (sharedProjection z) (SSet.const (X := P₀) w) ∧
      Nonempty (SSet.Homotopy (t ≫ leftMappingSpaceToCylinderFiber z w) b) := by
  let q := sharedProjection z
  let g := cylinderFamilyPrism b
  let s : T ⟶ sharedSlice z := sharedIdentity z
  have hs : s ≫ q = SSet.ι₀ ≫ g := by
    rw [cylinderFamilyPrism_zero]
    change SSet.const (pointUndercategoryIdentity z) ≫ q = _
    rw [SSet.const_comp]
    exact congrArg SSet.const (joinExtensionsProjection_app_identity z)
  let sq : CommSq s SSet.ι₀ q g := ⟨hs⟩
  obtain ⟨L⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint T q
    (leftFibrations_joinExtensionsProjection _)).sq_hasLift sq).exists_lift
  let t : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace z w :=
    pullback.lift (SSet.ι₁ ≫ L.l) (stdSimplex.isTerminalObj₀.from T) (by
      rw [Category.assoc, L.fac_right, cylinderFamilyPrism_one, SSet.comp_const])
  have ht : SSet.ι₁ ≫ L.l =
      t ≫ pullback.fst q (SSet.const (X := P₀) w) := (pullback.lift_fst _ _ _).symm
  refine ⟨L.l, t, L.fac_right, L.fac_left, ht, ?_⟩
  let h := pointUndercategoryToFixedSourceArrows z
  apply (identityCylinderTriangle b).homotopy_endpoint (L.l ≫ h)
    (s := identityCylinder T z) (t := t ≫ leftMappingSpaceToCylinderFiber z w)
  · rw [Category.assoc, pointUndercategoryToFixedSourceArrows_target, L.fac_right]
  · rw [← Category.assoc, L.fac_left]
    exact sharedIdentity_fixedSource z
  · rw [← Category.assoc, ht, leftCylinderToFixedSource, Category.assoc]
  · exact simplicialHomotopyOfCylinder (fst T J ≫ identityCylinder T z)
      (by rw [SSet.ι₀_fst_assoc]) (by rw [SSet.ι₁_fst_assoc])

private abbrev targetClassifierPoint {C : SSet.{u}} (z : C _⦋0⦌) :=
  printedYonedaStrictIdentity z ≫ printedYonedaStrictToPullback z ≫
    pullback.fst pointedSpacesProjection (printedYonedaPresheaf z)

private abbrev apexProjection {C : SSet.{u}} (z w : C _⦋0⦌) :
    targetPointedFiber z w ⟶ simplicialUndercategory onePointSpaceVertex :=
  pullback.snd (SSet.const (X := P₀)
    ((printedYonedaPresheaf z).app (op ⦋0⦌) (printedYonedaEvaluationVertex w))) pointedSpacesProjection

private theorem pullbackEqIso_comp_snd {U V S : SSet.{v}} {g h : U ⟶ S}
    (p : V ⟶ S) (e : g = h) :
    (eqToIso (congrArg (fun k : U ⟶ S ↦ pullback k p) e)).hom ≫ pullback.snd h p =
      pullback.snd g p := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem classifierFiberIso_pointed {C : SSet.{u}} (z w : C _⦋0⦌) :
    (classifierFiberIso z w).hom ≫ apexProjection z w =
      pullback.fst (classifierProjection z) (SSet.const (X := P₀) (printedYonedaEvaluationVertex w)) ≫
        pullback.fst pointedSpacesProjection (printedYonedaPresheaf z) := by
  unfold classifierFiberIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [pullbackEqIso_comp_snd _ (SSet.const_comp _ _), pullbackSymmetry_hom_comp_snd]
  exact pullbackLeftPullbackSndIso_hom_fst _ _ _

private abbrev commaGeometricFiberVia
    (g : cylinderMappingFiber (imagePoint f x) (targetPoint d) ⟶
      LeanFormalizations.Quasicategories.leftMappingSpace (imagePoint f x) (targetPoint d)) :
    strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d :=
  (commaImageFiberIso f x d).hom ≫ rightMappingSpaceCylinderInclusion (imagePoint f x) (targetPoint d) ≫
    g ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (imagePoint f x) (targetPoint d)).inv ≫
    strictSliceFiberMap (imageVertex f x) d ≫ (classifierFiberIso (imageVertex f x) d).hom

private abbrev AgreesWithCommaGeometricFiber
    (a : strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d) : Prop :=
  ∀ g : cylinderMappingFiber (imagePoint f x) (targetPoint d) ⟶
      LeanFormalizations.Quasicategories.leftMappingSpace (imagePoint f x) (targetPoint d),
    Nonempty (SSet.Homotopy (g ≫ leftMappingSpaceToCylinderFiber (imagePoint f x) (targetPoint d)) (𝟙 _)) →
    toKanHomotopyCategory.map a = toKanHomotopyCategory.map (commaGeometricFiberVia f x d g)

set_option backward.isDefEq.respectTransparency false in
/-- Transport over the prescribed second short face from the target
strict classifier point has a geometric weak equivalence at its endpoint. -/
theorem exists_geometric_printedCommaShortTarget [B.Quasicategory] :
    ∃ (l : strictCommaFiber f x d ⊗ I ⟶ simplicialUndercategory onePointSpaceVertex)
      (a : strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d),
      l ≫ pointedSpacesProjection = (inputToComma f x d ▷ I) ≫ printedCommaShortTarget f x d ∧
      SSet.ι₀ ≫ l = stdSimplex.isTerminalObj₀.from _ ≫ targetClassifierPoint (imageVertex f x) ∧
      SSet.ι₁ ≫ l = a ≫ apexProjection (imageVertex f x) d ∧
      simplicialGeometricWeakEquivalences a ∧ AgreesWithCommaGeometricFiber f x d a := by
  let : B.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj B.op).Quasicategory :=
    (quasicategory_ulift_iff B.op).2 inferInstance
  let z := imagePoint f x
  let w := targetPoint d
  let b := (commaImageFiberIso f x d).hom ≫ rightMappingSpaceCylinderInclusion z w
  obtain ⟨l, t, hl, h₀, h₁, ⟨H⟩⟩ := exists_targetSliceTransport b
  let e := simplicialUndercategoryIsoShared (SSet.const (X := P₀) z)
  let F := simplicialUndercategoryPointFiberIsoLeftMappingSpace z w
  let p := pullback.fst pointedSpacesProjection (printedYonedaPresheaf (imageVertex f x))
  let m := printedYonedaStrictToPullback (imageVertex f x)
  let a := t ≫ F.inv ≫ strictSliceFiberMap (imageVertex f x) d ≫ (classifierFiberIso (imageVertex f x) d).hom
  have map_homotopy {X Y : SSet.{u + 1}} {r s : X ⟶ Y} (hh : SSet.Homotopy r s) :
      toKanHomotopyCategory.map r = toKanHomotopyCategory.map s :=
    map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
      (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h) hh
  have h : toKanHomotopyCategory.map (t ≫ leftMappingSpaceToCylinderFiber z w) =
      toKanHomotopyCategory.map b := map_homotopy H
  have hLeft : simplicialGeometricWeakEquivalences (leftMappingSpaceToCylinderFiber z w) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber z w)
  have ht : simplicialGeometricWeakEquivalences t := by
    have hb : simplicialGeometricWeakEquivalences b :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion z w))
    let W := simplicialGeometricWeakEquivalences.{u + 1}
    let : W.HasTwoOutOfThreeProperty := by
      change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    apply W.of_postcomp t (leftMappingSpaceToCylinderFiber z w) hLeft
    change simplicialGeometricWeakEquivalences (t ≫ leftMappingSpaceToCylinderFiber z w)
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    change IsIso (toKanHomotopyCategory.map (t ≫ leftMappingSpaceToCylinderFiber z w))
    rw [h]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms] at hb
    exact hb
  refine ⟨l ≫ e.inv ≫ m ≫ p, a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [printedCommaShortTarget_imageFiber]
    change (l ≫ e.inv ≫ m ≫ p) ≫ pointedSpacesProjection = cylinderFamilyPrism b ≫ _
    simp only [Category.assoc]
    rw [pullback.condition]
    have hmp : m ≫ classifierProjection (imageVertex f x) = printedYonedaStrictProjection (imageVertex f x) :=
      printedYonedaStrictToPullback_projection _
    have hep : e.inv ≫ printedYonedaStrictProjection (imageVertex f x) = sharedProjection z := by
      change e.inv ≫ simplicialUndercategoryProjection (SSet.const (X := P₀) z) = _
      rw [← simplicialUndercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hmp, reassoc_of% hep, ← Category.assoc l, hl]
  · rw [← Category.assoc, h₀]
    change SSet.const (pointUndercategoryIdentity z) ≫ e.inv ≫ m ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (pointUndercategoryIdentity z) ≫ e.inv ≫ m ≫ p
    rw [← Category.assoc (stdSimplex.isTerminalObj₀.from _), SSet.comp_const]
  · rw [← Category.assoc, h₁]
    simp only [a, Category.assoc, classifierFiberIso_pointed]
    have hh : strictSliceFiberMap (imageVertex f x) d ≫
        pullback.fst (classifierProjection (imageVertex f x)) (SSet.const (X := P₀) w) =
        pullback.fst (printedYonedaStrictProjection (imageVertex f x)) (SSet.const (X := P₀) w) ≫ m :=
      pullback.lift_fst _ _ _
    rw [reassoc_of% hh]
    have hF : F.inv ≫ pullback.fst (printedYonedaStrictProjection (imageVertex f x)) (SSet.const (X := P₀) w) =
        pullback.fst (sharedProjection z) (SSet.const (X := P₀) w) ≫ e.inv := by
      apply (cancel_mono e.hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hF]
  · exact simplicialGeometricWeakEquivalences.comp_mem _ _ ht
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (geometric_strictSliceFiberMap (imageVertex f x) d) (MorphismProperty.of_isIso _ _)))

  · rintro g ⟨Hg⟩
    let L := leftMappingSpaceToCylinderFiber z w
    have hL : IsIso (toKanHomotopyCategory.map L) := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms] at hLeft
      exact hLeft
    have heq : toKanHomotopyCategory.map t = toKanHomotopyCategory.map (b ≫ g) := by
      apply (cancel_mono (toKanHomotopyCategory.map L)).1
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h,
        Category.assoc, toKanHomotopyCategory.map_comp b, map_homotopy Hg,
        CategoryTheory.Functor.map_id, Category.comp_id]
    let Q := F.inv ≫ strictSliceFiberMap (imageVertex f x) d ≫ (classifierFiberIso (imageVertex f x) d).hom
    have hc : b ≫ g ≫ Q =
        (commaImageFiberIso f x d).hom ≫ rightMappingSpaceCylinderInclusion z w ≫ g ≫ Q :=
      Category.assoc _ _ _
    change toKanHomotopyCategory.map (t ≫ Q) =
      toKanHomotopyCategory.map ((commaImageFiberIso f x d).hom ≫
        rightMappingSpaceCylinderInclusion z w ≫ g ≫ Q)
    rw [← hc, ← Category.assoc b, toKanHomotopyCategory.map_comp t, heq,
      toKanHomotopyCategory.map_comp (b ≫ g)]

set_option backward.isDefEq.respectTransparency false in
private theorem inputToComma_source :
    inputToComma f x d ≫ commaProjection f d = SSet.const (printedYonedaEvaluationVertex x) := by
  let p := targetOver d
  let e := (Over.pullback p).mapIso (strictSliceOverIso f x)
  let m := (Over.pullback p).map (printedYonedaStrictOver f x)
  let j := pullback.fst (classifierProjection x ≫ oppositeLift f) p
  let j' := pullback.fst (printedYonedaStrictProjection x ≫ oppositeLift f) p
  let q := joinExtensionsProjection (SSet.const (X := P₀) (printedYonedaEvaluationVertex x))
  let k := pullback.fst (q ≫ oppositeLift f) p
  have hi : (classifiedCommaIso f x d).hom ≫
        pullback.snd pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x) ≫
        commaProjection f d = j ≫ classifierProjection x := by
    rw [← Category.assoc]
    unfold classifiedCommaIso
    rw [pullback.lift_snd, pullback.lift_fst]
  have hm : m.left ≫ j = j' ≫ printedYonedaStrictToPullback x := pullback.lift_fst _ _ _
  have he : e.hom.left ≫ j' = k ≫ (simplicialUndercategoryIsoShared _).inv := pullback.lift_fst _ _ _
  change commaIdentityInclusion f x d ≫
    (e.hom.left ≫ m.left ≫ (classifiedCommaIso f x d).hom) ≫
      pullback.snd pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x) ≫
        commaProjection f d = _
  simp only [Category.assoc]
  rw [hi, reassoc_of% hm, reassoc_of% he, printedYonedaStrictToPullback_projection]
  have hq : (simplicialUndercategoryIsoShared (SSet.const (X := P₀) (printedYonedaEvaluationVertex x))).inv ≫
      printedYonedaStrictProjection x = q := by
    rw [printedYonedaStrictProjection, ← simplicialUndercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  rw [hq, ← Category.assoc _ k, representableCommaIdentityInclusion_fst,
    Category.assoc]
  have hpoint : SSet.const (X := P₀) (pointUndercategoryIdentity (printedYonedaEvaluationVertex x)) ≫ q =
      SSet.const (printedYonedaEvaluationVertex x) := by
    rw [SSet.const_comp, joinExtensionsProjection_app_identity]
  rw [hpoint, SSet.comp_const]

private def identityBridge : I ⟶ spaces.{u} :=
  lift (SSet.const (printedYonedaEvaluationVertex x, ULift.up x)) (𝟙 I) ≫ printedYonedaHomPrism f

set_option backward.isDefEq.respectTransparency false in
theorem printedCommaShortSource_imageFiber :
    (inputToComma f x d ▷ I) ≫ printedCommaShortSource f x d =
      snd (strictCommaFiber f x d) I ≫ identityBridge f x := by
  let k := inputToComma f x d
  let j := commaProjection f d
  let y := printedYonedaEvaluationVertex x
  let z : U.obj A _⦋0⦌ := ULift.up x
  have hp : k ≫ lift j (SSet.const z) = SSet.const (y, z) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [inputToComma_source, SSet.const_comp]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.const_comp]
      rfl
  change (k ▷ I) ≫ (lift j (SSet.const z) ▷ I) ≫ printedYonedaHomPrism f =
    snd (strictCommaFiber f x d) I ≫
      lift (SSet.const (y, z)) (𝟙 I) ≫ printedYonedaHomPrism f
  rw [← comp_whiskerRight_assoc, hp, ← Category.assoc]
  congr 1

/-- The original first short face at the literal identity is the
realization–singular collage bridge, as an actual simplex of spaces. -/
theorem printedCommaIdentityBridge_eq :
    identityBridge f x =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map (mixedEdgeAt f x x).val ≫
        liftedSimplicialNerveMap (collageLabel f) :=
  printedYonedaHomPrism_vertical f x x

set_option backward.isDefEq.respectTransparency false in
/-- The Hom labelling that exact bridge sends the original enriched
identity to the enriched identity at the image of the original vertex. -/
theorem printedCommaIdentityBridge_enrichedIdentity :
    let a := originalPairObject x x
    let F := pairMap f
    let g := SimplicialEnrichedCollage.mixedEdge F a ≫
      (collageLabel f).map (SimplicialEnrichedCollage.source F a)
        (SimplicialEnrichedCollage.target F (F.obj a))
    HEq ((uncurry' g).app (op ⦋0⦌) (printedYonedaIdentity x))
      (printedYonedaIdentity (imageVertex f x)) := by
  dsimp only
  rw [printedYonedaHomPrism_bridge]
  erw [uncurry'_curry']
  exact printedYonedaHomPrism_identity f x

/-- The first short face requires a pointed lift of this single literal bridge. -/
def PrintedCommaIdentityBridgeLift : Prop :=
  ∃ l : I ⟶ simplicialUndercategory onePointSpaceVertex,
    l ≫ pointedSpacesProjection = identityBridge f x ∧
    stdSimplex.δ (1 : Fin 2) ≫ l = targetClassifierPoint x ∧
    stdSimplex.δ (0 : Fin 2) ≫ l = targetClassifierPoint (imageVertex f x)

private abbrev pointedSpaces := simplicialUndercategory onePointSpaceVertex.{u}

set_option backward.isDefEq.respectTransparency false in
/-- After checking the identity bridge, the exact short faces produce a
lift of the long face of the prescribed comma triangle. -/
theorem exists_geometric_printedCommaLongLift [B.Quasicategory]
    (T : PrintedCommaTriangle f x d) (hb : PrintedCommaIdentityBridgeLift f x) :
    ∃ (l : strictCommaFiber f x d ⊗ I ⟶ pointedSpaces)
      (a : strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d),
      l ≫ pointedSpacesProjection = (inputToComma f x d ▷ I) ≫ commaLong f x d T ∧
      SSet.ι₀ ≫ l = stdSimplex.isTerminalObj₀.from _ ≫ targetClassifierPoint x ∧
      SSet.ι₁ ≫ l = a ≫ apexProjection (imageVertex f x) d ∧
      simplicialGeometricWeakEquivalences a ∧ AgreesWithCommaGeometricFiber f x d a := by
  let S := strictCommaFiber f x d
  let k := inputToComma f x d
  let p := pointedSpacesProjection.{u}
  let F := (k ▷ (Δ[2] : SSet.{u + 1})) ≫ T.triangle
  obtain ⟨r, hr, hr₀, hr₁⟩ := hb
  obtain ⟨l, a, hl, hl₀, hl₁, ha, hag⟩ := exists_geometric_printedCommaShortTarget f x d
  let s := snd S I ≫ r
  have hs₀ : SSet.ι₀ ≫ s = stdSimplex.isTerminalObj₀.from S ≫ targetClassifierPoint x := by
    dsimp only [s]
    rw [SSet.ι₀_snd_assoc]
    have h : stdSimplex.isTerminalObj₀.from S ≫ stdSimplex.δ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : S ⟶ I) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← h, Category.assoc, hr₀]
  have hs₁ : SSet.ι₁ ≫ s = SSet.ι₀ ≫ l := by
    dsimp only [s]
    rw [SSet.ι₁_snd_assoc]
    have h : stdSimplex.isTerminalObj₀.from S ≫ stdSimplex.δ (0 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : S ⟶ I) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← h, Category.assoc, hr₁, hl₀]
  have hs : s ≫ p = (S ◁ stdSimplex.δ (2 : Fin 3)) ≫ F := by
    change (snd S I ≫ r) ≫ pointedSpacesProjection = _
    rw [Category.assoc, hr, ← printedCommaShortSource_imageFiber]
    dsimp only [F]
    rw [whisker_exchange_assoc, T.source]
  have ht : l ≫ p = (S ◁ stdSimplex.δ (0 : Fin 3)) ≫ F := by
    rw [hl]
    dsimp only [F]
    rw [whisker_exchange_assoc, T.target]
  let Q := horn₂₁.isPushout.map (tensorLeft S)
  have hCommon : (S ◁ stdSimplex.δ (0 : Fin 2)) ≫ s =
      (S ◁ stdSimplex.δ (1 : Fin 2)) ≫ l := by
    rw [IntervalCorrespondence.whiskerLeft_face, IntervalCorrespondence.whiskerLeft_face,
      Category.assoc, Category.assoc]
    exact congrArg (fst S P₀ ≫ ·) hs₁
  let i := S ◁ (horn.{u + 1} 2 1).ι
  let h := Q.desc s l hCommon
  have h₀ : (S ◁ horn₂₁.ι₀₁) ≫ h = s := Q.inl_desc _ _ _
  have h₁ : (S ◁ horn₂₁.ι₁₂) ≫ h = l := Q.inr_desc _ _ _
  have hd₀ : horn₂₁.ι₀₁.{u + 1} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hd₁ : horn₂₁.ι₁₂.{u + 1} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  let sq : CommSq h i p F := ⟨by
    apply Q.hom_ext
    · change (S ◁ horn₂₁.ι₀₁) ≫ h ≫ p = (S ◁ horn₂₁.ι₀₁) ≫ i ≫ F
      rw [← Category.assoc, h₀, hs]
      dsimp only [i]
      rw [← whiskerLeft_comp_assoc, hd₀]
    · change (S ◁ horn₂₁.ι₁₂) ≫ h ≫ p = (S ◁ horn₂₁.ι₁₂) ≫ i ≫ F
      rw [← Category.assoc, h₁, ht]
      dsimp only [i]
      rw [← whiskerLeft_comp_assoc, hd₁]⟩
  have hi : innerAnodyneExtensions i :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft S
  have hp : innerFibrations p := leftFibrations_le_innerFibrations _ leftFibrations_pointedSpacesProjection
  obtain ⟨L⟩ := ((hi p hp).sq_hasLift sq).exists_lift
  have hL₀ : (S ◁ stdSimplex.δ (2 : Fin 3)) ≫ L.l = s := by
    rw [← hd₀, whiskerLeft_comp, Category.assoc, L.fac_left, h₀]
  have hL₁ : (S ◁ stdSimplex.δ (0 : Fin 3)) ≫ L.l = l := by
    rw [← hd₁, whiskerLeft_comp, Category.assoc, L.fac_left, h₁]
  refine ⟨(S ◁ stdSimplex.δ (1 : Fin 3)) ≫ L.l, a, ?_, ?_, ?_, ha, hag⟩
  · change _ ≫ L.l ≫ p = _
    rw [L.fac_right]
    dsimp only [F]
    rw [whisker_exchange_assoc, commaLong]
  · rw [← Category.assoc]
    have hE : (SSet.ι₀ : S ⟶ S ⊗ I) ≫ (S ◁ stdSimplex.δ (1 : Fin 3)) =
        SSet.ι₀ ≫ (S ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        rfl
    rw [hE, Category.assoc, hL₀, hs₀]
  · rw [← Category.assoc]
    have hE : (SSet.ι₁ : S ⟶ S ⊗ I) ≫ (S ◁ stdSimplex.δ (1 : Fin 3)) =
        SSet.ι₁ ≫ (S ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        rfl
    rw [hE, Category.assoc, hL₁, hl₁]

end
end HigherToposTheory.presheaves
