module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Detecting colimit cones by sections of representable right fibrations

The strict undercategory fibre and the section space of the point
overcategory both compare to families of cylinders with fixed endpoints.
The comparisons commute with restriction of the diagram.
This gives the representable test used in
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A B C X Y : SSet.{u}}

private abbrev pointOf (X : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from X

private def fatJoinCylinderTests (a : X ⟶ C) (b : Y ⟶ C) :
    {f : fatJoin X Y ⟶ C //
      fatJoinInl X Y ≫ f = a ∧ fatJoinInr X Y ≫ f = b} ≃
    {h : (X ⊗ Y) ⊗ (Δ[1] : SSet.{u}) ⟶ C //
      SSet.ι₀ ≫ h = fst X Y ≫ a ∧ SSet.ι₁ ≫ h = snd X Y ≫ b} where
  toFun f := ⟨fatJoinCylinder X Y ≫ f.val, by
    rw [ι₀_fatJoinCylinder_assoc, f.property.1], by
    rw [ι₁_fatJoinCylinder_assoc, f.property.2]⟩
  invFun h := ⟨fatJoin.desc a h.val b h.property.1 h.property.2,
    fatJoin.inl_desc _ _ _ _ _, fatJoin.inr_desc _ _ _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, f.property.1]
    · rw [fatJoin.cylinder_desc]
    · rw [fatJoin.inr_desc, f.property.2]
  right_inv h := Subtype.ext (fatJoin.cylinder_desc _ _ _ _ _)

private abbrev cylinderTests (b : B ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :=
    {h : (B ⊗ T) ⊗ (Δ[1] : SSet.{u}) ⟶ C //
      SSet.ι₀ ≫ h = fst B T ≫ b ∧ SSet.ι₁ ≫ h = SSet.const y}

private def fatUnderCylinderTests (b : B ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatUndercategoryFiber b (SSet.const y)) ≃ cylinderTests b y T :=
  (fatConeFiberHomEquiv b y T).trans <|
    (fatJoinCylinderTests b (SSet.const y : T ⟶ C)).trans
      ((Equiv.refl _).subtypeEquiv (fun h ↦ by simp only [Equiv.refl_apply, SSet.comp_const]))

private abbrev fatPointSections (b : B ⟶ C) (y : C _⦋0⦌) :=
  sectionSpace (fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) b

private def fatPointSectionTests (b : B ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatPointSections b y) ≃
      {f : fatJoin (B ⊗ T) (Δ[0] : SSet.{u}) ⟶ C //
        fatJoinInl (B ⊗ T) Δ[0] ≫ f = fst B T ≫ b ∧
        fatJoinInr (B ⊗ T) Δ[0] ≫ f = SSet.const y} :=
  (sectionSpaceHomEquiv _ b T).trans <|
    (((fatOvercategoryHomEquiv (SSet.const y : Δ[0] ⟶ C) (B ⊗ T)).subtypeEquiv
      (q := fun f ↦ fatJoinInl (B ⊗ T) Δ[0] ≫ f.val = fst B T ≫ b)
      (fun f ↦ by rw [fatOvercategoryProjection_homEquiv]))).trans
        ⟨fun f ↦ ⟨f.val.val, f.property, f.val.property⟩,
          fun f ↦ ⟨⟨f.val, f.property.2⟩, f.property.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev insertPoint (X : SSet.{u}) : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
  lift (𝟙 X) (pointOf X)

@[reassoc]
private theorem insertPoint_comp_fst (X : SSet.{u}) :
    insertPoint X ≫ fst X Δ[0] = 𝟙 X := CartesianMonoidalCategory.lift_fst _ _

private theorem fst_comp_insertPoint (X : SSet.{u}) :
    fst X Δ[0] ≫ insertPoint X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [insertPoint]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem insertPoint_naturality (i : X ⟶ Y) :
    insertPoint X ≫ (i ▷ Δ[0]) = i ≫ insertPoint Y := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [insertPoint]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private def removeCylinderPoint (a : X ⟶ C) (y : C _⦋0⦌) :
    {h : (X ⊗ (Δ[0] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ C //
      SSet.ι₀ ≫ h = fst X Δ[0] ≫ a ∧ SSet.ι₁ ≫ h = snd X Δ[0] ≫ SSet.const y} ≃
    {h : X ⊗ (Δ[1] : SSet.{u}) ⟶ C //
      SSet.ι₀ ≫ h = a ∧ SSet.ι₁ ≫ h = SSet.const y} where
  toFun h := ⟨(insertPoint X ▷ Δ[1]) ≫ h.val, by
    rw [SSet.ι₀_comp_assoc, h.property.1,
      insertPoint_comp_fst_assoc], by
    rw [SSet.ι₁_comp_assoc, h.property.2,
      SSet.comp_const, SSet.comp_const]⟩
  invFun h := ⟨(fst X Δ[0] ▷ Δ[1]) ≫ h.val, by
    rw [SSet.ι₀_comp_assoc, h.property.1], by
    rw [SSet.ι₁_comp_assoc, h.property.2,
      SSet.comp_const, SSet.comp_const]⟩
  left_inv h := Subtype.ext (by
    dsimp only
    rw [← comp_whiskerRight_assoc, fst_comp_insertPoint, id_whiskerRight, Category.id_comp])
  right_inv h := Subtype.ext (by
    dsimp only
    rw [← comp_whiskerRight_assoc, insertPoint_comp_fst, id_whiskerRight, Category.id_comp])

private def fatSectionCylinderTests (b : B ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatPointSections b y) ≃ cylinderTests b y T :=
  (fatPointSectionTests b y T).trans <|
    (fatJoinCylinderTests (fst B T ≫ b) (SSet.const y : Δ[0] ⟶ C)).trans <|
      removeCylinderPoint (fst B T ≫ b) y

private theorem fatSectionCylinderTests_change {T U : SSet.{u}}
    (b : B ⟶ C) (y : C _⦋0⦌) (i : A ⟶ B) (k : T ⟶ U)
    (f : U ⟶ fatPointSections b y) :
    (fatSectionCylinderTests (i ≫ b) y T
      (k ≫ f ≫ sectionSpaceRestriction i (fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) b)).val =
      ((i ⊗ₘ k) ▷ Δ[1]) ≫ (fatSectionCylinderTests b y U f).val := by
  change (insertPoint (A ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (A ⊗ T) Δ[0] ≫
    (fatOvercategoryHomEquiv _ _
      (sectionSpaceHomEquiv _ _ _ (k ≫ f ≫ sectionSpaceRestriction i _ b)).val).val = _
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_restriction,
    ← Category.assoc (A ◁ k), ← tensorHom_def', fatOvercategoryHomEquiv_naturality,
    fatJoin.cylinder_map_assoc, tensorHom_id, ← comp_whiskerRight_assoc,
    insertPoint_naturality, comp_whiskerRight_assoc]
  rfl

private def fatFiberSectionTests (b : B ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatUndercategoryFiber b (SSet.const y)) ≃ (T ⟶ fatPointSections b y) :=
  (fatUnderCylinderTests b y T).trans (fatSectionCylinderTests b y T).symm

private theorem fatSectionCylinderTests_parameter {T U : SSet.{u}}
    (b : B ⟶ C) (y : C _⦋0⦌) (k : T ⟶ U) (f : U ⟶ fatPointSections b y) :
    (fatSectionCylinderTests b y T (k ≫ f)).val =
      ((B ◁ k) ▷ Δ[1]) ≫ (fatSectionCylinderTests b y U f).val := by
  change (insertPoint (B ⊗ T) ▷ Δ[1]) ≫ fatJoinCylinder (B ⊗ T) Δ[0] ≫
    (fatOvercategoryHomEquiv _ _
      (sectionSpaceHomEquiv _ _ _ (k ≫ f)).val).val = _
  rw [sectionSpaceHomEquiv_comp_parameter, fatOvercategoryHomEquiv_naturality,
    fatJoin.cylinder_map_assoc, tensorHom_id, ← comp_whiskerRight_assoc,
    insertPoint_naturality, comp_whiskerRight_assoc]
  rfl

private theorem fatFiberSectionTests_naturality (b : B ⟶ C) (y : C _⦋0⦌)
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ fatUndercategoryFiber b (SSet.const y)) :
    fatFiberSectionTests b y T (k ≫ f) = k ≫ fatFiberSectionTests b y U f := by
  apply (fatSectionCylinderTests b y T).injective
  apply Subtype.ext
  rw [fatSectionCylinderTests_parameter]
  simp only [fatFiberSectionTests, Equiv.trans_apply, Equiv.apply_symm_apply]
  change fatJoinCylinder B T ≫ (fatConeFiberHomEquiv b y T (k ≫ f)).val = _
  rw [fatConeFiberHomEquiv_naturality, fatJoin.cylinder_map_assoc, id_tensorHom]
  rfl

private def fatFiberSectionsIso (b : B ⟶ C) (y : C _⦋0⦌) :
    fatUndercategoryFiber b (SSet.const y) ≅ fatPointSections b y := by
  let e := fatFiberSectionTests b y (fatUndercategoryFiber b (SSet.const y))
  let e' := fatFiberSectionTests b y (fatPointSections b y)
  let f := e (𝟙 _)
  let g := e'.symm (𝟙 _)
  have hg : e' g = 𝟙 _ := e'.apply_symm_apply _
  refine ⟨f, g, ?_, ?_⟩
  · apply e.injective
    exact (fatFiberSectionTests_naturality b y f g).trans (by rw [hg, Category.comp_id])
  · exact (fatFiberSectionTests_naturality b y g (𝟙 _)).symm.trans (by
      rw [Category.comp_id]
      exact hg)

/-- Compare the strict fibre of the undercategory over the target vertex with
the space of sections into the fat point overcategory. -/
def coneFiberToFatPointSections (b : B ⟶ C) (y : C _⦋0⦌) :
    simplicialUndercategoryFiber b (SSet.const y) ⟶
      sectionSpace (fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) b :=
  fatUndercategoryFiberComparison b (SSet.const y) ≫ (fatFiberSectionsIso b y).hom

private theorem coneFiberToFatPointSections_cylinder {T : SSet.{u}} (b : B ⟶ C) (y : C _⦋0⦌)
    (f : T ⟶ simplicialUndercategoryFiber b (SSet.const y)) :
    (fatSectionCylinderTests b y T (f ≫ coneFiberToFatPointSections b y)).val =
      fatJoinCylinderComparison B T ≫ thinConeProbe b y f := by
  rw [coneFiberToFatPointSections, ← Category.assoc]
  change (fatSectionCylinderTests b y T
    ((f ≫ fatUndercategoryFiberComparison b (SSet.const y)) ≫ fatFiberSectionTests b y _ (𝟙 _))).val = _
  rw [← fatFiberSectionTests_naturality, Category.comp_id]
  simp only [fatFiberSectionTests, Equiv.trans_apply, Equiv.apply_symm_apply]
  change fatJoinCylinder B T ≫ (fatUndercategoryHomEquiv b T
    ((f ≫ fatUndercategoryFiberComparison b (SSet.const y)) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc f, fatUndercategoryFiberComparison_fst, ← Category.assoc f,
    fatUndercategoryHomEquiv_comparison, ← Category.assoc, fatJoinCylinder_comparison]

/-- The comparison with fat representable sections intertwines the actual
restriction of strict fibres and the actual restriction of sections. -/
theorem coneFiberToFatPointSections_restriction (b : B ⟶ C) (y : C _⦋0⦌) (i : A ⟶ B) :
    simplicialUndercategoryFiberRestrict b i (SSet.const y) ≫ coneFiberToFatPointSections (i ≫ b) y =
      coneFiberToFatPointSections b y ≫
        sectionSpaceRestriction i (fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) b := by
  let T := simplicialUndercategoryFiber b (SSet.const y)
  apply (fatSectionCylinderTests (i ≫ b) y T).injective
  apply Subtype.ext
  rw [coneFiberToFatPointSections_cylinder,
    ← Category.id_comp (simplicialUndercategoryFiberRestrict b i (SSet.const y)),
    thinConeProbe_restrict, ← fatJoinCylinderComparison_naturality_assoc]
  have h := fatSectionCylinderTests_change b y i (𝟙 T) (coneFiberToFatPointSections b y)
  rw [Category.id_comp, tensorHom_id,
    ← Category.id_comp (coneFiberToFatPointSections b y),
    coneFiberToFatPointSections_cylinder] at h
  exact h.symm

private theorem homotopyInverse_iff_of_square {P Q R S : SSet.{u}}
    [P.KanComplex] [Q.KanComplex] [R.KanComplex] [S.KanComplex]
    {f : P ⟶ Q} {g : R ⟶ S} {v : P ⟶ R} {w : Q ⟶ S}
    (comm : f ≫ w = v ≫ g)
    (hv : HasSimplicialHomotopyInverse v) (hw : HasSimplicialHomotopyInverse w) :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse g := by
  open KanHomotopyCategory in
  let P' : KanHomotopyCategory := ⟨P, inferInstance⟩
  let Q' : KanHomotopyCategory := ⟨Q, inferInstance⟩
  let R' : KanHomotopyCategory := ⟨R, inferInstance⟩
  let S' : KanHomotopyCategory := ⟨S, inferInstance⟩
  let : IsIso (classOf (X := P') (Y := R') v) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hv
  let : IsIso (classOf (X := Q') (Y := S') w) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hw
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P') (Y := Q'),
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := R') (Y := S'),
    ← isIso_comp_right_iff (classOf (X := P') (Y := Q') f) (classOf (X := Q') (Y := S') w),
    ← isIso_comp_left_iff (classOf (X := P') (Y := R') v) (classOf (X := R') (Y := S') g),
    ← classOf_comp, ← classOf_comp, comm]

private theorem coneFiberToFatPointSections_inverse [C.Quasicategory] (b : B ⟶ C) (y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (coneFiberToFatPointSections b y) := by
  open KanHomotopyCategory in
  let P : KanHomotopyCategory := ⟨_, kanComplex_simplicialUndercategoryFiber b (SSet.const y)⟩
  let Q : KanHomotopyCategory := ⟨_, kanComplex_fatUndercategoryFiber b (SSet.const y)⟩
  let R : KanHomotopyCategory := ⟨_, sectionSpace_kanComplex_of_rightFibration _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection
      (SSet.const y : Δ[0] ⟶ C))) b⟩
  let : IsIso (classOf (X := P) (Y := Q) (fatUndercategoryFiberComparison b (SSet.const y))) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison b (SSet.const y))
  let : IsIso (classOf (X := Q) (Y := R) (fatFiberSectionsIso b y).hom) :=
    isIso_kanHomotopyClass_of_isIso _
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P) (Y := R) _).1
  rw [coneFiberToFatPointSections, classOf_comp (Y := Q)]
  infer_instance

/-- A section equivalence over a base preserves and reflects equivalences
of section restriction along any change of diagram. -/
theorem sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence {P Q : Over C}
    (f : P ⟶ Q) (hf : RightFibrationSectionEquivalence f) (b : B ⟶ C) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i P.hom b) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i Q.hom b) := by
  obtain ⟨hP, hQ, h⟩ := hf (Over.mk b)
  obtain ⟨hP', hQ', h'⟩ := hf (Over.mk (i ≫ b))
  let : (sectionSpace P.hom b).KanComplex := hP
  let : (sectionSpace Q.hom b).KanComplex := hQ
  let : (sectionSpace P.hom (i ≫ b)).KanComplex := hP'
  let : (sectionSpace Q.hom (i ≫ b)).KanComplex := hQ'
  apply homotopyInverse_iff_of_square (v := sectionSpacePostcompose P.hom Q.hom f.left f.w b)
    (w := sectionSpacePostcompose P.hom Q.hom f.left f.w (i ≫ b)) _ h h'
  let T := sectionSpace P.hom b
  apply (sectionSpaceHomEquiv Q.hom (i ≫ b) T).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp (sectionSpaceRestriction i P.hom b),
    sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpacePostcompose P.hom Q.hom f.left f.w b),
    sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_postcompose, Category.assoc]

private theorem pointOvercategoryComparison_sectionEquivalence [C.Quasicategory] (y : C _⦋0⦌) :
    RightFibrationSectionEquivalence
      (Over.homMk (fatOvercategoryComparison (SSet.const y : Δ[0] ⟶ C))
        (fatOvercategoryComparison_projection _) :
        Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) ⟶
          Over.mk (fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ C))) := by
  let p := (SSet.const y : Δ[0] ⟶ C)
  let f : Over.mk (simplicialOvercategoryProjection p) ⟶ Over.mk (fatOvercategoryProjection p) :=
    Over.homMk (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p)
  have hp := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection p)
  have hq := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p)
  apply ((rightFibrationPointwiseEquivalence_tfae f hp hq).out 1 3).1
  intro v
  change HasSimplicialHomotopyInverse (vertexFiberMap (simplicialOvercategoryProjection p)
    (fatOvercategoryProjection p) (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) v)
  have heq : vertexFiberMap (simplicialOvercategoryProjection p)
      (fatOvercategoryProjection p) (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) v =
      fatOvercategoryFiberComparison p v := by
    apply pullback.hom_ext
    · rw [fatOvercategoryFiberComparison_fst, vertexFiberMap, pullback.lift_fst]
    · rw [fatOvercategoryFiberComparison_snd, vertexFiberMap, pullback.lift_snd]
  rw [heq]
  exact hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison p v

set_option backward.isDefEq.respectTransparency false in
/-- Restriction in the strict fibre model and restriction of sections into
the representable right fibration at the target give equivalent tests. -/
theorem coneFiberRestriction_iff_representableSectionRestriction [C.Quasicategory]
    (b : B ⟶ C) (y : C _⦋0⦌) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict b i (SSet.const y)) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction i (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) b) := by
  let p := (SSet.const y : Δ[0] ⟶ C)
  let : (simplicialUndercategoryFiber b p).KanComplex := kanComplex_simplicialUndercategoryFiber b p
  let : (simplicialUndercategoryFiber (i ≫ b) p).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (i ≫ b) p
  have hp := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p)
  let : (fatPointSections b y).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hp b
  let : (fatPointSections (i ≫ b) y).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hp (i ≫ b)
  exact (homotopyInverse_iff_of_square (coneFiberToFatPointSections_restriction b y i)
    (coneFiberToFatPointSections_inverse b y) (coneFiberToFatPointSections_inverse (i ≫ b) y)).trans
    (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (pointOvercategoryComparison_sectionEquivalence y) b i).symm

/-- A cone is colimiting exactly when restricting sections from the cone to
its base into every representable right fibration is a homotopy equivalence. -/
theorem isColimitDiagram_iff_representableSectionRestriction [C.Quasicategory]
    (q : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram q ↔ ∀ y : C _⦋0⦌, HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialJoinInl B Δ[0])
        (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) q) := by
  rw [isColimitDiagram_iff_coneFiberRestriction]
  exact forall_congr' (fun y ↦ coneFiberRestriction_iff_representableSectionRestriction q y _)

end

end HigherToposTheory
