module

public import HigherToposTheory.Chapter5.SimplicialObjectModelPresentation

/-!
# The actual bifibrant collage under an object presentation

The total space is the literal nerve of the original Shared collage restricted
to the original bifibrant objects. Its two endpoint nerves are placed in the
universe of the total space by degreewise `ULift`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

universe u v w a

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{max u v w}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

attribute [local instance] model
set_option backward.isDefEq.respectTransparency false

section Bifibrant

variable (C : Type v) [EnrichedCategory V C] [ModelCategory (U C)]

/-- The original and presented bifibrant objects correspond via `ULift`. -/
def bifibrantEquiv : BifibrantCategory C ≃ BifibrantCategory (Objects.{a} C) :=
  Equiv.subtypeEquiv (Equiv.ulift.symm) fun x ↦
    (and_congr (isCofibrant_iff C (ULift.up x)) (isFibrant_iff C (ULift.up x))).symm

/-- The presentation on the original full subcategory of bifibrant objects. -/
def bifibrantUp : EnrichedFunctor V (BifibrantCategory C) (BifibrantCategory (Objects.{a} C)) where
  obj := bifibrantEquiv C
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    rfl

/-- The projection of the presented bifibrant category to the original one. -/
def bifibrantDown : EnrichedFunctor V (BifibrantCategory (Objects.{a} C)) (BifibrantCategory C) where
  obj := (bifibrantEquiv C).symm
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    rfl

/-- The original bifibrant nerve and its presented counterpart. -/
def endpointIso :
    (SSet.uliftFunctor.{max u v a, max u v}).obj (nerve (BifibrantCategory C)) ≅
      nerve (BifibrantCategory (Objects.{a} C)) :=
  nerveIso.{u, v, max v a, max u v a} (bifibrantUp C) (bifibrantDown C)
    (EnrichedFunctor.ext V (fun _ ↦ rfl) (by intros; change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (EnrichedFunctor.ext V (fun _ ↦ rfl) (by intros; change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp)) ≪≫
    simplifyNerveLift _

/-- The nerve vertex given by an original bifibrant object. -/
def vertex (x : BifibrantCategory C) :
    ((SSet.uliftFunctor.{max u v a, max u v}).obj (nerve (BifibrantCategory C))) _⦋0⦌ :=
  ULift.up ((simplicialNerveVertexEquiv (U (BifibrantCategory C))).symm x)

@[simp]
theorem endpointIso_vertex (x : BifibrantCategory C) :
    (endpointIso.{u, v, a} C).hom.app (op ⦋0⦌) (vertex.{u, v, a} C x) =
      (simplicialNerveVertexEquiv (U (BifibrantCategory (Objects.{a} C)))).symm (bifibrantEquiv C x) := by
  apply (simplicialNerveVertexEquiv _).injective
  rw [Equiv.apply_symm_apply]
  rfl

end Bifibrant

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] (F : EnrichedFunctor V C D)

set_option hygiene false in
local notation "Fₚ" => map.{u, v, w, max u v w, max u v w} F

/-- The actual Shared collage with the original bifibrancy conditions in its two blocks. -/
def Collage : Type (max v w) :=
  FullSubcategory (T := SimplicialEnrichedCollage F) (Sum.elim (Bifibrant C) (Bifibrant D))

instance collageEnriched : EnrichedCategory V (Collage F) :=
  fullSubcategoryEnriched (T := SimplicialEnrichedCollage F) (Sum.elim (Bifibrant C) (Bifibrant D))

/-- Bifibrant objects in the original collage correspond to presented ones, preserving labels. -/
def collageEquiv : Collage F ≃ OriginalCollage.{u, max v w} Fₚ where
  toFun x := match x with
    | ⟨Sum.inl c, hc⟩ => ⟨Sum.inl (bifibrantEquiv C ⟨c, hc⟩).val,
        (bifibrantEquiv C ⟨c, hc⟩).property⟩
    | ⟨Sum.inr d, hd⟩ => ⟨Sum.inr (bifibrantEquiv D ⟨d, hd⟩).val,
        (bifibrantEquiv D ⟨d, hd⟩).property⟩
  invFun x := match x with
    | ⟨Sum.inl c, hc⟩ => ⟨Sum.inl ((bifibrantEquiv C).symm ⟨c, hc⟩).val,
        ((bifibrantEquiv C).symm ⟨c, hc⟩).property⟩
    | ⟨Sum.inr d, hd⟩ => ⟨Sum.inr ((bifibrantEquiv D).symm ⟨d, hd⟩).val,
        ((bifibrantEquiv D).symm ⟨d, hd⟩).property⟩
  left_inv x := by rcases x with ⟨x | x, hx⟩ <;> rfl
  right_inv x := by rcases x with ⟨x | x, hx⟩ <;> rfl

/-- The comparison on the actual collage keeps each of the four Hom blocks. -/
def collageUp : EnrichedFunctor V (Collage F) (OriginalCollage.{u, max v w} Fₚ) where
  obj := collageEquiv F
  map x y := by rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩ <;> exact 𝟙 _
  map_id x := by rcases x with ⟨x | x, hx⟩ <;> exact Category.comp_id _
  map_comp x y z := by
    rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩ <;>
      rcases z with ⟨z | z, hz⟩ <;>
      simp only [Category.id_comp, Category.comp_id, id_tensorHom_id] <;> rfl

/-- The inverse comparison on the actual collage. -/
def collageDown : EnrichedFunctor V (OriginalCollage.{u, max v w} Fₚ) (Collage F) where
  obj := (collageEquiv F).symm
  map x y := by rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩ <;> exact 𝟙 _
  map_id x := by rcases x with ⟨x | x, hx⟩ <;> exact Category.comp_id _
  map_comp x y z := by
    rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩ <;>
      rcases z with ⟨z | z, hz⟩ <;>
      simp only [Category.id_comp, Category.comp_id, id_tensorHom_id] <;> rfl

/-- The isomorphism from the literal original total nerve to the presented total nerve. -/
def totalIso : nerve (Collage F) ≅ originalNerve.{u, max v w} (OriginalCollage.{u, max v w} Fₚ) :=
  (simplifyNerveLift _).symm ≪≫
    nerveIso.{u, max v w, max u v w, max u v w} (collageUp F) (collageDown F)
      (EnrichedFunctor.ext V (fun x ↦ (collageEquiv F).symm_apply_apply x) (by
        rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ <;> change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ <;> simp))
      (EnrichedFunctor.ext V (fun x ↦ (collageEquiv F).apply_symm_apply x) (by
        rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ <;> change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ <;> simp)) ≪≫
    simplifyNerveLift _

/-- The original block label of a simplex is the interval projection. -/
def projection : nerve (Collage F) ⟶ (Δ[1] : W) :=
  (totalIso F).hom ≫ originalProjection.{u, max v w} Fₚ

/-- Degreewise, the projection reads the original block of each original object. -/
theorem projection_label {n : SimplexCategoryᵒᵖ} (s : (nerve (Collage F)).obj n)
    (i : Fin (n.unop.len + 1)) :
    (stdSimplex.objEquiv ((projection F).app n s)).toOrderHom i =
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (s.obj ⟨⟨i⟩⟩).val := by
  change (stdSimplex.objEquiv (stdSimplex.objEquiv.symm (labelSimplex Fₚ _))).toOrderHom i = _
  rw [Equiv.apply_symm_apply]
  change originalLabel Fₚ ((collageUp F).obj (s.obj ⟨⟨i⟩⟩)) = _
  rcases s.obj ⟨⟨i⟩⟩ with ⟨x | x, hx⟩ <;> rfl

/-- The actual source inclusion before taking the nerve. -/
def sourceInclusion : EnrichedFunctor V (BifibrantCategory C) (Collage F) where
  obj x := ⟨Sum.inl x.val, x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x.val y.val z.val

/-- The actual target inclusion before taking the nerve. -/
def targetInclusion : EnrichedFunctor V (BifibrantCategory D) (Collage F) where
  obj y := ⟨Sum.inr y.val, y.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V D).map_comp x.val y.val z.val

/-- The actual simplicial source inclusion into the original collage nerve. -/
def sourceMap := nerveMap.{u, v, max v w, max u v w} (sourceInclusion F) ≫
  (simplifyNerveLift (nerve (Collage F))).hom

/-- The actual simplicial target inclusion into the original collage nerve. -/
def targetMap := nerveMap.{u, w, max v w, max u v w} (targetInclusion F) ≫
  (simplifyNerveLift (nerve (Collage F))).hom

/-- The source inclusion commutes with presentation. -/
theorem sourceComparison : sourceMap F ≫ (totalIso F).hom =
    (endpointIso.{u, v, max u v w} C).hom ≫ (originalCorrespondence.{u, max v w} Fₚ).sourceInclusion := by
  rw [originalCorrespondence_sourceInclusion]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  change (s.down.comp V (sourceInclusion F)).comp V (collageUp F) =
    (s.down.comp V (bifibrantUp C)).comp V (originalSourceInclusion Fₚ)
  rw [HigherToposTheory.EnrichedFunctor.comp_assoc, HigherToposTheory.EnrichedFunctor.comp_assoc]
  congr 1

/-- The target inclusion commutes with presentation. -/
theorem targetComparison : targetMap F ≫ (totalIso F).hom =
    (endpointIso.{u, w, max u v w} D).hom ≫ (originalCorrespondence.{u, max v w} Fₚ).targetInclusion := by
  rw [originalCorrespondence_targetInclusion]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  change (s.down.comp V (targetInclusion F)).comp V (collageUp F) =
    (s.down.comp V (bifibrantUp D)).comp V (originalTargetInclusion Fₚ)
  rw [HigherToposTheory.EnrichedFunctor.comp_assoc, HigherToposTheory.EnrichedFunctor.comp_assoc]
  congr 1

/-- Transport of the strict pullback fibers over the very same interval vertices. -/
def strictFiberIso (i : Fin 2) : correspondenceFiber (projection F) i ≅
    correspondenceFiber (originalProjection.{u, max v w} Fₚ) i :=
  asIso (pullback.map _ _ _ _ (totalIso F).hom (𝟙 _) (𝟙 _) (Category.comp_id _).symm (by simp))

@[reassoc]
theorem strictFiberIso_fst (i : Fin 2) :
    (strictFiberIso F i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (totalIso F).hom :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem strictFiberIso_snd (i : Fin 2) :
    (strictFiberIso F i).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The original correspondence with literal total nerve and actual strict fibers. -/
def correspondence : IntervalCorrespondence
    ((SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)))
    ((SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))) where
  total := nerve (Collage F)
  projection := projection F
  source := ((endpointIso.{u, v, max u v w} C) ≪≫ originalSourceFiberIso.{u, max v w} Fₚ ≪≫ (strictFiberIso F 0).symm).hom
  target := ((endpointIso.{u, w, max u v w} D) ≪≫ originalTargetFiberIso.{u, max v w} Fₚ ≪≫ (strictFiberIso F 1).symm).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

instance : IsIso (correspondence F).source := inferInstanceAs (IsIso (Iso.hom (_ ≪≫ _ ≪≫ _)))
instance : IsIso (correspondence F).target := inferInstanceAs (IsIso (Iso.hom (_ ≪≫ _ ≪≫ _)))

theorem correspondence_sourceInclusion : (correspondence F).sourceInclusion = sourceMap F := by
  apply (cancel_mono (totalIso F).hom).1
  rw [sourceComparison]
  simp only [IntervalCorrespondence.sourceInclusion, correspondence, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [← strictFiberIso_fst F 0, Iso.inv_hom_id_assoc]
  rfl

theorem correspondence_targetInclusion : (correspondence F).targetInclusion = targetMap F := by
  apply (cancel_mono (totalIso F).hom).1
  rw [targetComparison]
  simp only [IntervalCorrespondence.targetInclusion, correspondence, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [← strictFiberIso_fst F 1, Iso.inv_hom_id_assoc]
  rfl

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
