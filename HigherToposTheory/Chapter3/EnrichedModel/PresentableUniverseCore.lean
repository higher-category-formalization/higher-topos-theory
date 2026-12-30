module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.PreservesLimit
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Presentable.Uniformization

/-!
# The presentable core of an ordinary universe enlargement

The original category embeds by restricted Yoneda into larger presheaves on
its small category of `κ`-presentable objects. The target consists of presheaves
that send the core's colimits of size less than `κ` to limits, as in Low's
construction of accessible universe extensions.
-/

public section

open CategoryTheory Limits Opposite Presheaf

namespace HigherToposTheory.PresentableUniverseCore

universe w v u

noncomputable section

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-- An original-small category equivalent to the full subcategory of
`κ`-presentable objects. -/
abbrev Core := SmallModel.{w} (isCardinalPresentable C κ).FullSubcategory

/-- The core's full inclusion in the original category. -/
abbrev inclusion : Core C κ ⥤ C :=
  (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι

/-- The small core admits colimits indexed by categories with fewer than `κ` arrows. -/
theorem hasColimitsOfShape_core {I : Type w} [SmallCategory I]
    (hI : HasCardinalLT (Arrow I) κ) : HasColimitsOfShape I (Core C κ) := by
  let := isClosedUnderColimitsOfShape_isCardinalPresentable C hI
  exact Adjunction.hasColimitsOfShape_of_equivalence
    (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse

/-- The source presentability bound also bounds the colimits computed by the core. -/
theorem preservesColimitsOfShape_inclusion {I : Type w} [SmallCategory I]
    (hI : HasCardinalLT (Arrow I) κ) : PreservesColimitsOfShape I (inclusion C κ) := by
  let := isClosedUnderColimitsOfShape_isCardinalPresentable C hI
  infer_instance

/-- The enlarged presheaves sending all of the core's colimits of size less
than `κ` to limits. -/
def isContinuous : ObjectProperty ((Core C κ)ᵒᵖ ⥤ Type (max w v)) := fun P ↦
  ∀ (I : Type w) [SmallCategory I], HasCardinalLT (Arrow I) κ → PreservesLimitsOfShape Iᵒᵖ P

/-- Restriction of a representable on the original category gives a continuous
presheaf even after lifting its values to the enlarged universe. -/
theorem restrictedULiftYoneda_isContinuous (X : C) :
    isContinuous.{w, v} C κ ((restrictedULiftYoneda.{v} (inclusion C κ)).obj X) := by
  intro I _ hI
  let := preservesColimitsOfShape_inclusion C κ hI
  let := preservesColimitsOfShape_of_equiv (opOpEquivalence I).symm (inclusion C κ)
  let := preservesLimitsOfShape_op Iᵒᵖ (inclusion C κ)
  change PreservesLimitsOfShape Iᵒᵖ (((inclusion C κ).op ⋙ yoneda.obj X) ⋙ uliftFunctor.{v, w})
  infer_instance

/-- The actual comparison into the enlarged continuous presheaves. -/
def toContinuousPresheaves : C ⥤ (isContinuous.{w, v} C κ).FullSubcategory :=
  (isContinuous.{w, v} C κ).lift (restrictedULiftYoneda.{v} (inclusion C κ))
    (restrictedULiftYoneda_isContinuous C κ)

/-- The comparison is fully faithful since the original presentable core is dense. -/
def fullyFaithful_toContinuousPresheaves : (toContinuousPresheaves.{w, v} C κ).FullyFaithful := by
  unfold toContinuousPresheaves
  exact .ofFullyFaithful _

/-- Old `κ`-filtered colimits already agree in the enlarged presheaf category. -/
theorem preservesColimitsOfShape_toContinuousPresheaves (I : Type w)
    [SmallCategory I] [IsCardinalFiltered I κ] :
    PreservesColimitsOfShape I (toContinuousPresheaves.{w, v} C κ) := by
  let R := restrictedULiftYoneda.{v} (inclusion C κ)
  have hR : PreservesColimitsOfShape I R := by
    apply preservesColimitsOfShape_of_evaluation
    intro X
    let Y := (inclusion C κ).obj X.unop
    have : IsCardinalPresentable Y κ :=
      ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse.obj X.unop).property
    let := preservesColimitsOfShape_of_isCardinalPresentable Y κ I
    change PreservesColimitsOfShape I (coyoneda.obj (op Y) ⋙ uliftFunctor.{v, w})
    infer_instance
  let : PreservesColimitsOfShape I (toContinuousPresheaves.{w, v} C κ ⋙
      (isContinuous.{w, v} C κ).ι) := hR
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (toContinuousPresheaves.{w, v} C κ) (isContinuous.{w, v} C κ).ι

private structure BoundedShape (κ : Cardinal.{w}) where
  carrier : Type w
  category : SmallCategory carrier
  bounded : letI := category; HasCardinalLT (Arrow carrier) κ

attribute [local instance] BoundedShape.category

private abbrev EnlargedPresheaf := (Core C κ)ᵒᵖ ⥤ Type (max (w + 1) v)

private def comparisonMaps : MorphismProperty (EnlargedPresheaf.{w, v} C κ) :=
  ⨆ I : BoundedShape κ, ⨆ F : I.carrierᵒᵖ ⥤ (Core C κ)ᵒᵖ,
    MorphismProperty.ofHoms (preservesLimitHomFamily.{max (w + 1) v} F)

private theorem isContinuous_eq_isLocal :
    isContinuous.{w, max (w + 1) v} C κ = (comparisonMaps.{w, v} C κ).isLocal := by
  unfold comparisonMaps
  rw [MorphismProperty.isLocal_iSup]
  ext P
  simp only [iInf_apply, iInf_Prop_eq]
  constructor
  · intro h I
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal]
    exact h I.carrier I.bounded
  · intro h I cat hI
    have hI' := h (BoundedShape.mk I cat hI)
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal] at hI'
    exact hI'

private theorem comparisonMaps_presentable {X Y : EnlargedPresheaf.{w, v} C κ} (f : X ⟶ Y)
    (hf : comparisonMaps.{w, v} C κ f) :
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable X (Cardinal.lift.{max (w + 1) v} κ) ∧
    IsCardinalPresentable Y (Cardinal.lift.{max (w + 1) v} κ) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  simp only [comparisonMaps, MorphismProperty.iSup_iff] at hf
  obtain ⟨I, F, ⟨h⟩⟩ := hf
  let rank := Cardinal.lift.{max (w + 1) v} κ
  have hrepresentable (A : Core C κ) :
      IsCardinalPresentable ((shrinkYoneda.{max (w + 1) v}).obj A) rank := by
    exact isCardinalPresentable_of_iso (uliftYonedaIsoShrinkYoneda.{max (w + 1) v}.app A) rank
  have hI : HasCardinalLT (Arrow I.carrierᵒᵖᵒᵖ) rank := by
    rw [hasCardinalLT_arrow_op_iff, hasCardinalLT_arrow_op_iff]
    simpa [rank, HasCardinalLT] using I.bounded
  have (i : I.carrierᵒᵖᵒᵖ) : IsCardinalPresentable
      ((F.leftOp ⋙ shrinkYoneda.{max (w + 1) v}).obj i) rank := hrepresentable _
  let := h.down
  exact ⟨isCardinalPresentable_of_isColimit _ (colimit.isColimit _) rank hI, hrepresentable _⟩

/-- In a universe that contains the original universe, the continuous
presheaves are locally presentable at the lifted original rank. -/
theorem isCardinalLocallyPresentable_continuousPresheaves :
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalLocallyPresentable (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory
      (Cardinal.lift.{max (w + 1) v} κ) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  rw [isContinuous_eq_isLocal]
  let : (comparisonMaps.{w, v} C κ).IsSmall.{max (w + 1) v} := by
    unfold comparisonMaps
    let : Small.{max (w + 1) v} (BoundedShape κ) :=
      small_of_injective (f := ULift.up.{v}) ULift.up_injective
    let (I : BoundedShape κ) : Small.{max (w + 1) v} (I.carrierᵒᵖ ⥤ (Core C κ)ᵒᵖ) :=
      small_of_injective (f := ULift.up.{max (w + 1) v}) ULift.up_injective
    exact MorphismProperty.isSmall_iSup _
  refine MorphismProperty.isLocallyPresentable_isLocal _ _ ?_
  intro X Y f hf
  exact comparisonMaps_presentable.{w, v} C κ f hf

private def inclusionCompRestrictedULiftYonedaIso :
    inclusion C κ ⋙ restrictedULiftYoneda.{v} (inclusion C κ) ≅
      uliftYoneda.{v} (C := Core C κ) := by
  let i := inclusion C κ
  let ff := Functor.FullyFaithful.ofFullyFaithful i
  refine NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun Y ↦ Equiv.toIso (Equiv.ulift.trans (ff.homEquiv.symm.trans Equiv.ulift.symm))) ?_) ?_
  · intro X Y f
    ext g
    change ULift.up (ff.preimage (i.map f.unop ≫ g.down)) =
      ULift.up (f.unop ≫ ff.preimage g.down)
    apply congrArg ULift.up
    apply ff.map_injective
    rw [ff.map_preimage, i.map_comp, ff.map_preimage]
  · intro X Y f
    ext Z g
    change ULift.up (ff.preimage (g.down ≫ i.map f)) =
      ULift.up (ff.preimage g.down ≫ f)
    apply congrArg ULift.up
    apply ff.map_injective
    rw [ff.map_preimage, i.map_comp, ff.map_preimage]

private def coreColimitOfDenseComp {K A B : Type*}
    [Category* K] [Category* A] [Category* B] (G : K ⥤ A) (H : A ⥤ B) [H.Full] [H.Faithful]
    [(G ⋙ H).IsDense] (X : A) :
    (ObjectProperty.ofObj G.obj).ColimitOfShape (CostructuredArrow (G ⋙ H) (H.obj X)) X := by
  let E := G ⋙ H
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let F := CostructuredArrow.proj E (H.obj X) ⋙ G
  let c : Cocone F := Cocone.mk X
    { app := fun j ↦ ff.preimage j.hom
      naturality := by
        intro j k e
        apply ff.map_injective
        change H.map (F.map e ≫ ff.preimage k.hom) = H.map (ff.preimage j.hom ≫ 𝟙 X)
        rw [Category.comp_id, H.map_comp, ff.map_preimage, ff.map_preimage]
        exact CostructuredArrow.w e }
  have hc : IsColimit (H.mapCocone c) :=
    (E.denseAt (H.obj X)).ofIsoColimit (Cocone.ext (Iso.refl _) (fun j ↦ by
      simp [c, Functor.LeftExtension.coconeAt]))
  exact { diag := F
          ι := c.ι
          isColimit := isColimitOfReflects H hc
          prop_diag_obj := fun j ↦ ObjectProperty.ofObj_apply G.obj j.left }

private theorem isStrongGenerator_of_dense_comp {K A B : Type*}
    [Category* K] [Category* A] [Category* B] (G : K ⥤ A) (H : A ⥤ B) [H.Full] [H.Faithful]
    [(G ⋙ H).IsDense] : (ObjectProperty.ofObj G.obj).IsStrongGenerator :=
  ObjectProperty.IsStrongGenerator.mk_of_exists_colimitsOfShape fun X ↦
    ⟨_, inferInstance, ⟨coreColimitOfDenseComp G H X⟩⟩

/-- The original rank-presentable core strongly generates the original category. -/
theorem isStrongGenerator_core : (ObjectProperty.ofObj (inclusion C κ).obj).IsStrongGenerator := by
  let : ((inclusion C κ) ⋙ 𝟭 C).IsDense := inferInstance
  exact isStrongGenerator_of_dense_comp (inclusion C κ) (𝟭 C)

/-- The same small core strongly generates the enlarged continuous presheaves. -/
theorem isStrongGenerator_coreImage :
    (ObjectProperty.ofObj (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ).obj).IsStrongGenerator := by
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  let H := (isContinuous.{w, v} C κ).ι
  have : (G ⋙ H).IsDense := Functor.IsDense.of_iso (inclusionCompRestrictedULiftYonedaIso.{w, v} C κ).symm
  exact isStrongGenerator_of_dense_comp G H

/-- The images of the original core objects are presentable at the same lifted rank. -/
theorem isCardinalPresentable_coreImage (A : Core C κ) :
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable ((inclusion C κ ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A)
      (Cardinal.lift.{max (w + 1) v} κ) := by
  let rank := Cardinal.lift.{max (w + 1) v} κ
  let : Fact rank.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ
  let H := (isContinuous.{w, max (w + 1) v} C κ).ι
  have : H.IsCardinalAccessible rank := by
    dsimp only [H]
    rw [isContinuous_eq_isLocal]
    exact MorphismProperty.isCardinalAccessible_ι_isLocal _ _
      (fun {_ _} f hf ↦ comparisonMaps_presentable.{w, v} C κ f hf)
  have : IsCardinalPresentable (H.obj (G.obj A)) rank :=
    isCardinalPresentable_of_iso
      ((inclusionCompRestrictedULiftYonedaIso.{w, max (w + 1) v} C κ).symm.app A) rank
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let e : coyoneda.obj (op (G.obj A)) ≅ H ⋙ coyoneda.obj (op (H.obj (G.obj A))) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso ff.homEquiv) (by
      intro X Y f
      ext g
      exact H.map_comp _ _)
  exact Functor.isCardinalAccessible_of_natIso e.symm rank

private def coreCoyonedaIso (P : (isContinuous.{w, v} C κ).FullSubcategory) :
    (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ).op ⋙ coyoneda.flip.obj P ≅ P.obj := by
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  let H := (isContinuous.{w, v} C κ).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let e : G ⋙ H ≅ uliftYoneda.{v} := inclusionCompRestrictedULiftYonedaIso.{w, v} C κ
  refine NatIso.ofComponents (fun X ↦ Equiv.toIso
    (ff.homEquiv.trans ((Iso.homCongr (e.app X.unop) (Iso.refl (H.obj P))).trans uliftYonedaEquiv))) ?_
  intro X Y f
  ext g
  change uliftYonedaEquiv ((e.app Y.unop).inv ≫ H.map (G.map f.unop ≫ g) ≫ 𝟙 _) =
    P.obj.map f (uliftYonedaEquiv ((e.app X.unop).inv ≫ H.map g ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id, H.map_comp, ← Category.assoc]
  change uliftYonedaEquiv ((e.inv.app Y.unop ≫ (G ⋙ H).map f.unop) ≫ H.map g) = _
  rw [← e.inv.naturality f.unop, Category.assoc]
  exact (uliftYonedaEquiv_naturality _ _).symm

/-- The image of a colimit with fewer than `κ` arrows in the small core is
still a colimit in the enlarged continuous presheaves. -/
theorem preservesColimitsOfShape_coreImage {I : Type w} [SmallCategory I]
    (hI : HasCardinalLT (Arrow I) κ) :
    PreservesColimitsOfShape I (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ) := by
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  constructor
  intro D
  constructor
  intro c hc
  refine ⟨isColimitOfOp ?_⟩
  apply isLimitOfReflects coyoneda
  apply evaluationJointlyReflectsLimits
  intro P
  change IsLimit ((G.op ⋙ coyoneda.flip.obj P).mapCone c.op)
  let : PreservesLimitsOfShape Iᵒᵖ P.obj := P.property I hI
  let := preservesLimitsOfShape_of_natIso (coreCoyonedaIso C κ P).symm (J := Iᵒᵖ)
  exact isLimitOfPreserves _ hc.op

/-- The representables over each continuous presheaf form a category filtered
at the lifted rank. Every smaller diagram of representables has a cocone
obtained from its colimit in the original core. -/
theorem isCardinalFiltered_coreImage (P : (isContinuous.{w, v} C κ).FullSubcategory) :
    letI : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalFiltered (CostructuredArrow (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ) P)
      (Cardinal.lift.{v} κ) := by
  let : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  constructor
  intro I _ D hI
  have hI₀ : HasCardinalLT (Arrow I) κ := (hasCardinalLT_lift_iff (Arrow I) κ).1 hI
  let : Small.{w} (Arrow I) := hI₀.small
  let : Small.{w} I := small_of_small_arrow I
  let : LocallySmall.{w} I := locallySmall_of_small_arrow I
  let J := ShrinkHoms.{w} (Shrink.{w} I)
  let e : I ≌ J := (Shrink.equivalence.{w} I).trans (ShrinkHoms.equivalence.{w} (Shrink.{w} I))
  have hJ : HasCardinalLT (Arrow J) κ := by simpa [J] using hI₀
  let F := e.inverse ⋙ D
  let d := F ⋙ CostructuredArrow.proj G P
  let := hasColimitsOfShape_core C κ hJ
  let := preservesColimitsOfShape_coreImage.{w, v} C κ hJ
  let t : Cocone (d ⋙ G) := Cocone.mk P
    { app := fun j ↦ (F.obj j).hom
      naturality := by
        intro j k f
        change G.map (d.map f) ≫ (F.obj k).hom = (F.obj j).hom ≫ 𝟙 P
        rw [Category.comp_id]
        exact CostructuredArrow.w (F.map f) }
  let hc := isColimitOfPreserves G (colimit.isColimit d)
  let c : Cocone F := Cocone.mk (CostructuredArrow.mk (hc.desc t))
    { app := fun j ↦ CostructuredArrow.homMk (colimit.ι d j) (hc.fac t j)
      naturality := by
        intro j k f
        ext
        change d.map f ≫ colimit.ι d k = colimit.ι d j ≫ 𝟙 _
        rw [Category.comp_id, colimit.w] }
  exact ⟨(Cocone.equivalenceOfReindexing e.symm (Iso.refl _)).inverse.obj c⟩

/-- Every enlarged continuous presheaf is a lifted-rank filtered colimit of
images of the original presentable core. -/
theorem exists_cardinalFilteredCoreImagePresentation
    (P : (isContinuous.{w, v} C κ).FullSubcategory) :
    letI : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    ∃ (I : Type (max w v)) (_ : SmallCategory I) (_ : IsCardinalFiltered I (Cardinal.lift.{v} κ)),
      Nonempty (ObjectProperty.ColimitOfShape
        (ObjectProperty.ofObj (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ).obj) I P) := by
  let rank := Cardinal.lift.{v} κ
  let : Fact rank.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  let H := (isContinuous.{w, v} C κ).ι
  let : (G ⋙ H).IsDense := Functor.IsDense.of_iso (inclusionCompRestrictedULiftYonedaIso.{w, v} C κ).symm
  let : IsCardinalFiltered (CostructuredArrow G P) rank := isCardinalFiltered_coreImage C κ P
  let J := CostructuredArrow (G ⋙ H) (H.obj P)
  let : IsCardinalFiltered J rank :=
    IsCardinalFiltered.of_equivalence rank (CostructuredArrow.post G H P).asEquivalence
  let e : J ≌ AsSmall.{max w v} J := AsSmall.equiv
  exact ⟨AsSmall.{max w v} J, inferInstance, IsCardinalFiltered.of_equivalence rank e,
    ⟨(coreColimitOfDenseComp G H P).reindex e.inverse⟩⟩

private abbrev Enlarged := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory

private abbrev comparison : C ⥤ Enlarged.{w, v} C κ :=
  toContinuousPresheaves.{w, max (w + 1) v} C κ

private theorem mem_essImage_of_retract {A B : Type*} [Category* A] [Category* B]
    [HasCoequalizers A] (F : A ⥤ B) [F.Full] [F.Faithful]
    {X Y : B} (r : Retract X Y) (hY : F.essImage Y) : F.essImage X := by
  obtain ⟨A₀, ⟨e⟩⟩ := hY
  let s := r.trans (Retract.ofIso e.symm)
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let p := ff.preimage (s.r ≫ s.i)
  have hp : p ≫ p = p := ff.map_injective (by simp [p, Category.assoc])
  have hA : IsIdempotentComplete Aᵒᵖ :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent Aᵒᵖ).2
      (fun _ _ _ ↦ inferInstance)
  let : IsIdempotentComplete A := Idempotents.isIdempotentComplete_of_isIdempotentComplete_opposite hA
  obtain ⟨Z, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split A₀ p hp
  have h₁ : F.map i ≫ F.map q = 𝟙 _ := by rw [← F.map_comp, hiq, F.map_id]
  have h₂ : F.map q ≫ F.map i = s.r ≫ s.i := by rw [← F.map_comp, hqi, ff.map_preimage]
  refine ⟨Z, ⟨{ hom := F.map i ≫ s.r, inv := s.i ≫ F.map q, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · rw [Category.assoc, ← Category.assoc s.r, ← h₂, Category.assoc, h₁, Category.comp_id, h₁]
  · rw [Category.assoc, ← Category.assoc (F.map q), h₂, Category.assoc, s.retract, Category.comp_id,
      s.retract]

private theorem mem_essImage_of_lifted_coreRank (P : Enlarged.{w, v} C κ)
    [Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular]
    [IsCardinalPresentable P (Cardinal.lift.{max (w + 1) v} κ)] :
    (comparison.{w, v} C κ).essImage P := by
  let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
  let := ff.full
  let := ff.faithful
  obtain ⟨I, _, _, ⟨p⟩⟩ := exists_cardinalFilteredCoreImagePresentation.{w, max (w + 1) v} C κ P
  obtain ⟨i, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    (Cardinal.lift.{max (w + 1) v} κ) p.isColimit (𝟙 P)
  obtain ⟨A, hA⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj i)
  exact mem_essImage_of_retract (comparison.{w, v} C κ) ⟨f, p.ι.app i, hf⟩ (by
    exact ⟨(inclusion C κ).obj A, ⟨eqToIso hA⟩⟩)

private theorem mem_essImage_of_sharplyLT (μ : Cardinal.{w}) [Fact μ.IsRegular]
    [Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular]
    [Fact (Cardinal.lift.{max (w + 1) v} μ).IsRegular]
    (hμ : (Cardinal.lift.{max (w + 1) v} κ).SharplyLT (Cardinal.lift.{max (w + 1) v} μ))
    (P : Enlarged.{w, v} C κ) [IsCardinalPresentable P (Cardinal.lift.{max (w + 1) v} μ)] :
    (comparison.{w, v} C κ).essImage P := by
  let F := comparison.{w, v} C κ
  let ff : F.FullyFaithful := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
  let : F.Full := ff.full
  let : F.Faithful := ff.faithful
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  obtain ⟨Y, r, I, _, _, hI, ⟨p⟩⟩ := hμ.exists_retract_of_isCardinalPresentable P
  have hI₀ : HasCardinalLT (Arrow I) μ :=
    (hasCardinalLT_arrow_iff_of_isThin I μ (Cardinal.IsRegular.aleph0_le Fact.out)).2
      ((hasCardinalLT_lift_iff I μ).1 hI)
  let : Small.{w} (Arrow I) := hI₀.small
  let : Small.{w} I := small_of_small_arrow I
  let : LocallySmall.{w} I := locallySmall_of_small_arrow I
  let : EssentiallySmall.{w} I := essentiallySmall_of_small_of_locallySmall I
  let J := SmallModel.{w} I
  let e := equivSmallModel.{w} I
  let : IsCardinalFiltered J (Cardinal.lift.{max (w + 1) v} κ) :=
    IsCardinalFiltered.of_equivalence _ e
  let : IsCardinalFiltered J κ := ⟨fun D b ↦
    ⟨IsCardinalFiltered.cocone D ((hasCardinalLT_lift_iff _ κ).2 b)⟩⟩
  let D := e.inverse ⋙ p.diag
  have hD (j : J) : F.essImage (D.obj j) := by
    have : IsCardinalPresentable (D.obj j) (Cardinal.lift.{max (w + 1) v} κ) :=
      p.prop_diag_obj (e.inverse.obj j)
    exact mem_essImage_of_lifted_coreRank C κ (D.obj j)
  let D₀ := Functor.essImage.liftFunctor D F hD
  let eD := Functor.essImage.liftFunctorCompIso D F hD
  let := preservesColimitsOfShape_toContinuousPresheaves.{w, max (w + 1) v} C κ J
  have hc₁ := isColimitOfPreserves F (colimit.isColimit D₀)
  let c₂ := (Cocone.precompose eD.hom).obj (p.cocone.whisker e.inverse)
  have hc₂ : IsColimit c₂ :=
    (IsColimit.precomposeHomEquiv eD _).2 (p.isColimit.whiskerEquivalence e.symm)
  exact mem_essImage_of_retract F r ⟨colimit D₀, ⟨hc₁.coconePointUniqueUpToIso hc₂⟩⟩

private theorem isCardinalPresentable_of_core_object (X : C) (hX : IsCardinalPresentable X κ)
    [Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular] :
    IsCardinalPresentable ((comparison.{w, v} C κ).obj X) (Cardinal.lift.{max (w + 1) v} κ) := by
  let X₀ : (isCardinalPresentable C κ).FullSubcategory := ⟨X, hX⟩
  let e := equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory
  refine @isCardinalPresentable_of_iso _ _ _ _ ((comparison.{w, v} C κ).mapIso
    ((isCardinalPresentable C κ).ι.mapIso (e.unitIso.symm.app X₀))) _ _ ?_
  exact isCardinalPresentable_coreImage.{w, v} C κ (e.functor.obj X₀)

/-- The actual universe enlargement preserves all original-small colimits.
The colimit in the enlarged category descends at a common sharp presentability
rank for the given diagram. -/
theorem preservesColimitsOfSize_toContinuousPresheaves :
    PreservesColimitsOfSize.{w, w} (toContinuousPresheaves.{w, max (w + 1) v} C κ) := by
  let F := comparison.{w, v} C κ
  let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
  let : F.Full := ff.full
  let : F.Faithful := ff.faithful
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let : HasColimitsOfSize.{w, w} (Enlarged.{w, v} C κ) :=
    hasColimitsOfSizeShrink.{w, w, max (w + 1) v, max (w + 1) v} _
  refine { preservesColimitsOfShape := fun {I} _ ↦ { preservesColimit := fun {D} ↦ ?_ } }
  choose J catJ filtJ p using fun i : I ↦
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape (D.obj i)
  let (i : I) : SmallCategory (J i) := catJ i
  let (i : I) : IsCardinalFiltered (J i) κ := filtJ i
  let q (i : I) := (p i).some
  let S := Arrow I ⊕ (Σ i : I, Arrow (J i))
  let μ := max (Cardinal.mk S) κ
  let θ := Order.succ ((2 : Cardinal.{w}) ^ μ)
  have hκμ : κ ≤ μ := le_max_right _ _
  have hμInf := (Cardinal.IsRegular.aleph0_le (show κ.IsRegular from Fact.out)).trans hκμ
  let : Fact θ.IsRegular := ⟨Cardinal.isRegular_succ (hμInf.trans (Cardinal.cantor μ).le)⟩
  let : Fact (Cardinal.lift.{max (w + 1) v} θ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have ht : μ < θ := by simpa only [θ, Order.lt_succ_iff] using (Cardinal.cantor μ).le
  have hS : HasCardinalLT S θ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2
    (lt_of_le_of_lt (le_max_left _ _) ht)
  have hsharp : (Cardinal.lift.{max (w + 1) v} κ).SharplyLT (Cardinal.lift.{max (w + 1) v} θ) := by
    simpa only [θ, Cardinal.lift_succ, Cardinal.lift_two_power] using
      Cardinal.SharplyLT.succ_two_pow_of_le (Cardinal.lift_le.2 hκμ)
        (show Cardinal.aleph0 ≤ Cardinal.lift.{max (w + 1) v} μ from
          by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.2 hμInf)
  have (i : I) : IsCardinalPresentable ((D ⋙ F).obj i) (Cardinal.lift.{max (w + 1) v} θ) := by
    let := preservesColimitsOfShape_toContinuousPresheaves.{w, max (w + 1) v} C κ (J i)
    have (j : J i) : IsCardinalPresentable (((q i).diag ⋙ F).obj j)
        (Cardinal.lift.{max (w + 1) v} θ) := by
      change IsCardinalPresentable (F.obj ((q i).diag.obj j)) (Cardinal.lift.{max (w + 1) v} θ)
      let : IsCardinalPresentable (F.obj ((q i).diag.obj j)) (Cardinal.lift.{max (w + 1) v} κ) :=
        isCardinalPresentable_of_core_object.{w, v} C κ _ ((q i).prop_diag_obj j)
      exact isCardinalPresentable_of_le _ (Cardinal.lift_le.2 (hκμ.trans ht.le))
    have hJ : HasCardinalLT (Arrow (J i)) θ := hS.of_injective
      (fun j ↦ Sum.inr ⟨i, j⟩) (fun _ _ h ↦ by injection h with h; simpa using h)
    exact isCardinalPresentable_of_isColimit _ (isColimitOfPreserves F (q i).isColimit) _
      ((hasCardinalLT_lift_iff _ _).2 hJ)
  have hI : HasCardinalLT (Arrow I) θ := hS.of_injective Sum.inl Sum.inl_injective
  let : IsCardinalPresentable (colimit (D ⋙ F)) (Cardinal.lift.{max (w + 1) v} θ) :=
    isCardinalPresentable_of_isColimit _ (colimit.isColimit _) _ ((hasCardinalLT_lift_iff _ _).2 hI)
  obtain ⟨X, ⟨e⟩⟩ := mem_essImage_of_sharplyLT.{w, v} C κ θ hsharp (colimit (D ⋙ F))
  let c : Cocone D := Cocone.mk X
    { app := fun i ↦ ff.preimage (colimit.ι (D ⋙ F) i ≫ e.inv)
      naturality := by
        intro i j f
        apply ff.map_injective
        change F.map (D.map f ≫ ff.preimage (colimit.ι (D ⋙ F) j ≫ e.inv)) =
          F.map (ff.preimage (colimit.ι (D ⋙ F) i ≫ e.inv) ≫ 𝟙 X)
        rw [Category.comp_id, F.map_comp, ff.map_preimage, ff.map_preimage, ← Category.assoc]
        change ((D ⋙ F).map f ≫ colimit.ι (D ⋙ F) j) ≫ e.inv = _
        rw [colimit.w] }
  have hc : IsColimit (F.mapCocone c) := (colimit.isColimit (D ⋙ F)).ofIsoColimit
    (Cocone.ext e.symm (fun i ↦ by
      change colimit.ι (D ⋙ F) i ≫ e.inv = F.map (ff.preimage _)
      rw [ff.map_preimage]))
  exact preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects F hc) hc

end

end HigherToposTheory.PresentableUniverseCore
