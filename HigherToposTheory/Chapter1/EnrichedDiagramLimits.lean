module

public import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
public import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Pointwise limits and colimits of enriched diagrams

The ordinary category of enriched functors and enriched natural transformations has
pointwise conical limits if the target does. The dual construction uses preservation
by the enriched contravariant representables.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits Opposite MonoidalCategory

universe u v c a h i j

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type c} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A]

/-- The component in the given ordinary category of the enriched target. -/
def component {F G : EnrichedFunctorCategory V C A} (f : F ⟶ G) (x : C) :
    F.toEnrichedFunctor.obj x ⟶ G.toEnrichedFunctor.obj x :=
  (ForgetEnrichment.equivFunctor V A).map (app f x)

@[simp]
theorem component_id (F : EnrichedFunctorCategory V C A) (x : C) :
    component (𝟙 F) x = 𝟙 _ := by
  rw [component, app_id]
  exact (ForgetEnrichment.equivFunctor V A).map_id (ForgetEnrichment.of V _)

@[simp]
theorem component_comp {F G H : EnrichedFunctorCategory V C A} (f : F ⟶ G) (g : G ⟶ H) (x : C) :
    component (f ≫ g) x = component f x ≫ component g x := by
  rw [component, app_comp, Functor.map_comp]
  rfl

theorem component_naturality {F G : EnrichedFunctorCategory V C A} (f : F ⟶ G) (x y : C) :
    F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ (component f y) =
    G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (component f x) _ := by
  have he (z : C) : eHomEquiv V (component f z) = ForgetEnrichment.homTo V (app f z) :=
    (eHomEquiv V).apply_symm_apply _
  simp only [eHomWhiskerLeft, eHomWhiskerRight, he]
  simpa only [eHomWhiskerLeft, eHomWhiskerRight] using! naturality f x y

/-- Construct an enriched transformation from components in the given ordinary category
and the enriched naturality equations. -/
def homOfOrdinaryComponents {F G : EnrichedFunctorCategory V C A}
    (f : ∀ x, F.toEnrichedFunctor.obj x ⟶ G.toEnrichedFunctor.obj x)
    (hf : ∀ x y,
      F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ (f y) =
      G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (f x) _) : F ⟶ G :=
  homOfComponents (fun x ↦ ForgetEnrichment.homOf V (eHomEquiv V (f x))) (by
    simpa only [eHomWhiskerLeft, eHomWhiskerRight, ForgetEnrichment.homTo_homOf] using! hf)

@[simp]
theorem component_homOfOrdinaryComponents {F G : EnrichedFunctorCategory V C A}
    (f : ∀ x, F.toEnrichedFunctor.obj x ⟶ G.toEnrichedFunctor.obj x) (hf) (x : C) :
    component (homOfOrdinaryComponents f hf) x = f x := by
  rw [component, homOfOrdinaryComponents, app_homOfComponents]
  exact (eHomEquiv V).symm_apply_apply (f x)

theorem ordinaryComponent_ext {F G : EnrichedFunctorCategory V C A} {f g : F ⟶ G}
    (h : ∀ x, component f x = component g x) : f = g := by
  apply hom_ext
  intro x
  let E := ForgetEnrichment.equiv V (D := A)
  exact E.functor.map_injective (h x)

/-- Evaluation in the original target category. -/
@[simps]
abbrev evaluation (x : C) : EnrichedFunctorCategory V C A ⥤ A where
  obj F := F.toEnrichedFunctor.obj x
  map f := component f x

@[reassoc]
theorem eComp_middle {X Y Y' Z : A} (f : Y ⟶ Y') :
    eHomWhiskerLeft V X f ▷ (Y' ⟶[V] Z) ≫ eComp V X Y' Z =
    (X ⟶[V] Y) ◁ eHomWhiskerRight V f Z ≫ eComp V X Y Z := by
  simp only [eHomWhiskerLeft, eHomWhiskerRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    assoc, e_assoc, whisker_assoc_assoc, triangle_assoc_comp_right_inv_assoc]

section Limits

variable {J : Type j} [Category.{i} J] (F : J ⥤ EnrichedFunctorCategory V C A)
  (L : ∀ x : C, Cone (F ⋙ evaluation x)) (hL : ∀ x, IsLimit (L x))
  [∀ (x : C) (B : A), PreservesLimit (F ⋙ evaluation x) (eCoyoneda V B)]

/-- The enriched action on the limiting objects. -/
def limitHom (x y : C) : (x ⟶[V] y) ⟶ ((L x).pt ⟶[V] (L y).pt) :=
  (isLimitOfPreserves (eCoyoneda V (L x).pt) (hL y)).lift
    { pt := x ⟶[V] y
      π :=
        { app k := (F.obj k).toEnrichedFunctor.map x y ≫
            eHomWhiskerRight V ((L x).π.app k) _
          naturality k l f := by
            change 𝟙 _ ≫ _ = _ ≫ eHomWhiskerLeft V _ (component (F.map f) y)
            have w : (L x).π.app k ≫ component (F.map f) x = (L x).π.app l := (L x).w f
            rw [id_comp]
            symm
            calc
              _ = ((F.obj k).toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _
                    (component (F.map f) y)) ≫ eHomWhiskerRight V ((L x).π.app k) _ := by
                  simpa only [assoc] using! congrArg
                    (fun t ↦ (F.obj k).toEnrichedFunctor.map x y ≫ t)
                    (eHom_whisker_exchange V ((L x).π.app k) (component (F.map f) y)).symm
              _ = _ := by
                erw [component_naturality (F.map f) x y, assoc, ← eHomWhiskerRight_comp, w] } }

@[reassoc]
theorem limitHom_π (x y : C) (k : J) :
    limitHom F L hL x y ≫ eHomWhiskerLeft V (L x).pt ((L y).π.app k) =
      (F.obj k).toEnrichedFunctor.map x y ≫ eHomWhiskerRight V ((L x).π.app k) _ :=
  (isLimitOfPreserves (eCoyoneda V (L x).pt) (hL y)).fac _ k

/-- The pointwise limit with its enriched diagram action. -/
def pointwiseLimit : EnrichedFunctorCategory V C A :=
  of {
    obj x := (L x).pt
    map := limitHom F L hL
    map_id x := by
      apply (isLimitOfPreserves (eCoyoneda V (L x).pt) (hL x)).hom_ext
      intro k
      change (_ ≫ limitHom F L hL x x) ≫ eHomWhiskerLeft V _ ((L x).π.app k) =
        _ ≫ eHomWhiskerLeft V _ ((L x).π.app k)
      rw [assoc, limitHom_π, EnrichedFunctor.map_id_assoc]
      let f : (L x).pt ⟶ (F.obj k).toEnrichedFunctor.obj x := (L x).π.app k
      change eId V _ ≫ eHomWhiskerRight V f _ = eId V _ ≫ eHomWhiskerLeft V _ f
      have h₁ := eHomEquiv_comp V f (𝟙 _)
      have h₂ := eHomEquiv_comp V (𝟙 _) f
      simp only [comp_id, eHomEquiv_id] at h₁
      simp only [id_comp, eHomEquiv_id] at h₂
      simp only [eHomWhiskerRight, eHomWhiskerLeft, leftUnitor_inv_naturality_assoc,
        rightUnitor_inv_naturality_assoc, ← unitors_inv_equal, ← tensorHom_def_assoc,
        ← tensorHom_def'_assoc]
      exact h₁.symm.trans h₂
    map_comp x y z := by
      apply (isLimitOfPreserves (eCoyoneda V (L x).pt) (hL z)).hom_ext
      intro k
      change (_ ≫ limitHom F L hL x z) ≫ eHomWhiskerLeft V _ ((L z).π.app k) =
        (_ ≫ eComp V _ (L y).pt _) ≫ eHomWhiskerLeft V _ ((L z).π.app k)
      rw [assoc, limitHom_π, EnrichedFunctor.map_comp_assoc, eComp_eHomWhiskerRight,
        ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id, ← limitHom_π F L hL x y k]
      conv_rhs =>
        rw [assoc, eComp_eHomWhiskerLeft, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          comp_id, limitHom_π, tensorHom_def'_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
          whisker_exchange_assoc]
        erw [← eComp_middle (V := V) (X := (L x).pt)
          (Z := (F.obj k).toEnrichedFunctor.obj z) ((L y).π.app k),
          ← comp_whiskerRight_assoc, limitHom_π F L hL x y k]
      rw [limitHom_π F L hL x y k, tensorHom_def'_assoc]
      rfl }

/-- The limit cone with the original enriched transformations as projections. -/
def pointwiseLimitCone : Cone F where
  pt := pointwiseLimit F L hL
  π :=
    { app k := homOfOrdinaryComponents (fun x ↦ (L x).π.app k) (fun x y ↦ limitHom_π F L hL x y k)
      naturality k l f := ordinaryComponent_ext fun x ↦ by
        simpa using ((L x).w f).symm }

/-- Evaluating the pointwise limit cone recovers the chosen cone. -/
def mapConePointwiseLimitIso (x : C) :
    (evaluation x).mapCone (pointwiseLimitCone F L hL) ≅ L x :=
  Cone.ext (Iso.refl _) fun k ↦ by
    change component ((pointwiseLimitCone F L hL).π.app k) x =
      𝟙 (L x).pt ≫ (L x).π.app k
    simp [pointwiseLimitCone]

/-- A pointwise limiting cone constructed in the enriched category is a limit. -/
def pointwiseLimitIsLimit : IsLimit (pointwiseLimitCone F L hL) where
  lift s := homOfOrdinaryComponents (fun x ↦ (hL x).lift ((evaluation x).mapCone s)) (by
    intro x y
    apply (isLimitOfPreserves (eCoyoneda V (s.pt.toEnrichedFunctor.obj x)) (hL y)).hom_ext
    intro k
    let f (z : C) : s.pt.toEnrichedFunctor.obj z ⟶ (L z).pt :=
      (hL z).lift ((evaluation z).mapCone s)
    change (s.pt.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ (f y)) ≫
      eHomWhiskerLeft V _ ((L y).π.app k) =
      (limitHom F L hL x y ≫ eHomWhiskerRight V (f x) _) ≫
        eHomWhiskerLeft V _ ((L y).π.app k)
    have lift_π (z : C) : f z ≫ (L z).π.app k = component (s.π.app k) z := (hL z).fac _ k
    rw [assoc, ← eHomWhiskerLeft_comp, lift_π]
    calc
      _ = (F.obj k).toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (component (s.π.app k) x) _ :=
        component_naturality (s.π.app k) x y
      _ = _ := by
        rw [← lift_π, eHomWhiskerRight_comp, ← assoc, ← limitHom_π F L hL x y k,
          assoc]
        simpa only [assoc] using! congrArg (fun t ↦ limitHom F L hL x y ≫ t)
          (eHom_whisker_exchange V (f x) ((L y).π.app k)))
  fac s k := ordinaryComponent_ext fun x ↦ by
    simp [pointwiseLimitCone]
  uniq s f hf := ordinaryComponent_ext fun x ↦ by
    rw [component_homOfOrdinaryComponents]
    exact (hL x).uniq ((evaluation x).mapCone s) (component f x) fun k ↦ by
      simpa [pointwiseLimitCone] using congrArg (fun g ↦ component g x) (hf k)

/-- Limits in the enriched diagram category are computed by evaluation. -/
theorem hasLimitsOfShape_of_hasConicalLimits [Enriched.HasConicalLimitsOfShape J V A] :
    HasLimitsOfShape J (EnrichedFunctorCategory V C A) where
  has_limit F :=
    ⟨⟨pointwiseLimitCone F (fun x ↦ limit.cone (F ⋙ evaluation x)) (fun _ ↦ limit.isLimit _),
      pointwiseLimitIsLimit F _ _⟩⟩

/-- Evaluation preserves pointwise conical limits. -/
theorem evaluation_preservesLimitsOfShape [Enriched.HasConicalLimitsOfShape J V A] (x : C) :
    PreservesLimitsOfShape J (evaluation (V := V) (C := C) (A := A) x) where
  preservesLimit {F} := by
    let L (y : C) := limit.cone (F ⋙ evaluation y)
    let hL (y : C) := limit.isLimit (F ⋙ evaluation y)
    apply preservesLimit_of_preserves_limit_cone (pointwiseLimitIsLimit F L hL)
    exact (hL x).ofIsoLimit (mapConePointwiseLimitIso F L hL x).symm

end Limits

section Colimits

variable {J : Type j} [Category.{i} J] (F : J ⥤ EnrichedFunctorCategory V C A)
  (L : ∀ x : C, Cocone (F ⋙ evaluation x)) (hL : ∀ x, IsColimit (L x))
  [∀ (x : C) (B : A), PreservesLimit (F ⋙ evaluation x).op ((eHomFunctor V A).flip.obj B)]

/-- The enriched action on the pointwise colimit objects, determined by its restrictions
to the colimit inclusions. -/
def colimitHom (x y : C) : (x ⟶[V] y) ⟶ ((L x).pt ⟶[V] (L y).pt) :=
  (isLimitOfPreserves ((eHomFunctor V A).flip.obj (L y).pt)
    ((hL x).op)).lift
    { pt := x ⟶[V] y
      π :=
        { app k := (F.obj k.unop).toEnrichedFunctor.map x y ≫
            eHomWhiskerLeft V _ ((L y).ι.app k.unop)
          naturality k l f := by
            change 𝟙 _ ≫ _ = _ ≫ eHomWhiskerRight V (component (F.map f.unop) x) _
            have w : component (F.map f.unop) y ≫ (L y).ι.app k.unop = (L y).ι.app l.unop :=
              (L y).w f.unop
            rw [id_comp]
            symm
            calc
              _ = ((F.obj l.unop).toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _
                    (component (F.map f.unop) y)) ≫ eHomWhiskerLeft V _
                      ((L y).ι.app k.unop) := by
                  have hn := component_naturality (F.map f.unop) x y
                  calc
                    _ = ((F.obj k.unop).toEnrichedFunctor.map x y ≫
                          eHomWhiskerRight V (component (F.map f.unop) x) _) ≫
                            eHomWhiskerLeft V _ ((L y).ι.app k.unop) := by
                        simpa only [assoc] using! congrArg
                          (fun t ↦ (F.obj k.unop).toEnrichedFunctor.map x y ≫ t)
                          (eHom_whisker_exchange V (component (F.map f.unop) x)
                            ((L y).ι.app k.unop))
                    _ = _ := by rw [hn]
              _ = _ := by erw [assoc, ← eHomWhiskerLeft_comp, w] } }

@[reassoc]
theorem colimitHom_ι (x y : C) (k : J) :
    colimitHom F L hL x y ≫ eHomWhiskerRight V ((L x).ι.app k) (L y).pt =
      (F.obj k).toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ ((L y).ι.app k) :=
  (isLimitOfPreserves ((eHomFunctor V A).flip.obj (L y).pt)
    ((hL x).op)).fac _ (op k)

/-- The pointwise colimit with its enriched diagram action. -/
def pointwiseColimit : EnrichedFunctorCategory V C A :=
  of {
    obj x := (L x).pt
    map := colimitHom F L hL
    map_id x := by
      apply (isLimitOfPreserves ((eHomFunctor V A).flip.obj (L x).pt)
        ((hL x).op)).hom_ext
      intro k
      change (_ ≫ colimitHom F L hL x x) ≫ eHomWhiskerRight V ((L x).ι.app k.unop) _ =
        _ ≫ eHomWhiskerRight V ((L x).ι.app k.unop) _
      rw [assoc, colimitHom_ι, EnrichedFunctor.map_id_assoc]
      let f : (F.obj k.unop).toEnrichedFunctor.obj x ⟶ (L x).pt := (L x).ι.app k.unop
      change eId V _ ≫ eHomWhiskerLeft V _ f = eId V _ ≫ eHomWhiskerRight V f _
      have h₁ := eHomEquiv_comp V (𝟙 _) f
      have h₂ := eHomEquiv_comp V f (𝟙 _)
      simp only [id_comp, eHomEquiv_id] at h₁
      simp only [comp_id, eHomEquiv_id] at h₂
      simp only [eHomWhiskerRight, eHomWhiskerLeft, leftUnitor_inv_naturality_assoc,
        rightUnitor_inv_naturality_assoc, ← unitors_inv_equal, ← tensorHom_def_assoc,
        ← tensorHom_def'_assoc]
      exact h₁.symm.trans h₂
    map_comp x y z := by
      apply (isLimitOfPreserves ((eHomFunctor V A).flip.obj (L z).pt)
        ((hL x).op)).hom_ext
      intro k
      change (_ ≫ colimitHom F L hL x z) ≫ eHomWhiskerRight V ((L x).ι.app k.unop) _ =
        (_ ≫ eComp V _ (L y).pt _) ≫ eHomWhiskerRight V ((L x).ι.app k.unop) _
      rw [assoc, colimitHom_ι, EnrichedFunctor.map_comp_assoc, eComp_eHomWhiskerLeft,
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_id, ← colimitHom_ι F L hL y z k.unop]
      conv_rhs =>
        rw [assoc, eComp_eHomWhiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          comp_id, colimitHom_ι, tensorHom_def_assoc, comp_whiskerRight_assoc,
          ← whisker_exchange_assoc]
        erw [eComp_middle (V := V) (X := (F.obj k.unop).toEnrichedFunctor.obj x)
          (Z := (L z).pt) ((L y).ι.app k.unop),
          ← MonoidalCategory.whiskerLeft_comp_assoc, colimitHom_ι F L hL y z k.unop]
      rw [colimitHom_ι F L hL y z k.unop, tensorHom_def_assoc]
      rfl }

/-- The colimit cocone with the original enriched transformations as inclusions. -/
def pointwiseColimitCocone : Cocone F where
  pt := pointwiseColimit F L hL
  ι :=
    { app k := homOfOrdinaryComponents (fun x ↦ (L x).ι.app k)
        (fun x y ↦ (colimitHom_ι F L hL x y k).symm)
      naturality k l f := ordinaryComponent_ext fun x ↦ by
        simpa using (L x).w f }

/-- Evaluating the pointwise colimit cocone recovers the chosen cocone. -/
def mapCoconePointwiseColimitIso (x : C) :
    (evaluation x).mapCocone (pointwiseColimitCocone F L hL) ≅ L x :=
  Cocone.ext (Iso.refl _) fun k ↦ by
    change component ((pointwiseColimitCocone F L hL).ι.app k) x ≫ 𝟙 (L x).pt =
      (L x).ι.app k
    simp only [pointwiseColimitCocone, component_homOfOrdinaryComponents]
    exact comp_id _

/-- A pointwise colimiting cocone constructed in the enriched category is a colimit. -/
def pointwiseColimitIsColimit : IsColimit (pointwiseColimitCocone F L hL) where
  desc s := homOfOrdinaryComponents (fun x ↦ (hL x).desc ((evaluation x).mapCocone s)) (by
    intro x y
    apply (isLimitOfPreserves ((eHomFunctor V A).flip.obj (s.pt.toEnrichedFunctor.obj y))
      ((hL x).op)).hom_ext
    intro k
    let f (z : C) : (L z).pt ⟶ s.pt.toEnrichedFunctor.obj z :=
      (hL z).desc ((evaluation z).mapCocone s)
    change (colimitHom F L hL x y ≫ eHomWhiskerLeft V _ (f y)) ≫
      eHomWhiskerRight V ((L x).ι.app k.unop) _ =
      (s.pt.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (f x) _) ≫
        eHomWhiskerRight V ((L x).ι.app k.unop) _
    have ι_desc (z : C) : (L z).ι.app k.unop ≫ f z = component (s.ι.app k.unop) z :=
      (hL z).fac _ _
    rw [assoc, assoc, ← eHomWhiskerRight_comp, ι_desc]
    calc
      _ = colimitHom F L hL x y ≫ eHomWhiskerRight V ((L x).ι.app k.unop) _ ≫
          eHomWhiskerLeft V _ (f y) := by
        exact congrArg (fun t ↦ colimitHom F L hL x y ≫ t)
          (eHom_whisker_exchange V ((L x).ι.app k.unop) (f y))
      _ = _ := by
        erw [← assoc, colimitHom_ι F L hL x y k.unop, assoc, ← eHomWhiskerLeft_comp, ι_desc]
        exact component_naturality (s.ι.app k.unop) x y)
  fac s k := ordinaryComponent_ext fun x ↦ by
    simp [pointwiseColimitCocone]
  uniq s f hf := ordinaryComponent_ext fun x ↦ by
    rw [component_homOfOrdinaryComponents]
    exact (hL x).uniq ((evaluation x).mapCocone s) (component f x) fun k ↦ by
      simpa [pointwiseColimitCocone] using congrArg (fun g ↦ component g x) (hf k)

/-- Colimits in the enriched diagram category are computed by evaluation. -/
theorem hasColimitsOfShape_of_preservesLimit_op [HasColimitsOfShape J A]
    [∀ (D : J ⥤ A) (B : A), PreservesLimit D.op ((eHomFunctor V A).flip.obj B)] :
    HasColimitsOfShape J (EnrichedFunctorCategory V C A) where
  has_colimit F :=
    ⟨⟨pointwiseColimitCocone F (fun x ↦ colimit.cocone (F ⋙ evaluation x))
      (fun _ ↦ colimit.isColimit _), pointwiseColimitIsColimit F _ _⟩⟩

/-- Evaluation preserves pointwise conical colimits. -/
theorem evaluation_preservesColimitsOfShape [HasColimitsOfShape J A]
    [∀ (D : J ⥤ A) (B : A), PreservesLimit D.op ((eHomFunctor V A).flip.obj B)] (x : C) :
    PreservesColimitsOfShape J (evaluation (V := V) (C := C) (A := A) x) where
  preservesColimit {F} := by
    let L (y : C) := colimit.cocone (F ⋙ evaluation y)
    let hL (y : C) := colimit.isColimit (F ⋙ evaluation y)
    apply preservesColimit_of_preserves_colimit_cocone (pointwiseColimitIsColimit F L hL)
    exact (hL x).ofIsoColimit (mapCoconePointwiseColimitIso F L hL x).symm

end Colimits

end HigherToposTheory.EnrichedFunctorCategory
