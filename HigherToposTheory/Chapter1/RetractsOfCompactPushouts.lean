module

public import HigherToposTheory.Chapter1.OrdinaryPresentability
public import HigherToposTheory.Chapter3.MarkedAnodyne
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Retracts of pushouts of compact arrows

For [HTT Lemma A.1.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=823),
use compactness of the cell endpoints to lift and then enforce idempotence on
the same cell at a later stage. Splitting that idempotent yields the compact
arrow whose pushout is the original retract.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

private theorem splitPushout
    {A B D X Y Z : C} {f : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {g : X ⟶ Y}
    (sq : IsPushout f a b g)
    {p : B ⟶ D} {i : D ⟶ B} {q : Y ⟶ Z} {j : Z ⟶ Y}
    (hi : i ≫ p = 𝟙 D) (hj : j ≫ q = 𝟙 Z)
    (hf : f ≫ p ≫ i = f) (hg : g ≫ q ≫ j = g)
    (hb : p ≫ i ≫ b = b ≫ q ≫ j) :
    IsPushout (f ≫ p) a (i ≫ b ≫ q) (g ≫ q) := by
  have w : (f ≫ p) ≫ (i ≫ b ≫ q) = a ≫ g ≫ q := by
    rw [Category.assoc, reassoc_of% hf, sq.w_assoc]
  let desc (s : PushoutCocone (f ≫ p) a) : Y ⟶ s.pt :=
    sq.desc (p ≫ s.inl) s.inr (by simpa only [Category.assoc] using s.condition)
  have left (s : PushoutCocone (f ≫ p) a) : b ≫ desc s = p ≫ s.inl := by
    simp [desc]
  have right (s : PushoutCocone (f ≫ p) a) : g ≫ desc s = s.inr := by
    simp [desc]
  have ib (s : PushoutCocone (f ≫ p) a) : i ≫ b ≫ q ≫ j ≫ desc s = s.inl := by
    rw [← reassoc_of% hb, reassoc_of% hi, left, reassoc_of% hi]
  have gq (s : PushoutCocone (f ≫ p) a) : g ≫ q ≫ j ≫ desc s = s.inr := by
    rw [reassoc_of% hg, right]
  refine IsPushout.of_isColimit' ⟨w⟩
    (PushoutCocone.IsColimit.mk _ (fun s ↦ j ≫ desc s) ?_ ?_ ?_)
  · intro s
    simpa only [Category.assoc] using ib s
  · intro s
    simpa only [Category.assoc] using gq s
  · intro s m hm₁ hm₂
    have hm : q ≫ m = desc s := by
      apply sq.hom_ext
      · rw [left]
        calc
          b ≫ q ≫ m = (p ≫ i ≫ b) ≫ q ≫ m := by
            rw [hb, Category.assoc, Category.assoc, reassoc_of% hj]
          _ = p ≫ s.inl := by simp only [Category.assoc] at hm₁ ⊢; rw [hm₁]
      · rw [right]
        simpa only [Category.assoc] using hm₂
    rw [← hm, reassoc_of% hj]

private theorem isCardinalPresentable_of_pushout
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [LocallySmall.{w} C]
    {A B X Y : C} [IsCardinalPresentable A κ] [IsCardinalPresentable B κ]
    [IsCardinalPresentable X κ]
    {f : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {g : X ⟶ Y}
    (sq : IsPushout f a b g) : IsCardinalPresentable Y κ := by
  have (k : WalkingSpan) : IsCardinalPresentable ((span f a).obj k) κ := by
    cases k with
    | none => exact ‹IsCardinalPresentable A κ›
    | some p => cases p
                · exact ‹IsCardinalPresentable B κ›
                · exact ‹IsCardinalPresentable X κ›
  exact isCardinalPresentable_of_isColimit _ sq.isColimit κ
    (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le)

private theorem descendSplitPushout
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [LocallySmall.{w} C] [HasPushouts C]
    [HasCoequalizers C]
    {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ]
    {F : J ⥤ C} {xc : Cocone F} (hxc : IsColimit xc)
    (hc : ∀ j, IsCardinalPresentable (F.obj j) κ)
    {A B Y Z : C} [IsCardinalPresentable A κ] [IsCardinalPresentable B κ]
    {f : A ⟶ B} {a : A ⟶ xc.pt} {b : B ⟶ Y} {g : xc.pt ⟶ Y} (sq : IsPushout f a b g)
    {g' : xc.pt ⟶ Z} (i : Z ⟶ Y) (p : Y ⟶ Z)
    (hi : i ≫ p = 𝟙 Z) (hgi : g' ≫ i = g) (hgp : g ≫ p = g') :
    ∃ (U V : C) (d : U ⟶ V) (u : U ⟶ xc.pt) (v : V ⟶ Z),
      IsCardinalPresentable U κ ∧ IsCardinalPresentable V κ ∧
      IsPushout d u v g' ∧ weakSaturation.{w} (MorphismProperty.single f) d := by
  -- Make the attaching map compatible with the entire tail above a chosen stage.
  obtain ⟨start, a₀, ha₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hxc a
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : IsConnected (Under start) := IsFiltered.isConnected _
  let K := Under.forget start ⋙ F
  let c := xc.whisker (Under.forget start)
  have hK : IsColimit c := (Functor.Final.isColimitWhiskerEquiv (Under.forget start) xc).symm hxc
  let att : (Functor.const (Under start)).obj A ⟶ K :=
    { app j := a₀ ≫ F.map j.hom
      naturality j k u := by
        change 𝟙 A ≫ (a₀ ≫ F.map k.hom) = (a₀ ≫ F.map j.hom) ≫ F.map u.right
        rw [Category.id_comp, Category.assoc, ← F.map_comp, Under.w u] }
  have att_leg (j : Under start) : att.app j ≫ c.ι.app j = a := by
    change (a₀ ≫ F.map j.hom) ≫ xc.ι.app j.right = a
    rw [Category.assoc, xc.w, ha₀]
  -- Push out pointwise. The colimit is the original square with its supplied legs.
  let gen := (Functor.const (Under start)).map f
  let E := pushout gen att
  let beta := pushout.inl gen att
  let gamma := pushout.inr gen att
  have push : IsPushout gen att beta gamma := IsPushout.of_hasPushout _ _
  let ec : Cocone E :=
    Cocone.mk Y (push.desc ((Functor.const _).map b) (c.ι ≫ (Functor.const _).map g) (by
      ext j
      change f ≫ b = att.app j ≫ c.ι.app j ≫ g
      rw [← Category.assoc, att_leg, sq.w]))
  have beta_leg (j : Under start) : beta.app j ≫ ec.ι.app j = b := by
    have h : beta ≫ ec.ι = (Functor.const (Under start)).map b := push.inl_desc _ _ _
    exact NatTrans.congr_app h j
  have gamma_leg (j : Under start) : gamma.app j ≫ ec.ι.app j = c.ι.app j ≫ g := by
    have h : gamma ≫ ec.ι = c.ι ≫ (Functor.const (Under start)).map g := push.inr_desc _ _ _
    exact NatTrans.congr_app h j
  have hec : IsColimit ec :=
    push.isColimitOfIsColimitOfIsPushout _ _ c ec
      (isColimitConstCocone _ _) (isColimitConstCocone _ _) hK sq
      (fun j ↦ by simp [gen]) (fun j ↦ by simpa using (att_leg j).symm)
      (fun j ↦ by simpa using (beta_leg j).symm)
      (fun j ↦ (gamma_leg j).symm)
  have stage (j : Under start) : IsPushout f (att.app j) (beta.app j) (gamma.app j) :=
    push.app j
  have root_compare (j : Under start) :
      IsPushout (gamma.app j) (c.ι.app j) (ec.ι.app j) g := by
    apply IsPushout.of_top _ (gamma_leg j) (stage j)
    rwa [att_leg, beta_leg]
  have beta_map {j k : Under start} (u : j ⟶ k) :
      beta.app j ≫ E.map u = beta.app k := by
    have h := (beta.naturality u).symm
    change beta.app j ≫ E.map u = 𝟙 B ≫ beta.app k at h
    simpa only [Category.id_comp] using h
  have presentable_constant (j : Under start) :
      IsCardinalPresentable (((Functor.const (Under start)).obj B).obj j) κ :=
    ‹IsCardinalPresentable B κ›
  let T := p ≫ i
  have T_root : g ≫ T = g := by rw [← Category.assoc, hgp, hgi]
  have T_idem : T ≫ T = T := by
    simp only [T, Category.assoc, reassoc_of% hi]
  -- Lift the image of the generator, then enforce compatibility on its source.
  obtain ⟨j, l, hl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hec (b ≫ T)
  have agree : (f ≫ l) ≫ ec.ι.app j = (att.app j ≫ gamma.app j) ≫ ec.ι.app j := by
    rw [Category.assoc, hl, sq.w_assoc, T_root, Category.assoc, gamma_leg,
      ← Category.assoc, att_leg]
  obtain ⟨k, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hec _ _ agree
  let target : E.obj k ⟶ E.obj k := (stage k).desc (l ≫ E.map u) (gamma.app k) (by
    rw [← Category.assoc, hu, Category.assoc, ← gamma.naturality, ← Category.assoc,
      ← att.naturality]
    simp)
  have target_beta : beta.app k ≫ target = l ≫ E.map u := by simp [target]
  have target_gamma : gamma.app k ≫ target = gamma.app k := by simp [target]
  have target_comp : target ≫ ec.ι.app k = ec.ι.app k ≫ T := by
    apply (stage k).hom_ext
    · rw [reassoc_of% target_beta, ec.w, hl, reassoc_of% beta_leg]
    · rw [reassoc_of% target_gamma, reassoc_of% gamma_leg, gamma_leg, T_root]
  -- The later-stage equality on the generator suffices for idempotence.
  have equal : (beta.app k ≫ target ≫ target) ≫ ec.ι.app k =
      (beta.app k ≫ target) ≫ ec.ι.app k := by
    calc
      _ = beta.app k ≫ target ≫ ec.ι.app k ≫ T := by
        simp only [Category.assoc, target_comp]
      _ = beta.app k ≫ ec.ι.app k ≫ T ≫ T := by rw [reassoc_of% target_comp]
      _ = _ := by rw [T_idem, ← target_comp]; simp only [Category.assoc]
  obtain ⟨n, m, hm⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hec _ _ equal
  let next : E.obj n ⟶ E.obj n := (stage n).desc (l ≫ E.map u ≫ E.map m) (gamma.app n) (by
    rw [← reassoc_of% target_beta, ← Category.assoc f, (stage k).w, Category.assoc,
      reassoc_of% target_gamma, ← gamma.naturality, ← Category.assoc, ← att.naturality]
    simp)
  have next_beta : beta.app n ≫ next = l ≫ E.map u ≫ E.map m := by simp [next]
  have next_gamma : gamma.app n ≫ next = gamma.app n := by simp [next]
  have next_map : target ≫ E.map m = E.map m ≫ next := by
    apply (stage k).hom_ext
    · rw [reassoc_of% target_beta, reassoc_of% beta_map m, next_beta]
    · rw [reassoc_of% target_gamma, ← reassoc_of% gamma.naturality m, next_gamma]
      exact (gamma.naturality m).symm
  have next_idem : next ≫ next = next := by
    apply (stage n).hom_ext
    · calc
        _ = beta.app k ≫ E.map m ≫ next ≫ next := by rw [reassoc_of% (beta_map m)]
        _ = beta.app k ≫ E.map m ≫ next := by
          simpa only [Category.assoc, next_map, reassoc_of% next_map] using hm
        _ = _ := by rw [reassoc_of% (beta_map m)]
    · rw [reassoc_of% next_gamma, next_gamma]
  have next_comp : next ≫ ec.ι.app n = ec.ι.app n ≫ T := by
    apply (stage n).hom_ext
    · rw [reassoc_of% next_beta, ec.w, ec.w, hl, reassoc_of% beta_leg]
    · rw [reassoc_of% next_gamma, reassoc_of% gamma_leg, gamma_leg, T_root]
  -- Split the stage idempotent using a coequalizer.
  let V := coequalizer next (𝟙 _)
  let retractionMap : E.obj n ⟶ V := coequalizer.π _ _
  let sectionMap : V ⟶ E.obj n := coequalizer.desc next (by rw [next_idem, Category.id_comp])
  have idem : retractionMap ≫ sectionMap = next := by simp [retractionMap, sectionMap]
  have split : sectionMap ≫ retractionMap = 𝟙 V := by
    rw [← cancel_epi retractionMap, Category.comp_id, ← Category.assoc, idem]
    simpa only [Category.id_comp] using coequalizer.condition next (𝟙 _)
  let d := gamma.app n ≫ retractionMap
  refine ⟨K.obj n, V, d, c.ι.app n, sectionMap ≫ ec.ι.app n ≫ p, hc n.right, ?_, ?_, ?_⟩
  · let : IsCardinalPresentable (K.obj n) κ := hc n.right
    let : IsCardinalPresentable (E.obj n) κ := isCardinalPresentable_of_pushout (stage n)
    exact (show Retract V (E.obj n) from ⟨sectionMap, retractionMap, split⟩).isCardinalPresentable κ
  · have h := splitPushout (root_compare n) split hi
      (by rw [idem, next_gamma]) T_root
      (by simpa only [← Category.assoc retractionMap, idem, T] using next_comp)
    simpa only [d, hgp] using h
  · let r : Retract (Arrow.mk d) (Arrow.mk (gamma.app n)) :=
      ⟨Arrow.homMk (𝟙 _) sectionMap (by
          change 𝟙 _ ≫ gamma.app n = (gamma.app n ≫ retractionMap) ≫ sectionMap
          rw [Category.id_comp, Category.assoc, idem, next_gamma]),
        Arrow.homMk (𝟙 _) retractionMap (by simp [d]), by ext <;> simp [split]⟩
    exact MorphismProperty.of_retract r
      ((weakSaturation.{w} (MorphismProperty.single f)).of_isPushout (stage n).flip
        (le_weakSaturation (MorphismProperty.single f) f (MorphismProperty.ofHoms.mk ())))

/-- HTT Lemma A.1.5.10. An arrow retract of a pushout of a compact arrow is itself
a pushout of a compact arrow in the weak saturation of that generator. The only
accessibility input consumed is a filtered presentation of the source of the retract. -/
theorem exists_compact_pushout_of_retract
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
    {A B X Y X' Y' : C} [IsCardinalPresentable A κ] [IsCardinalPresentable B κ]
    {f : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {g : X ⟶ Y}
    {g' : X' ⟶ Y'}
    (sq : IsPushout f a b g) (r : Retract (Arrow.mk g') (Arrow.mk g))
    (hAccessibility : ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ),
      (isCardinalPresentable C κ).colimitsOfShape J X') :
    ∃ (U V : C) (d : U ⟶ V) (u : U ⟶ X') (v : V ⟶ Y'),
      IsCardinalPresentable U κ ∧ IsCardinalPresentable V κ ∧
      IsPushout d u v g' ∧ weakSaturation.{w} (MorphismProperty.single f) d := by
  let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize.{w,w} C
  -- Base change along the source retraction makes the split take place under X'.
  let up := pushout.inl g r.r.left
  let g₁ : X' ⟶ pushout g r.r.left := pushout.inr g r.r.left
  have sq₁ : IsPushout g r.r.left up g₁ := IsPushout.of_hasPushout _ _
  have hl : r.i.left ≫ r.r.left = 𝟙 X' := congr($(r.retract).left)
  have hr : r.i.right ≫ r.r.right = 𝟙 Y' := congr($(r.retract).right)
  let i : Y' ⟶ pushout g r.r.left := r.i.right ≫ up
  let p : pushout g r.r.left ⟶ Y' := sq₁.desc r.r.right g' r.r.w.symm
  have hu : up ≫ p = r.r.right := by simp [p]
  have hgp : g₁ ≫ p = g' := by simp [p]
  have hgi : g' ≫ i = g₁ := by
    have hw : r.i.left ≫ g = g' ≫ r.i.right := r.i.w
    change g' ≫ r.i.right ≫ up = g₁
    rw [← Category.assoc, ← hw, Category.assoc, sq₁.w, reassoc_of% hl]
    exact Category.id_comp g₁
  have hi : i ≫ p = 𝟙 Y' := by rw [Category.assoc, hu, hr]
  obtain ⟨J, _, _, ⟨pres⟩⟩ := hAccessibility
  exact descendSplitPushout pres.isColimit pres.prop_diag_obj
    (sq.paste_vert sq₁) i p hi hgi hgp

end HigherToposTheory
