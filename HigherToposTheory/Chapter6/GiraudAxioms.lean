module

public import HigherToposTheory.Chapter6.LeftExactPresheafLocalizations
import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Structural consequences of Giraud's axioms for ordinary categories

This module proves the structural consequences of Giraud's axioms
([HTT Proposition 6.1.0.1(C)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=546),
April 9, 2017, printed pp. 528–529) needed for the implication `(C) ⇒ (A)`, reusing
`hasLimitsOfSize_of_isLocallyPresentable` from
`HigherToposTheory.Chapter1.PerfectModelRecognition`:

1. `hasStrictInitialObjects_of_universalColimits`: initial objects are strict.
2. `mono_coprod_inl_of_giraud`, `coproductDisjoint_of_giraud`, `isColimitPullbackCoproduct`:
   binary disjointness plus universal colimits implies that all `w`-small coproducts are
   disjoint and universal (in particular, every coproduct injection is a monomorphism).
3. `isPullback_coprod_map_inl`, `mono_coprod_map_of_giraud`: coproducts of monomorphisms are
   monomorphisms and commute with pullbacks along coproduct injections.
4. `exists_pushout_isPullback_of_mono` and `balanced_of_giraud`: every monomorphism is the
   pullback of its cokernel pair (hence regular), and the category is balanced.
5. `effectiveEpi_of_epi_of_giraud`, `epi_pullback_snd_of_giraud`,
   `exists_epi_mono_factorization_of_giraud`: every epimorphism is an effective epimorphism
   (coequalizer of its kernel pair), epimorphisms are pullback-stable, and every morphism
   admits an `(effective epi, mono)` factorization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace HigherToposTheory

/-! ### Consequences of Giraud's axioms -/

section GiraudConsequences

variable {C : Type u} [Category.{v} C]

/-- Pullbacks exist under `HasUniversalOrdinarySmallColimits`. -/
lemma hasPullbacks_of_hasUniversalOrdinarySmallColimits
    (hU : HasUniversalOrdinarySmallColimits.{w} C) : HasPullbacks C := by
  have h (X Y Z : C) (f : X ⟶ Z) (g : Y ⟶ Z) : HasPullback f g := by
    obtain ⟨hA, _⟩ := hU g
    exact hA f
  exact hasPullbacks_of_hasLimit_cospan C

/-- Under `HasUniversalOrdinarySmallColimits`, `Over.pullback f` preserves `w`-small colimits. -/
lemma preservesColimitsOfSize_overPullback (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasPullbacks C] {S T : C} (f : T ⟶ S) :
    PreservesColimitsOfSize.{w, w} (Over.pullback f) :=
  (hU f).2

/-- Shrink `PreservesColimitsOfSize.{w, w}` to universe `0` (covering finite colimit shapes). -/
lemma preservesColimitsOfSize_zero_of_size {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (F : D₁ ⥤ D₂) [PreservesColimitsOfSize.{w, w} F] :
    PreservesColimitsOfSize.{0, 0} F :=
  ⟨fun {J} _ => preservesColimitsOfShape_of_equiv (ULiftHomULiftCategory.equiv.{w, w} J).symm F⟩

/-- In a category with universal small colimits and an initial object, initial objects are
strict: every morphism into an initial object is an isomorphism. -/
theorem isIso_to_isInitial_of_universalColimits (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    {I X : C} (hI : IsInitial I) (f : X ⟶ I) : IsIso f := by
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  have : PreservesColimitsOfSize.{w, w} (Over.pullback f) :=
    preservesColimitsOfSize_overPullback hU f
  have : PreservesColimitsOfSize.{0, 0} (Over.pullback f) :=
    preservesColimitsOfSize_zero_of_size (Over.pullback f)
  have hI_over : IsInitial (Over.mk (𝟙 I)) :=
    IsInitial.ofUniqueHom
      (fun Y => Over.homMk (hI.to Y.left) (hI.hom_ext _ _))
      (fun Y m => by ext1; exact hI.hom_ext _ _)
  have hpb_init : IsInitial ((Over.pullback f).obj (Over.mk (𝟙 I))) :=
    hI_over.isInitialObj (Over.pullback f)
  have hpb_initC : IsInitial ((Over.pullback f).obj (Over.mk (𝟙 I))).left :=
    hpb_init.isInitialObj (Over.forget X)
  have : IsIso (pullback.snd (𝟙 I) f) :=
    (IsPullback.of_hasPullback (𝟙 I) f).isIso_snd_of_isIso
  have hX_init : IsInitial X :=
    hpb_initC.ofIso (asIso (pullback.snd (𝟙 I) f))
  exact ⟨hI.to X, hX_init.hom_ext _ _, hI.hom_ext _ _⟩

/-- Every initial object is strict in a category with universal small colimits. -/
theorem hasStrictInitialObjects_of_universalColimits (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] : HasStrictInitialObjects C where
  out f hI := isIso_to_isInitial_of_universalColimits hU hI f

/-- Pulling back a `w`-small coproduct `∐ X` along `g : Y ⟶ ∐ X` exhibits `Y` as the coproduct
of the pullbacks `pullback (Sigma.ι X i) g`. -/
noncomputable def isColimitPullbackCoproduct (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    {ι : Type w} (X : ι → C) {Y : C} (g : Y ⟶ ∐ X) :
    IsColimit (Cofan.mk Y fun i : ι => pullback.snd (Sigma.ι X i) g) := by
  have : PreservesColimitsOfSize.{w, w} (Over.pullback g) :=
    preservesColimitsOfSize_overPullback hU g
  let D_over (i : ι) : Over (∐ X) := Over.mk (Sigma.ι X i)
  let c_over : Cofan D_over :=
    Cofan.mk (Over.mk (𝟙 (∐ X))) fun i => Over.homMk (Sigma.ι X i) (by dsimp [D_over]; simp)
  have hc_over : IsColimit c_over := by
    refine isColimitOfReflects (Over.forget (∐ X)) ?_
    let hcX := coproductIsCoproduct X
    exact
      { desc := fun s => hcX.desc (Cofan.mk s.pt fun i => s.ι.app ⟨i⟩)
        fac := fun s ⟨i⟩ => hcX.fac (Cofan.mk s.pt fun j => s.ι.app ⟨j⟩) ⟨i⟩
        uniq := fun s m hm => hcX.uniq (Cofan.mk s.pt fun j => s.ι.app ⟨j⟩) m (fun ⟨i⟩ => hm ⟨i⟩) }
  have hpb_C : IsColimit ((Over.forget Y).mapCocone ((Over.pullback g).mapCocone c_over)) :=
    isColimitOfPreserves (Over.forget Y) (isColimitOfPreserves (Over.pullback g) hc_over)
  have hiso_snd : IsIso (pullback.snd (𝟙 (∐ X)) g) :=
    (IsPullback.of_hasPullback (𝟙 (∐ X)) g).isIso_snd_of_isIso
  let ePt : ((Over.pullback g).obj (Over.mk (𝟙 (∐ X)))).left ≅ Y :=
    asIso (pullback.snd (𝟙 (∐ X)) g)
  refine Cofan.IsColimit.mk _
    (fun s => ePt.inv ≫ hpb_C.desc
      { pt := s.pt
        ι :=
          { app := fun ⟨i⟩ => s.inj i
            naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } })
    (fun s i => by
      change pullback.snd (Sigma.ι X i) g ≫ ePt.inv ≫ _ = s.inj i
      have hcomm : pullback.snd (Sigma.ι X i) g ≫ ePt.inv =
          ((Over.pullback g).map (c_over.inj i)).left := by
        rw [Iso.comp_inv_eq]
        exact (pullback.lift_snd _ _ _).symm
      rw [reassoc_of% hcomm]
      exact hpb_C.fac
        { pt := s.pt
          ι :=
            { app := fun ⟨j⟩ => s.inj j
              naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } } ⟨i⟩)
    (fun s m hm => by
      rw [Iso.eq_inv_comp]
      apply hpb_C.uniq
        { pt := s.pt
          ι :=
            { app := fun ⟨j⟩ => s.inj j
              naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } }
      rintro ⟨i⟩
      have hcomm : ((Over.pullback g).map (c_over.inj i)).left ≫ ePt.hom =
          pullback.snd (Sigma.ι X i) g :=
        pullback.lift_snd _ _ _
      change ((Over.pullback g).map (c_over.inj i)).left ≫ ePt.hom ≫ m = s.inj i
      rw [reassoc_of% hcomm]
      exact hm i)

/-- Pulling back a binary coproduct `A ⨿ B` along `g : Y ⟶ A ⨿ B` exhibits `Y` as the binary
coproduct of `pullback coprod.inl g` and `pullback coprod.inr g`. -/
noncomputable def isColimitPullbackBinaryCoproduct (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C]
    (A B : C) {Y : C} (g : Y ⟶ A ⨿ B) :
    IsColimit (BinaryCofan.mk (pullback.snd (coprod.inl : A ⟶ A ⨿ B) g)
      (pullback.snd (coprod.inr : B ⟶ A ⨿ B) g)) := by
  have : PreservesColimitsOfSize.{w, w} (Over.pullback g) :=
    preservesColimitsOfSize_overPullback hU g
  have : PreservesColimitsOfSize.{0, 0} (Over.pullback g) :=
    preservesColimitsOfSize_zero_of_size (Over.pullback g)
  let c_over : BinaryCofan (Over.mk (coprod.inl : A ⟶ A ⨿ B)) (Over.mk (coprod.inr : B ⟶ A ⨿ B)) :=
    BinaryCofan.mk (P := Over.mk (𝟙 (A ⨿ B)))
      (Over.homMk coprod.inl (by simp)) (Over.homMk coprod.inr (by simp))
  have hc_over : IsColimit c_over := by
    refine isColimitOfReflects (Over.forget (A ⨿ B)) ?_
    let hcAB := coprodIsCoprod A B
    exact
      { desc := fun s => hcAB.desc (BinaryCofan.mk (s.ι.app ⟨.left⟩) (s.ι.app ⟨.right⟩))
        fac := fun s b => by
          rcases b with ⟨_ | _⟩
          · exact hcAB.fac (BinaryCofan.mk (s.ι.app ⟨.left⟩) (s.ι.app ⟨.right⟩)) ⟨.left⟩
          · exact hcAB.fac (BinaryCofan.mk (s.ι.app ⟨.left⟩) (s.ι.app ⟨.right⟩)) ⟨.right⟩
        uniq := fun s m hm =>
          hcAB.uniq (BinaryCofan.mk (s.ι.app ⟨.left⟩) (s.ι.app ⟨.right⟩)) m
            (fun ⟨b⟩ => by cases b <;> [exact hm ⟨.left⟩; exact hm ⟨.right⟩]) }
  have hpb_C : IsColimit ((Over.forget Y).mapCocone ((Over.pullback g).mapCocone c_over)) :=
    isColimitOfPreserves (Over.forget Y) (isColimitOfPreserves (Over.pullback g) hc_over)
  have hiso_snd : IsIso (pullback.snd (𝟙 (A ⨿ B)) g) :=
    (IsPullback.of_hasPullback (𝟙 (A ⨿ B)) g).isIso_snd_of_isIso
  let ePt : ((Over.pullback g).obj (Over.mk (𝟙 (A ⨿ B)))).left ≅ Y :=
    asIso (pullback.snd (𝟙 (A ⨿ B)) g)
  refine BinaryCofan.isColimitMk
    (fun s => ePt.inv ≫ hpb_C.desc
      { pt := s.pt
        ι :=
          { app := fun b => match b with | ⟨.left⟩ => s.inl | ⟨.right⟩ => s.inr
            naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } })
    (fun s => by
      have hcomm : pullback.snd (coprod.inl : A ⟶ A ⨿ B) g ≫ ePt.inv =
          ((Over.pullback g).map c_over.inl).left := by
        rw [Iso.comp_inv_eq]
        exact (pullback.lift_snd _ _ _).symm
      rw [reassoc_of% hcomm]
      exact hpb_C.fac
        { pt := s.pt
          ι :=
            { app := fun b => match b with | ⟨.left⟩ => s.inl | ⟨.right⟩ => s.inr
              naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } }
        ⟨WalkingPair.left⟩)
    (fun s => by
      have hcomm : pullback.snd (coprod.inr : B ⟶ A ⨿ B) g ≫ ePt.inv =
          ((Over.pullback g).map c_over.inr).left := by
        rw [Iso.comp_inv_eq]
        exact (pullback.lift_snd _ _ _).symm
      rw [reassoc_of% hcomm]
      exact hpb_C.fac
        { pt := s.pt
          ι :=
            { app := fun b => match b with | ⟨.left⟩ => s.inl | ⟨.right⟩ => s.inr
              naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } }
        ⟨WalkingPair.right⟩)
    (fun s m hm₁ hm₂ => by
      rw [Iso.eq_inv_comp]
      apply hpb_C.uniq
        { pt := s.pt
          ι :=
            { app := fun b => match b with | ⟨.left⟩ => s.inl | ⟨.right⟩ => s.inr
              naturality := by rintro ⟨a⟩ ⟨b⟩ h; obtain rfl := Discrete.eq_of_hom h; simp } }
      rintro ⟨_ | _⟩
      · have hcomm : ((Over.pullback g).map c_over.inl).left ≫ ePt.hom =
            pullback.snd (coprod.inl : A ⟶ A ⨿ B) g := pullback.lift_snd _ _ _
        change ((Over.pullback g).map c_over.inl).left ≫ ePt.hom ≫ m = s.inl
        rw [reassoc_of% hcomm]
        exact hm₁
      · have hcomm : ((Over.pullback g).map c_over.inr).left ≫ ePt.hom =
            pullback.snd (coprod.inr : B ⟶ A ⨿ B) g := pullback.lift_snd _ _ _
        change ((Over.pullback g).map c_over.inr).left ≫ ePt.hom ≫ m = s.inr
        rw [reassoc_of% hcomm]
        exact hm₂)

/-- The canonical pushout square on `initial.to A` and `initial.to B` into `A ⨿ B`. -/
lemma isPushout_binaryCoproduct [HasInitial C] [HasBinaryCoproducts C] (A B : C) :
    IsPushout (initial.to A) (initial.to B) (coprod.inl : A ⟶ A ⨿ B) (coprod.inr : B ⟶ A ⨿ B) :=
  IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (initialIsInitial.hom_ext _ _)
    (fun s => coprod.desc s.inl s.inr) (fun _ => coprod.inl_desc _ _)
    (fun _ => coprod.inr_desc _ _) (fun _ _ h₁ h₂ => coprod.hom_ext
      (h₁.trans (coprod.inl_desc _ _).symm) (h₂.trans (coprod.inr_desc _ _).symm)))

/-- Under disjoint binary coproducts, `pullback coprod.inr coprod.inl` is initial. -/
noncomputable def isInitial_pullback_inr_inl (hD : HasDisjointBinaryCoproducts C)
    [HasInitial C] [HasBinaryCoproducts C] [HasPullbacks C] (A B : C) :
    IsInitial (pullback (coprod.inr : B ⟶ A ⨿ B) (coprod.inl : A ⟶ A ⨿ B)) := by
  have hpb : IsPullback (initial.to A) (initial.to B)
      (coprod.inl : A ⟶ A ⨿ B) (coprod.inr : B ⟶ A ⨿ B) :=
    hD initialIsInitial (isPushout_binaryCoproduct A B)
  exact initialIsInitial.ofIso hpb.flip.isoPullback

/-- Under universal colimits and disjoint binary coproducts, `coprod.inl : A ⟶ A ⨿ B` is a
monomorphism. -/
theorem mono_coprod_inl_of_giraud (hU : HasUniversalOrdinarySmallColimits.{w} C)
    (hD : HasDisjointBinaryCoproducts C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C] (A B : C) :
    Mono (coprod.inl : A ⟶ A ⨿ B) := by
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  have hc := isColimitPullbackBinaryCoproduct hU A B (coprod.inl : A ⟶ A ⨿ B)
  have hInit := isInitial_pullback_inr_inl hD A B
  let invSnd : A ⟶ pullback (coprod.inl : A ⟶ A ⨿ B) coprod.inl :=
    BinaryCofan.IsColimit.desc hc (𝟙 _) (hInit.to _)
  have hSndIso : IsIso (pullback.snd (coprod.inl : A ⟶ A ⨿ B) coprod.inl) := by
    refine ⟨invSnd, ?_, ?_⟩
    · simpa using BinaryCofan.IsColimit.inl_desc hc (𝟙 _) (hInit.to _)
    · apply BinaryCofan.IsColimit.hom_ext hc
      · rw [BinaryCofan.IsColimit.inl_desc_assoc hc]
        dsimp
        simp
      · exact hInit.hom_ext _ _
  let diag : A ⟶ pullback (coprod.inl : A ⟶ A ⨿ B) coprod.inl :=
    pullback.lift (𝟙 A) (𝟙 A) rfl
  have hdiag : diag ≫ pullback.snd (coprod.inl : A ⟶ A ⨿ B) coprod.inl = 𝟙 A :=
    pullback.lift_snd _ _ _
  have : IsIso (diag ≫ pullback.snd (coprod.inl : A ⟶ A ⨿ B) coprod.inl) := by
    rw [hdiag]; infer_instance
  have hdiag_iso : IsIso diag :=
    IsIso.of_isIso_comp_right diag (pullback.snd (coprod.inl : A ⟶ A ⨿ B) coprod.inl)
  have hfst_eq_snd : pullback.fst (coprod.inl : A ⟶ A ⨿ B) coprod.inl =
      pullback.snd (coprod.inl : A ⟶ A ⨿ B) coprod.inl := by
    rw [← cancel_epi diag, pullback.lift_fst, pullback.lift_snd]
  refine ⟨fun {Z} f g hfg => ?_⟩
  let u : Z ⟶ pullback (coprod.inl : A ⟶ A ⨿ B) coprod.inl := pullback.lift f g hfg
  calc
    f = u ≫ pullback.fst _ _ := (pullback.lift_fst f g hfg).symm
    _ = u ≫ pullback.snd _ _ := by rw [hfst_eq_snd]
    _ = g := pullback.lift_snd f g hfg

/-- Under universal colimits and disjoint binary coproducts, `coprod.inr : B ⟶ A ⨿ B` is a
monomorphism. -/
theorem mono_coprod_inr_of_giraud (hU : HasUniversalOrdinarySmallColimits.{w} C)
    (hD : HasDisjointBinaryCoproducts C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C] (A B : C) :
    Mono (coprod.inr : B ⟶ A ⨿ B) := by
  have : Mono (coprod.inl : B ⟶ B ⨿ A) := mono_coprod_inl_of_giraud hU hD B A
  have heq : (coprod.inr : B ⟶ A ⨿ B) = (coprod.inl : B ⟶ B ⨿ A) ≫ (coprod.braiding B A).hom := by
    simp
  rw [heq]
  infer_instance

/-- Every `w`-small coproduct is disjoint under universal colimits and disjoint binary
coproducts. -/
theorem coproductDisjoint_of_giraud (hU : HasUniversalOrdinarySmallColimits.{w} C)
    (hD : HasDisjointBinaryCoproducts C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] {ι : Type w} (X : ι → C) :
    CoproductDisjoint X := by
  classical
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  let rest (i : ι) : C := ∐ fun j : { j : ι // j ≠ i } => X j.1
  let splitIso (i : ι) : (∐ X) ≅ X i ⨿ rest i :=
    { hom := Sigma.desc fun k =>
        if hk : k = i then eqToHom (congrArg X hk) ≫ coprod.inl
        else Sigma.ι (fun j : { j : ι // j ≠ i } => X j.1) ⟨k, hk⟩ ≫ coprod.inr
      inv := coprod.desc (Sigma.ι X i) (Sigma.desc fun j => Sigma.ι X j.1)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro k
        rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
        by_cases hk : k = i
        · subst hk
          simp
        · simp only [hk, ↓reduceDIte, Category.assoc]
          change Sigma.ι (fun j : { j : ι // j ≠ i } => X j.1) ⟨k, hk⟩ ≫
            coprod.inr ≫ coprod.desc (Sigma.ι X i) (Sigma.desc fun j => Sigma.ι X j.1) = Sigma.ι X k
          rw [coprod.inr_desc, Sigma.ι_comp_desc]
      inv_hom_id := by
        apply coprod.hom_ext
        · simp
        · apply Sigma.hom_ext
          intro ⟨j, hj⟩
          simp [hj]
          rfl }
  have hmono (i : ι) : Mono (Sigma.ι X i) := by
    have : Mono (coprod.inl : X i ⟶ X i ⨿ rest i) :=
      mono_coprod_inl_of_giraud hU hD (X i) (rest i)
    have hfac : Sigma.ι X i = (coprod.inl : X i ⟶ X i ⨿ rest i) ≫ (splitIso i).inv := by
      simp [splitIso]
    rw [hfac]
    have : IsIso (splitIso i).inv := ⟨(splitIso i).hom, (splitIso i).inv_hom_id, (splitIso i).hom_inv_id⟩
    exact mono_comp (coprod.inl : X i ⟶ X i ⨿ rest i) (splitIso i).inv
  refine CoproductDisjoint.of_hasCoproduct
    (fun {i j} _ => PullbackCone.mk (pullback.fst (Sigma.ι X i) (Sigma.ι X j))
      (pullback.snd (Sigma.ι X i) (Sigma.ι X j)) pullback.condition)
    (fun {i j} _ => pullbackIsPullback _ _)
    (fun {i j} hij => ?_)
  let hpb_bin : IsPullback (initial.to (X i)) (initial.to (rest i))
      (coprod.inl : X i ⟶ X i ⨿ rest i) (coprod.inr : rest i ⟶ X i ⨿ rest i) :=
    hD initialIsInitial (isPushout_binaryCoproduct (X i) (rest i))
  have hcond : pullback.fst (Sigma.ι X i) (Sigma.ι X j) ≫ (coprod.inl : X i ⟶ X i ⨿ rest i) =
      (pullback.snd (Sigma.ι X i) (Sigma.ι X j) ≫
        Sigma.ι (fun k : { k : ι // k ≠ i } => X k.1) ⟨j, hij.symm⟩) ≫ coprod.inr := by
    have h1 : (coprod.inl : X i ⟶ X i ⨿ rest i) = Sigma.ι X i ≫ (splitIso i).hom := by
      simp [splitIso]
    have h2 : Sigma.ι (fun k : { k : ι // k ≠ i } => X k.1) ⟨j, hij.symm⟩ ≫ coprod.inr =
        Sigma.ι X j ≫ (splitIso i).hom := by
      simp [splitIso, hij.symm]
    rw [h1, Category.assoc, h2, ← Category.assoc, ← Category.assoc, pullback.condition]
  let toInit : pullback (Sigma.ι X i) (Sigma.ι X j) ⟶ ⊥_ C :=
    hpb_bin.lift _ _ hcond
  have : IsIso toInit := isIso_to_isInitial_of_universalColimits hU initialIsInitial toInit
  exact initialIsInitial.ofIso (asIso toInit).symm

/-- For any two morphisms `f : A ⟶ B` and `g : A' ⟶ B'`, the left inclusion square
`coprod.inl ≫ coprod.map f g = f ≫ coprod.inl` is a pullback square under universal colimits
and disjoint binary coproducts. -/
theorem isPullback_coprod_map_inl (hU : HasUniversalOrdinarySmallColimits.{w} C)
    (hD : HasDisjointBinaryCoproducts C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C]
    {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    IsPullback (coprod.inl : A ⟶ A ⨿ A') f (coprod.map f g) (coprod.inl : B ⟶ B ⨿ B') := by
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  have : Mono (coprod.inl : B ⟶ B ⨿ B') := mono_coprod_inl_of_giraud hU hD B B'
  let P := pullback (coprod.map f g) (coprod.inl : B ⟶ B ⨿ B')
  let p₁ : P ⟶ A ⨿ A' := pullback.fst _ _
  let p₂ : P ⟶ B := pullback.snd _ _
  have hc := isColimitPullbackBinaryCoproduct hU A A' p₁
  let P₂ := pullback (coprod.inr : A' ⟶ A ⨿ A') p₁
  have hInit_B := isInitial_pullback_inr_inl hD B B'
  have hP₂_init : IsInitial P₂ := by
    let toInit : P₂ ⟶ pullback (coprod.inr : B' ⟶ B ⨿ B') coprod.inl :=
      pullback.lift (pullback.fst (coprod.inr : A' ⟶ A ⨿ A') p₁ ≫ g)
        (pullback.snd (coprod.inr : A' ⟶ A ⨿ A') p₁ ≫ p₂) (by
          rw [Category.assoc, ← coprod.inr_map, ← Category.assoc,
            pullback.condition (f := coprod.inr) (g := p₁), Category.assoc,
            pullback.condition (f := coprod.map f g) (g := coprod.inl), ← Category.assoc])
    have : IsIso toInit := isIso_to_isInitial_of_universalColimits hU hInit_B toInit
    exact hInit_B.ofIso (asIso toInit).symm
  let u : A ⟶ P := pullback.lift (coprod.inl : A ⟶ A ⨿ A') f (by simp)
  let v : P ⟶ A :=
    BinaryCofan.IsColimit.desc hc (pullback.fst (coprod.inl : A ⟶ A ⨿ A') p₁) (hP₂_init.to A)
  have hv_inl : pullback.snd (coprod.inl : A ⟶ A ⨿ A') p₁ ≫ v =
      pullback.fst (coprod.inl : A ⟶ A ⨿ A') p₁ :=
    BinaryCofan.IsColimit.inl_desc hc _ _
  have hvu : u ≫ v = 𝟙 A := by
    let liftA : A ⟶ pullback (coprod.inl : A ⟶ A ⨿ A') p₁ :=
      pullback.lift (𝟙 A) u (by simp [u, p₁])
    calc
      u ≫ v = (liftA ≫ pullback.snd _ _) ≫ v := by simp [liftA]
      _ = liftA ≫ pullback.fst _ _ := by rw [Category.assoc, hv_inl]
      _ = 𝟙 A := pullback.lift_fst _ _ _
  have huv : v ≫ u = 𝟙 P := by
    apply BinaryCofan.IsColimit.hom_ext hc
    · dsimp
      rw [Category.comp_id, reassoc_of% hv_inl]
      apply pullback.hom_ext
      · simp [u, p₁, pullback.condition]
      · rw [← cancel_mono (coprod.inl : B ⟶ B ⨿ B')]
        simp only [Category.assoc, u, pullback.lift_snd]
        rw [← coprod.inl_map (g := g), ← Category.assoc,
          pullback.condition (f := coprod.inl) (g := p₁), Category.assoc, pullback.condition]
    · exact hP₂_init.hom_ext _ _
  have : IsIso u := ⟨v, hvu, huv⟩
  exact (IsPullback.of_hasPullback (coprod.map f g) (coprod.inl : B ⟶ B ⨿ B')).of_iso
    (asIso u).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [u]) (by simp [u]) (by simp) (by simp)

/-- Symmetric version for the right inclusion `coprod.inr`. -/
theorem isPullback_coprod_map_inr (hU : HasUniversalOrdinarySmallColimits.{w} C)
    (hD : HasDisjointBinaryCoproducts C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C]
    {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    IsPullback (coprod.inr : A' ⟶ A ⨿ A') g (coprod.map f g) (coprod.inr : B' ⟶ B ⨿ B') := by
  have h1 := isPullback_coprod_map_inl hU hD g f
  exact h1.of_iso (Iso.refl _) (coprod.braiding A' A) (Iso.refl _) (coprod.braiding B' B)
    (by simp) (by simp) (by apply coprod.hom_ext <;> simp) (by simp)

/-- The binary coproduct of two monomorphisms is a monomorphism under universal colimits and
disjoint binary coproducts. -/
theorem mono_coprod_map_of_giraud (hU : HasUniversalOrdinarySmallColimits.{w} C)
    (hD : HasDisjointBinaryCoproducts C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C]
    {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') [Mono f] [Mono g] :
    Mono (coprod.map f g) := by
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  refine ⟨fun {T} u v huv => ?_⟩
  have hpbL := isPullback_coprod_map_inl hU hD f g
  have hpbR := isPullback_coprod_map_inr hU hD f g
  let h : T ⟶ B ⨿ B' := u ≫ coprod.map f g
  have hc := isColimitPullbackBinaryCoproduct hU B B' h
  apply BinaryCofan.IsColimit.hom_ext hc
  · let q : pullback (coprod.inl : B ⟶ B ⨿ B') h ⟶ T := pullback.snd _ _
    let p : pullback (coprod.inl : B ⟶ B ⨿ B') h ⟶ B := pullback.fst _ _
    have huL : (q ≫ u) ≫ coprod.map f g = p ≫ coprod.inl := by
      rw [Category.assoc]; exact pullback.condition.symm
    have hvL : (q ≫ v) ≫ coprod.map f g = p ≫ coprod.inl := by
      rw [Category.assoc, ← huv]; exact pullback.condition.symm
    let u₁ := hpbL.lift (q ≫ u) p huL
    let v₁ := hpbL.lift (q ≫ v) p hvL
    have heq : u₁ = v₁ := by
      rw [← cancel_mono f, hpbL.lift_snd, hpbL.lift_snd]
    calc
      q ≫ u = u₁ ≫ coprod.inl := (hpbL.lift_fst _ _ _).symm
      _ = v₁ ≫ coprod.inl := by rw [heq]
      _ = q ≫ v := hpbL.lift_fst _ _ _
  · let q : pullback (coprod.inr : B' ⟶ B ⨿ B') h ⟶ T := pullback.snd _ _
    let p : pullback (coprod.inr : B' ⟶ B ⨿ B') h ⟶ B' := pullback.fst _ _
    have huR : (q ≫ u) ≫ coprod.map f g = p ≫ coprod.inr := by
      rw [Category.assoc]; exact pullback.condition.symm
    have hvR : (q ≫ v) ≫ coprod.map f g = p ≫ coprod.inr := by
      rw [Category.assoc, ← huv]; exact pullback.condition.symm
    let u₂ := hpbR.lift (q ≫ u) p huR
    let v₂ := hpbR.lift (q ≫ v) p hvR
    have heq : u₂ = v₂ := by
      rw [← cancel_mono g, hpbR.lift_snd, hpbR.lift_snd]
    calc
      q ≫ u = u₂ ≫ coprod.inr := (hpbR.lift_fst _ _ _).symm
      _ = v₂ ≫ coprod.inr := by rw [heq]
      _ = q ≫ v := hpbR.lift_fst _ _ _

/-- Distributivity of binary products over binary coproducts under universal colimits. -/
private noncomputable def prodCoprodIso (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] (A B Z : C) :
    (A ⨿ B) ⨯ Z ≅ (A ⨯ Z) ⨿ (B ⨯ Z) := by
  have hc := isColimitPullbackBinaryCoproduct hU A B (prod.fst : (A ⨿ B) ⨯ Z ⟶ A ⨿ B)
  let eA : pullback (coprod.inl : A ⟶ A ⨿ B) (prod.fst : (A ⨿ B) ⨯ Z ⟶ A ⨿ B) ≅ A ⨯ Z :=
    { hom := prod.lift (pullback.fst _ _) (pullback.snd _ _ ≫ prod.snd)
      inv := pullback.lift prod.fst (prod.map coprod.inl (𝟙 Z)) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply prod.hom_ext
          · simp [pullback.condition]
          · simp
      inv_hom_id := by apply prod.hom_ext <;> simp }
  let eB : pullback (coprod.inr : B ⟶ A ⨿ B) (prod.fst : (A ⨿ B) ⨯ Z ⟶ A ⨿ B) ≅ B ⨯ Z :=
    { hom := prod.lift (pullback.fst _ _) (pullback.snd _ _ ≫ prod.snd)
      inv := pullback.lift prod.fst (prod.map coprod.inr (𝟙 Z)) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply prod.hom_ext
          · simp [pullback.condition]
          · simp
      inv_hom_id := by apply prod.hom_ext <;> simp }
  let invMap : (A ⨯ Z) ⨿ (B ⨯ Z) ⟶ (A ⨿ B) ⨯ Z :=
    coprod.desc (prod.map coprod.inl (𝟙 Z)) (prod.map coprod.inr (𝟙 Z))
  let homMap : (A ⨿ B) ⨯ Z ⟶ (A ⨯ Z) ⨿ (B ⨯ Z) :=
    BinaryCofan.IsColimit.desc hc (eA.hom ≫ coprod.inl) (eB.hom ≫ coprod.inr)
  refine ⟨homMap, invMap, ?_, ?_⟩
  · apply BinaryCofan.IsColimit.hom_ext hc
    · rw [BinaryCofan.IsColimit.inl_desc_assoc hc]
      dsimp
      simp only [invMap, eA, coprod.inl_desc, Category.assoc, Category.comp_id]
      apply prod.hom_ext <;> simp [pullback.condition]
    · rw [BinaryCofan.IsColimit.inr_desc_assoc hc]
      dsimp
      simp only [invMap, eB, coprod.inr_desc, Category.assoc, Category.comp_id]
      apply prod.hom_ext <;> simp [pullback.condition]
  · apply coprod.hom_ext
    · rw [Category.comp_id]
      have h1 : coprod.inl ≫ invMap = eA.inv ≫ pullback.snd _ _ := by simp [invMap, eA]
      rw [reassoc_of% h1]
      change eA.inv ≫ (BinaryCofan.mk (pullback.snd coprod.inl prod.fst)
        (pullback.snd coprod.inr prod.fst)).inl ≫ homMap = coprod.inl
      rw [BinaryCofan.IsColimit.inl_desc hc, Iso.inv_hom_id_assoc]
    · rw [Category.comp_id]
      have h1 : coprod.inr ≫ invMap = eB.inv ≫ pullback.snd _ _ := by simp [invMap, eB]
      rw [reassoc_of% h1]
      change eB.inv ≫ (BinaryCofan.mk (pullback.snd coprod.inl prod.fst)
        (pullback.snd coprod.inr prod.fst)).inr ≫ homMap = coprod.inr
      rw [BinaryCofan.IsColimit.inr_desc hc, Iso.inv_hom_id_assoc]

private lemma inl_prodCoprodIso_inv (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] (A B Z : C) :
    coprod.inl ≫ (prodCoprodIso hU A B Z).inv = prod.map (coprod.inl : A ⟶ A ⨿ B) (𝟙 Z) :=
  coprod.inl_desc _ _

private lemma inr_prodCoprodIso_inv (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] (A B Z : C) :
    coprod.inr ≫ (prodCoprodIso hU A B Z).inv = prod.map (coprod.inr : B ⟶ A ⨿ B) (𝟙 Z) :=
  coprod.inr_desc _ _

/-- Right distributivity `Z ⨯ (A ⨿ B) ≅ (Z ⨯ A) ⨿ (Z ⨯ B)`. -/
private noncomputable def coprodProdIso (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] (Z A B : C) :
    Z ⨯ (A ⨿ B) ≅ (Z ⨯ A) ⨿ (Z ⨯ B) :=
  prod.braiding Z (A ⨿ B) ≪≫ prodCoprodIso hU A B Z ≪≫
    coprod.mapIso (prod.braiding A Z) (prod.braiding B Z)

private lemma inl_coprodProdIso_inv (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] (Z A B : C) :
    coprod.inl ≫ (coprodProdIso hU Z A B).inv = prod.map (𝟙 Z) (coprod.inl : A ⟶ A ⨿ B) := by
  simp only [coprodProdIso, Iso.trans_inv, coprod.mapIso_inv, Category.assoc,
    coprod.inl_map_assoc, reassoc_of% (inl_prodCoprodIso_inv hU A B Z)]
  apply prod.hom_ext <;> simp

private lemma inr_coprodProdIso_inv (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] (Z A B : C) :
    coprod.inr ≫ (coprodProdIso hU Z A B).inv = prod.map (𝟙 Z) (coprod.inr : B ⟶ A ⨿ B) := by
  simp only [coprodProdIso, Iso.trans_inv, coprod.mapIso_inv, Category.assoc,
    coprod.inr_map_assoc, reassoc_of% (inr_prodCoprodIso_inv hU A B Z)]
  apply prod.hom_ext <;> simp

/-- Helper for building a morphism `u : T ⟶ R` with prescribed composites `p₁, p₂` by splitting
`T` along a morphism `f : T ⟶ A ⨿ B`. -/
private lemma exists_lift_of_binaryCoproduct_split (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C] [HasBinaryCoproducts C]
    {T A B R X : C} (f : T ⟶ A ⨿ B) (p₁ p₂ : R ⟶ X) (a c : T ⟶ X)
    (hL : ∃ u₁ : pullback (coprod.inl : A ⟶ A ⨿ B) f ⟶ R,
      u₁ ≫ p₁ = pullback.snd _ _ ≫ a ∧ u₁ ≫ p₂ = pullback.snd _ _ ≫ c)
    (hR : ∃ u₂ : pullback (coprod.inr : B ⟶ A ⨿ B) f ⟶ R,
      u₂ ≫ p₁ = pullback.snd _ _ ≫ a ∧ u₂ ≫ p₂ = pullback.snd _ _ ≫ c) :
    ∃ u : T ⟶ R, u ≫ p₁ = a ∧ u ≫ p₂ = c := by
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  obtain ⟨u₁, h₁₁, h₁₂⟩ := hL
  obtain ⟨u₂, h₂₁, h₂₂⟩ := hR
  have hc := isColimitPullbackBinaryCoproduct hU A B f
  refine ⟨BinaryCofan.IsColimit.desc hc u₁ u₂, ?_, ?_⟩
  · apply BinaryCofan.IsColimit.hom_ext hc
    · rw [BinaryCofan.IsColimit.inl_desc_assoc hc]; simpa using h₁₁
    · rw [BinaryCofan.IsColimit.inr_desc_assoc hc]; simpa using h₂₁
  · apply BinaryCofan.IsColimit.hom_ext hc
    · rw [BinaryCofan.IsColimit.inl_desc_assoc hc]; simpa using h₁₂
    · rw [BinaryCofan.IsColimit.inr_desc_assoc hc]; simpa using h₂₂

/-- In a category satisfying Giraud's axioms, every monomorphism `m : Q ⟶ Y` is the pullback of
its cokernel pair (and hence is a regular monomorphism). -/
theorem exists_pushout_isPullback_of_mono (hG : SatisfiesGiraudAxioms.{w} C)
    [HasLimitsOfSize.{w, w} C] {Q Y : C} (m : Q ⟶ Y) [Mono m] :
    ∃ (P : C) (i₁ i₂ : Y ⟶ P), IsPushout m m i₁ i₂ ∧ IsPullback m m i₁ i₂ := by
  have := hG.presentable
  have := hasColimitsOfSizeShrink.{0, 0, w, w} C
  have := hasLimitsOfSizeShrink.{0, 0, w, w} C
  have hU : HasUniversalOrdinarySmallColimits.{w} C := hG.universalColimits
  have hD : HasDisjointBinaryCoproducts C := hG.disjointCoproducts
  have hE : HasEffectiveEquivalenceRelations C := hG.effectiveEquivalenceRelations
  have : Mono (coprod.inl : Y ⟶ Y ⨿ Y) := mono_coprod_inl_of_giraud hU hD Y Y
  have : Mono (coprod.inr : Y ⟶ Y ⨿ Y) := mono_coprod_inr_of_giraud hU hD Y Y
  let X := Y ⨿ Y
  let R := (Y ⨿ Y) ⨿ (Q ⨿ Q)
  let p₁ : R ⟶ X :=
    coprod.desc (coprod.desc coprod.inl coprod.inr)
      (coprod.desc (m ≫ coprod.inl) (m ≫ coprod.inr))
  let p₂ : R ⟶ X :=
    coprod.desc (coprod.desc coprod.inl coprod.inr)
      (coprod.desc (m ≫ coprod.inr) (m ≫ coprod.inl))
  let XX₄ := ((Y ⨯ Y) ⨿ (Y ⨯ Y)) ⨿ ((Y ⨯ Y) ⨿ (Y ⨯ Y))
  let swapMid : ((Y ⨯ Y) ⨿ (Y ⨯ Y)) ⨿ ((Y ⨯ Y) ⨿ (Y ⨯ Y)) ≅ XX₄ :=
    { hom := coprod.desc
        (coprod.desc (coprod.inl ≫ coprod.inl) (coprod.inl ≫ coprod.inr))
        (coprod.desc (coprod.inr ≫ coprod.inr) (coprod.inr ≫ coprod.inl))
      inv := coprod.desc
        (coprod.desc (coprod.inl ≫ coprod.inl) (coprod.inr ≫ coprod.inr))
        (coprod.desc (coprod.inr ≫ coprod.inl) (coprod.inl ≫ coprod.inr))
      hom_inv_id := by apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [XX₄]
      inv_hom_id := by apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [XX₄] }
  let eXX : XX₄ ≅ X ⨯ X :=
    swapMid.symm ≪≫
      (coprod.mapIso (coprodProdIso hU Y Y Y) (coprodProdIso hU Y Y Y)).symm ≪≫
      (prodCoprodIso hU Y Y X).symm
  have heXX_11 : (coprod.inl : Y ⨯ Y ⟶ (Y ⨯ Y) ⨿ (Y ⨯ Y)) ≫
      (coprod.inl : (Y ⨯ Y) ⨿ (Y ⨯ Y) ⟶ XX₄) ≫ eXX.hom =
      prod.map (coprod.inl : Y ⟶ X) (coprod.inl : Y ⟶ X) := by
    simp only [eXX, swapMid, Iso.trans_hom, Iso.symm_hom, coprod.mapIso_inv, Category.assoc,
      coprod.inl_desc_assoc, coprod.inl_map_assoc,
      reassoc_of% (inl_coprodProdIso_inv hU Y Y Y)]
    rw [inl_prodCoprodIso_inv hU Y Y X]
    apply prod.hom_ext <;> simp [X]
  have heXX_22 : (coprod.inr : Y ⨯ Y ⟶ (Y ⨯ Y) ⨿ (Y ⨯ Y)) ≫
      (coprod.inl : (Y ⨯ Y) ⨿ (Y ⨯ Y) ⟶ XX₄) ≫ eXX.hom =
      prod.map (coprod.inr : Y ⟶ X) (coprod.inr : Y ⟶ X) := by
    simp only [eXX, swapMid, Iso.trans_hom, Iso.symm_hom, coprod.mapIso_inv, Category.assoc,
      coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inr_map_assoc,
      reassoc_of% (inr_coprodProdIso_inv hU Y Y Y)]
    rw [inr_prodCoprodIso_inv hU Y Y X]
    apply prod.hom_ext <;> simp [X]
  have heXX_12 : (coprod.inl : Y ⨯ Y ⟶ (Y ⨯ Y) ⨿ (Y ⨯ Y)) ≫
      (coprod.inr : (Y ⨯ Y) ⨿ (Y ⨯ Y) ⟶ XX₄) ≫ eXX.hom =
      prod.map (coprod.inl : Y ⟶ X) (coprod.inr : Y ⟶ X) := by
    simp only [eXX, swapMid, Iso.trans_hom, Iso.symm_hom, coprod.mapIso_inv, Category.assoc,
      coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map_assoc,
      reassoc_of% (inr_coprodProdIso_inv hU Y Y Y)]
    rw [inl_prodCoprodIso_inv hU Y Y X]
    apply prod.hom_ext <;> simp [X]
  have heXX_21 : (coprod.inr : Y ⨯ Y ⟶ (Y ⨯ Y) ⨿ (Y ⨯ Y)) ≫
      (coprod.inr : (Y ⨯ Y) ⨿ (Y ⨯ Y) ⟶ XX₄) ≫ eXX.hom =
      prod.map (coprod.inr : Y ⟶ X) (coprod.inl : Y ⟶ X) := by
    simp only [eXX, swapMid, Iso.trans_hom, Iso.symm_hom, coprod.mapIso_inv, Category.assoc,
      coprod.inr_desc_assoc, coprod.inr_map_assoc,
      reassoc_of% (inl_coprodProdIso_inv hU Y Y Y)]
    rw [inr_prodCoprodIso_inv hU Y Y X]
    apply prod.hom_ext <;> simp [X]
  let diagY : Y ⟶ Y ⨯ Y := prod.lift (𝟙 Y) (𝟙 Y)
  let diagQ : Q ⟶ Y ⨯ Y := prod.lift m m
  have : Mono diagY := ⟨fun {Z} f g h => by
    have := congrArg (· ≫ prod.fst) h; simpa [diagY] using this⟩
  have : Mono diagQ := ⟨fun {Z} f g h => by
    have := congrArg (· ≫ prod.fst) h
    simp only [Category.assoc, prod.lift_fst, diagQ] at this
    exact (cancel_mono m).1 this⟩
  let j : R ⟶ XX₄ := coprod.map (coprod.map diagY diagY) (coprod.map diagQ diagQ)
  have hmono_j : Mono j := by
    have : Mono (coprod.map diagY diagY) := mono_coprod_map_of_giraud hU hD diagY diagY
    have : Mono (coprod.map diagQ diagQ) := mono_coprod_map_of_giraud hU hD diagQ diagQ
    exact mono_coprod_map_of_giraud hU hD _ _
  have hlift_eq : prod.lift p₁ p₂ = j ≫ eXX.hom := by
    apply coprod.hom_ext <;> apply coprod.hom_ext
    · simp only [j, coprod.inl_map_assoc, heXX_11]
      apply prod.hom_ext <;> simp [X, p₁, p₂, diagY]
    · simp only [j, coprod.inl_map_assoc, coprod.inr_map_assoc, heXX_22]
      apply prod.hom_ext <;> simp [X, p₁, p₂, diagY]
    · simp only [j, coprod.inr_map_assoc, coprod.inl_map_assoc, heXX_12]
      apply prod.hom_ext <;> simp [X, p₁, p₂, diagQ]
    · simp only [j, coprod.inr_map_assoc, heXX_21]
      apply prod.hom_ext <;> simp [X, p₁, p₂, diagQ]
  have hRel : IsHomEquivalenceRelation p₁ p₂ := by
    refine ⟨⟨fun Z f g h₁ h₂ => ?_⟩, fun T => ⟨?_, ?_, ?_⟩⟩
    · have : Mono (prod.lift p₁ p₂) := by rw [hlift_eq]; infer_instance
      apply (cancel_mono (prod.lift p₁ p₂)).1
      apply prod.hom_ext <;> simp [h₁, h₂]
    · intro a
      refine ⟨a ≫ coprod.inl, ?_, ?_⟩
      · have h : (coprod.inl : X ⟶ R) ≫ p₁ = 𝟙 X := by apply coprod.hom_ext <;> simp [X, p₁]
        rw [Category.assoc, h, Category.comp_id]
      · have h : (coprod.inl : X ⟶ R) ≫ p₂ = 𝟙 X := by apply coprod.hom_ext <;> simp [X, p₂]
        rw [Category.assoc, h, Category.comp_id]
    · rintro a b ⟨s, rfl, rfl⟩
      let swapR : R ⟶ R := coprod.map (𝟙 X) (coprod.braiding Q Q).hom
      refine ⟨s ≫ swapR, ?_, ?_⟩
      · have h : swapR ≫ p₁ = p₂ := by
          apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [X, swapR, p₁, p₂]
        rw [Category.assoc, h]
      · have h : swapR ≫ p₂ = p₁ := by
          apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [X, swapR, p₁, p₂]
        rw [Category.assoc, h]
    · rintro a b c ⟨s, rfl, rfl⟩ ⟨t, ht₁, rfl⟩
      have h_id₁ : (coprod.inl : X ⟶ R) ≫ p₁ = 𝟙 X := by apply coprod.hom_ext <;> simp [X, p₁]
      have h_id₂ : (coprod.inl : X ⟶ R) ≫ p₂ = 𝟙 X := by apply coprod.hom_ext <;> simp [X, p₂]
      refine exists_lift_of_binaryCoproduct_split hU s p₁ p₂ (s ≫ p₁) (t ≫ p₂) ?_ ?_
      · refine ⟨pullback.snd _ _ ≫ t, ?_, Category.assoc _ _ _⟩
        calc
          (pullback.snd (coprod.inl : X ⟶ R) s ≫ t) ≫ p₁
            = pullback.snd (coprod.inl : X ⟶ R) s ≫ t ≫ p₁ := Category.assoc _ _ _
          _ = pullback.snd (coprod.inl : X ⟶ R) s ≫ s ≫ p₂ := by rw [← ht₁]
          _ = (pullback.snd (coprod.inl : X ⟶ R) s ≫ s) ≫ p₂ := (Category.assoc _ _ _).symm
          _ = (pullback.fst (coprod.inl : X ⟶ R) s ≫ coprod.inl) ≫ p₂ := by
                rw [← pullback.condition]
          _ = (pullback.fst (coprod.inl : X ⟶ R) s ≫ coprod.inl) ≫ p₁ := by
                simp only [Category.assoc, h_id₁, h_id₂]
          _ = (pullback.snd (coprod.inl : X ⟶ R) s ≫ s) ≫ p₁ := by
                rw [pullback.condition]
          _ = pullback.snd (coprod.inl : X ⟶ R) s ≫ s ≫ p₁ := Category.assoc _ _ _
      · let Tq := pullback (coprod.inr : Q ⨿ Q ⟶ R) s
        let qs : Tq ⟶ Q ⨿ Q := pullback.fst _ _
        let qT : Tq ⟶ T := pullback.snd _ _
        have hqs : qs ≫ coprod.inr = qT ≫ s := pullback.condition
        refine exists_lift_of_binaryCoproduct_split hU qs p₁ p₂ (qT ≫ s ≫ p₁) (qT ≫ t ≫ p₂) ?_ ?_
        · let T₁ := pullback (coprod.inl : Q ⟶ Q ⨿ Q) qs
          let s₀ : T₁ ⟶ Q := pullback.fst _ _
          let r₁ : T₁ ⟶ T := pullback.snd _ _ ≫ qT
          have hs₁ : r₁ ≫ s ≫ p₁ = s₀ ≫ m ≫ coprod.inl := by
            dsimp [r₁, s₀]
            rw [Category.assoc, ← reassoc_of% hqs, ← pullback.condition_assoc]
            simp [p₁]
          have hs₂ : r₁ ≫ s ≫ p₂ = s₀ ≫ m ≫ coprod.inr := by
            dsimp [r₁, s₀]
            rw [Category.assoc, ← reassoc_of% hqs, ← pullback.condition_assoc]
            simp [p₂]
          refine exists_lift_of_binaryCoproduct_split hU (r₁ ≫ t) p₁ p₂
            (pullback.snd _ _ ≫ qT ≫ s ≫ p₁) (pullback.snd _ _ ≫ qT ≫ t ≫ p₂) ?_ ?_
          · refine ⟨pullback.snd _ _ ≫ r₁ ≫ s, by simp [r₁], ?_⟩
            calc
              (pullback.snd (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ r₁ ≫ s) ≫ p₂
                = pullback.snd (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ r₁ ≫ s ≫ p₂ := by
                    simp [Category.assoc]
              _ = pullback.snd (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ r₁ ≫ t ≫ p₁ := by rw [ht₁]
              _ = (pullback.snd (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ r₁ ≫ t) ≫ p₁ := by
                    simp [Category.assoc]
              _ = (pullback.fst (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ coprod.inl) ≫ p₁ := by
                    rw [← pullback.condition]
              _ = (pullback.fst (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ coprod.inl) ≫ p₂ := by
                    simp only [Category.assoc, h_id₁, h_id₂]
              _ = (pullback.snd (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫ r₁ ≫ t) ≫ p₂ := by
                    rw [pullback.condition]
              _ = pullback.snd (coprod.inl : X ⟶ R) (r₁ ≫ t) ≫
                    pullback.snd _ _ ≫ qT ≫ t ≫ p₂ := by simp [r₁, Category.assoc]
          · let Tq' := pullback (coprod.inr : Q ⨿ Q ⟶ R) (r₁ ≫ t)
            let qt : Tq' ⟶ Q ⨿ Q := pullback.fst _ _
            let qT' : Tq' ⟶ T₁ := pullback.snd _ _
            have hqt : qt ≫ coprod.inr = qT' ≫ r₁ ≫ t := pullback.condition
            refine exists_lift_of_binaryCoproduct_split hU qt p₁ p₂
              (qT' ≫ pullback.snd _ _ ≫ qT ≫ s ≫ p₁)
              (qT' ≫ pullback.snd _ _ ≫ qT ≫ t ≫ p₂) ?_ ?_
            · let Z := pullback (coprod.inl : Q ⟶ Q ⨿ Q) qt
              let uZ : Z ⟶ T₁ := pullback.snd _ _ ≫ qT'
              have hdisj : (uZ ≫ s₀ ≫ m) ≫ (coprod.inr : Y ⟶ X) =
                  (pullback.fst _ _ ≫ m) ≫ (coprod.inl : Y ⟶ X) := by
                have h1 : uZ ≫ r₁ ≫ s ≫ p₂ = uZ ≫ s₀ ≫ m ≫ coprod.inr := by rw [hs₂]
                have h2 : uZ ≫ r₁ ≫ t ≫ p₁ = pullback.fst _ _ ≫ m ≫ coprod.inl := by
                  dsimp [uZ]
                  rw [Category.assoc, ← reassoc_of% hqt, ← pullback.condition_assoc]
                  simp [p₁]
                have h3 : uZ ≫ r₁ ≫ s ≫ p₂ = uZ ≫ r₁ ≫ t ≫ p₁ := by rw [ht₁]
                simpa [Category.assoc] using (h1.symm.trans (h3.trans h2))
              have hInit := isInitial_pullback_inr_inl hD Y Y
              let toInit : Z ⟶ pullback (coprod.inr : Y ⟶ X) coprod.inl :=
                pullback.lift (uZ ≫ s₀ ≫ m) (pullback.fst _ _ ≫ m) hdisj
              have : IsIso toInit := isIso_to_isInitial_of_universalColimits hU hInit toInit
              have hZ_init : IsInitial Z := hInit.ofIso (asIso toInit).symm
              exact ⟨hZ_init.to R, hZ_init.hom_ext _ _, hZ_init.hom_ext _ _⟩
            · let Z := pullback (coprod.inr : Q ⟶ Q ⨿ Q) qt
              let uZ : Z ⟶ T₁ := pullback.snd _ _ ≫ qT'
              let t₀ : Z ⟶ Q := pullback.fst _ _
              have heq : uZ ≫ s₀ = t₀ := by
                have h1 : uZ ≫ r₁ ≫ s ≫ p₂ = uZ ≫ s₀ ≫ m ≫ coprod.inr := by rw [hs₂]
                have h2 : uZ ≫ r₁ ≫ t ≫ p₁ = t₀ ≫ m ≫ coprod.inr := by
                  dsimp [uZ, t₀]
                  rw [Category.assoc, ← reassoc_of% hqt, ← pullback.condition_assoc]
                  simp [p₁]
                have h3 : uZ ≫ r₁ ≫ s ≫ p₂ = uZ ≫ r₁ ≫ t ≫ p₁ := by rw [ht₁]
                have hm := h1.symm.trans (h3.trans h2)
                rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hm
                exact (cancel_mono m).1 ((cancel_mono (coprod.inr : Y ⟶ X)).1 hm)
              refine ⟨(t₀ ≫ m ≫ coprod.inl) ≫ coprod.inl, ?_, ?_⟩
              · rw [Category.assoc, h_id₁, Category.comp_id, ← heq]
                have h1 : uZ ≫ r₁ ≫ s ≫ p₁ = uZ ≫ s₀ ≫ m ≫ coprod.inl := by rw [hs₁]
                simpa [uZ, r₁, Category.assoc] using h1.symm
              · rw [Category.assoc, h_id₂, Category.comp_id]
                have h2 : uZ ≫ r₁ ≫ t ≫ p₂ = t₀ ≫ m ≫ coprod.inl := by
                  dsimp [uZ, t₀]
                  rw [Category.assoc, ← reassoc_of% hqt, ← pullback.condition_assoc]
                  simp [p₂]
                simpa [uZ, r₁, Category.assoc] using h2.symm
        · let T₂ := pullback (coprod.inr : Q ⟶ Q ⨿ Q) qs
          let s₀ : T₂ ⟶ Q := pullback.fst _ _
          let r₂ : T₂ ⟶ T := pullback.snd _ _ ≫ qT
          have hs₁ : r₂ ≫ s ≫ p₁ = s₀ ≫ m ≫ coprod.inr := by
            dsimp [r₂, s₀]
            rw [Category.assoc, ← reassoc_of% hqs, ← pullback.condition_assoc]
            simp [p₁]
          have hs₂ : r₂ ≫ s ≫ p₂ = s₀ ≫ m ≫ coprod.inl := by
            dsimp [r₂, s₀]
            rw [Category.assoc, ← reassoc_of% hqs, ← pullback.condition_assoc]
            simp [p₂]
          refine exists_lift_of_binaryCoproduct_split hU (r₂ ≫ t) p₁ p₂
            (pullback.snd _ _ ≫ qT ≫ s ≫ p₁) (pullback.snd _ _ ≫ qT ≫ t ≫ p₂) ?_ ?_
          · refine ⟨pullback.snd _ _ ≫ r₂ ≫ s, by simp [r₂], ?_⟩
            calc
              (pullback.snd (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ r₂ ≫ s) ≫ p₂
                = pullback.snd (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ r₂ ≫ s ≫ p₂ := by
                    simp [Category.assoc]
              _ = pullback.snd (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ r₂ ≫ t ≫ p₁ := by rw [ht₁]
              _ = (pullback.snd (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ r₂ ≫ t) ≫ p₁ := by
                    simp [Category.assoc]
              _ = (pullback.fst (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ coprod.inl) ≫ p₁ := by
                    rw [← pullback.condition]
              _ = (pullback.fst (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ coprod.inl) ≫ p₂ := by
                    simp only [Category.assoc, h_id₁, h_id₂]
              _ = (pullback.snd (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫ r₂ ≫ t) ≫ p₂ := by
                    rw [pullback.condition]
              _ = pullback.snd (coprod.inl : X ⟶ R) (r₂ ≫ t) ≫
                    pullback.snd _ _ ≫ qT ≫ t ≫ p₂ := by simp [r₂, Category.assoc]
          · let Tq' := pullback (coprod.inr : Q ⨿ Q ⟶ R) (r₂ ≫ t)
            let qt : Tq' ⟶ Q ⨿ Q := pullback.fst _ _
            let qT' : Tq' ⟶ T₂ := pullback.snd _ _
            have hqt : qt ≫ coprod.inr = qT' ≫ r₂ ≫ t := pullback.condition
            refine exists_lift_of_binaryCoproduct_split hU qt p₁ p₂
              (qT' ≫ pullback.snd _ _ ≫ qT ≫ s ≫ p₁)
              (qT' ≫ pullback.snd _ _ ≫ qT ≫ t ≫ p₂) ?_ ?_
            · let Z := pullback (coprod.inl : Q ⟶ Q ⨿ Q) qt
              let uZ : Z ⟶ T₂ := pullback.snd _ _ ≫ qT'
              let t₀ : Z ⟶ Q := pullback.fst _ _
              have heq : uZ ≫ s₀ = t₀ := by
                have h1 : uZ ≫ r₂ ≫ s ≫ p₂ = uZ ≫ s₀ ≫ m ≫ coprod.inl := by rw [hs₂]
                have h2 : uZ ≫ r₂ ≫ t ≫ p₁ = t₀ ≫ m ≫ coprod.inl := by
                  dsimp [uZ, t₀]
                  rw [Category.assoc, ← reassoc_of% hqt, ← pullback.condition_assoc]
                  simp [p₁]
                have h3 : uZ ≫ r₂ ≫ s ≫ p₂ = uZ ≫ r₂ ≫ t ≫ p₁ := by rw [ht₁]
                have hm := h1.symm.trans (h3.trans h2)
                rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hm
                exact (cancel_mono m).1 ((cancel_mono (coprod.inl : Y ⟶ X)).1 hm)
              refine ⟨(t₀ ≫ m ≫ coprod.inr) ≫ coprod.inl, ?_, ?_⟩
              · rw [Category.assoc, h_id₁, Category.comp_id, ← heq]
                have h1 : uZ ≫ r₂ ≫ s ≫ p₁ = uZ ≫ s₀ ≫ m ≫ coprod.inr := by rw [hs₁]
                simpa [uZ, r₂, Category.assoc] using h1.symm
              · rw [Category.assoc, h_id₂, Category.comp_id]
                have h2 : uZ ≫ r₂ ≫ t ≫ p₂ = t₀ ≫ m ≫ coprod.inr := by
                  dsimp [uZ, t₀]
                  rw [Category.assoc, ← reassoc_of% hqt, ← pullback.condition_assoc]
                  simp [p₂]
                simpa [uZ, r₂, Category.assoc] using h2.symm
            · let Z := pullback (coprod.inr : Q ⟶ Q ⨿ Q) qt
              let uZ : Z ⟶ T₂ := pullback.snd _ _ ≫ qT'
              have hdisj : (pullback.fst _ _ ≫ m) ≫ (coprod.inr : Y ⟶ X) =
                  (uZ ≫ s₀ ≫ m) ≫ (coprod.inl : Y ⟶ X) := by
                have h1 : uZ ≫ r₂ ≫ s ≫ p₂ = uZ ≫ s₀ ≫ m ≫ coprod.inl := by rw [hs₂]
                have h2 : uZ ≫ r₂ ≫ t ≫ p₁ = pullback.fst _ _ ≫ m ≫ coprod.inr := by
                  dsimp [uZ]
                  rw [Category.assoc, ← reassoc_of% hqt, ← pullback.condition_assoc]
                  simp [p₁]
                have h3 : uZ ≫ r₂ ≫ s ≫ p₂ = uZ ≫ r₂ ≫ t ≫ p₁ := by rw [ht₁]
                simpa [Category.assoc] using (h2.symm.trans (h3.symm.trans h1))
              have hInit := isInitial_pullback_inr_inl hD Y Y
              let toInit : Z ⟶ pullback (coprod.inr : Y ⟶ X) coprod.inl :=
                pullback.lift (pullback.fst _ _ ≫ m) (uZ ≫ s₀ ≫ m) hdisj
              have : IsIso toInit := isIso_to_isInitial_of_universalColimits hU hInit toInit
              have hZ_init : IsInitial Z := hInit.ofIso (asIso toInit).symm
              exact ⟨hZ_init.to R, hZ_init.hom_ext _ _, hZ_init.hom_ext _ _⟩
  obtain ⟨P, π, hw, hkp, ⟨hcoeq⟩⟩ := hE p₁ p₂ hRel
  let i₁ : Y ⟶ P := coprod.inl ≫ π
  let i₂ : Y ⟶ P := coprod.inr ≫ π
  have hmi : m ≫ i₁ = m ≫ i₂ := by
    have h := congrArg ((coprod.inl : Q ⟶ Q ⨿ Q) ≫ (coprod.inr : Q ⨿ Q ⟶ R) ≫ ·) hw
    simpa [p₁, p₂, i₁, i₂] using h
  refine ⟨P, i₁, i₂, ?_, ?_⟩
  · refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hmi
      (fun s => Cofork.IsColimit.desc hcoeq (coprod.desc s.inl s.inr) (by
        apply coprod.hom_ext <;> apply coprod.hom_ext <;>
          simp [p₁, p₂, s.condition]))
      (fun s => by
        dsimp [i₁]
        have hπ := Cofork.IsColimit.π_desc' hcoeq (coprod.desc s.inl s.inr) (by
          apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [p₁, p₂, s.condition])
        rw [Cofork.π_ofπ] at hπ
        rw [Category.assoc, hπ, coprod.inl_desc])
      (fun s => by
        dsimp [i₂]
        have hπ := Cofork.IsColimit.π_desc' hcoeq (coprod.desc s.inl s.inr) (by
          apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [p₁, p₂, s.condition])
        rw [Cofork.π_ofπ] at hπ
        rw [Category.assoc, hπ, coprod.inr_desc])
      (fun s f hf₁ hf₂ => by
        apply Cofork.IsColimit.hom_ext hcoeq
        rw [Cofork.π_ofπ]
        have hπ := Cofork.IsColimit.π_desc' hcoeq (coprod.desc s.inl s.inr) (by
          apply coprod.hom_ext <;> apply coprod.hom_ext <;> simp [p₁, p₂, s.condition])
        rw [Cofork.π_ofπ] at hπ
        rw [hπ]
        apply coprod.hom_ext
        · simpa [i₁] using hf₁
        · simpa [i₂] using hf₂))
  · have hpb_12_R : IsPullback (coprod.inl ≫ coprod.inr : Q ⟶ R) diagQ j
        (coprod.inl ≫ coprod.inr : Y ⨯ Y ⟶ XX₄) :=
      (isPullback_coprod_map_inl hU hD diagQ diagQ).paste_horiz
        (isPullback_coprod_map_inr hU hD (coprod.map diagY diagY) (coprod.map diagQ diagQ))
    have hpb_prod : IsPullback (coprod.inl ≫ coprod.inr : Q ⟶ R) diagQ
        (prod.lift p₁ p₂) (prod.map (coprod.inl : Y ⟶ X) (coprod.inr : Y ⟶ X)) := by
      refine hpb_12_R.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eXX
        (by simp) (by simp) (by simp [hlift_eq]) (by simpa [Category.assoc] using heXX_12)
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hmi
      (fun s =>
        let r : s.pt ⟶ R := hkp.lift (s.fst ≫ coprod.inl) (s.snd ≫ coprod.inr)
          (by simpa [i₁, i₂, Category.assoc] using s.condition)
        have hr : r ≫ prod.lift p₁ p₂ = prod.lift s.fst s.snd ≫ prod.map coprod.inl coprod.inr := by
          apply prod.hom_ext <;> simp [X, r, hkp.lift_fst, hkp.lift_snd]
        hpb_prod.lift r (prod.lift s.fst s.snd) hr)
      (fun s => by
        dsimp only
        have h := congrArg (· ≫ prod.fst) (hpb_prod.lift_snd
          (hkp.lift (s.fst ≫ coprod.inl) (s.snd ≫ coprod.inr)
            (by simpa [i₁, i₂, Category.assoc] using s.condition))
          (prod.lift s.fst s.snd)
          (by apply prod.hom_ext <;> simp [X, hkp.lift_fst, hkp.lift_snd]))
        simpa [diagQ] using h)
      (fun s => by
        dsimp only
        have h := congrArg (· ≫ prod.snd) (hpb_prod.lift_snd
          (hkp.lift (s.fst ≫ coprod.inl) (s.snd ≫ coprod.inr)
            (by simpa [i₁, i₂, Category.assoc] using s.condition))
          (prod.lift s.fst s.snd)
          (by apply prod.hom_ext <;> simp [X, hkp.lift_fst, hkp.lift_snd]))
        simpa [diagQ] using h)
      (fun s k hk₁ hk₂ => by
        dsimp only
        apply (cancel_mono m).1
        rw [hk₁]
        have h := congrArg (· ≫ prod.fst) (hpb_prod.lift_snd
          (hkp.lift (s.fst ≫ coprod.inl) (s.snd ≫ coprod.inr)
            (by simpa [i₁, i₂, Category.assoc] using s.condition))
          (prod.lift s.fst s.snd)
          (by apply prod.hom_ext <;> simp [X, hkp.lift_fst, hkp.lift_snd]))
        simpa [diagQ] using h.symm))

/-- Every category satisfying Giraud's axioms is balanced: every morphism that is both a
monomorphism and an epimorphism is an isomorphism. -/
theorem balanced_of_giraud (hG : SatisfiesGiraudAxioms.{w} C) : Balanced C := by
  have := hG.presentable
  have : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  refine ⟨fun {Q Y} m _ _ => ?_⟩
  obtain ⟨P, i₁, i₂, _, hpb⟩ := exists_pushout_isPullback_of_mono hG m
  have hi : i₁ = i₂ := (cancel_epi m).1 hpb.w
  let r : Y ⟶ Q := hpb.lift (𝟙 Y) (𝟙 Y) (by simp [hi])
  have hrm : r ≫ m = 𝟙 Y := hpb.lift_fst _ _ _
  have hmr : m ≫ r = 𝟙 Q := (cancel_mono m).1 (by rw [Category.assoc, hrm, Category.comp_id, Category.id_comp])
  exact ⟨r, hmr, hrm⟩

/-- Pullback of an effective epimorphism (coequalizer of its kernel pair) is an effective
epimorphism under universal small colimits. -/
theorem isColimit_pullback_cofork_of_effectiveEpi (hU : HasUniversalOrdinarySmallColimits.{w} C)
    [HasColimitsOfSize.{w, w} C] [HasPullbacks C]
    {X Y Y' : C} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hc : IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f)))) :
    Nonempty (IsColimit (Cofork.ofπ (pullback.snd f g)
      (pullback.condition (f := pullback.snd f g) (g := pullback.snd f g)))) := by
  have : PreservesColimitsOfSize.{w, w} (Over.pullback g) :=
    preservesColimitsOfSize_overPullback hU g
  have : PreservesColimitsOfSize.{0, 0} (Over.pullback g) :=
    preservesColimitsOfSize_zero_of_size (Over.pullback g)
  let R := pullback f f
  let Rf_over : Over Y := Over.mk (pullback.fst f f ≫ f)
  let X_over : Over Y := Over.mk f
  let Y_over : Over Y := Over.mk (𝟙 Y)
  let p₁_over : Rf_over ⟶ X_over := Over.homMk (pullback.fst f f) rfl
  let p₂_over : Rf_over ⟶ X_over := Over.homMk (pullback.snd f f) pullback.condition.symm
  let f_over : X_over ⟶ Y_over := Over.homMk f (by dsimp [X_over, Y_over]; simp)
  have hw_over : p₁_over ≫ f_over = p₂_over ≫ f_over := by
    ext1; exact pullback.condition
  have hc_over : IsColimit (Cofork.ofπ f_over hw_over) := by
    refine isColimitOfReflects (Over.forget Y) ?_
    exact (isColimitMapCoconeCoforkEquiv (Over.forget Y) hw_over).symm hc
  have hc_pb : IsColimit ((Over.forget Y').mapCocone
      ((Over.pullback g).mapCocone (Cofork.ofπ f_over hw_over))) :=
    isColimitOfPreserves (Over.forget Y') (isColimitOfPreserves (Over.pullback g) hc_over)
  have hw_pb : ((Over.pullback g).map p₁_over).left ≫ ((Over.pullback g).map f_over).left =
      ((Over.pullback g).map p₂_over).left ≫ ((Over.pullback g).map f_over).left := by
    rw [← Over.comp_left, ← Over.comp_left, ← (Over.pullback g).map_comp,
      ← (Over.pullback g).map_comp, hw_over]
  have hc_pb' : IsColimit (Cofork.ofπ ((Over.pullback g).map f_over).left hw_pb) :=
    (isColimitMapCoconeCoforkEquiv (Over.pullback g ⋙ Over.forget Y') hw_over).1 hc_pb
  have : IsIso (pullback.snd (𝟙 Y) g) :=
    (IsPullback.of_hasPullback (𝟙 Y) g).isIso_snd_of_isIso
  let eY' : ((Over.pullback g).obj Y_over).left ≅ Y' := asIso (pullback.snd (𝟙 Y) g)
  let X' := pullback f g
  let f' : X' ⟶ Y' := pullback.snd f g
  have hf'_eq : ((Over.pullback g).map f_over).left ≫ eY'.hom = f' :=
    pullback.lift_snd _ _ _
  let R' := pullback f' f'
  have hp₁_fst : ((Over.pullback g).map p₁_over).left ≫ pullback.fst f g =
      pullback.fst Rf_over.hom g ≫ pullback.fst f f := pullback.lift_fst _ _ _
  have hp₁_snd : ((Over.pullback g).map p₁_over).left ≫ f' =
      pullback.snd Rf_over.hom g := pullback.lift_snd _ _ _
  have hp₂_fst : ((Over.pullback g).map p₂_over).left ≫ pullback.fst f g =
      pullback.fst Rf_over.hom g ≫ pullback.snd f f := pullback.lift_fst _ _ _
  have hp₂_snd : ((Over.pullback g).map p₂_over).left ≫ f' =
      pullback.snd Rf_over.hom g := pullback.lift_snd _ _ _
  let eR' : ((Over.pullback g).obj Rf_over).left ≅ R' :=
    { hom := pullback.lift ((Over.pullback g).map p₁_over).left
        ((Over.pullback g).map p₂_over).left (by
          rw [hp₁_snd, hp₂_snd])
      inv := pullback.lift
        (pullback.lift (pullback.fst f' f' ≫ pullback.fst f g)
          (pullback.snd f' f' ≫ pullback.fst f g) (by
            rw [Category.assoc, Category.assoc, pullback.condition,
              ← Category.assoc, ← Category.assoc]
            exact congrArg (· ≫ g) (pullback.condition (f := f') (g := f'))))
        (pullback.fst f' f' ≫ f') (by
          dsimp [Rf_over, f']
          rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc])
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
            exact hp₁_fst
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
              Category.id_comp]
            exact hp₂_fst
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]
          exact hp₁_snd
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, Category.id_comp, hp₁_fst]
            rw [pullback.lift_fst_assoc, pullback.lift_fst]
          · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
            change _ ≫ ((Over.pullback g).map p₁_over).left ≫ f' = _
            rw [hp₁_snd, pullback.lift_snd]
        · apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp, hp₂_fst]
            rw [pullback.lift_fst_assoc, pullback.lift_snd]
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
            change _ ≫ ((Over.pullback g).map p₂_over).left ≫ f' = _
            rw [hp₂_snd, pullback.lift_snd]
            exact pullback.condition (f := f') (g := f') }
  have heR₁ : eR'.inv ≫ ((Over.pullback g).map p₁_over).left = pullback.fst f' f' := by
    rw [Iso.inv_comp_eq]; exact (pullback.lift_fst _ _ _).symm
  have heR₂ : eR'.inv ≫ ((Over.pullback g).map p₂_over).left = pullback.snd f' f' := by
    rw [Iso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
  have : IsIso eR'.inv := ⟨eR'.hom, eR'.inv_hom_id, eR'.hom_inv_id⟩
  have heR_epi : Epi eR'.inv := inferInstance
  refine ⟨Cofork.IsColimit.mk _
    (fun s => eY'.inv ≫ Cofork.IsColimit.desc hc_pb' s.π (by
      rw [← cancel_epi eR'.inv, reassoc_of% heR₁, reassoc_of% heR₂, s.condition]))
    (fun s => by
      calc
        (Cofork.ofπ f' (pullback.condition (f := f') (g := f'))).π ≫
            eY'.inv ≫ Cofork.IsColimit.desc hc_pb' s.π _
          = (((Over.pullback g).map f_over).left ≫ eY'.hom) ≫
              eY'.inv ≫ Cofork.IsColimit.desc hc_pb' s.π _ := by
              rw [Cofork.π_ofπ, hf'_eq]
        _ = ((Over.pullback g).map f_over).left ≫
              Cofork.IsColimit.desc hc_pb' s.π _ := by
              rw [Category.assoc, Iso.hom_inv_id_assoc]
        _ = s.π := Cofork.IsColimit.π_desc' hc_pb' _ _)
    (fun s m hm => by
      rw [Cofork.π_ofπ] at hm
      rw [Iso.eq_inv_comp]
      apply Cofork.IsColimit.hom_ext hc_pb'
      rw [Cofork.IsColimit.π_desc' hc_pb', Cofork.π_ofπ, ← Category.assoc, hf'_eq, hm])⟩

/-- Under Giraud's axioms, every epimorphism is an effective epimorphism (coequalizer of its
kernel pair). -/
theorem effectiveEpi_of_epi_of_giraud (hG : SatisfiesGiraudAxioms.{w} C)
    [HasLimitsOfSize.{w, w} C] {X Y : C} (f : X ⟶ Y) [Epi f] :
    Nonempty (IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f)))) := by
  have := hG.presentable
  have hU : HasUniversalOrdinarySmallColimits.{w} C := hG.universalColimits
  have hE : HasEffectiveEquivalenceRelations C := hG.effectiveEquivalenceRelations
  have : Balanced C := balanced_of_giraud hG
  have hrel : IsHomEquivalenceRelation (pullback.fst f f) (pullback.snd f f) :=
    isHomEquivalenceRelation_of_isKernelPair (IsPullback.of_hasPullback f f)
  obtain ⟨Q, q, hqw, hkp_q, ⟨hcoeq_q⟩⟩ := hE (pullback.fst f f) (pullback.snd f f) hrel
  let m : Q ⟶ Y := Cofork.IsColimit.desc hcoeq_q f pullback.condition
  have hqm : q ≫ m = f := Cofork.IsColimit.π_desc' hcoeq_q f pullback.condition
  have hm_epi : Epi m := epi_of_epi_fac hqm
  have hm_mono : Mono m := by
    let K := pullback m m
    let P₁ := pullback q (pullback.fst m m)
    have hq_coeq : IsColimit (Cofork.ofπ q (pullback.condition (f := q) (g := q))) := by
      let iso := hkp_q.isoPullback
      refine Cofork.IsColimit.mk _
        (fun s => Cofork.IsColimit.desc hcoeq_q s.π (by
          have h1 : iso.hom ≫ pullback.fst q q = pullback.fst f f := hkp_q.isoPullback_hom_fst
          have h2 : iso.hom ≫ pullback.snd q q = pullback.snd f f := hkp_q.isoPullback_hom_snd
          rw [← h1, ← h2, Category.assoc, Category.assoc, s.condition]))
        (fun s => by rw [Cofork.π_ofπ]; exact Cofork.IsColimit.π_desc' hcoeq_q _ _)
        (fun s g hg => by
          rw [Cofork.π_ofπ] at hg
          exact Cofork.IsColimit.hom_ext hcoeq_q
            (hg.trans (Cofork.IsColimit.π_desc' hcoeq_q _ _).symm))
    obtain ⟨hc₁⟩ := isColimit_pullback_cofork_of_effectiveEpi hU q (pullback.fst m m) hq_coeq
    have hP₁_epi : Epi (pullback.snd q (pullback.fst m m)) :=
      ⟨fun {Z} a b hab => Cofork.IsColimit.hom_ext hc₁ hab⟩
    let p₁ : P₁ ⟶ K := pullback.snd q (pullback.fst m m)
    let P₂ := pullback q (p₁ ≫ pullback.snd m m)
    obtain ⟨hc₂⟩ := isColimit_pullback_cofork_of_effectiveEpi hU q (p₁ ≫ pullback.snd m m) hq_coeq
    have hP₂_epi : Epi (pullback.snd q (p₁ ≫ pullback.snd m m)) :=
      ⟨fun {Z} a b hab => Cofork.IsColimit.hom_ext hc₂ hab⟩
    let r : P₂ ⟶ K := pullback.snd q (p₁ ≫ pullback.snd m m) ≫ p₁
    have hr_epi : Epi r := epi_comp _ _
    let x₁ : P₂ ⟶ X := pullback.snd q (p₁ ≫ pullback.snd m m) ≫ pullback.fst q (pullback.fst m m)
    let x₂ : P₂ ⟶ X := pullback.fst q (p₁ ≫ pullback.snd m m)
    have hx₁ : x₁ ≫ q = r ≫ pullback.fst m m := by
      dsimp [x₁, r, p₁]; rw [Category.assoc, pullback.condition, Category.assoc]
    have hx₂ : x₂ ≫ q = r ≫ pullback.snd m m := by
      dsimp [x₂, r]; rw [pullback.condition, Category.assoc]
    have hxf : x₁ ≫ f = x₂ ≫ f := by
      rw [← hqm, reassoc_of% hx₁, reassoc_of% hx₂, pullback.condition]
    let u : P₂ ⟶ pullback f f := pullback.lift x₁ x₂ hxf
    have hfst_eq : r ≫ pullback.fst m m = r ≫ pullback.snd m m := by
      calc
        r ≫ pullback.fst m m = x₁ ≫ q := hx₁.symm
        _ = (u ≫ pullback.fst f f) ≫ q := by simp [u]
        _ = (u ≫ pullback.snd f f) ≫ q := by rw [Category.assoc, Category.assoc, hqw]
        _ = x₂ ≫ q := by simp [u]
        _ = r ≫ pullback.snd m m := hx₂
    have hk_eq : pullback.fst m m = pullback.snd m m := (cancel_epi r).1 hfst_eq
    refine ⟨fun {Z} a b hab => ?_⟩
    let v : Z ⟶ K := pullback.lift a b hab
    calc
      a = v ≫ pullback.fst m m := (pullback.lift_fst a b hab).symm
      _ = v ≫ pullback.snd m m := by rw [hk_eq]
      _ = b := pullback.lift_snd a b hab
  have : IsIso m := isIso_of_mono_of_epi m
  refine ⟨Cofork.IsColimit.mk _
    (fun s => inv m ≫ Cofork.IsColimit.desc hcoeq_q s.π s.condition)
    (fun s => by
      rw [Cofork.π_ofπ]
      calc
        f ≫ inv m ≫ Cofork.IsColimit.desc hcoeq_q s.π s.condition
          = (q ≫ m) ≫ inv m ≫ Cofork.IsColimit.desc hcoeq_q s.π s.condition := by
              exact congrArg (· ≫ _) hqm.symm
        _ = q ≫ Cofork.IsColimit.desc hcoeq_q s.π s.condition := by
              rw [Category.assoc, IsIso.hom_inv_id_assoc]
        _ = s.π := Cofork.IsColimit.π_desc' hcoeq_q s.π s.condition)
    (fun s g hg => by
      rw [Cofork.π_ofπ] at hg
      rw [IsIso.eq_inv_comp]
      apply Cofork.IsColimit.hom_ext hcoeq_q
      rw [Cofork.IsColimit.π_desc' hcoeq_q, Cofork.π_ofπ, ← Category.assoc, hqm, hg])⟩

/-- Under Giraud's axioms, every morphism `f : X ⟶ Y` admits an `(epi, mono)` factorization
`f = q ≫ m` where `q` is a coequalizer of the kernel pair of `f`. -/
theorem exists_epi_mono_factorization_of_giraud (hG : SatisfiesGiraudAxioms.{w} C)
    [HasLimitsOfSize.{w, w} C] {X Y : C} (f : X ⟶ Y) :
    ∃ (Q : C) (q : X ⟶ Q) (m : Q ⟶ Y),
      q ≫ m = f ∧ Epi q ∧ Mono m := by
  have := hG.presentable
  have hU : HasUniversalOrdinarySmallColimits.{w} C := hG.universalColimits
  have hE : HasEffectiveEquivalenceRelations C := hG.effectiveEquivalenceRelations
  have hrel : IsHomEquivalenceRelation (pullback.fst f f) (pullback.snd f f) :=
    isHomEquivalenceRelation_of_isKernelPair (IsPullback.of_hasPullback f f)
  obtain ⟨Q, q, hqw, hkp_q, ⟨hcoeq_q⟩⟩ := hE (pullback.fst f f) (pullback.snd f f) hrel
  let m : Q ⟶ Y := Cofork.IsColimit.desc hcoeq_q f pullback.condition
  have hqm : q ≫ m = f := Cofork.IsColimit.π_desc' hcoeq_q f pullback.condition
  have hq_epi : Epi q :=
    ⟨fun {Z} a b hab => Cofork.IsColimit.hom_ext hcoeq_q hab⟩
  have hq_coeq : IsColimit (Cofork.ofπ q (pullback.condition (f := q) (g := q))) :=
    (effectiveEpi_of_epi_of_giraud hG q).some
  have hm_mono : Mono m := by
    let K := pullback m m
    let P₁ := pullback q (pullback.fst m m)
    obtain ⟨hc₁⟩ := isColimit_pullback_cofork_of_effectiveEpi hU q (pullback.fst m m) hq_coeq
    have hP₁_epi : Epi (pullback.snd q (pullback.fst m m)) :=
      ⟨fun {Z} a b hab => Cofork.IsColimit.hom_ext hc₁ hab⟩
    let p₁ : P₁ ⟶ K := pullback.snd q (pullback.fst m m)
    let P₂ := pullback q (p₁ ≫ pullback.snd m m)
    obtain ⟨hc₂⟩ := isColimit_pullback_cofork_of_effectiveEpi hU q (p₁ ≫ pullback.snd m m) hq_coeq
    have hP₂_epi : Epi (pullback.snd q (p₁ ≫ pullback.snd m m)) :=
      ⟨fun {Z} a b hab => Cofork.IsColimit.hom_ext hc₂ hab⟩
    let r : P₂ ⟶ K := pullback.snd q (p₁ ≫ pullback.snd m m) ≫ p₁
    have hr_epi : Epi r := epi_comp _ _
    let x₁ : P₂ ⟶ X := pullback.snd q (p₁ ≫ pullback.snd m m) ≫ pullback.fst q (pullback.fst m m)
    let x₂ : P₂ ⟶ X := pullback.fst q (p₁ ≫ pullback.snd m m)
    have hx₁ : x₁ ≫ q = r ≫ pullback.fst m m := by
      dsimp [x₁, r, p₁]; rw [Category.assoc, pullback.condition, Category.assoc]
    have hx₂ : x₂ ≫ q = r ≫ pullback.snd m m := by
      dsimp [x₂, r]; rw [pullback.condition, Category.assoc]
    have hxf : x₁ ≫ f = x₂ ≫ f := by
      rw [← hqm, reassoc_of% hx₁, reassoc_of% hx₂, pullback.condition]
    let u : P₂ ⟶ pullback f f := pullback.lift x₁ x₂ hxf
    have hfst_eq : r ≫ pullback.fst m m = r ≫ pullback.snd m m := by
      calc
        r ≫ pullback.fst m m = x₁ ≫ q := hx₁.symm
        _ = (u ≫ pullback.fst f f) ≫ q := by simp [u]
        _ = (u ≫ pullback.snd f f) ≫ q := by rw [Category.assoc, Category.assoc, hqw]
        _ = x₂ ≫ q := by simp [u]
        _ = r ≫ pullback.snd m m := hx₂
    have hk_eq : pullback.fst m m = pullback.snd m m := (cancel_epi r).1 hfst_eq
    refine ⟨fun {Z} a b hab => ?_⟩
    let v : Z ⟶ K := pullback.lift a b hab
    calc
      a = v ≫ pullback.fst m m := (pullback.lift_fst a b hab).symm
      _ = v ≫ pullback.snd m m := by rw [hk_eq]
      _ = b := pullback.lift_snd a b hab
  exact ⟨Q, q, m, hqm, hq_epi, hm_mono⟩

/-- Under Giraud's axioms, epimorphisms are stable under pullback. -/
theorem epi_pullback_snd_of_giraud (hG : SatisfiesGiraudAxioms.{w} C)
    [HasLimitsOfSize.{w, w} C] {X Y Y' : C} (f : X ⟶ Y) (g : Y' ⟶ Y) [Epi f] :
    Epi (pullback.snd f g) := by
  have := hG.presentable
  obtain ⟨hc⟩ := effectiveEpi_of_epi_of_giraud hG f
  obtain ⟨hc'⟩ := isColimit_pullback_cofork_of_effectiveEpi hG.universalColimits f g hc
  exact ⟨fun {Z} a b hab => Cofork.IsColimit.hom_ext hc' hab⟩

end GiraudConsequences

end HigherToposTheory
