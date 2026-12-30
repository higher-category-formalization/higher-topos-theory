module

public import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesian

import HigherToposTheory.Chapter1.DiagramWeakSaturation
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.CardinalDirectedPoset

/-!
# Colimit preservation for the Cartesian product on continuous presheaves

For a `κ`-locally presentable category `C` in universe `w`, let
`E := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory` be the enlarged continuous presheaf
category from `PresentableUniverseCore`, equipped with a `CartesianMonoidalCategory` structure
(such as `cartesianMonoidalCategory_continuousPresheaves` from `PresentableUniverseCartesian`),
and let `κ' := Cardinal.lift.{max (w + 1) v} κ`.

We prove the colimit-preservation prerequisite for axiom (A4) (`IsLeftQuillenBifunctor`) in
[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923).

1. **`κ'`-filtered core-evaluation comparison and unconditional `κ'`-filtered colimit
   preservation:** Every core representable `(inclusion C κ ⋙ toContinuousPresheaves C κ).obj A`
   is `κ'`-presentable and together they strongly generate `E`. Thus `κ'`-filtered colimits in `E`
   are detected pointwise by `coyoneda` on the core, and since finite products in `Type _` commute
   with filtered colimits, `tensorLeft X` and `tensorRight X` preserve all `κ'`-filtered colimits
   (both `(max (w + 1) v)`-small and `w`-small) unconditionally. The formulation using
   literal presheaf evaluation is exposed with the comparison identifying the underlying
   core images with their Yoneda representatives. That comparison is private in
   `PresentableUniverseCore`.
2. **Full `(max (w + 1) v)`-small colimit preservation from the source law:** Assuming `C` is
   Cartesian monoidal and `∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A)`:
   - Every `κ'`-presentable object of `E` lies in the essential image of `toContinuousPresheaves`.
   - For any `A : C` and any `< κ`-small indexing category `K`, any diagram `D : K ⥤ E` is a
     `κ'`-filtered colimit of `κ'`-presentable diagrams in `K ⥤ E`, each factoring through
     `toContinuousPresheaves` by `isCardinalPresentable_eval`; since `toContinuousPresheaves` is
     strong Cartesian monoidal and preserves `w`-small colimits, `tensorLeft (J.obj A)` preserves
     all `K`-colimits (in particular coequalizers and all `< κ'`-small coproducts).
   - Every `(max (w + 1) v)`-small coproduct is the `κ'`-filtered colimit of its `< κ'`-small
     sub-coproducts (`CardinalDirectedPoset.SetCardinalLT κ' S`), so `tensorLeft (J.obj A)`
     preserves all `(max (w + 1) v)`-small coproducts and coequalizers, hence all
     `(max (w + 1) v)`-small colimits (`PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v}`).
   - Writing any `X : E` as a `κ'`-filtered colimit of core images upgrades this to
     `PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v}` for `tensorLeft X` and
     `tensorRight X` for every `X : E`.
3. **A4 interface:** `isLeftQuillenBifunctor_curriedTensor_of_pushoutProduct` discharges the two
   colimit-preservation clauses of `IsLeftQuillenBifunctor (curriedTensor E)`, leaving only
   `PushoutProductModelAxiom (curriedTensor E)`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian

namespace HigherToposTheory.PresentableUniverseCartesianColimits

universe w v u u' v'

noncomputable section

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

private abbrev Target := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory

private abbrev Jfun : C ⥤ Target.{w, v} C κ :=
  toContinuousPresheaves.{w, max (w + 1) v} C κ

private abbrev coreGen : Core C κ ⥤ Target.{w, v} C κ :=
  inclusion C κ ⋙ Jfun.{w, v} C κ

/-! ### Part 1: `κ'`-filtered pointwise core comparison and unconditional `κ'`-filtered preservation -/

/-- Evaluating `coyoneda` at any core-image object preserves every `Cardinal.lift κ`-filtered
colimit in the enlarged continuous presheaf category. -/
theorem preservesColimitsOfShape_coyoneda_coreImage (A : Core C κ)
    (I : Type (max (w + 1) v)) [SmallCategory I]
    [letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ)] :
    PreservesColimitsOfShape I
      (coyoneda.obj (op ((inclusion C κ ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A))) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalPresentable_coreImage.{w, v} C κ A
  exact preservesColimitsOfShape_of_isCardinalPresentable _ (Cardinal.lift.{max (w + 1) v} κ) I

/-- A cocone over a `Cardinal.lift κ`-filtered diagram in the enlarged continuous presheaf category
is a colimit cocone if and only if its image under `coyoneda` at every core object is a colimit
cocone in `Type (max (w + 1) v)`. -/
theorem isColimit_iff_coyoneda_coreImage
    {I : Type (max (w + 1) v)} [SmallCategory I]
    [letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ)]
    {D : I ⥤ (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ A : Core C κ,
        Nonempty (IsColimit ((coyoneda.obj
          (op ((inclusion C κ ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A))).mapCocone c)) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  constructor
  · rintro ⟨hc⟩ A
    let := preservesColimitsOfShape_coyoneda_coreImage.{w, v} C κ A I
    exact ⟨isColimitOfPreserves _ hc⟩
  · intro hA
    let u : colimit D ⟶ c.pt := colimit.desc D c
    have hbij (A : Core C κ) :
        Function.Bijective
          (fun f : (coreGen.{w, v} C κ).obj A ⟶ colimit D ↦ f ≫ u) := by
      let G := coyoneda.obj (op ((coreGen.{w, v} C κ).obj A))
      let := preservesColimitsOfShape_coyoneda_coreImage.{w, v} C κ A I
      have hc₁ : IsColimit (G.mapCocone (colimit.cocone D)) :=
        isColimitOfPreserves G (colimit.isColimit D)
      obtain ⟨hc₂⟩ := hA A
      let e : G.obj (colimit D) ≅ G.obj c.pt := hc₁.coconePointUniqueUpToIso hc₂
      have he : G.map u = e.hom := by
        refine hc₁.hom_ext fun i ↦ ?_
        have h1 : (G.mapCocone (colimit.cocone D)).ι.app i ≫ G.map u =
            (G.mapCocone c).ι.app i := by
          change G.map (colimit.ι D i) ≫ G.map u = G.map (c.ι.app i)
          rw [← G.map_comp, colimit.ι_desc]
        exact h1.trans (hc₁.comp_coconePointUniqueUpToIso_hom hc₂ i).symm
      have : IsIso (G.map u) := by rw [he]; infer_instance
      exact (isIso_iff_bijective (G.map u)).1 this
    have hgen := isStrongGenerator_coreImage.{w, max (w + 1) v} C κ
    have : Mono u := (hgen.isSeparating.mono_iff u).2 (by
      rintro _ ⟨A⟩
      exact (hbij A).1)
    have : IsIso u := hgen.isIso_of_mono u (by
      rintro _ ⟨A⟩
      exact (hbij A).2)
    refine ⟨(colimit.isColimit D).ofIsoColimit (Cocone.ext (asIso u) fun i ↦ ?_)⟩
    exact colimit.ι_desc c i

/-- The literal inclusion into presheaves preserves lifted-rank filtered colimits once the
underlying core images are identified with the corresponding universe-lifted representables.
The required core comparison is available inside `PresentableUniverseCore`. -/
theorem preservesColimitsOfShape_presheafInclusion_of_coreIso
    (I : Type (max (w + 1) v)) [SmallCategory I]
    [letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ)]
    (e : ∀ A : Core C κ, ((inclusion C κ ⋙
        toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A).obj ≅
      uliftYoneda.{max (w + 1) v}.obj A) :
    PreservesColimitsOfShape I (isContinuous.{w, max (w + 1) v} C κ).ι := by
  let H := (isContinuous.{w, max (w + 1) v} C κ).ι
  refine preservesColimitsOfShape_of_evaluation H I fun X ↦ ?_
  let A := X.unop
  let P := (coreGen.{w, v} C κ).obj A
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let iso : coyoneda.obj (op P) ≅ H ⋙ (evaluation _ _).obj X :=
    NatIso.ofComponents (fun Q ↦ Equiv.toIso (ff.homEquiv.trans
      ((Iso.homCongr (e A) (Iso.refl (H.obj Q))).trans uliftYonedaEquiv))) (by
        intro Q R f
        ext g
        change uliftYonedaEquiv ((e A).inv ≫ H.map (g ≫ f) ≫ 𝟙 _) =
          (H.map f).app X (uliftYonedaEquiv ((e A).inv ≫ H.map g ≫ 𝟙 _))
        simp only [Category.comp_id, H.map_comp, uliftYonedaEquiv_comp]
        rfl)
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := preservesColimitsOfShape_coyoneda_coreImage.{w, v} C κ A I
  exact preservesColimitsOfShape_of_natIso iso

/-- For any object `X` of the enlarged continuous presheaf category, `X ⊗ ·` unconditionally
preserves all `Cardinal.lift κ`-filtered colimits indexed by `(max (w + 1) v)`-small categories. -/
theorem preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    (I : Type (max (w + 1) v)) [SmallCategory I]
    [letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ)] :
    PreservesColimitsOfShape I (tensorLeft X) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ)
  refine { preservesColimit := fun {D} ↦ ?_ }
  let c : Cocone (D ⋙ tensorLeft X) := (tensorLeft X).mapCocone (colimit.cocone D)
  let u : colimit (D ⋙ tensorLeft X) ⟶ X ⊗ colimit D := colimit.desc (D ⋙ tensorLeft X) c
  have hbij (A : Core C κ) :
      Function.Bijective
        (fun f : (coreGen.{w, v} C κ).obj A ⟶ colimit (D ⋙ tensorLeft X) ↦ f ≫ u) := by
    let P := (coreGen.{w, v} C κ).obj A
    let G := coyoneda.obj (op P)
    let := preservesColimitsOfShape_coyoneda_coreImage.{w, v} C κ A I
    have hD : IsColimit (G.mapCocone (colimit.cocone D)) :=
      isColimitOfPreserves G (colimit.isColimit D)
    have hXD : IsColimit (G.mapCocone (colimit.cocone (D ⋙ tensorLeft X))) :=
      isColimitOfPreserves G (colimit.isColimit (D ⋙ tensorLeft X))
    constructor
    · intro f₁ f₂ heq
      obtain ⟨i₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hXD f₁
      obtain ⟨i₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hXD f₂
      change (a₁ ≫ colimit.ι (D ⋙ tensorLeft X) i₁) ≫ u =
          (a₂ ≫ colimit.ι (D ⋙ tensorLeft X) i₂) ≫ u at heq
      rw [Category.assoc, colimit.ι_desc, Category.assoc, colimit.ι_desc] at heq
      change a₁ ≫ (X ◁ colimit.ι D i₁) = a₂ ≫ (X ◁ colimit.ι D i₂) at heq
      have hfst : a₁ ≫ CartesianMonoidalCategory.fst X (D.obj i₁) =
          a₂ ≫ CartesianMonoidalCategory.fst X (D.obj i₂) := by
        have h := congrArg (· ≫ CartesianMonoidalCategory.fst X (colimit D)) heq
        simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] using h
      have hsnd : (a₁ ≫ CartesianMonoidalCategory.snd X (D.obj i₁)) ≫ colimit.ι D i₁ =
          (a₂ ≫ CartesianMonoidalCategory.snd X (D.obj i₂)) ≫ colimit.ι D i₂ := by
        have h := congrArg (· ≫ CartesianMonoidalCategory.snd X (colimit D)) heq
        simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] using h
      obtain ⟨k, α₁, α₂, hα⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ G) hD).1 hsnd
      change (a₁ ≫ CartesianMonoidalCategory.snd X (D.obj i₁)) ≫ D.map α₁ =
          (a₂ ≫ CartesianMonoidalCategory.snd X (D.obj i₂)) ≫ D.map α₂ at hα
      have ha : a₁ ≫ (X ◁ D.map α₁) = a₂ ≫ (X ◁ D.map α₂) := by
        apply CartesianMonoidalCategory.hom_ext
        · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] using hfst
        · simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] using hα
      change a₁ ≫ colimit.ι (D ⋙ tensorLeft X) i₁ = a₂ ≫ colimit.ι (D ⋙ tensorLeft X) i₂
      rw [← colimit.w (D ⋙ tensorLeft X) α₁, ← colimit.w (D ⋙ tensorLeft X) α₂]
      change a₁ ≫ (X ◁ D.map α₁) ≫ colimit.ι (D ⋙ tensorLeft X) k =
          a₂ ≫ (X ◁ D.map α₂) ≫ colimit.ι (D ⋙ tensorLeft X) k
      rw [← Category.assoc, ← Category.assoc, ha]
    · intro h
      obtain ⟨i, g, hg⟩ := Types.jointly_surjective_of_isColimit hD
        (h ≫ CartesianMonoidalCategory.snd X (colimit D))
      change g ≫ colimit.ι D i = h ≫ CartesianMonoidalCategory.snd X (colimit D) at hg
      refine ⟨CartesianMonoidalCategory.lift (h ≫ CartesianMonoidalCategory.fst X (colimit D)) g ≫
          colimit.ι (D ⋙ tensorLeft X) i, ?_⟩
      dsimp only
      rw [Category.assoc, colimit.ι_desc]
      change CartesianMonoidalCategory.lift (h ≫ CartesianMonoidalCategory.fst X (colimit D)) g ≫
          (X ◁ colimit.ι D i) = h
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [hg]
  have hgen := isStrongGenerator_coreImage.{w, max (w + 1) v} C κ
  have : Mono u := (hgen.isSeparating.mono_iff u).2 (by
    rintro _ ⟨A⟩
    exact (hbij A).1)
  have : IsIso u := hgen.isIso_of_mono u (by
    rintro _ ⟨A⟩
    exact (hbij A).2)
  exact preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
    ((colimit.isColimit (D ⋙ tensorLeft X)).ofIsoColimit
      (Cocone.ext (asIso u) fun i ↦ colimit.ι_desc c i))

/-- For any object `X` of the enlarged continuous presheaf category, `· ⊗ X` unconditionally
preserves all `Cardinal.lift κ`-filtered colimits indexed by `(max (w + 1) v)`-small categories. -/
theorem preservesColimitsOfShape_tensorRight_of_isCardinalFiltered
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    (I : Type (max (w + 1) v)) [SmallCategory I]
    [letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ)] :
    PreservesColimitsOfShape I (tensorRight X) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered.{w, v} C κ X I
  exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- Specialization to original-universe `w`-small `κ`-filtered indexing categories for `X ⊗ ·`. -/
theorem preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered_small
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    (I : Type w) [SmallCategory I] [IsCardinalFiltered I κ] :
    PreservesColimitsOfShape I (tensorLeft X) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let I' := AsSmall.{max (w + 1) v} I
  let e : I ≌ I' := AsSmall.equiv
  have : IsCardinalFiltered I' (Cardinal.lift.{max (w + 1) v} κ) := by
    have : IsCardinalFiltered I (Cardinal.lift.{max (w + 1) v} κ) :=
      ⟨fun D hD ↦ ⟨IsCardinalFiltered.cocone D ((hasCardinalLT_lift_iff _ κ).1 hD)⟩⟩
    exact IsCardinalFiltered.of_equivalence _ e
  let := preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered.{w, v} C κ X I'
  exact preservesColimitsOfShape_of_equiv e.symm (tensorLeft X)

/-- Specialization to original-universe `w`-small `κ`-filtered indexing categories for `· ⊗ X`. -/
theorem preservesColimitsOfShape_tensorRight_of_isCardinalFiltered_small
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    (I : Type w) [SmallCategory I] [IsCardinalFiltered I κ] :
    PreservesColimitsOfShape I (tensorRight X) := by
  let := preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered_small.{w, v} C κ X I
  exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-! ### Part 2: Essential image of `κ'`-presentable objects and colimit preservation on `C`-images -/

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

/-- Every `Cardinal.lift κ`-presentable object of the enlarged continuous presheaf category lies in
the essential image of `toContinuousPresheaves`. -/
theorem mem_essImage_of_isCardinalPresentable_lift
    (P : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    [letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalPresentable P (Cardinal.lift.{max (w + 1) v} κ)] :
    (toContinuousPresheaves.{w, max (w + 1) v} C κ).essImage P := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
  let : (Jfun.{w, v} C κ).Full := ff.full
  let : (Jfun.{w, v} C κ).Faithful := ff.faithful
  obtain ⟨I, _, _, ⟨p⟩⟩ := exists_cardinalFilteredCoreImagePresentation.{w, max (w + 1) v} C κ P
  obtain ⟨i, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    (Cardinal.lift.{max (w + 1) v} κ) p.isColimit (𝟙 P)
  obtain ⟨A, hA⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj i)
  exact mem_essImage_of_retract (Jfun.{w, v} C κ) ⟨f, p.ι.app i, hf⟩
    ⟨(inclusion C κ).obj A, ⟨eqToIso hA⟩⟩

private def tensorLeftCompNatIso
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (A : C) :
    tensorLeft A ⋙ Jfun.{w, v} C κ ≅ Jfun.{w, v} C κ ⋙ tensorLeft ((Jfun.{w, v} C κ).obj A) :=
  NatIso.ofComponents
    (fun Y ↦ (Functor.Monoidal.μIso (Jfun.{w, v} C κ) A Y).symm)
    (fun {Y Z} f ↦ by
      simpa only [Functor.comp_obj, Functor.comp_map, curriedTensor_obj_obj, curriedTensor_obj_map,
        Iso.symm_hom, Functor.Monoidal.μIso_inv] using
        (Functor.OplaxMonoidal.δ_natural_right (Jfun.{w, v} C κ) A f).symm)

/-- If `tensorLeft A` preserves `K`-shaped colimits in `C` (for `K` `w`-small), then
`tensorLeft (J.obj A)` preserves the colimit of `D ⋙ J` for every `D : K ⥤ C`.
This is where the source tensor law is used. The colimit of `D` is preserved first by
`tensorLeft A` and then by the comparison, whose tensor isomorphism identifies the image
cocone with the one for `tensorLeft (J.obj A)`. -/
theorem preservesColimit_tensorLeft_obj_comp
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    {K : Type w} [SmallCategory K] (A : C) [PreservesColimitsOfShape K (tensorLeft A)]
    (D : K ⥤ C) :
    PreservesColimit (D ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ)
      (tensorLeft ((toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A)) := by
  let := preservesColimitsOfSize_toContinuousPresheaves.{w, v} C κ
  let J := Jfun.{w, v} C κ
  let e : tensorLeft A ⋙ J ≅ J ⋙ tensorLeft (J.obj A) := tensorLeftCompNatIso.{w, v} C κ A
  have hc₁ : IsColimit (J.mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves J (colimit.isColimit D)
  have hc₂ : IsColimit ((tensorLeft A ⋙ J).mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves (tensorLeft A ⋙ J) (colimit.isColimit D)
  let eD : D ⋙ tensorLeft A ⋙ J ≅ (D ⋙ J) ⋙ tensorLeft (J.obj A) :=
    Functor.isoWhiskerLeft D e ≪≫ (Functor.associator D J (tensorLeft (J.obj A))).symm
  have hc₃ : IsColimit ((Cocone.precompose eD.hom).obj
      ((tensorLeft (J.obj A)).mapCocone (J.mapCocone (colimit.cocone D)))) := by
    refine hc₂.ofIsoColimit (Cocone.ext (e.app (colimit D)) fun k ↦ ?_)
    dsimp [Functor.mapCocone, Cocone.precompose, eD]
    rw [Category.comp_id]
    exact e.hom.naturality (colimit.ι D k)
  have hc₄ : IsColimit ((tensorLeft (J.obj A)).mapCocone (J.mapCocone (colimit.cocone D))) :=
    (IsColimit.precomposeHomEquiv eD _).1 hc₃
  exact preservesColimit_of_preserves_colimit_cocone hc₁ hc₄

/-- General colimit-commutation helper: if `F : E ⥤ E` preserves `I`-shaped colimits and preserves
the colimit of each diagram `Φ.obj i : K ⥤ E`, then `F` preserves the colimit of `colimit Φ`. -/
private theorem preservesColimit_of_colimit_presentation
    {E : Type*} [Category* E] {I K : Type*} [Category* I] [Category* K]
    [HasColimitsOfShape I E] [HasColimitsOfShape K E]
    (F : E ⥤ E) [PreservesColimitsOfShape I F]
    (Φ : I ⥤ K ⥤ E) (cΦ : Cocone Φ) (hcΦ : IsColimit cΦ)
    (hΦ : ∀ i : I, PreservesColimit (Φ.obj i) F) :
    PreservesColimit cΦ.pt F := by
  have hcolim_cΦ : IsColimit (F.mapCocone (colim.mapCocone cΦ)) :=
    isColimitOfPreserves (colim ⋙ F) hcΦ
  have heval_cΦ (k : K) : IsColimit (F.mapCocone (((evaluation K E).obj k).mapCocone cΦ)) :=
    isColimitOfPreserves (((evaluation K E).obj k) ⋙ F) hcΦ
  have hΦF (i : I) : IsColimit (F.mapCocone (colimit.cocone (Φ.obj i))) := by
    let := hΦ i
    exact isColimitOfPreserves F (colimit.isColimit (Φ.obj i))
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit cΦ.pt) ?_
  let coconeFor (s : Cocone (cΦ.pt ⋙ F)) (i : I) : Cocone (Φ.obj i ⋙ F) :=
    { pt := s.pt
      ι :=
        { app := fun k ↦ F.map ((cΦ.ι.app i).app k) ≫ s.ι.app k
          naturality := fun {k₁ k₂} f ↦ by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map]
            rw [Category.comp_id, ← Category.assoc, ← F.map_comp,
              (cΦ.ι.app i).naturality f, F.map_comp, Category.assoc]
            exact congrArg (F.map ((cΦ.ι.app i).app k₁) ≫ ·) (s.w f) } }
  let outerCocone (s : Cocone (cΦ.pt ⋙ F)) : Cocone ((Φ ⋙ colim) ⋙ F) :=
    { pt := s.pt
      ι :=
        { app := fun i ↦ (hΦF i).desc (coconeFor s i)
          naturality := fun {i₁ i₂} g ↦ by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map]
            rw [Category.comp_id]
            refine (hΦF i₁).hom_ext fun k ↦ ?_
            have h1 : F.map (colimit.ι (Φ.obj i₁) k) ≫ F.map (colim.map (Φ.map g)) ≫
                (hΦF i₂).desc (coconeFor s i₂) =
                F.map ((Φ.map g).app k) ≫ F.map (colimit.ι (Φ.obj i₂) k) ≫
                  (hΦF i₂).desc (coconeFor s i₂) := by
              rw [← Category.assoc, ← F.map_comp]
              have hι : colimit.ι (Φ.obj i₁) k ≫ colim.map (Φ.map g) =
                  (Φ.map g).app k ≫ colimit.ι (Φ.obj i₂) k := ι_colimMap (Φ.map g) k
              rw [hι, F.map_comp, Category.assoc]
            change F.map (colimit.ι (Φ.obj i₁) k) ≫ F.map (colim.map (Φ.map g)) ≫
                (hΦF i₂).desc (coconeFor s i₂) =
                F.map (colimit.ι (Φ.obj i₁) k) ≫ (hΦF i₁).desc (coconeFor s i₁)
            have hf2 : F.map (colimit.ι (Φ.obj i₂) k) ≫ (hΦF i₂).desc (coconeFor s i₂) =
                F.map ((cΦ.ι.app i₂).app k) ≫ s.ι.app k := (hΦF i₂).fac (coconeFor s i₂) k
            have hf1 : F.map (colimit.ι (Φ.obj i₁) k) ≫ (hΦF i₁).desc (coconeFor s i₁) =
                F.map ((cΦ.ι.app i₁).app k) ≫ s.ι.app k := (hΦF i₁).fac (coconeFor s i₁) k
            rw [h1, hf2, hf1, ← Category.assoc, ← F.map_comp]
            exact congrArg (fun t ↦ F.map t ≫ s.ι.app k) (NatTrans.congr_app (cΦ.w g) k) } }
  refine
    { desc := fun s ↦ hcolim_cΦ.desc (outerCocone s)
      fac := fun s k ↦ by
        refine (heval_cΦ k).hom_ext fun i ↦ ?_
        change F.map ((cΦ.ι.app i).app k) ≫ F.map (colimit.ι cΦ.pt k) ≫
            hcolim_cΦ.desc (outerCocone s) =
          F.map ((cΦ.ι.app i).app k) ≫ s.ι.app k
        have hnat : (cΦ.ι.app i).app k ≫ colimit.ι cΦ.pt k =
            colimit.ι (Φ.obj i) k ≫ colim.map (cΦ.ι.app i) := (ι_colimMap (cΦ.ι.app i) k).symm
        rw [← Category.assoc, ← F.map_comp, hnat, F.map_comp, Category.assoc]
        have hfac : F.map (colim.map (cΦ.ι.app i)) ≫ hcolim_cΦ.desc (outerCocone s) =
            (hΦF i).desc (coconeFor s i) := hcolim_cΦ.fac (outerCocone s) i
        rw [hfac]
        exact (hΦF i).fac (coconeFor s i) k
      uniq := fun s m hm ↦ by
        refine hcolim_cΦ.hom_ext fun i ↦ ?_
        have hfac : F.map (colim.map (cΦ.ι.app i)) ≫ hcolim_cΦ.desc (outerCocone s) =
            (hΦF i).desc (coconeFor s i) := hcolim_cΦ.fac (outerCocone s) i
        change F.map (colim.map (cΦ.ι.app i)) ≫ m =
            F.map (colim.map (cΦ.ι.app i)) ≫ hcolim_cΦ.desc (outerCocone s)
        rw [hfac]
        refine (hΦF i).hom_ext fun k ↦ ?_
        have hf : F.map (colimit.ι (Φ.obj i) k) ≫ (hΦF i).desc (coconeFor s i) =
            F.map ((cΦ.ι.app i).app k) ≫ s.ι.app k := (hΦF i).fac (coconeFor s i) k
        change F.map (colimit.ι (Φ.obj i) k) ≫ F.map (colim.map (cΦ.ι.app i)) ≫ m =
            F.map (colimit.ι (Φ.obj i) k) ≫ (hΦF i).desc (coconeFor s i)
        rw [hf, ← Category.assoc, ← F.map_comp]
        have hι : colimit.ι (Φ.obj i) k ≫ colim.map (cΦ.ι.app i) =
            (cΦ.ι.app i).app k ≫ colimit.ι cΦ.pt k := ι_colimMap (cΦ.ι.app i) k
        rw [hι, F.map_comp, Category.assoc]
        exact congrArg (F.map ((cΦ.ι.app i).app k) ≫ ·) (hm k) }

/-- For any `w`-small indexing category `K` with fewer than `κ` arrows, if `tensorLeft A` preserves
`K`-shaped colimits in `C`, then `tensorLeft (J.obj A)` preserves all `K`-shaped colimits in the
enlarged continuous presheaf category. -/
theorem preservesColimitsOfShape_tensorLeft_obj_of_hasCardinalLT
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    {K : Type w} [SmallCategory K] (hK : HasCardinalLT (Arrow K) κ)
    (A : C) [PreservesColimitsOfShape K (tensorLeft A)] :
    PreservesColimitsOfShape K
      (tensorLeft ((toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A)) := by
  let κ' : Cardinal.{max (w + 1) v} := Cardinal.lift.{max (w + 1) v} κ
  let : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let K' := AsSmall.{max (w + 1) v} K
  let eK : K' ≌ K := AsSmall.equiv.symm
  have hK' : HasCardinalLT (Arrow K') κ' := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hmk : Cardinal.mk (Arrow K') = Cardinal.lift.{max (w + 1) v} (Cardinal.mk (Arrow K)) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.eq.2 ⟨
        { toFun := fun a ↦ ULift.up (Arrow.mk (eK.functor.map a.hom))
          invFun := fun a ↦ Arrow.mk (eK.inverse.map a.down.hom)
          left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
    rw [hmk]
    exact Cardinal.lift_lt.2 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hK)
  let : IsCardinalLocallyPresentable (K' ⥤ Target.{w, v} C κ) κ' :=
    isCardinalLocallyPresentable_functorCategory K' κ'
  have hPresK' : PreservesColimitsOfShape K' (tensorLeft ((Jfun.{w, v} C κ).obj A)) := by
    refine { preservesColimit := fun {D'} ↦ ?_ }
    obtain ⟨I, catI, filtI, ⟨p⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable (K' ⥤ Target.{w, v} C κ) κ').exists_colimitsOfShape D'
    let : SmallCategory I := catI
    let : IsCardinalFiltered I κ' := filtI
    let := preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered.{w, v} C κ
      ((Jfun.{w, v} C κ).obj A) I
    have hΦ (i : I) : PreservesColimit (p.diag.obj i) (tensorLeft ((Jfun.{w, v} C κ).obj A)) := by
      have hi : IsCardinalPresentable (p.diag.obj i) κ' := p.prop_diag_obj i
      have hEss (k : K) : (Jfun.{w, v} C κ).essImage ((eK.inverse ⋙ p.diag.obj i).obj k) := by
        have : IsCardinalPresentable ((eK.inverse ⋙ p.diag.obj i).obj k) κ' :=
          isCardinalPresentable_eval K' κ' hK' (eK.inverse.obj k) (p.diag.obj i)
        exact mem_essImage_of_isCardinalPresentable_lift.{w, v} C κ _
      let ff := fullyFaithful_toContinuousPresheaves.{w, max (w + 1) v} C κ
      let : (Jfun.{w, v} C κ).Full := ff.full
      let : (Jfun.{w, v} C κ).Faithful := ff.faithful
      let Ψ₀ : K ⥤ C := Functor.essImage.liftFunctor (eK.inverse ⋙ p.diag.obj i) (Jfun.{w, v} C κ) hEss
      let eΨ : Ψ₀ ⋙ Jfun.{w, v} C κ ≅ eK.inverse ⋙ p.diag.obj i :=
        Functor.essImage.liftFunctorCompIso _ _ hEss
      let := preservesColimit_tensorLeft_obj_comp.{w, v} C κ A Ψ₀
      have : PreservesColimit (eK.inverse ⋙ p.diag.obj i) (tensorLeft ((Jfun.{w, v} C κ).obj A)) :=
        preservesColimit_of_iso_diagram (tensorLeft ((Jfun.{w, v} C κ).obj A)) eΨ
      have hwh : IsColimit (((tensorLeft ((Jfun.{w, v} C κ).obj A)).mapCocone
          (colimit.cocone (p.diag.obj i))).whisker eK.inverse) :=
        isColimitOfPreserves (tensorLeft ((Jfun.{w, v} C κ).obj A))
          ((Functor.Final.isColimitWhiskerEquiv eK.inverse _).2 (colimit.isColimit (p.diag.obj i)))
      exact preservesColimit_of_preserves_colimit_cocone (colimit.isColimit (p.diag.obj i))
        ((Functor.Final.isColimitWhiskerEquiv eK.inverse _).1 hwh)
    exact preservesColimit_of_colimit_presentation (tensorLeft ((Jfun.{w, v} C κ).obj A))
      p.diag p.cocone p.isColimit hΦ
  exact preservesColimitsOfShape_of_equiv eK (tensorLeft ((Jfun.{w, v} C κ).obj A))

/-- If `tensorLeft A` preserves all `w`-small colimits in `C`, then `tensorLeft (J.obj A)`
preserves ALL `(max (w + 1) v)`-small colimits in the enlarged continuous presheaf category. -/
theorem preservesColimitsOfSize_tensorLeft_obj
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (A : C) [PreservesColimitsOfSize.{w, w} (tensorLeft A)] :
    PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v}
      (tensorLeft ((toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A)) := by
  let κ' : Cardinal.{max (w + 1) v} := Cardinal.lift.{max (w + 1) v} κ
  let : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let F := tensorLeft ((Jfun.{w, v} C κ).obj A)
  -- Step 1: `F` preserves coequalizers (`WalkingParallelPair` has finitely many arrows `< κ`).
  have hCoeq : PreservesColimitsOfShape WalkingParallelPair F := by
    let W := AsSmall.{w} WalkingParallelPair
    let eW : W ≌ WalkingParallelPair := AsSmall.equiv.symm
    have hFin : Finite (Arrow W) := by
      let eqv : Arrow W ≃ Arrow WalkingParallelPair :=
        { toFun := fun a ↦ Arrow.mk (eW.functor.map a.hom)
          invFun := fun a ↦ Arrow.mk (eW.inverse.map a.hom)
          left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
          right_inv := fun ⟨l, r, f⟩ ↦ rfl }
      exact Finite.of_equiv _ eqv.symm
    have hW : HasCardinalLT (Arrow W) κ :=
      hasCardinalLT_of_finite _ κ (Cardinal.IsRegular.aleph0_le Fact.out)
    let := preservesColimitsOfShape_tensorLeft_obj_of_hasCardinalLT.{w, v} C κ hW A
    exact preservesColimitsOfShape_of_equiv eW F
  -- Step 2: `F` preserves all `(max (w + 1) v)`-small coproducts via `< κ'`-small sub-coproducts.
  have hCoprod (S : Type (max (w + 1) v)) :
      PreservesColimitsOfShape (Discrete.{max (w + 1) v} S) F := by
    refine { preservesColimit := fun {D} ↦ ?_ }
    have hD : PreservesColimit (Discrete.functor (D.obj ∘ Discrete.mk)) F := by
      let Y : S → Target.{w, v} C κ := D.obj ∘ Discrete.mk
      let Sub := CardinalDirectedPoset.SetCardinalLT κ' S
      let : IsCardinalFiltered Sub κ' := inferInstance
      let := preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered.{w, v} C κ
        ((Jfun.{w, v} C κ).obj A) Sub
      have hPresSub (T : Sub) : PreservesColimit (Discrete.functor (fun t : T.1 ↦ Y t.1)) F := by
        have hT₀ : HasCardinalLT T.1 κ := (hasCardinalLT_lift_iff T.1 κ).1 T.2
        let : Small.{w} T.1 := hT₀.small
        let T₀ := Shrink.{w} T.1
        let eT : Discrete T₀ ≌ Discrete T.1 := Discrete.equivalence (equivShrink.{w} T.1).symm
        have hArr : HasCardinalLT (Arrow (Discrete T₀)) κ :=
          (hasCardinalLT_arrow_discrete_iff κ).2
            (hT₀.of_injective (equivShrink.{w} T.1).symm (equivShrink.{w} T.1).symm.injective)
        let := preservesColimitsOfShape_tensorLeft_obj_of_hasCardinalLT.{w, v} C κ hArr A
        have : PreservesColimitsOfShape (Discrete T.1) F := preservesColimitsOfShape_of_equiv eT F
        infer_instance
      let Φ : Sub ⥤ Target.{w, v} C κ :=
        { obj := fun T ↦ ∐ (fun t : T.1 ↦ Y t.1)
          map := fun {T₁ T₂} h ↦ Sigma.desc (fun t ↦ Sigma.ι (fun u : T₂.1 ↦ Y u.1) ⟨t.1, h.le t.2⟩)
          map_id := fun T ↦ by
            apply Sigma.hom_ext
            intro t
            simp
          map_comp := fun {T₁ T₂ T₃} h₁ h₂ ↦ by
            apply Sigma.hom_ext
            intro t
            simp }
      let cΦ : Cocone Φ :=
        { pt := ∐ Y
          ι :=
            { app := fun T ↦ Sigma.desc (fun t ↦ Sigma.ι Y t.1)
              naturality := fun {T₁ T₂} h ↦ by
                apply Sigma.hom_ext
                intro t
                simp [Φ] } }
      have hcΦ : IsColimit cΦ :=
        { desc := fun s ↦ Sigma.desc (fun x ↦
            Sigma.ι (fun t : (CardinalDirectedPoset.SetCardinalLT.singleton κ' x).1 ↦ Y t.1)
              ⟨x, Set.mem_singleton x⟩ ≫
              s.ι.app (CardinalDirectedPoset.SetCardinalLT.singleton κ' x))
          fac := fun s T ↦ by
            apply Sigma.hom_ext
            intro t
            dsimp only [cΦ]
            rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
            have hle : CardinalDirectedPoset.SetCardinalLT.singleton κ' t.1 ≤ T :=
              Set.singleton_subset_iff.2 t.2
            have hw := s.w (homOfLE hle)
            rw [← hw]
            simp [Φ]
          uniq := fun s m hm ↦ by
            apply Sigma.hom_ext
            intro x
            rw [Sigma.ι_comp_desc]
            have h := hm (CardinalDirectedPoset.SetCardinalLT.singleton κ' x)
            have h' := congrArg (Sigma.ι
              (fun t : (CardinalDirectedPoset.SetCardinalLT.singleton κ' x).1 ↦ Y t.1)
              ⟨x, Set.mem_singleton x⟩ ≫ ·) h
            simpa [cΦ] using h' }
      have hFΦ : IsColimit (F.mapCocone cΦ) := isColimitOfPreserves F hcΦ
      have hFT (T : Sub) : IsColimit (F.mapCocone (Cofan.mk (Φ.obj T)
          (fun t : T.1 ↦ Sigma.ι (fun u : T.1 ↦ Y u.1) t))) := by
        let := hPresSub T
        exact isColimitOfPreserves F (coproductIsCoproduct (fun t : T.1 ↦ Y t.1))
      refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct Y) ?_
      let subCocone (s : Cocone (Discrete.functor Y ⋙ F)) (T : Sub) :
          Cocone (Discrete.functor (fun t : T.1 ↦ Y t.1) ⋙ F) :=
        { pt := s.pt
          ι := Discrete.natTrans (fun ⟨t⟩ ↦ s.ι.app ⟨t.1⟩) }
      let outerCocone (s : Cocone (Discrete.functor Y ⋙ F)) : Cocone (Φ ⋙ F) :=
        { pt := s.pt
          ι :=
            { app := fun T ↦ (hFT T).desc (subCocone s T)
              naturality := fun {T₁ T₂} h ↦ by
                dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
                  Functor.const_obj_map]
                rw [Category.comp_id]
                refine (hFT T₁).hom_ext fun ⟨t⟩ ↦ ?_
                have hf1 : F.map (Sigma.ι (fun u : T₁.1 ↦ Y u.1) t) ≫
                    (hFT T₁).desc (subCocone s T₁) = s.ι.app ⟨t.1⟩ :=
                  (hFT T₁).fac (subCocone s T₁) ⟨t⟩
                change F.map (Sigma.ι (fun u : T₁.1 ↦ Y u.1) t) ≫ F.map (Φ.map h) ≫
                    (hFT T₂).desc (subCocone s T₂) =
                  F.map (Sigma.ι (fun u : T₁.1 ↦ Y u.1) t) ≫ (hFT T₁).desc (subCocone s T₁)
                rw [hf1, ← Category.assoc, ← F.map_comp]
                have hmap : Sigma.ι (fun u : T₁.1 ↦ Y u.1) t ≫ Φ.map h =
                    Sigma.ι (fun u : T₂.1 ↦ Y u.1) ⟨t.1, h.le t.2⟩ := by simp [Φ]
                rw [hmap]
                exact (hFT T₂).fac (subCocone s T₂) ⟨⟨t.1, h.le t.2⟩⟩ } }
      refine
        { desc := fun s ↦ hFΦ.desc (outerCocone s)
          fac := fun s ⟨x⟩ ↦ by
            let T₀ := CardinalDirectedPoset.SetCardinalLT.singleton κ' x
            have hι : Sigma.ι Y x =
                Sigma.ι (fun t : T₀.1 ↦ Y t.1) ⟨x, Set.mem_singleton x⟩ ≫ cΦ.ι.app T₀ := by
              simp [cΦ]
            change F.map (Sigma.ι Y x) ≫ hFΦ.desc (outerCocone s) = s.ι.app ⟨x⟩
            rw [hι, F.map_comp, Category.assoc]
            have hfac : F.map (cΦ.ι.app T₀) ≫ hFΦ.desc (outerCocone s) =
                (hFT T₀).desc (subCocone s T₀) := hFΦ.fac (outerCocone s) T₀
            rw [hfac]
            exact (hFT T₀).fac (subCocone s T₀) ⟨⟨x, Set.mem_singleton x⟩⟩
          uniq := fun s m hm ↦ by
            refine hFΦ.hom_ext fun T ↦ ?_
            have hfac : F.map (cΦ.ι.app T) ≫ hFΦ.desc (outerCocone s) =
                (hFT T).desc (subCocone s T) := hFΦ.fac (outerCocone s) T
            change F.map (cΦ.ι.app T) ≫ m = F.map (cΦ.ι.app T) ≫ hFΦ.desc (outerCocone s)
            rw [hfac]
            refine (hFT T).hom_ext fun ⟨t⟩ ↦ ?_
            have hfT : F.map (Sigma.ι (fun u : T.1 ↦ Y u.1) t) ≫
                (hFT T).desc (subCocone s T) = s.ι.app ⟨t.1⟩ :=
              (hFT T).fac (subCocone s T) ⟨t⟩
            change F.map (Sigma.ι (fun u : T.1 ↦ Y u.1) t) ≫ F.map (cΦ.ι.app T) ≫ m =
                F.map (Sigma.ι (fun u : T.1 ↦ Y u.1) t) ≫ (hFT T).desc (subCocone s T)
            rw [hfT, ← Category.assoc, ← F.map_comp]
            have hmap : Sigma.ι (fun u : T.1 ↦ Y u.1) t ≫ cΦ.ι.app T = Sigma.ι Y t.1 := by
              simp [cΦ]
            rw [hmap]
            exact hm ⟨t.1⟩ }
    exact preservesColimit_of_iso_diagram F (Discrete.natIsoFunctor (F := D)).symm
  exact preservesColimits_of_preservesCoequalizers_and_coproducts F

/-! ### Part 3: Full `(max (w + 1) v)`-small colimit preservation for all `X` and A4 interface -/

/-- If `∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A)` on `C`, then for EVERY object `X`
of the enlarged continuous presheaf category, `X ⊗ ·` preserves ALL `(max (w + 1) v)`-small
colimits. -/
theorem preservesColimitsOfSize_tensorLeft
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v} (tensorLeft X) := by
  let κ' : Cardinal.{max (w + 1) v} := Cardinal.lift.{max (w + 1) v} κ
  let : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  obtain ⟨L, catL, filtL, ⟨p⟩⟩ :=
    exists_cardinalFilteredCoreImagePresentation.{w, max (w + 1) v} C κ X
  let : SmallCategory L := catL
  let : IsCardinalFiltered L κ' := filtL
  have hLeft (l : L) : PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v}
      (tensorLeft (p.diag.obj l)) := by
    obtain ⟨A, hA⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj l)
    let := hC ((inclusion C κ).obj A)
    have h := preservesColimitsOfSize_tensorLeft_obj.{w, v} C κ ((inclusion C κ).obj A)
    rw [← hA]
    exact h
  have hRight (Y : Target.{w, v} C κ) : PreservesColimitsOfShape L (tensorRight Y) :=
    preservesColimitsOfShape_tensorRight_of_isCardinalFiltered.{w, v} C κ Y L
  refine { preservesColimitsOfShape := fun {I} _ ↦ { preservesColimit := fun {D} ↦ ?_ } }
  have hpColim : IsColimit ((tensorRight (colimit D)).mapCocone p.cocone) := by
    let := hRight (colimit D)
    exact isColimitOfPreserves (tensorRight (colimit D)) p.isColimit
  have hpObj (i : I) : IsColimit ((tensorRight (D.obj i)).mapCocone p.cocone) := by
    let := hRight (D.obj i)
    exact isColimitOfPreserves (tensorRight (D.obj i)) p.isColimit
  have hDl (l : L) : IsColimit ((tensorLeft (p.diag.obj l)).mapCocone (colimit.cocone D)) := by
    let := hLeft l
    exact isColimitOfPreserves (tensorLeft (p.diag.obj l)) (colimit.isColimit D)
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D) ?_
  let coconeL (s : Cocone (D ⋙ tensorLeft X)) (l : L) :
      Cocone (D ⋙ tensorLeft (p.diag.obj l)) :=
    { pt := s.pt
      ι :=
        { app := fun i ↦ (p.ι.app l ▷ D.obj i) ≫ s.ι.app i
          naturality := fun {i₁ i₂} f ↦ by
            dsimp only [Functor.comp_obj, Functor.comp_map, curriedTensor_obj_obj,
              curriedTensor_obj_map, Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id, ← Category.assoc, MonoidalCategory.whisker_exchange,
              Category.assoc]
            have hs := s.w f
            dsimp only [Functor.comp_map, curriedTensor_obj_map] at hs
            rw [hs] } }
  let outerCocone (s : Cocone (D ⋙ tensorLeft X)) :
      Cocone (p.diag ⋙ tensorRight (colimit D)) :=
    { pt := s.pt
      ι :=
        { app := fun l ↦ (hDl l).desc (coconeL s l)
          naturality := fun {l₁ l₂} g ↦ by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map]
            rw [Category.comp_id]
            refine (hDl l₁).hom_ext fun i ↦ ?_
            have hf2 : (p.diag.obj l₂ ◁ colimit.ι D i) ≫ (hDl l₂).desc (coconeL s l₂) =
                (p.ι.app l₂ ▷ D.obj i) ≫ s.ι.app i := (hDl l₂).fac (coconeL s l₂) i
            have hf1 : (p.diag.obj l₁ ◁ colimit.ι D i) ≫ (hDl l₁).desc (coconeL s l₁) =
                (p.ι.app l₁ ▷ D.obj i) ≫ s.ι.app i := (hDl l₁).fac (coconeL s l₁) i
            change (p.diag.obj l₁ ◁ colimit.ι D i) ≫ (p.diag.map g ▷ colimit D) ≫
                (hDl l₂).desc (coconeL s l₂) =
              (p.diag.obj l₁ ◁ colimit.ι D i) ≫ (hDl l₁).desc (coconeL s l₁)
            rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hf2, hf1,
              ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
            exact congrArg (fun t ↦ (t ▷ D.obj i) ≫ s.ι.app i) (p.w g) } }
  refine
    { desc := fun s ↦ hpColim.desc (outerCocone s)
      fac := fun s i ↦ by
        refine (hpObj i).hom_ext fun l ↦ ?_
        change (p.ι.app l ▷ D.obj i) ≫ (X ◁ colimit.ι D i) ≫ hpColim.desc (outerCocone s) =
            (p.ι.app l ▷ D.obj i) ≫ s.ι.app i
        have hex : (p.ι.app l ▷ D.obj i) ≫ (X ◁ colimit.ι D i) =
            (p.diag.obj l ◁ colimit.ι D i) ≫ (p.ι.app l ▷ colimit D) :=
          (MonoidalCategory.whisker_exchange (p.ι.app l) (colimit.ι D i)).symm
        rw [← Category.assoc, hex, Category.assoc]
        have hfac : (p.ι.app l ▷ colimit D) ≫ hpColim.desc (outerCocone s) =
            (hDl l).desc (coconeL s l) := hpColim.fac (outerCocone s) l
        rw [hfac]
        exact (hDl l).fac (coconeL s l) i
      uniq := fun s m hm ↦ by
        refine hpColim.hom_ext fun l ↦ ?_
        have hfac : (p.ι.app l ▷ colimit D) ≫ hpColim.desc (outerCocone s) =
            (hDl l).desc (coconeL s l) := hpColim.fac (outerCocone s) l
        change (p.ι.app l ▷ colimit D) ≫ m = (p.ι.app l ▷ colimit D) ≫ hpColim.desc (outerCocone s)
        rw [hfac]
        refine (hDl l).hom_ext fun i ↦ ?_
        have hf : (p.diag.obj l ◁ colimit.ι D i) ≫ (hDl l).desc (coconeL s l) =
            (p.ι.app l ▷ D.obj i) ≫ s.ι.app i := (hDl l).fac (coconeL s l) i
        change (p.diag.obj l ◁ colimit.ι D i) ≫ (p.ι.app l ▷ colimit D) ≫ m =
            (p.diag.obj l ◁ colimit.ι D i) ≫ (hDl l).desc (coconeL s l)
        rw [hf, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
        exact congrArg ((p.ι.app l ▷ D.obj i) ≫ ·) (hm i) }

/-- If `∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A)` on `C`, then for EVERY object `X`
of the enlarged continuous presheaf category, `· ⊗ X` preserves ALL `(max (w + 1) v)`-small
colimits. -/
theorem preservesColimitsOfSize_tensorRight
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v} (tensorRight X) := by
  let := preservesColimitsOfSize_tensorLeft.{w, v} C κ hC X
  exact { preservesColimitsOfShape := fun {_} _ ↦
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X) }

/-- `X ⊗ ·` preserves all original-universe `w`-small colimits on the enlarged target. -/
theorem preservesColimitsOfSize_small_tensorLeft
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimitsOfSize.{w, w} (tensorLeft X) := by
  let := preservesColimitsOfSize_tensorLeft.{w, v} C κ hC X
  refine { preservesColimitsOfShape := fun {J} _ ↦ ?_ }
  exact preservesColimitsOfShape_of_equiv
    (AsSmall.equiv.{w, w, max (w + 1) v} (C := J)).symm (tensorLeft X)

/-- `· ⊗ X` preserves all original-universe `w`-small colimits on the enlarged target. -/
theorem preservesColimitsOfSize_small_tensorRight
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimitsOfSize.{w, w} (tensorRight X) := by
  let := preservesColimitsOfSize_tensorRight.{w, v} C κ hC X
  refine { preservesColimitsOfShape := fun {J} _ ↦ ?_ }
  exact preservesColimitsOfShape_of_equiv
    (AsSmall.equiv.{w, w, max (w + 1) v} (C := J)).symm (tensorRight X)

/-- `X ⊗ ·` preserves the initial object on the enlarged target (exact interface for enriched
category constructions). -/
theorem preservesColimit_empty_tensorLeft
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimit (Functor.empty.{0} (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
      (tensorLeft X) := by
  let := preservesColimitsOfSize_tensorLeft.{w, v} C κ hC X
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorLeft X) :=
    preservesColimitsOfShape_of_equiv
      (AsSmall.equiv.{0, 0, max (w + 1) v} (C := Discrete PEmpty.{1})).symm (tensorLeft X)
  infer_instance

/-- `· ⊗ X` preserves the initial object on the enlarged target (exact interface for enriched
category constructions). -/
theorem preservesColimit_empty_tensorRight
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimit (Functor.empty.{0} (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
      (tensorRight X) := by
  let := preservesColimitsOfSize_tensorRight.{w, v} C κ hC X
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorRight X) :=
    preservesColimitsOfShape_of_equiv
      (AsSmall.equiv.{0, 0, max (w + 1) v} (C := Discrete PEmpty.{1})).symm (tensorRight X)
  infer_instance

/-- Exact left-curried tensor colimit preservation matching the first clause of
`IsLeftQuillenBifunctor (curriedTensor _)`. -/
theorem preservesColimits_curriedTensor_obj
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimits
      ((curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory).obj X) :=
  preservesColimitsOfSize_tensorLeft.{w, v} C κ hC X

/-- Exact right-curried tensor colimit preservation matching the second clause of
`IsLeftQuillenBifunctor (curriedTensor _)`. -/
theorem preservesColimits_curriedTensor_flip_obj
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :
    PreservesColimits
      ((curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory).flip.obj X) :=
  preservesColimitsOfSize_tensorRight.{w, v} C κ hC X

/-- **A4 interface lemma:** once a model structure on the enlarged continuous presheaf category
satisfies `PushoutProductModelAxiom (curriedTensor _)`, the source colimit-preservation law on `C`
automatically discharges the two separate colimit-preservation clauses of
`IsLeftQuillenBifunctor (curriedTensor _)`. -/
theorem isLeftQuillenBifunctor_curriedTensor_of_pushoutProduct
    [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    [ModelCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (hpp : PushoutProductModelAxiom
      (curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)) :
    IsLeftQuillenBifunctor
      (curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) :=
  ⟨preservesColimits_curriedTensor_obj.{w, v} C κ hC,
   preservesColimits_curriedTensor_flip_obj.{w, v} C κ hC,
   hpp⟩

end

end HigherToposTheory.PresentableUniverseCartesianColimits
