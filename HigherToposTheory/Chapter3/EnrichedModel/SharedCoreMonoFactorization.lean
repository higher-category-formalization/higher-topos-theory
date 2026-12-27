module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
public import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! # Image factorizations with middle object in the original image -/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

universe w v u u' t s b

noncomputable section

set_option maxHeartbeats 200000 in
private theorem foldGenerators_rlp_eq_monomorphisms {E : Type b} [Category.{t} E]
    [∀ U V : E, HasBinaryCoproduct U V] {I : Type s}
    (A : I → E) (hSep : (ObjectProperty.ofObj A).IsSeparating) :
    (ofHoms fun a : I ↦ coprod.desc (𝟙 (A a)) (𝟙 (A a))).rlp = monomorphisms E := by
  let fold (a : I) : A a ⨿ A a ⟶ A a := coprod.desc (𝟙 _) (𝟙 _)
  change (ofHoms fold).rlp = monomorphisms E
  ext U V p
  constructor
  · intro hp
    apply (hSep.mono_iff p).2
    rintro _ ⟨a⟩ u v huv
    let t := coprod.desc u v
    let sq : CommSq t (fold a) p (u ≫ p) := ⟨by
      apply coprod.hom_ext <;> simp [t, fold, huv]⟩
    let : HasLiftingProperty (fold a) p := hp _ ⟨a⟩
    have hu : sq.lift = u := by
      have eq := congrArg ((coprod.inl : A a ⟶ A a ⨿ A a) ≫ ·) sq.fac_left
      change coprod.inl ≫ fold a ≫ sq.lift = coprod.inl ≫ coprod.desc u v at eq
      simpa only [← Category.assoc, show coprod.inl ≫ fold a = 𝟙 _ from coprod.inl_desc _ _,
        Category.id_comp, coprod.inl_desc] using eq
    have hv : sq.lift = v := by
      have eq := congrArg ((coprod.inr : A a ⟶ A a ⨿ A a) ≫ ·) sq.fac_left
      change coprod.inr ≫ fold a ≫ sq.lift = coprod.inr ≫ coprod.desc u v at eq
      simpa only [← Category.assoc, show coprod.inr ≫ fold a = 𝟙 _ from coprod.inr_desc _ _,
        Category.id_comp, coprod.inr_desc] using eq
    exact hu.symm.trans hv
  · intro hp
    let : Mono p := hp
    rintro _ _ _ ⟨a⟩
    constructor
    intro u v sq
    let s : A a ⟶ U := coprod.inl ≫ u
    have hs : s ≫ p = v := by
      change (coprod.inl ≫ u) ≫ p = v
      rw [Category.assoc, sq.w, ← Category.assoc,
        show coprod.inl ≫ fold a = 𝟙 _ from coprod.inl_desc _ _, Category.id_comp]
    exact CommSq.HasLift.mk' ⟨s, (cancel_mono p).1 (by rw [Category.assoc, hs, sq.w]), hs⟩

private theorem strongEpi_of_llp_monomorphisms {E : Type b} [Category.{t} E]
    [∀ (U V : E) (a b : U ⟶ V), HasEqualizer a b] {X Y : E}
    (i : X ⟶ Y) (hlp : (monomorphisms E).llp i) : StrongEpi i := by
  refine ⟨?_, ?_⟩
  · constructor
    intro T a b hab
    let sq : CommSq (equalizer.lift i hab) i (equalizer.ι a b) (𝟙 _) := ⟨by simp⟩
    let : HasLiftingProperty i (equalizer.ι a b) := hlp _ inferInstance
    have hs := congrArg (sq.lift ≫ ·) (equalizer.condition a b)
    simpa only [← Category.assoc, sq.fac_right, Category.id_comp] using hs
  · intro U V p hp
    exact hlp p hp

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  {F : C ⥤ D} (h : SharedSmallCore F)

include h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 30000 in
/-- Every morphism out of an original image object factors as a strong epimorphism
and a monomorphism through another original image object. The right lifting tests
are the image folds on the shared strong generator. -/
theorem exists_strongEpi_mono_factorization_of_mem_essImage {X Y : D}
    (f : X ⟶ Y) (hX : F.essImage X) :
    ∃ (Z : D) (e : X ⟶ Z) (m : Z ⟶ Y),
      F.essImage Z ∧ StrongEpi e ∧ Mono m ∧ e ≫ m = f := by
  let : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  let hCopC : HasColimitsOfShape (Discrete WalkingPair) C := HasColimitsOfSize.has_colimits_of_shape _
  let (U V : C) : HasBinaryCoproduct U V := hCopC.has_colimit (pair U V)
  let : HasColimitsOfSize.{0, 0} D := hasColimitsOfSizeShrink.{0, 0, max w v, max w v} D
  let hCopD : HasColimitsOfShape (Discrete WalkingPair) D := HasColimitsOfSize.has_colimits_of_shape _
  let (U V : D) : HasBinaryCoproduct U V := hCopD.has_colimit (pair U V)
  let : Fact h.rank.IsRegular := h.rank_regular
  let κ := Cardinal.lift.{v, w} h.rank
  let : Fact κ.IsRegular := ⟨Cardinal.IsRegular.lift h.rank_regular.out⟩
  let : IsCardinalLocallyPresentable D κ := h.isCardinalLocallyPresentable_target
  let : IsLocallyPresentable.{max w v} D := ⟨⟨κ, inferInstance, inferInstance⟩⟩
  let : HasLimitsOfSize.{max w v, max w v} D := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{0, 0} D := hasLimitsOfSizeShrink.{0, 0, max w v, max w v} D
  let hEq : HasLimitsOfShape WalkingParallelPair D := HasLimitsOfSize.has_limits_of_shape _
  let (U V : D) (a b : U ⟶ V) : HasEqualizer a b := hEq.has_limit (parallelPair a b)
  let : PreservesColimitsOfSize.{w, w} F := h.preservesColimits
  let : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
  let A (a : Subtype h.generator) := F.obj a.1
  let fold (a : Subtype h.generator) : A a ⨿ A a ⟶ A a := coprod.desc (𝟙 _) (𝟙 _)
  let K := ofHoms fold
  have hKsmall : Small.{w} K.toSet := inferInstance
  have hKess : ∀ a : K.toSet, F.essImage a.1.left ∧ F.essImage a.1.right := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    exact ⟨⟨a.1 ⨿ a.1, ⟨(PreservesColimitPair.iso F a.1 a.1).symm⟩⟩, ⟨a.1, ⟨Iso.refl _⟩⟩⟩
  have hKepi : ∀ a : K.toSet, Epi a.1.hom := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    change Epi (fold a)
    let : IsSplitEpi (fold a) := IsSplitEpi.mk' ⟨coprod.inl, coprod.inl_desc _ _⟩
    infer_instance
  have hKrlp : K.rlp = monomorphisms D :=
    foldGenerators_rlp_eq_monomorphisms A h.imageGen_isStrongGenerator.isSeparating
  let := cardinalIterationOrderBot κ
  let : Small.{w} K.toSet := hKsmall
  let : LocallySmall.{max w v} D := locallySmall_self D
  let : IsSmall.{max w v} K := ⟨small_max_of_small.{w, v}⟩
  have hCard : K.IsCardinalForSmallObjectArgument κ := by
    refine { preservesColimit := ?_ }
    intro U V X Y i hi f hf
    rcases hi with ⟨a⟩
    let hA : IsCardinalPresentable (A a) κ := h.imageGen_presentable _ ⟨a⟩
    let (j : Discrete WalkingPair) : IsCardinalPresentable ((pair (A a) (A a)).obj j) κ := by
      rcases j with ⟨⟨⟩⟩ <;> exact hA
    let : IsCardinalPresentable (A a ⨿ A a) κ :=
      isCardinalPresentable_of_isColimit _ (coprodIsCoprod (A a) (A a)) κ
        (hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le)
    have := preservesColimitsOfShape_of_isCardinalPresentable (A a ⨿ A a) κ κ.ord.ToType
    infer_instance
  let : K.IsCardinalForSmallObjectArgument κ := hCard
  let d := (SmallObject.functorialFactorizationData K κ).factorizationData f
  have hm : Mono d.p := Eq.mp (congrArg (fun P : MorphismProperty D ↦ P d.p) hKrlp) d.hp
  have hlp : (monomorphisms D).llp d.i :=
    Eq.mp (congrArg (fun P : MorphismProperty D ↦ P.llp d.i) hKrlp) d.hi
  exact ⟨d.Z, d.i, d.p,
    h.mem_essImage_smallObject_Z_of_epi K hKsmall hKess hKepi h.rank hCard (Arrow.mk f) hX,
    strongEpi_of_llp_monomorphisms d.i hlp, hm, d.fac⟩

end
end HigherToposTheory.EnrichedModel.SharedSmallCore
