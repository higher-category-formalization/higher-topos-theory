module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerLatching
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Projective replacements give functorial cosimplicial resolutions

For the presentation step on p. 903 of HTT, replace a diagram pulled back
along `C × Δ ⥤ C` projectively. We show directly that this gives Reedy
cofibrant frames: lifting against a simplicial monomorphism on a single
frame transposes to lifting against an objectwise trivial fibration of
power diagrams. This needs no simplicial structure on the target and no
choice of a Reedy model structure.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

open ReedyCategory

noncomputable section

variable {C : Type u} [SmallCategory C] {M : Type v} [Category.{u} M]

section Powers

variable [HasProducts.{u} M] (c : C) (K : SSet.{u}) (A : M)

private abbrev slots (j : C × SimplexCategory) := (j.1 ⟶ c) × K.obj (op j.2)

private abbrev power : C × SimplexCategory ⥤ M where
  obj j := ∏ᶜ fun _ : slots c K j ↦ A
  map {j k} f := Pi.lift fun s : slots c K k ↦
    Pi.π (fun _ : slots c K j ↦ A) (f.1 ≫ s.1, K.map f.2.op s.2)
  map_id j := by
    apply Pi.hom_ext
    intro s
    simp
  map_comp f g := by
    apply Pi.hom_ext
    intro s
    simp

variable {K A} {H : SSet.{u}} {B : M} (i : K ⟶ H) (p : A ⟶ B)

private def restrict (A : M) : power c H A ⟶ power c K A where
  app j := Pi.lift fun s : slots c K j ↦
    Pi.π (fun _ : slots c H j ↦ A) (s.1, i.app (op j.2) s.2)
  naturality j k f := by
    apply Pi.hom_ext
    intro s
    simp [power, i.naturality_apply]

private def post (K : SSet.{u}) : power c K A ⟶ power c K B where
  app j := Pi.lift fun s : slots c K j ↦ Pi.π (fun _ : slots c K j ↦ A) s ≫ p
  naturality j k f := by
    apply Pi.hom_ext
    intro s
    simp [power]

variable [HasPullbacks M]

private def comparison : power c H A ⟶ pullback (post c p K) (restrict c i B) :=
  pullback.lift (restrict c i A) (post c p H) (by
    apply NatTrans.ext
    funext j
    apply Pi.hom_ext
    intro s
    simp [post, restrict, power])

omit [HasProducts M] [HasPullbacks M] in
private theorem extend {S T : Type u} (e : S → T) (he : Function.Injective e)
    {X Y : M} (f : X ⟶ Y) [HasLiftingProperty f p]
    (a : T → (X ⟶ A)) (b : S → (Y ⟶ A)) (d : T → (Y ⟶ B))
    (ha : ∀ s, f ≫ b s = a (e s)) (hb : ∀ s, b s ≫ p = d (e s))
    (hd : ∀ t, a t ≫ p = f ≫ d t) :
    ∃ l : T → (Y ⟶ A), (∀ t, f ≫ l t = a t) ∧ (∀ s, l (e s) = b s) ∧
      ∀ t, l t ≫ p = d t := by
  have aux (t : T) : ∃ z : Y ⟶ A, f ≫ z = a t ∧ z ≫ p = d t ∧ ∀ s, e s = t → z = b s := by
    by_cases h : ∃ s, e s = t
    · obtain ⟨s, rfl⟩ := h
      exact ⟨b s, ha s, hb s, fun s' h ↦ congrArg b (he h).symm⟩
    · let sq : CommSq (a t) f p (d t) := ⟨hd t⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right, fun s h' ↦ (h ⟨s, h'⟩).elim⟩
  choose l hl hr he' using aux
  exact ⟨l, hl, fun s ↦ he' _ s rfl, hr⟩

private theorem comparison_trivial [ModelCategory M] [Mono i] (hp : trivialFibrations M p)
    (j : C × SimplexCategory) : trivialFibrations M ((comparison c i p).app j) := by
  rw [← cofibrations_rlp]
  intro X Y f hf
  have : HasLiftingProperty f p := hasLiftingProperty_of_wfs _ _ hf hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  let r := pullback.fst (post c p K) (restrict c i B)
  let t := pullback.snd (post c p K) (restrict c i B)
  let e : slots c K j → slots c H j := fun s ↦ (s.1, i.app (op j.2) s.2)
  have he : Function.Injective e := by
    intro x y h
    exact Prod.ext (congrArg (fun s : slots c H j ↦ s.1) h)
      ((mono_iff_injective (i.app (op j.2))).1 inferInstance (congrArg (fun s : slots c H j ↦ s.2) h))
  have hr : (comparison c i p).app j ≫ r.app j = (restrict c i A).app j :=
    NatTrans.congr_app (pullback.lift_fst ..) j
  have ht : (comparison c i p).app j ≫ t.app j = (post c p H).app j :=
    NatTrans.congr_app (pullback.lift_snd ..) j
  have eq : r.app j ≫ (post c p K).app j = t.app j ≫ (restrict c i B).app j :=
    NatTrans.congr_app pullback.condition j
  obtain ⟨l, hl, hlr, hlt⟩ := extend p e he f
    (fun s ↦ a ≫ Pi.π _ s) (fun s ↦ b ≫ r.app j ≫ Pi.π _ s)
    (fun s ↦ b ≫ t.app j ≫ Pi.π _ s) (by
      intro s
      rw [← Category.assoc, ← sq.w, Category.assoc, ← Category.assoc _ (r.app j), hr]
      simp [restrict, e, power]) (by
      intro s
      have h := congrArg (fun k ↦ b ≫ k ≫ Pi.π _ s) eq
      rw [Category.assoc b, Category.assoc (r.app j)]
      simpa [Category.assoc, post, restrict, power, e] using h) (by
      intro s
      rw [← Category.assoc f, ← sq.w, Category.assoc a ((comparison c i p).app j),
        ← Category.assoc ((comparison c i p).app j) (t.app j), ht]
      simp [post, power])
  refine ⟨⟨⟨Pi.lift l, ?_, ?_⟩⟩⟩
  · apply Pi.hom_ext
    intro s
    simpa using hl s
  · apply ((IsPullback.of_hasPullback (post c p K) (restrict c i B)).map
      ((evaluation _ M).obj j)).hom_ext
    · change _ ≫ r.app j = b ≫ r.app j
      rw [Category.assoc, hr]
      apply Pi.hom_ext
      intro s
      rw [Category.assoc b]
      simpa [Category.assoc, restrict, power, e] using hlr s
    · change _ ≫ t.app j = b ≫ t.app j
      rw [Category.assoc, ht]
      apply Pi.hom_ext
      intro s
      rw [Category.assoc b]
      simpa [Category.assoc, post, power] using hlt s

end Powers

section Lifting

open CategoryTheory.Prod

variable [HasProducts.{u} M] (F : C × SimplexCategory ⥤ M) (c : C)
  {K H : SSet.{u}} {A B : M}

private def transpose
    (a : K ⟶ (Presheaf.restrictedULiftYoneda.{u} (Prod.sectR c SimplexCategory ⋙ F)).obj A) :
    F ⟶ power c K A where
  app j := Pi.lift fun s : slots c K j ↦
    F.map (s.1 ×ₘ 𝟙 j.2) ≫ (a.app (op j.2) s.2).down
  naturality j k f := by
    apply Pi.hom_ext
    intro s
    simp [power]
    erw [← F.map_comp_assoc, ← F.map_comp_assoc]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · exact (Category.comp_id (f.1 ≫ s.1)).symm
    · exact (Category.comp_id f.2).trans (Category.id_comp f.2).symm

private def untranspose (z : F ⟶ power c K A) :
    K ⟶ (Presheaf.restrictedULiftYoneda.{u} (Prod.sectR c SimplexCategory ⋙ F)).obj A where
  app n := ↾fun x ↦ ULift.up (z.app (c, n.unop) ≫ Pi.π _ (𝟙 c, x))
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.down_injective
    change z.app (c, m.unop) ≫ Pi.π _ (𝟙 c, K.map f x) =
      F.map (𝟙 c ×ₘ f.unop) ≫ z.app (c, n.unop) ≫ Pi.π _ (𝟙 c, x)
    simp [power]

variable [HasColimits.{u} M] [ModelCategory M]

/-- A projectively cofibrant family takes *all* simplicial monomorphisms
on each frame to cofibrations. In particular, the argument does not require
that the cofibrant family was built using a specified cellular filtration. -/
theorem map_mono_of_projective
    (hF : projectiveCofibrations _ M (initial.to F)) (i : K ⟶ H) [Mono i] :
    letI := hasColimitsOfSizeShrink.{0,u,u,u} M
    cofibrations M ((uliftYoneda.{u}.leftKanExtension
      (Prod.sectR c SimplexCategory ⋙ F)).map i) := by
  let := hasColimitsOfSizeShrink.{0,u,u,u} M
  let adj := Presheaf.restrictedULiftYonedaAdjunction.{u}
    (uliftYoneda.{u}.leftKanExtensionUnit (Prod.sectR c SimplexCategory ⋙ F))
  rw [← trivialFibrations_llp]
  intro A B p hp
  apply (adj.hasLiftingProperty_iff i p).2
  refine ⟨fun {a b} sq ↦ ?_⟩
  have h : transpose F c a ≫ post c p K = transpose F c b ≫ restrict c i B := by
    apply NatTrans.ext
    funext j
    apply Pi.hom_ext
    intro s
    have eq : (a.app (op j.2) s.2).down ≫ p = (b.app (op j.2) (i.app (op j.2) s.2)).down :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op j.2)) s.2)
    simp [transpose, post, restrict, power]
    erw [Category.assoc, eq]
  let q := comparison c i p
  have hq := comparison_trivial c i p hp
  have : HasLiftingProperty (initial.to F) q :=
    hF q ⟨fun j ↦ (hq j).1, fun j ↦ (hq j).2⟩
  let d : CommSq (initial.to _) (initial.to F) q (pullback.lift _ _ h) :=
    ⟨initial.hom_ext _ _⟩
  refine ⟨⟨⟨untranspose F c d.lift, ?_, ?_⟩⟩⟩
  · have eq : d.lift ≫ restrict c i A = transpose F c a := by
      have he := congrArg (fun z ↦ z ≫ pullback.fst _ _) d.fac_right
      simpa only [q, comparison, Category.assoc, pullback.lift_fst, pullback.lift_snd] using he
    ext n x
    apply ULift.down_injective
    have e := congrArg (fun z ↦ z ≫ Pi.π _ (𝟙 c, x)) (NatTrans.congr_app eq (c, n.unop))
    simp [transpose, restrict, power] at e
    erw [show F.map (𝟙 c ×ₘ 𝟙 n.unop) = 𝟙 _ from F.map_id _, Category.id_comp] at e
    exact e
  · have eq : d.lift ≫ post c p H = transpose F c b := by
      have he := congrArg (fun z ↦ z ≫ pullback.snd _ _) d.fac_right
      simpa only [q, comparison, Category.assoc, pullback.lift_fst, pullback.lift_snd] using he
    ext n x
    apply ULift.down_injective
    have e := congrArg (fun z ↦ z ≫ Pi.π _ (𝟙 c, x)) (NatTrans.congr_app eq (c, n.unop))
    change (d.lift.app (c, n.unop) ≫ Pi.π _ (𝟙 c, x)) ≫ p = (b.app n x).down
    rw [Category.assoc]
    simp [transpose, post, power] at e
    erw [show F.map (𝟙 c ×ₘ 𝟙 n.unop) = 𝟙 _ from F.map_id _, Category.id_comp] at e
    exact e

end Lifting

variable [ModelCategory M]

/-- The initial relative latching maps in each cosimplicial direction are
cofibrations, with no assumption on the augmentation. -/
theorem relativeLatching_of_projective [HasColimits.{u} M] [HasProducts.{u} M]
    (F : C × SimplexCategory ⥤ M) (hF : projectiveCofibrations _ M (initial.to F))
    (c : C) (n : ℕ) : cofibrations M (relativeLatchingMap
      (initial.to (Prod.sectR c SimplexCategory ⋙ F)) simplexReedyCategory ⦋n⦌) := by
  let := hasColimitsOfSizeShrink.{0,u,u,u} M
  let X := Prod.sectR c SimplexCategory ⋙ F
  let α := uliftYoneda.{u}.leftKanExtensionUnit X
  let hα : IsIso α := ((Presheaf.isLeftKanExtension_along_uliftYoneda_iff.{u} α).1
    inferInstance).1
  let e := asIso α
  let := (Presheaf.restrictedULiftYonedaAdjunction.{u} α).isLeftAdjoint
  apply (relativeLatching_iff _ (initial.to X)
    (fun k ↦ IsInitial.isInitialObj ((evaluation _ M).obj k) _ initialIsInitial) n).2
  apply (boundaryTest_iff_latching (uliftYoneda.{u}.leftKanExtension X) e _).1 _ n
  rintro _ _ _ ⟨m⟩
  exact map_mono_of_projective F c hF (boundary.{u} m).ι

variable [IsLocallyPresentable.{u} M] {I : MorphismProperty M} [IsSmall.{u} I]

/-- For *any* small diagram `Y`, construct a single family of frames and an
augmentation natural in both variables. The projection is even an objectwise
trivial fibration. Only the generating cofibrations are needed. No density
of this family is asserted. -/
theorem exists_resolutions (hI : I.rlp = trivialFibrations M) (Y : C ⥤ M) :
    ∃ (F : C × SimplexCategory ⥤ M) (p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
      (∀ j, trivialFibrations M (p.app j)) ∧
      ∀ (c : C) (n : ℕ), cofibrations M (relativeLatchingMap
        (initial.to (Prod.sectR c SimplexCategory ⋙ F)) simplexReedyCategory ⦋n⦌) := by
  let J := C × SimplexCategory
  let K := projectiveGenerators J I
  let := projectiveDiagram_isLocallyPresentable J M
  let := hasFunctorialFactorization_smallObject K
  let d := factorizationData (weakSaturation.{u} K) K.rlp
    (initial.to (CategoryTheory.Prod.fst C SimplexCategory ⋙ Y))
  have hk : K.rlp = (trivialFibrations M).functorCategory J :=
    (projectiveGenerators_rlp J I).trans (by rw [hI])
  have hp := d.hp
  rw (occs := .pos [1]) [hk] at hp
  refine ⟨_, d.p, hp, ?_⟩
  let : HasLimitsOfSize.{u,u} M := hasLimitsOfSize_of_isLocallyPresentable
  apply relativeLatching_of_projective
  rw [initial.hom_ext (initial.to _) d.i]
  intro X Z q hq
  apply weakSaturation_le_llp_rlp K _ d.hi q
  rw [hk]
  exact fun j ↦ ⟨hq.1 j, hq.2 j⟩

end

end HigherToposTheory.WeakExponentialLimit.Dugger
