module

public import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Small detection by cofibrations with cofibrant domains

For the presentation used on HTT p. 903 the original generating cofibrations
need not have cofibrant domains. Replace both ends of each arrow cofibrantly
and then take the fibration factor. This accessible operation turns a small
filtered generator of the arrow category into a small family of lifting tests
on fibrations. No properness or enrichment is needed.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open HigherToposTheory.EnrichedModel

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

variable {M : Type v} [Category.{u} M] [ModelCategory M]

/-- Transfer lifting across a weak equivalence over the base by factoring
it and retracting the trivial cofibration. -/
private theorem transfer {A B X Y Z : M} (j : A ⟶ B) (hj : cofibrations M j)
    (g : X ⟶ Z) (hg : fibrations M g) (p : Y ⟶ Z) (a : X ⟶ Y)
    (ha : weakEquivalences M a) (e : a ≫ p = g) (h : HasLiftingProperty j p) :
    HasLiftingProperty j g := by
  let d := factorizationData (trivialCofibrations M) (fibrations M) a
  have hw : weakEquivalences M d.p := (weakEquivalences M).of_precomp d.i d.p d.hi.2
    (by rw [d.fac]; exact ha)
  have := hasLiftingProperty_of_wfs _ _ hj (show trivialFibrations M d.p from ⟨d.hp, hw⟩)
  have := HasLiftingProperty.of_comp_right p d.p j
  have := hasLiftingProperty_of_wfs _ _ d.hi hg
  let r : CommSq (𝟙 X) d.i g (d.p ≫ p) := ⟨by rw [← Category.assoc, d.fac, e, Category.id_comp]⟩
  constructor
  intro x y sq
  let s : CommSq (x ≫ d.i) j (d.p ≫ p) y := ⟨by rw [Category.assoc, ← r.w, Category.id_comp, sq.w]⟩
  exact CommSq.HasLift.mk' ⟨s.lift ≫ r.lift, by rw [← Category.assoc, s.fac_left,
    Category.assoc, r.fac_left, Category.comp_id], by rw [Category.assoc, r.fac_right, s.fac_right]⟩

private theorem transfer_square {A B X Y U V : M} (j : A ⟶ B) (hj : cofibrations M j)
    (f : X ⟶ Y) (g : U ⟶ V) (hg : fibrations M g) (a : U ⟶ X) (b : V ⟶ Y)
    (ha : weakEquivalences M a) (hb : trivialFibrations M b) (e : a ≫ f = g ≫ b)
    (h : HasLiftingProperty j f) : HasLiftingProperty j g := by
  let t := pullback.lift a g e
  have hf : trivialFibrations M (pullback.fst f b) :=
    (trivialFibrations M).of_isPullback (IsPullback.of_hasPullback f b).flip hb
  have ht : weakEquivalences M t := (weakEquivalences M).of_postcomp t _ hf.2
    (by rw [show t ≫ pullback.fst f b = a from pullback.lift_fst ..]; exact ha)
  apply transfer j hj g hg (pullback.snd f b) t ht (pullback.lift_snd ..)
  constructor
  intro x y sq
  let s : CommSq (x ≫ pullback.fst f b) j f (y ≫ b) :=
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
  exact CommSq.HasLift.mk' ⟨pullback.lift s.lift y s.fac_right,
    by apply pullback.hom_ext <;> simp [sq.w], pullback.lift_snd ..⟩

/-- If every map from a small stage into `g` lifts against the cofibration
factor of the stage, each generator square factoring through that stage lifts. -/
private theorem stage_lift (a s g : Arrow M) (x : a ⟶ s) (y : s ⟶ g)
    (ha : cofibrations M a.hom)
    (h : HasLiftingProperty (factorizationData (cofibrations M) (trivialFibrations M) s.hom).i
      g.hom) : ∃ l : a.right ⟶ g.left, a.hom ≫ l = (x ≫ y).left ∧ l ≫ g.hom = (x ≫ y).right := by
  let d := factorizationData (cofibrations M) (trivialFibrations M) s.hom
  have := hasLiftingProperty_of_wfs _ _ ha d.hp
  let t : CommSq (x.left ≫ d.i) a.hom d.p x.right :=
    ⟨by rw [Category.assoc, d.fac, Arrow.w]⟩
  let r : CommSq y.left d.i g.hom (d.p ≫ y.right) :=
    ⟨by rw [← Category.assoc, d.fac, Arrow.w]⟩
  refine ⟨t.lift ≫ r.lift, ?_, ?_⟩
  · rw [← Category.assoc, t.fac_left, Category.assoc, r.fac_left]; rfl
  · rw [Category.assoc, r.fac_right, ← Category.assoc, t.fac_right]; rfl

variable [IsLocallyPresentable.{u} M] {κ : Cardinal.{u}} [Fact κ.IsRegular]
  {I J : MorphismProperty M}

private theorem accessible_tests [IsCardinalAccessibleCategory (Arrow M) κ]
    (R : Arrow M ⥤ Arrow M) [R.IsCardinalAccessible κ]
    (hc : ∀ a, IsCofibrant (R.obj a).left)
    (hI : I.rlp = trivialFibrations M)
    (hb : ∀ a : I.toSet, IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ) :
    ∃ (ι : Type u) (j : ι → Arrow M),
      (∀ i, IsCofibrant (j i).left ∧ cofibrations M (j i).hom) ∧
      ∀ f : Arrow M, (∀ i, HasLiftingProperty (j i).hom (R.obj f).hom) →
        trivialFibrations M (R.obj f).hom := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator (Arrow M) κ
  obtain ⟨ι, A, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{u} P
  let d (a : Arrow M) := factorizationData (cofibrations M) (trivialFibrations M) (R.obj a).hom
  refine ⟨ι, fun i ↦ Arrow.mk (d (A i)).i, fun i ↦ ⟨hc _, (d _).hi⟩, ?_⟩
  intro f h
  rw [← hI]
  intro X Y k hk
  let a := Arrow.mk k
  have ha : cofibrations M a.hom := by
    rw [← trivialFibrations_llp, ← hI]
    exact le_llp_rlp I _ hk
  obtain ⟨K, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape f
  obtain ⟨_, _⟩ := hb ⟨a, hk⟩
  let : (squares a).IsCardinalAccessible κ := squares_accessible a
  let S := R ⋙ squares a
  let : S.IsCardinalAccessible κ := by unfold S; infer_instance
  let := S.preservesColimitsOfShape_of_isCardinalAccessible κ K
  apply (liftToSquare_surjective_iff a (R.obj f)).1
  intro z
  obtain ⟨b, x, hx⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves S p.isColimit) z
  have ht : HasLiftingProperty (d (p.diag.obj b)).i (R.obj f).hom := by
    have he := p.prop_diag_obj b
    generalize p.diag.obj b = B at he ⊢
    obtain ⟨i⟩ := he
    exact h i
  obtain ⟨l, hl, hr⟩ := stage_lift a _ _ x (R.map (p.ι.app b)) ha ht
  exact ⟨l, (Arrow.hom_ext _ _ hl hr).trans hx⟩

private def toArrow : M ⥤ Arrow M where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ (Category.id_comp _).symm rfl

variable [IsSmall.{u} I] [IsSmall.{u} J]

private theorem accessible_Q (hI : I.rlp = trivialFibrations M)
    (hb : ∀ a : I.toSet, IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ) :
    ∃ (Q : M ⥤ M) (π : Q ⟶ 𝟭 M), Q.mapArrow.IsCardinalAccessible κ ∧
      (∀ X, IsCofibrant (Q.obj X)) ∧ ∀ X, trivialFibrations M (π.app X) := by
  obtain ⟨d, hd⟩ := exists_smallObjectFactorization I
  let : (factorizationDiagram d).IsCardinalAccessible κ := hd κ (fun a ↦ (hb a).1) (fun a ↦ (hb a).2)
  let : d.Z.IsCardinalAccessible κ := factorizationMiddle_accessible d
  let : (toArrow (M := M)).IsCardinalAccessible κ := ⟨fun K _ _ ↦ by
    let W := (Functor.const M).obj (⊥_ M)
    let := W.preservesColimitsOfShape_of_isCardinalAccessible κ K
    exact ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit
      (isColimitOfPreserves W hc) (isColimitOfPreserves (𝟭 M) hc)⟩⟩⟩⟩
  let Q := toArrow ⋙ d.Z
  let : Q.IsCardinalAccessible κ := by unfold Q; infer_instance
  let π : Q ⟶ 𝟭 M :=
    { app X := d.p.app (toArrow.obj X)
      naturality _ _ f := d.p.naturality (toArrow.map f) }
  refine ⟨Q, π, ⟨fun K _ _ ↦ ?_⟩, ?_, fun X ↦ hI.le _ (d.hp _)⟩
  · let := Q.preservesColimitsOfShape_of_isCardinalAccessible κ K
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves Q (isColimitOfPreserves (Arrow.leftFunc : Arrow M ⥤ M) hc)
    · exact isColimitOfPreserves Q (isColimitOfPreserves (Arrow.rightFunc : Arrow M ⥤ M) hc)
  · intro X
    apply (isCofibrant_iff_of_isInitial (d.i.app (toArrow.obj X)) initialIsInitial).2
    rw [cofibration_iff, ← trivialFibrations_llp, ← hI]
    exact weakSaturation_le_llp_rlp I _ (d.hi _)

/-- Even when the generating cofibrations do not have cofibrant domains,
a small family of cofibrations between cofibrant objects detects the weak
equivalences among fibrations. The target need not be fibrant. -/
theorem exists_detectingCofibrations (hI : I.rlp = trivialFibrations M)
    (hJ : J.rlp = fibrations M) :
    ∃ (ι : Type u) (j : ι → Arrow M),
      (∀ i, IsCofibrant (j i).left ∧ cofibrations M (j i).hom) ∧
      ∀ ⦃X Y : M⦄ (f : X ⟶ Y) [Fibration f],
        WeakEquivalence f ↔ ∀ i, HasLiftingProperty (j i).hom f := by
  obtain ⟨μ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} M
  let E (K : MorphismProperty M) (a : K.toSet × Bool) :=
    if a.2 then a.1.val.left else a.1.val.right
  obtain ⟨ν, _, hν⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj (E I))
  obtain ⟨ρ, _, hρ⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj (E J))
  obtain ⟨κ, _, hμκ, hνκ, hρκ⟩ := Cardinal.SharplyLT.exists_of_triple μ ν ρ
  let : IsCardinalAccessibleCategory (Arrow M) μ := inferInstance
  let : IsCardinalAccessibleCategory (Arrow M) κ := hμκ.isCardinalAccessibleCategory _
  have hb (a : I.toSet) : IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ := by
    let : IsCardinalPresentable a.val.left ν := hν _ ⟨(a, true)⟩
    let : IsCardinalPresentable a.val.right ν := hν _ ⟨(a, false)⟩
    exact ⟨isCardinalPresentable_of_le _ hνκ.le, isCardinalPresentable_of_le _ hνκ.le⟩
  obtain ⟨Q, π, _, hQ, hπ⟩ := accessible_Q hI hb
  obtain ⟨d, _⟩ := exists_accessibleModelFactorization (κ := κ) J hJ
    (fun a ↦ by
      let : IsCardinalPresentable a.val.left ρ := hρ _ ⟨(a, true)⟩
      exact isCardinalPresentable_of_le _ hρκ.le)
    (fun a ↦ by
      let : IsCardinalPresentable a.val.right ρ := hρ _ ⟨(a, false)⟩
      exact isCardinalPresentable_of_le _ hρκ.le)
  let : (rightFactor d).IsCardinalAccessible κ := rightFactor_accessible d
  let R := Q.mapArrow ⋙ rightFactor d
  let : R.IsCardinalAccessible κ := by unfold R; infer_instance
  have hc (a : Arrow M) : IsCofibrant (R.obj a).left := by
    exact @isCofibrant_of_cofibration M _ _ _ _ _ _ (d.i.app (Q.mapArrow.obj a))
      ((cofibration_iff _).2 (d.hi _).1) (hQ a.left)
  obtain ⟨ι, j, hj, ht⟩ := accessible_tests R hc hI hb
  refine ⟨ι, j, hj, ?_⟩
  intro X Y f hf
  refine ⟨fun hw i ↦ hasLiftingProperty_of_wfs _ _ (hj i).2
    ((mem_trivialFibrations_iff f).2 ⟨hf, hw⟩), ?_⟩
  intro h
  let a := Q.mapArrow.obj (Arrow.mk f)
  let s : CommSq (π.app X) (d.i.app a) f (d.p.app a ≫ π.app Y) :=
    ⟨by rw [← Category.assoc, d.fac_app]; exact (π.naturality f).symm⟩
  have := hasLiftingProperty_of_wfs _ _ (d.hi a) (mem_fibrations f)
  have hs : weakEquivalences M s.lift := (weakEquivalences M).of_precomp _ _ (d.hi a).2
    (by rw [s.fac_left]; exact (hπ X).2)
  have hp : trivialFibrations M (d.p.app a) := ht (Arrow.mk f) fun i ↦
    transfer_square _ (hj i).2 f _ (d.hp a) s.lift _ hs (hπ Y) s.fac_right (h i)
  rw [weakEquivalence_iff]
  exact (weakEquivalences M).of_precomp _ _ hs
    (by rw [s.fac_right]; exact (weakEquivalences M).comp_mem _ _ hp.2 (hπ Y).2)

end

end HigherToposTheory.WeakExponentialLimit.Dugger
