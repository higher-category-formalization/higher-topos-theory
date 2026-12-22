module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Presheaf realization for the Dugger step in HTT A.3.6.15

On printed p. 903 the proof invokes a presentation by a combinatorial
simplicial model category. For a family of cosimplicial objects in the
original model category, we identify the projective Quillen condition
and give a colimit test for homotopical surjectivity. Constructing a
family passing these tests is separate from localizing the presentation.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

variable {C : Type u} [SmallCategory C] {M : Type v} [Category.{u} M]
  (F : C × SimplexCategory ⥤ M)

@[expose] def flatten (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ SSet.{u}) ≌ (C × SimplexCategory)ᵒᵖ ⥤ Type u :=
  Functor.currying.trans (prodOpEquiv C SimplexCategory).symm.congrLeft

@[expose] def singular : M ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{u} F ⋙ (flatten C).inverse

variable [HasColimits.{u} M]

@[expose] def realization : (Cᵒᵖ ⥤ SSet.{u}) ⥤ M :=
  (flatten C).functor ⋙ uliftYoneda.{u}.leftKanExtension F

@[expose] def adjunction : realization F ⊣ singular F :=
  (flatten C).toAdjunction.comp
    (Presheaf.restrictedULiftYonedaAdjunction.{u} (uliftYoneda.leftKanExtensionUnit F))

@[expose] def fiberRealization (c : C) : SSet.{u} ⥤ M :=
  letI := hasColimitsOfSizeShrink.{0,u,u,u} M
  uliftYoneda.{u}.leftKanExtension (Prod.sectR c SimplexCategory ⋙ F)

@[expose] def fiberAdjunction (c : C) : fiberRealization F c ⊣
    singular F ⋙ (evaluation Cᵒᵖ SSet.{u}).obj (op c) :=
  letI := hasColimitsOfSizeShrink.{0,u,u,u} M
  let a := Presheaf.restrictedULiftYonedaAdjunction.{u}
    (uliftYoneda.{u}.leftKanExtensionUnit (Prod.sectR c SimplexCategory ⋙ F))
  a

/-- Index the copies of the frames by the simplices of the presheaf,
including both the presheaf and simplex operators. -/
@[expose] def pieces (P : Cᵒᵖ ⥤ SSet.{u}) :=
  CostructuredArrow.proj uliftYoneda.{u} ((flatten C).functor.obj P) ⋙ F

@[expose] def realizationCocone (P : Cᵒᵖ ⥤ SSet.{u}) : Cocone (pieces F P) :=
  (Functor.LeftExtension.mk _ (uliftYoneda.{u}.leftKanExtensionUnit F)).coconeAt
    ((flatten C).functor.obj P)

def realizationIsColimit (P : Cᵒᵖ ⥤ SSet.{u}) : IsColimit (realizationCocone F P) :=
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
    (uliftYoneda.{u}.leftKanExtensionUnit F) ((flatten C).functor.obj P)

@[expose] def simplex {P : Cᵒᵖ ⥤ SSet.{u}} {c : C} {n : SimplexCategory}
    (x : (P.obj (op c)).obj (op n)) :
    CostructuredArrow uliftYoneda.{u} ((flatten C).functor.obj P) :=
  CostructuredArrow.mk (Y := (c, n)) (uliftYonedaEquiv.symm x)

theorem homEquiv_apply {P : Cᵒᵖ ⥤ SSet.{u}} {Y : M} (t : (realization F).obj P ⟶ Y)
    {c : C} {n : SimplexCategory} (x : (P.obj (op c)).obj (op n)) :
    ((((adjunction F).homEquiv P Y t).app (op c)).app (op n) x).down =
      (realizationCocone F P).ι.app (simplex (P := P) x) ≫ t := by
  let Q := (flatten C).functor.obj P
  let α := uliftYoneda.{u}.leftKanExtensionUnit F
  have h := congrArg ULift.down (Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u}
    α (P := Q) (Z := op (c, n)) t x)
  unfold adjunction
  erw [Adjunction.comp_homEquiv]
  erw [Equiv.trans_apply]
  erw [Adjunction.homEquiv_unit (flatten C).toAdjunction]
  simp only [NatTrans.comp_app]
  have e : (((flatten C).toAdjunction.unit.app P).app (op c)).app (op n) x = x := by
    simp [flatten, CategoryTheory.Equivalence.trans, CategoryTheory.Equivalence.congrLeft]
    rfl
  erw [types_comp_apply, e]
  exact h.trans (Category.assoc _ _ _).symm

/-- The representable frame at `(c, n)` has `(d, k)`-simplices given by
pairs of arrows `d ⟶ c` and `k ⟶ n` (up to universe lift). -/
@[expose] def representableFrame (C : Type u) [SmallCategory C] :
    C × SimplexCategory ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  uliftYoneda.{u} ⋙ (flatten C).inverse

/-- Any cocontinuous functor out of simplicial presheaves is recovered
from its values on the representable frames. -/
def realizationIso (L : (Cᵒᵖ ⥤ SSet.{u}) ⥤ M) [PreservesColimitsOfSize.{u,u} L] :
    realization (representableFrame C ⋙ L) ≅ L :=
  Functor.isoWhiskerLeft (flatten C).functor
    (Functor.leftKanExtensionUnique _ (uliftYoneda.{u}.leftKanExtensionUnit
      (uliftYoneda.{u} ⋙ (flatten C).inverse ⋙ L)) ((flatten C).inverse ⋙ L)
        (𝟙 (uliftYoneda.{u} ⋙ (flatten C).inverse ⋙ L))) ≪≫
    (flatten C).funInvIdAssoc L

section Projective

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

theorem boundary_rlp : modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← cofibrations_rlp, ← rlp_monomorphisms]
  rfl

theorem projectiveBoundary_rlp (C : Type u) [SmallCategory C] :
    (projectiveGenerators Cᵒᵖ modelCategoryQuillen.I.{u}).rlp =
      trivialFibrations (Cᵒᵖ ⥤ SSet.{u}) := by
  rw [projectiveGenerators_rlp, boundary_rlp]
  unfold trivialFibrations
  rw [projectiveKanQuillenModelCategory_fibrations,
    projectiveKanQuillenModelCategory_weakEquivalences]
  ext X Y p
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

variable [ModelCategory M]

/-- It suffices to test the individual frames on boundaries and horns. -/
theorem isQuillenAdjunction
    (hi : ∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
      cofibrations M ((fiberRealization F c).map i))
    (hj : ∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.J i →
      trivialCofibrations M ((fiberRealization F c).map i)) :
    IsQuillenAdjunction (adjunction F) := by
  constructor
  · intro X Y i h
    rw [← trivialFibrations_llp] at h ⊢
    intro A B p hp
    apply ((adjunction F).hasLiftingProperty_iff i p).2
    apply h
    rw [← projectiveBoundary_rlp, projectiveGenerators_rlp]
    intro c K H j h'
    exact ((fiberAdjunction F c.unop).hasLiftingProperty_iff j p).1
      (hasLiftingProperty_of_wfs _ _ (hi _ j h') hp)
  · intro X Y i h
    rw [← fibrations_llp] at h ⊢
    intro A B p hp
    apply ((adjunction F).hasLiftingProperty_iff i p).2
    apply h
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    intro c K H j h'
    exact ((fiberAdjunction F c.unop).hasLiftingProperty_iff j p).1
      (hasLiftingProperty_of_wfs _ _ (hj _ j h') hp)

/-- Conversely both tests are necessary: the right adjoint takes
(trivial) fibrations to objectwise (trivial) fibrations. -/
theorem isQuillenAdjunction_iff :
    IsQuillenAdjunction (adjunction F) ↔
      (∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
        cofibrations M ((fiberRealization F c).map i)) ∧
      (∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.J i →
        trivialCofibrations M ((fiberRealization F c).map i)) := by
  refine ⟨fun q ↦ ⟨?_, ?_⟩, fun h ↦ isQuillenAdjunction F h.1 h.2⟩
  · intro c K H i hi
    rw [← trivialFibrations_llp]
    intro X Y p hp
    apply ((fiberAdjunction F c).hasLiftingProperty_iff i p).2
    have h : trivialFibrations _ ((singular F).map p) := by
      rw [← cofibrations_rlp]
      intro A B j hj
      exact ((adjunction F).hasLiftingProperty_iff j p).1
        (hasLiftingProperty_of_wfs _ _ (q.map_cofibration j hj) hp)
    rw [← projectiveBoundary_rlp, projectiveGenerators_rlp] at h
    exact h (op c) i hi
  · intro c K H i hi
    rw [← fibrations_llp]
    intro X Y p hp
    apply ((fiberAdjunction F c).hasLiftingProperty_iff i p).2
    have h : fibrations _ ((singular F).map p) := by
      rw [← trivialCofibrations_rlp]
      intro A B j hj
      exact ((adjunction F).hasLiftingProperty_iff j p).1
        (hasLiftingProperty_of_wfs _ _ (q.map_trivialCofibration j hj) hp)
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at h
    exact h (op c) i hi

/-- A test on *any* projectively cofibrant resolution. Only the restrictions of
its colimit comparison to individual summands need to be identified. No
naturality of the chosen simplicial maps in `c` is required. -/
@[expose] def HomotopyDense : Prop :=
  ∀ (Y : M) [IsFibrant Y], ∃ (P : Cᵒᵖ ⥤ SSet.{u}), IsCofibrant P ∧
    ∃ (s : Cocone (pieces F P)), Nonempty (IsColimit s) ∧
      ∃ t : s.pt ⟶ Y, WeakEquivalence t ∧
        ∀ c : C, ∃ f : P.obj (op c) ⟶ ((singular F).obj Y).obj (op c),
          simplicialGeometricWeakEquivalences f ∧
          ∀ (n : SimplexCategory) (x : (P.obj (op c)).obj (op n)),
            (f.app (op n) x).down = s.ι.app (simplex (P := P) x) ≫ t

theorem projectiveLocallyPresentable (C : Type u) [SmallCategory C] :
    IsLocallyPresentable.{u} (Cᵒᵖ ⥤ SSet.{u}) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  exact projectiveDiagram_isLocallyPresentable _ _

theorem smallBoundary : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _

/-- The derived counit at `X` is represented by the transpose of the
chosen projective cofibrant resolution `p` of the singular presheaf. -/
@[expose] def derivedCounit {X : M} {P : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ (singular F).obj X) :
    (realization F).obj P ⟶ X :=
  ((adjunction F).homEquiv P X).symm p

/-- Density applies to each projective resolution separately, even if it
is not chosen as part of a functorial replacement. -/
theorem derivedCounit_of_homotopyDense (q : IsQuillenAdjunction (adjunction F))
    (hd : HomotopyDense F) {Y : M} [IsFibrant Y] {Q : Cᵒᵖ ⥤ SSet.{u}} [IsCofibrant Q]
    (p : Q ⟶ (singular F).obj Y) (hp : trivialFibrations _ p) :
    WeakEquivalence (derivedCounit F p) := by
  obtain ⟨P, hP, s, ⟨hs⟩, t, ht, h⟩ := hd Y
  let e := (realizationIsColimit F P).coconePointUniqueUpToIso hs
  let a : (realization F).obj P ⟶ Y := e.hom ≫ t
  let b := (adjunction F).homEquiv P Y a
  have hb : WeakEquivalence b := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro c
    obtain ⟨f, hf, he⟩ := h c.unop
    suffices b.app c = f by rwa [this]
    ext n x
    apply ULift.down_injective
    refine (homEquiv_apply F a (c := c.unop) (n := n.unop) x).trans
      (Eq.trans ?_ (he n.unop x).symm)
    exact IsColimit.comp_coconePointUniqueUpToIso_hom_assoc _ hs _ t
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).1 hp
  let sq : CommSq (initial.to _) (initial.to P) p b := ⟨initial.hom_ext _ _⟩
  let := weakEquivalence_of_postcomp_of_fac sq.fac_right
  let := q.map_weakEquivalence_of_cofibrant sq.lift
  have hcomp := (adjunction F).homEquiv_naturality_left_symm sq.lift p
  rw [sq.fac_right] at hcomp
  unfold b at hcomp
  rw [Equiv.symm_apply_apply] at hcomp
  have ha : WeakEquivalence a := (weakEquivalence_precomp_iff e.hom t).2 ht
  exact weakEquivalence_of_precomp_of_fac hcomp.symm

/-- One may test density on any fixed choice of projective resolutions.
The choices need not be natural in `Y`. -/
theorem homotopyDense_iff_derivedCounit (q : IsQuillenAdjunction (adjunction F))
    (Q : M → Cᵒᵖ ⥤ SSet.{u}) (π : ∀ Y, Q Y ⟶ (singular F).obj Y)
    (hQ : ∀ Y, IsCofibrant (Q Y)) (hπ : ∀ Y, trivialFibrations _ (π Y)) :
    HomotopyDense F ↔ ∀ (Y : M) [IsFibrant Y], WeakEquivalence (derivedCounit F (π Y)) := by
  constructor
  · intro hd Y _
    let := hQ Y
    exact derivedCounit_of_homotopyDense F q hd (π Y) (hπ Y)
  · intro hs Y _
    let P := Q Y
    let p := π Y
    let t := ((adjunction F).homEquiv P Y).symm p
    refine ⟨P, hQ Y, realizationCocone F P,
      ⟨realizationIsColimit F P⟩, t, hs Y, fun c ↦ ⟨p.app (op c), ?_, ?_⟩⟩
    · have hw := (hπ Y).2
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw (op c)
    · intro n x
      have h := homEquiv_apply F t x
      unfold t at h
      rw [Equiv.apply_symm_apply] at h
      exact h

end Projective

end

end HigherToposTheory.WeakExponentialLimit.Dugger
