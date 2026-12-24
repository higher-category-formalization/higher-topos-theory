module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.ModelCategoryAxioms
public import HigherToposTheory.Chapter1.ReedyMatchingOpposite
public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import HigherToposTheory.Chapter1.ReedySieveColimitComparison
public import HigherToposTheory.Chapter1.ReedyStageExtension
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

import Mathlib.Order.Zorn

/-!
# The Reedy model structure on functor categories

[HTT Proposition A.2.9.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=859),
April 9, 2017, printed pp. 841–844, with the correction from
[Hub #2852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2852).

Under the printed Definition A.2.9.1, a Reedy category may admit nonidentity
distinguished endomorphisms, which obstructs the Reedy model structure as proved in
`Examples/ReedyModelCounterexample.lean`. Assuming that all distinguished left and
right endomorphisms are identities (`ReedyCategory.HasTrivialEndomorphisms`), the
Reedy cofibrations `(C)`, Reedy fibrations `(F)`, and objectwise weak equivalences `(W)`
define a model structure on `J ⥤ A` for any model category `A` admitting `J`-sized limits
and colimits, without requiring `A` to be combinatorial. The trivial cofibrations and
trivial fibrations are characterized by `(WC)` and `(WF)`.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra

universe u v w z w₁ w₂

namespace HigherToposTheory.ReedyCategory

variable {J : Type u} [Category.{v} J]

/-- The Hub #2852 endomorphism condition on a Reedy category: every distinguished
left or right endomorphism is an identity arrow. -/
structure HasTrivialEndomorphisms (R : ReedyCategory J) : Prop where
  left_eq_id {x : J} (f : x ⟶ x) : R.left f → f = 𝟙 x
  right_eq_id {x : J} (f : x ⟶ x) : R.right f → f = 𝟙 x

/-- The trivial-endomorphism condition is preserved by passing to the opposite Reedy category. -/
theorem HasTrivialEndomorphisms.op {R : ReedyCategory J} (h : R.HasTrivialEndomorphisms) :
    R.op.HasTrivialEndomorphisms where
  left_eq_id {_} f hf := Quiver.Hom.unop_inj (h.right_eq_id f.unop hf)
  right_eq_id {_} f hf := Quiver.Hom.unop_inj (h.left_eq_id f.unop hf)

/-- Every degree-based Mathlib Reedy structure satisfies the Hub #2852 endomorphism
condition: a distinguished endomorphism preserves the degree, hence is an identity. -/
theorem hasTrivialEndomorphisms_toBookReedyCategory {C : Type*} [Category* C]
    {L R : MorphismProperty C} [L.IsMultiplicative] [R.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : HomotopicalAlgebra.ReedyStructure L R α) :
    r.toBookReedyCategory.HasTrivialEndomorphisms where
  left_eq_id f hf := by
    obtain ⟨_⟩ := r.identities_of_prop₁_of_eq hf rfl
    rfl
  right_eq_id f hf := by
    obtain ⟨_⟩ := r.identities_of_prop₂_of_eq hf rfl
    rfl

/-- The simplex category with surjections and injections satisfies the Hub #2852
endomorphism condition. -/
theorem simplexReedyCategory_hasTrivialEndomorphisms :
    simplexReedyCategory.HasTrivialEndomorphisms :=
  hasTrivialEndomorphisms_toBookReedyCategory SimplexCategory.reedyStructure

section RelativeMatching

variable {A : Type w} [Category.{z} A] (R : ReedyCategory J)

/-- The map on matching objects induced by a natural transformation of diagrams. -/
noncomputable def matchingObjectMap {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    [HasLimit (R.matchingDiagram F j)] [HasLimit (R.matchingDiagram G j)] :
    R.matchingObject F j ⟶ R.matchingObject G j :=
  limMap (Functor.whiskerLeft (R.matchingIndexToBase j) f)

@[reassoc (attr := simp)]
theorem matchingObjectMap_π {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    [HasLimit (R.matchingDiagram F j)] [HasLimit (R.matchingDiagram G j)]
    (a : R.MatchingIndex j) :
    R.matchingObjectMap f j ≫ limit.π (R.matchingDiagram G j) a =
      limit.π (R.matchingDiagram F j) a ≫ f.app a.obj.right :=
  limMap_π _ _

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical matching map with respect to a natural transformation. -/
theorem matchingSquare {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    [HasLimit (R.matchingDiagram F j)] [HasLimit (R.matchingDiagram G j)] :
    f.app j ≫ R.matchingMap G j = R.matchingMap F j ≫ R.matchingObjectMap f j := by
  apply limit.hom_ext
  intro a
  rw [Category.assoc, matchingMap_π, Category.assoc, matchingObjectMap_π,
    ← Category.assoc, matchingMap_π]
  exact (f.naturality a.obj.hom).symm

/-- The original relative matching map `F(j) ⟶ G(j) ×_{M_j(G)} M_j(F)` of HTT A.2.9.19. -/
noncomputable def relativeMatchingMap {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    [HasLimit (R.matchingDiagram F j)] [HasLimit (R.matchingDiagram G j)]
    [HasPullback (R.matchingMap G j) (R.matchingObjectMap f j)] :
    F.obj j ⟶ pullback (R.matchingMap G j) (R.matchingObjectMap f j) :=
  pullback.lift (f.app j) (R.matchingMap F j) (R.matchingSquare f j)

@[reassoc (attr := simp)]
theorem relativeMatchingMap_fst {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    [HasLimit (R.matchingDiagram F j)] [HasLimit (R.matchingDiagram G j)]
    [HasPullback (R.matchingMap G j) (R.matchingObjectMap f j)] :
    R.relativeMatchingMap f j ≫ pullback.fst _ _ = f.app j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeMatchingMap_snd {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    [HasLimit (R.matchingDiagram F j)] [HasLimit (R.matchingDiagram G j)]
    [HasPullback (R.matchingMap G j) (R.matchingObjectMap f j)] :
    R.relativeMatchingMap f j ≫ pullback.snd _ _ = R.matchingMap F j :=
  pullback.lift_snd _ _ _

section OppositeComparison

variable [HasLimitsOfSize.{v, max u v} A] [HasPullbacks A]

omit [HasPullbacks A] in
set_option backward.isDefEq.respectTransparency false in
private theorem matchingObjectMap_comp_iso {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    (R.matchingIsoOppositeLatching F j).inv ≫ R.matchingObjectMap f j ≫
        (R.matchingIsoOppositeLatching G j).hom =
      (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (Opposite.op j))).unop := by
  apply (cancel_mono (R.matchingIsoOppositeLatching G j).inv).1
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [Category.assoc, Category.assoc, matchingObjectMap_π, ← Category.assoc,
    matchingIsoOppositeLatching_inv_π, matchingIsoOppositeLatching_inv_π,
    ← unop_comp, rightSieveColimitMap_ι]
  rfl

omit [HasPullbacks A] in
theorem matchingObjectMap_op_iso {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    (R.matchingIsoOppositeLatching G j).hom.op ≫ (R.matchingObjectMap f j).op =
      rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (Opposite.op j)) ≫
        (R.matchingIsoOppositeLatching F j).hom.op := by
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, Quiver.Hom.unop_op]
  have h := matchingObjectMap_comp_iso R f j
  calc
    R.matchingObjectMap f j ≫ (R.matchingIsoOppositeLatching G j).hom
        = (R.matchingIsoOppositeLatching F j).hom ≫
            ((R.matchingIsoOppositeLatching F j).inv ≫ R.matchingObjectMap f j ≫
              (R.matchingIsoOppositeLatching G j).hom) := by
          simp only [Iso.hom_inv_id_assoc]
    _ = (R.matchingIsoOppositeLatching F j).hom ≫
          (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (Opposite.op j))).unop := by
          rw [h]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback in the relative matching map corresponds oppositely to the pushout in
the relative latching map of the opposite natural transformation. -/
noncomputable def relativeMatchingPullbackOpIso {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    Opposite.op (pullback (R.matchingMap G j) (R.matchingObjectMap f j)) ≅
      pushout (latchingMap G.op R.op (Opposite.op j))
        (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (Opposite.op j))) := by
  let hp : IsPushout (R.matchingMap G j).op (R.matchingObjectMap f j).op
      (pullback.fst (R.matchingMap G j) (R.matchingObjectMap f j)).op
      (pullback.snd (R.matchingMap G j) (R.matchingObjectMap f j)).op :=
    (IsPullback.of_hasPullback (R.matchingMap G j) (R.matchingObjectMap f j)).op.flip
  let eG : colimit (R.oppositeLatchingDiagram G j) ≅ Opposite.op (R.matchingObject G j) :=
    (R.matchingIsoOppositeLatching G j).op
  let eF : colimit (R.oppositeLatchingDiagram F j) ≅ Opposite.op (R.matchingObject F j) :=
    (R.matchingIsoOppositeLatching F j).op
  refine hp.isoPushout ≪≫
    asIso (pushout.map (R.matchingMap G j).op (R.matchingObjectMap f j).op
      (latchingMap G.op R.op (Opposite.op j))
      (rightSieveColimitMap (NatTrans.op f) (R.op.latchingObjects (Opposite.op j)))
      (𝟙 (Opposite.op (G.obj j))) eF.inv eG.inv ?_ ?_)
  · rw [Category.comp_id]
    apply Quiver.Hom.unop_inj
    have h := R.matchingMap_comp_matchingIsoOppositeLatching G j
    change R.matchingMap G j =
      (latchingMap G.op R.op (Opposite.op j)).unop ≫ (R.matchingIsoOppositeLatching G j).inv
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply (cancel_epi eG.hom).1
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_mono eF.hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact matchingObjectMap_op_iso R f j

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of the relative matching map is isomorphic in `Arrow Aᵒᵖ` to the
relative latching map of the opposite transformation in `Jᵒᵖ ⥤ Aᵒᵖ`. -/
noncomputable def relativeMatchingMapOpIso {F G : J ⥤ A} (f : F ⟶ G) (j : J) :
    Arrow.mk (R.relativeMatchingMap f j).op ≅
      Arrow.mk (relativeLatchingMap (NatTrans.op f) R.op (Opposite.op j)) := by
  refine Arrow.isoMk (R.relativeMatchingPullbackOpIso f j) (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id]
  let hp : IsPushout (R.matchingMap G j).op (R.matchingObjectMap f j).op
      (pullback.fst (R.matchingMap G j) (R.matchingObjectMap f j)).op
      (pullback.snd (R.matchingMap G j) (R.matchingObjectMap f j)).op :=
    (IsPullback.of_hasPullback (R.matchingMap G j) (R.matchingObjectMap f j)).op.flip
  apply hp.hom_ext
  · have h1 : (pullback.fst (R.matchingMap G j) (R.matchingObjectMap f j)).op ≫
        (R.relativeMatchingPullbackOpIso f j).hom = pushout.inl _ _ := by
      simp only [relativeMatchingPullbackOpIso, Iso.trans_hom, IsPushout.inl_isoPushout_hom_assoc,
        asIso_hom, pushout.inl_desc, Category.id_comp]
    change (pullback.fst _ _).op ≫ (R.relativeMatchingPullbackOpIso f j).hom ≫
        relativeLatchingMap (NatTrans.op f) R.op (Opposite.op j) =
      (pullback.fst _ _).op ≫ (R.relativeMatchingMap f j).op
    rw [← Category.assoc, h1, relativeLatchingMap, pushout.inl_desc, ← op_comp,
      relativeMatchingMap_fst]
    rfl
  · have h2 : (pullback.snd (R.matchingMap G j) (R.matchingObjectMap f j)).op ≫
        (R.relativeMatchingPullbackOpIso f j).hom =
        (R.matchingIsoOppositeLatching F j).op.inv ≫ pushout.inr _ _ := by
      simp only [relativeMatchingPullbackOpIso, Iso.trans_hom, IsPushout.inr_isoPushout_hom_assoc,
        asIso_hom, pushout.inr_desc]
    change (pullback.snd _ _).op ≫ (R.relativeMatchingPullbackOpIso f j).hom ≫
        relativeLatchingMap (NatTrans.op f) R.op (Opposite.op j) =
      (pullback.snd _ _).op ≫ (R.relativeMatchingMap f j).op
    rw [← Category.assoc, h2, Category.assoc, relativeLatchingMap, pushout.inr_desc, ← op_comp,
      relativeMatchingMap_snd]
    apply Quiver.Hom.unop_inj
    have h := R.matchingMap_comp_matchingIsoOppositeLatching F j
    change (latchingMap F.op R.op (Opposite.op j)).unop ≫ (R.matchingIsoOppositeLatching F j).inv =
      R.matchingMap F j
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end OppositeComparison

end RelativeMatching

section ReedyClasses

variable (R : ReedyCategory J) (A : Type w) [Category.{z} A] [ModelCategory A]

/-- Condition (C) of HTT A.2.9.19: every relative latching map is a cofibration in `A`. -/
def reedyCofibrations [HasColimitsOfSize.{v, max u v} A] : MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j : J, cofibrations A (relativeLatchingMap f R j)

/-- Condition (WC) of HTT A.2.9.19: every relative latching map is a trivial cofibration in `A`. -/
def reedyTrivialCofibrations [HasColimitsOfSize.{v, max u v} A] : MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j : J, trivialCofibrations A (relativeLatchingMap f R j)

/-- Condition (F) of HTT A.2.9.19: every relative matching map is a fibration in `A`. -/
def reedyFibrations [HasLimitsOfSize.{v, max u v} A] : MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j : J, fibrations A (R.relativeMatchingMap f j)

/-- Condition (WF) of HTT A.2.9.19: every relative matching map is a trivial fibration in `A`. -/
def reedyTrivialFibrations [HasLimitsOfSize.{v, max u v} A] : MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j : J, trivialFibrations A (R.relativeMatchingMap f j)

variable {R A}

theorem reedyFibrations_iff_op [HasLimitsOfSize.{v, max u v} A] {F G : J ⥤ A} (f : F ⟶ G) :
    reedyFibrations R A f ↔ reedyCofibrations R.op Aᵒᵖ (NatTrans.op f) := by
  constructor
  · intro hf j
    have h := hf j.unop
    have hop : cofibrations Aᵒᵖ (R.relativeMatchingMap f j.unop).op := by
      rw [cofibrations_op]
      exact h
    exact ((cofibrations Aᵒᵖ).arrow_mk_iso_iff (R.relativeMatchingMapOpIso f j.unop)).1 hop
  · intro hc j
    have h := hc (Opposite.op j)
    have hop : cofibrations Aᵒᵖ (R.relativeMatchingMap f j).op :=
      ((cofibrations Aᵒᵖ).arrow_mk_iso_iff (R.relativeMatchingMapOpIso f j)).2 h
    rwa [cofibrations_op] at hop

theorem reedyTrivialFibrations_iff_op [HasLimitsOfSize.{v, max u v} A] {F G : J ⥤ A} (f : F ⟶ G) :
    reedyTrivialFibrations R A f ↔ reedyTrivialCofibrations R.op Aᵒᵖ (NatTrans.op f) := by
  constructor
  · intro hf j
    have h := hf j.unop
    have hop : trivialCofibrations Aᵒᵖ (R.relativeMatchingMap f j.unop).op := by
      rw [trivialCofibrations_op]
      exact h
    exact ((trivialCofibrations Aᵒᵖ).arrow_mk_iso_iff
      (R.relativeMatchingMapOpIso f j.unop)).1 hop
  · intro hc j
    have h := hc (Opposite.op j)
    have hop : trivialCofibrations Aᵒᵖ (R.relativeMatchingMap f j).op :=
      ((trivialCofibrations Aᵒᵖ).arrow_mk_iso_iff (R.relativeMatchingMapOpIso f j)).2 h
    rwa [trivialCofibrations_op] at hop

theorem diagramWeakEquivalences_iff_op {F G : J ⥤ A} (f : F ⟶ G) :
    diagramWeakEquivalences J A f ↔ diagramWeakEquivalences Jᵒᵖ Aᵒᵖ (NatTrans.op f) := by
  constructor
  · intro hw j
    rw [weakEquivalences_op]
    exact hw j.unop
  · intro hw j
    have h := hw (Opposite.op j)
    rwa [weakEquivalences_op] at h

end ReedyClasses

section TrivialCharacterization

variable {A : Type w} [Category.{z} A] [ModelCategory A]
variable {R : ReedyCategory J}

private theorem isRightSieve_latchingObjects (j : J) :
    IsRightSieve (R.latchingObjects j) := by
  intro a b g hb ha
  have h1 : reedyStep R.left R.right j b.left.obj := by
    refine reedyStep_iff.2 ⟨fun e ↦ hb e.symm, Or.inl ⟨eqToHom ha.symm ≫ g.left.hom, ?_⟩⟩
    have hr : ∀ {x y : J} (e : x = y) (u : y ⟶ b.left.obj), R.right u → R.right (eqToHom e ≫ u) := by
      intro x y e u hu
      subst e
      simpa only [eqToHom_refl, Category.id_comp] using hu
    exact hr ha.symm g.left.hom g.left.property
  have h2 : reedyStep R.left R.right b.left.obj j :=
    reedyStep_iff.2 ⟨hb, Or.inl ⟨b.hom.hom, b.hom.property⟩⟩
  have hloop : ¬ WellFounded (reedyStep R.left R.right) := by
    rw [wellFounded_reedyStep_iff, not_isEmpty_iff]
    refine ⟨⟨fun n ↦ if n % 2 = 0 then j else b.left.obj, fun n ↦ ?_⟩⟩
    by_cases hn : n % 2 = 0
    · have hsucc : (n + 1) % 2 ≠ 0 := by omega
      simp only [hn, hsucc, ↓reduceIte]
      exact h2
    · have hsucc : (n + 1) % 2 = 0 := by omega
      simp only [hn, hsucc, ↓reduceIte]
      exact h1
  exact hloop R.wellFounded_step

private theorem isRightSieve_bot (j : J) :
    IsRightSieve (⊥ : ObjectProperty (R.RightSlice j)) :=
  fun _ _ _ hb ↦ False.elim hb

variable [HasColimitsOfSize.{v, max u v} A]

private noncomputable def rightSieveComparisonBotIso {F G : J ⥤ A} (f : F ⟶ G)
    (I : ObjectProperty (R.RightSlice j)) :
    Arrow.mk (rightSieveComparison f (I' := ⊥) (I := I) (fun _ h ↦ False.elim h)) ≅
      Arrow.mk (rightSieveColimitMap f I) := by
  have hEmpty : IsEmpty (⊥ : ObjectProperty (R.RightSlice j)).FullSubcategory :=
    ⟨fun a ↦ a.property⟩
  have initF : IsInitial (colimit (rightSieveDiagram F (⊥ : ObjectProperty (R.RightSlice j)))) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  have initG : IsInitial (colimit (rightSieveDiagram G (⊥ : ObjectProperty (R.RightSlice j)))) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  let eIso := initF.uniqueUpToIso initG
  have he : rightSieveColimitMap f (⊥ : ObjectProperty (R.RightSlice j)) = eIso.hom :=
    initF.hom_ext _ _
  have : IsIso (rightSieveColimitMap f (⊥ : ObjectProperty (R.RightSlice j))) :=
    he ▸ eIso.isIso_hom
  let hbot : ∀ a, (⊥ : ObjectProperty (R.RightSlice j)) a → I a := fun _ h ↦ False.elim h
  let inl := pushout.inl (rightSieveInclusionMap F hbot)
    (rightSieveColimitMap f (⊥ : ObjectProperty (R.RightSlice j)))
  have : IsIso inl := inferInstance
  refine Arrow.isoMk (asIso inl).symm (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  apply (cancel_epi inl).1
  rw [asIso_inv, IsIso.hom_inv_id_assoc]
  exact (pushout.inl_desc (rightSieveColimitMap f I) (rightSieveInclusionMap G hbot)
    (rightSieveSquare f hbot)).symm

/-- Under the Hub #2852 condition on right endomorphisms, if every relative latching map at
strict predecessors of `j` is a trivial cofibration, then the latching map `L_j(F) ⟶ L_j(G)`
is a trivial cofibration. -/
theorem trivialCofibration_latchingColimitMap
    (hRight : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    {F G : J ⥤ A} (f : F ⟶ G) (j : J)
    (hpred : ∀ x : J, reedyStep R.left R.right x j →
      trivialCofibrations A (relativeLatchingMap f R x)) :
    trivialCofibrations A (rightSieveColimitMap f (R.latchingObjects j)) := by
  have hcomp := trivialCofibration_rightSieveComparison
    (isRightSieve_bot j) (isRightSieve_latchingObjects j)
    (fun _ h ↦ False.elim h) hRight f (fun a ha ↦ hpred a.left.obj
      (reedyStep_iff.2 ⟨ha, Or.inl ⟨a.hom.hom, a.hom.property⟩⟩))
  exact ((trivialCofibrations A).arrow_mk_iso_iff
    (rightSieveComparisonBotIso f (R.latchingObjects j))).1 hcomp

/-- Condition (WC) of HTT A.2.9.19 is equivalent to `(C) ∧ (W)`. -/
theorem reedyTrivialCofibrations_iff
    (hRight : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    {F G : J ⥤ A} (f : F ⟶ G) :
    reedyTrivialCofibrations R A f ↔
      reedyCofibrations R A f ∧ diagramWeakEquivalences J A f := by
  constructor
  · intro hwc
    refine ⟨fun j ↦ (hwc j).1, fun j ↦ ?_⟩
    have hL : trivialCofibrations A (rightSieveColimitMap f (R.latchingObjects j)) :=
      trivialCofibration_latchingColimitMap hRight f j (fun x _ ↦ hwc x)
    have hinl : trivialCofibrations A
        (pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))) :=
      (trivialCofibrations A).of_isPushout
        (IsPushout.of_hasPushout (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))) hL
    have hfac : pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)) ≫
        relativeLatchingMap f R j = f.app j := pushout.inl_desc _ _ _
    rw [← hfac]
    exact (weakEquivalences A).comp_mem _ _ hinl.2 (hwc j).2
  · rintro ⟨hc, hw⟩ j
    refine R.wellFounded_step.induction
      (C := fun j ↦ trivialCofibrations A (relativeLatchingMap f R j)) j fun j ih ↦ ?_
    have hL : trivialCofibrations A (rightSieveColimitMap f (R.latchingObjects j)) :=
      trivialCofibration_latchingColimitMap hRight f j ih
    have hinl : trivialCofibrations A
        (pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))) :=
      (trivialCofibrations A).of_isPushout
        (IsPushout.of_hasPushout (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))) hL
    have hfac : pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)) ≫
        relativeLatchingMap f R j = f.app j := pushout.inl_desc _ _ _
    refine ⟨hc j, (weakEquivalences A).of_precomp
      (pushout.inl (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)))
      (relativeLatchingMap f R j) hinl.2 ?_⟩
    rw [hfac]
    exact hw j

omit [HasColimitsOfSize.{v, max u v} A] in
/-- Condition (WF) of HTT A.2.9.19 is equivalent to `(F) ∧ (W)`. -/
theorem reedyTrivialFibrations_iff [HasLimitsOfSize.{v, max u v} A]
    (hLeft : ∀ (x : J) (e : x ⟶ x), R.left e → e = 𝟙 x)
    {F G : J ⥤ A} (f : F ⟶ G) :
    reedyTrivialFibrations R A f ↔
      reedyFibrations R A f ∧ diagramWeakEquivalences J A f := by
  rw [reedyTrivialFibrations_iff_op, reedyFibrations_iff_op, diagramWeakEquivalences_iff_op]
  exact reedyTrivialCofibrations_iff (R := R.op)
    (fun x e he ↦ Quiver.Hom.unop_inj (hLeft x.unop e.unop he)) (NatTrans.op f)

end TrivialCharacterization

section LiftingAxioms

variable {A : Type w} [Category.{z} A]
variable {R : ReedyCategory J}

section PartialDiagramLift

variable {F G X Y : J ⥤ A} (f : F ⟶ G) (g : X ⟶ Y) (top : F ⟶ X) (bot : G ⟶ Y)

private structure PartialDiagramLift (R : ReedyCategory J) where
  dom : ObjectProperty J
  lower {x y : J} : reedyStep R.left R.right x y → dom y → dom x
  app (x : J) (hx : dom x) : G.obj x ⟶ X.obj x
  left (x : J) (hx : dom x) : f.app x ≫ app x hx = top.app x
  right (x : J) (hx : dom x) : app x hx ≫ g.app x = bot.app x
  natural {x y : J} (u : x ⟶ y) (hx : dom x) (hy : dom y) :
    G.map u ≫ app y hy = app x hx ≫ X.map u

namespace PartialDiagramLift

variable {f g top bot}

private def Extends (s t : PartialDiagramLift f g top bot R) : Prop :=
  ∃ hsub : ∀ x, s.dom x → t.dom x, ∀ x hx, s.app x hx = t.app x (hsub x hx)

private theorem Extends.refl (s : PartialDiagramLift f g top bot R) : s.Extends s :=
  ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

private theorem Extends.trans {s t u : PartialDiagramLift f g top bot R}
    (hst : s.Extends t) (htu : t.Extends u) : s.Extends u :=
  ⟨fun x h ↦ htu.1 x (hst.1 x h), fun x hx ↦ (hst.2 x hx).trans (htu.2 x _)⟩

private theorem exists_maximal (R : ReedyCategory J) :
    ∃ s : PartialDiagramLift f g top bot R, ∀ t, s.Extends t → ∀ x, t.dom x → s.dom x := by
  classical
  let initial : PartialDiagramLift f g top bot R :=
    { dom := ⊥
      lower := fun _ h ↦ False.elim h
      app := fun _ h ↦ False.elim h
      left := fun _ h ↦ False.elim h
      right := fun _ h ↦ False.elim h
      natural := fun _ h _ ↦ False.elim h }
  let B := PartialDiagramLift f g top bot R
  let : Nonempty B := ⟨initial⟩
  let le (s t : B) := s.Extends t
  let : Std.Refl le := ⟨Extends.refl⟩
  have upper (c : Set B) (hc : IsChain le c) (hne : c.Nonempty) :
      ∃ u, ∀ t ∈ c, le t u := by
    let dom : ObjectProperty J := fun x ↦ ∃ s ∈ c, s.dom x
    let select (x : J) (hx : dom x) : B := hx.choose
    let app (x : J) (hx : dom x) : G.obj x ⟶ X.obj x :=
      (select x hx).app x hx.choose_spec.2
    have app_eq (s : B) (hs : s ∈ c) (x : J) (hx : s.dom x) (hd : dom x) :
        app x hd = s.app x hx := by
      let t : B := select x hd
      have ht : t ∈ c := hd.choose_spec.1
      have hxt : t.dom x := hd.choose_spec.2
      change t.app x hxt = s.app x hx
      rcases hc.total ht hs with e | e
      · exact e.2 x hxt
      · exact (e.2 x hx).symm
    let u : B :=
      { dom := dom
        lower := fun hstep ⟨s, hs, hy⟩ ↦ ⟨s, hs, s.lower hstep hy⟩
        app := app
        left := fun x ⟨s, hs, hx⟩ ↦ by rw [app_eq s hs x hx _, s.left]
        right := fun x ⟨s, hs, hx⟩ ↦ by rw [app_eq s hs x hx _, s.right]
        natural := fun {x y} k ⟨sx, hsx, hxx⟩ ⟨sy, hsy, hyy⟩ ↦ by
          rcases hc.total hsx hsy with e | e
          · rw [app_eq sy hsy y hyy _, app_eq sy hsy x (e.1 x hxx) _, sy.natural]
          · rw [app_eq sx hsx x hxx _, app_eq sx hsx y (e.1 y hyy) _, sx.natural] }
    exact ⟨u, fun s hs ↦ ⟨fun x hx ↦ ⟨s, hs, hx⟩, fun x hx ↦ (app_eq s hs x hx _).symm⟩⟩
  obtain ⟨s, hmax⟩ := exists_maximal_of_nonempty_chains_bounded upper (fun h k ↦ h.trans k)
  exact ⟨s, fun t ht ↦ (hmax t ht).1⟩

end PartialDiagramLift

end PartialDiagramLift

variable [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]
variable [HasPushouts A] [HasPullbacks A]

/-- For a lower-closed subset `P` containing all strict `reedyStep`-predecessors of `j ∉ P`,
the middle object of any `(left, right)`-factorization of an arrow into `j`, out of `j`, or a
nonidentity endomorphism of `j` lies in `P`. -/
theorem factor_middle_dom {R : ReedyCategory J} (hEndo : R.HasTrivialEndomorphisms)
    {P : ObjectProperty J} {j : J}
    (hlower : ∀ ⦃x y : J⦄, reedyStep R.left R.right x y → P y → P x)
    (hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → P x)
    (hj : ¬ P j) :
    (∀ {x : J}, P x → ∀ {u : x ⟶ j} (d : R.left.MapFactorizationData R.right u), P d.Z) ∧
    (∀ {y : J}, P y → ∀ {u : j ⟶ y} (d : R.left.MapFactorizationData R.right u), P d.Z) ∧
    (∀ {u : j ⟶ j}, u ≠ 𝟙 j → ∀ (d : R.left.MapFactorizationData R.right u), P d.Z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx u d
    by_cases hz : d.Z = j
    · cases d with
      | mk Z i p fac hi hp =>
        dsimp only at hz
        subst Z
        exact False.elim (hj (hlower (reedyStep_iff.2
          ⟨fun e ↦ hj (e.symm ▸ hx), Or.inr ⟨i, hi⟩⟩) hx))
    · exact hpred (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)
  · intro y hy u d
    exact R.factorizationMiddle_mem P hlower d hy
  · intro u hu d
    by_cases hz : d.Z = j
    · cases d with
      | mk Z i p fac hi hp =>
        dsimp only at hz
        subst Z
        exact False.elim (hu (by rw [← fac, hEndo.left_eq_id i hi, hEndo.right_eq_id p hp,
          Category.id_comp]))
    · exact hpred (reedyStep_iff.2 ⟨hz, Or.inl ⟨d.p, d.hp⟩⟩)

set_option backward.isDefEq.respectTransparency false in
/-- If every relative latching map of `f` lifts on the left against the corresponding
relative matching map of `g`, then `f` lifts on the left against `g` in `J ⥤ A`. -/
theorem hasLiftingProperty_of_relativeLatching_relativeMatching
    (hEndo : R.HasTrivialEndomorphisms)
    {F G X Y : J ⥤ A} (f : F ⟶ G) (g : X ⟶ Y)
    (hLift : ∀ j : J, HasLiftingProperty (relativeLatchingMap f R j) (R.relativeMatchingMap g j)) :
    HasLiftingProperty f g := by
  classical
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨s, hmax⟩ := PartialDiagramLift.exists_maximal (f := f) (g := g) (top := top) (bot := bot) R
  have all : ∀ x : J, s.dom x := by
    intro x0
    by_contra hx0
    obtain ⟨j, hj, hmin⟩ := R.wellFounded_step.has_min {x | ¬ s.dom x} ⟨x0, hx0⟩
    have hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → s.dom x := by
      intro x hstep
      by_contra hxn
      exact hmin x hxn hstep
    have hLdom : ∀ a : (R.latchingObjects j).FullSubcategory, s.dom a.obj.left.obj := fun a ↦
      hpred (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)
    have hMdom : ∀ b : R.MatchingIndex j, s.dom b.obj.right := fun b ↦
      hpred (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩)
    let gL : colimit (rightSieveDiagram G (R.latchingObjects j)) ⟶ X.obj j :=
      colimit.desc _
        { pt := X.obj j
          ι :=
            { app := fun a ↦ s.app a.obj.left.obj (hLdom a) ≫ X.map a.obj.hom.hom
              naturality := fun a b u ↦ by
                change G.map u.hom.left.hom ≫ s.app b.obj.left.obj (hLdom b) ≫
                    X.map b.obj.hom.hom =
                  (s.app a.obj.left.obj (hLdom a) ≫ X.map a.obj.hom.hom) ≫ 𝟙 (X.obj j)
                rw [Category.comp_id, ← Category.assoc, s.natural u.hom.left.hom (hLdom a) (hLdom b),
                  Category.assoc, ← X.map_comp]
                exact congrArg (fun t ↦ s.app a.obj.left.obj (hLdom a) ≫ X.map t.hom) (Over.w u.hom) } }
    have gL_ι (a : (R.latchingObjects j).FullSubcategory) :
        colimit.ι (rightSieveDiagram G (R.latchingObjects j)) a ≫ gL =
          s.app a.obj.left.obj (hLdom a) ≫ X.map a.obj.hom.hom :=
      colimit.ι_desc _ _
    have htop : latchingMap F R j ≫ top.app j =
        rightSieveColimitMap f (R.latchingObjects j) ≫ gL := by
      apply colimit.hom_ext
      intro a
      rw [latchingMap_ι_assoc, rightSieveColimitMap_ι_assoc, Category.assoc, gL_ι,
        ← Category.assoc, s.left, top.naturality]
    let ltop := pushout.desc (top.app j) gL htop
    let gM : G.obj j ⟶ R.matchingObject X j :=
      limit.lift (R.matchingDiagram X j)
        { pt := G.obj j
          π :=
            { app := fun b ↦ G.map b.obj.hom ≫ s.app b.obj.right (hMdom b)
              naturality := fun a b u ↦ by
                change 𝟙 (G.obj j) ≫ G.map b.obj.hom ≫ s.app b.obj.right (hMdom b) =
                  (G.map a.obj.hom ≫ s.app a.obj.right (hMdom a)) ≫ X.map u.hom.right
                rw [Category.id_comp, Category.assoc,
                  ← s.natural u.hom.right (hMdom a) (hMdom b), ← Category.assoc, ← G.map_comp,
                  Under.w] } }
    have gM_π (b : R.MatchingIndex j) :
        gM ≫ limit.π (R.matchingDiagram X j) b = G.map b.obj.hom ≫ s.app b.obj.right (hMdom b) :=
      limit.lift_π _ _
    have hbot : bot.app j ≫ R.matchingMap Y j = gM ≫ R.matchingObjectMap g j := by
      apply limit.hom_ext
      intro b
      rw [Category.assoc, matchingMap_π, Category.assoc, matchingObjectMap_π,
        ← Category.assoc, gM_π, Category.assoc, s.right, bot.naturality]
    let lbot := pullback.lift (bot.app j) gM hbot
    let lsq : CommSq ltop (relativeLatchingMap f R j) (R.relativeMatchingMap g j) lbot :=
      ⟨by
        apply pushout.hom_ext
        · apply pullback.hom_ext
          · simp only [Category.assoc, relativeLatchingMap, pushout.inl_desc_assoc,
              ltop, relativeMatchingMap_fst, lbot, pullback.lift_fst]
            exact NatTrans.congr_app sq.w j
          · simp only [Category.assoc, relativeLatchingMap, pushout.inl_desc_assoc,
              ltop, relativeMatchingMap_snd, lbot, pullback.lift_snd]
            apply limit.hom_ext
            intro b
            rw [Category.assoc, matchingMap_π, Category.assoc, gM_π, ← Category.assoc,
              ← f.naturality, Category.assoc, s.left, top.naturality]
        · apply pullback.hom_ext
          · simp only [Category.assoc, relativeLatchingMap, pushout.inr_desc_assoc,
              ltop, relativeMatchingMap_fst, lbot, pullback.lift_fst]
            apply colimit.hom_ext
            intro a
            rw [← Category.assoc, gL_ι, Category.assoc, g.naturality, ← Category.assoc, s.right,
              latchingMap_ι_assoc, bot.naturality]
          · simp only [Category.assoc, relativeLatchingMap, pushout.inr_desc_assoc,
              ltop, relativeMatchingMap_snd, lbot, pullback.lift_snd]
            apply colimit.hom_ext
            intro a
            apply limit.hom_ext
            intro b
            rw [Category.assoc, Category.assoc, matchingMap_π, ← Category.assoc (colimit.ι _ a),
              gL_ι, Category.assoc, ← X.map_comp,
              latchingMap_ι_assoc, Category.assoc, gM_π, ← Category.assoc, ← G.map_comp]
            exact (s.natural (a.obj.hom.hom ≫ b.obj.hom) (hLdom a) (hMdom b)).symm⟩
    let : lsq.HasLift := (hLift j).sq_hasLift lsq
    let l : G.obj j ⟶ X.obj j := lsq.lift
    have left_l : f.app j ≫ l = top.app j := by
      have h := pushout.inl _ _ ≫= lsq.fac_left
      simpa only [← Category.assoc, relativeLatchingMap, pushout.inl_desc, ltop, l] using h
    have right_l : l ≫ g.app j = bot.app j := by
      have h := lsq.fac_right =≫ pullback.fst _ _
      simpa only [Category.assoc, relativeMatchingMap_fst, lbot, pullback.lift_fst, l] using h
    have nat_in_right {x : J} (hx : s.dom x) (r : x ⟶ j) (hr : R.right r) :
        G.map r ≫ l = s.app x hx ≫ X.map r := by
      have hne : x ≠ j := fun e ↦ hj (e ▸ hx)
      let a : (R.latchingObjects j).FullSubcategory := ⟨Over.mk ⟨r, hr⟩, hne⟩
      have h := pushout.inr _ _ ≫= lsq.fac_left
      have he : latchingMap G R j ≫ l = gL := by
        simpa only [← Category.assoc, relativeLatchingMap, pushout.inr_desc, ltop, l] using h
      have h' := colimit.ι (rightSieveDiagram G (R.latchingObjects j)) a ≫= he
      rw [latchingMap_ι_assoc, gL_ι] at h'
      exact h'
    have nat_out_left {y : J} (hy : s.dom y) (i : j ⟶ y) (hi : R.left i) :
        G.map i ≫ s.app y hy = l ≫ X.map i := by
      have hne : y ≠ j := fun e ↦ hj (e ▸ hy)
      let b : R.MatchingIndex j := ⟨Under.mk i, hi, hne⟩
      have h := lsq.fac_right =≫ pullback.snd _ _
      have he : l ≫ R.matchingMap X j = gM := by
        simpa only [Category.assoc, relativeMatchingMap_snd, lbot, pullback.lift_snd, l] using h
      have h' := he =≫ limit.π (R.matchingDiagram X j) b
      rw [Category.assoc, matchingMap_π, gM_π] at h'
      exact h'.symm
    obtain ⟨hfacIn, hfacOut, hfacEndo⟩ := factor_middle_dom hEndo (fun {_ _} ↦ s.lower) hpred hj
    have nat_in {x : J} (hx : s.dom x) (u : x ⟶ j) : G.map u ≫ l = s.app x hx ≫ X.map u := by
      obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
      have hm : s.dom d.Z := hfacIn hx d
      rw [← d.fac, G.map_comp, X.map_comp, Category.assoc, nat_in_right hm d.p d.hp,
        ← Category.assoc, s.natural d.i hx hm, Category.assoc]
    have nat_out {y : J} (hy : s.dom y) (u : j ⟶ y) : G.map u ≫ s.app y hy = l ≫ X.map u := by
      obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
      have hm : s.dom d.Z := hfacOut hy d
      rw [← d.fac, G.map_comp, X.map_comp, Category.assoc, s.natural d.p hm hy,
        ← Category.assoc, nat_out_left hm d.i d.hi, Category.assoc]
    have nat_endo (u : j ⟶ j) : G.map u ≫ l = l ≫ X.map u := by
      by_cases hu : u = 𝟙 j
      · subst hu
        rw [G.map_id, X.map_id, Category.id_comp, Category.comp_id]
      · obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
        have hm : s.dom d.Z := hfacEndo hu d
        rw [← d.fac, G.map_comp, X.map_comp, Category.assoc, nat_in_right hm d.p d.hp,
          ← Category.assoc, nat_out_left hm d.i d.hi, Category.assoc]
    let dom' : ObjectProperty J := fun x ↦ s.dom x ∨ x = j
    let app' (x : J) (hx : dom' x) : G.obj x ⟶ X.obj x :=
      if h : x = j then eqToHom (congrArg G.obj h) ≫ l ≫ eqToHom (congrArg X.obj h.symm)
      else s.app x (hx.resolve_right h)
    have app'_old (x : J) (hx : s.dom x) : app' x (Or.inl hx) = s.app x hx := by
      have h : x ≠ j := fun e ↦ hj (e ▸ hx)
      simp only [app', dite_eq_right h]
    have app'_j : app' j (Or.inr rfl) = l := by
      simp only [app', dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    let t : PartialDiagramLift f g top bot R :=
      { dom := dom'
        lower := fun {x y} hstep hy ↦ by
          rcases hy with hy | rfl
          · exact Or.inl (s.lower hstep hy)
          · exact Or.inl (hpred hstep)
        app := app'
        left := fun x hx ↦ by
          rcases hx with hx | rfl
          · rw [app'_old x hx]; exact s.left x hx
          · rw [app'_j]; exact left_l
        right := fun x hx ↦ by
          rcases hx with hx | rfl
          · rw [app'_old x hx]; exact s.right x hx
          · rw [app'_j]; exact right_l
        natural := fun {x y} u hx hy ↦ by
          rcases hx with hx | rfl <;> rcases hy with hy | rfl
          · rw [app'_old x hx, app'_old y hy]; exact s.natural u hx hy
          · rw [app'_old x hx, app'_j]; exact nat_in hx u
          · rw [app'_j, app'_old y hy]; exact nat_out hy u
          · rw [app'_j]; exact nat_endo u }
    have hExt : s.Extends t := ⟨fun _ h ↦ Or.inl h, fun x hx ↦ (app'_old x hx).symm⟩
    exact hj (hmax t hExt j (Or.inr rfl))
  refine CommSq.HasLift.mk' ⟨{ app := fun x ↦ s.app x (all x)
                               naturality := fun _ _ u ↦ s.natural u (all _) (all _) }, ?_, ?_⟩
  · ext x; exact s.left x (all x)
  · ext x; exact s.right x (all x)

variable [ModelCategory A]

/-- Lifting axiom `(WC) ⊥ (F)` for the Reedy model structure. -/
theorem hasLiftingProperty_of_reedyTrivialCofibration_reedyFibration
    (hEndo : R.HasTrivialEndomorphisms)
    {F G X Y : J ⥤ A} (f : F ⟶ G) (g : X ⟶ Y)
    (hf : reedyTrivialCofibrations R A f) (hg : reedyFibrations R A g) :
    HasLiftingProperty f g := by
  apply hasLiftingProperty_of_relativeLatching_relativeMatching hEndo f g
  intro j
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 (hf j)
  have := (fibration_iff _).2 (hg j)
  infer_instance

/-- Lifting axiom `(C) ⊥ (WF)` for the Reedy model structure. -/
theorem hasLiftingProperty_of_reedyCofibration_reedyTrivialFibration
    (hEndo : R.HasTrivialEndomorphisms)
    {F G X Y : J ⥤ A} (f : F ⟶ G) (g : X ⟶ Y)
    (hf : reedyCofibrations R A f) (hg : reedyTrivialFibrations R A g) :
    HasLiftingProperty f g := by
  apply hasLiftingProperty_of_relativeLatching_relativeMatching hEndo f g
  intro j
  have := (cofibration_iff _).2 (hf j)
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff _).1 (hg j)
  infer_instance

end LiftingAxioms

section FactorizationAxioms

variable {A : Type w} [Category.{z} A] [ModelCategory A]
variable [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]

private structure PartialFactorizationData (R : ReedyCategory J) {X Z : J ⥤ A} (f : X ⟶ Z) where
  dom : ObjectProperty J
  lower {x y : J} : reedyStep R.left R.right x y → dom y → dom x
  obj (x : J) (hx : dom x) : A
  map {x y : J} (u : x ⟶ y) (hx : dom x) (hy : dom y) : obj x hx ⟶ obj y hy
  map_id (x : J) (hx : dom x) : map (𝟙 x) hx hx = 𝟙 (obj x hx)
  map_comp {x y z : J} (u : x ⟶ y) (v : y ⟶ z) (hx : dom x) (hy : dom y) (hz : dom z) :
    map (u ≫ v) hx hz = map u hx hy ≫ map v hy hz
  i (x : J) (hx : dom x) : X.obj x ⟶ obj x hx
  p (x : J) (hx : dom x) : obj x hx ⟶ Z.obj x
  i_nat {x y : J} (u : x ⟶ y) (hx : dom x) (hy : dom y) :
    X.map u ≫ i y hy = i x hx ≫ map u hx hy
  p_nat {x y : J} (u : x ⟶ y) (hx : dom x) (hy : dom y) :
    map u hx hy ≫ p y hy = p x hx ≫ Z.map u
  fac (x : J) (hx : dom x) : i x hx ≫ p x hx = f.app x

namespace PartialFactorizationData

variable {R : ReedyCategory J} {X Z : J ⥤ A} {f : X ⟶ Z}

private def toFunctor (s : PartialFactorizationData R f) : s.dom.FullSubcategory ⥤ A where
  obj a := s.obj a.obj a.property
  map u := s.map u.hom _ _
  map_id a := s.map_id a.obj a.property
  map_comp u v := s.map_comp u.hom v.hom _ _ _

private def latchDiag (s : PartialFactorizationData R f) (x : J)
    (hpred : ∀ y, reedyStep R.left R.right y x → s.dom y) :
    (R.latchingObjects x).FullSubcategory ⥤ A where
  obj a := s.obj a.obj.left.obj
    (hpred a.obj.left.obj (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩))
  map u := s.map u.hom.left.hom _ _
  map_id _ := s.map_id _ _
  map_comp _ _ := s.map_comp _ _ _ _ _

private def matchDiag (s : PartialFactorizationData R f) (x : J)
    (hpred : ∀ y, reedyStep R.left R.right y x → s.dom y) :
    R.MatchingIndex x ⥤ A where
  obj b := s.obj b.obj.right
    (hpred b.obj.right (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩))
  map u := s.map u.hom.right _ _
  map_id _ := s.map_id _ _
  map_comp _ _ := s.map_comp _ _ _ _ _

private def latchI (s : PartialFactorizationData R f) (x : J)
    (hpred : ∀ y, reedyStep R.left R.right y x → s.dom y) :
    rightSieveDiagram X (R.latchingObjects x) ⟶ s.latchDiag x hpred where
  app a := s.i a.obj.left.obj _
  naturality _ _ u := s.i_nat u.hom.left.hom _ _

private def matchP (s : PartialFactorizationData R f) (x : J)
    (hpred : ∀ y, reedyStep R.left R.right y x → s.dom y) :
    s.matchDiag x hpred ⟶ R.matchingDiagram Z x where
  app b := s.p b.obj.right _
  naturality _ _ u := s.p_nat u.hom.right _ _

private noncomputable def latchMap (s : PartialFactorizationData R f) (x : J) (hx : s.dom x) :
    colimit (s.latchDiag x (fun _ h ↦ s.lower h hx)) ⟶ s.obj x hx :=
  colimit.desc (s.latchDiag x (fun _ h ↦ s.lower h hx))
    { pt := s.obj x hx
      ι :=
        { app := fun a ↦ s.map a.obj.hom.hom
            (s.lower (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩) hx) hx
          naturality := fun a b u ↦ by
            change s.map u.hom.left.hom _ _ ≫ s.map b.obj.hom.hom _ hx =
              s.map a.obj.hom.hom _ hx ≫ 𝟙 _
            rw [Category.comp_id, ← s.map_comp]
            exact congrArg (fun t ↦ s.map t.hom _ hx) (Over.w u.hom) } }

private noncomputable def matchMap (s : PartialFactorizationData R f) (x : J) (hx : s.dom x) :
    s.obj x hx ⟶ limit (s.matchDiag x (fun _ h ↦ s.lower h hx)) :=
  limit.lift (s.matchDiag x (fun _ h ↦ s.lower h hx))
    { pt := s.obj x hx
      π :=
        { app := fun b ↦ s.map b.obj.hom hx
            (s.lower (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩) hx)
          naturality := fun a b u ↦ by
            change 𝟙 _ ≫ s.map b.obj.hom hx _ =
              s.map a.obj.hom hx _ ≫ s.map u.hom.right _ _
            rw [Category.id_comp, ← s.map_comp]
            exact congrArg (fun t ↦ s.map t hx _) (Under.w u.hom).symm } }

set_option backward.isDefEq.respectTransparency false in
private noncomputable def localRelLatch (s : PartialFactorizationData R f) (x : J) (hx : s.dom x) :
    pushout (latchingMap X R x) (colimMap (s.latchI x (fun _ h ↦ s.lower h hx))) ⟶
      s.obj x hx :=
  pushout.desc (s.i x hx) (s.latchMap x hx) (by
    apply colimit.hom_ext
    intro a
    rw [latchingMap_ι_assoc, ← Category.assoc, ι_colimMap, Category.assoc]
    change X.map a.obj.hom.hom ≫ s.i x hx =
      s.i a.obj.left.obj _ ≫ (colimit.ι (s.latchDiag x (fun _ h ↦ s.lower h hx)) a ≫ s.latchMap x hx)
    rw [latchMap, colimit.ι_desc]
    exact s.i_nat a.obj.hom.hom _ hx)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def localRelMatch (s : PartialFactorizationData R f) (x : J) (hx : s.dom x) :
    s.obj x hx ⟶ pullback (R.matchingMap Z x) (limMap (s.matchP x (fun _ h ↦ s.lower h hx))) :=
  pullback.lift (s.p x hx) (s.matchMap x hx) (by
    apply limit.hom_ext
    intro b
    rw [Category.assoc, matchingMap_π, Category.assoc, limMap_π, ← Category.assoc]
    change s.p x hx ≫ Z.map b.obj.hom =
      (s.matchMap x hx ≫ limit.π _ b) ≫ s.p b.obj.right _
    rw [matchMap, limit.lift_π]
    exact (s.p_nat b.obj.hom hx _).symm)

private structure Extends (s t : PartialFactorizationData R f) : Prop where
  hsub : ∀ x, s.dom x → t.dom x
  hobj : ∀ x (hx : s.dom x), s.obj x hx = t.obj x (hsub x hx)
  hmap : ∀ ⦃x y : J⦄ (u : x ⟶ y) (hx : s.dom x) (hy : s.dom y),
    eqToHom (hobj x hx).symm ≫ s.map u hx hy ≫ eqToHom (hobj y hy) =
      t.map u (hsub x hx) (hsub y hy)
  hi : ∀ x (hx : s.dom x), s.i x hx ≫ eqToHom (hobj x hx) = t.i x (hsub x hx)
  hp : ∀ x (hx : s.dom x), eqToHom (hobj x hx).symm ≫ s.p x hx = t.p x (hsub x hx)

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A] in
private theorem Extends.refl (s : PartialFactorizationData R f) : s.Extends s where
  hsub _ h := h
  hobj _ _ := rfl
  hmap _ _ _ _ _ := by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  hi _ _ := by simp only [eqToHom_refl, Category.comp_id]
  hp _ _ := by simp only [eqToHom_refl, Category.id_comp]

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A] in
private theorem Extends.trans {s t u : PartialFactorizationData R f}
    (hst : s.Extends t) (htu : t.Extends u) : s.Extends u where
  hsub x hx := htu.hsub x (hst.hsub x hx)
  hobj x hx := (hst.hobj x hx).trans (htu.hobj x (hst.hsub x hx))
  hmap {_ _} v hx hy := by
    have h1 := hst.hmap v hx hy
    have h2 := htu.hmap v (hst.hsub _ hx) (hst.hsub _ hy)
    rw [← h2, ← h1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  hi x hx := by
    rw [← htu.hi x (hst.hsub x hx), ← hst.hi x hx, Category.assoc, eqToHom_trans]
  hp x hx := by
    rw [← htu.hp x (hst.hsub x hx), ← hst.hp x hx, ← Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def localRelLatchIso {s t : PartialFactorizationData R f}
    (e : s.Extends t) (x : J) (hx : s.dom x) :
    Arrow.mk (s.localRelLatch x hx) ≅ Arrow.mk (t.localRelLatch x (e.hsub x hx)) := by
  let natIso : s.latchDiag x (fun _ h ↦ s.lower h hx) ≅
      t.latchDiag x (fun _ h ↦ t.lower h (e.hsub x hx)) :=
    NatIso.ofComponents (fun a ↦ eqToIso (e.hobj a.obj.left.obj _)) (by
      intro a b u
      change s.map u.hom.left.hom _ _ ≫ eqToHom (e.hobj _ _) =
        eqToHom (e.hobj _ _) ≫ t.map u.hom.left.hom _ _
      rw [← e.hmap u.hom.left.hom _ _, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  let colimIso : colimit (s.latchDiag x (fun _ h ↦ s.lower h hx)) ≅
      colimit (t.latchDiag x (fun _ h ↦ t.lower h (e.hsub x hx))) :=
    HasColimit.isoOfNatIso natIso
  have hL : colimMap (s.latchI x (fun _ h ↦ s.lower h hx)) ≫ colimIso.hom =
      colimMap (t.latchI x (fun _ h ↦ t.lower h (e.hsub x hx))) := by
    apply colimit.hom_ext
    intro a
    rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap]
    change s.i a.obj.left.obj _ ≫
        (colimit.ι (s.latchDiag x (fun _ h ↦ s.lower h hx)) a ≫ colimIso.hom) = _
    rw [HasColimit.ι_isoOfNatIso_hom, ← Category.assoc]
    exact congrArg (· ≫ colimit.ι (t.latchDiag x (fun _ h ↦ t.lower h (e.hsub x hx))) a)
      (e.hi a.obj.left.obj _)
  let pushIso := asIso (pushout.map (latchingMap X R x)
    (colimMap (s.latchI x (fun _ h ↦ s.lower h hx)))
    (latchingMap X R x) (colimMap (t.latchI x (fun _ h ↦ t.lower h (e.hsub x hx))))
    (𝟙 (X.obj x)) colimIso.hom (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id])
    (by simpa only [Category.id_comp] using hL))
  refine Arrow.isoMk pushIso (eqToIso (e.hobj x hx)) ?_
  apply pushout.hom_ext
  · simp only [pushIso, asIso_hom, Arrow.mk_hom, pushout.inl_desc_assoc, Category.id_comp,
      localRelLatch, pushout.inl_desc, eqToIso.hom]
    exact (e.hi x hx).symm
  · simp only [pushIso, asIso_hom, Arrow.mk_hom, pushout.inr_desc_assoc, localRelLatch,
      eqToIso.hom]
    apply colimit.hom_ext
    intro a
    rw [Category.assoc colimIso.hom, pushout.inr_desc, HasColimit.ι_isoOfNatIso_hom_assoc]
    change eqToHom (e.hobj a.obj.left.obj _) ≫
        (colimit.ι (t.latchDiag x (fun _ h ↦ t.lower h (e.hsub x hx))) a ≫ t.latchMap x (e.hsub x hx)) =
      colimit.ι (s.latchDiag x (fun _ h ↦ s.lower h hx)) a ≫ s.latchMap x hx ≫ eqToHom (e.hobj x hx)
    rw [← Category.assoc (colimit.ι (s.latchDiag x (fun _ h ↦ s.lower h hx)) a),
      latchMap, colimit.ι_desc, latchMap, colimit.ι_desc]
    change eqToHom (e.hobj a.obj.left.obj _) ≫ t.map a.obj.hom.hom _ _ =
      s.map a.obj.hom.hom _ hx ≫ eqToHom (e.hobj x hx)
    rw [← e.hmap a.obj.hom.hom _ hx, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def localRelMatchIso {s t : PartialFactorizationData R f}
    (e : s.Extends t) (x : J) (hx : s.dom x) :
    Arrow.mk (s.localRelMatch x hx) ≅ Arrow.mk (t.localRelMatch x (e.hsub x hx)) := by
  let natIso : s.matchDiag x (fun _ h ↦ s.lower h hx) ≅
      t.matchDiag x (fun _ h ↦ t.lower h (e.hsub x hx)) :=
    NatIso.ofComponents (fun b ↦ eqToIso (e.hobj b.obj.right _)) (by
      intro a b u
      change s.map u.hom.right _ _ ≫ eqToHom (e.hobj _ _) =
        eqToHom (e.hobj _ _) ≫ t.map u.hom.right _ _
      rw [← e.hmap u.hom.right _ _, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  let limIso : limit (s.matchDiag x (fun _ h ↦ s.lower h hx)) ≅
      limit (t.matchDiag x (fun _ h ↦ t.lower h (e.hsub x hx))) :=
    HasLimit.isoOfNatIso natIso
  have hM : limIso.hom ≫ limMap (t.matchP x (fun _ h ↦ t.lower h (e.hsub x hx))) =
      limMap (s.matchP x (fun _ h ↦ s.lower h hx)) := by
    apply limit.hom_ext
    intro b
    rw [Category.assoc, limMap_π, limMap_π, ← Category.assoc]
    change (limIso.hom ≫ limit.π (t.matchDiag x (fun _ h ↦ t.lower h (e.hsub x hx))) b) ≫
        t.p b.obj.right _ = _
    rw [HasLimit.isoOfNatIso_hom_π, Category.assoc]
    have hp := e.hp b.obj.right
      (s.lower (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩) hx)
    change limit.π (s.matchDiag x (fun _ h ↦ s.lower h hx)) b ≫
        eqToHom (e.hobj b.obj.right _) ≫ t.p b.obj.right _ =
      limit.π (s.matchDiag x (fun _ h ↦ s.lower h hx)) b ≫ s.p b.obj.right _
    rw [← hp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let pullIso := asIso (pullback.map (R.matchingMap Z x)
    (limMap (s.matchP x (fun _ h ↦ s.lower h hx)))
    (R.matchingMap Z x) (limMap (t.matchP x (fun _ h ↦ t.lower h (e.hsub x hx))))
    (𝟙 (Z.obj x)) limIso.hom (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id])
    (by simpa only [Category.comp_id] using hM.symm))
  refine Arrow.isoMk (eqToIso (e.hobj x hx)) pullIso ?_
  apply pullback.hom_ext
  · simp only [pullIso, asIso_hom, Arrow.mk_hom, Category.assoc, pullback.lift_fst,
      Category.comp_id, localRelMatch, eqToIso.hom]
    exact (congrArg (eqToHom (e.hobj x hx) ≫ ·) (e.hp x hx).symm).trans
      (by simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  · simp only [pullIso, asIso_hom, Arrow.mk_hom, Category.assoc, pullback.lift_snd,
      localRelMatch, eqToIso.hom]
    apply limit.hom_ext
    intro b
    rw [pullback.lift_snd_assoc, Category.assoc (s.matchMap x hx), HasLimit.isoOfNatIso_hom_π,
      Category.assoc, ← Category.assoc (s.matchMap x hx)]
    change eqToHom (e.hobj x hx) ≫
        (t.matchMap x (e.hsub x hx) ≫ limit.π (t.matchDiag x (fun _ h ↦ t.lower h (e.hsub x hx))) b) =
      (s.matchMap x hx ≫ limit.π (s.matchDiag x (fun _ h ↦ s.lower h hx)) b) ≫
        eqToHom (e.hobj b.obj.right _)
    rw [matchMap, limit.lift_π, matchMap, limit.lift_π]
    change eqToHom (e.hobj x hx) ≫ t.map b.obj.hom _ _ =
      s.map b.obj.hom hx _ ≫ eqToHom (e.hobj b.obj.right _)
    rw [← e.hmap b.obj.hom hx _, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end PartialFactorizationData

private structure PartialFactorization (R : ReedyCategory J) {X Z : J ⥤ A} (f : X ⟶ Z)
    (LClass RClass : MorphismProperty A) extends PartialFactorizationData R f where
  local_left (x : J) (hx : dom x) : LClass (toPartialFactorizationData.localRelLatch x hx)
  local_right (x : J) (hx : dom x) : RClass (toPartialFactorizationData.localRelMatch x hx)

private theorem exists_maximal_partialFactorization (R : ReedyCategory J) {X Z : J ⥤ A} (f : X ⟶ Z)
    {LClass RClass : MorphismProperty A}
    [LClass.RespectsIso] [RClass.RespectsIso] :
    ∃ s : PartialFactorization R f LClass RClass,
      ∀ t : PartialFactorization R f LClass RClass,
        s.toPartialFactorizationData.Extends t.toPartialFactorizationData →
          ∀ x, t.dom x → s.dom x := by
  classical
  let initial : PartialFactorization R f LClass RClass :=
    { dom := ⊥
      lower := fun _ h ↦ False.elim h
      obj := fun _ h ↦ False.elim h
      map := fun _ h _ ↦ False.elim h
      map_id := fun _ h ↦ False.elim h
      map_comp := fun _ _ h _ _ ↦ False.elim h
      i := fun _ h ↦ False.elim h
      p := fun _ h ↦ False.elim h
      i_nat := fun _ h _ ↦ False.elim h
      p_nat := fun _ h _ ↦ False.elim h
      fac := fun _ h ↦ False.elim h
      local_left := fun _ h ↦ False.elim h
      local_right := fun _ h ↦ False.elim h }
  let B := PartialFactorization R f LClass RClass
  let : Nonempty B := ⟨initial⟩
  let le (s t : B) := s.toPartialFactorizationData.Extends t.toPartialFactorizationData
  let : Std.Refl le := ⟨fun s ↦ PartialFactorizationData.Extends.refl s.toPartialFactorizationData⟩
  have upper (c : Set B) (hc : IsChain le c) (hne : c.Nonempty) :
      ∃ u : B, ∀ t ∈ c, le t u := by
    let dom : ObjectProperty J := fun x ↦ ∃ s ∈ c, s.dom x
    let select (x : J) (hx : dom x) : B := hx.choose
    have select_mem (x : J) (hx : dom x) : select x hx ∈ c := hx.choose_spec.1
    have select_dom (x : J) (hx : dom x) : (select x hx).dom x := hx.choose_spec.2
    let obj (x : J) (hx : dom x) : A := (select x hx).obj x (select_dom x hx)
    have obj_eq (s : B) (hs : s ∈ c) (x : J) (hx : s.dom x) (hd : dom x) :
        s.obj x hx = obj x hd := by
      let t := select x hd
      have ht := select_mem x hd
      have hxt := select_dom x hd
      change s.obj x hx = t.obj x hxt
      rcases hc.total hs ht with e | e
      · exact e.hobj x hx
      · exact (e.hobj x hxt).symm
    have exists_common {x y : J} (hx : dom x) (hy : dom y) :
        ∃ s ∈ c, s.dom x ∧ s.dom y := by
      rcases hc.total (select_mem x hx) (select_mem y hy) with e | e
      · exact ⟨select y hy, select_mem y hy, e.hsub x (select_dom x hx), select_dom y hy⟩
      · exact ⟨select x hx, select_mem x hx, select_dom x hx, e.hsub y (select_dom y hy)⟩
    let map {x y : J} (u : x ⟶ y) (hx : dom x) (hy : dom y) : obj x hx ⟶ obj y hy :=
      let s := (exists_common hx hy).choose
      have hs := (exists_common hx hy).choose_spec.1
      have hsx := (exists_common hx hy).choose_spec.2.1
      have hsy := (exists_common hx hy).choose_spec.2.2
      eqToHom (obj_eq s hs x hsx hx).symm ≫ s.map u hsx hsy ≫ eqToHom (obj_eq s hs y hsy hy)
    have map_eq (s : B) (hs : s ∈ c) {x y : J} (u : x ⟶ y) (hsx : s.dom x) (hsy : s.dom y)
        (hx : dom x) (hy : dom y) :
        eqToHom (obj_eq s hs x hsx hx).symm ≫ s.map u hsx hsy ≫ eqToHom (obj_eq s hs y hsy hy) =
          map u hx hy := by
      let t := (exists_common hx hy).choose
      have ht := (exists_common hx hy).choose_spec.1
      have htx := (exists_common hx hy).choose_spec.2.1
      have hty := (exists_common hx hy).choose_spec.2.2
      change _ = eqToHom (obj_eq t ht x htx hx).symm ≫ t.map u htx hty ≫
        eqToHom (obj_eq t ht y hty hy)
      rcases hc.total hs ht with e | e
      · rw [← e.hmap u hsx hsy]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      · have h2 := e.hmap u htx hty
        rw [← h2]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        rfl
    let i (x : J) (hx : dom x) : X.obj x ⟶ obj x hx := (select x hx).i x (select_dom x hx)
    have i_eq (s : B) (hs : s ∈ c) (x : J) (hsx : s.dom x) (hx : dom x) :
        s.i x hsx ≫ eqToHom (obj_eq s hs x hsx hx) = i x hx := by
      let t := select x hx
      have ht := select_mem x hx
      have htx := select_dom x hx
      change s.i x hsx ≫ eqToHom (obj_eq s hs x hsx hx) = t.i x htx
      rcases hc.total hs ht with e | e
      · exact e.hi x hsx
      · rw [← e.hi x htx, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    let p (x : J) (hx : dom x) : obj x hx ⟶ Z.obj x := (select x hx).p x (select_dom x hx)
    have p_eq (s : B) (hs : s ∈ c) (x : J) (hsx : s.dom x) (hx : dom x) :
        eqToHom (obj_eq s hs x hsx hx).symm ≫ s.p x hsx = p x hx := by
      let t := select x hx
      have ht := select_mem x hx
      have htx := select_dom x hx
      change eqToHom (obj_eq s hs x hsx hx).symm ≫ s.p x hsx = t.p x htx
      rcases hc.total hs ht with e | e
      · exact e.hp x hsx
      · rw [← e.hp x htx, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    let uData : PartialFactorizationData R f :=
      { dom := dom
        lower := fun hstep ⟨s, hs, hy⟩ ↦ ⟨s, hs, s.lower hstep hy⟩
        obj := obj
        map := map
        map_id := fun x hx ↦ by
          rw [← map_eq (select x hx) (select_mem x hx) (𝟙 x) (select_dom x hx) (select_dom x hx)
            hx hx, (select x hx).map_id]
          simp only [Category.id_comp, eqToHom_refl]
          rfl
        map_comp := fun {x y z} v w hx hy hz ↦ by
          obtain ⟨sxy, hsxy, hsx, hsy⟩ := exists_common hx hy
          obtain ⟨s, hs, hx', hy', hz'⟩ : ∃ s ∈ c, s.dom x ∧ s.dom y ∧ s.dom z := by
            rcases hc.total hsxy (select_mem z hz) with e | e
            · exact ⟨select z hz, select_mem z hz, e.hsub x hsx, e.hsub y hsy, select_dom z hz⟩
            · exact ⟨sxy, hsxy, hsx, hsy, e.hsub z (select_dom z hz)⟩
          rw [← map_eq s hs (v ≫ w) hx' hz' hx hz, ← map_eq s hs v hx' hy' hx hy,
            ← map_eq s hs w hy' hz' hy hz, s.map_comp v w hx' hy' hz']
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        i := i
        p := p
        i_nat := fun {x y} v hx hy ↦ by
          obtain ⟨s, hs, hsx, hsy⟩ := exists_common hx hy
          rw [← map_eq s hs v hsx hsy hx hy, ← i_eq s hs x hsx hx, ← i_eq s hs y hsy hy]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc, s.i_nat v hsx hsy, Category.assoc]
        p_nat := fun {x y} v hx hy ↦ by
          obtain ⟨s, hs, hsx, hsy⟩ := exists_common hx hy
          rw [← map_eq s hs v hsx hsy hx hy, ← p_eq s hs x hsx hx, ← p_eq s hs y hsy hy]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [s.p_nat v hsx hsy]
        fac := fun x hx ↦ (select x hx).fac x (select_dom x hx) }
    have le_u (s : B) (hs : s ∈ c) : s.toPartialFactorizationData.Extends uData :=
      { hsub := fun x hx ↦ ⟨s, hs, hx⟩
        hobj := fun x hx ↦ obj_eq s hs x hx ⟨s, hs, hx⟩
        hmap := fun {_ _} u hx hy ↦ map_eq s hs u hx hy ⟨s, hs, hx⟩ ⟨s, hs, hy⟩
        hi := fun x hx ↦ i_eq s hs x hx ⟨s, hs, hx⟩
        hp := fun x hx ↦ p_eq s hs x hx ⟨s, hs, hx⟩ }
    let u : B :=
      { toPartialFactorizationData := uData
        local_left := fun x ⟨s, hs, hx⟩ ↦
          (LClass.arrow_mk_iso_iff (PartialFactorizationData.localRelLatchIso (le_u s hs) x hx)).1
            (s.local_left x hx)
        local_right := fun x ⟨s, hs, hx⟩ ↦
          (RClass.arrow_mk_iso_iff (PartialFactorizationData.localRelMatchIso (le_u s hs) x hx)).1
            (s.local_right x hx) }
    exact ⟨u, le_u⟩
  obtain ⟨s, hmax⟩ := exists_maximal_of_nonempty_chains_bounded upper
    (fun h k ↦ h.trans k)
  exact ⟨s, fun t ht ↦ (hmax t ht).hsub⟩

private def stageLatchEquiv (R : ReedyCategory J) {P : ObjectProperty J} {j : J}
    (hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → P x) (hj : ¬ P j) :
    (R.latchingObjects j).FullSubcategory ≌ R.LatchingIndex (P := P) (j := j) where
  functor :=
    { obj := fun a ↦
        ⟨CostructuredArrow.mk (S := P.ι)
          (Y := (⟨a.obj.left.obj,
            hpred (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)⟩ :
              P.FullSubcategory))
          (a.obj.hom.hom : a.obj.left.obj ⟶ j), a.obj.hom.property⟩
      map := fun u ↦ ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk u.hom.left.hom)
        (congrArg (fun t ↦ t.hom) (Over.w u.hom)))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun a ↦
        ⟨Over.mk ⟨a.obj.hom, a.property⟩, fun e ↦ hj (e ▸ a.obj.left.property)⟩
      map := fun u ↦ ObjectProperty.homMk (Over.homMk ⟨u.hom.left.hom, R.latchingIndex_map_right u⟩
        (WideSubcategory.hom_ext R.right u.hom.w))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp := fun _ ↦ Category.comp_id _

private def stageMatchEquiv (R : ReedyCategory J) {P : ObjectProperty J} {j : J}
    (hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → P x) (hj : ¬ P j) :
    R.MatchingIndex j ≌ R.StageMatchingIndex (P := P) (j := j) where
  functor :=
    { obj := fun b ↦
        ⟨StructuredArrow.mk (Y := (⟨b.obj.right,
          hpred (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩)⟩ :
            P.FullSubcategory)) b.obj.hom, b.property.1⟩
      map := fun u ↦ ObjectProperty.homMk (StructuredArrow.homMk (ObjectProperty.homMk u.hom.right)
        (Under.w u.hom))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun b ↦
        ⟨Under.mk b.obj.hom, b.property, fun e ↦ hj (e ▸ b.obj.right.property)⟩
      map := fun u ↦ ObjectProperty.homMk (Under.homMk u.hom.right.hom u.hom.w)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp := fun _ ↦ Category.comp_id _

namespace StageStep

private structure Ctx (R : ReedyCategory J) {X Z : J ⥤ A} (f : X ⟶ Z) where
  s : PartialFactorizationData R f
  j : J
  hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → s.dom x
  hj : ¬ s.dom j
  hEndo : R.HasTrivialEndomorphisms

variable {R : ReedyCategory J} {X Z : J ⥤ A} {f : X ⟶ Z}

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A] in
private theorem ctxStageExt (c : Ctx R f) : R.StageExtension c.s.dom c.j where
  earlier := fun {_ _} ↦ c.s.lower
  predecessors := c.hpred
  new_not_earlier := c.hj
  left_endomorphism := fun u hu ↦ c.hEndo.left_eq_id u hu
  right_endomorphism := fun u hu ↦ c.hEndo.right_eq_id u hu

set_option backward.isDefEq.respectTransparency false in
private noncomputable def isoL (c : Ctx R f) :
    colimit (c.s.latchDiag c.j c.hpred) ≅ colimit (R.latchingDiagram (j := c.j) c.s.toFunctor) :=
  { hom := colimit.desc (c.s.latchDiag c.j c.hpred)
      { pt := colimit (R.latchingDiagram (j := c.j) c.s.toFunctor)
        ι :=
          { app := fun a ↦ colimit.ι (R.latchingDiagram (j := c.j) c.s.toFunctor)
              ((stageLatchEquiv R c.hpred c.hj).functor.obj a)
            naturality := fun _ _ u ↦
              (colimit.w (R.latchingDiagram (j := c.j) c.s.toFunctor)
                ((stageLatchEquiv R c.hpred c.hj).functor.map u)).trans (Category.comp_id _).symm } }
    inv := colimit.desc (R.latchingDiagram (j := c.j) c.s.toFunctor)
      { pt := colimit (c.s.latchDiag c.j c.hpred)
        ι :=
          { app := fun a ↦ colimit.ι (c.s.latchDiag c.j c.hpred)
              ((stageLatchEquiv R c.hpred c.hj).inverse.obj a)
            naturality := fun _ _ u ↦
              (colimit.w (c.s.latchDiag c.j c.hpred)
                ((stageLatchEquiv R c.hpred c.hj).inverse.map u)).trans (Category.comp_id _).symm } }
    hom_inv_id := by
      apply colimit.hom_ext
      intro a
      rw [colimit.ι_desc_assoc]
      change colimit.ι (R.latchingDiagram (j := c.j) c.s.toFunctor) _ ≫ _ = _
      rw [colimit.ι_desc, Category.comp_id]
      rfl
    inv_hom_id := by
      apply colimit.hom_ext
      intro a
      rw [colimit.ι_desc_assoc]
      change colimit.ι (c.s.latchDiag c.j c.hpred) _ ≫ _ = _
      rw [colimit.ι_desc, Category.comp_id]
      rfl }

set_option backward.isDefEq.respectTransparency false in
private noncomputable def isoM (c : Ctx R f) :
    limit (c.s.matchDiag c.j c.hpred) ≅ limit (R.stageMatchingDiagram (j := c.j) c.s.toFunctor) :=
  { hom := limit.lift (R.stageMatchingDiagram (j := c.j) c.s.toFunctor)
      { pt := limit (c.s.matchDiag c.j c.hpred)
        π :=
          { app := fun b ↦ limit.π (c.s.matchDiag c.j c.hpred)
              ((stageMatchEquiv R c.hpred c.hj).inverse.obj b)
            naturality := fun _ _ u ↦
              (Category.id_comp _).trans (limit.w (c.s.matchDiag c.j c.hpred)
                ((stageMatchEquiv R c.hpred c.hj).inverse.map u)).symm } }
    inv := limit.lift (c.s.matchDiag c.j c.hpred)
      { pt := limit (R.stageMatchingDiagram (j := c.j) c.s.toFunctor)
        π :=
          { app := fun b ↦ limit.π (R.stageMatchingDiagram (j := c.j) c.s.toFunctor)
              ((stageMatchEquiv R c.hpred c.hj).functor.obj b)
            naturality := fun _ _ u ↦
              (Category.id_comp _).trans (limit.w (R.stageMatchingDiagram (j := c.j) c.s.toFunctor)
                ((stageMatchEquiv R c.hpred c.hj).functor.map u)).symm } }
    hom_inv_id := by
      apply limit.hom_ext
      intro b
      rw [Category.assoc, limit.lift_π]
      change _ ≫ limit.π (R.stageMatchingDiagram (j := c.j) c.s.toFunctor) _ = _
      rw [limit.lift_π, Category.id_comp]
      rfl
    inv_hom_id := by
      apply limit.hom_ext
      intro b
      rw [Category.assoc, limit.lift_π]
      change _ ≫ limit.π (c.s.matchDiag c.j c.hpred) _ = _
      rw [limit.lift_π, Category.id_comp]
      rfl }

omit [ModelCategory A] [HasLimitsOfSize.{v, max u v} A] in
private theorem isoL_ι (c : Ctx R f) (a : (R.latchingObjects c.j).FullSubcategory) :
    colimit.ι (c.s.latchDiag c.j c.hpred) a ≫ (isoL c).hom =
      colimit.ι (R.latchingDiagram (j := c.j) c.s.toFunctor)
        ((stageLatchEquiv R c.hpred c.hj).functor.obj a) :=
  colimit.ι_desc _ _

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] in
private theorem isoM_inv_π (c : Ctx R f) (b : R.MatchingIndex c.j) :
    (isoM c).inv ≫ limit.π (c.s.matchDiag c.j c.hpred) b =
      limit.π (R.stageMatchingDiagram (j := c.j) c.s.toFunctor)
        ((stageMatchEquiv R c.hpred c.hj).functor.obj b) :=
  limit.lift_π _ _

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] in
private theorem isoM_hom_π (c : Ctx R f) (b : R.MatchingIndex c.j) :
    (isoM c).hom ≫
        limit.π (R.stageMatchingDiagram (j := c.j) c.s.toFunctor)
          ((stageMatchEquiv R c.hpred c.hj).functor.obj b) =
      limit.π (c.s.matchDiag c.j c.hpred) b :=
  limit.lift_π _ _

private noncomputable def lmMap (c : Ctx R f) :
    colimit (c.s.latchDiag c.j c.hpred) ⟶ limit (c.s.matchDiag c.j c.hpred) :=
  (isoL c).hom ≫ R.latchingToMatching (j := c.j) c.s.toFunctor ≫ (isoM c).inv

omit [ModelCategory A] in
set_option backward.isDefEq.respectTransparency false in
private theorem lmMap_ι_π (c : Ctx R f) (a : (R.latchingObjects c.j).FullSubcategory)
    (b : R.MatchingIndex c.j) :
    colimit.ι (c.s.latchDiag c.j c.hpred) a ≫ lmMap c ≫ limit.π (c.s.matchDiag c.j c.hpred) b =
      c.s.map (a.obj.hom.hom ≫ b.obj.hom) _ _ := by
  simp only [lmMap, Category.assoc]
  rw [isoM_inv_π, ← Category.assoc (colimit.ι _ a), isoL_ι]
  let a' := (stageLatchEquiv R c.hpred c.hj).functor.obj a
  let b' := (stageMatchEquiv R c.hpred c.hj).functor.obj b
  let T : R.LatchingMatchingFactorization (j := c.j) c.s.toFunctor :=
    { obj := colimit (R.latchingDiagram (j := c.j) c.s.toFunctor)
      incoming := 𝟙 _
      outgoing := R.latchingToMatching (j := c.j) c.s.toFunctor
      fac := Category.id_comp _ }
  let D := R.diagramOfLatchingMatchingFactorization (ctxStageExt c) c.s.toFunctor T
  have hL := R.diagramOfLatchingMatchingFactorization_latching (ctxStageExt c) c.s.toFunctor T a'
  have hM := R.diagramOfLatchingMatchingFactorization_matching (ctxStageExt c) c.s.toFunctor T b'
  have hcomp : colimit.ι (R.latchingDiagram (j := c.j) c.s.toFunctor) a' ≫
      R.latchingToMatching (j := c.j) c.s.toFunctor ≫
      limit.π (R.stageMatchingDiagram (j := c.j) c.s.toFunctor) b' =
      D.map (a := some a'.obj.left) (b := some b'.obj.right) (a'.obj.hom ≫ b'.obj.hom) := by
    calc colimit.ι _ a' ≫ R.latchingToMatching (j := c.j) c.s.toFunctor ≫ limit.π _ b'
        = (colimit.ι _ a' ≫ T.incoming) ≫ (T.outgoing ≫ limit.π _ b') := by
          simp only [T, Category.comp_id]
      _ = (D.map (a := some a'.obj.left) (b := none) a'.obj.hom ≫
            eqToHom (R.diagramOfLatchingMatchingFactorization_obj (ctxStageExt c) c.s.toFunctor T)) ≫
          (eqToHom (R.diagramOfLatchingMatchingFactorization_obj (ctxStageExt c) c.s.toFunctor T).symm ≫
            D.map (a := none) (b := some b'.obj.right) b'.obj.hom) := by
          rw [← hL, ← hM]
      _ = D.map (a := some a'.obj.left) (b := none) a'.obj.hom ≫
            D.map (a := none) (b := some b'.obj.right) b'.obj.hom := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = D.map (a := some a'.obj.left) (b := some b'.obj.right) (a'.obj.hom ≫ b'.obj.hom) :=
          (D.map_comp _ _).symm
  exact hcomp.trans (D.map_earlier (ObjectProperty.homMk (a'.obj.hom ≫ b'.obj.hom)))

private noncomputable def xToMYs (c : Ctx R f) : X.obj c.j ⟶ limit (c.s.matchDiag c.j c.hpred) :=
  limit.lift (c.s.matchDiag c.j c.hpred)
    { pt := X.obj c.j
      π :=
        { app := fun b ↦ X.map b.obj.hom ≫ c.s.i b.obj.right
            (c.hpred (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩))
          naturality := fun a b u ↦ by
            change 𝟙 _ ≫ X.map b.obj.hom ≫ c.s.i b.obj.right _ =
              (X.map a.obj.hom ≫ c.s.i a.obj.right _) ≫ c.s.map u.hom.right _ _
            rw [Category.id_comp, Category.assoc, ← c.s.i_nat u.hom.right _ _, ← Category.assoc,
              ← X.map_comp, Under.w] } }

private noncomputable def lYsToZ (c : Ctx R f) : colimit (c.s.latchDiag c.j c.hpred) ⟶ Z.obj c.j :=
  colimit.desc (c.s.latchDiag c.j c.hpred)
    { pt := Z.obj c.j
      ι :=
        { app := fun a ↦ c.s.p a.obj.left.obj
            (c.hpred (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)) ≫
              Z.map a.obj.hom.hom
          naturality := fun a b u ↦ by
            change c.s.map u.hom.left.hom _ _ ≫ c.s.p b.obj.left.obj _ ≫ Z.map b.obj.hom.hom =
              (c.s.p a.obj.left.obj _ ≫ Z.map a.obj.hom.hom) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, c.s.p_nat u.hom.left.hom _ _,
              Category.assoc, ← Z.map_comp]
            exact congrArg (fun t ↦ c.s.p a.obj.left.obj _ ≫ Z.map t.hom) (Over.w u.hom) } }

set_option backward.isDefEq.respectTransparency false in
private noncomputable def leftLeg (c : Ctx R f) :
    X.obj c.j ⟶ pullback (R.matchingMap Z c.j) (limMap (c.s.matchP c.j c.hpred)) :=
  pullback.lift (f.app c.j) (xToMYs c) (by
    apply limit.hom_ext
    intro b
    rw [Category.assoc, matchingMap_π, Category.assoc, limMap_π, ← Category.assoc]
    change f.app c.j ≫ Z.map b.obj.hom =
      (xToMYs c ≫ limit.π (c.s.matchDiag c.j c.hpred) b) ≫ c.s.p b.obj.right _
    rw [xToMYs, limit.lift_π, Category.assoc, c.s.fac, f.naturality])

set_option backward.isDefEq.respectTransparency false in
private noncomputable def rightLeg (c : Ctx R f) :
    colimit (c.s.latchDiag c.j c.hpred) ⟶
      pullback (R.matchingMap Z c.j) (limMap (c.s.matchP c.j c.hpred)) :=
  pullback.lift (lYsToZ c) (lmMap c) (by
    apply limit.hom_ext
    intro b
    apply colimit.hom_ext
    intro a
    rw [Category.assoc, matchingMap_π, Category.assoc, limMap_π]
    change colimit.ι (c.s.latchDiag c.j c.hpred) a ≫ lYsToZ c ≫ Z.map b.obj.hom =
      colimit.ι (c.s.latchDiag c.j c.hpred) a ≫ lmMap c ≫
        limit.π (c.s.matchDiag c.j c.hpred) b ≫ c.s.p b.obj.right _
    rw [← Category.assoc (colimit.ι _ a) (lYsToZ c), lYsToZ, colimit.ι_desc,
      ← Category.assoc (lmMap c), ← Category.assoc (colimit.ι _ a), lmMap_ι_π,
      Category.assoc, ← Z.map_comp, c.s.p_nat])

set_option backward.isDefEq.respectTransparency false in
private noncomputable def gapMap (c : Ctx R f) :
    pushout (latchingMap X R c.j) (colimMap (c.s.latchI c.j c.hpred)) ⟶
      pullback (R.matchingMap Z c.j) (limMap (c.s.matchP c.j c.hpred)) :=
  pushout.desc (leftLeg c) (rightLeg c) (by
    apply pullback.hom_ext
    · apply colimit.hom_ext
      intro a
      rw [Category.assoc, Category.assoc, leftLeg, rightLeg, pullback.lift_fst, pullback.lift_fst,
        latchingMap_ι_assoc, ← Category.assoc, ι_colimMap, Category.assoc]
      change X.map a.obj.hom.hom ≫ f.app c.j =
        c.s.i a.obj.left.obj _ ≫ (colimit.ι (c.s.latchDiag c.j c.hpred) a ≫ lYsToZ c)
      rw [lYsToZ, colimit.ι_desc, ← Category.assoc, c.s.fac, f.naturality]
    · apply colimit.hom_ext
      intro a
      apply limit.hom_ext
      intro b
      rw [Category.assoc (latchingMap X R c.j), Category.assoc (colimMap _),
        Category.assoc (colimit.ι _ a), Category.assoc (colimit.ι _ a),
        leftLeg, rightLeg, pullback.lift_snd, pullback.lift_snd,
        Category.assoc (latchingMap X R c.j), Category.assoc (colimMap _),
        ← Category.assoc (colimit.ι _ a) (latchingMap X R c.j), latchingMap_ι,
        ← Category.assoc (colimit.ι _ a) (colimMap _), ι_colimMap,
        Category.assoc]
      change X.map a.obj.hom.hom ≫ (xToMYs c ≫ limit.π (c.s.matchDiag c.j c.hpred) b) =
        c.s.i a.obj.left.obj _ ≫
          (colimit.ι (c.s.latchDiag c.j c.hpred) a ≫ lmMap c ≫
            limit.π (c.s.matchDiag c.j c.hpred) b)
      rw [xToMYs, limit.lift_π, lmMap_ι_π, ← Category.assoc, ← X.map_comp, c.s.i_nat])

private structure ExtCtx (R : ReedyCategory J) {X Z : J ⥤ A} (f : X ⟶ Z)
    (LClass RClass : MorphismProperty A) extends Ctx R f where
  facData : LClass.MapFactorizationData RClass (gapMap toCtx)

variable {LClass RClass : MorphismProperty A}

private theorem stageExt (e : ExtCtx R f LClass RClass) : R.StageExtension e.s.dom e.j :=
  ctxStageExt e.toCtx

set_option backward.isDefEq.respectTransparency false in
private noncomputable def lmFact (e : ExtCtx R f LClass RClass) :
    R.LatchingMatchingFactorization (j := e.j) e.s.toFunctor where
  obj := e.facData.Z
  incoming := (isoL e.toCtx).inv ≫ pushout.inr _ _ ≫ e.facData.i
  outgoing := e.facData.p ≫ pullback.snd _ _ ≫ (isoM e.toCtx).hom
  fac := by
    apply (cancel_epi (isoL e.toCtx).hom).1
    apply (cancel_mono (isoM e.toCtx).inv).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc e.facData.i e.facData.p, e.facData.fac]
    simp only [gapMap, pushout.inr_desc_assoc, rightLeg, pullback.lift_snd,
      Iso.hom_inv_id, Category.comp_id, lmMap]

private noncomputable def stageDiag (e : ExtCtx R f LClass RClass) :
    StageDiagram (j := e.j) e.s.toFunctor :=
  R.diagramOfLatchingMatchingFactorization (stageExt e) e.s.toFunctor (lmFact e)

private def dom' (c : Ctx R f) : ObjectProperty J := fun x ↦ c.s.dom x ∨ x = c.j

private noncomputable def toOpt (c : Ctx R f) (x : J) (hx : dom' c x) :
    Option c.s.dom.FullSubcategory := by
  classical
  exact if h : x = c.j then none else some ⟨x, hx.resolve_right h⟩

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A] in
private theorem toOpt_old (c : Ctx R f) (x : J) (hx : c.s.dom x) :
    toOpt c x (Or.inl hx) = some ⟨x, hx⟩ := by
  classical
  have h : x ≠ c.j := fun eq ↦ c.hj (eq ▸ hx)
  dsimp only [toOpt]
  rw [dite_eq_right h]

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A] in
private theorem toOpt_j (c : Ctx R f) : toOpt c c.j (Or.inr rfl) = none := by
  classical
  dsimp only [toOpt]
  rw [dite_eq_left rfl]

omit [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A] in
private theorem stageObj_toOpt (c : Ctx R f) (x : J) (hx : dom' c x) :
    stageObject c.s.dom c.j (toOpt c x hx) = x := by
  rcases hx with hx | rfl
  · rw [toOpt_old c x hx]; rfl
  · rw [toOpt_j]; rfl

private noncomputable def obj' (e : ExtCtx R f LClass RClass) (x : J) (hx : dom' e.toCtx x) : A :=
  diagramObject e.s.toFunctor (stageDiag e).obj (toOpt e.toCtx x hx)

private theorem obj'_old (e : ExtCtx R f LClass RClass) (x : J) (hx : e.s.dom x) :
    obj' e x (Or.inl hx) = e.s.obj x hx := by
  change diagramObject e.s.toFunctor _ (toOpt e.toCtx x (Or.inl hx)) = _
  rw [toOpt_old e.toCtx x hx]; rfl

private theorem obj'_j (e : ExtCtx R f LClass RClass) :
    obj' e e.j (Or.inr rfl) = e.facData.Z := by
  change diagramObject e.s.toFunctor _ (toOpt e.toCtx e.j (Or.inr rfl)) = _
  rw [toOpt_j]
  exact R.diagramOfLatchingMatchingFactorization_obj (stageExt e) e.s.toFunctor (lmFact e)

private noncomputable def map' (e : ExtCtx R f LClass RClass) {x y : J} (u : x ⟶ y)
    (hx : dom' e.toCtx x) (hy : dom' e.toCtx y) :
    obj' e x hx ⟶ obj' e y hy :=
  (stageDiag e).map (a := toOpt e.toCtx x hx) (b := toOpt e.toCtx y hy)
    (eqToHom (stageObj_toOpt e.toCtx x hx) ≫ u ≫ eqToHom (stageObj_toOpt e.toCtx y hy).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem map'_eq_of_toOpt (e : ExtCtx R f LClass RClass) {x y : J} (u : x ⟶ y)
    (hx : dom' e.toCtx x) (hy : dom' e.toCtx y)
    {ox oy : Option e.s.dom.FullSubcategory}
    (hox : toOpt e.toCtx x hx = ox) (hoy : toOpt e.toCtx y hy = oy) :
    map' e u hx hy =
      eqToHom (by rw [obj', hox]) ≫
        (stageDiag e).map (a := ox) (b := oy)
          (eqToHom (by rw [← hox, stageObj_toOpt]) ≫ u ≫
            eqToHom (by rw [← hoy, stageObj_toOpt])) ≫
        eqToHom (by rw [obj', hoy]) := by
  subst hox; subst hoy
  dsimp only [map', obj']
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem map'_old (e : ExtCtx R f LClass RClass) {x y : J} (u : x ⟶ y)
    (hx : e.s.dom x) (hy : e.s.dom y) :
    eqToHom (obj'_old e x hx).symm ≫ map' e u (Or.inl hx) (Or.inl hy) ≫ eqToHom (obj'_old e y hy) =
      e.s.map u hx hy := by
  rw [map'_eq_of_toOpt e u _ _ (toOpt_old e.toCtx x hx) (toOpt_old e.toCtx y hy)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  exact (stageDiag e).map_earlier (ObjectProperty.homMk (P := e.s.dom) (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩) u)

set_option backward.isDefEq.respectTransparency false in
private theorem map'_in_right (e : ExtCtx R f LClass RClass) {x : J} (hx : e.s.dom x)
    (r : x ⟶ e.j) (hr : R.right r) :
    map' e r (Or.inl hx) (Or.inr rfl) =
      eqToHom (obj'_old e x hx) ≫
        colimit.ι (e.s.latchDiag e.j e.hpred) ⟨Over.mk ⟨r, hr⟩, fun eq ↦ e.hj (eq ▸ hx)⟩ ≫
        pushout.inr _ _ ≫ e.facData.i ≫ eqToHom (obj'_j e).symm := by
  rw [map'_eq_of_toOpt e r _ _ (toOpt_old e.toCtx x hx) (toOpt_j e.toCtx)]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let a : (R.latchingObjects e.j).FullSubcategory := ⟨Over.mk ⟨r, hr⟩, fun eq ↦ e.hj (eq ▸ hx)⟩
  have hD := R.diagramOfLatchingMatchingFactorization_latching (stageExt e)
    e.s.toFunctor (lmFact e) ((stageLatchEquiv R e.hpred e.hj).functor.obj a)
  apply (cancel_epi (eqToHom (obj'_old e x hx).symm)).1
  apply (cancel_mono (eqToHom (obj'_j e))).1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  change (R.diagramOfLatchingMatchingFactorization (stageExt e) e.s.toFunctor (lmFact e)).map
        (a := some ((stageLatchEquiv R e.hpred e.hj).functor.obj a).obj.left) (b := none)
        ((stageLatchEquiv R e.hpred e.hj).functor.obj a).obj.hom ≫
      eqToHom (R.diagramOfLatchingMatchingFactorization_obj (stageExt e) e.s.toFunctor (lmFact e)) =
    colimit.ι (e.s.latchDiag e.j e.hpred) a ≫ pushout.inr _ _ ≫ e.facData.i
  rw [hD]
  change colimit.ι (R.latchingDiagram (j := e.j) e.s.toFunctor) _ ≫
      (isoL e.toCtx).inv ≫ pushout.inr _ _ ≫ e.facData.i = _
  rw [← isoL_ι e.toCtx a, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem map'_out_left (e : ExtCtx R f LClass RClass) {y : J} (hy : e.s.dom y)
    (l : e.j ⟶ y) (hl : R.left l) :
    map' e l (Or.inr rfl) (Or.inl hy) =
      eqToHom (obj'_j e) ≫ e.facData.p ≫ pullback.snd _ _ ≫
        limit.π (e.s.matchDiag e.j e.hpred) ⟨Under.mk l, hl, fun eq ↦ e.hj (eq ▸ hy)⟩ ≫
        eqToHom (obj'_old e y hy).symm := by
  rw [map'_eq_of_toOpt e l _ _ (toOpt_j e.toCtx) (toOpt_old e.toCtx y hy)]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let b : R.MatchingIndex e.j := ⟨Under.mk l, hl, fun eq ↦ e.hj (eq ▸ hy)⟩
  have hD := R.diagramOfLatchingMatchingFactorization_matching (stageExt e)
    e.s.toFunctor (lmFact e) ((stageMatchEquiv R e.hpred e.hj).functor.obj b)
  apply (cancel_epi (eqToHom (obj'_j e).symm)).1
  apply (cancel_mono (eqToHom (obj'_old e y hy))).1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  change eqToHom (R.diagramOfLatchingMatchingFactorization_obj (stageExt e) e.s.toFunctor (lmFact e)).symm ≫
      (R.diagramOfLatchingMatchingFactorization (stageExt e) e.s.toFunctor (lmFact e)).map
        (a := none) (b := some ((stageMatchEquiv R e.hpred e.hj).functor.obj b).obj.right)
        ((stageMatchEquiv R e.hpred e.hj).functor.obj b).obj.hom =
    e.facData.p ≫ pullback.snd _ _ ≫ limit.π (e.s.matchDiag e.j e.hpred) b
  rw [hD]
  dsimp only [lmFact]
  rw [Category.assoc, Category.assoc, isoM_hom_π e.toCtx b]

private noncomputable def ij (e : ExtCtx R f LClass RClass) :
    X.obj e.j ⟶ obj' e e.j (Or.inr rfl) :=
  pushout.inl _ _ ≫ e.facData.i ≫ eqToHom (obj'_j e).symm

private noncomputable def pj (e : ExtCtx R f LClass RClass) :
    obj' e e.j (Or.inr rfl) ⟶ Z.obj e.j :=
  eqToHom (obj'_j e) ≫ e.facData.p ≫ pullback.fst _ _

private noncomputable def i' (e : ExtCtx R f LClass RClass) (x : J) (hx : dom' e.toCtx x) :
    X.obj x ⟶ obj' e x hx := by
  classical
  exact if h : x = e.j then
    eqToHom (congrArg X.obj h) ≫ ij e ≫ eqToHom (by subst h; rfl)
  else
    e.s.i x (hx.resolve_right h) ≫ eqToHom (obj'_old e x (hx.resolve_right h)).symm

private noncomputable def p' (e : ExtCtx R f LClass RClass) (x : J) (hx : dom' e.toCtx x) :
    obj' e x hx ⟶ Z.obj x := by
  classical
  exact if h : x = e.j then
    eqToHom (by subst h; rfl) ≫ pj e ≫ eqToHom (congrArg Z.obj h.symm)
  else
    eqToHom (obj'_old e x (hx.resolve_right h)) ≫ e.s.p x (hx.resolve_right h)

private theorem i'_old (e : ExtCtx R f LClass RClass) (x : J) (hx : e.s.dom x) :
    i' e x (Or.inl hx) = e.s.i x hx ≫ eqToHom (obj'_old e x hx).symm := by
  classical
  have h : x ≠ e.j := fun eq ↦ e.hj (eq ▸ hx)
  dsimp only [i']
  rw [dite_eq_right h]

private theorem i'_j (e : ExtCtx R f LClass RClass) : i' e e.j (Or.inr rfl) = ij e := by
  classical
  dsimp only [i']
  rw [dite_eq_left rfl]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem p'_old (e : ExtCtx R f LClass RClass) (x : J) (hx : e.s.dom x) :
    p' e x (Or.inl hx) = eqToHom (obj'_old e x hx) ≫ e.s.p x hx := by
  classical
  have h : x ≠ e.j := fun eq ↦ e.hj (eq ▸ hx)
  dsimp only [p']
  rw [dite_eq_right h]

private theorem p'_j (e : ExtCtx R f LClass RClass) : p' e e.j (Or.inr rfl) = pj e := by
  classical
  dsimp only [p']
  rw [dite_eq_left rfl]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem map'_id (e : ExtCtx R f LClass RClass) (x : J) (hx : dom' e.toCtx x) :
    map' e (𝟙 x) hx hx = 𝟙 _ := by
  dsimp only [map']
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  exact (stageDiag e).map_id (toOpt e.toCtx x hx)

set_option backward.isDefEq.respectTransparency false in
private theorem map'_comp (e : ExtCtx R f LClass RClass) {x y z : J} (u : x ⟶ y) (v : y ⟶ z)
    (hx : dom' e.toCtx x) (hy : dom' e.toCtx y) (hz : dom' e.toCtx z) :
    map' e (u ≫ v) hx hz = map' e u hx hy ≫ map' e v hy hz := by
  dsimp only [map', obj']
  rw [← (stageDiag e).map_comp]
  congr 1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem i'_nat (e : ExtCtx R f LClass RClass) {x y : J} (u : x ⟶ y)
    (hx : dom' e.toCtx x) (hy : dom' e.toCtx y) :
    X.map u ≫ i' e y hy = i' e x hx ≫ map' e u hx hy := by
  have i_old {a b : J} (v : a ⟶ b) (ha : e.s.dom a) (hb : e.s.dom b) :
      X.map v ≫ i' e b (Or.inl hb) = i' e a (Or.inl ha) ≫ map' e v (Or.inl ha) (Or.inl hb) := by
    rw [i'_old e b hb, i'_old e a ha]
    apply (cancel_mono (eqToHom (obj'_old e b hb))).1
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [map'_old, e.s.i_nat v ha hb]
  have i_in_right {a : J} (ha : e.s.dom a) (r : a ⟶ e.j) (hr : R.right r) :
      X.map r ≫ ij e = i' e a (Or.inl ha) ≫ map' e r (Or.inl ha) (Or.inr rfl) := by
    rw [i'_old e a ha, map'_in_right e ha r hr]
    simp only [ij, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    let k : (R.latchingObjects e.j).FullSubcategory := ⟨Over.mk ⟨r, hr⟩, fun eq ↦ e.hj (eq ▸ ha)⟩
    have h1 : X.map r ≫ pushout.inl (latchingMap X R e.j) (colimMap (e.s.latchI e.j e.hpred)) =
        e.s.i a ha ≫ colimit.ι (e.s.latchDiag e.j e.hpred) k ≫ pushout.inr _ _ := by
      change X.map k.obj.hom.hom ≫ _ = _
      rw [← latchingMap_ι X R e.j k, Category.assoc, pushout.condition, ← Category.assoc,
        ι_colimMap, Category.assoc]
      rfl
    rw [← Category.assoc, ← Category.assoc, h1]
    simp only [Category.assoc]
    rfl
  have i_out_left {b : J} (hb : e.s.dom b) (l : e.j ⟶ b) (hl : R.left l) :
      X.map l ≫ i' e b (Or.inl hb) = ij e ≫ map' e l (Or.inr rfl) (Or.inl hb) := by
    rw [i'_old e b hb, map'_out_left e hb l hl]
    simp only [ij, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc e.facData.i e.facData.p, e.facData.fac]
    simp only [gapMap, pushout.inl_desc_assoc, leftLeg, pullback.lift_snd_assoc]
    let k : R.MatchingIndex e.j := ⟨Under.mk l, hl, fun eq ↦ e.hj (eq ▸ hb)⟩
    change X.map l ≫ e.s.i b hb ≫ eqToHom (obj'_old e b hb).symm =
      xToMYs e.toCtx ≫ limit.π (e.s.matchDiag e.j e.hpred) k ≫ eqToHom (obj'_old e b hb).symm
    rw [← Category.assoc (xToMYs e.toCtx), xToMYs, limit.lift_π, Category.assoc]
    rfl
  obtain ⟨hfacIn, hfacOut, hfacEndo⟩ :=
    factor_middle_dom e.hEndo (fun {_ _} ↦ e.s.lower) e.hpred e.hj
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · exact i_old u hx hy
  · rw [i'_j]
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
    have hm := hfacIn hx d
    rw [← d.fac, X.map_comp, map'_comp e d.i d.p (Or.inl hx) (Or.inl hm) (Or.inr rfl),
      Category.assoc, i_in_right hm d.p d.hp, ← Category.assoc, i_old d.i hx hm, Category.assoc]
  · rw [i'_j]
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
    have hm := hfacOut hy d
    rw [← d.fac, X.map_comp, map'_comp e d.i d.p (Or.inr rfl) (Or.inl hm) (Or.inl hy),
      Category.assoc, i_old d.p hm hy, ← Category.assoc, i_out_left hm d.i d.hi, Category.assoc]
  · rw [i'_j]
    by_cases hu : u = 𝟙 e.j
    · subst hu; rw [X.map_id, map'_id, Category.id_comp, Category.comp_id]
    · obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
      have hm := hfacEndo hu d
      rw [← d.fac, X.map_comp, map'_comp e d.i d.p (Or.inr rfl) (Or.inl hm) (Or.inr rfl),
        Category.assoc, i_in_right hm d.p d.hp, ← Category.assoc, i_out_left hm d.i d.hi,
        Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem p'_nat (e : ExtCtx R f LClass RClass) {x y : J} (u : x ⟶ y)
    (hx : dom' e.toCtx x) (hy : dom' e.toCtx y) :
    map' e u hx hy ≫ p' e y hy = p' e x hx ≫ Z.map u := by
  have p_old {a b : J} (v : a ⟶ b) (ha : e.s.dom a) (hb : e.s.dom b) :
      map' e v (Or.inl ha) (Or.inl hb) ≫ p' e b (Or.inl hb) = p' e a (Or.inl ha) ≫ Z.map v := by
    rw [p'_old e b hb, p'_old e a ha]
    apply (cancel_epi (eqToHom (obj'_old e a ha).symm)).1
    rw [← Category.assoc (map' e v _ _), ← Category.assoc (eqToHom _), map'_old e v ha hb]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact e.s.p_nat v ha hb
  have p_in_right {a : J} (ha : e.s.dom a) (r : a ⟶ e.j) (hr : R.right r) :
      map' e r (Or.inl ha) (Or.inr rfl) ≫ pj e = p' e a (Or.inl ha) ≫ Z.map r := by
    rw [p'_old e a ha, map'_in_right e ha r hr]
    simp only [pj, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc e.facData.i e.facData.p, e.facData.fac]
    simp only [gapMap, pushout.inr_desc_assoc, rightLeg, pullback.lift_fst]
    let k : (R.latchingObjects e.j).FullSubcategory := ⟨Over.mk ⟨r, hr⟩, fun eq ↦ e.hj (eq ▸ ha)⟩
    change eqToHom _ ≫ (colimit.ι (e.s.latchDiag e.j e.hpred) k ≫ lYsToZ e.toCtx) = _
    rw [lYsToZ, colimit.ι_desc]
    rfl
  have p_out_left {b : J} (hb : e.s.dom b) (l : e.j ⟶ b) (hl : R.left l) :
      map' e l (Or.inr rfl) (Or.inl hb) ≫ p' e b (Or.inl hb) = pj e ≫ Z.map l := by
    rw [p'_old e b hb, map'_out_left e hb l hl]
    simp only [pj, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    let k : R.MatchingIndex e.j := ⟨Under.mk l, hl, fun eq ↦ e.hj (eq ▸ hb)⟩
    have h1 : pullback.snd (R.matchingMap Z e.j) (limMap (e.s.matchP e.j e.hpred)) ≫
        limit.π (e.s.matchDiag e.j e.hpred) k ≫ e.s.p b hb =
        pullback.fst (R.matchingMap Z e.j) (limMap (e.s.matchP e.j e.hpred)) ≫ Z.map l := by
      change pullback.snd _ _ ≫ limit.π (e.s.matchDiag e.j e.hpred) k ≫
          (e.s.matchP e.j e.hpred).app k = _
      rw [← limMap_π, ← Category.assoc, ← pullback.condition, Category.assoc, matchingMap_π]
      rfl
    rw [h1]
  obtain ⟨hfacIn, hfacOut, hfacEndo⟩ :=
    factor_middle_dom e.hEndo (fun {_ _} ↦ e.s.lower) e.hpred e.hj
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · exact p_old u hx hy
  · rw [p'_j]
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
    have hm := hfacIn hx d
    rw [← d.fac, Z.map_comp, map'_comp e d.i d.p (Or.inl hx) (Or.inl hm) (Or.inr rfl),
      Category.assoc, p_in_right hm d.p d.hp, ← Category.assoc, p_old d.i hx hm, Category.assoc]
  · rw [p'_j]
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
    have hm := hfacOut hy d
    rw [← d.fac, Z.map_comp, map'_comp e d.i d.p (Or.inr rfl) (Or.inl hm) (Or.inl hy),
      Category.assoc, p_old d.p hm hy, ← Category.assoc, p_out_left hm d.i d.hi, Category.assoc]
  · rw [p'_j]
    by_cases hu : u = 𝟙 e.j
    · subst hu; rw [Z.map_id, map'_id, Category.id_comp, Category.comp_id]
    · obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData u
      have hm := hfacEndo hu d
      rw [← d.fac, Z.map_comp, map'_comp e d.i d.p (Or.inr rfl) (Or.inl hm) (Or.inr rfl),
        Category.assoc, p_in_right hm d.p d.hp, ← Category.assoc, p_out_left hm d.i d.hi,
        Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem fac' (e : ExtCtx R f LClass RClass) (x : J) (hx : dom' e.toCtx x) :
    i' e x hx ≫ p' e x hx = f.app x := by
  rcases hx with hx | rfl
  · rw [i'_old e x hx, p'_old e x hx]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact e.s.fac x hx
  · rw [i'_j, p'_j]
    simp only [ij, pj, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc e.facData.i e.facData.p, e.facData.fac]
    simp only [gapMap, pushout.inl_desc_assoc, leftLeg, pullback.lift_fst]

private noncomputable def tData (e : ExtCtx R f LClass RClass) : PartialFactorizationData R f where
  dom := dom' e.toCtx
  lower := fun {_ _} hstep hy ↦ by
    rcases hy with hy | rfl
    · exact Or.inl (e.s.lower hstep hy)
    · exact Or.inl (e.hpred hstep)
  obj := obj' e
  map := map' e
  map_id := map'_id e
  map_comp := map'_comp e
  i := i' e
  p := p' e
  i_nat := i'_nat e
  p_nat := p'_nat e
  fac := fac' e

set_option backward.isDefEq.respectTransparency false in
private theorem tData_extends (e : ExtCtx R f LClass RClass) :
    e.s.Extends (tData e) where
  hsub _ hx := Or.inl hx
  hobj x hx := (obj'_old e x hx).symm
  hmap {_ _} u hx hy := by
    have hm := map'_old e u hx hy
    apply (cancel_epi (eqToHom (obj'_old e _ hx).symm)).1
    apply (cancel_mono (eqToHom (obj'_old e _ hy))).1
    simpa only [tData, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hm.symm
  hi x hx := (i'_old e x hx).symm
  hp x hx := (p'_old e x hx).symm

set_option backward.isDefEq.respectTransparency false in
private noncomputable def relLatchIsoAtJ (e : ExtCtx R f LClass RClass) :
    Arrow.mk e.facData.i ≅ Arrow.mk ((tData e).localRelLatch e.j (Or.inr rfl)) := by
  let t := tData e
  let natIso : e.s.latchDiag e.j e.hpred ≅ t.latchDiag e.j (fun _ h ↦ t.lower h (Or.inr rfl)) :=
    NatIso.ofComponents (fun a ↦ eqToIso (obj'_old e a.obj.left.obj _).symm) (by
      intro a b u
      change e.s.map u.hom.left.hom _ _ ≫ eqToHom (obj'_old e _ _).symm =
        eqToHom (obj'_old e _ _).symm ≫ map' e u.hom.left.hom _ _
      rw [← map'_old e u.hom.left.hom _ _, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id])
  let colimIso := HasColimit.isoOfNatIso natIso
  have hL : colimMap (e.s.latchI e.j e.hpred) ≫ colimIso.hom =
      colimMap (t.latchI e.j (fun _ h ↦ t.lower h (Or.inr rfl))) := by
    apply colimit.hom_ext
    intro a
    rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap]
    change e.s.i a.obj.left.obj _ ≫ (colimit.ι (e.s.latchDiag e.j e.hpred) a ≫ colimIso.hom) =
      i' e a.obj.left.obj _ ≫ colimit.ι (t.latchDiag e.j (fun _ h ↦ t.lower h (Or.inr rfl))) a
    have ha : e.s.dom a.obj.left.obj :=
      e.hpred (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)
    rw [HasColimit.ι_isoOfNatIso_hom, ← Category.assoc, i'_old e a.obj.left.obj ha]
    rfl
  let pushIso := asIso (pushout.map (latchingMap X R e.j) (colimMap (e.s.latchI e.j e.hpred))
    (latchingMap X R e.j) (colimMap (t.latchI e.j (fun _ h ↦ t.lower h (Or.inr rfl))))
    (𝟙 (X.obj e.j)) colimIso.hom (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id])
    (by simpa only [Category.id_comp] using hL))
  refine Arrow.isoMk pushIso (eqToIso (obj'_j e).symm) ?_
  apply pushout.hom_ext
  · simp only [pushIso, asIso_hom, Arrow.mk_hom, pushout.inl_desc_assoc, Category.id_comp,
      PartialFactorizationData.localRelLatch, pushout.inl_desc, eqToIso.hom]
    change i' e e.j (Or.inr rfl) = ij e
    exact i'_j e
  · simp only [pushIso, asIso_hom, Arrow.mk_hom, pushout.inr_desc_assoc,
      PartialFactorizationData.localRelLatch, eqToIso.hom]
    apply colimit.hom_ext
    intro a
    rw [Category.assoc colimIso.hom, pushout.inr_desc, HasColimit.ι_isoOfNatIso_hom_assoc]
    change eqToHom (obj'_old e a.obj.left.obj _).symm ≫
        (colimit.ι (t.latchDiag e.j (fun _ h ↦ t.lower h (Or.inr rfl))) a ≫
          t.latchMap e.j (Or.inr rfl)) =
      colimit.ι (e.s.latchDiag e.j e.hpred) a ≫ pushout.inr _ _ ≫ e.facData.i ≫
        eqToHom (obj'_j e).symm
    rw [PartialFactorizationData.latchMap, colimit.ι_desc]
    have ha : e.s.dom a.obj.left.obj :=
      e.hpred (reedyStep_iff.2 ⟨a.property, Or.inl ⟨a.obj.hom.hom, a.obj.hom.property⟩⟩)
    change eqToHom (obj'_old e a.obj.left.obj ha).symm ≫
        map' e a.obj.hom.hom (Or.inl ha) (Or.inr rfl) = _
    rw [map'_in_right e ha a.obj.hom.hom a.obj.hom.property,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rcases a with ⟨⟨l, r, h⟩, p⟩
    cases r
    rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def relMatchIsoAtJ (e : ExtCtx R f LClass RClass) :
    Arrow.mk e.facData.p ≅ Arrow.mk ((tData e).localRelMatch e.j (Or.inr rfl)) := by
  let t := tData e
  let natIso : e.s.matchDiag e.j e.hpred ≅ t.matchDiag e.j (fun _ h ↦ t.lower h (Or.inr rfl)) :=
    NatIso.ofComponents (fun b ↦ eqToIso (obj'_old e b.obj.right _).symm) (by
      intro a b u
      change e.s.map u.hom.right _ _ ≫ eqToHom (obj'_old e _ _).symm =
        eqToHom (obj'_old e _ _).symm ≫ map' e u.hom.right _ _
      rw [← map'_old e u.hom.right _ _, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id])
  let limIso := HasLimit.isoOfNatIso natIso
  have hM : limIso.hom ≫ limMap (t.matchP e.j (fun _ h ↦ t.lower h (Or.inr rfl))) =
      limMap (e.s.matchP e.j e.hpred) := by
    apply limit.hom_ext
    intro b
    rw [Category.assoc, limMap_π, limMap_π, ← Category.assoc]
    change (limIso.hom ≫ limit.π (t.matchDiag e.j (fun _ h ↦ t.lower h (Or.inr rfl))) b) ≫
        p' e b.obj.right _ = _
    rw [HasLimit.isoOfNatIso_hom_π, Category.assoc]
    change limit.π (e.s.matchDiag e.j e.hpred) b ≫ eqToHom (obj'_old e b.obj.right _).symm ≫
        p' e b.obj.right _ = limit.π (e.s.matchDiag e.j e.hpred) b ≫ e.s.p b.obj.right _
    rw [p'_old e b.obj.right _, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let pullIso := asIso (pullback.map (R.matchingMap Z e.j) (limMap (e.s.matchP e.j e.hpred))
    (R.matchingMap Z e.j) (limMap (t.matchP e.j (fun _ h ↦ t.lower h (Or.inr rfl))))
    (𝟙 (Z.obj e.j)) limIso.hom (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id])
    (by simpa only [Category.comp_id] using hM.symm))
  refine Arrow.isoMk (eqToIso (obj'_j e).symm) pullIso ?_
  apply pullback.hom_ext
  · dsimp only [pullIso, asIso_hom, Arrow.mk_hom, PartialFactorizationData.localRelMatch,
      eqToIso.hom, pullback.map, t]
    rw [Category.assoc (eqToHom _), pullback.lift_fst, Category.assoc e.facData.p,
      pullback.lift_fst, Category.comp_id]
    change eqToHom (obj'_j e).symm ≫ p' e e.j (Or.inr rfl) = _
    rw [p'_j e]
    simp only [pj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · dsimp only [pullIso, asIso_hom, Arrow.mk_hom, PartialFactorizationData.localRelMatch,
      eqToIso.hom, pullback.map, t]
    rw [Category.assoc (eqToHom _), pullback.lift_snd, Category.assoc e.facData.p,
      pullback.lift_snd]
    apply limit.hom_ext
    intro b
    rw [Category.assoc, Category.assoc, Category.assoc (pullback.snd _ _),
      HasLimit.isoOfNatIso_hom_π]
    change eqToHom (obj'_j e).symm ≫
        ((tData e).matchMap e.j (Or.inr rfl) ≫
          limit.π ((tData e).matchDiag e.j (fun _ h ↦ (tData e).lower h (Or.inr rfl))) b) =
      e.facData.p ≫ pullback.snd _ _ ≫ limit.π (e.s.matchDiag e.j e.hpred) b ≫
        eqToHom (obj'_old e b.obj.right _).symm
    rw [PartialFactorizationData.matchMap, limit.lift_π]
    have hb : e.s.dom b.obj.right :=
      e.hpred (reedyStep_iff.2 ⟨b.property.2, Or.inr ⟨b.obj.hom, b.property.1⟩⟩)
    change eqToHom (obj'_j e).symm ≫
        map' e b.obj.hom (Or.inr rfl) (Or.inl hb) = _
    rw [map'_out_left e hb b.obj.hom b.property.1,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rcases b with ⟨⟨l, r, h⟩, p⟩
    cases l
    rfl

end StageStep

/-- General Reedy factorization: if `(LClass, RClass)` is a factorization system of iso-respecting
classes in `A`, then every natural transformation in `J ⥤ A` factors into a map whose relative
latching maps lie in `LClass` followed by a map whose relative matching maps lie in `RClass`. -/
private theorem exists_reedyFactorization (R : ReedyCategory J)
    (hEndo : R.HasTrivialEndomorphisms)
    {LClass RClass : MorphismProperty A}
    [LClass.RespectsIso] [RClass.RespectsIso]
    (hFac : LClass.HasFactorization RClass)
    {X Z : J ⥤ A} (f : X ⟶ Z) :
    ∃ (Y : J ⥤ A) (i : X ⟶ Y) (p : Y ⟶ Z),
      i ≫ p = f ∧
      (∀ j : J, LClass (relativeLatchingMap i R j)) ∧
      (∀ j : J, RClass (R.relativeMatchingMap p j)) := by
  classical
  obtain ⟨s, hmax⟩ := exists_maximal_partialFactorization R f (LClass := LClass) (RClass := RClass)
  have all : ∀ x : J, s.dom x := by
    intro x0
    by_contra hx0
    obtain ⟨j, hj, hmin⟩ := R.wellFounded_step.has_min {x | ¬ s.dom x} ⟨x0, hx0⟩
    have hpred : ∀ ⦃x : J⦄, reedyStep R.left R.right x j → s.dom x := by
      intro x hstep
      by_contra hxn
      exact hmin x hxn hstep
    let c : StageStep.Ctx R f := ⟨s.toPartialFactorizationData, j, hpred, hj, hEndo⟩
    obtain ⟨facData⟩ := hFac.nonempty_mapFactorizationData (StageStep.gapMap c)
    let e : StageStep.ExtCtx R f LClass RClass := ⟨c, facData⟩
    have hExt := StageStep.tData_extends e
    let t : PartialFactorization R f LClass RClass :=
      { toPartialFactorizationData := StageStep.tData e
        local_left := fun x hx ↦ by
          by_cases h : e.s.dom x
          · exact (LClass.arrow_mk_iso_iff (PartialFactorizationData.localRelLatchIso hExt x h)).1
              (s.local_left x h)
          · have hx' : x = e.j := hx.resolve_left h
            subst hx'
            exact (LClass.arrow_mk_iso_iff (StageStep.relLatchIsoAtJ e)).1 facData.hi
        local_right := fun x hx ↦ by
          by_cases h : e.s.dom x
          · exact (RClass.arrow_mk_iso_iff (PartialFactorizationData.localRelMatchIso hExt x h)).1
              (s.local_right x h)
          · have hx' : x = e.j := hx.resolve_left h
            subst hx'
            exact (RClass.arrow_mk_iso_iff (StageStep.relMatchIsoAtJ e)).1 facData.hp }
    exact hj (hmax t hExt j (Or.inr rfl))
  -- Globalize `s` since `s.dom = ⊤`.
  let Y : J ⥤ A :=
    { obj := fun x ↦ s.obj x (all x)
      map := fun u ↦ s.map u (all _) (all _)
      map_id := fun x ↦ s.map_id x (all x)
      map_comp := fun u v ↦ s.map_comp u v (all _) (all _) (all _) }
  let i : X ⟶ Y :=
    { app := fun x ↦ s.i x (all x)
      naturality := fun _ _ u ↦ s.i_nat u (all _) (all _) }
  let p : Y ⟶ Z :=
    { app := fun x ↦ s.p x (all x)
      naturality := fun _ _ u ↦ s.p_nat u (all _) (all _) }
  refine ⟨Y, i, p, by ext x; exact s.fac x (all x), fun j ↦ ?_, fun j ↦ ?_⟩
  · exact s.local_left j (all j)
  · exact s.local_right j (all j)

/-- Factorization axiom `(WC) + (F)` for the Reedy model structure. -/
theorem hasFactorization_reedyTrivialCofibrations_reedyFibrations
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms) :
    (reedyTrivialCofibrations R A).HasFactorization (reedyFibrations R A) := by
  refine ⟨fun {X Z} f ↦ ?_⟩
  obtain ⟨Y, i, p, fac, hi, hp⟩ :=
    exists_reedyFactorization R hEndo (inferInstance : (trivialCofibrations A).HasFactorization (fibrations A)) f
  exact ⟨⟨Y, i, p, fac, hi, hp⟩⟩

/-- Factorization axiom `(C) + (WF)` for the Reedy model structure. -/
theorem hasFactorization_reedyCofibrations_reedyTrivialFibrations
    (R : ReedyCategory J) (hEndo : R.HasTrivialEndomorphisms) :
    (reedyCofibrations R A).HasFactorization (reedyTrivialFibrations R A) := by
  refine ⟨fun {X Z} f ↦ ?_⟩
  obtain ⟨Y, i, p, fac, hi, hp⟩ :=
    exists_reedyFactorization R hEndo (inferInstance : (cofibrations A).HasFactorization (trivialFibrations A)) f
  exact ⟨⟨Y, i, p, fac, hi, hp⟩⟩

end FactorizationAxioms

section Retracts

variable {A : Type w} [Category.{z} A] [ModelCategory A]

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `relativeLatchingMap` on retracts of natural transformations. -/
private noncomputable def relativeLatchingRetract [HasColimitsOfSize.{v, max u v} A]
    (R : ReedyCategory J) {F G X Y : J ⥤ A} {f : F ⟶ G} {g : X ⟶ Y}
    (h : RetractArrow f g) (j : J) :
    RetractArrow (relativeLatchingMap f R j) (relativeLatchingMap g R j) where
  i :=
    Arrow.homMk
      (pushout.map (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))
        (latchingMap X R j) (rightSieveColimitMap g (R.latchingObjects j))
        (h.i.left.app j) (rightSieveColimitMap h.i.right (R.latchingObjects j))
        (rightSieveColimitMap h.i.left (R.latchingObjects j))
        (latchingSquare h.i.left R j)
        (by
          apply colimit.hom_ext
          intro a
          rw [rightSieveColimitMap_ι_assoc, rightSieveColimitMap_ι_assoc,
            Category.assoc, Category.assoc, rightSieveColimitMap_ι, rightSieveColimitMap_ι,
            ← Category.assoc, ← Category.assoc]
          have hw := NatTrans.congr_app h.i.w a.obj.left.obj
          simp only [NatTrans.comp_app, Arrow.mk_hom] at hw
          rw [hw]
          rfl))
      (h.i.right.app j)
      (by
        apply pushout.hom_ext
        · simp only [Arrow.mk_hom, relativeLatchingMap, Category.assoc, pushout.inl_desc_assoc,
            pushout.inl_desc]
          exact NatTrans.congr_app h.i.w j
        · simp only [Arrow.mk_hom, relativeLatchingMap, Category.assoc, pushout.inr_desc_assoc,
            pushout.inr_desc]
          exact (latchingSquare h.i.right R j).symm)
  r :=
    Arrow.homMk
      (pushout.map (latchingMap X R j) (rightSieveColimitMap g (R.latchingObjects j))
        (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j))
        (h.r.left.app j) (rightSieveColimitMap h.r.right (R.latchingObjects j))
        (rightSieveColimitMap h.r.left (R.latchingObjects j))
        (latchingSquare h.r.left R j)
        (by
          apply colimit.hom_ext
          intro a
          rw [rightSieveColimitMap_ι_assoc, rightSieveColimitMap_ι_assoc,
            Category.assoc, Category.assoc, rightSieveColimitMap_ι, rightSieveColimitMap_ι,
            ← Category.assoc, ← Category.assoc]
          have hw := NatTrans.congr_app h.r.w a.obj.left.obj
          simp only [NatTrans.comp_app, Arrow.mk_hom] at hw
          rw [hw]
          rfl))
      (h.r.right.app j)
      (by
        apply pushout.hom_ext
        · simp only [Arrow.mk_hom, relativeLatchingMap, Category.assoc, pushout.inl_desc_assoc,
            pushout.inl_desc]
          exact NatTrans.congr_app h.r.w j
        · simp only [Arrow.mk_hom, relativeLatchingMap, Category.assoc, pushout.inr_desc_assoc,
            pushout.inr_desc]
          exact (latchingSquare h.r.right R j).symm)
  retract := by
    apply Arrow.hom_ext
    · apply pushout.hom_ext
      · simp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left, Arrow.mk_left, pushout.map,
          Category.assoc, pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
        have hl := NatTrans.congr_app h.retract_left j
        simp only [NatTrans.comp_app, NatTrans.id_app] at hl
        rw [← Category.assoc, hl, Category.id_comp]
      · simp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left, Arrow.mk_left, pushout.map,
          Category.assoc, pushout.inr_desc_assoc, pushout.inr_desc, Category.comp_id]
        have hr : rightSieveColimitMap h.i.right (R.latchingObjects j) ≫
            rightSieveColimitMap h.r.right (R.latchingObjects j) = 𝟙 _ := by
          apply colimit.hom_ext
          intro a
          rw [rightSieveColimitMap_ι_assoc, Category.assoc, rightSieveColimitMap_ι,
            ← Category.assoc, Category.comp_id]
          have hrr := NatTrans.congr_app h.retract_right a.obj.left.obj
          simp only [NatTrans.comp_app, NatTrans.id_app] at hrr
          rw [hrr]
          exact Category.id_comp _
        rw [← Category.assoc, hr]
        exact Category.id_comp _
    · simp only [Arrow.comp_right, Arrow.homMk_right, Arrow.id_right, Arrow.mk_right]
      have hrr := NatTrans.congr_app h.retract_right j
      simpa only [NatTrans.comp_app, NatTrans.id_app] using hrr

theorem reedyCofibrations_isStableUnderRetracts [HasColimitsOfSize.{v, max u v} A]
    (R : ReedyCategory J) : (reedyCofibrations R A).IsStableUnderRetracts where
  of_retract h hg j := (cofibrations A).of_retract (relativeLatchingRetract R h j) (hg j)

theorem reedyFibrations_isStableUnderRetracts [HasLimitsOfSize.{v, max u v} A]
    (R : ReedyCategory J) : (reedyFibrations R A).IsStableUnderRetracts where
  of_retract {F G X Y f g} h hg := by
    rw [reedyFibrations_iff_op] at hg ⊢
    let hop : RetractArrow (NatTrans.op f) (NatTrans.op g) :=
      { i := Arrow.homMk (NatTrans.op h.r.right) (NatTrans.op h.r.left)
          (by ext j; exact (NatTrans.congr_app h.r.w j.unop).symm)
        r := Arrow.homMk (NatTrans.op h.i.right) (NatTrans.op h.i.left)
          (by ext j; exact (NatTrans.congr_app h.i.w j.unop).symm)
        retract := by
          apply Arrow.hom_ext
          · ext j
            exact NatTrans.congr_app h.retract_right j.unop
          · ext j
            exact NatTrans.congr_app h.retract_left j.unop }
    exact (reedyCofibrations_isStableUnderRetracts R.op).of_retract hop hg

theorem diagramWeakEquivalences_isStableUnderRetracts :
    (diagramWeakEquivalences J A).IsStableUnderRetracts where
  of_retract h hg j :=
    (weakEquivalences A).of_retract (h.map ((evaluation J A).obj j)) (hg j)

theorem diagramWeakEquivalences_hasTwoOutOfThreeProperty :
    (diagramWeakEquivalences J A).HasTwoOutOfThreeProperty where
  of_precomp f g hf hfg j :=
    (weakEquivalences A).of_precomp (f.app j) (g.app j) (hf j) (hfg j)
  of_postcomp f g hg hfg j :=
    (weakEquivalences A).of_postcomp (f.app j) (g.app j) (hg j) (hfg j)
  comp_mem f g hf hg j :=
    (weakEquivalences A).comp_mem (f.app j) (g.app j) (hf j) (hg j)

end Retracts

section ModelStructure

variable {A : Type w} [Category.{z} A] [ModelCategory A]
variable [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]

/-- The Reedy `CategoryWithCofibrations` on `J ⥤ A`. -/
abbrev reedyCategoryWithCofibrations (R : ReedyCategory J) (A : Type w) [Category.{z} A]
    [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] :
    CategoryWithCofibrations (J ⥤ A) :=
  ⟨reedyCofibrations R A⟩

/-- The Reedy `CategoryWithFibrations` on `J ⥤ A`. -/
abbrev reedyCategoryWithFibrations (R : ReedyCategory J) (A : Type w) [Category.{z} A]
    [ModelCategory A] [HasLimitsOfSize.{v, max u v} A] :
    CategoryWithFibrations (J ⥤ A) :=
  ⟨reedyFibrations R A⟩

/-- The objectwise `CategoryWithWeakEquivalences` on `J ⥤ A`. -/
abbrev reedyCategoryWithWeakEquivalences (J : Type u) [Category.{v} J]
    (A : Type w) [Category.{z} A] [ModelCategory A] :
    CategoryWithWeakEquivalences (J ⥤ A) :=
  ⟨diagramWeakEquivalences J A⟩

/-- Corrected HTT Proposition A.2.9.19: the Reedy model category structure on `J ⥤ A`.
Uses the explicit classes `(C)`, `(F)`, `(W)` and requires only the Hub #2852 trivial
endomorphism hypothesis on `R`, with no combinatorial hypothesis on `A`. -/
@[instance_reducible]
def reedyModelCategory (R : ReedyCategory J) (A : Type w) [Category.{z} A]
    [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]
    (hEndo : R.HasTrivialEndomorphisms) :
    letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    ModelCategory (J ⥤ A) :=
  letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  have htrivC : trivialCofibrations (J ⥤ A) = reedyTrivialCofibrations R A := by
    ext F G f
    exact (reedyTrivialCofibrations_iff (R := R) (fun x e he ↦ hEndo.right_eq_id e he) f).symm
  have htrivF : trivialFibrations (J ⥤ A) = reedyTrivialFibrations R A := by
    ext F G f
    exact (reedyTrivialFibrations_iff (R := R) (fun x e he ↦ hEndo.left_eq_id e he) f).symm
  { cm1a := ⟨fun _ ↦ inferInstance⟩
    cm1b := ⟨fun _ ↦ inferInstance⟩
    cm2 := by
      change (diagramWeakEquivalences J A).HasTwoOutOfThreeProperty
      exact diagramWeakEquivalences_hasTwoOutOfThreeProperty (J := J) (A := A)
    cm3a := by
      change (diagramWeakEquivalences J A).IsStableUnderRetracts
      exact diagramWeakEquivalences_isStableUnderRetracts (J := J) (A := A)
    cm3b := by
      change (reedyFibrations R A).IsStableUnderRetracts
      exact reedyFibrations_isStableUnderRetracts (A := A) R
    cm3c := by
      change (reedyCofibrations R A).IsStableUnderRetracts
      exact reedyCofibrations_isStableUnderRetracts (A := A) R
    cm4a := fun i p _ _ _ ↦ by
      have hi : reedyTrivialCofibrations R A i := by
        rw [← htrivC]; exact mem_trivialCofibrations i
      exact hasLiftingProperty_of_reedyTrivialCofibration_reedyFibration hEndo i p hi (mem_fibrations p)
    cm4b := fun i p _ _ _ ↦ by
      have hp : reedyTrivialFibrations R A p := by
        rw [← htrivF]; exact mem_trivialFibrations p
      exact hasLiftingProperty_of_reedyCofibration_reedyTrivialFibration hEndo i p (mem_cofibrations i) hp
    cm5a := by
      rw [htrivC]
      exact hasFactorization_reedyTrivialCofibrations_reedyFibrations R hEndo
    cm5b := by
      rw [htrivF]
      exact hasFactorization_reedyCofibrations_reedyTrivialFibrations R hEndo }

/-- The Reedy model category structure satisfies all five HTT Definition A.2.1.1 axioms
(including limits and colimits of size `{w₁, w₂}` inherited pointwise from `A`). -/
theorem reedyModelCategoryAxioms (R : ReedyCategory J) (A : Type w) [Category.{z} A]
    [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]
    (hEndo : R.HasTrivialEndomorphisms)
    [HasLimitsOfSize.{w₁, w₂} A] [HasColimitsOfSize.{w₁, w₂} A] :
    letI : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
    letI : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
    letI : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
    ModelCategoryAxioms.{max u z, max u v w z, w₁, w₂} (J ⥤ A) := by
  let : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  let : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  let : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  let : ModelCategory (J ⥤ A) := reedyModelCategory R A hEndo
  exact modelCategoryAxioms_of_modelCategory (J ⥤ A)

/-- Corrected HTT Proposition A.2.9.19, existential form: there is a model structure `M` on
`J ⥤ A` whose own cofibrations, fibrations, weak equivalences, trivial cofibrations and
trivial fibrations are characterized by the five printed conditions `(C)`, `(F)`, `(W)`,
`(WC)`, and `(WF)`. -/
theorem exists_reedyModelCategory (R : ReedyCategory J) (A : Type w) [Category.{z} A]
    [ModelCategory A] [HasColimitsOfSize.{v, max u v} A] [HasLimitsOfSize.{v, max u v} A]
    (hEndo : R.HasTrivialEndomorphisms) :
    ∃ M : ModelCategory (J ⥤ A), letI := M
      (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
        Cofibration φ ↔ ∀ j : J, Cofibration (relativeLatchingMap φ R j)) ∧
      (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
        Fibration φ ↔ ∀ j : J, Fibration (R.relativeMatchingMap φ j)) ∧
      (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
        WeakEquivalence φ ↔ ∀ j : J, WeakEquivalence (φ.app j)) ∧
      (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
        trivialCofibrations (J ⥤ A) φ ↔
          ∀ j : J, trivialCofibrations A (relativeLatchingMap φ R j)) ∧
      (∀ ⦃X Y : J ⥤ A⦄ (φ : X ⟶ Y),
        trivialFibrations (J ⥤ A) φ ↔
          ∀ j : J, trivialFibrations A (R.relativeMatchingMap φ j)) := by
  let : CategoryWithCofibrations (J ⥤ A) := reedyCategoryWithCofibrations R A
  let : CategoryWithFibrations (J ⥤ A) := reedyCategoryWithFibrations R A
  let : CategoryWithWeakEquivalences (J ⥤ A) := reedyCategoryWithWeakEquivalences J A
  refine ⟨reedyModelCategory R A hEndo, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y φ
    simp only [cofibration_iff]
    rfl
  · intro X Y φ
    simp only [fibration_iff]
    rfl
  · intro X Y φ
    simp only [weakEquivalence_iff]
    rfl
  · intro X Y φ
    exact (reedyTrivialCofibrations_iff (R := R) (fun x e he ↦ hEndo.right_eq_id e he) φ).symm
  · intro X Y φ
    exact (reedyTrivialFibrations_iff (R := R) (fun x e he ↦ hEndo.left_eq_id e he) φ).symm

end ModelStructure

end HigherToposTheory.ReedyCategory

