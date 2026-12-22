module

public import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Left Quillen bifunctors on product categories

[HTT Definition A.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869)
(April 9, 2017, printed p. 851).

`IsLeftQuillenProductBifunctor` is the source definition for a functor on the product
category, with the pushout-product `i ∧ j` out of the chosen pushout. It agrees with the
curried predicate `IsLeftQuillenBifunctor`, whose axiom ranges over all pushouts.
The curried predicate is symmetric in the two variables and invariant under isomorphism.
Fixing a cofibrant object in one variable preserves weak equivalences between cofibrant
objects, by Ken Brown's lemma.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {D : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} D]

section ProductFunctors

variable [HasPushouts D]

/-- The map `i ∧ j` from the pushout of `F (Y, K)` and `F (X, L)` under `F (X, K)`
to `F (Y, L)`, for a functor on the product category. -/
noncomputable def pushoutProductMap (F : A × B ⥤ D) {X Y : A} {K L : B} (i : X ⟶ Y) (j : K ⟶ L) :
    pushout (F.map (i ×ₘ 𝟙 K)) (F.map (𝟙 X ×ₘ j)) ⟶ F.obj (Y, L) :=
  pushout.desc (F.map (𝟙 Y ×ₘ j)) (F.map (i ×ₘ 𝟙 L)) (by simp [← F.map_comp])

@[reassoc (attr := simp)]
theorem inl_pushoutProductMap (F : A × B ⥤ D) {X Y : A} {K L : B} (i : X ⟶ Y) (j : K ⟶ L) :
    pushout.inl _ _ ≫ pushoutProductMap F i j = F.map (𝟙 Y ×ₘ j) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_pushoutProductMap (F : A × B ⥤ D) {X Y : A} {K L : B} (i : X ⟶ Y) (j : K ⟶ L) :
    pushout.inr _ _ ≫ pushoutProductMap F i j = F.map (i ×ₘ 𝟙 L) :=
  pushout.inr_desc _ _ _

end ProductFunctors

variable [ModelCategory A] [ModelCategory B] [ModelCategory D]

/-- **HTT Definition A.3.1.1**, for a functor on the product category. Small colimits are
those of size `w`. -/
structure IsLeftQuillenProductBifunctor (F : A × B ⥤ D) : Prop where
  /-- The pushout-product of two cofibrations is a cofibration. -/
  cofibration {X Y : A} {K L : B} (i : X ⟶ Y) (j : K ⟶ L) :
    Cofibration i → Cofibration j → Cofibration (pushoutProductMap F i j)
  /-- It is a trivial cofibration if one of the two cofibrations is trivial. -/
  trivialCofibration {X Y : A} {K L : B} (i : X ⟶ Y) (j : K ⟶ L) :
    Cofibration i → Cofibration j → WeakEquivalence i ∨ WeakEquivalence j →
      Cofibration (pushoutProductMap F i j) ∧ WeakEquivalence (pushoutProductMap F i j)
  /-- `F` preserves small colimits in the first variable. -/
  preservesColimits_fst (K : B) : PreservesColimitsOfSize.{w, w} (Prod.sectL A K ⋙ F)
  /-- `F` preserves small colimits in the second variable. -/
  preservesColimits_snd (X : A) : PreservesColimitsOfSize.{w, w} (Prod.sectR X B ⋙ F)

/-- The pushout-product axiom only has to be tested on one pushout for each pair of maps. -/
theorem PushoutProductModelAxiom.of_exists {F : A ⥤ B ⥤ D}
    (h : ∀ ⦃X Y : A⦄ ⦃K L : B⦄ (i : X ⟶ Y) (j : K ⟶ L), Cofibration i → Cofibration j →
      ∃ P : F.PushoutObjObj i j, Cofibration P.ι ∧
        ((WeakEquivalence i ∨ WeakEquivalence j) → trivialCofibrations D P.ι)) :
    PushoutProductModelAxiom F := by
  intro X Y K L i j P hi hj
  obtain ⟨Q, hc, ht⟩ := h i j hi hj
  let e : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := Arrow.mk i) (f₁' := Arrow.mk i)
      (f₂ := Arrow.mk j) Q P (Iso.refl _)
  exact ⟨(cofibration_iff _).2 (((cofibrations D).arrow_mk_iso_iff e).1 ((cofibration_iff _).1 hc)),
    fun hw ↦ ((trivialCofibrations D).arrow_mk_iso_iff e).1 (ht hw)⟩

/-- The pushout-product axiom is invariant under isomorphism of bifunctors. -/
theorem PushoutProductModelAxiom.of_iso {F G : A ⥤ B ⥤ D} (e : F ≅ G)
    (h : PushoutProductModelAxiom F) : PushoutProductModelAxiom G := by
  refine .of_exists fun X Y K L i j hi hj ↦ ?_
  let P := Functor.PushoutObjObj.ofHasPushout F i j
  obtain ⟨hc, ht⟩ := h i j P hi hj
  let a : Arrow.mk P.ι ≅ Arrow.mk (P.ofNatIso e).ι :=
    Arrow.isoMk (Iso.refl _) ((e.app Y).app L) (Category.id_comp (P.ι ≫ (e.hom.app Y).app L))
  exact ⟨P.ofNatIso e,
    (cofibration_iff _).2 (((cofibrations D).arrow_mk_iso_iff a).1 ((cofibration_iff _).1 hc)),
    fun hw ↦ ((trivialCofibrations D).arrow_mk_iso_iff a).1 (ht hw)⟩

/-- Left Quillen bifunctors are invariant under isomorphism. -/
theorem IsLeftQuillenBifunctor.of_iso {F G : A ⥤ B ⥤ D} (e : F ≅ G)
    (h : IsLeftQuillenBifunctor F) : IsLeftQuillenBifunctor G :=
  ⟨fun X ↦ have := h.1 X; preservesColimits_of_natIso (e.app X),
    fun K ↦ have := h.2.1 K
      preservesColimits_of_natIso (F := F.flip.obj K) (((flipFunctor A B D).mapIso e).app K),
    h.2.2.of_iso e⟩

/-- The definition is symmetric in the two variables. -/
theorem isLeftQuillenBifunctor_flip {F : A ⥤ B ⥤ D} :
    IsLeftQuillenBifunctor F.flip ↔ IsLeftQuillenBifunctor F :=
  ⟨fun h ↦ ⟨h.2.1, h.1, pushoutProductModelAxiom_flip.1 h.2.2⟩,
    fun h ↦ ⟨h.2.1, h.1, pushoutProductModelAxiom_flip.2 h.2.2⟩⟩

/-- **HTT Definition A.3.1.1.** The source definition for `F : A × B ⥤ D` agrees with
the predicate on the curried functor, which tests every pushout. -/
theorem isLeftQuillenProductBifunctor_iff (F : A × B ⥤ D) :
    IsLeftQuillenProductBifunctor.{v₃} F ↔ IsLeftQuillenBifunctor (Functor.curry.obj F) := by
  let P {X Y : A} {K L : B} (i : X ⟶ Y) (j : K ⟶ L) : (Functor.curry.obj F).PushoutObjObj i j :=
    { pt := pushout (F.map (i ×ₘ 𝟙 K)) (F.map (𝟙 X ×ₘ j))
      inl := pushout.inl _ _
      inr := pushout.inr _ _
      isPushout := IsPushout.of_hasPushout _ _
      ι := pushoutProductMap F i j
      inl_ι := inl_pushoutProductMap F i j
      inr_ι := inr_pushoutProductMap F i j }
  constructor
  · intro h
    exact ⟨h.preservesColimits_snd, h.preservesColimits_fst, .of_exists fun X Y K L i j hi hj ↦
      ⟨P i j, h.cofibration i j hi hj, fun hw ↦
        (mem_trivialCofibrations_iff _).2 (h.trivialCofibration i j hi hj hw)⟩⟩
  · intro h
    exact {
      cofibration i j hi hj := (h.2.2 i j (P i j) hi hj).1
      trivialCofibration i j hi hj hw :=
        (mem_trivialCofibrations_iff _).1 ((h.2.2 i j (P i j) hi hj).2 hw)
      preservesColimits_fst := h.2.1
      preservesColimits_snd := h.1 }

/-- A curried bifunctor is left Quillen exactly when its uncurried form satisfies the
source definition. -/
theorem isLeftQuillenBifunctor_iff_uncurry (F : A ⥤ B ⥤ D) :
    IsLeftQuillenBifunctor F ↔ IsLeftQuillenProductBifunctor.{v₃} (Functor.uncurry.obj F) := by
  rw [isLeftQuillenProductBifunctor_iff]
  let e : Functor.curry.obj (Functor.uncurry.obj F) ≅ F := Functor.currying.unitIso.symm.app F
  exact ⟨.of_iso e.symm, .of_iso e⟩

namespace IsLeftQuillenBifunctor

variable {F : A ⥤ B ⥤ D} (h : IsLeftQuillenBifunctor F)
include h

/-- Fixing a cofibrant first variable gives a functor that preserves cofibrations and
trivial cofibrations. -/
theorem map_cofibration (X : A) [IsCofibrant X] {K L : B} (j : K ⟶ L) (hj : Cofibration j) :
    Cofibration ((F.obj X).map j) ∧
      (WeakEquivalence j → trivialCofibrations D ((F.obj X).map j)) := by
  have := h.2.1 K
  have := h.2.1 L
  obtain ⟨hc, ht⟩ := h.2.2 (initial.to X) j
    (.ofIsInitialLeft F (initial.to X) j initialIsInitial) inferInstance hj
  exact ⟨hc, fun hw ↦ ht (.inr hw)⟩

/-- Fixing a cofibrant first variable gives a functor that preserves weak equivalences
between cofibrant objects. -/
theorem map_weakEquivalence (X : A) [IsCofibrant X] {K L : B} [IsCofibrant K] [IsCofibrant L]
    (f : K ⟶ L) [WeakEquivalence f] : WeakEquivalence ((F.obj X).map f) := by
  let d : CofibrantBrownFactorization f := Classical.choice inferInstance
  have hi := (mem_trivialCofibrations_iff _).1
    ((h.map_cofibration X d.i ((cofibration_iff _).2 d.hi)).2 inferInstance)
  have hs := (mem_trivialCofibrations_iff _).1
    ((h.map_cofibration X d.s inferInstance).2 inferInstance)
  have := hi.2
  have := hs.2
  have : WeakEquivalence ((F.obj X).map d.p) := weakEquivalence_of_precomp_of_fac (fg := 𝟙 _)
    (f := (F.obj X).map d.s) (by
      rw [← CategoryTheory.Functor.map_comp, d.s_p, CategoryTheory.Functor.map_id])
  rw [← d.fac, CategoryTheory.Functor.map_comp]
  infer_instance

end IsLeftQuillenBifunctor

end HigherToposTheory
