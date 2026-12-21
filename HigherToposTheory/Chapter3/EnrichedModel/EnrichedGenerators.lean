module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
public import HigherToposTheory.Chapter3.EnrichedModel.TensorWordBoundary

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel

universe o v u g

attribute [local instance] enrichedCategory

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

@[instance_reducible] noncomputable def pointEnrichment : EnrichedCategory V PUnit.{o + 1} where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp := by intros; simp
  comp_id := by intros; simp [unitors_equal]
  assoc := by intros; monoidal

noncomputable def point : EnrichedCat.{v, u, o} V :=
  @EnrichedCat.of V _ _ PUnit.{o + 1} (pointEnrichment V)

@[instance_reducible] def emptyEnrichment : EnrichedCategory V PEmpty.{o + 1} where
  Hom x _ := x.elim
  id x := x.elim
  comp x _ _ := x.elim
  id_comp x _ := x.elim
  comp_id x _ := x.elim
  assoc x _ _ _ := x.elim

def empty : EnrichedCat.{v, u, o} V :=
  @EnrichedCat.of V _ _ PEmpty.{o + 1} (emptyEnrichment V)

noncomputable def addObject : empty.{o, v, u} V ⟶ point.{o, v, u} V where
  obj x := x.elim
  map x _ := x.elim
  map_id x := x.elim
  map_comp x _ _ := x.elim

noncomputable def selectObject {C : EnrichedCat.{v, u, o} V} (x : C) :
    point.{o, v, u} V ⟶ C where
  obj _ := x
  map _ _ := eId V x
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ V)).hom ≫ eId V x = (eId V x ⊗ₘ eId V x) ≫ eComp V x x x
    rw [tensorHom_def', ← leftUnitor_naturality, ← cancel_epi (λ_ _).inv]
    simp

def fromEmpty (C : EnrichedCat.{v, u, o} V) : empty V ⟶ C where
  obj x := x.elim
  map x _ := x.elim
  map_id x := x.elim
  map_comp x _ _ := x.elim

theorem surjective_of_lifts_addObject {C D : EnrichedCat.{v, u, o} V} (F : C ⟶ D)
    (h : HasLiftingProperty (addObject V) F) : Function.Surjective F.obj := by
  intro y
  let sq : CommSq (fromEmpty V C) (addObject V) F (selectObject V y) :=
    ⟨EnrichedFunctor.ext _ (fun x ↦ x.elim) (fun x _ ↦ x.elim)⟩
  obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨lift.l.obj PUnit.unit, congrArg (fun G : point V ⟶ D ↦ G.obj PUnit.unit) lift.fac_right⟩

variable {V} [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

noncomputable def walkingArrow (K : V) : EnrichedCat.{v, u, o} V :=
  EnrichedCat.of V (Obj.{o} K)

noncomputable def walkingArrowMap {K L : V} (f : K ⟶ L) :
    walkingArrow.{o, v, u} K ⟶ walkingArrow.{o, v, u} L :=
  WalkingArrow.desc K Obj.source Obj.target f

omit [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem homMapEq {C D : EnrichedCat.{v, u, o} V} {F G : C ⟶ D}
    (e : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by subst G; rfl) = G.map x y := by
  subst G
  exact Category.comp_id _

omit [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem homMapNaturality {C D : EnrichedCat.{v, u, o} V} (F : C ⟶ D)
    {x x' y y' : C} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (by rw [hx, hy]) := by
  subst x' y'
  simp

/-- The enriched lifting test implies the test on every actual hom map. -/
theorem lifts_on_hom_of_lifts_walkingArrow {C D : EnrichedCat.{v, u, o} V} (F : C ⟶ D)
    {K L : V} (i : K ⟶ L) (h : HasLiftingProperty (walkingArrowMap i) F) (x y : C) :
    HasLiftingProperty i (F.map x y) where
  sq_hasLift {a b} square := by
    let top : walkingArrow K ⟶ C := WalkingArrow.desc K x y a
    let bot : walkingArrow L ⟶ D := WalkingArrow.desc L (F.obj x) (F.obj y) b
    let sq : CommSq top (walkingArrowMap i) F bot :=
      ⟨WalkingArrow.ext K rfl rfl (by
        change (a ≫ F.map x y) ≫ 𝟙 _ = i ≫ b
        rw [Category.comp_id, square.w])⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    have hx : lift.l.obj Obj.source = x :=
      congrArg (fun G : walkingArrow K ⟶ C ↦ G.obj Obj.source) lift.fac_left
    have hy : lift.l.obj Obj.target = y :=
      congrArg (fun G : walkingArrow K ⟶ C ↦ G.obj Obj.target) lift.fac_left
    exact CommSq.HasLift.mk'
      { l := lift.l.map Obj.source Obj.target ≫ eqToHom (by rw [hx, hy])
        fac_left := by
          exact (Category.assoc _ _ _).symm.trans
            (homMapEq lift.fac_left Obj.source Obj.target)
        fac_right := by
          exact (Category.assoc _ _ _).trans
            ((congrArg (fun g ↦ lift.l.map Obj.source Obj.target ≫ g)
              (homMapNaturality F hx hy)).trans
              ((Category.assoc _ _ _).symm.trans
                (homMapEq lift.fac_right Obj.source Obj.target))) }

variable {J : Type g} (A B : J → V) (i : ∀ j, A j ⟶ B j)

noncomputable def enrichedGeneratorSource : Option J → EnrichedCat.{v, u, o} V
  | none => empty V
  | some j => walkingArrow (A j)

noncomputable def enrichedGeneratorTarget : Option J → EnrichedCat.{v, u, o} V
  | none => point V
  | some j => walkingArrow (B j)

noncomputable def enrichedGenerator :
    (j : Option J) → enrichedGeneratorSource.{o, v, u} A j ⟶ enrichedGeneratorTarget B j
  | none => addObject V
  | some j => walkingArrowMap (i j)

/-- The source's family indexed in the same universe as the model generators in the base. -/
theorem enrichedGenerators_small :
    IsSmall.{g} (ofHoms (enrichedGenerator.{o, v, u} A B i)) :=
  isSmall_ofHoms _

open HigherToposTheory

/-- Recognition condition (3) for the original generating family and the actual weak class. -/
theorem generators_rlp_le_enrichedWeakEquivalences [ModelCategory V]
    [(weakEquivalences V).IsMonoidal]
    (hgen : weakSaturation.{g} (ofHoms i) = cofibrations V) :
    (ofHoms (enrichedGenerator.{o, v, u} A B i)).rlp ≤ enrichedWeakEquivalences V := by
  intro C D F hF
  have hsurj : Function.Surjective F.obj :=
    surjective_of_lifts_addObject V F (hF _ ⟨none⟩)
  refine enrichedWeakEquivalences_of_surjective V F hsurj fun x y ↦ ?_
  have hrlp : (ofHoms i).rlp (F.map x y) := by
    intro X Y f hf
    obtain ⟨j, hj⟩ := (ofHoms_iff i f).mp hf
    have hj' : HasLiftingProperty (i j) (F.map x y) :=
      lifts_on_hom_of_lifts_walkingArrow F (i j) (hF _ ⟨some j⟩) x y
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hj.symm) _).1 hj'
  rw [← rlp_weakSaturation.{g}, hgen, cofibrations_rlp, mem_trivialFibrations_iff] at hrlp
  exact hrlp.2

/-- Derive the monoidal weak class from the mixed part of the model pushout-product axiom. -/
theorem weakEquivalences_isMonoidal_of_pushoutProduct [ModelCategory V]
    (allCofibrant : ∀ X : V, IsCofibrant X)
    (leftTrivial : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom)
    (rightTrivial : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom) :
    (weakEquivalences V).IsMonoidal := by
  apply weakEquivalences_isMonoidal allCofibrant
  · intro X A B f hf hw
    exact (weakEquivalence_iff _).mpr
      (whiskerLeft_mem_of_pushoutProduct (weakEquivalences V) X f
        ((weakEquivalence_iff _).mp
          (rightTrivial (Arrow.mk (initial.to X)) (Arrow.mk f) (allCofibrant X) hf hw)))
  · intro X A B f hf hw
    exact (weakEquivalence_iff _).mpr
      (whiskerRight_mem_of_pushoutProduct (weakEquivalences V) X f
        ((weakEquivalence_iff _).mp
          (leftTrivial (Arrow.mk f) (Arrow.mk (initial.to X)) hf (allCofibrant X) hw)))

end HigherToposTheory.EnrichedModel
