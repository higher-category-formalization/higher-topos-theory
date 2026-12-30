module

public import HigherToposTheory.Chapter4.DiscreteOppositeRestriction
public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
import all HigherToposTheory.Chapter4.DiscreteOppositeRestriction
import all HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams

/-!
# Injective fibrations across the opposite discrete-index comparisons

Restriction identifies the native lifting classes with the ordinary ones:
both test against cofibrations that are weak equivalences at every object.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty
open MonoidalCategory Opposite SSet

namespace HigherToposTheory.DiscreteIndex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open EnrichedFunctorCategory StrictEnrichedCocone

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

private theorem restriction_comp {C D E : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]
    (f : EnrichedFunctor SSet.{u} C D) (g : EnrichedFunctor SSet.{u} D E) :
    restriction SSet.{u} g ⋙ restriction SSet.{u} f = restriction SSet.{u} (f.comp SSet.{u} g) := by
  have ho (P : EnrichedFunctorCategory SSet.{u} E SSet.{u}) :
      (restriction SSet.{u} g ⋙ restriction SSet.{u} f).obj P =
        (restriction SSet.{u} (f.comp SSet.{u} g)).obj P := by
    apply congrArg EnrichedFunctorCategory.of
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (_ ≫ (_ ≫ _)) ≫ 𝟙 _ = (_ ≫ _) ≫ _
    rw [Category.comp_id, Category.assoc]
    rfl
  refine CategoryTheory.Functor.ext ho fun X Y p ↦ ?_
  apply ordinaryComponent_ext
  intro x
  simp only [Functor.comp_map, restriction_map_component, component_comp]
  simp only [eqToHom_refl, component_id, Category.id_comp, Category.comp_id]
  rfl

private theorem restriction_id {C : Type u} [EnrichedCategory SSet.{u} C] :
    restriction SSet.{u} (EnrichedFunctor.id SSet.{u} C) = 𝟭 _ := by
  have ho (P : EnrichedFunctorCategory SSet.{u} C SSet.{u}) :
      (restriction SSet.{u} (EnrichedFunctor.id SSet.{u} C)).obj P = P := by
    apply congrArg EnrichedFunctorCategory.of
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (𝟙 _ ≫ P.toEnrichedFunctor.map x y) ≫ 𝟙 _ = P.toEnrichedFunctor.map x y
    rw [Category.id_comp, Category.comp_id]
  refine CategoryTheory.Functor.ext ho fun X Y p ↦ ?_
  apply ordinaryComponent_ext
  intro x
  simp only [restriction_map_component, Functor.id_map, component_comp]
  simp only [eqToHom_refl, component_id, Category.id_comp, Category.comp_id]
  rfl

private def restrictionEquivalence {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D]
    (f : EnrichedFunctor SSet.{u} C D) (g : EnrichedFunctor SSet.{u} D C)
    (h₁ : f.comp SSet.{u} g = EnrichedFunctor.id SSet.{u} C)
    (h₂ : g.comp SSet.{u} f = EnrichedFunctor.id SSet.{u} D) :
    EnrichedFunctorCategory SSet.{u} D SSet.{u} ≌ EnrichedFunctorCategory SSet.{u} C SSet.{u} :=
  CategoryTheory.Equivalence.mk (restriction SSet.{u} f) (restriction SSet.{u} g)
    (eqToIso (by rw [restriction_comp, h₂, restriction_id]))
    (eqToIso (by rw [restriction_comp, h₁, restriction_id]))

private theorem restriction_injectiveFibrations [ModelCategory SSet.{u}] {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D]
    (f : EnrichedFunctor SSet.{u} C D) (g : EnrichedFunctor SSet.{u} D C)
    (h₁ : f.comp SSet.{u} g = EnrichedFunctor.id SSet.{u} C)
    (h₂ : g.comp SSet.{u} f = EnrichedFunctor.id SSet.{u} D)
    {P Q : EnrichedFunctorCategory SSet.{u} D SSet.{u}} (p : P ⟶ Q) :
    EnrichedFunctorCategory.injectiveFibrations p ↔
      EnrichedFunctorCategory.injectiveFibrations ((restriction SSet.{u} f).map p) := by
  let e := restrictionEquivalence f g h₁ h₂
  let W : MorphismProperty (EnrichedFunctorCategory SSet.{u} C SSet.{u}) :=
    EnrichedFunctorCategory.injectiveCofibrations ⊓ EnrichedFunctorCategory.diagramWeakEquivalences
  let W' : MorphismProperty (EnrichedFunctorCategory SSet.{u} D SSet.{u}) :=
    EnrichedFunctorCategory.injectiveCofibrations ⊓ EnrichedFunctorCategory.diagramWeakEquivalences
  have he : ∀ x, f.obj (g.obj x) = x := fun x ↦ congrArg (fun a ↦ a.obj x) h₂
  have hW {P Q : EnrichedFunctorCategory SSet.{u} D SSet.{u}} (a : P ⟶ Q) :
      W' a ↔ W (e.functor.map a) := by
    change ((∀ x, cofibrations _ (component a x)) ∧ (∀ x, weakEquivalences _ (component a x))) ↔
      ((∀ x, cofibrations _ (component ((restriction SSet.{u} f).map a) x)) ∧
        (∀ x, weakEquivalences _ (component ((restriction SSet.{u} f).map a) x)))
    simp only [restriction_map_component]
    exact ⟨fun h ↦ ⟨fun x ↦ h.1 (f.obj x), fun x ↦ h.2 (f.obj x)⟩,
      fun h ↦ ⟨fun x ↦ he x ▸ h.1 (g.obj x), fun x ↦ he x ▸ h.2 (g.obj x)⟩⟩
  change W'.rlp p ↔ W.rlp (e.functor.map p)
  constructor
  · intro hp X Y i hi
    let j := e.inverse.map i
    let iso : Arrow.mk (e.functor.map j) ≅ Arrow.mk i :=
      Arrow.isoMk (e.counitIso.app X) (e.counitIso.app Y) (e.counitIso.hom.naturality i).symm
    have isoEval (x : C) : Arrow.mk (component (e.functor.map j) x) ≅ Arrow.mk (component i x) :=
      (evaluation x).mapArrow.mapIso iso
    have hj : W (e.functor.map j) := ⟨
      fun x ↦ ((cofibrations _).arrow_mk_iso_iff (isoEval x)).2 (hi.1 x),
      fun x ↦ ((weakEquivalences _).arrow_mk_iso_iff (isoEval x)).2 (hi.2 x)⟩
    have hl := (e.functor.hasLiftingProperty_iff_of_isEquivalence j p).2 (hp _ ((hW j).2 hj))
    exact (llp_ofHoms_iff_hasLiftingProperty Unit _ _).1
      (((MorphismProperty.ofHoms (fun _ : Unit ↦ e.functor.map p)).llp.arrow_mk_iso_iff iso).1
        ((llp_ofHoms_iff_hasLiftingProperty Unit _ _).2 hl))
  · intro hp X Y i hi
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence i p).1 (hp _ ((hW i).1 hi))

variable (I : Type u) [SmallCategory I]

local notation "D" => discreteSimplicialCategory (Cat.of I)

/-- The inverse to the double-opposite comparison. -/
@[expose] def fromDoubleOpposite : EnrichedFunctor SSet.{u} Dᵒᵖᵒᵖ D where
  obj x := x.unop.unop
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [tensorHom_id, Category.comp_id]
    rfl

/-- Restriction of native presheaves to the ordinary opposite is an equivalence. -/
def restrictOppositeEquivalence : Presheaves D ≌ (Iᵒᵖ ⥤ SSet.{u}) :=
  (restrictionEquivalence (toEnrichedOpposite I) (fromEnrichedOpposite I)
    (to_fromEnrichedOpposite I) (from_toEnrichedOpposite I)).trans diagramEquivalence

private theorem to_fromDoubleOpposite :
    (toDoubleOpposite I).comp SSet.{u} (fromDoubleOpposite I) = EnrichedFunctor.id SSet.{u} D := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (𝟙 (x ⟶[SSet.{u}] y) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp only [Category.comp_id]

private theorem from_toDoubleOpposite :
    (fromDoubleOpposite I).comp SSet.{u} (toDoubleOpposite I) = EnrichedFunctor.id SSet.{u} Dᵒᵖᵒᵖ := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (𝟙 (x ⟶[SSet.{u}] y) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp only [Category.comp_id]

/-- Restriction of the dual presheaves to the original ordinary index is an equivalence. -/
def restrictDoubleOppositeEquivalence : Presheaves (EnrichedCat.of SSet.{u} Dᵒᵖ) ≌ (I ⥤ SSet.{u}) :=
  (restrictionEquivalence (toDoubleOpposite I) (fromDoubleOpposite I)
    (to_fromDoubleOpposite I) (from_toDoubleOpposite I)).trans diagramEquivalence

/-- Restriction identifies the native injective fibration class on the opposite index. -/
theorem injectiveFibrations_iff_restrictOpposite [ModelCategory SSet.{u}]
    {P Q : Presheaves D} (p : P ⟶ Q) :
    EnrichedFunctorCategory.injectiveFibrations p ↔
      HigherToposTheory.injectiveFibrations Iᵒᵖ SSet.{u} ((restrictOpposite I).map p) :=
  (restriction_injectiveFibrations (toEnrichedOpposite I) (fromEnrichedOpposite I)
    (to_fromEnrichedOpposite I) (from_toEnrichedOpposite I) p).trans
      (injectiveFibrations_iff_restrict ((restriction SSet.{u} (toEnrichedOpposite I)).map p))

/-- Restriction identifies the native injective fibration class on the double opposite. -/
theorem injectiveFibrations_iff_restrictDoubleOpposite [ModelCategory SSet.{u}]
    {P Q : Presheaves (EnrichedCat.of SSet.{u} Dᵒᵖ)} (p : P ⟶ Q) :
    EnrichedFunctorCategory.injectiveFibrations p ↔
      HigherToposTheory.injectiveFibrations I SSet.{u} ((restrictDoubleOpposite I).map p) :=
  (restriction_injectiveFibrations (toDoubleOpposite I) (fromDoubleOpposite I)
    (to_fromDoubleOpposite I) (from_toDoubleOpposite I) p).trans
      (injectiveFibrations_iff_restrict ((restriction SSet.{u} (toDoubleOpposite I)).map p))

private theorem injectivelyFibrant_iff_terminalMap [ModelCategory SSet.{u}]
    {J : Type u} [SmallCategory J] {E : Type (u + 1)} [Category.{u} E] [HasTerminal E]
    (R : E ⥤ (J ⥤ SSet.{u})) [R.IsEquivalence] (P : E) :
    HigherToposTheory.injectiveFibrations J SSet.{u} (R.map (terminal.from P)) ↔
      IsInjectivelyFibrant (R.obj P) := by
  let t := Functor.isTerminalConst J (terminalIsTerminal (C := SSet.{u}))
  let e := (terminalIsTerminal.isTerminalObj R _).uniqueUpToIso t
  let iso : Arrow.mk (R.map (terminal.from P)) ≅ Arrow.mk (t.from (R.obj P)) :=
    Arrow.isoMk (Iso.refl _) e (t.hom_ext _ _)
  unfold IsInjectivelyFibrant HigherToposTheory.injectiveFibrations
  exact MorphismProperty.arrow_mk_iso_iff _ iso

/-- The exact terminal lifting criterion in `InjectivePresheafReplacement` agrees
with ordinary injective fibrancy on the opposite index. -/
theorem injectivelyFibrant_iff_restrictOpposite [ModelCategory SSet.{u}] [HasTerminal (Presheaves D)]
    (P : Presheaves D) : EnrichedFunctorCategory.injectiveFibrations (terminal.from P) ↔
      IsInjectivelyFibrant ((restrictOpposite I).obj P) := by
  let : (restrictOpposite I).IsEquivalence := (restrictOppositeEquivalence I).isEquivalence_functor
  exact (injectiveFibrations_iff_restrictOpposite I (terminal.from P)).trans
    (injectivelyFibrant_iff_terminalMap (restrictOpposite I) P)

/-- The exact terminal lifting criterion in `InjectivePresheafReplacement` agrees
with ordinary injective fibrancy on the double opposite. -/
theorem injectivelyFibrant_iff_restrictDoubleOpposite [ModelCategory SSet.{u}]
    [HasTerminal (Presheaves (EnrichedCat.of SSet.{u} Dᵒᵖ))] (P : Presheaves (EnrichedCat.of SSet.{u} Dᵒᵖ)) :
    EnrichedFunctorCategory.injectiveFibrations (terminal.from P) ↔
      IsInjectivelyFibrant ((restrictDoubleOpposite I).obj P) := by
  let : (restrictDoubleOpposite I).IsEquivalence :=
    (restrictDoubleOppositeEquivalence I).isEquivalence_functor
  exact (injectiveFibrations_iff_restrictDoubleOpposite I (terminal.from P)).trans
    (injectivelyFibrant_iff_terminalMap (restrictDoubleOpposite I) P)

end

end HigherToposTheory.DiscreteIndex
