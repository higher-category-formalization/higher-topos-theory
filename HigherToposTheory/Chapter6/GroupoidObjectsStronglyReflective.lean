module

public import HigherToposTheory.Chapter6.GroupoidObjectsLocality
public import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent

/-!
# Strong reflectivity of groupoid objects (HTT Proposition 6.1.2.9)

[HTT Proposition 6.1.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=559) (April 9,
2017, printed p. 541, §6.1.2): for a presentable ∞-category `C`, the full subcategory
`Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)` of groupoid objects is strongly reflective.

* `hasAccessibleSmallSetLocalizations_of_isPresentable`: HTT Proposition 5.5.4.15
  (`exists_smallSetLocalization`) discharges every clause of the interface
  `HasAccessibleSmallSetLocalizations` on a presentable quasicategory.
* `isPresentableQuasicategory_simplicialObjectCategoryInAmbient`: for presentable
  `C : SSet.{max (u + 1) w}`, `Fun(N(Δ)ᵒᵖ, C)` is presentable by HTT Proposition 5.5.3.6
  for the small simplicial set `N(Δ)ᵒᵖ`.
* `isStronglyReflectiveSubcategory_groupoidObjectPropertyInAmbient` (**HTT Proposition
  6.1.2.9**): for every such `C`, `groupoidObjectProperty C` is strongly reflective in
  `simplicialObjectCategory C` (`IsStronglyReflectiveSubcategory`).
* `groupoidObjects_stronglyReflective_of_isPresentableInAmbient`: the same conclusion with
  the coherent unit in the strongly saturated closure of a small set `W`, accessible
  inclusion, small colimits, and the characterization of the arrows inverted by the reflector.
* `isStronglyReflective_groupoidObjectProperty_of_presentable_simplicialObjects`
  and `groupoidObjects_stronglyReflective_of_presentable_simplicialObjects`: the same two
  statements with an explicit presentability input for `Fun(N(Δ)ᵒᵖ, C)`.
* `isPresentableQuasicategory_simplicialObjectCategory_spaces` and
  `isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces`: the case `C = 𝒮`, where
  `Fun(N(Δ)ᵒᵖ, 𝒮)` is explicitly isomorphic to `printedPresheaves N(Δ)` (HTT Example 5.5.1.8).

The one-step specializations at `{u, u + 1}` retain their original signatures.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences HigherToposTheory.SmallSetLocality
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

universe u w a

namespace HigherToposTheory

noncomputable section

/-- **HTT Proposition 5.5.4.15 discharges `HasAccessibleSmallSetLocalizations`.** On a presentable
quasicategory `B`, for every small set `S` of edges, the `S`-local objects form a reflective,
presentable full subcategory with an accessible inclusion, a coherent unit in the strongly
saturated closure of `S`, and the closure equals both the `S`-local equivalences and the edges
inverted by the reflector. -/
theorem hasAccessibleSmallSetLocalizations_of_isPresentable {B : SSet.{max (w + 1) a}}
    [B.Quasicategory] (hB : IsPresentableQuasicategory.{w, max (w + 1) a} B) :
    HasAccessibleSmallSetLocalizations.{max (w + 1) a, w} B := by
  intro S hS
  let : Small.{w} S := hS
  obtain ⟨-, hD, L, hL, hη, κ, hκ, hEqv⟩ := exists_smallSetLocalization (S := S) hB
  exact ⟨L, hL, hD, hη, ⟨κ, hκ⟩, hEqv⟩

/-- **HTT Proposition 6.1.2.9, arbitrary ambient universe.** Let `C : SSet.{max (w + 1) a}` be a
presentable quasicategory such that `Fun(N(Δ)ᵒᵖ, C)` is presentable. Then the groupoid objects form
a strongly reflective subcategory of `simplicialObjectCategory C = Fun(N(Δ)ᵒᵖ, C)`.

The hypothesis `hFun` is HTT Proposition 5.5.3.6 and is discharged in
`isStronglyReflectiveSubcategory_groupoidObjectPropertyInAmbient`. -/
theorem isStronglyReflective_groupoidObjectProperty_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    IsStronglyReflectiveSubcategory.{w, max (w + 1) a} (groupoidObjectProperty C) := by
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨-, κ, hκ⟩ := hC.1
  obtain ⟨W, hW, hProp, -⟩ := exists_small_local_set_groupoidObjects_of_isKappaAccessible hκ hC.2
  exact isStronglyReflectiveSubcategory_of_eq_localObjects hFun hW hProp

/-- **HTT Proposition 6.1.2.9, full package, arbitrary ambient universe.** For presentable
`C : SSet.{max (w + 1) a}` with `Fun(N(Δ)ᵒᵖ, C)` presentable,
`groupoidObjects C ⊆ simplicialObjectCategory C` is reflective with a left adjoint `L`,
presentable, admits small colimits, and is the `W`-local subcategory for a small set `W` of edges.
The unit of `L` lies in the strongly saturated closure of `W`, the inclusion is accessible, and
that closure is both the class of `W`-local equivalences and the class of edges inverted by `L`.
This is `groupoidObjects_stronglyReflective_of_smallSetLocalization` with its 5.5.4.15 hypothesis
discharged by `hasAccessibleSmallSetLocalizations_of_isPresentable`. The hypothesis `hFun`
is discharged in `groupoidObjects_stronglyReflective_of_isPresentableInAmbient`. -/
theorem groupoidObjects_stronglyReflective_of_presentable_simplicialObjects
    {C : SSet.{max (w + 1) a}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    letI : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsReflectiveSubcategory (groupoidObjectProperty C) ∧
    IsPresentableQuasicategory.{w, max (w + 1) a} (groupoidObjects C : SSet.{max (w + 1) a}) ∧
    PresheafAmbient.AdmitsSmallColimits.{w, max (w + 1) a}
      (groupoidObjects C : SSet.{max (w + 1) a}) ∧
    ∃ (W : Set ((Δ[1] : SSet.{max (w + 1) a}) ⟶ simplicialObjectCategory C)),
      Small.{w} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      ∃ (L : simplicialObjectCategory C ⟶ (groupoidObjects C : SSet.{max (w + 1) a})),
        IsQuasicategoryLeftAdjoint L (groupoidObjects C).ι ∧
        (∃ η : AdjunctionUnitTransformation L (groupoidObjects C).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈
              stronglySaturatedClosure.{max (w + 1) a, w} W) ∧
        (∃ κ : Cardinal.{w},
          IsSmallKappaContinuous.{max (w + 1) a, w, w} (groupoidObjects C).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{max (w + 1) a}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{max (w + 1) a, w} W) ∧
            (f ∈ stronglySaturatedClosure.{max (w + 1) a, w} W ↔
              IsEquivalenceEdge (f ≫ L)) := by
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨-, κ, hκ⟩ := hC.1
  exact groupoidObjects_stronglyReflective_of_smallSetLocalization hC.2
    (HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory hκ)
    (hasAccessibleSmallSetLocalizations_of_isPresentable hFun)

/-! ### Discharging presentability of simplicial objects -/

/-- **HTT Proposition 5.5.3.6** for the original quasicategory `Fun(N(Δ)ᵒᵖ, C)` in any
ambient universe `max (u + 1) w`, with presentability at the same smallness universe `u`. -/
theorem isPresentableQuasicategory_simplicialObjectCategoryInAmbient
    {C : SSet.{max (u + 1) w}} (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsPresentableQuasicategory.{u, max (u + 1) w} (simplicialObjectCategory C) :=
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) w}).op :=
    small_simplexCategoryNerve_op.{u, max (u + 1) w}
  hC.functorQuasicategoryInAmbient.{u, w}

/-- **HTT Proposition 6.1.2.9.** For a presentable quasicategory in any ambient universe
`max (u + 1) w`, the groupoid objects are strongly reflective in its simplicial objects. -/
theorem isStronglyReflectiveSubcategory_groupoidObjectPropertyInAmbient
    {C : SSet.{max (u + 1) w}} (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsStronglyReflectiveSubcategory.{u, max (u + 1) w} (groupoidObjectProperty C) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  exact isStronglyReflective_groupoidObjectProperty_of_presentable_simplicialObjects.{u, w} hC
    (isPresentableQuasicategory_simplicialObjectCategoryInAmbient.{u, w} hC)

/-- **HTT Proposition 6.1.2.9, full package.** Presentability of `C` alone supplies the
reflector onto its groupoid objects, accessible inclusion, small colimits, and the
localization data of `groupoidObjects_stronglyReflective_of_presentable_simplicialObjects`
at any ambient universe `max (u + 1) w`. -/
theorem groupoidObjects_stronglyReflective_of_isPresentableInAmbient
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    letI : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsReflectiveSubcategory (groupoidObjectProperty C) ∧
    IsPresentableQuasicategory.{u, max (u + 1) w} (groupoidObjects C : SSet.{max (u + 1) w}) ∧
    PresheafAmbient.AdmitsSmallColimits.{u, max (u + 1) w}
      (groupoidObjects C : SSet.{max (u + 1) w}) ∧
    ∃ (W : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ simplicialObjectCategory C)),
      Small.{u} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      ∃ (L : simplicialObjectCategory C ⟶ (groupoidObjects C : SSet.{max (u + 1) w})),
        IsQuasicategoryLeftAdjoint L (groupoidObjects C).ι ∧
        (∃ η : AdjunctionUnitTransformation L (groupoidObjects C).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈
              stronglySaturatedClosure.{max (u + 1) w, u} W) ∧
        (∃ κ : Cardinal.{u},
          IsSmallKappaContinuous.{max (u + 1) w, u, u} (groupoidObjects C).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{max (u + 1) w}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{max (u + 1) w, u} W) ∧
            (f ∈ stronglySaturatedClosure.{max (u + 1) w, u} W ↔
              IsEquivalenceEdge (f ≫ L)) :=
  groupoidObjects_stronglyReflective_of_presentable_simplicialObjects.{u, w}
    hC (isPresentableQuasicategory_simplicialObjectCategoryInAmbient.{u, w} hC)

/-! ### HTT Proposition 6.1.2.9 at the universes `{u, u + 1}` -/

/-- **`Fun(N(Δ)ᵒᵖ, C)` is presentable** for every presentable quasicategory `C : SSet.{u + 1}`:
HTT Proposition 5.5.3.6 applied to the small simplicial set `N(Δ)ᵒᵖ`. -/
theorem isPresentableQuasicategory_simplicialObjectCategory {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableQuasicategory.{u, u + 1} (simplicialObjectCategory C) :=
  isPresentableQuasicategory_simplicialObjectCategoryInAmbient.{u, u} hC

/-- **HTT Proposition 6.1.2.9.** Let `C` be a presentable quasicategory. Then the groupoid objects
form a strongly reflective subcategory of `simplicialObjectCategory C = Fun(N(Δ)ᵒᵖ, C)`. -/
theorem isStronglyReflectiveSubcategory_groupoidObjectProperty {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidObjectProperty C) :=
  isStronglyReflectiveSubcategory_groupoidObjectPropertyInAmbient.{u, u} hC

/-- **HTT Proposition 6.1.2.9, full package.** For every presentable quasicategory
`C : SSet.{u + 1}`, `groupoidObjects C ⊆ simplicialObjectCategory C` is reflective with a left
adjoint `L`, presentable, admits small colimits, and is the `W`-local subcategory for a small set
`W` of edges. The unit of `L` lies in the strongly saturated closure of `W`, the inclusion is
accessible, and that closure is both the class of `W`-local equivalences and the class of edges
inverted by `L`. -/
theorem groupoidObjects_stronglyReflective_of_isPresentable {C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    letI : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsReflectiveSubcategory (groupoidObjectProperty C) ∧
    IsPresentableQuasicategory.{u, u + 1} (groupoidObjects C : SSet.{u + 1}) ∧
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (groupoidObjects C : SSet.{u + 1}) ∧
    ∃ (W : Set ((Δ[1] : SSet.{u + 1}) ⟶ simplicialObjectCategory C)),
      Small.{u} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      ∃ (L : simplicialObjectCategory C ⟶ (groupoidObjects C : SSet.{u + 1})),
        IsQuasicategoryLeftAdjoint L (groupoidObjects C).ι ∧
        (∃ η : AdjunctionUnitTransformation L (groupoidObjects C).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈
              stronglySaturatedClosure.{u + 1, u} W) ∧
        (∃ κ : Cardinal.{u},
          IsSmallKappaContinuous.{u + 1, u, u} (groupoidObjects C).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{u + 1}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{u + 1, u} W) ∧
            (f ∈ stronglySaturatedClosure.{u + 1, u} W ↔ IsEquivalenceEdge (f ≫ L)) :=
  groupoidObjects_stronglyReflective_of_isPresentableInAmbient.{u, u} hC

/-! ### The case `C = 𝒮` -/

/-- Lifting the nerve of `Δ` one universe up gives the nerve of `Δ` in the next universe. -/
def simplexCategoryNerveULiftIso :
    (SSet.uliftFunctor.{u + 1, u}).obj simplexCategoryNerve.{u} ≅ simplexCategoryNerve.{u + 1} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ c.down ⋙ AsSmall.down ⋙ AsSmall.up
      invFun := fun c ↦ ULift.up (c ⋙ AsSmall.down ⋙ AsSmall.up)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- `Fun(N(Δ)ᵒᵖ, 𝒮)` is the quasicategory of presheaves of spaces on `N(Δ)`. -/
def simplicialObjectCategorySpacesIso :
    simplicialObjectCategory spaces.{u} ≅ printedPresheaves simplexCategoryNerve.{u} :=
  (internalHom.mapIso (opFunctor.mapIso simplexCategoryNerveULiftIso.{u}).op).app spaces.{u}

/-- **`Fun(N(Δ)ᵒᵖ, 𝒮)` is presentable**, read off from the explicit isomorphism with
`printedPresheaves N(Δ)` (HTT Example 5.5.1.8); the case `C = 𝒮` of
`isPresentableQuasicategory_simplicialObjectCategory`. -/
theorem isPresentableQuasicategory_simplicialObjectCategory_spaces :
    IsPresentableQuasicategory.{u, u + 1} (simplicialObjectCategory spaces.{u}) := by
  let : (simplicialObjectCategory spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves simplexCategoryNerve.{u}).Quasicategory := quasicategory_ihom _ _
  exact IsPresentableQuasicategory.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso simplicialObjectCategorySpacesIso.inv)
    (isPresentableQuasicategory_printedPresheaves simplexCategoryNerve.{u})

/-- **HTT Proposition 6.1.2.9 for `C = 𝒮`.** The groupoid objects form a strongly reflective
subcategory of `Fun(N(Δ)ᵒᵖ, 𝒮)`. -/
theorem isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces :
    IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidObjectProperty spaces.{u}) :=
  isStronglyReflectiveSubcategory_groupoidObjectProperty isPresentableQuasicategory_spaces

end

end HigherToposTheory
