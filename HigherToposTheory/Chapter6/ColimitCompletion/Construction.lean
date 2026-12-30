module

public import HigherToposTheory.Chapter6.ColimitCompletion.Compactness

/-!
# The completion of HTT Lemma 6.3.4.2, clauses (1) and (2)

[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017,
printed p. 610. Let `C` be a small ∞-category, `κ` a regular cardinal and `f̄_a : K_a ▷ → C` a
small family of `κ`-small diagrams. Following the printed proof, `D₀ ⊆ X = S⁻¹ P(C)` is the
smallest full subcategory containing the objects `L(j(c))` and stable under `κ`-small colimits,
`D` is a small model of `D₀` and `F : C → D` is `L ∘ j` followed by an inverse of the
equivalence `D ≃ D₀`.

* `exists_smallColimitCompletion_isKappaClosed_isColimitDiagram`: clauses (1) and (2), with the
  codomain `D` in clause (2) as corrected in Hub #3333.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift quasicategory_ulift_iff)
open HigherToposTheory.IndAmbient (lift liftCone isColimitDiagram_liftCone_iff)
open scoped Simplicial

universe u w

namespace HigherToposTheory.ColimitCompletion

noncomputable section

variable {C : SSet.{u}} {κ : Cardinal.{u}} {ι : Type u} {shape : ι → SSet.{u}}
  (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)

/-- Lifting a cone commutes with composition. -/
theorem liftCone_comp {K B B' : SSet.{u}} (c : simplicialRightCone K ⟶ B) (g : B ⟶ B') :
    liftCone.{u, w} (c ≫ g) = liftCone.{u, w} c ≫ lift.{u, w}.map g := by
  unfold liftCone
  exact (congrArg (_ ≫ ·) (lift.{u, w}.map_comp c g)).trans (Category.assoc _ _ _).symm

variable (κ) in
/-- The functor `L ∘ j : C → D₀`. -/
def toClosure : lift.{u, u + 1}.obj C ⟶ (closureSubcategory κ cone : SSet.{u + 1}) :=
  Subcomplex.lift (printedYonedaEmbedding C ≫ localization cone)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ le_kappaColimitClosure ⟨x.down, rfl⟩)

@[reassoc (attr := simp)]
theorem toClosure_ι :
    toClosure κ cone ≫ (closureSubcategory κ cone).ι = printedYonedaEmbedding C ≫ localization cone :=
  Subcomplex.lift_ι _ _

/-- Clause (2) in `D₀`: each `L ∘ j ∘ f̄_a` is a colimit diagram in `D₀`. -/
theorem isColimitDiagram_liftCone_toClosure (a : ι) :
    IsColimitDiagram (liftCone.{u, u + 1} (cone a) ≫ toClosure κ cone) := by
  apply isColimitDiagram_of_fullSubcategory
  have h : liftCone.{u, u + 1} (cone a) ≫ toClosure κ cone ≫ (closureSubcategory κ cone).ι =
      yonedaCone cone a ≫ localization cone := by
    rw [toClosure_ι]
    rfl
  exact (congrArg (fun x ↦ IsColimitDiagram x) h).mpr
    (isColimitDiagram_yonedaCone_localization cone a)

/-- An inverse of a categorical equivalence of quasicategories is a categorical equivalence. -/
theorem exists_inverse_categoricalEquivalences {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    ∃ g : B ⟶ A, SSet.categoricalEquivalences g ∧ AreHomotopic (f ≫ g) (𝟙 A) ∧
      AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

variable (hκ : κ.IsRegular)
include hκ

/-- `D₀` admits `κ`-small colimits. -/
theorem isKappaClosed_closureSubcategory :
    IsKappaClosed (closureSubcategory κ cone : SSet.{u + 1}) κ :=
  isKappaClosed_vertexSubcategory hκ (admitsSmallColimits_localPresheaves cone)
    (isStableUnderKappaSmallColimits_kappaColimitClosure _)

variable (hshape : ∀ a, HasCardinalLT (shape a).N κ)
include hshape

variable [C.Quasicategory]

/-- The small model `D` of `D₀`. -/
def smallModel : SSet.{u} := (exists_smallModel_closureSubcategory cone hκ hshape).choose

instance quasicategory_smallModel : (smallModel cone hκ hshape).Quasicategory :=
  (exists_smallModel_closureSubcategory cone hκ hshape).choose_spec.choose

instance quasicategory_lift_smallModel :
    (lift.{u, u + 1}.obj (smallModel cone hκ hshape)).Quasicategory :=
  (quasicategory_ulift_iff _).2 inferInstance

/-- The equivalence `D ≃ D₀`. -/
def smallModelEquiv :
    lift.{u, u + 1}.obj (smallModel cone hκ hshape) ⟶ (closureSubcategory κ cone : SSet.{u + 1}) :=
  (exists_smallModel_closureSubcategory cone hκ hshape).choose_spec.choose_spec.choose

theorem categoricalEquivalences_smallModelEquiv :
    SSet.categoricalEquivalences (smallModelEquiv cone hκ hshape) :=
  (exists_smallModel_closureSubcategory cone hκ hshape).choose_spec.choose_spec.choose_spec

/-- A retraction `D₀ → D`, inverse to `smallModelEquiv`. -/
def smallModelRetraction :
    (closureSubcategory κ cone : SSet.{u + 1}) ⟶ lift.{u, u + 1}.obj (smallModel cone hκ hshape) :=
  (exists_inverse_categoricalEquivalences (categoricalEquivalences_smallModelEquiv cone hκ hshape)).choose

theorem categoricalEquivalences_smallModelRetraction :
    SSet.categoricalEquivalences (smallModelRetraction cone hκ hshape) :=
  (exists_inverse_categoricalEquivalences
    (categoricalEquivalences_smallModelEquiv cone hκ hshape)).choose_spec.1

/-- The functor `F : C → D`: the composite of `L ∘ j` with the retraction of `D₀` onto `D`. -/
def completionFunctor : C ⟶ smallModel cone hκ hshape :=
  (fullyFaithfulSSetULift.{u, u + 1}).preimage (toClosure κ cone ≫ smallModelRetraction cone hκ hshape)

theorem lift_map_completionFunctor :
    lift.{u, u + 1}.map (completionFunctor cone hκ hshape) =
      toClosure κ cone ≫ smallModelRetraction cone hκ hshape :=
  (fullyFaithfulSSetULift.{u, u + 1}).map_preimage _

/-- **HTT Lemma 6.3.4.2 (1).** The ∞-category `D` is small and admits `κ`-small colimits. -/
theorem isKappaClosed_smallModel : IsKappaClosed (smallModel cone hκ hshape) κ :=
  IsKappaClosed.of_lift.{u, u, u + 1} (IsKappaClosed.of_categoricalEquivalences
    (categoricalEquivalences_smallModelRetraction cone hκ hshape)
    (isKappaClosed_closureSubcategory cone hκ))

/-- **HTT Lemma 6.3.4.2 (2)**, with the codomain `D` as corrected in Hub #3333: each
`F ∘ f̄_a : K_a ▷ → D` is a colimit diagram. -/
theorem isColimitDiagram_completionFunctor (a : ι) :
    IsColimitDiagram (cone a ≫ completionFunctor cone hκ hshape) := by
  let r := smallModelRetraction cone hκ hshape
  have e : liftCone.{u, u + 1} (cone a ≫ completionFunctor cone hκ hshape) =
      (liftCone.{u, u + 1} (cone a) ≫ toClosure κ cone) ≫ r := by
    rw [liftCone_comp, lift_map_completionFunctor, Category.assoc]
  have h : IsColimitDiagram (liftCone.{u, u + 1} (cone a ≫ completionFunctor cone hκ hshape)) :=
    (congrArg (fun x ↦ IsColimitDiagram x) e).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_smallModelRetraction cone hκ hshape) _).2
        (isColimitDiagram_liftCone_toClosure cone a))
  exact (isColimitDiagram_liftCone_iff.{u, u + 1} _).1 h

/-- **HTT Lemma 6.3.4.2 (1), (2).** There is a functor `F : C → D` such that `D` is small and
admits `κ`-small colimits, and each `F ∘ f̄_a : K_a ▷ → D` is a colimit diagram. -/
theorem exists_smallColimitCompletion_isKappaClosed_isColimitDiagram :
    ∃ (D : SSet.{u}) (F : C ⟶ D), IsKappaClosed D κ ∧ ∀ a, IsColimitDiagram (cone a ≫ F) :=
  ⟨_, completionFunctor cone hκ hshape, isKappaClosed_smallModel cone hκ hshape,
    isColimitDiagram_completionFunctor cone hκ hshape⟩

end

end HigherToposTheory.ColimitCompletion
