module

public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
public import HigherToposTheory.Chapter1.PerfectModelRecognition

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe o v u

/-- The ordinary category of enriched categories with object sets in universe `o`. -/
@[instance_reducible] def enrichedCategory (V : Type u) [Category.{v} V] [MonoidalCategory V] :
    Category.{max o v} (EnrichedCat.{v, u, o} V) where
  toCategoryStruct := EnrichedCat.bicategory.toCategoryStruct
  id_comp F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id (𝟙 _ ≫ F.map x y)).trans (Category.id_comp _)
  comp_id F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id (F.map x y ≫ 𝟙 _)).trans (Category.comp_id _)
  assoc F G H := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id ((F.map x y ≫ G.map _ _) ≫ H.map _ _)).trans
      (Category.assoc _ _ _)

attribute [local instance] enrichedCategory

section Transport

variable {V : Type u} {V' : Type*} [Category.{v} V] [Category* V']
  [MonoidalCategory V] [MonoidalCategory V']
  (L : V ⥤ V') [L.LaxMonoidal]
  {C D : EnrichedCat.{v, u, o} V}

open Functor.LaxMonoidal in
/-- Change bases on an enriched functor, keeping its object function. -/
def transport (F : C ⟶ D) :
    EnrichedFunctor V' (TransportEnrichment L C) (TransportEnrichment L D) where
  obj := F.obj
  map x y := L.map (F.map x y)
  map_id x := by
    change (C : Type o) at x
    change (ε L ≫ L.map (eId V (C := C) x)) ≫ L.map (F.map x x) =
      ε L ≫ L.map (eId V (C := D) (F.obj x))
    rw [Category.assoc, ← L.map_comp, F.map_id]
  map_comp x y z := by
    change (C : Type o) at x y z
    change (μ L _ _ ≫ L.map (eComp V (C := C) x y z)) ≫ L.map (F.map x z) =
      (L.map (F.map x y) ⊗ₘ L.map (F.map y z)) ≫
        μ L _ _ ≫ L.map (eComp V (C := D) (F.obj x) (F.obj y) (F.obj z))
    rw [Category.assoc, ← L.map_comp, F.map_comp, L.map_comp, μ_natural_assoc]

end Transport

section Localization

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

noncomputable abbrev homotopyBase :=
  Localization.Monoidal.toMonoidalCategory (weakEquivalences V).Q
    (weakEquivalences V) (Iso.refl _)

/-- The two conditions of HTT Definition A.3.2.1 on the original enriched functor. -/
def enrichedWeakEquivalences : MorphismProperty (EnrichedCat.{v, u, o} V) :=
  fun C D F ↦ (∀ x y, WeakEquivalence (F.map x y)) ∧
    (EnrichedFunctor.forget (C := TransportEnrichment (homotopyBase V) C)
      (D := TransportEnrichment (homotopyBase V) D) (transport (homotopyBase V) F)).EssSurj

theorem enrichedWeakEquivalences_of_surjective {C D : EnrichedCat.{v, u, o} V}
    (F : C ⟶ D) (hobj : Function.Surjective F.obj) (hmap : ∀ x y, WeakEquivalence (F.map x y)) :
    enrichedWeakEquivalences V F := by
  refine ⟨hmap, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hobj (show (D : Type o) from y)
  exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase V) C) x,
    ⟨eqToIso hx⟩⟩

end Localization

section Brown

variable {V : Type u} [Category.{v} V] [ModelCategory V]

/-- Brown's lemma for a functor that preserves trivial cofibrations in the base. -/
theorem weakEquivalence_map_between_cofibrants (F : V ⥤ V)
    (hF : ∀ ⦃X Y : V⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f →
      WeakEquivalence (F.map f))
    {X Y : V} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (F.map f) := by
  let d : CofibrantBrownFactorization f := Classical.arbitrary _
  have hi : WeakEquivalence (F.map d.i) := hF d.i ((cofibration_iff _).mpr d.hi) inferInstance
  have hs : WeakEquivalence (F.map d.s) := hF d.s inferInstance inferInstance
  have hp : WeakEquivalence (F.map d.p) := weakEquivalence_of_precomp_of_fac
    (show F.map d.s ≫ F.map d.p = 𝟙 _ by rw [← F.map_comp, d.s_p, F.map_id])
  rw [← d.fac, F.map_comp]
  infer_instance

variable (allCofibrant : ∀ X : V, IsCofibrant X)

include allCofibrant

/-- Brown's argument on the whole base, when every object is cofibrant. -/
theorem weakEquivalence_map_of_preserves_trivialCofibrations (F : V ⥤ V)
    (hF : ∀ ⦃X Y : V⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f →
      WeakEquivalence (F.map f))
    {X Y : V} (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (F.map f) := by
  let := allCofibrant X
  let := allCofibrant Y
  exact weakEquivalence_map_between_cofibrants F hF f

variable [MonoidalCategory V]

/-- Both whiskering functors preserve weak equivalences, hence the localization is monoidal. -/
theorem weakEquivalences_isMonoidal
    (left : ∀ (A : V) ⦃X Y : V⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f →
      WeakEquivalence (A ◁ f))
    (right : ∀ (A : V) ⦃X Y : V⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f →
      WeakEquivalence (f ▷ A)) :
    (weakEquivalences V).IsMonoidal where
  whiskerLeft A _ _ f hf := by
    have := (weakEquivalence_iff f).mpr hf
    exact (weakEquivalence_iff _).mp
      (weakEquivalence_map_of_preserves_trivialCofibrations allCofibrant (tensorLeft A) (left A) f)
  whiskerRight f hf A := by
    have := (weakEquivalence_iff f).mpr hf
    exact (weakEquivalence_iff _).mp
      (weakEquivalence_map_of_preserves_trivialCofibrations allCofibrant (tensorRight A) (right A) f)

end Brown


end HigherToposTheory.EnrichedModel
