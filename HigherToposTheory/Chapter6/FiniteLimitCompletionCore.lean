module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
public import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# The core of the actual finite-limit completion restriction

The completion equivalence restricts the simplicial enrichment of Cat∞.
Its action is composition with the specified original functor.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

abbrev completionUniverseLift := SSet.uliftFunctor.{u+1,u}

/-- The core of the full functor subcategory, in the ambient enrichment. -/
abbrev liftedFunctorCore (A E : SmallQuasicategory.{u}) (P : (A.val ⟶ E.val) → Prop) :
    SSet.{u+1} :=
  completionUniverseLift.obj (equivalenceCore (functorSubcategory A.val E.val P).toSSet).toSSet

/-- The inclusion into the original Cat∞ enriched hom. -/
def liftFunctorCoreToHom (A E : SmallQuasicategory.{u}) (P : (A.val ⟶ E.val) → Prop) :
    liftedFunctorCore A E P ⟶ (A ⟶[SSet.{u+1}] E) :=
  completionUniverseLift.map (equivalenceCoreMap (functorSubcategory A.val E.val P).ι) ≫
    (catInfinity.homIsoULiftEquivalenceCore A E).inv

@[reassoc]
theorem liftFunctorCoreToHom_homInclusion (A E : SmallQuasicategory.{u})
    (P : (A.val ⟶ E.val) → Prop) :
    liftFunctorCoreToHom A E P ≫ catInfinity.homInclusion A E =
      completionUniverseLift.map ((equivalenceCore (functorSubcategory A.val E.val P).toSSet).ι ≫
        (functorSubcategory A.val E.val P).ι) ≫ simplicialULiftExpComparison.{u,u+1} A.val E.val := by
  unfold liftFunctorCoreToHom
  rw [Category.assoc, ← catInfinity.homIsoULiftEquivalenceCore_hom_comp,
    Iso.inv_hom_id_assoc, ← Category.assoc, ← Functor.map_comp, equivalenceCoreMap_ι]

/-- The map on cores induced by the actual restricted completion map. -/
def liftCompletionRestriction {C D E : SmallQuasicategory.{u}} (F : C.val ⟶ D.val)
    {P : (D.val ⟶ E.val) → Prop} {Q : (C.val ⟶ E.val) → Prop}
    (h : ∀ G, P G → Q (F ≫ G)) :
    liftedFunctorCore D E P ⟶ liftedFunctorCore C E Q :=
  completionUniverseLift.map (equivalenceCoreMap (restrictFunctors F h))

/-- Precomposition by the given map, in the original simplicial enrichment. -/
@[expose]
def precompCatInfinityHom {C D E : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) :
    (D ⟶[SSet.{u+1}] E) ⟶ (C ⟶[SSet.{u+1}] E) :=
  (λ_ _).inv ≫ catInfinity.homPointEquiv C D F ▷ _ ≫ eComp SSet.{u+1} C D E

@[reassoc]
theorem precompCatInfinityHom_homInclusion {C D E : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) :
    precompCatInfinityHom (E := E) F ≫ catInfinity.homInclusion C E =
      catInfinity.homInclusion D E ≫ (pre (completionUniverseLift.map F)).app (catInfinity.lift E) := by
  unfold precompCatInfinityHom
  rw [Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
    whiskerRight_comp_tensorHom_assoc, catInfinity.homPointEquiv_homInclusion,
    tensorHom_def'_assoc, curry'_whiskerRight_comp,
    MonoidalCategory.leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- After the inclusions into Cat∞, the actual restriction of a family of
left-exact functors is enriched precomposition by the given completion map. -/
theorem liftCompletionRestriction_toHom {C D E : SmallQuasicategory.{u}} (F : C.val ⟶ D.val)
    {P : (D.val ⟶ E.val) → Prop} {Q : (C.val ⟶ E.val) → Prop}
    (h : ∀ G, P G → Q (F ≫ G)) :
    liftCompletionRestriction F h ≫ liftFunctorCoreToHom C E Q =
      liftFunctorCoreToHom D E P ≫ precompCatInfinityHom F := by
  apply (cancel_mono (catInfinity.homInclusion C E)).1
  rw [Category.assoc, Category.assoc, precompCatInfinityHom_homInclusion,
    liftFunctorCoreToHom_homInclusion, liftFunctorCoreToHom_homInclusion_assoc]
  unfold liftCompletionRestriction
  rw [← Category.assoc, ← Functor.map_comp, equivalenceCoreMap_ι_assoc, restrictFunctors_ι,
    Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc, completionUniverseLift, simplicialULiftExpComparison_pre]

/-- The completion equivalence induces a homotopy equivalence on these
actual Kan complexes of families of functors. -/
theorem hasSimplicialHomotopyInverse_liftCompletionRestriction
    {C D E : SmallQuasicategory.{u}} (F : C.val ⟶ D.val)
    {P : (D.val ⟶ E.val) → Prop} {Q : (C.val ⟶ E.val) → Prop}
    (h : ∀ G, P G → Q (F ≫ G)) (he : categoricalEquivalences (restrictFunctors F h)) :
    HasSimplicialHomotopyInverse (liftCompletionRestriction F h) := by
  let : E.val.Quasicategory := E.property
  let : ((ihom C.val).obj E.val).Quasicategory := quasicategory_ihom _ _
  let : ((ihom D.val).obj E.val).Quasicategory := quasicategory_ihom _ _
  let : (functorSubcategory C.val E.val Q).toSSet.Quasicategory := fullSubcategory_quasicategory _
  let : (functorSubcategory D.val E.val P).toSSet.Quasicategory := fullSubcategory_quasicategory _
  exact (homotopyInverse_ulift_iff.{u,u+1} _).2
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences he)

end
end HigherToposTheory.FiniteLimitColimit
