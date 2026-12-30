module

public import HigherToposTheory.Chapter1.EquivalenceChains
public import HigherToposTheory.Chapter1.SignTwistedCrossedModule
public import HigherToposTheory.Chapter1.AbelianCrossedModuleNerve
public import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# The homotopy category does not determine a topological category

[HTT Remark 1.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36), April 2017, printed
p. 18, makes two assertions about the homotopy category hC of a topological category `C`, regarded
as a category enriched over the homotopy category of spaces H.

* A functor `F : C ⟶ D` is an equivalence if and only if hF : hC ⟶ hD is an equivalence. This is
  Definition 1.1.3.6 (`TopologicalCategory.IsGeometricEquivalence`). So hC is an invariant of `C`
  (`TopologicalCategory.AreEquivalent.homotopyEnrichment`).
* hC does not determine `C` up to equivalence. We prove this here, for topological categories, for
  simplicial categories with Kan hom objects and for quasicategories.

The witnesses are the simplicial categories with one object given by the crossed modules `split` and
`twisted` of `HigherToposTheory.Chapter1.SignTwistedCrossedModule`. Their hom objects are nerves of
groupoids with a strict multiplication. A comparison of the two groupoids is multiplicative up to a
homotopy, so the H-enriched homotopy categories are equivalent.

The proof that the categories are not equivalent uses nerves. Equivalences of topological categories
become categorical equivalences of quasicategories, which can be reversed. So a chain of
equivalences gives one categorical equivalence from the coherent nerve of `split` to that of
`twisted`. The nerve of `split` contains a simplex `(e, e, e)` of dimension three on an involution
`e` whose class in the homotopy category is not the identity. Its image in the nerve of `twisted`
contradicts `AbelianCrossedModule.exists_boundary_of_isInvolutionSimplex`.

## Scope

Objects and hom objects lie in one universe `u`, and so do the members of the chains. The analogy
with homotopy groups of CW complexes, with which the remark ends, is commentary.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories

universe u v

namespace HigherToposTheory

noncomputable section

local notation "V" => CompactlyGeneratedWeakHausdorff
local notation "H" => GeometricHomotopyCategory
local notation "Hₛ" => SimplicialGeometricHomotopyCategory

/-- Between quasicategories a categorical equivalence can be reversed. -/
private theorem exists_reverse {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ g : Y ⟶ X, SimplicialMap.IsCategoricalEquivalence g := by
  obtain ⟨g, h₁, h₂⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact ⟨g, .of_categoricalEquivalences g
    ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩)⟩

/-- A chain of equivalences of topological categories gives one categorical equivalence of
topological nerves. -/
private theorem exists_topologicalNerve_equivalence {C D : TopologicalCategory.{u, u}}
    (h : TopologicalCategory.AreEquivalent C D) :
    ∃ f : topologicalNerve C ⟶ topologicalNerve D, SimplicialMap.IsCategoricalEquivalence f := by
  induction h with
  | rel C D h =>
    obtain ⟨F, hF⟩ := h
    exact ⟨topologicalNerveFunctor.map (X := C) (Y := D) F,
      (TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve (C := C) (D := D) F).1 hF⟩
  | refl C => exact ⟨_, .id _⟩
  | symm C D _ ih =>
    have := topologicalNerve_quasicategory C
    have := topologicalNerve_quasicategory D
    obtain ⟨f, hf⟩ := ih
    exact exists_reverse hf
  | trans C D E _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := ih'
    exact ⟨f ≫ g, hf.comp hg⟩

namespace AbelianCrossedModule

variable (K : AbelianCrossedModule.{u})

/-- The hom object of the simplicial category of a crossed module is a Kan complex. -/
instance kanComplex_hom (x y : K.simplicialCategory) : (x ⟶[SSet.{u}] y).KanComplex :=
  K.kanComplex_simplicialGroup

/-- The topological category with one object obtained by realizing the hom object. -/
abbrev topologicalCategory : TopologicalCategory.{u, u} := cgRealizationEnrichment K.Delooping

/-- The coherent nerve is categorically equivalent to the topological nerve of the realization. -/
private theorem exists_nerveComparison :
    ∃ f : K.coherentNerve ⟶ topologicalNerve K.topologicalCategory,
      SimplicialMap.IsCategoricalEquivalence f := by
  let D : SmallSimplicialCategory.{u} :=
    EnrichedCat.of SSet.{u} (singularEnrichment K.topologicalCategory)
  have : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex :=
    singularEnrichmentHom_kanComplex K.topologicalCategory
  exact ⟨simplicialNerveFunctor.map (X := K.simplicialCategory) (Y := D)
      (cgEnrichmentUnit K.Delooping),
    (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve (C := K.simplicialCategory)
      (D := D) _).1 (cgEnrichmentUnit_isGeometricEquivalence K.Delooping)⟩

/-- The coherent nerve of a crossed module is a quasicategory. -/
instance quasicategory_coherentNerve : K.coherentNerve.Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} K.Delooping) _ _
    (kanComplex_hom K)

/-- No chain of equivalences joins the topological categories of the two crossed modules. Otherwise
there is a categorical equivalence from the coherent nerve of `split` to that of `twisted`. The
involution `1 : ℤ/2` of `split` then gives an odd `a : ℤ/4` and an `x : ℤ/4` with `a + a = 2 * x`
and `-x = x`, which is impossible. -/
theorem not_areEquivalent_topologicalCategory :
    ¬ TopologicalCategory.AreEquivalent split.{u}.topologicalCategory
      twisted.topologicalCategory := by
  intro h
  obtain ⟨f, hf⟩ := exists_nerveComparison split.{u}
  obtain ⟨g, hg⟩ := exists_topologicalNerve_equivalence h
  obtain ⟨k, hk⟩ := exists_nerveComparison twisted.{u}
  have := topologicalNerve_quasicategory twisted.{u}.topologicalCategory
  obtain ⟨l, hl⟩ := exists_reverse hk
  have hφ := ((hf.comp hg).comp hl).isEquivalence_mapHomotopyCategory
  obtain ⟨⟨a⟩, ⟨x⟩, h₁, h₂, h₃⟩ := exists_nontrivial_fixed_of_faithful ((f ≫ g) ≫ l)
    (⟨1⟩ : ULift.{u} (ZMod 2)) rfl (by
      rintro ⟨a, ha⟩
      exact absurd (congrArg ULift.down ha) (by decide : (1 : ZMod 2) ≠ 0))
  obtain ⟨b, hb⟩ := (by decide : ∀ a x : ZMod 4, a + a = 2 * x → signAct a x = x →
    ∃ b, a = 2 * b) a x (congrArg ULift.down h₂) (congrArg ULift.down h₃)
  exact h₁ ⟨⟨b⟩, congrArg ULift.up hb⟩

/-- No chain of equivalences joins the simplicial categories of the two crossed modules. -/
theorem not_areEquivalent_simplicialCategory :
    ¬ SimplicialFunctor.AreEquivalent split.{u}.simplicialCategory twisted.simplicialCategory :=
  fun h ↦ not_areEquivalent_topologicalCategory h.realization

private theorem areEquivalent_counit : SimplicialFunctor.AreEquivalent
    (coherentRealization.obj K.coherentNerve) K.simplicialCategory :=
  .rel _ _ ⟨_, coherentNerveCounit_isGeometricEquivalence K.simplicialCategory⟩

/-- No chain of categorical equivalences joins the coherent nerves of the two crossed modules. -/
theorem not_areEquivalent_coherentNerve :
    ¬ SimplicialMap.AreEquivalent split.{u}.coherentNerve twisted.coherentNerve :=
  fun h ↦ not_areEquivalent_simplicialCategory
    (((areEquivalent_counit split).symm.trans _ _ _ h.coherentRealization).trans _ _ _
      (areEquivalent_counit twisted))

/-- The two simplicial categories have equivalent H-enriched homotopy categories. -/
theorem homotopyEnrichment_simplicialCategory :
    AreEnrichedEquivalent Hₛ (simplicialGeometricHomotopyEnrichment split.{u}.simplicialCategory)
      (simplicialGeometricHomotopyEnrichment twisted.{u}.simplicialCategory) :=
  ⟨splitToTwistedHomotopyFunctor, splitToTwistedHomotopyFunctor_isEquivalence⟩

/-- The two coherent nerves have equivalent H-enriched homotopy categories. -/
theorem homotopyEnrichment_coherentNerve :
    AreEnrichedEquivalent Hₛ (SimplicialMap.homotopyEnrichment split.{u}.coherentNerve)
      (SimplicialMap.homotopyEnrichment twisted.{u}.coherentNerve) :=
  (AreEnrichedEquivalent.trans
    ⟨_, coherentNerveCounit_isGeometricEquivalence split.{u}.simplicialCategory⟩
    homotopyEnrichment_simplicialCategory).trans
      (AreEnrichedEquivalent.symm
        ⟨_, coherentNerveCounit_isGeometricEquivalence twisted.{u}.simplicialCategory⟩)

private theorem areEnrichedEquivalent_realization :
    AreEnrichedEquivalent H
      (TransportEnrichment cgRealizationOnHomotopyCategory.{u}
        (simplicialGeometricHomotopyEnrichment K.Delooping))
      (geometricHomotopyEnrichment K.topologicalCategory) :=
  ⟨_, geometricRealizationComparison_isEquivalence.{u, u, u} K.Delooping⟩

/-- The two topological categories have equivalent H-enriched homotopy categories. -/
theorem homotopyEnrichment_topologicalCategory :
    AreEnrichedEquivalent H (geometricHomotopyEnrichment split.{u}.topologicalCategory)
      (geometricHomotopyEnrichment twisted.{u}.topologicalCategory) := by
  refine ((areEnrichedEquivalent_realization split).symm.trans
    ⟨enrichedFunctorTransport cgRealizationOnHomotopyCategory.{u} splitToTwistedHomotopyFunctor,
      (EnrichedEquivalence.isEquivalence_iff _).2 ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩⟩).trans
    (areEnrichedEquivalent_realization twisted)
  · have := ((EnrichedEquivalence.isEquivalence_iff _).1
      splitToTwistedHomotopyFunctor_isEquivalence.{u}).1 x y
    exact Functor.map_isIso cgRealizationOnHomotopyCategory _
  · exact ⟨ForgetEnrichment.of _ (default : split.{u}.Delooping), ⟨Iso.refl y⟩⟩

end AbelianCrossedModule

/-! ### HTT Remark 1.1.3.8 -/

/-- **HTT Remark 1.1.3.8**, last assertion: the homotopy category hC does not determine a
topological category `C` up to equivalence. There are topological categories `C` and `D` with
equivalent H-enriched homotopy categories which are not joined by any chain of equivalences. -/
theorem TopologicalCategory.exists_homotopyEnrichment_equivalent_not_areEquivalent :
    ∃ C D : TopologicalCategory.{u, u},
      AreEnrichedEquivalent H (geometricHomotopyEnrichment C) (geometricHomotopyEnrichment D) ∧
        ¬ AreEquivalent C D :=
  ⟨_, _, AbelianCrossedModule.homotopyEnrichment_topologicalCategory,
    AbelianCrossedModule.not_areEquivalent_topologicalCategory⟩

/-- **HTT Remark 1.1.3.8** for fibrant simplicial categories: there are simplicial categories with
Kan hom objects and equivalent H-enriched homotopy categories which are not joined by any chain of
equivalences of simplicial categories, fibrant or not. -/
theorem SimplicialFunctor.exists_homotopyEnrichment_equivalent_not_areEquivalent :
    ∃ C D : SmallSimplicialCategory.{u},
      (∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) ∧ (∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) ∧
      AreEnrichedEquivalent Hₛ (simplicialGeometricHomotopyEnrichment C)
        (simplicialGeometricHomotopyEnrichment D) ∧ ¬ AreEquivalent C D :=
  ⟨_, _, AbelianCrossedModule.kanComplex_hom _, AbelianCrossedModule.kanComplex_hom _,
    AbelianCrossedModule.homotopyEnrichment_simplicialCategory,
    AbelianCrossedModule.not_areEquivalent_simplicialCategory⟩

/-- **HTT Remark 1.1.3.8** for ∞-categories: there are quasicategories with equivalent H-enriched
homotopy categories (Definition 1.1.5.14) which are not joined by any chain of categorical
equivalences of simplicial sets. -/
theorem SimplicialMap.exists_homotopyEnrichment_equivalent_not_areEquivalent :
    ∃ X Y : SSet.{u}, X.Quasicategory ∧ Y.Quasicategory ∧
      AreEnrichedEquivalent Hₛ (homotopyEnrichment X) (homotopyEnrichment Y) ∧
        ¬ AreEquivalent X Y :=
  ⟨_, _, AbelianCrossedModule.quasicategory_coherentNerve _,
    AbelianCrossedModule.quasicategory_coherentNerve _,
    AbelianCrossedModule.homotopyEnrichment_coherentNerve,
    AbelianCrossedModule.not_areEquivalent_coherentNerve⟩

end

end HigherToposTheory
