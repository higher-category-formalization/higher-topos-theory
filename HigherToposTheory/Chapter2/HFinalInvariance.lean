module

public import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
public import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter1.CoherentRealizationComponents
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter1.TopologicalEquivalenceCriterion

/-!
# Invariance of final and initial objects

[HTT Remark 1.2.12.2, printed p. 45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63)
(April 9, 2017) observes that Definition 1.2.12.1 only sees the homotopy category hC as a
category enriched over H. Finality is therefore preserved by equivalences and by changes of
model. Every statement below has an initial form as well, for the dual notion of
Remark 1.2.12.6.

In each model, an equivalence is by definition a functor whose induced functor of H-enriched
homotopy categories is an enriched equivalence: Definition 1.1.3.6 for topological categories,
Definition 1.1.4.4 for simplicial categories and Definition 1.1.5.14 for simplicial sets. So the
invariance is a statement about enriched categories over an arbitrary monoidal base, proved
first in that generality. The Book states Definition 1.1.3.6 as the abbreviation
`TopologicalCategory.IsGeometricEquivalence F` for
`EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F)`, and the topological
statements below use the unfolded form.

* An enriched equivalence preserves and reflects final objects, and so does an isomorphism of
  objects of the underlying ordinary category.
* Changing the base along a lax monoidal functor that preserves and reflects final objects,
  for instance a monoidal equivalence, does not change which objects are final.

Specializing gives the two readings of the remark.

* Equivalences preserve and reflect final objects in all three models. Two objects that are
  isomorphic in the ordinary homotopy category are final together: the path-component category
  for a topological category, the component category for a simplicial category and the
  ordinary homotopy category for a simplicial set. Each is identified with the underlying
  category of the H-enrichment.
* Singular complexes and geometric realization of hom objects pass between topological and
  simplicial categories without changing the final objects. The two presentations of H are
  compared by the canonical monoidal localization squares. A vertex of a simplicial set is
  final exactly when its object is final in the coherent realization C[S], by definition, and
  hence exactly when it is final in the topological category |C[S]|.

A Joyal equivalence preserves and reflects final vertices once the map of
Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. The Book proves
that premise as `simplicialGeometricWeakEquivalences_rightMappingComparison`; the statements
here keep it as a hypothesis so as not to import the necklace stack.

The passage from a simplicial category to its coherent nerve, and from a topological category
to its topological nerve, is not covered here. It needs the counit C[N(C)] ⟶ C to be an
equivalence for every locally Kan simplicial category C.
-/

public section

open CategoryTheory Limits MonoidalCategory EnrichedCategory SSet Opposite
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u v w v₁ v₂ w₁ w₂

namespace HigherToposTheory

noncomputable section

/-! ### Enriched categories over an arbitrary base -/

section Generic

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type v₁} {D : Type v₂} [EnrichedCategory V C] [EnrichedCategory V D]

/-- Objects isomorphic in the underlying category are final together. -/
theorem isEnrichedFinal_iff_of_iso {c c' : C}
    (e : ForgetEnrichment.of V c ≅ ForgetEnrichment.of V c') :
    IsEnrichedFinal V c ↔ IsEnrichedFinal V c' := by
  refine forall_congr' fun d ↦ ⟨fun ⟨t⟩ ↦ ⟨?_⟩, fun ⟨t⟩ ↦ ⟨?_⟩⟩
  · exact t.ofIso (Iso.eHomCongr V (Iso.refl (ForgetEnrichment.of V d)) e)
  · exact t.ofIso (Iso.eHomCongr V (Iso.refl (ForgetEnrichment.of V d)) e.symm)

/-- Objects isomorphic in the underlying category are initial together. -/
theorem isEnrichedInitial_iff_of_iso {c c' : C}
    (e : ForgetEnrichment.of V c ≅ ForgetEnrichment.of V c') :
    IsEnrichedInitial V c ↔ IsEnrichedInitial V c' := by
  refine forall_congr' fun d ↦ ⟨fun ⟨t⟩ ↦ ⟨?_⟩, fun ⟨t⟩ ↦ ⟨?_⟩⟩
  · exact t.ofIso (Iso.eHomCongr V e (Iso.refl (ForgetEnrichment.of V d)))
  · exact t.ofIso (Iso.eHomCongr V e.symm (Iso.refl (ForgetEnrichment.of V d)))

/-- An enriched equivalence preserves and reflects final objects. Full faithfulness compares
the homs between objects in its image, and essential surjectivity reaches every source. -/
theorem isEnrichedFinal_iff_of_isEquivalence {F : EnrichedFunctor V C D}
    (hF : EnrichedEquivalence.IsEquivalence F) (c : C) :
    IsEnrichedFinal V (F.obj c) ↔ IsEnrichedFinal V c := by
  obtain ⟨ff, _⟩ := (EnrichedEquivalence.isEquivalence_iff F).1 hF
  constructor
  · intro h d
    obtain ⟨t⟩ := h (F.obj d)
    exact ⟨t.ofIso (EnrichedEquivalence.homIso F ff d c).symm⟩
  · intro h d
    let d' := F.forget.objPreimage (ForgetEnrichment.of V d)
    obtain ⟨t⟩ := h (ForgetEnrichment.to V d')
    refine ⟨(t.ofIso (EnrichedEquivalence.homIso F ff _ c)).ofIso ?_⟩
    exact Iso.eHomCongr V (F.forget.objObjPreimageIso (ForgetEnrichment.of V d))
      (Iso.refl (ForgetEnrichment.of V (F.obj c)))

/-- An enriched equivalence preserves and reflects initial objects. -/
theorem isEnrichedInitial_iff_of_isEquivalence {F : EnrichedFunctor V C D}
    (hF : EnrichedEquivalence.IsEquivalence F) (c : C) :
    IsEnrichedInitial V (F.obj c) ↔ IsEnrichedInitial V c := by
  obtain ⟨ff, _⟩ := (EnrichedEquivalence.isEquivalence_iff F).1 hF
  constructor
  · intro h d
    obtain ⟨t⟩ := h (F.obj d)
    exact ⟨t.ofIso (EnrichedEquivalence.homIso F ff c d).symm⟩
  · intro h d
    let d' := F.forget.objPreimage (ForgetEnrichment.of V d)
    obtain ⟨t⟩ := h (ForgetEnrichment.to V d')
    refine ⟨(t.ofIso (EnrichedEquivalence.homIso F ff c _)).ofIso ?_⟩
    exact Iso.eHomCongr V (Iso.refl (ForgetEnrichment.of V (F.obj c)))
      (F.forget.objObjPreimageIso (ForgetEnrichment.of V d))

end Generic

section ChangeOfBase

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {W : Type w₁} [Category.{w₂} W] [MonoidalCategory W] (Φ : V ⥤ W) [Φ.LaxMonoidal]
  [PreservesLimit (Functor.empty.{0} V) Φ] [ReflectsLimit (Functor.empty.{0} V) Φ]
  {C : Type v₁} [EnrichedCategory V C]

/-- Change of base along a lax monoidal functor that preserves and reflects final objects,
for instance a monoidal equivalence, does not change the final objects. -/
theorem isEnrichedFinal_transport_iff (c : C) :
    IsEnrichedFinal W (C := TransportEnrichment Φ C) c ↔ IsEnrichedFinal V c :=
  forall_congr' fun _ ↦ ⟨fun ⟨t⟩ ↦ ⟨IsTerminal.isTerminalOfObj Φ _ t⟩,
    fun ⟨t⟩ ↦ ⟨IsTerminal.isTerminalObj Φ _ t⟩⟩

/-- Change of base along a lax monoidal functor that preserves and reflects final objects
does not change the initial objects. -/
theorem isEnrichedInitial_transport_iff (c : C) :
    IsEnrichedInitial W (C := TransportEnrichment Φ C) c ↔ IsEnrichedInitial V c :=
  forall_congr' fun _ ↦ ⟨fun ⟨t⟩ ↦ ⟨IsTerminal.isTerminalOfObj Φ _ t⟩,
    fun ⟨t⟩ ↦ ⟨IsTerminal.isTerminalObj Φ _ t⟩⟩

end ChangeOfBase

/-! ### Topological categories -/

namespace TopologicalCategory

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}

/-- **HTT Remark 1.2.12.2** for Definition 1.1.3.6: an equivalence of topological categories
preserves and reflects final objects. Definition 1.1.3.6 is read as
`EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F)`: the induced functor of
H-enriched homotopy categories is an enriched equivalence. -/
theorem isHFinal_iff_of_isGeometricEquivalence
    {F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D}
    (hF : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F)) (x : C) :
    IsHFinal (F.obj x) ↔ IsHFinal x :=
  isEnrichedFinal_iff_of_isEquivalence hF x

/-- An equivalence of topological categories preserves and reflects initial objects. -/
theorem isHInitial_iff_of_isGeometricEquivalence
    {F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D}
    (hF : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F)) (x : C) :
    IsHInitial (F.obj x) ↔ IsHInitial x :=
  isEnrichedInitial_iff_of_isEquivalence hF x

/-- Objects isomorphic in the path-component category hC are final together. -/
theorem isHFinal_iff_of_homotopyCategoryIso {x y : C} (e : toHo x ≅ toHo y) :
    IsHFinal x ↔ IsHFinal y :=
  isEnrichedFinal_iff_of_iso ((compareComponents C).mapIso e)

/-- Objects isomorphic in the path-component category hC are initial together. -/
theorem isHInitial_iff_of_homotopyCategoryIso {x y : C} (e : toHo x ≅ toHo y) :
    IsHInitial x ↔ IsHInitial y :=
  isEnrichedInitial_iff_of_iso ((compareComponents C).mapIso e)

/-- **HTT Remark 1.2.12.2**, from topological to simplicial categories: an object is final
exactly when it is final after taking singular complexes of the hom spaces. -/
theorem isHFinal_iff_singular (x : C) :
    IsHFinal x ↔ HigherToposTheory.IsHFinal (C := singularEnrichment C) x :=
  (isEnrichedFinal_transport_iff cgSingularOnHomotopyCategory
    (C := geometricHomotopyEnrichment C) x).symm.trans
    (isEnrichedFinal_iff_of_isEquivalence
      (geometricSingularComparison_isEquivalence.{u, v, u} C) x).symm

/-- An object is initial exactly when it is initial after taking singular complexes of the
hom spaces. -/
theorem isHInitial_iff_singular (x : C) :
    IsHInitial x ↔ HigherToposTheory.IsHInitial (C := singularEnrichment C) x :=
  (isEnrichedInitial_transport_iff cgSingularOnHomotopyCategory
    (C := geometricHomotopyEnrichment C) x).symm.trans
    (isEnrichedInitial_iff_of_isEquivalence
      (geometricSingularComparison_isEquivalence.{u, v, u} C) x).symm

end TopologicalCategory

/-! ### Simplicial categories -/

section SimplicialCategory

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- **HTT Remark 1.2.12.2** for Definition 1.1.4.4: an equivalence of simplicial categories
preserves and reflects final objects. -/
theorem isHFinal_iff_of_isGeometricEquivalence {F : EnrichedFunctor SSet.{u} C D}
    (hF : SimplicialFunctor.IsGeometricEquivalence F) (x : C) :
    IsHFinal (F.obj x) ↔ IsHFinal x :=
  isEnrichedFinal_iff_of_isEquivalence hF x

/-- An equivalence of simplicial categories preserves and reflects initial objects. -/
theorem isHInitial_iff_of_isGeometricEquivalence {F : EnrichedFunctor SSet.{u} C D}
    (hF : SimplicialFunctor.IsGeometricEquivalence F) (x : C) :
    IsHInitial (F.obj x) ↔ IsHInitial x :=
  isEnrichedInitial_iff_of_isEquivalence hF x

/-- Objects isomorphic in the component category hC are final together. -/
theorem isHFinal_iff_of_componentIso {x y : C} (e : of.{u} x ≅ of.{u} y) :
    IsHFinal x ↔ IsHFinal y :=
  isEnrichedFinal_iff_of_iso ((SimplicialFunctor.geometricComponentComparison C).mapIso e)

/-- Objects isomorphic in the component category hC are initial together. -/
theorem isHInitial_iff_of_componentIso {x y : C} (e : of.{u} x ≅ of.{u} y) :
    IsHInitial x ↔ IsHInitial y :=
  isEnrichedInitial_iff_of_iso ((SimplicialFunctor.geometricComponentComparison C).mapIso e)

/-- **HTT Remark 1.2.12.2**, from simplicial to topological categories: an object is final
exactly when it is final after geometric realization of the hom objects. -/
theorem isHFinal_iff_realization (x : C) :
    IsHFinal x ↔ TopologicalCategory.IsHFinal (C := cgRealizationEnrichment C) x :=
  (isEnrichedFinal_transport_iff cgRealizationOnHomotopyCategory
    (C := simplicialGeometricHomotopyEnrichment C) x).symm.trans
    (isEnrichedFinal_iff_of_isEquivalence
      (geometricRealizationComparison_isEquivalence.{u, v, u} C) x).symm

/-- An object is initial exactly when it is initial after geometric realization of the hom
objects. -/
theorem isHInitial_iff_realization (x : C) :
    IsHInitial x ↔ TopologicalCategory.IsHInitial (C := cgRealizationEnrichment C) x :=
  (isEnrichedInitial_transport_iff cgRealizationOnHomotopyCategory
    (C := simplicialGeometricHomotopyEnrichment C) x).symm.trans
    (isEnrichedInitial_iff_of_isEquivalence
      (geometricRealizationComparison_isEquivalence.{u, v, u} C) x).symm

end SimplicialCategory

/-! ### Simplicial sets -/

namespace SimplicialMap

variable {X Y : SSet.{u}}

/-- **HTT Remark 1.2.12.2**, from simplicial sets to simplicial categories: a vertex is final
exactly when its object is final in the coherent realization. This is Definition 1.2.12.1
read through Definition 1.1.5.14. -/
theorem isHFinal_iff_simplicial (y : X _⦋0⦌) :
    IsHFinal y ↔ HigherToposTheory.IsHFinal (C := coherentRealization.obj X)
      (vertex coherentRealization coherentRealizationObjectsIso y) :=
  Iff.rfl

/-- A vertex is initial exactly when its object is initial in the coherent realization. -/
theorem isHInitial_iff_simplicial (x : X _⦋0⦌) :
    IsHInitial x ↔ HigherToposTheory.IsHInitial (C := coherentRealization.obj X)
      (vertex coherentRealization coherentRealizationObjectsIso x) :=
  Iff.rfl

/-- A vertex is final exactly when its object is final in the topological category obtained
by realizing the coherent realization, as in Remark 1.1.5.17. -/
theorem isHFinal_iff_topological (y : X _⦋0⦌) :
    IsHFinal y ↔ TopologicalCategory.IsHFinal
      (C := cgRealizationEnrichment (coherentRealization.obj X))
      (vertex coherentRealization coherentRealizationObjectsIso y) :=
  isHFinal_iff_realization (C := coherentRealization.obj X) _

/-- A vertex is initial exactly when its object is initial in the realized topological
category. -/
theorem isHInitial_iff_topological (x : X _⦋0⦌) :
    IsHInitial x ↔ TopologicalCategory.IsHInitial
      (C := cgRealizationEnrichment (coherentRealization.obj X))
      (vertex coherentRealization coherentRealizationObjectsIso x) :=
  isHInitial_iff_realization (C := coherentRealization.obj X) _

/-- **HTT Remark 1.2.12.2** for Definition 1.1.5.14: a categorical equivalence of simplicial
sets preserves and reflects final vertices. -/
theorem isHFinal_iff_of_isCategoricalEquivalence {f : X ⟶ Y} (hf : IsCategoricalEquivalence f)
    (y : X _⦋0⦌) : IsHFinal (f.app (op ⦋0⦌) y) ↔ IsHFinal y := by
  have h := isEnrichedFinal_iff_of_isEquivalence hf (homotopyEnrichmentVertex X y)
  rwa [show (homotopyEnrichedFunctor f).obj (homotopyEnrichmentVertex X y) =
      homotopyEnrichmentVertex Y (f.app (op ⦋0⦌) y) from
    vertex_map coherentRealization coherentRealizationObjectsIso f y] at h

/-- A categorical equivalence of simplicial sets preserves and reflects initial vertices. -/
theorem isHInitial_iff_of_isCategoricalEquivalence {f : X ⟶ Y} (hf : IsCategoricalEquivalence f)
    (x : X _⦋0⦌) : IsHInitial (f.app (op ⦋0⦌) x) ↔ IsHInitial x := by
  have h := isEnrichedInitial_iff_of_isEquivalence hf (homotopyEnrichmentVertex X x)
  rwa [show (homotopyEnrichedFunctor f).obj (homotopyEnrichmentVertex X x) =
      homotopyEnrichmentVertex Y (f.app (op ⦋0⦌) x) from
    vertex_map coherentRealization coherentRealizationObjectsIso f x] at h

/-- An isomorphism in the ordinary homotopy category of `X` lifts to an isomorphism of the
corresponding objects of the component category of the coherent realization. -/
private def componentIsoOfHomotopyCategoryIso {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    of.{u} (C := coherentRealization.obj X)
        (vertex coherentRealization coherentRealizationObjectsIso x) ≅
      of.{u} (vertex coherentRealization coherentRealizationObjectsIso y) :=
  have : (coherentRealizationComponentsIso.hom.app X).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (coherentRealizationComponentsIso.app X)).isEquivalence_functor
  (coherentRealizationComponentsIso.hom.app X).toFunctor.preimageIso
    (eqToIso (coherentRealizationComponentsIso_vertex x) ≪≫ e ≪≫
      eqToIso (coherentRealizationComponentsIso_vertex y).symm)

/-- Vertices isomorphic in the ordinary homotopy category are final together. -/
theorem isHFinal_iff_of_homotopyCategoryIso {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) : IsHFinal x ↔ IsHFinal y :=
  isHFinal_iff_of_componentIso (C := coherentRealization.obj X)
    (componentIsoOfHomotopyCategoryIso e)

/-- Vertices isomorphic in the ordinary homotopy category are initial together. -/
theorem isHInitial_iff_of_homotopyCategoryIso {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) : IsHInitial x ↔ IsHInitial y :=
  isHInitial_iff_of_componentIso (C := coherentRealization.obj X)
    (componentIsoOfHomotopyCategoryIso e)

/-- A Joyal equivalence preserves and reflects final vertices, given that the map of
HTT Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. -/
theorem isHFinal_iff_of_categoricalEquivalences_of_rightMappingComparison
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {f : X ⟶ Y} (hf : categoricalEquivalences f) (y : X _⦋0⦌) :
    IsHFinal (f.app (op ⦋0⦌) y) ↔ IsHFinal y :=
  isHFinal_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_of_categoricalEquivalences H f hf) y

/-- A Joyal equivalence preserves and reflects initial vertices, given that the map of
HTT Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. -/
theorem isHInitial_iff_of_categoricalEquivalences_of_rightMappingComparison
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {f : X ⟶ Y} (hf : categoricalEquivalences f) (x : X _⦋0⦌) :
    IsHInitial (f.app (op ⦋0⦌) x) ↔ IsHInitial x :=
  isHInitial_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_of_categoricalEquivalences H f hf) x

end SimplicialMap

end

end HigherToposTheory
