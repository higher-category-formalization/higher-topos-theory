module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter5.LocallySmallYoneda

import all HigherToposTheory.Chapter5.LocallySmallYoneda
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The ∞-category of spaces is not essentially small

[HTT Remark 1.2.16.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70)
(April 9, 2017, printed p. 52) ends with the sentence "We observe that S is a
large ∞-category and that Ŝ is even bigger." The module
`HigherToposTheory.Chapter1.InfinityCategoryOfSpaces` reads large as not small
up to isomorphism. Here it is read up to equivalence, in the sense of
[§1.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=69) and
Definition 5.4.1.3: an ∞-category is essentially small if it is categorically
equivalent to a small one.

As in `InfinityCategoryOfSpaces`, the universe U(κ) is `Type u` and the larger
universe U(κ′) is `Type (u + 1)`, so S is `spaces.{u}` in `SSet.{u + 1}` and Ŝ is
`largeSpaces.{u} = spaces.{u + 1}` in `SSet.{u + 2}`.

## S is large

§1.2.15 lists two conditions which together characterize the essentially small
∞-categories. The first is that the set of isomorphism classes of objects of
the homotopy category has cardinality `< κ`. It fails for S: the discrete
spaces realize every cardinal of `Type u` as a set of path components, and
path components are invariant under isomorphism in the homotopy category
(`not_small_isomorphismClasses_spaces`). Hence S is not essentially `κ`-small
for any cardinal `κ` of `Type u` (`not_isEssentiallyKappaSmall_spaces`) and is
not essentially small (`not_isEssentiallySmall_spaces`,
`not_isEssentiallySmallQuasicategory_spaces`).

## Ŝ is even bigger

In the larger universe S is small (`isEssentiallySmall_succ_spaces`) and Ŝ is
not essentially small (`not_isEssentiallySmall_largeSpaces`). To compare the
two, lift S to the universe of Ŝ, and write U(S) for the lift. No map
between U(S) and Ŝ, in either direction, is a categorical equivalence
(`not_categoricalEquivalences_uliftFunctor_spaces_largeSpaces`,
`not_categoricalEquivalences_largeSpaces_uliftFunctor_spaces`). The map
`spacesValueUniverseLift : U(S) ⟶ Ŝ` of
`HigherToposTheory.Chapter5.YonedaValueUniverse`, which lifts the universe of
each Kan complex, is fully faithful (`spacesValueUniverseLift_isFullyFaithful`
in `HigherToposTheory.Chapter5.LocallySmallYoneda`) and restricts to a
categorical equivalence onto the full subcategory of essentially small spaces
(`categoricalEquivalences_spacesValueUniverseLiftToEssSmall`). So S is
equivalent to a full subcategory of Ŝ, and by
`spacesValueUniverseLift_isFullyFaithful_and_not_categoricalEquivalences` the
inclusion is not an equivalence.

An object outside the essential image is the discrete space on `Type u`. A
discrete large space is essentially small exactly when its set of points is
small (`isEssentiallySmallSpace_discreteKan_iff`), so this one is not
(`not_isEssentiallySmallSpace_discreteKan_type`), and it is not isomorphic in
the homotopy category of Ŝ to the lift of any small space
(`isEmpty_iso_spacesValueUniverseLift_discreteKan_type`).

The second condition of §1.2.15, on the homotopy sets of the mapping spaces,
is not treated here.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.EssentiallySmallInfinityCategories
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### S is large -/

/-- The cardinality of the set of path components of a space depends only on
its isomorphism class in the homotopy category of `spaces`. -/
private noncomputable def componentsCardinal :
    isomorphismClasses.obj (Cat.of spaces.{u}.HomotopyCategory) → Cardinal.{u} :=
  Quotient.lift (fun c : spaces.{u}.HomotopyCategory ↦ Cardinal.mk (spacesπ₀.obj c))
    fun _ _ ⟨e⟩ ↦ Cardinal.mk_congr (spacesπ₀.mapIso e).toEquiv

/-- Every cardinal of `Type u` is the number of path components of a space. -/
private theorem componentsCardinal_surjective : Function.Surjective componentsCardinal.{u} := by
  intro c
  induction c using Cardinal.inductionOn with | _ A
  exact ⟨Quotient.mk _ (HomotopyCategory.mk (spaces.ofKan (discreteKan A))),
    Cardinal.mk_congr (π₀DiscreteKanEquiv A)⟩

/-- The first condition of HTT §1.2.15 for essential smallness fails for the
∞-category of spaces: the isomorphism classes of objects of its homotopy
category do not form a `u`-small set. The discrete spaces already realize
every cardinal of `Type u` as a set of path components. -/
theorem not_small_isomorphismClasses_spaces :
    ¬ Small.{u} (isomorphismClasses.obj (Cat.of spaces.{u}.HomotopyCategory)) := fun _ ↦
  not_small_cardinal.{u, u} (small_of_surjective componentsCardinal_surjective)

/-- The isomorphism classes of objects of the homotopy category of spaces are
not bounded by any cardinal of `Type u`. -/
theorem not_hasCardinalLT_isomorphismClasses_spaces (κ : Cardinal.{u}) :
    ¬ HasCardinalLT (isomorphismClasses.obj (Cat.of spaces.{u}.HomotopyCategory)) κ := fun h ↦
  not_small_isomorphismClasses_spaces h.small

/-- HTT Remark 1.2.16.4: the ∞-category of small spaces is not essentially
`κ`-small for any small cardinal `κ`. -/
theorem not_isEssentiallyKappaSmall_spaces (κ : Cardinal.{u}) :
    ¬ IsEssentiallyKappaSmall spaces.{u} κ := fun h ↦
  not_hasCardinalLT_isomorphismClasses_spaces κ
    (hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall h)

/-- HTT Remark 1.2.16.4: the ∞-category of small spaces is a large ∞-category.
It is not essentially small in the sense of Definition 5.4.1.3. -/
theorem not_isEssentiallySmall_spaces : ¬ IsEssentiallySmall.{u} spaces.{u} := fun h ↦
  not_small_isomorphismClasses_spaces (small_isomorphismClasses_of_isEssentiallySmall h)

/-- HTT Remark 1.2.16.4: the ∞-category of small spaces is not categorically
equivalent to a quasicategory whose simplices form small sets. -/
theorem not_isEssentiallySmallQuasicategory_spaces :
    ¬ IsEssentiallySmallQuasicategory.{u} spaces.{u} := fun h ↦
  not_isEssentiallySmall_spaces ((isEssentiallySmall_iff_isEssentiallySmallQuasicategory _).2 h)

/-! ### Ŝ is even bigger -/

/-- In the larger universe the ∞-category of small spaces is small, hence
essentially small. -/
theorem isEssentiallySmall_succ_spaces : IsEssentiallySmall.{u + 1} spaces.{u} :=
  (isEssentiallySmall_iff_isEssentiallySmallQuasicategory _).2
    ⟨spaces.{u}, fun _ ↦ inferInstance, inferInstance, 𝟙 _,
      MorphismProperty.id_mem _ _⟩

/-- The lift of the ∞-category of small spaces to the universe of the large
spaces is essentially small for the larger universe. -/
theorem isEssentiallySmall_succ_uliftFunctor_spaces :
    IsEssentiallySmall.{u + 1} ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) :=
  (isEssentiallySmall_iff_isEssentiallySmallQuasicategory _).2
    ⟨_, fun _ ↦ inferInstanceAs (Small.{u + 1} (ULift.{u + 2} _)),
      (quasicategory_ulift_iff _).2 inferInstance, 𝟙 _, MorphismProperty.id_mem _ _⟩

/-- HTT Remark 1.2.16.4: the ∞-category of large spaces is not essentially
small, even for the larger universe in which the ∞-category of small spaces is
small. -/
theorem not_isEssentiallySmall_largeSpaces : ¬ IsEssentiallySmall.{u + 1} largeSpaces.{u} :=
  not_isEssentiallySmall_spaces.{u + 1}

/-- HTT Remark 1.2.16.4: no map from the ∞-category of small spaces to the
∞-category of large spaces is a categorical equivalence. -/
theorem not_categoricalEquivalences_uliftFunctor_spaces_largeSpaces
    (f : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ largeSpaces.{u}) :
    ¬ categoricalEquivalences f := fun hf ↦
  not_isEssentiallySmall_largeSpaces
    (isEssentiallySmall_succ_uliftFunctor_spaces.of_categoricalEquivalence
      (.of_categoricalEquivalences f hf))

/-- HTT Remark 1.2.16.4: no map from the ∞-category of large spaces to the
∞-category of small spaces is a categorical equivalence. -/
theorem not_categoricalEquivalences_largeSpaces_uliftFunctor_spaces
    (g : largeSpaces.{u} ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) :
    ¬ categoricalEquivalences g := fun hg ↦
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  not_isEssentiallySmall_largeSpaces
    ((isEssentiallySmall_iff_of_categoricalEquivalence (.of_categoricalEquivalences g hg)).2
      isEssentiallySmall_succ_uliftFunctor_spaces)

/-- HTT Remark 1.2.16.4: the universe lift from small spaces to large spaces
is fully faithful and is not a categorical equivalence. So the ∞-category of
small spaces is equivalent to a proper full subcategory of the ∞-category of
large spaces. -/
theorem spacesValueUniverseLift_isFullyFaithful_and_not_categoricalEquivalences :
    SimplicialMap.IsFullyFaithful spacesValueUniverseLift.{u} ∧
      ¬ categoricalEquivalences spacesValueUniverseLift.{u} :=
  ⟨spacesValueUniverseLift_isFullyFaithful,
    not_categoricalEquivalences_uliftFunctor_spaces_largeSpaces _⟩

/-! ### A large space which is not equivalent to a small one -/

/-- An essentially small space has a small set of path components. -/
theorem IsEssentiallySmallSpace.small_π₀ {X : SSet.{u + 1}} (h : IsEssentiallySmallSpace.{u} X) :
    Small.{u} (π₀ X) := by
  obtain ⟨K, hK, -, f, hf⟩ := h
  have : Small.{u} (K _⦋0⦌) := hK _
  have : Small.{u} (π₀ K) := small_of_surjective π₀.mk_surjective
  have := simplicialGeometricWeakEquivalences_invertedBy_components f hf
  exact small_of_surjective (f := mapπ₀ f)
    ((isIso_iff_bijective (π₀Functor.map f)).1 inferInstance).2

/-- A discrete large space is essentially small exactly when its set of points
is small. -/
theorem isEssentiallySmallSpace_discreteKan_iff (A : Type (u + 1)) :
    IsEssentiallySmallSpace.{u} (discreteKan A).obj ↔ Small.{u} A :=
  ⟨fun h ↦ have := h.small_π₀
    (small_congr (π₀DiscreteKanEquiv A)).1 inferInstance,
    fun h ↦ ⟨_, fun _ ↦ h, (discreteKan A).property, 𝟙 _,
      simplicialGeometricWeakEquivalences.of_isIso (𝟙 _)⟩⟩

/-- The discrete space on the set of all small sets is not essentially small:
its path components are the small sets. -/
theorem not_isEssentiallySmallSpace_discreteKan_type :
    ¬ IsEssentiallySmallSpace.{u} (discreteKan (Type u)).obj := fun h ↦
  not_small_type.{u, u} ((isEssentiallySmallSpace_discreteKan_iff _).1 h)

/-- HTT Remark 1.2.16.4: the discrete space on the set of all small sets is a
large space which is not equivalent to the universe lift of any small space.
This is an object of the ∞-category of large spaces outside the essential
image of the ∞-category of small spaces. -/
theorem isEmpty_iso_spacesValueUniverseLift_discreteKan_type
    (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    IsEmpty (HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan (Type u)))) := by
  refine ⟨fun e ↦ ?_⟩
  have hx : IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) x)).obj := by
    rw [← spacesValueUniverseLiftToEssSmall_ι]
    exact (mem_fullSubcategory_obj_zero _ _).1
      (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) x).property
  have : Small.{u} (spacesπ₀.obj (HomotopyCategory.mk
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌) x))) := hx.small_π₀
  exact not_small_type.{u, u} ((small_congr
    ((spacesπ₀.mapIso e).toEquiv.trans (π₀DiscreteKanEquiv (Type u)))).1 inferInstance)

end HigherToposTheory
