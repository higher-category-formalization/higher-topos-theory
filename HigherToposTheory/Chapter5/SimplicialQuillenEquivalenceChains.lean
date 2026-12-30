module

public import HigherToposTheory.Chapter5.DerivedQuillenEquivalences

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SimplicialTensorMate
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter6.RightFibrationLocalizations

/-!
# Chains of simplicial Quillen equivalences

[HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930) (April 2017, printed
p. 912) says that the ∞-categories `N(A°)` and `N(B°)` of two combinatorial simplicial model
categories are equivalent if and only if `A` and `B` can be joined by a chain of simplicial Quillen
equivalences. This file proves the implication from the chain to the equivalence. It holds for all
simplicial model categories: they need not be combinatorial.

For one simplicial Quillen equivalence `F : A ⇄ B : G`, both functors of the adjunction
`N(A°) ⇄ N(B°)` of HTT Proposition 5.2.4.6 are categorical equivalences. On homotopy categories
they are the total derived functors of `F` and `G`, by HTT Remark 5.2.4.7. A chain gives a composite
of such functors, where a step in the wrong direction contributes an inverse up to homotopy.

## Corrections to the source

* The words "if" and "only if" are interchanged in the last sentence of the remark. The assertion
  attributed there to Corollary A.3.1.12 is the "if" direction, which is the one proved here.
* Corollary A.3.1.12 (printed p. 856) assumes that every object of the source of the left adjoint is
  cofibrant. The remark has no such assumption, so the corollary does not suffice. Without it `G`
  need not preserve bifibrant objects, and `N(B°) ⟶ N(A°)` is not given by restricting `G`. The
  adjunction of Proposition 5.2.4.6 is used instead.

The converse, which the source attributes to the methods of Dugger, is not proved here.

## Main definitions and results

- `categoricalEquivalences_iff_isEquivalence_leftDerived`: the functor `N(A°) ⟶ N(B°)` of a
  simplicial Quillen adjunction is a categorical equivalence if and only if the adjunction is a
  Quillen equivalence.
- `categoricalEquivalences_of_isAssociatedRight`: the right adjoint `N(B°) ⟶ N(A°)` of a simplicial
  Quillen equivalence is a categorical equivalence.
- `exists_adjoint_equivalences_onNerves`: both statements for the nerves without a universe lift.
- `SimplicialModelCat`, `SimplicialModelCat.IsQuillenEquivalentTo`, `SimplicialModelCat.IsJoinedTo`:
  simplicial model categories, simplicial Quillen equivalences and chains of them.
- `SimplicialModelCat.IsJoinedTo.exists_categoricalEquivalence`: the "if" direction of the remark.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

universe u v w

namespace HigherToposTheory

/-- A categorical equivalence between ∞-categories has an inverse which is a categorical
equivalence. -/
private theorem exists_categoricalEquivalence_symm {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f) :
    ∃ g : D ⟶ C, categoricalEquivalences g := by
  obtain ⟨g, h, h'⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h', h⟩⟩

namespace SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

/-- The nerve of the bifibrant objects of a simplicial model category is an ∞-category. -/
theorem quasicategory_nerve_bifibrantCategory {C : Type v} [EnrichedCategory V C]
    [ModelCategory (U C)] (hC : IsSimplicialModelCategory.{u} (U C)) :
    (nerve (BifibrantCategory C)).Quasicategory := by
  obtain ⟨T, hT⟩ := hC
  let : ModelCategory V := kanQuillenModelCategory
  refine @CategoryTheory.SimplicialNerve.quasicategory (U (BifibrantCategory C)) _ _ fun x y ↦ ?_
  have : IsCofibrant (ForgetEnrichment.of V x.val) := x.property.1
  have : IsFibrant (ForgetEnrichment.of V y.val) := y.property.2
  have h := (T.enrichedModelTensors hT).hom_isFibrant (X := ForgetEnrichment.of V x.val)
    (Y := ForgetEnrichment.of V y.val)
  rwa [HomotopicalAlgebra.isFibrant_iff] at h

section OneStep

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] {F : EnrichedFunctor V C D}
  {G : EnrichedFunctor V D C} {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
  (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
  {f : (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)) ⟶
    (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))}
  {g : (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D)) ⟶
    (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C))}

include q A hC hD

/-- The functor `N(C°) ⟶ N(D°)` associated to a simplicial Quillen adjunction by HTT Proposition
5.2.4.6 is a categorical equivalence if and only if the adjunction is a Quillen equivalence. No
object is assumed to be cofibrant. -/
theorem categoricalEquivalences_iff_isEquivalence_leftDerived
    (hf : (correspondence F).IsAssociatedLeft f) :
    categoricalEquivalences f ↔ q.leftDerived.IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun _ ↦ categoricalEquivalences_of_isAssociatedLeft q A hC hD hf⟩
  obtain ⟨α⟩ := nonempty_leftDerivedIso q A hC hD hf
  have : (mapHomotopyCategory f).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2
      h).isEquivalence_mapHomotopyCategory
  have : (liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived).IsEquivalence :=
    Functor.isEquivalence_of_iso α.symm
  exact Functor.isEquivalence_of_comp_left (liftedNerveToLocalization.{u, v, max u v w} hC) _

/-- The right adjoint `N(D°) ⟶ N(C°)` associated to a simplicial Quillen equivalence is a
categorical equivalence. In contrast to HTT Corollary A.3.1.12, the objects of `C` need not be
cofibrant. -/
theorem categoricalEquivalences_of_isAssociatedRight [q.leftDerived.IsEquivalence]
    (hg : (correspondence F).IsAssociatedRight g) : categoricalEquivalences g := by
  obtain ⟨f, _, hf, -⟩ := exists_originalDerivedTransitions q A hC hD
  let H := originalAdjunction q A hC hD
  have := H.sourceQuasicategory
  have := H.targetQuasicategory
  have h : IsQuasicategoryLeftAdjoint f g := ⟨H, hf, hg⟩
  exact h.categoricalEquivalences_right (categoricalEquivalences_of_isAssociatedLeft q A hC hD hf)

end OneStep

section LiteralNerves

variable {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] {F : EnrichedFunctor V C D}
  {G : EnrichedFunctor V D C} {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
  (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
  {f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory D)}
  {g : nerve (BifibrantCategory D) ⟶ nerve (BifibrantCategory C)}

include q A hC hD

/-- The left adjoint `N(C°) ⟶ N(D°)` of a simplicial Quillen equivalence is a categorical
equivalence, if the objects of `C` and `D` lie in one universe. -/
theorem categoricalEquivalences_of_isAssociatedLeft_onNerves [q.leftDerived.IsEquivalence]
    (hf : (originalAdjunctionOnNerves q A hC hD).IsAssociatedLeft f) :
    categoricalEquivalences f := by
  let H := originalAdjunctionOnNerves q A hC hD
  have := H.sourceQuasicategory
  have := H.targetQuasicategory
  obtain ⟨g, hg⟩ := H.exists_isAssociatedRight H.cartesian
  obtain ⟨⟨K, hK⟩, ⟨J, hJ⟩⟩ := And.intro hf hg
  obtain ⟨α, -⟩ := exists_derivedFunctor_comparison_onNerves q A hC hD K hK J hJ
  have : (mapHomotopyCategory f ⋙ bifibrantNerveToLocalization hD).IsEquivalence :=
    Functor.isEquivalence_of_iso α
  have : (mapHomotopyCategory f).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ (bifibrantNerveToLocalization hD)
  exact IsQuasicategoryLeftAdjoint.categoricalEquivalences_left (g := g) ⟨H, hf, hg⟩

/-- The right adjoint `N(D°) ⟶ N(C°)` of a simplicial Quillen equivalence is a categorical
equivalence, if the objects of `C` and `D` lie in one universe. -/
theorem categoricalEquivalences_of_isAssociatedRight_onNerves [q.leftDerived.IsEquivalence]
    (hg : (originalAdjunctionOnNerves q A hC hD).IsAssociatedRight g) :
    categoricalEquivalences g := by
  let H := originalAdjunctionOnNerves q A hC hD
  have := H.sourceQuasicategory
  have := H.targetQuasicategory
  obtain ⟨f, hf⟩ := H.exists_isAssociatedLeft H.cocartesian
  exact IsQuasicategoryLeftAdjoint.categoricalEquivalences_right (f := f) ⟨H, hf, hg⟩
    (categoricalEquivalences_of_isAssociatedLeft_onNerves q A hC hD hf)

/-- A simplicial Quillen equivalence gives adjoint functors between `N(C°)` and `N(D°)`, by HTT
Proposition 5.2.4.6, and both are categorical equivalences. -/
theorem exists_adjoint_equivalences_onNerves [q.leftDerived.IsEquivalence] :
    ∃ (f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory D))
      (g : nerve (BifibrantCategory D) ⟶ nerve (BifibrantCategory C)),
      (originalAdjunctionOnNerves q A hC hD).IsAssociatedLeft f ∧
        (originalAdjunctionOnNerves q A hC hD).IsAssociatedRight g ∧
          categoricalEquivalences f ∧ categoricalEquivalences g := by
  let H := originalAdjunctionOnNerves q A hC hD
  have := H.sourceQuasicategory
  have := H.targetQuasicategory
  obtain ⟨f, hf⟩ := H.exists_isAssociatedLeft H.cocartesian
  obtain ⟨g, hg⟩ := H.exists_isAssociatedRight H.cartesian
  exact ⟨f, g, hf, hg, categoricalEquivalences_of_isAssociatedLeft_onNerves q A hC hD hf,
    categoricalEquivalences_of_isAssociatedRight_onNerves q A hC hD hg⟩

end LiteralNerves

end SplitUniverseQuillen.ObjectPresentation

open SplitUniverseQuillen SplitUniverseQuillen.ObjectPresentation

/-- A simplicial model category with objects in `Type v` and mapping spaces in `SSet.{u}`. The model
structure is given on the underlying ordinary category. -/
structure SimplicialModelCat where
  /-- The type of objects. -/
  carrier : Type v
  [enriched : EnrichedCategory SSet.{u} carrier]
  [model : ModelCategory (ForgetEnrichment SSet.{u} carrier)]
  isSimplicial : IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} carrier)

namespace SimplicialModelCat

attribute [instance] enriched model

/-- The underlying ∞-category `N(X°)`: the simplicial nerve of the full subcategory of bifibrant
objects. -/
@[expose] def bifibrantNerve (X : SimplicialModelCat.{u, v}) : SSet.{max u v} :=
  nerve (BifibrantCategory X.carrier)

/-- There is a simplicial Quillen equivalence with left adjoint `X ⟶ Y`. -/
@[expose] def IsQuillenEquivalentTo (X Y : SimplicialModelCat.{u, v}) : Prop :=
  ∃ (F : EnrichedFunctor SSet.{u} X.carrier Y.carrier)
    (G : EnrichedFunctor SSet.{u} Y.carrier X.carrier) (adj : F.forget ⊣ G.forget)
    (q : IsQuillenAdjunction adj),
    Nonempty (ObjectPresentation.Adjunction F G) ∧ q.leftDerived.IsEquivalence

/-- `X` and `Y` are joined by a chain of simplicial Quillen equivalences. The left adjoints of the
steps may point in either direction. -/
@[expose] def IsJoinedTo : SimplicialModelCat.{u, v} → SimplicialModelCat.{u, v} → Prop :=
  Relation.EqvGen IsQuillenEquivalentTo

theorem IsQuillenEquivalentTo.isJoinedTo {X Y : SimplicialModelCat.{u, v}}
    (h : X.IsQuillenEquivalentTo Y) : X.IsJoinedTo Y :=
  .rel _ _ h

instance quasicategory_bifibrantNerve (X : SimplicialModelCat.{u, v}) :
    X.bifibrantNerve.Quasicategory :=
  quasicategory_nerve_bifibrantCategory X.isSimplicial

/-- **HTT Remark A.3.7.7, the "if" direction.** If two simplicial model categories are joined by a
chain of simplicial Quillen equivalences, then there is a categorical equivalence between their
underlying ∞-categories. The model categories are not assumed to be combinatorial, and their objects
are not assumed to be cofibrant. -/
theorem IsJoinedTo.exists_categoricalEquivalence {X Y : SimplicialModelCat.{u, v}}
    (h : X.IsJoinedTo Y) :
    ∃ f : X.bifibrantNerve ⟶ Y.bifibrantNerve, categoricalEquivalences f := by
  induction h with
  | rel X Y h =>
    obtain ⟨F, G, adj, q, ⟨A⟩, _⟩ := h
    obtain ⟨f, -, -, -, hf, -⟩ :=
      exists_adjoint_equivalences_onNerves q A X.isSimplicial Y.isSimplicial
    exact ⟨f, hf⟩
  | refl X => exact ⟨𝟙 _, categoricalEquivalences.id_mem _⟩
  | symm X Y _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact exists_categoricalEquivalence_symm hf
  | trans X Y Z _ _ ih₁ ih₂ =>
    obtain ⟨f, hf⟩ := ih₁
    obtain ⟨g, hg⟩ := ih₂
    exact ⟨f ≫ g, categoricalEquivalences.comp_mem _ _ hf hg⟩

end SimplicialModelCat

end HigherToposTheory
