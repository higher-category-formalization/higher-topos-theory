module

public import HigherToposTheory.Chapter2.JoyalFibrancy
public import HigherToposTheory.Chapter2.JoyalModelCategory

/-!
# Joyal's description of the Joyal model structure

[HTT Remarks 2.2.5.9 and 2.2.5.10, April 2017, p. 95](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=113).
HTT defines the Joyal model structure (Theorem 2.2.5.1) through coherent realization: its
weak equivalences are the maps `f` for which `C[f]` is an equivalence of simplicial
categories. Joyal's original definition uses no simplicial categories: the cofibrations are
the monomorphisms and the weak equivalences are the weak categorical equivalences of the
paragraph before Proposition 2.2.5.8, the maps inducing equivalences `hFun(B, C) → hFun(A, C)`
for every quasicategory `C`. In the shared library these are `SSet.categoricalEquivalences`,
tested on isomorphism classes of objects.

A model structure is determined by its cofibrations and weak equivalences, because the
fibrations are the maps lifting on the right against the trivial cofibrations. So any model
structure on `SSet.{u}` with Joyal's two classes has the categorical fibrations as fibrations
(`fibrations_eq_categoricalFibrations_of_joyalClasses`) and the same three classes as the
Book's Joyal model of Theorem 2.2.5.1 (`joyalClasses_eq_joyalModelCategory`), whose weak
equivalences are the maps inverted by coherent realization
(`weakEquivalence_iff_isCategoricalEquivalence_of_joyalClasses`). This is the first sentence of
Remark 2.2.5.10, which uses Proposition 2.2.5.8.

Remark 2.2.5.9 observes that the approach of HTT gives a proof of Joyal's theorem that the
fibrant objects of his model structure are the quasicategories. Here this is
`isFibrant_iff_quasicategory_of_joyalClasses`, deduced as in the remark from Theorem 2.4.6.1
in its Book form (`quasicategory_iff_lifts_mono_categoricalEquivalence`, the lifting test
against monomorphisms that are categorical equivalences in the sense of Definition 1.1.5.14)
and the comparison of Proposition 2.2.5.8.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet

universe u

namespace HigherToposTheory

variable (M : ModelCategory SSet.{u})

/-- In a model structure on simplicial sets whose cofibrations are the monomorphisms and whose
weak equivalences are Joyal's weak categorical equivalences, the fibrations are the categorical
fibrations. -/
theorem fibrations_eq_categoricalFibrations_of_joyalClasses
    (hC : letI := M; cofibrations SSet.{u} = monomorphisms SSet.{u})
    (hW : letI := M; weakEquivalences SSet.{u} = categoricalEquivalences.{u}) :
    letI := M; fibrations SSet.{u} = categoricalFibrations.{u} := by
  let := M
  rw [← trivialCofibrations_rlp]
  change (cofibrations SSet.{u} ⊓ weakEquivalences SSet.{u}).rlp = _
  rw [hC, hW]
  rfl

/-- **HTT Remark 2.2.5.10.** A model structure on simplicial sets with Joyal's cofibrations
(the monomorphisms) and Joyal's weak equivalences (the weak categorical equivalences) has the
same cofibrations, weak equivalences and fibrations as the Joyal model structure of HTT
Theorem 2.2.5.1. -/
theorem joyalClasses_eq_joyalModelCategory
    (hC : letI := M; cofibrations SSet.{u} = monomorphisms SSet.{u})
    (hW : letI := M; weakEquivalences SSet.{u} = categoricalEquivalences.{u}) :
    (letI := M; cofibrations SSet.{u}) = (letI := joyalModelCategory.{u}; cofibrations SSet.{u}) ∧
      (letI := M; weakEquivalences SSet.{u}) =
        (letI := joyalModelCategory.{u}; weakEquivalences SSet.{u}) ∧
      (letI := M; fibrations SSet.{u}) = (letI := joyalModelCategory.{u}; fibrations SSet.{u}) :=
  ⟨hC.trans joyalModelCategory_classes.{u}.1.symm, hW.trans joyalModelCategory_classes.{u}.2.1.symm,
    (fibrations_eq_categoricalFibrations_of_joyalClasses M hC hW).trans
      joyalModelCategory_classes.{u}.2.2.symm⟩

/-- In a model structure with Joyal's classes, a map is a weak equivalence exactly when its
coherent realization is an equivalence of simplicial categories, the weak equivalences of HTT
Theorem 2.2.5.1 (by Proposition 2.2.5.8). -/
theorem weakEquivalence_iff_isCategoricalEquivalence_of_joyalClasses
    (hW : letI := M; weakEquivalences SSet.{u} = categoricalEquivalences.{u})
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    letI := M; WeakEquivalence f ↔ SimplicialMap.IsCategoricalEquivalence f := by
  let := M
  rw [weakEquivalence_iff, hW]
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).symm

/-- **HTT Remark 2.2.5.9** (Joyal's theorem). In a model structure on simplicial sets whose
cofibrations are the monomorphisms and whose weak equivalences are Joyal's weak categorical
equivalences, the fibrant objects are exactly the quasicategories. As in the remark, this is
deduced from HTT Theorem 2.4.6.1 for the categorical equivalences of Definition 1.1.5.14 and
the comparison of Proposition 2.2.5.8. -/
theorem isFibrant_iff_quasicategory_of_joyalClasses
    (hC : letI := M; cofibrations SSet.{u} = monomorphisms SSet.{u})
    (hW : letI := M; weakEquivalences SSet.{u} = categoricalEquivalences.{u}) (X : SSet.{u}) :
    letI := M; IsFibrant X ↔ X.Quasicategory := by
  let := M
  rw [isFibrant_iff, fibration_iff, fibrations_eq_categoricalFibrations_of_joyalClasses M hC hW,
    quasicategory_iff_lifts_mono_categoricalEquivalence]
  constructor
  · intro h A B i _ hi
    exact h i ⟨inferInstance, hi.categoricalEquivalences⟩
  · intro h A B i hi
    let : Mono i := hi.1
    exact h i (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hi.2)

end HigherToposTheory
