module

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter3.EnrichedModel.DerivedMonoidalLocalization
import HigherToposTheory.Chapter3.EnrichedModel.SquareZeroCofibrancyCounterexample
import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow

/-!
# Examples for derived right-lax monoidal homotopy localization

1. The square-zero model category `SquareZeroCofibrancy.Counterexample.{0}` satisfies
   all hypotheses of `DerivedMonoidalLocalization` while possessing a genuinely
   non-cofibrant object `foldObject.{0}`. We witness the lax tensorator, its
   naturality on the moving map `foldInitialMap.{0}` into `foldObject.{0}`,
   invertibility on cofibrant objects `productPoint.{0} false` and `productPoint.{0} true`,
   and enriched change of base along `homotopyBase` on a walking arrow with
   non-cofibrant Hom object.
2. The Cartesian Kan–Quillen model structure on `SSet.{0}` satisfies the same
   hypotheses with a nontrivial class of weak equivalences: `(boundary.{0} 0).ι`
   is not a weak equivalence, whiskering preserves the weak equivalence
   `(horn.{0} 2 1).ι`, and the derived tensor comparison is invertible on
   `Δ[1]` and `Δ[2]`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.DerivedMonoidalLocalization

noncomputable section

section SquareZero

open HigherToposTheory.SquareZeroCofibrancy
open scoped HigherToposTheory.SquareZeroCofibrancy

local instance : MonoidalModelPushoutProduct Counterexample.{0} where
  cofibration P Q hP hQ :=
    letI : Cofibration P.hom := hP
    letI : Cofibration Q.hom := hQ
    (squareZero_pushoutProduct P.hom Q.hom (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom)).1
  weakEquivalence_left P Q hP hQ _ :=
    letI : Cofibration P.hom := hP
    letI : Cofibration Q.hom := hQ
    (squareZero_pushoutProduct P.hom Q.hom (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom)).2
  weakEquivalence_right P Q hP hQ _ :=
    letI : Cofibration P.hom := hP
    letI : Cofibration Q.hom := hQ
    (squareZero_pushoutProduct P.hom Q.hom (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom)).2

local instance : IsCofibrant (𝟙_ Counterexample.{0}) :=
  satisfiesAxioms_without_allObjectsCofibrant.{0}.2.2.2.2.1.2.1

local instance (X : Counterexample.{0}) :
    PreservesColimit (Functor.empty.{0} Counterexample.{0}) (tensorLeft X) := by
  have : (tensorLeft X).IsLeftAdjoint :=
    (satisfiesAxioms_without_allObjectsCofibrant.{0}.2.2.2.2.1.1 X).1
  infer_instance

local instance (X : Counterexample.{0}) :
    PreservesColimit (Functor.empty.{0} Counterexample.{0}) (tensorRight X) := by
  have : (tensorRight X).IsLeftAdjoint :=
    (satisfiesAxioms_without_allObjectsCofibrant.{0}.2.2.2.2.1.1 X).2
  infer_instance

private theorem isCofibrant_productPoint (b : Bool) : IsCofibrant (productPoint.{0} b) := by
  apply (isCofibrant_iff_of_isInitial (productGenerator.{0} b) productZeroIsInitial).2
  apply (product_cofibration_iff_llp _).2
  intro _ _ p hp
  rw [← productGenerator_rlp] at hp
  exact hp _ (MorphismProperty.ofHoms.mk b)

local instance (b : Bool) : IsCofibrant (productPoint.{0} b) :=
  isCofibrant_productPoint b

open DerivedMonoidalLocalization in
-- The square-zero model satisfies all hypotheses with non-cofibrant `foldObject.{0}`,
-- naturality of the tensorator on the moving map `foldInitialMap.{0}`, invertibility
-- on cofibrant objects, and enriched transport with non-cofibrant target Hom object.
example :
    let L := homotopyBase Counterexample.{0}
    let f : productZero.{0} ⟶ foldObject.{0} := foldInitialMap.{0}
    let g : productZero.{0} ⟶ productPoint.{0} false := productGenerator.{0} false
    let F : EnrichedCat.of Counterexample.{0} (WalkingArrow.Obj.{0} productZero.{0}) ⟶
        EnrichedCat.of Counterexample.{0} (WalkingArrow.Obj.{0} foldObject.{0}) :=
      WalkingArrow.desc productZero.{0} WalkingArrow.Obj.source WalkingArrow.Obj.target f
    ¬ IsCofibrant foldObject.{0} ∧
      ¬ Cofibration f ∧
      IsCofibrant (productPoint.{0} false ⊗ productPoint.{0} true) ∧
      IsIso (Functor.LaxMonoidal.μ L (productPoint.{0} false) (productPoint.{0} true)) ∧
      (L.map f ⊗ₘ L.map g) ≫
          Functor.LaxMonoidal.μ L foldObject.{0} (productPoint.{0} false) =
        Functor.LaxMonoidal.μ L productZero.{0} productZero.{0} ≫ L.map (f ⊗ₘ g) ∧
      (transport L F).map WalkingArrow.Obj.source WalkingArrow.Obj.target =
        (weakEquivalences Counterexample.{0}).Q.map f :=
  ⟨fold_not_cofibrant, foldInitialMap_not_cofibration, inferInstance, inferInstance,
    tensorator_natural (weakEquivalences Counterexample.{0}).Q _ _, rfl⟩

end SquareZero

section KanQuillen

open SSet Opposite
open scoped Simplicial

attribute [local instance] kanQuillenModelCategory

private theorem pushoutProduct (P Q : Arrow SSet.{0}) (hP : Cofibration P.hom)
    (hQ : Cofibration Q.hom) :
    Cofibration (P □ Q).hom ∧
      (WeakEquivalence P.hom ∨ WeakEquivalence Q.hom →
        trivialCofibrations SSet.{0} (P □ Q).hom) :=
  kanQuillen_cartesian_monoidal_model.{0, 0, 0}.1
    (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom) hP hQ

local instance : MonoidalModelPushoutProduct SSet.{0} where
  cofibration P Q hP hQ := (pushoutProduct P Q hP hQ).1
  weakEquivalence_left P Q hP hQ hW :=
    ((mem_trivialCofibrations_iff _).1 ((pushoutProduct P Q hP hQ).2 (.inl hW))).2
  weakEquivalence_right P Q hP hQ hW :=
    ((mem_trivialCofibrations_iff _).1 ((pushoutProduct P Q hP hQ).2 (.inr hW))).2

local instance (X : SSet.{0}) : IsCofibrant X :=
  (modelCategoryQuillen.cofibration_iff _).mpr inferInstance

private theorem not_weakEquivalence_boundaryZero :
    ¬ WeakEquivalence (boundary.{0} 0).ι := by
  intro hW
  have : IsIso (π₀Functor.map (boundary.{0} 0).ι) :=
    simplicialGeometricWeakEquivalences_invertedBy_components _ ((weakEquivalence_iff _).1 hW)
  obtain ⟨x, _⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso (π₀Functor.map (boundary.{0} 0).ι))).2
    (π₀.mk (stdSimplex.objMk (OrderHom.id : Fin 1 →o Fin 1)))
  induction x using π₀.rec with
  | mk s =>
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
    exact hj ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero j).symm⟩

private theorem delta_zero_ne_delta_one :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) ≠ stdSimplex.δ (1 : Fin 3) := by
  intro h
  have h0 := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[2] ↦
    (f.app (op ⦋1⦌) (stdSimplex.objMk .id)) 0) h
  change (1 : Fin 3) = 0 at h0
  exact absurd h0 (by decide)

open DerivedMonoidalLocalization in
-- The Cartesian Kan–Quillen model satisfies all hypotheses with nontrivial weak
-- equivalences: `(boundary.{0} 0).ι` is not weak, whiskering preserves the inner
-- horn weak equivalence, the tensorator is invertible on `Δ[1]` and `Δ[2]`, and
-- naturality holds on distinct face maps.
example :
    let L := homotopyBase SSet.{0}
    let f : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
    let g : (boundary.{0} 0 : SSet.{0}) ⟶ Δ[0] := (boundary.{0} 0).ι
    let h : (horn.{0} 2 (1 : Fin 3) : SSet.{0}) ⟶ Δ[2] := (horn.{0} 2 (1 : Fin 3)).ι
    let F : EnrichedCat.of SSet.{0} (WalkingArrow.Obj.{0} (boundary.{0} 0 : SSet.{0})) ⟶
        EnrichedCat.of SSet.{0} (WalkingArrow.Obj.{0} (Δ[0] : SSet.{0})) :=
      WalkingArrow.desc (boundary.{0} 0 : SSet.{0}) WalkingArrow.Obj.source WalkingArrow.Obj.target g
    ¬ WeakEquivalence g ∧
      f ≠ stdSimplex.δ (1 : Fin 3) ∧
      WeakEquivalence ((Δ[1] : SSet.{0}) ◁ h) ∧
      WeakEquivalence (h ▷ (Δ[2] : SSet.{0})) ∧
      IsIso (Functor.LaxMonoidal.μ L Δ[1] Δ[2]) ∧
      (L.map f ⊗ₘ L.map g) ≫ Functor.LaxMonoidal.μ L Δ[2] Δ[0] =
        Functor.LaxMonoidal.μ L Δ[1] (boundary.{0} 0 : SSet.{0}) ≫ L.map (f ⊗ₘ g) ∧
      (transport L F).map WalkingArrow.Obj.source WalkingArrow.Obj.target =
        (weakEquivalences SSet.{0}).Q.map g := by
  have : WeakEquivalence (horn.{0} 2 (1 : Fin 3)).ι := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyneExtensions.horn_ι (1 : Fin 3))).2
  exact ⟨not_weakEquivalence_boundaryZero, delta_zero_ne_delta_one,
    MonoidalModelPushoutProduct.weakEquivalence_whiskerLeft Δ[1] _,
    MonoidalModelPushoutProduct.weakEquivalence_whiskerRight Δ[2] _,
    inferInstance, tensorator_natural (weakEquivalences SSet.{0}).Q _ _, rfl⟩

end KanQuillen

end

end HigherToposTheory.Examples.DerivedMonoidalLocalization
