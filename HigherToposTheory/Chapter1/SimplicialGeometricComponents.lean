/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Sources:
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/Discrete.lean#L189-L216
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/Realization/PiZero.lean#L60-L78
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/Realization/PiZero.lean#L167-L220
Changes: specialize the discrete projection, use Mathlib's singular isomorphism
and prove naturality and the consequence for geometric localization in the Book.
-/
module

public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# Components of simplicial hom spaces in geometric H

[HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
tests hom maps for invertibility in H. Use the localization of simplicial sets at maps
whose geometric realizations are weak homotopy equivalences
([HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)).
The induced map on simplicial components must then be a bijection.
-/

public section

open CategoryTheory Limits SSet Simplicial Opposite

universe u v w v₁ v₂

namespace HigherToposTheory
noncomputable section

variable {X Y : SSet.{u}}

/-- A vertex as a point of the geometric realization, via the adjunction unit. -/
def realizedVertex (x : X _⦋0⦌) : |X| :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ x)

theorem realizedVertex_naturality (f : X ⟶ Y) (x : X _⦋0⦌) :
    toTop.map f (realizedVertex x) = realizedVertex (f.app _ x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) _) x
  exact congrArg TopCat.toSSetObj₀Equiv h.symm

private theorem sameComponent (n : ℕ) (a b : (Δ[n] : SSet.{u}) _⦋0⦌) :
    π₀.mk a = π₀.mk b := by
  suffices h : ∀ i : Fin (n + 1), π₀.mk (stdSimplex.obj₀Equiv.{u}.symm 0) =
      π₀.mk (stdSimplex.obj₀Equiv.symm i) by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    exact (h i).symm.trans (h j)
  intro i
  apply π₀.sound
  exact Edge.mk (stdSimplex.edge n 0 i (Fin.zero_le _))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

variable (X)

private def componentLabel : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (π₀ X) where
  app n := ↾fun σ ↦ π₀.mk (X.map (⦋0⦌.const n.unop 0).op σ)
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨φ⟩
    ext σ
    change π₀.mk (X.map (⦋0⦌.const ⦋m⦌ 0).op (X.map φ.op σ)) =
      π₀.mk (X.map (⦋0⦌.const ⦋n⦌ 0).op σ)
    rw [← Functor.map_comp_apply, ← op_comp, ← yonedaEquiv_symm_app_objEquiv_symm,
      ← yonedaEquiv_symm_app_objEquiv_symm, ← mapπ₀_mk, ← mapπ₀_mk]
    exact congrArg _ (sameComponent n _ _)

private def realizedLabel : |X| ⟶ TopCat.discrete.obj (π₀ X) :=
  (sSetTopAdj.homEquiv X _).symm
    (componentLabel X ≫ (TopCat.toSSetIsoConst (TopCat.discrete.obj (π₀ X))).inv)

private theorem realizedLabel_vertex (x : X _⦋0⦌) :
    realizedLabel X (realizedVertex x) = π₀.mk x := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.homEquiv_unit _ _ (realizedLabel X)) (op ⦋0⦌)) x
  rw [realizedLabel, Equiv.apply_symm_apply] at h
  have q := congrArg TopCat.toSSetObj₀Equiv h.symm
  change realizedLabel X (realizedVertex x) = π₀.mk (X.map (⦋0⦌.const ⦋0⦌ 0).op x) at q
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)] at q
  simpa using q

private def realizedComponent (a : π₀ X) : ZerothHomotopy |X| :=
  TopCat.zerothHomotopyEquiv.symm (mapπ₀ (sSetTopAdj.unit.app X) a)

private theorem realizedComponent_injective : Function.Injective (realizedComponent X) := by
  let r : ZerothHomotopy |X| → π₀ X :=
    ZerothHomotopy.lift (realizedLabel X) (fun _ _ p ↦ by
      have h := ((realizedLabel X).hom.continuous.comp p.continuous).isConst_of_preconnectedSpace 0 1
      simp only [Function.comp_apply, Path.source, Path.target] at h
      exact h)
  apply Function.LeftInverse.injective (g := r)
  intro c
  induction c using π₀.rec with
  | mk x => exact realizedLabel_vertex X x

private theorem realizedComponent_surjective : Function.Surjective (realizedComponent X) := by
  intro c
  obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (toTop ⋙ forget TopCat) (denseAtUliftYoneda X)) p
  dsimp at y hy
  rw [Category.id_comp] at hy
  have : PathConnectedSpace |uliftYoneda.{u}.obj j.left| :=
    j.left.toTopHomeo.symm.pathConnectedSpace
  let v : (uliftYoneda.{u}.obj j.left) _⦋0⦌ := ULift.up (SimplexCategory.const _ _ 0)
  refine ⟨π₀.mk (j.hom.app _ v), ?_⟩
  change ZerothHomotopy.mk (realizedVertex (j.hom.app _ v)) = _
  rw [← realizedVertex_naturality, ← hy]
  exact ZerothHomotopy.sound (((PathConnectedSpace.joined (realizedVertex v) y).map
    (toTop.map j.hom).hom.continuous).somePath)

/-- The simplicial components are the path components of the geometric realization. -/
def realizationComponentEquiv : π₀ X ≃ ZerothHomotopy |X| :=
  Equiv.ofBijective _ ⟨realizedComponent_injective X, realizedComponent_surjective X⟩

@[simp]
theorem realizationComponentEquiv_mk (x : X _⦋0⦌) :
    realizationComponentEquiv X (π₀.mk x) = .mk (realizedVertex x) :=
  TopCat.zerothHomotopyEquiv_symm_mk ((sSetTopAdj.unit.app X).app _ x)

variable {X}

/-- This comparison intertwines the actual induced maps, on all components. -/
theorem realizationComponentEquiv_naturality (f : X ⟶ Y) (a : π₀ X) :
    realizationComponentEquiv Y (mapπ₀ f a) =
      zerothHomotopyMap (toTop.map f).hom (realizationComponentEquiv X a) := by
  induction a using π₀.rec with
  | mk x => exact congrArg ZerothHomotopy.mk (realizedVertex_naturality f x).symm

/-- The maps inverted to form the simplicial presentation of H on HTT p. 19. -/
@[expose] def simplicialGeometricWeakEquivalences : MorphismProperty SSet.{u} :=
  fun _ _ f ↦ IsWeakHomotopyEquivalence (toTop.map f).hom

/-- Geometric weak equivalences induce bijections on simplicial components. -/
theorem simplicialGeometricWeakEquivalences_invertedBy_components :
    simplicialGeometricWeakEquivalences.{u}.IsInvertedBy π₀Functor := by
  intro X Y f h
  apply (isIso_iff_bijective _).2
  change Function.Bijective (mapπ₀ f)
  rw [← (realizationComponentEquiv Y).bijective.of_comp_iff']
  have e : realizationComponentEquiv Y ∘ mapπ₀ f =
      zerothHomotopyMap (toTop.map f).hom ∘ realizationComponentEquiv X :=
    funext (realizationComponentEquiv_naturality f)
  rw [e]
  exact h.1.comp (realizationComponentEquiv X).bijective

variable {H : Type v} [Category.{w} H] (L : SSet.{u} ⥤ H)
  [L.IsLocalization simplicialGeometricWeakEquivalences]

/-- Any map invertible in the geometric localization is bijective on components. -/
theorem bijective_mapπ₀_of_localized_isIso (f : X ⟶ Y) (h : IsIso (L.map f)) :
    Function.Bijective (mapπ₀ f) := by
  apply (isIso_iff_bijective (π₀Functor.map f)).1
  apply (NatIso.isIso_map_iff (Localization.fac π₀Functor
    simplicialGeometricWeakEquivalences_invertedBy_components L) f).1
  exact Functor.map_isIso _ (L.map f)

namespace SimplicialFunctor

variable {C : Type v₁} {D : Type v₂} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  (F : EnrichedFunctor SSet.{u} C D)

/-- The pairwise hom test in HTT Definition 1.2.10.1 for a simplicial functor. -/
@[expose] def IsFullyFaithful : Prop :=
  ∀ x y : C, IsIso (simplicialGeometricWeakEquivalences.Q.map (F.map x y))

/-- The test can be made using any localization at the same geometric weak equivalences. -/
theorem isFullyFaithful_iff :
    IsFullyFaithful F ↔ ∀ x y : C, IsIso (L.map (F.map x y)) := by
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  let e := Localization.equivalenceFromModel L simplicialGeometricWeakEquivalences
  exact (isIso_iff_of_reflects_iso (simplicialGeometricWeakEquivalences.Q.map (F.map x y))
    e.functor).symm.trans
    (NatIso.isIso_map_iff (Localization.qCompEquivalenceFromModelFunctorIso L
      simplicialGeometricWeakEquivalences) (F.map x y))

/-- Full faithfulness in H forces bijections on the original hom components. -/
theorem IsFullyFaithful.bijective_mapπ₀ {F : EnrichedFunctor SSet.{u} C D}
    (h : IsFullyFaithful F) (x y : C) : Function.Bijective (mapπ₀ (F.map x y)) :=
  bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q _ (h x y)

end SimplicialFunctor
end
end HigherToposTheory
