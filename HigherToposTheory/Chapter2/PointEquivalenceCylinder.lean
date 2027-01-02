module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# The dimension-zero case of relative equivalence-cylinder extension

For HTT Lemma 2.4.6.3 (April 2017, p. 136), the boundary of the point
is empty. Essential surjectivity in the ordinary homotopy category gives
the required cylinder with the prescribed source point.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open Opposite SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories (exists_coherentIso_of_isomorphic_vertices)
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem boundaryZero_obj_false {d : SimplexCategoryᵒᵖ}
    (a : (∂Δ[0] : SSet.{u}).obj d) : False := by
  obtain ⟨a, ha⟩ := a
  rw [boundary_zero] at ha
  exact ha

/-- The dimension-zero instance of HTT Lemma 2.4.6.3. Essential surjectivity
supplies an invertible cylinder from the given point to the image of a source point.
Both prescribed maps on the empty boundary are retained by equality. -/
theorem exists_equivalenceCylinder_boundaryZero {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    (hp : SimplicialMap.IsCategoricalEquivalence p)
    (f₀ : (∂Δ[0] : SSet.{u}) ⟶ C) (g : (Δ[0] : SSet.{u}) ⟶ D)
    (H₀ : (∂Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ D) :
    ∃ (f : (Δ[0] : SSet.{u}) ⟶ C) (H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ D),
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (curry H)))) ∧
      ι₀ ≫ H = g ∧ ι₁ ≫ H = f ≫ p ∧ (boundary 0).ι ≫ f = f₀ ∧
      ((boundary 0).ι ▷ Δ[1]) ≫ H = H₀ := by
  let : (mapHomotopyCategory p).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff p).1 hp).2
  obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory p)
    (HomotopyCategory.mk (SSet.yonedaEquiv g))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_coherentIso_of_isomorphic_vertices
    (x := SSet.yonedaEquiv g) (y := p.app (op ⦋0⦌) x) e.symm
  let f := SSet.yonedaEquiv.symm x
  let t := SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ J
  let H := snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ t
  have ht : SSet.yonedaEquiv t = (coherentIso.hom.map J).edge := by
    dsimp only [t]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨f, H, ?_, ?_, ?_, ?_, ?_⟩
  · let k := curry (snd (Δ[0] : SSet.{u}) D)
    have hc : curry H = t ≫ k := by
      dsimp only [H, k]
      rw [← curry_natural_left, whiskerLeft_snd]
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    refine ⟨(coherentIso.invStructHom.map (J ≫ k)).ofEq ?_⟩
    change (J ≫ k).app _ coherentIso.hom.edge = SSet.yonedaEquiv (curry H)
    rw [hc, SSet.yonedaEquiv_comp, ht]
    rfl
  · have h : stdSimplex.δ (1 : Fin 2) ≫ t = g := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, ht, (coherentIso.hom.map J).src_eq, hJ₀]
    change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      snd _ _ ≫ t = g
    rw [lift_snd_assoc, ← stdSimplex.δ_one_eq_const, h]
  · have h : stdSimplex.δ (0 : Fin 2) ≫ t = f ≫ p := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, ht, (coherentIso.hom.map J).tgt_eq, hJ₁,
        SSet.yonedaEquiv_comp]
      dsimp only [f]
      rw [Equiv.apply_symm_apply]
    change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      snd _ _ ≫ t = f ≫ p
    rw [lift_snd_assoc, ← stdSimplex.δ_zero_eq_const, h]
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    exact (boundaryZero_obj_false a).elim
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    exact (boundaryZero_obj_false a.1).elim

end HigherToposTheory
