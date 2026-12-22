module

import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all Examples.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Examples for HTT Remarks 6.3.1.2 and 6.3.1.3

The point `Δ[0]` is the trivial ∞-topos and `spaces` is the ∞-topos of spaces.

1. A functor `Δ[0] ⟶ spaces`, i.e. a space `x`, is a geometric morphism if and only if `x` is a
   final object. By Remark 6.3.1.3 it suffices to know this for the one-point space. The empty space
   gives a functor between ∞-topoi which is not a geometric morphism.
2. Any two geometric morphisms from `Δ[0]` to `spaces` have equivalent direct images, and hence
   equivalent inverse images by Remark 6.3.1.2.
3. The projection `spaces ⟶ Δ[0]` is not a geometric morphism, although it is the inverse image of
   one.
4. The isomorphism from presheaves on the empty simplicial set to `Δ[0]` is a geometric morphism.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension
open scoped Simplicial

namespace HigherToposTheoryExamples.GeometricMorphismUniqueness

/-- The functors from the point which pick out two final objects are homotopic. -/
private theorem areHomotopic_const_of_isFinal {C : SSet.{1}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) :
    AreHomotopic (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C) (SSet.const y) := by
  obtain ⟨p, h₁, h₀⟩ := hy.exists_hom x
  let e : Edge x y := Edge.mk p h₁ h₀
  have he : IsIso (HomotopyCategory.homMk e) :=
    (isTruncatedMorphism_neg_two_iff_isIso e).1 ((isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hy) e).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hx))
  have h := (areHomotopic_const_of_isIso e he).comp_left (stdSimplex.δ (0 : Fin 2))
  have h₂ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.tgt_eq
  rwa [SSet.comp_const, h₂] at h

/-- A space, regarded as a functor from the trivial ∞-topos, is a geometric morphism if and only if
it is a final object. -/
private theorem const_geometric_iff (x : spaces.{0} _⦋0⦌) :
    (∃ φ : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0},
      φ.pushforward = SSet.const x) ↔ IsFinal spaces.{0} x := by
  constructor
  · rintro ⟨φ, h⟩
    have hf := φ.adjunction.isFinal_map (isFinal_point (SSet.yonedaEquiv (𝟙 _)))
    rwa [← SSet.yonedaEquiv_comp, Category.id_comp, h, SSet.yonedaEquiv_const] at hf
  · intro hx
    exact (exists_pushforward_eq_iff_of_areHomotopic
      (areHomotopic_const_of_isFinal isFinal_onePointSpace hx)).1 ⟨trivial, rfl⟩

-- The functor that picks out the empty space is not a geometric morphism.
example : ¬ ∃ φ : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0},
    φ.pushforward = SSet.const (spaces.ofKan presheaves.emptySpace) := by
  rw [const_geometric_iff]
  intro h
  obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces h
  exact v.elim

-- Any two geometric morphisms from the trivial ∞-topos to `spaces` agree up to homotopy.
example (φ ψ : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0}) :
    AreHomotopic φ.pushforward ψ.pushforward ∧ AreHomotopic φ.inverseImage ψ.inverseImage := by
  have key (φ : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0}) :
      ∃ x, IsFinal spaces.{0} x ∧ φ.pushforward = SSet.const x := by
    let x := SSet.yonedaEquiv φ.pushforward
    have hx : φ.pushforward = SSet.const x := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    exact ⟨x, (const_geometric_iff x).1 ⟨φ, hx⟩, hx⟩
  obtain ⟨x, hx, h⟩ := key φ
  obtain ⟨y, hy, h'⟩ := key ψ
  have hφψ : AreHomotopic φ.pushforward ψ.pushforward := by
    rw [h, h']
    exact areHomotopic_const_of_isFinal hx hy
  exact ⟨hφψ, (φ.areHomotopic_pushforward_iff_inverseImage ψ).1 hφψ⟩

-- The projection of `spaces` to the point is an inverse image but not a direct image. A left exact
-- left adjoint would pick out a final space `x`, and the adjunction would give a map from `x` to
-- the empty space.
example : (∃ φ : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0},
      φ.inverseImage = toPoint) ∧
    ¬ ∃ φ : GeometricMorphism.{0, 1} spaces.{0} (Δ[0] : SSet.{1}), φ.pushforward = toPoint := by
  refine ⟨⟨trivial, rfl⟩, ?_⟩
  rintro ⟨φ, h⟩
  have := quasicategory_stdSimplex.{1} 0
  let pt : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let x := φ.inverseImage.app (op ⦋0⦌) pt
  let y := spaces.ofKan presheaves.emptySpace.{0}
  have hx : IsFinal spaces.{0} x := φ.leftExact.isFinal_image (isFinal_point pt)
  obtain ⟨adj⟩ := φ.adjunction.nonempty_adjunction
  have hy : pt = φ.pushforward.app (op ⦋0⦌) y :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  let a : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
    (adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk y)).symm
      (eqToHom (congrArg HomotopyCategory.mk hy))
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom a
  obtain ⟨v⟩ := presheaves.spaceNonempty_of_edge e (nonempty_vertex_of_isFinal_spaces hx)
  exact v.elim

-- An equivalence between two different models of the trivial ∞-topos is a geometric morphism.
example : ∃ φ : GeometricMorphism.{0, 1} (printedPresheaves Empty) (Δ[0] : SSet.{1}),
    φ.pushforward = emptyPresheaves.hom := by
  have := quasicategory_empty
  have : (printedPresheaves Empty).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨φ, h, -⟩ := exists_geometricMorphism_of_equivalence
    (isInfinityTopos_of_iso (Iso.refl (printedPresheaves Empty))) trivialTopos
    (categoricalEquivalences.of_isIso emptyPresheaves.hom)
  exact ⟨φ, h⟩

end HigherToposTheoryExamples.GeometricMorphismUniqueness
