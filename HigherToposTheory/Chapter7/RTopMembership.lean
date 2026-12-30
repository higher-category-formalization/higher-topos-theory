module

public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import all HigherToposTheory.Chapter3.CatInfinity

/-!
# Membership in `rTop` in the form of HTT Definition 6.3.1.5

[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
(April 9, 2017, printed p. 601) defines `RTop ⊆ Cat̂∞` by two clauses: (1) its objects are the
∞-topoi, and (3) a functor `f_* : X ⟶ Y` between ∞-topoi belongs to `RTop` if and only if `f_*`
has a left adjoint which is left exact.

The subcategory itself is `ProperGeometricMorphisms.rTop ⊆ largeCatInfinity`, whose simplices are
those all of whose vertices are ∞-topoi and all of whose edges are pushforwards of a
`GeometricMorphism` (`IsGeometricMorphismEdge`). This module restates its vertices and edges in
the printed form:

- `mem_rTop_vertex_iff`: clause (1).
- `isGeometricMorphismEdge_iff`: an edge between ∞-topoi is a geometric morphism edge iff its
  underlying functor has a left-exact left adjoint.
- `mem_rTop_edge_iff`: clause (3) for an arbitrary edge of `largeCatInfinity`.
- `mem_rTop_edgeEquiv_symm_iff`: clause (3) for the edge classifying a functor `f : X ⟶ Y`
  between ∞-topoi.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ProperGeometricMorphisms

noncomputable section

/-- **HTT Definition 6.3.1.5(1).** A vertex of `largeCatInfinity.{u}` lies in `rTop.{u}` iff its
underlying quasicategory is an ∞-topos. -/
theorem mem_rTop_vertex_iff (x : (largeCatInfinity.{u}) _⦋0⦌) :
    x ∈ rTop.{u}.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u, u + 1} (vertexCarrier x) := by
  refine ⟨fun hx ↦ isInfinityTopos_of_mem_rTop ⟨x, hx⟩, fun hx ↦ ?_⟩
  have h : (toposVertex hx).1 ∈ rTop.{u}.obj (op ⦋0⦌) := (toposVertex hx).2
  have hx' : (toposVertex hx).1 = x := Equiv.symm_apply_apply catInfinity.vertexEquiv.{u + 1} x
  exact hx' ▸ h

/-- An edge of `largeCatInfinity.{u}` between ∞-topoi is a geometric morphism edge iff its
underlying functor has a left-exact left adjoint. -/
theorem isGeometricMorphismEdge_iff (e : (largeCatInfinity.{u}) _⦋1⦌)
    (h₁ : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 1 e)))
    (h₀ : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 0 e))) :
    IsGeometricMorphismEdge e ↔
      ∃ fL : vertexCarrier ((largeCatInfinity.{u}).δ 0 e) ⟶
          vertexCarrier ((largeCatInfinity.{u}).δ 1 e),
        IsQuasicategoryLeftAdjoint fL (edgeFunctor e) ∧ IsLeftExact fL := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.inverseImage, hφ ▸ φ.adjunction, φ.leftExact⟩
  · rintro ⟨fL, hadj, hlex⟩
    exact ⟨⟨h₁, h₀, edgeFunctor e, fL, hadj, hlex⟩, rfl⟩

/-- **HTT Definition 6.3.1.5(3).** An edge of `largeCatInfinity.{u}` lies in `rTop.{u}` iff its
endpoints are ∞-topoi and its underlying functor has a left-exact left adjoint. -/
theorem mem_rTop_edge_iff (e : (largeCatInfinity.{u}) _⦋1⦌) :
    e ∈ rTop.{u}.obj (op ⦋1⦌) ↔
      IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 1 e)) ∧
      IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 0 e)) ∧
      ∃ fL : vertexCarrier ((largeCatInfinity.{u}).δ 0 e) ⟶
          vertexCarrier ((largeCatInfinity.{u}).δ 1 e),
        IsQuasicategoryLeftAdjoint fL (edgeFunctor e) ∧ IsLeftExact fL := by
  constructor
  · intro he
    have h₁ : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 1 e)) :=
      isInfinityTopos_of_mem_rTop ⟨_, rTop.{u}.map (SimplexCategory.δ (1 : Fin 2)).op he⟩
    have h₀ : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 0 e)) :=
      isInfinityTopos_of_mem_rTop ⟨_, rTop.{u}.map (SimplexCategory.δ (0 : Fin 2)).op he⟩
    exact ⟨h₁, h₀, (isGeometricMorphismEdge_iff e h₁ h₀).1
      (isGeometricMorphismEdge_of_mem_rTop ⟨e, he⟩)⟩
  · rintro ⟨h₁, h₀, hL⟩
    obtain ⟨φ, hφ⟩ := (isGeometricMorphismEdge_iff e h₁ h₀).2 hL
    have h := (SSet.yonedaEquiv (geometricMorphismEdge φ)).2
    have hval : (SSet.yonedaEquiv (geometricMorphismEdge φ)).1 = e := by
      change SSet.yonedaEquiv (geometricMorphismEdge φ ≫ rTop.{u}.ι) = e
      rw [geometricMorphismEdge_ι, hφ]
      change SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} _ _).symm
        (catInfinity.edgeEquiv.{u + 1} _ _ (coherentEdgeOfSimplex e))).val = e
      rw [Equiv.symm_apply_apply]
      exact Equiv.apply_symm_apply _ e
    rwa [hval] at h

private theorem exists_leftExact_leftAdjoint_congr {X₁ Y₁ X₂ Y₂ : SmallQuasicategory.{u + 1}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : X₁.1 ⟶ Y₁.1} {f₂ : X₂.1 ⟶ Y₂.1} (hf : HEq f₁ f₂) :
    (∃ fL : Y₁.1 ⟶ X₁.1, IsQuasicategoryLeftAdjoint fL f₁ ∧ IsLeftExact fL) ↔
      ∃ fL : Y₂.1 ⟶ X₂.1, IsQuasicategoryLeftAdjoint fL f₂ ∧ IsLeftExact fL := by
  subst hX; subst hY
  cases eq_of_heq hf
  exact Iff.rfl

private theorem catInfinity_edgeEquiv_heq {X₁ Y₁ X₂ Y₂ : SmallQuasicategory.{u + 1}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (e₁ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from X₁) Y₁)
    (e₂ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from X₂) Y₂)
    (he : e₁.val = e₂.val) :
    HEq (catInfinity.edgeEquiv X₁ Y₁ e₁) (catInfinity.edgeEquiv X₂ Y₂ e₂) := by
  subst hX; subst hY
  have : e₁ = e₂ := Subtype.ext he
  subst this; exact HEq.rfl

/-- **HTT Definition 6.3.1.5(3).** For ∞-topoi `X`, `Y`, the edge of `largeCatInfinity.{u}`
classifying a functor `f : X ⟶ Y` lies in `rTop.{u}` iff `f` has a left-exact left adjoint. -/
theorem mem_rTop_edgeEquiv_symm_iff {X Y : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hY : IsInfinityTopos.{u, u + 1} Y.1) (f : X.1 ⟶ Y.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} X Y).symm f).val ∈ rTop.{u}.obj (op ⦋1⦌) ↔
      ∃ fL : Y.1 ⟶ X.1, IsQuasicategoryLeftAdjoint fL f ∧ IsLeftExact fL := by
  let v := (catInfinity.edgeEquiv.{u + 1} X Y).symm f
  let e := SSet.yonedaEquiv v.val
  have hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e) = X :=
    (congrArg catInfinity.vertexEquiv
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) v.val)).trans v.property.1
  have htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e) = Y :=
    (congrArg catInfinity.vertexEquiv
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) v.val)).trans v.property.2
  have hF : HEq (edgeFunctor e) f := by
    have h : HEq (edgeFunctor e) (catInfinity.edgeEquiv.{u + 1} X Y v) :=
      catInfinity_edgeEquiv_heq hsrc htgt _ v (Equiv.symm_apply_apply SSet.yonedaEquiv v.val)
    rwa [show catInfinity.edgeEquiv.{u + 1} X Y v = f from Equiv.apply_symm_apply _ f] at h
  have hsrc' : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 1 e)) :=
    (congrArg (fun Z : SmallQuasicategory.{u + 1} ↦ IsInfinityTopos.{u, u + 1} Z.1) hsrc).mpr hX
  have htgt' : IsInfinityTopos.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 0 e)) :=
    (congrArg (fun Z : SmallQuasicategory.{u + 1} ↦ IsInfinityTopos.{u, u + 1} Z.1) htgt).mpr hY
  change e ∈ rTop.{u}.obj (op ⦋1⦌) ↔ _
  rw [mem_rTop_edge_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ (exists_leftExact_leftAdjoint_congr hsrc htgt hF).1 h,
    fun h ↦ ⟨hsrc', htgt', (exists_leftExact_leftAdjoint_congr hsrc htgt hF).2 h⟩⟩

end

end HigherToposTheory.ProperGeometricMorphisms
