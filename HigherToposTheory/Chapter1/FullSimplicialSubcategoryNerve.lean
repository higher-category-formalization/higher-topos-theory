module

public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.EnrichedJoinExtension
public import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Nerves of full simplicial subcategories

[HTT §1.2.11, p. 44](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62)
takes full subcategories of an ∞-category on a collection of objects. For the
coherent nerve of a simplicial category `D`, the full simplicial subset on a
set of vertices is the coherent nerve of the full simplicial subcategory on the
corresponding objects. We prove this for any simplicial functor `G : C ⥤ D`
that is injective on objects and an isomorphism on every Hom simplicial set.
The objects of `C` may lie in a smaller universe than those of `D`, so the
nerve of `C` is lifted to the universe of the nerve of `D`.

* `uliftSimplicialNerveMap G`: the nerve map, across object universes.
* `mono_uliftSimplicialNerveMap`: it is a monomorphism.
* `range_uliftSimplicialNerveMap`: its range is the full simplicial subset on
  its vertices.
* `uliftSimplicialNerveFullIso`: the resulting isomorphism with that full
  simplicial subset, over the inclusion.
* `mem_range_uliftSimplicialNerveMap_zero`: its vertices are those whose object
  lies in the image of `G`.

The general statements `IsFullOnVertices`, `IsFullOnVertices.comp_iso` and
`fullOnVerticesIso` apply to any monomorphism of simplicial sets whose range is
the full simplicial subset on its vertices, and are stable under
postcomposition with isomorphisms.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section General

variable {X Y Z : SSet.{w}}

/-- The vertex predicate cut out by the vertices in the image of a map. -/
abbrev rangeVertexProperty (f : X ⟶ Y) : ObjectProperty Y.HomotopyCategory :=
  fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌))

/-- The range of `f` is the full simplicial subset on the vertices in the image of `f`. -/
@[expose] def IsFullOnVertices (f : X ⟶ Y) : Prop :=
  Subcomplex.range f = fullSubcategory Y (rangeVertexProperty f)

/-- It suffices that every simplex with all vertices in the image lies in the range. -/
theorem IsFullOnVertices.of_le {f : X ⟶ Y}
    (h : fullSubcategory Y (rangeVertexProperty f) ≤ Subcomplex.range f) :
    IsFullOnVertices f :=
  le_antisymm (range_le_fullSubcategory_of_vertices _ f fun x ↦ ⟨x, rfl⟩) h

/-- Postcomposition with an isomorphism keeps the range full on its vertices. -/
theorem IsFullOnVertices.comp_iso {f : X ⟶ Y} (hf : IsFullOnVertices f) (e : Y ≅ Z) :
    IsFullOnVertices (f ≫ e.hom) := by
  apply IsFullOnVertices.of_le
  intro d σ hσ
  have hσ' : e.inv.app d σ ∈ (fullSubcategory Y (rangeVertexProperty f)).obj d := by
    intro v
    obtain ⟨x, hx⟩ := hσ v
    refine ⟨x, ?_⟩
    have hx' : e.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = Z.map v.op σ := hx
    change f.app (op ⦋0⦌) x = Y.map v.op (e.inv.app d σ)
    rw [← NatTrans.naturality_apply e.inv v.op σ, ← hx', Iso.hom_inv_id_app_apply]
  rw [← hf] at hσ'
  obtain ⟨x, hx⟩ := hσ'
  refine ⟨x, ?_⟩
  change e.hom.app d (f.app d x) = σ
  rw [hx, Iso.inv_hom_id_app_apply]

/-- A monomorphism whose range is full on its vertices is an isomorphism onto
the full simplicial subset on its vertices. -/
@[expose] def fullOnVerticesIso (f : X ⟶ Y) [Mono f] (hf : IsFullOnVertices f) :
    X ≅ (fullSubcategory Y (rangeVertexProperty f) : SSet.{w}) :=
  asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso hf

@[reassoc (attr := simp)]
theorem fullOnVerticesIso_hom_ι (f : X ⟶ Y) [Mono f] (hf : IsFullOnVertices f) :
    (fullOnVerticesIso f hf).hom ≫ (fullSubcategory Y (rangeVertexProperty f)).ι = f :=
  rfl

end General

section Nerve

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type v} [Category.{u} D] [SimplicialCategory D]

/-- The coherent nerve map of a simplicial functor whose source objects may lie
in a smaller universe than its target objects. -/
@[expose] def uliftSimplicialNerveMap (G : EnrichedFunctor SSet.{u} C D) :
    (SSet.uliftFunctor.{v, u}).obj (SimplicialNerve C) ⟶ SimplicialNerve D where
  app _ := ↾fun x ↦ x.down.comp SSet.{u} G
  naturality _ _ _ := rfl

theorem uliftSimplicialNerveMap_app (G : EnrichedFunctor SSet.{u} C D) (d : SimplexCategoryᵒᵖ)
    (x : (SSet.uliftFunctor.{v, u}.obj (SimplicialNerve C)).obj d) :
    (uliftSimplicialNerveMap G).app d x = x.down.comp SSet.{u} G :=
  rfl

variable (G : EnrichedFunctor SSet.{u} C D) (hobj : Function.Injective G.obj)
  (hfull : ∀ x y, IsIso (G.map x y))
include hobj hfull

/-- The nerve of a simplicial functor that is injective on objects and an
isomorphism on Homs is a monomorphism. -/
theorem mono_uliftSimplicialNerveMap : Mono (uliftSimplicialNerveMap G) := by
  have : ∀ n, Mono ((uliftSimplicialNerveMap G).app n) := by
    rintro ⟨⟨n⟩⟩
    apply (CategoryTheory.mono_iff_injective _).2
    rintro ⟨a⟩ ⟨b⟩ e
    let A : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) C := a
    congr 1
    exact (LeanFormalizations.Quasicategories.existsUnique_enrichedFactor G hobj hfull
      (A.comp SSet.{u} G) (fun x ↦ ⟨A.obj x, rfl⟩)).unique (y₁ := a) (y₂ := b) rfl e.symm
  exact NatTrans.mono_of_mono_app _

/-- The range of the nerve map is the full simplicial subset on its vertices. -/
theorem isFullOnVertices_uliftSimplicialNerveMap :
    IsFullOnVertices (uliftSimplicialNerveMap G) := by
  apply IsFullOnVertices.of_le
  rintro ⟨⟨n⟩⟩ σ hσ
  let s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) D := σ
  have lands : ∀ k : SimplicialThickening (ULift.{u} (Fin (n + 1))), ∃ a, G.obj a = s.obj k := by
    intro k
    obtain ⟨⟨y⟩, hy⟩ := hσ (SimplexCategory.const ⦋0⦌ ⦋n⦌ k.as.down)
    refine ⟨y.obj ⟨⟨0⟩⟩, ?_⟩
    exact congrArg (fun F : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) D ↦ F.obj ⟨⟨0⟩⟩) hy
  obtain ⟨a, ha, _⟩ :=
    LeanFormalizations.Quasicategories.existsUnique_enrichedFactor G hobj hfull s lands
  exact ⟨ULift.up a, ha⟩

/-- A vertex lies in the image of the nerve map exactly when its object lies in
the image of `G`. -/
theorem mem_range_uliftSimplicialNerveMap_zero (x : (SimplicialNerve D) _⦋0⦌) :
    x ∈ Set.range ((uliftSimplicialNerveMap G).app (op ⦋0⦌)) ↔
      x.obj ⟨⟨0⟩⟩ ∈ Set.range G.obj := by
  constructor
  · rintro ⟨⟨y⟩, rfl⟩
    exact ⟨y.obj ⟨⟨0⟩⟩, rfl⟩
  · rintro ⟨a, ha⟩
    let s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) D := x
    have lands : ∀ k : SimplicialThickening (ULift.{u} (Fin 1)), ∃ a, G.obj a = s.obj k := by
      rintro ⟨⟨k⟩⟩
      obtain rfl := Subsingleton.elim k 0
      exact ⟨a, ha⟩
    obtain ⟨b, hb, _⟩ :=
      LeanFormalizations.Quasicategories.existsUnique_enrichedFactor G hobj hfull s lands
    exact ⟨ULift.up b, hb⟩

/-- The lifted nerve of `C` is the full simplicial subset of the nerve of `D`
on the vertices in the image of `G`, over the inclusion. -/
@[expose] def uliftSimplicialNerveFullIso :
    (SSet.uliftFunctor.{v, u}).obj (SimplicialNerve C) ≅
      (fullSubcategory (SimplicialNerve D) (rangeVertexProperty (uliftSimplicialNerveMap G)) :
        SSet.{max u v}) :=
  haveI := mono_uliftSimplicialNerveMap G hobj hfull
  fullOnVerticesIso _ (isFullOnVertices_uliftSimplicialNerveMap G hobj hfull)

@[reassoc (attr := simp)]
theorem uliftSimplicialNerveFullIso_hom_ι :
    (uliftSimplicialNerveFullIso G hobj hfull).hom ≫
      (fullSubcategory (SimplicialNerve D) (rangeVertexProperty (uliftSimplicialNerveMap G))).ι =
      uliftSimplicialNerveMap G :=
  rfl

end Nerve

end

end HigherToposTheory
