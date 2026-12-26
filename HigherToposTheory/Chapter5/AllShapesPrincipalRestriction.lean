module

public import HigherToposTheory.Chapter5.AllShapesLowerSets
import all HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms

/-! Restriction along the principal-lower-set embedding on the entire
simplicial set of colimit-preserving functors, including moving diagrams. -/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.AllShapes

private theorem isIso_of_surjective_vertices_of_reflects_edges {X Y : SSet.{u}}
    (hX : IsNCategory 0 X) (hY : IsNCategory 0 Y) (f : X ⟶ Y)
    (hs : Function.Surjective (f.app (op ⦋0⦌)))
    (hr : ∀ x y : X _⦋0⦌, Nonempty (Edge (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) →
      Nonempty (Edge x y)) : IsIso f := by
  let := hX.vertexPartialOrder
  let := hY.vertexPartialOrder
  let v := f.app (op ⦋0⦌)
  have ho (x y) : v x ≤ v y ↔ x ≤ y :=
    ⟨hr x y, fun ⟨e⟩ ↦ ⟨e.map f⟩⟩
  let ρ : X _⦋0⦌ ≃o Y _⦋0⦌ := OrderIso.ofBijective v
    ⟨fun {x y} h ↦ le_antisymm ((ho x y).1 h.le) ((ho y x).1 h.ge), hs⟩ ho
  obtain ⟨eX, hXv⟩ := hX.exists_iso_nerve_vertexPartialOrder
  obtain ⟨eY, hYv⟩ := hY.exists_iso_nerve_vertexPartialOrder
  have eq : f ≫ eY.hom = eX.hom ≫ (posetNerveIso ρ).hom := by
    apply nerve_poset_hom_ext
    intro x
    apply nerveEquiv.injective
    change nerveEquiv (eY.hom.app (op ⦋0⦌) (v x)) = ρ (nerveEquiv (eX.hom.app (op ⦋0⦌) x))
    rw [hYv, hXv]
    rfl
  have : IsIso (f ≫ eY.hom) := by rw [eq]; infer_instance
  exact IsIso.of_isIso_comp_right f eY.hom

variable {P Q : Type u} [PartialOrder P] [CompleteLattice Q]

/-- The unit for a poset takes each element to its principal lower set. -/
@[expose] def principalNerve (P : Type u) [PartialOrder P] : nerve P ⟶ nerve (LowerSet P) :=
  nerveMap (principalLowerSet (P := P)).monotone.functor

@[simp] theorem principalNerve_vertex (P : Type u) [PartialOrder P] (x : (nerve P) _⦋0⦌) :
    nerveEquiv ((principalNerve P).app (op ⦋0⦌) x) = LowerSet.Iic (nerveEquiv x) :=
  principalLowerSet_apply _

private noncomputable abbrev vertexMap {A : Type u} [PartialOrder A]
    (x : ((ihom (nerve A)).obj (nerve Q)) _⦋0⦌) :=
  (functionSpaceVertexEquiv (nerve A) (nerve Q)).symm x

private theorem vertex_edge_iff {A : Type u} [PartialOrder A]
    (x y : ((ihom (nerve A)).obj (nerve Q)) _⦋0⦌) :
    Nonempty (Edge x y) ↔ posetNerveOrderHom (vertexMap x) ≤ posetNerveOrderHom (vertexMap y) := by
  have h := nonempty_edge_functorSimplicialSet_nerve_iff (vertexMap x) (vertexMap y)
  rwa [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

private abbrev preserving (P Q : Type u) [PartialOrder P] [CompleteLattice Q] :=
  functorsPreservingColimits (⊤ : ObjectProperty SSet.{u}) (nerve (LowerSet P)) (nerve Q)

private noncomputable abbrev restrict (P Q : Type u) [PartialOrder P] [CompleteLattice Q] :=
  (preserving P Q).ι ≫ (pre (principalNerve P)).app (nerve Q)

private theorem restrictedVertex (x : (preserving P Q : SSet.{u}) _⦋0⦌) :
    vertexMap ((restrict P Q).app (op ⦋0⦌) x) = principalNerve P ≫ vertexMap x.val := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  rfl

private theorem principal_eval (g : nerve (LowerSet P) ⟶ nerve Q) (a : P) :
    posetNerveOrderHom (principalNerve P ≫ g) a =
      posetNerveOrderHom g (principalLowerSet a) := rfl

/-- For a complete lattice target, precomposition with the specified unit
is an isomorphism on the full simplicial functor categories. -/
theorem isIso_principalRestriction (P Q : Type u) [PartialOrder P] [CompleteLattice Q] :
    IsIso ((functorsPreservingColimits (⊤ : ObjectProperty SSet.{u})
      (nerve (LowerSet P)) (nerve Q)).ι ≫ (pre (principalNerve P)).app (nerve Q)) := by
  let hQ := isNCategory_zero_nerve Q
  apply isIso_of_surjective_vertices_of_reflects_edges
    ((isNCategory_functorSimplicialSet hQ (nerve (LowerSet P))).fullSubcategory (by decide) _)
    (isNCategory_functorSimplicialSet hQ (nerve P)) (restrict P Q)
  · intro y
    let F := posetNerveOrderHom (vertexMap y)
    let g := nerveMap (lowerSetExtension F).monotone.functor
    have hg : PreservesColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) g := by
      apply (preservesAllColimits_nerve_iff_map_sSup _).2
      rw [posetNerveOrderHom_nerveMap]
      exact lowerSetExtension_sSup F
    let x : (preserving P Q : SSet.{u}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ _ g, (functionSpaceVertexEquiv_mem_functorsPreservingColimits _).2 hg⟩
    refine ⟨x, (functionSpaceVertexEquiv _ _).symm.injective ?_⟩
    change vertexMap ((restrict P Q).app (op ⦋0⦌) x) = vertexMap y
    rw [restrictedVertex]
    have hx : vertexMap x.val = g := Equiv.symm_apply_apply _ _
    rw [hx, ← nerveMap_posetNerveOrderHom (vertexMap y)]
    apply nerve_poset_hom_ext
    intro z
    apply nerveEquiv.injective
    exact lowerSetExtension_principal F (nerveEquiv z)
  · intro x y hxy
    apply nonempty_edge_fullSubcategory_iff.2
    apply (vertex_edge_iff x.val y.val).2
    have hx : PreservesColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) (vertexMap x.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 x.property
    apply (le_iff_le_principal ((preservesAllColimits_nerve_iff_map_sSup _).1 hx)).2
    have h := (vertex_edge_iff _ _).1 hxy
    intro a
    have e (z : (preserving P Q : SSet.{u}) _⦋0⦌) :
        posetNerveOrderHom (vertexMap ((restrict P Q).app (op ⦋0⦌) z)) a =
          posetNerveOrderHom (vertexMap z.val) (principalLowerSet a) :=
      (congrArg (fun g ↦ posetNerveOrderHom g a) (restrictedVertex (P := P) (Q := Q) z)).trans
        (principal_eval _ a)
    exact (e x).symm.le.trans ((h a).trans (e y).le)

end HigherToposTheory.AllShapes
