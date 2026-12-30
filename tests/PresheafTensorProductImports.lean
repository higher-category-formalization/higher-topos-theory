module

import HigherToposTheory.Chapter5.PresheafTensorProduct

/-! Narrow-import consumers of the presheaf tensor product. -/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresheafTensorProduct
open scoped Simplicial

universe u w

variable (A B : SSet.{u}) {D : SSet.{max (u + 1) w}} [D.Quasicategory]

-- The bivariant restriction is the composite of the two one-variable Yoneda restrictions,
-- conjugated by currying and the closed self-enrichment isomorphism, and is an equivalence.
example (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences
      ((funLCurryingIso.{u, max (u + 1) w} (C := PresheafAmbient.presheaves.{u, w} A)
          (C' := PresheafAmbient.presheaves.{u, w} B) hD).inv ≫
        funLYonedaRestriction.{u, w} B
          (funL.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A) D) ≫
        (ihom (source.{u, w} B)).map (funLYonedaRestriction.{u, w} A D) ≫
        (selfEnrichmentTensorIso (source.{u, w} A) (source.{u, w} B)).inv.app D) := by
  rw [← bifunctorRestriction_eq.{u, w} A B hD]
  exact categoricalEquivalences_bifunctorRestriction.{u, w} A B hD

-- Any universal bifunctor restricts to the Yoneda map of `A × B` and its precomposition map
-- sends each colimit-preserving `G` to `T ≫ G`.
example (hD : PresheafAmbient.AdmitsSmallColimits.{u} D)
    (G : PresheafAmbient.presheaves.{u, w} (A ⊗ B) ⟶ D)
    (hG : PresheafAmbient.PreservesSmallColimits.{u} G) :
    ∃ (T : PresheafAmbient.presheaves.{u, w} A ⊗ PresheafAmbient.presheaves.{u, w} B ⟶
        PresheafAmbient.presheaves.{u, w} (A ⊗ B))
      (hT : PreservesSmallColimitsSeparately.{u, max (u + 1) w} T),
      categoricalEquivalences (tensorPrecomp.{u, w} hT D) ∧
        ((tensorPrecomp.{u, w} hT D).app (op ⦋0⦌)
            ⟨functionSpaceVertexEquiv _ D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩).val =
          functionSpaceVertexEquiv _ D (T ≫ G) := by
  obtain ⟨T, hT, _, hU⟩ := exists_universal_tensorBifunctor.{u, w} A B
  exact ⟨T, hT, hU hD, tensorPrecomp_vertex hT G hG⟩

-- Naturality of the self-enrichment comparison in both variables, in an arbitrary closed
-- monoidal category.
example {V : Type*} [Category V] [MonoidalCategory V] [MonoidalClosed V] {x x' a a' : V}
    (f : x' ⟶ x) (g : a' ⟶ a) (y : V) :
    (pre (f ⊗ₘ g)).app y =
      (selfEnrichmentTensorIso x a).hom.app y ≫ (ihom a).map ((pre f).app y) ≫
        (pre g).app ((ihom x').obj y) ≫ (selfEnrichmentTensorIso x' a').inv.app y :=
  (selfEnrichmentTensorIso_pre_inv f g y).symm
