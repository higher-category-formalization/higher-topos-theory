module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexFinalAttachment
import all HigherToposTheory.Chapter3.MarkedMappingSimplexFinalAttachment
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {m n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌)

set_option backward.isDefEq.respectTransparency false

/-- Restriction preserves and reflects the actual fiber-coordinate marking. -/
theorem cartesianMappingSimplexMap_mem_marked_iff
    (e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D)) :
    e ≫ cartesianMappingSimplexMap D g ∈ (markedCartesianMappingSimplex D).marked ↔
      e ∈ (markedCartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D)).marked := by
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have he : SSet.yonedaEquiv.symm (⟨f, x⟩ : (cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D)) _⦋1⦌) ≫
      cartesianMappingSimplexMap D g =
      SSet.yonedaEquiv.symm (⟨f ≫ g, x⟩ : (cartesianMappingSimplex D) _⦋1⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  change _ ∈ cartesianMappingSimplexMarkedEdges D ↔
    _ ∈ cartesianMappingSimplexMarkedEdges (g.toOrderHom.toFunctor.op ⋙ D)
  rw [he, cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm,
    cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm]
  rfl

private def prefixUnderlyingIso : cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D) ≅
    pullback (cartesianMappingSimplexProjection D) (stdSimplex.map g) :=
  (isPullback_cartesianMappingSimplexMap D g).isoPullback

private theorem prefixUnderlyingIso_fst :
    (prefixUnderlyingIso D g).hom ≫ pullback.fst _ _ = cartesianMappingSimplexMap D g :=
  (isPullback_cartesianMappingSimplexMap D g).isoPullback_hom_fst

/-- The marked prefix is the literal old part, with the induced marking. -/
def markedCartesianMappingSimplexPrefixIso :
    markedCartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D) ≅
      (markedMappingSimplexOldPart D (stdSimplex.map g)).left where
  hom := ⟨(prefixUnderlyingIso D g).hom, fun {e} he ↦ by
    change (e ≫ (prefixUnderlyingIso D g).hom) ≫ pullback.fst _ _ ∈
      (markedCartesianMappingSimplex D).marked
    rw [Category.assoc, prefixUnderlyingIso_fst]
    exact (cartesianMappingSimplexMap_mem_marked_iff D g e).2 he⟩
  inv := ⟨(prefixUnderlyingIso D g).inv, fun {e} he ↦ by
    apply (cartesianMappingSimplexMap_mem_marked_iff D g _).1
    rw [Category.assoc, ← prefixUnderlyingIso_fst, Iso.inv_hom_id_assoc]
    exact he⟩
  hom_inv_id := MarkedSSet.hom_ext (prefixUnderlyingIso D g).hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext (prefixUnderlyingIso D g).inv_hom_id

/-- The literal old part is the restricted Cartesian mapping simplex
postcomposed with the sharp base map. -/
def markedCartesianMappingSimplexPrefixOverIso :
    (Over.map (MarkedSSet.sharp.map (stdSimplex.map g))).obj
      (markedCartesianMappingSimplexOver (g.toOrderHom.toFunctor.op ⋙ D)) ≅
      markedMappingSimplexOldPart D (stdSimplex.map g) :=
  Over.isoMk (markedCartesianMappingSimplexPrefixIso D g) (by
    apply MarkedSSet.hom_ext
    change (prefixUnderlyingIso D g).hom ≫
        pullback.fst (cartesianMappingSimplexProjection D) (stdSimplex.map g) ≫
          cartesianMappingSimplexProjection D =
      cartesianMappingSimplexProjection (g.toOrderHom.toFunctor.op ⋙ D) ≫ stdSimplex.map g
    rw [← Category.assoc, prefixUnderlyingIso_fst]
    exact (isPullback_cartesianMappingSimplexMap D g).w)


end

end HigherToposTheory
