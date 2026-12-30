module

public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Morphisms of the homotopy category of `RTop`

The ∞-category `RTop` of
[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619) is the subcomplex
`rTop` of `largeCatInfinity` whose vertices are the ∞-topoi and whose edges are the direct images of
geometric morphisms. Here we describe its homotopy category in terms of functors:

- every edge from `v` to `w` has a direct image functor `edgePushforward e`, which underlies a
  geometric morphism (`exists_geometricMorphism_edgePushforward`), and all geometric morphisms occur
  (`exists_edgePushforward_eq`);
- a triangle commutes in the homotopy category if and only if the direct images compose up to
  homotopy (`homMk_comp_homMk_rTop_iff`), and two edges have the same class if and only if their
  direct images are homotopic (`homMk_eq_homMk_rTop_iff`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ProperGeometricMorphisms

noncomputable section

/-- The underlying edge of `largeCatInfinity`. -/
private def coherentEdgeOfEdge {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from catInfinity.vertexEquiv.{u + 1} v.1)
      (catInfinity.vertexEquiv.{u + 1} w.1) :=
  ⟨SSet.yonedaEquiv.symm e.edge.1,
   by
     change catInfinity.vertexEquiv.{u + 1}
         (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge.1)) = _
     rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
     exact congrArg _ (congrArg Subtype.val e.src_eq),
   by
     change catInfinity.vertexEquiv.{u + 1}
         (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge.1)) = _
     rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
     exact congrArg _ (congrArg Subtype.val e.tgt_eq)⟩

/-- The direct image functor of an edge of `RTop`. -/
def edgePushforward {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    vertexCarrier v.1 ⟶ vertexCarrier w.1 :=
  catInfinity.edgeEquiv.{u + 1} _ _ (coherentEdgeOfEdge e)

private theorem edgeEquiv_symm_edgePushforward {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge v w) : ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv.{u + 1} v.1)
      (catInfinity.vertexEquiv.{u + 1} w.1)).symm (edgePushforward e)).val =
        SSet.yonedaEquiv.symm e.edge.1 :=
  congrArg Subtype.val (Equiv.symm_apply_apply _ _)

private theorem yonedaEquiv_edgeEquiv_symm {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge v w) : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1}
      (catInfinity.vertexEquiv.{u + 1} v.1) (catInfinity.vertexEquiv.{u + 1} w.1)).symm
        (edgePushforward e)).val = e.edge.1 := by
  rw [edgeEquiv_symm_edgePushforward, Equiv.apply_symm_apply]

/-- **Every edge of `RTop` is a geometric morphism.** -/
theorem exists_geometricMorphism_edgePushforward {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge v w) : ∃ φ : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (vertexCarrier w.1),
      φ.pushforward = edgePushforward e := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact isGeometricMorphismEdge_of_mem_rTop e

/-- **Every geometric morphism is an edge of `RTop`.** -/
theorem exists_edgePushforward_eq {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (φ : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (vertexCarrier w.1)) :
    ∃ e : Edge v w, edgePushforward e = φ.pushforward := by
  let c := (catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv.{u + 1} v.1)
    (catInfinity.vertexEquiv.{u + 1} w.1)).symm φ.pushforward
  have hc := mem_rTop_edge_of_geometricMorphism φ
  refine ⟨Edge.mk ⟨SSet.yonedaEquiv c.val, hc⟩ (Subtype.ext ?_) (Subtype.ext ?_), ?_⟩
  · apply catInfinity.vertexEquiv.{u + 1}.injective
    refine Eq.trans ?_ c.property.1
    exact congrArg _ (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  · apply catInfinity.vertexEquiv.{u + 1}.injective
    refine Eq.trans ?_ c.property.2
    exact congrArg _ (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  · refine (Equiv.eq_symm_apply _).1 (Subtype.ext ?_)
    exact Equiv.symm_apply_apply _ _

/-- The direct image of an identity edge is the identity. -/
@[simp]
theorem edgePushforward_id (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    edgePushforward (Edge.id v) = 𝟙 (vertexCarrier v.1) :=
  (Equiv.eq_symm_apply _).1 (Subtype.ext (edgeEquiv_symm_id_eq_degenerate v.1).symm)

/-- **Triangles in the homotopy category of `RTop`.** A triangle commutes if and only if the direct
images compose up to homotopy. -/
theorem homMk_comp_homMk_rTop_iff {v w x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w)
    (f : Edge w x) (g : Edge v x) : homMk e ≫ homMk f = homMk g ↔
      AreHomotopic (edgePushforward g) (edgePushforward e ≫ edgePushforward f) := by
  constructor
  · intro h
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
    have hδ (i : Fin 3) : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm t.simplex.1 =
        SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).δ i t.simplex.1) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine areHomotopic_of_twoSimplex (SSet.yonedaEquiv.symm t.simplex.1) ?_ ?_ ?_ <;>
      rw [edgeEquiv_symm_edgePushforward, hδ]
    · exact congrArg (fun s ↦ SSet.yonedaEquiv.symm s) (congrArg Subtype.val t.d₂)
    · exact congrArg (fun s ↦ SSet.yonedaEquiv.symm s) (congrArg Subtype.val t.d₀)
    · exact congrArg (fun s ↦ SSet.yonedaEquiv.symm s) (congrArg Subtype.val t.d₁)
  · intro h
    obtain ⟨τ, h₂, h₀, h₁⟩ := exists_twoSimplex_of_areHomotopic h
    obtain ⟨φ₂, hφ₂⟩ := exists_geometricMorphism_edgePushforward e
    obtain ⟨φ₀, hφ₀⟩ := exists_geometricMorphism_edgePushforward f
    obtain ⟨φ₁, hφ₁⟩ := exists_geometricMorphism_edgePushforward g
    have hτ := mem_rTop_twoSimplex_of_edges τ φ₂ φ₀ φ₁ (hφ₂ ▸ h₂) (hφ₀ ▸ h₀) (hφ₁ ▸ h₁)
    have key {i : Fin 3} {a b : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b)
        (hk : stdSimplex.δ i ≫ τ = ((catInfinity.edgeEquiv.{u + 1} _ _).symm
          (edgePushforward k)).val) :
        (rTop.{u} : SSet.{u + 2}).δ i ⟨SSet.yonedaEquiv τ, hτ⟩ = k.edge := by
      apply Subtype.ext
      refine Eq.trans ?_ (yonedaEquiv_edgeEquiv_symm k)
      rw [← hk]
      exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    exact HomotopyCategory.homMk_comp_homMk
      { simplex := ⟨SSet.yonedaEquiv τ, hτ⟩, d₂ := key e h₂, d₀ := key f h₀, d₁ := key g h₁ }

/-- **Morphisms in the homotopy category of `RTop`** are homotopy classes of direct images of
geometric morphisms. -/
theorem homMk_eq_homMk_rTop_iff {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e f : Edge v w) :
    homMk e = homMk f ↔ AreHomotopic (edgePushforward e) (edgePushforward f) := by
  rw [eq_comm, ← Category.comp_id (homMk f), ← HomotopyCategory.homMk_id,
    homMk_comp_homMk_rTop_iff, edgePushforward_id, Category.comp_id]

end

end HigherToposTheory.ProperGeometricMorphisms
