module

public import HigherToposTheory.Chapter7.BoundedHypercoverInitiality
public import HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit

/-!
# The bounded diagram of hypercover spaces

Restrict the actual split-hypercover diagram to the lifted Book bounded
index. Its vertices and edges retain the decoded hypercovers and the
images under Ex∞ of their original colimit maps.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HypercoverIndex HigherToposTheory.CoherentHypercoverIndex
open HigherToposTheory.DerivedHypercoverColimit
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverInitiality

universe u
noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

local notation "H" => ObjectClass.split J X

/-- The actual restriction of the coherent hypercover diagram to the lifted bounded nerve. -/
@[expose] public def boundedToSpaces :
    (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H) ⟶ spaces.{u} :=
  smallInclusion H ≫ toSpaces

private theorem codedVertex (i : BoundedSplitHypercover.Index J X) :
    IsCoded H (HomotopyCategory.mk
      ((simplicialNerveVertexEquiv (KanIndex H)).symm (complete (decode H i)))) :=
  ⟨i, rfl⟩

/-- The vertex of a decoded bounded hypercover in the lifted small index. -/
public def boundedVertex (i : BoundedSplitHypercover.Index J X) :
    ((SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H)) _⦋0⦌ :=
  (smallIndexIso H).inv.app (op ⦋0⦌)
    ⟨_, (mem_fullSubcategory_obj_zero _ _).2 (codedVertex J X i)⟩

/-- The restricted diagram takes the coded hypercover to its actual Kan colimit stage. -/
public theorem boundedToSpaces_vertex (i : BoundedSplitHypercover.Index J X) :
    (boundedToSpaces J X).app (op ⦋0⦌) (boundedVertex J X i) =
      spaces.ofKan (toKan.obj (complete (decode H i))) := by
  rw [boundedToSpaces, Category.assoc, NatTrans.comp_app, boundedVertex]
  change (boundedInclusion H ≫ toSpaces).app (op ⦋0⦌)
    (((smallIndexIso H).inv ≫ (smallIndexIso H).hom).app (op ⦋0⦌) _) = _
  rw [Iso.inv_hom_id]
  exact toSpaces_vertex (decode H i)

private theorem refinement_mem {i j : BoundedSplitHypercover.Index J X}
    (r : decode H i ⟶ decode H j) :
    refinementSimplex r ∈ (fullSubcategory (IndexNerve H) (IsCoded H)).obj (op ⦋1⦌) := by
  apply (mem_fullSubcategory_obj (IsCoded H) (refinementSimplex r)).2
  intro α
  have hα : α = SimplexCategory.δ 0 ∨ α = SimplexCategory.δ 1 := by
    have h (k : Fin 2) (hk : α.toOrderHom 0 = (SimplexCategory.δ k).toOrderHom 0) :
        α = SimplexCategory.δ k := by
      exact SimplexCategory.Hom.ext_zero_left _ _ hk
    let k : Fin 2 := α.toOrderHom 0
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with e | e
    · exact Or.inr (h 1 e)
    · exact Or.inl (h 0 e)
  let e := simplicialNerveEdge (show complete (decode H i) ⟶ complete (decode H j) from r)
  rcases hα with rfl | rfl
  · change IsCoded H (HomotopyCategory.mk
      ((SimplicialNerve (KanIndex H)).δ 0 e.edge))
    rw [e.tgt_eq]
    exact codedVertex J X j
  · change IsCoded H (HomotopyCategory.mk
      ((SimplicialNerve (KanIndex H)).δ 1 e.edge))
    rw [e.src_eq]
    exact codedVertex J X i

/-- The original refinement between two coded hypercovers as a simplex of the lifted small index. -/
public def boundedRefinement {i j : BoundedSplitHypercover.Index J X}
    (r : decode H i ⟶ decode H j) :
    ((SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H)) _⦋1⦌ :=
  (smallIndexIso H).inv.app (op ⦋1⦌) ⟨refinementSimplex r, refinement_mem J X r⟩

/-- Restriction retains the literal refinement simplex in the original nerve. -/
public theorem smallInclusion_boundedRefinement {i j : BoundedSplitHypercover.Index J X}
    (r : decode H i ⟶ decode H j) :
    (smallInclusion H).app (op ⦋1⦌) (boundedRefinement J X r) = refinementSimplex r := by
  change (boundedInclusion H).app (op ⦋1⦌)
    (((smallIndexIso H).inv ≫ (smallIndexIso H).hom).app (op ⦋1⦌) _) = _
  rw [Iso.inv_hom_id]
  rfl

/-- The actual restricted diagram sends a coded strict refinement to the original Kan-stage map. -/
public theorem boundedToSpaces_refinement {i j : BoundedSplitHypercover.Index J X}
    (r : decode H i ⟶ decode H j) :
    (boundedToSpaces J X).app (op ⦋1⦌) (boundedRefinement J X r) =
      (spacesEdgeOfHom (refinementMap r)).edge := by
  change toSpaces.app (op ⦋1⦌)
    ((smallInclusion H).app (op ⦋1⦌) (boundedRefinement J X r)) = _
  rw [smallInclusion_boundedRefinement, toSpaces_refinement]

end
end HigherToposTheory.HypercoverInitiality
