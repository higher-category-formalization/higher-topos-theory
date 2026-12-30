module

public import Examples.SpacesSliceSphereTransport
public import HigherToposTheory.Chapter6.RealizationArrowComparison
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit

/-!
# A transposition seen by both realization and ordinary colimit
-/

public section

noncomputable section

open CategoryTheory Limits SSet Opposite
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

/-- The inner walking isomorphism moves even though the outer operators are identities. -/
theorem swap_colimit_moves (v : coherentIso.{u} _⦋0⦌) :
    let F := (Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u}
    let q := (Functor.const SimplexCategoryᵒᵖ).map swap.{u}
    let x := (realizationIso F).inv.app (op ⦋0⦌) v
    let i := (realizationToColimit F).app (op ⦋0⦌)
    (colimMap q).app _ (i x) = i ((realizationMap q).app _ x) ∧
      (colimMap q).app _ (i x) ≠ i x := by
  intro F q x i
  refine ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (realizationToColimit_natural q).symm _) x, ?_⟩
  let n := op ⦋0⦌
  have hi : i x = (colimit.ι F n).app n v := by
    change ((realizationIso F).inv ≫ (realizationIso F).hom ≫ augmentation F).app n v = _
    rw [Iso.inv_hom_id_assoc]
    rfl
  let c : Cocone F := ⟨coherentIso, 𝟙 F⟩
  rw [hi, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, show colimit.ι F n ≫ colimMap q = q.app n ≫ colimit.ι F n from colimit.ι_map q n]
  intro h
  apply swap_moves v
  have e := congrArg ((colimit.desc F c).app n) h
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, colimit.ι_desc,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app (colimit.ι F n) (colimit.desc F c), colimit.ι_desc] at e
  exact e

end HigherToposTheory.SpacesSliceMapping.VertexExample
