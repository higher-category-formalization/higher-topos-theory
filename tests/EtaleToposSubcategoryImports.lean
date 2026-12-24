module

import HigherToposTheory.Chapter6.EtaleToposSubcategory

/-!
Narrow import test for the second paragraph of HTT Remark 6.3.5.2: the public names, seen from a
module that imports only the final file.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``edge_mem_wideHomotopySubcategory_iff,
  ``isIso_homMk_wideHomotopySubcategory_iff,
  ``isEtaleRightGeometricMorphism_pushforward_iff,
  ``edgePushforward_mk',
  ``rTopEtaleHom,
  ``rTopEtaleHom_homMk_iff,
  ``isMultiplicative_rTopEtaleHom,
  ``isomorphisms_le_rTopEtaleHom,
  ``mem_rTopEt_vertex,
  ``mem_rTopEt_iff,
  ``edge_mem_rTopEt_iff,
  ``edge_mem_rTopEt_iff_isEtale,
  ``mem_image_rTopEt_iff,
  ``innerFibration_rTopEt_ι,
  ``edge_mem_rTopEt_of_isIso,
  ``isIso_homMk_rTopEt_iff,
  ``isIso_homMk_rTopEt_iff_categoricalEquivalences]

/-- The class `rTopEt` unfolds to the general construction of HTT §1.2.11. -/
example : rTopEt.{u} = wideHomotopySubcategory _ rTopEtaleHom.{u} := rfl

/-- An étale geometric morphism which is an equivalence in `RTop` is an equivalence in `RTop^ét`. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) (hp : p.IsEtale)
    [h : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (geometricMorphismEdge p))))] :
    IsIso (homMk (Edge.mk' (X := (rTopEt.{u} : SSet.{u + 2}))
      ⟨_, (geometricMorphismEdge_mem_rTopEt_iff p).2 hp⟩)) :=
  (isIso_homMk_rTopEt_iff _).2 h

/-- An endomorphism in `RTop` whose direct image is homotopic to the identity lies in `RTop^ét`. -/
example {v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v v)
    (h : AreHomotopic (edgePushforward e) (𝟙 _)) : e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  have : homMk e = 𝟙 _ := by
    rw [← HomotopyCategory.homMk_id, homMk_eq_homMk_rTop_iff, edgePushforward_id]
    exact h
  have : IsIso (homMk e) := this ▸ inferInstance
  exact edge_mem_rTopEt_of_isIso e

/-- `RTop^ét` is an ∞-category by instance search. -/
example : (rTopEt.{u} : SSet.{u + 2}).Quasicategory := inferInstance
