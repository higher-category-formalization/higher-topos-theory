module

import HigherToposTheory.Chapter1.SimplicialJoinAssociativity

/-!
Narrow-import regressions for the associativity isomorphism of the Book join. Run with
`lake env lean -DwarningAsError=true tests/SimplicialJoinAssociativityImports.lean` after
building the Book.

This file is itself a module, so it sees only what
`HigherToposTheory.Chapter1.SimplicialJoinAssociativity` exports publicly.
-/

open CategoryTheory HigherToposTheory

universe u

/-- The Book associator unfolds to the shared one through the public import. -/
example (X Y Z : SSet.{u}) :
    simplicialJoinAssocIso X Y Z =
      LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z :=
  rfl

/-! Resolve all public declaration names explicitly, including the generated `_assoc` forms. -/
example : List Lean.Name := [
  ``HigherToposTheory.simplicialJoin_map_comp_map,
  ``HigherToposTheory.simplicialJoin_map_comp_map_assoc,
  ``HigherToposTheory.simplicialJoin_map_id,
  ``HigherToposTheory.simplicialJoinAssocIso,
  ``HigherToposTheory.simplicialJoinAssocIso_naturality,
  ``HigherToposTheory.simplicialJoinAssocIso_naturality_assoc,
  ``HigherToposTheory.inl_simplicialJoinAssocIso_hom,
  ``HigherToposTheory.inl_simplicialJoinAssocIso_hom_assoc,
  ``HigherToposTheory.mapInl_simplicialJoinAssocIso_hom,
  ``HigherToposTheory.mapInl_simplicialJoinAssocIso_hom_assoc,
  ``HigherToposTheory.mapInr_simplicialJoinAssocIso_hom,
  ``HigherToposTheory.mapInr_simplicialJoinAssocIso_hom_assoc,
  ``HigherToposTheory.inr_simplicialJoinAssocIso_hom,
  ``HigherToposTheory.inr_simplicialJoinAssocIso_hom_assoc,
  ``HigherToposTheory.inl_simplicialJoinAssocIso_inv,
  ``HigherToposTheory.inl_simplicialJoinAssocIso_inv_assoc]
