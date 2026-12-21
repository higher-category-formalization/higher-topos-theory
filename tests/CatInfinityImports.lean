module

import HigherToposTheory.Chapter3.CatInfinity

/-!
Narrow-import checks for HTT Definition 3.0.0.1 and Remarks 3.0.0.2–3.0.0.5. Run with
`lake env lean -DwarningAsError=true tests/CatInfinityImports.lean` after building the Book.
See `Examples/CatInfinity.lean` for witnesses and a non-example.

This file is itself a module, so it sees only what `HigherToposTheory.Chapter3.CatInfinity`
exports publicly.
-/

open CategoryTheory EnrichedCategory MonoidalCategory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CatInfinityImportTests

noncomputable section

/-! ### Universes -/

-- Small quasicategories form a type in `Type (u + 1)`; the hom objects lie in `SSet.{u + 1}`;
-- `Cat∞` lies in `SSet.{u + 1}` and its large variant in `SSet.{u + 2}`.
example : Type (u + 1) := SmallQuasicategory.{u}
example (C D : SmallQuasicategory.{u}) : SSet.{u + 1} := C ⟶[SSet.{u + 1}] D
example : SSet.{u + 1} := catInfinity.{u}
example : SSet.{u + 2} := largeCatInfinity.{u}
example : largeCatInfinity.{u} = catInfinity.{u + 1} := rfl
example : catInfinity.{u} = simplicialNerveFunctor.obj catInfinitySimplicial.{u} := rfl

-- The enrichment is the one that the ambient opposite category of §3.3.2 dualizes.
example : catInfinitySimplicial.{u} = EnrichedCat.of SSet.{u + 1} SmallQuasicategory.{u} := rfl

/-! ### Remark 3.0.0.3 -/

example (C D : SmallQuasicategory.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex := inferInstance
example : catInfinity.{u}.Quasicategory := inferInstance
example : largeCatInfinity.{u}.Quasicategory := inferInstance

/-! ### Definition 3.0.0.1: the hom objects -/

-- The hom object embeds in the functor quasicategory of the lifts.
example (C D : SmallQuasicategory.{u}) : Mono (catInfinity.homInclusion C D) := inferInstance
example (C D : SmallQuasicategory.{u}) :
    catInfinity.funSpace C D = (ihom (catInfinity.lift C)).obj (catInfinity.lift D) := rfl
example (C D : SmallQuasicategory.{u}) : (catInfinity.funSpace C D).Quasicategory := inferInstance

end

end CatInfinityImportTests

example : List Lean.Name := [
  ``HigherToposTheory.catInfinity.range_homInclusion,
  ``HigherToposTheory.catInfinity.isGreatest_range_homInclusion,
  ``HigherToposTheory.catInfinity.homIsoEquivalenceCore,
  ``HigherToposTheory.catInfinity.homIsoEquivalenceCore_hom_ι,
  ``HigherToposTheory.catInfinity.homIsoULiftEquivalenceCore,
  ``HigherToposTheory.catInfinity.homIsoULiftEquivalenceCore_hom_comp,
  ``HigherToposTheory.catInfinity.eComp_assoc,
  ``HigherToposTheory.catInfinity.eComp_homInclusion,
  ``HigherToposTheory.catInfinity.eId_homInclusion,
  ``HigherToposTheory.catInfinity.homPointEquiv,
  ``HigherToposTheory.catInfinity.homPointEquiv_homInclusion,
  ``HigherToposTheory.catInfinity.homPointEquiv_comp,
  ``HigherToposTheory.catInfinity.homPointEquiv_id,
  ``HigherToposTheory.catInfinity.homVertexEquiv,
  ``HigherToposTheory.catInfinity.homInclusion_app_vertex,
  ``HigherToposTheory.catInfinity.vertexEquiv,
  ``HigherToposTheory.catInfinity.edgeEquiv,
  ``HigherToposTheory.catInfinity.edge_mem_range_homInclusion_iff,
  ``HigherToposTheory.catInfinity.oppositeIso,
  ``HigherToposTheory.catInfinity.oppositeIso_vertex,
  ``HigherToposTheory.mem_equivalenceCore_uliftFunctor_iff,
  ``HigherToposTheory.uliftEquivalenceCoreIso,
  ``HigherToposTheory.not_small_catInfinity,
  ``HigherToposTheory.not_exists_iso_uliftFunctor_catInfinity,
  ``HigherToposTheory.not_small_largeCatInfinity]
