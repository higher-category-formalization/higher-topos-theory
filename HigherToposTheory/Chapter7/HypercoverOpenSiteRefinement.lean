module

public import HigherToposTheory.Chapter7.HypercoverOpenSiteComponents
public import HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit

/-!
# The original open-chart refinement in the bounded spaces diagram
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.ParticularPointSite

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit

noncomputable section

local notation "H" => ObjectClass.split topology wholeChart

def geometricKanDiagram : OpenHypercover ⥤ KanCat.{0} where
  obj a := ⟨exInfinity.obj (geometricComponentDiagram.obj a), kanComplex_exInfinity _⟩
  map r := ObjectProperty.homMk (exInfinity.map (geometricComponentDiagram.map r))
  map_id a := by
    apply ObjectProperty.hom_ext
    change exInfinity.map (geometricComponentDiagram.map (𝟙 a)) = 𝟙 _
    rw [geometricComponentDiagram.map_id, exInfinity.map_id]
  map_comp r s := by
    apply ObjectProperty.hom_ext
    change exInfinity.map (geometricComponentDiagram.map (r ≫ s)) =
      exInfinity.map (geometricComponentDiagram.map r) ≫ exInfinity.map (geometricComponentDiagram.map s)
    rw [geometricComponentDiagram.map_comp, exInfinity.map_comp]

/-- A coded copy identifies its native Kan stage with the original geometric stage. -/
def geometricKanIso {a b : OpenHypercover} (e : a ≅ b) :
    toKan.obj (complete a) ≅ geometricKanDiagram.obj b :=
  ObjectProperty.isoMk _ (show (toKan.obj (complete a)).obj ≅ (geometricKanDiagram.obj a).obj from
    exInfinity.mapIso (geometricColimitIso a)) ≪≫ geometricKanDiagram.mapIso e

set_option backward.isDefEq.respectTransparency false in
private theorem geometricKanIso_naturality {a b A B : OpenHypercover}
    (e : a ≅ A) (f : b ≅ B) (r : A ⟶ B) :
    refinementMap (e.hom ≫ r ≫ f.inv) ≫ (geometricKanIso f).hom =
      (geometricKanIso e).hom ≫ geometricKanDiagram.map r := by
  apply ObjectProperty.hom_ext
  let t := e.hom ≫ r ≫ f.inv
  change exInfinity.map (colimMap t.hom.left) ≫
      (exInfinity.map (geometricColimitIso b).hom ≫ exInfinity.map (geometricComponentDiagram.map f.hom)) =
    (exInfinity.map (geometricColimitIso a).hom ≫ exInfinity.map (geometricComponentDiagram.map e.hom)) ≫
      exInfinity.map (geometricComponentDiagram.map r)
  rw [← Category.assoc, ← Functor.map_comp, geometricColimitIso_naturality, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp]
  have ht : t ≫ f.hom = e.hom ≫ r := by simp [t]
  rw [ht]

set_option backward.isDefEq.respectTransparency false in
/-- This is the image of the transported original refinement, with both original geometric stages. -/
theorem boundedToSpaces_geometricRefinement
    {i j : BoundedSplitHypercover.Index topology wholeChart} {a b : OpenHypercover}
    (e : decode H i ≅ a) (f : decode H j ≅ b) (r : a ⟶ b) :
    (boundedToSpaces topology wholeChart).app (op ⦋1⦌) (boundedRefinement topology wholeChart
      (e.hom ≫ r ≫ f.inv)) =
      (spacesEdgeOfHom ((geometricKanIso e).hom ≫ geometricKanDiagram.map r ≫
        (geometricKanIso f).inv)).edge := by
  rw [boundedToSpaces_refinement]
  apply congrArg (fun g ↦ (spacesEdgeOfHom g).edge)
  apply (cancel_mono (geometricKanIso f).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using geometricKanIso_naturality e f r

end
end HigherToposTheory.HypercoverInitiality.ParticularPointSite
