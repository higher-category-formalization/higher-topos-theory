module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictSphereHomAction

/-! Evaluate the strict pointed Hom class at the exact sphere and
read the chosen strictly based representative. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories SimplicialComponents
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

private def originalStrictSphereGroupValue (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌)
    (h : strictVertexObject (Y := Z) z ⟶ strictVertexObject (Y := sourceSphere n) (sourceSphereVertex n)) :
    SimplicialHomotopyGroup Z.obj (n + 1) z :=
  strictSphereFiberGroupEquiv (Z := Z) n z
    (strictVertexHomComponents (Y := sourceSphere n) (Z := Z) (sourceSphereVertex n) z h)

private theorem strictBasedHom_apply_components {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    {B : Type v} (F : π₀ (originallyPointed z ⟶[SSet.{u+1}] originallyPointed y) → B)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    F (strictVertexHomComponents y z (strictBasedHom y z f hf)) =
      F (π₀.mk (originalStrictMapPoint y z f hf)) :=
  congrArg F (strictVertexHomComponents_strictBasedHom y z f hf)

/-- The strict Hom action is evaluated on the literal based map in
the strict slice, using its component in the exact restriction fibre. -/
theorem originalStrictSphereGroupValue_strictMap (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌)
    (f : sourceSphere.{u} n ⟶ Z) (hf : f.hom.app (op ⦋0⦌) (sourceSphereVertex n) = z) :
    originalStrictSphereGroupValue n z (strictBasedHom (Y := sourceSphere n) (sourceSphereVertex n) z f hf) =
      strictSphereFiberGroupEquiv (Z := Z) n z
        (π₀.mk (originalStrictMapPoint (Y := sourceSphere n) (Z := Z) (sourceSphereVertex n) z f hf)) :=
  strictBasedHom_apply_components (Y := sourceSphere n) (Z := Z) (sourceSphereVertex n) z
    (strictSphereFiberGroupEquiv (Z := Z) n z) f hf

end
end HigherToposTheory.HoyoisEquivalenceRecognition
