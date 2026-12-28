module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictSphereGroupValue

/-! Precomposition by the opposite strict pointed Kan arrow acts on
the represented positive groups by the original based map. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private theorem strictBasedHom_precompose_of {X Y Z : KanCat.{u}} (x : X.obj _⦋0⦌)
    (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z)
    {C D : Type v} (FY : (strictVertexObject (Y := Y) y ⟶ strictVertexObject (Y := X) x) → C)
    (FZ : (strictVertexObject (Y := Z) z ⟶ strictVertexObject (Y := X) x) → D)
    (m : C → D)
    (H : ∀ (g : X ⟶ Y) (hg : g.hom.app (op ⦋0⦌) x = y),
      FZ (strictBasedHom x z (g ≫ f) ((congrArg (f.hom.app (op ⦋0⦌)) hg).trans hf)) =
        m (FY (strictBasedHom x y g hg)))
    (h : strictVertexObject (Y := Y) y ⟶ strictVertexObject (Y := X) x) :
    FZ (strictBasedHom y z f hf ≫ h) = m (FY h) := by
  obtain ⟨g, hg, rfl⟩ := strictBasedHom_surjective x y h
  exact (congrArg FZ (strictBasedHom_comp x y z g f hg hf)).trans (H g hg)

private theorem originalStrictSphereGroupValue_readback (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌)
    (f : sourceSphere.{u} n ⟶ Z) (hf : f.hom.app (op ⦋0⦌) (sourceSphereVertex n) = z) :
    originalStrictSphereGroupValue n z (strictBasedHom (Y := sourceSphere n) (sourceSphereVertex n) z f hf) =
      let : Z.obj.KanComplex := Z.property
      sphereClass (exInfinityUnit.app (∂Δ[n + 2] : SSet.{u}) ≫ f.hom) hf :=
  (originalStrictSphereGroupValue_strictMap n z f hf).trans
    (strictSphereFiberGroupEquiv_strictMap n z f hf)

private theorem sphereClass_comp_map {Y Z : SSet.{u}} [Y.KanComplex] [Z.KanComplex]
    (n : ℕ) (y : Y _⦋0⦌) (z : Z _⦋0⦌) (f : Y ⟶ Z) (hf : f.app (op ⦋0⦌) y = z)
    {S : SSet.{u}} (i : (∂Δ[n + 2] : SSet.{u}) ⟶ S) (g : S ⟶ Y)
    (hg : (i ≫ g).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y) :
    sphereClass (n := n + 1) (x := z) (i ≫ g ≫ f) ((congrArg (f.app (op ⦋0⦌)) hg).trans hf) =
      map (n := n + 1) (x := y) f z hf (sphereClass (n := n + 1) (x := y) (i ≫ g) hg) := by
  have h := map_sphereClass (n := n + 1) (x := y) f z hf (i ≫ g) hg
  let V := {k : (∂Δ[n + 2] : SSet.{u}) ⟶ Z //
    k.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = z}
  let v : V := ⟨i ≫ g ≫ f, (congrArg (f.app (op ⦋0⦌)) hg).trans hf⟩
  let w : V := ⟨(i ≫ g) ≫ f, (congrArg (f.app (op ⦋0⦌)) hg).trans hf⟩
  let ev : V → SimplicialHomotopyGroup Z (n + 1) z :=
    fun a => sphereClass (n := n + 1) (x := z) a.val a.property
  have hh : v = w := Subtype.ext (Category.assoc i g f).symm
  exact (congrArg ev hh).trans h.symm

/-- Compare the positive sphere action on the exact strict homotopy
category with that of its original strict based Kan map. -/
theorem originalStrictSphereGroupMap (n : ℕ) {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z)
    (h : strictVertexObject (Y := Y) y ⟶ strictVertexObject (Y := sourceSphere n) (sourceSphereVertex n)) :
    originalStrictSphereGroupValue n z (strictBasedHom y z f hf ≫ h) =
      let : Y.obj.KanComplex := Y.property
      let : Z.obj.KanComplex := Z.property
      map f.hom z hf (originalStrictSphereGroupValue n y h) := by
  let : Y.obj.KanComplex := Y.property
  let : Z.obj.KanComplex := Z.property
  let m := map (n := n + 1) f.hom z hf
  let i := exInfinityUnit.app (∂Δ[n + 2] : SSet.{u})
  apply strictBasedHom_precompose_of (sourceSphereVertex n) y z f hf
    (originalStrictSphereGroupValue n y) (originalStrictSphereGroupValue n z) m _ h
  intro g hg
  let hgf := (congrArg (f.hom.app (op ⦋0⦌)) hg).trans hf
  exact (originalStrictSphereGroupValue_readback n z (g ≫ f) hgf).trans
    ((sphereClass_comp_map n y z f.hom hf i g.hom hg).trans
      (congrArg m (originalStrictSphereGroupValue_readback n y g hg).symm))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
