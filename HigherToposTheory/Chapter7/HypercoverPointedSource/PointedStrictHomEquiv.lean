module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeGroups
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictSphereGroupMap
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedEdgeTriangle

/-! Relate the exact ordinary strict Hom action to the Hom action
on the literal pointed vertices of the compact test. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private abbrev originalStrictPointedToOp :=
  mapHomotopyCategory pointedKanComparison.{u} ⋙ (opHomotopyEquiv pointedNerve.{u}).functor

private def originalStrictPointedToOpFullyFaithful :
    originalStrictPointedToOp.{u}.FullyFaithful :=
  originalPointedKanComparisonFullyFaithful.comp (opHomotopyEquiv pointedNerve.{u}).fullyFaithfulFunctor

private def originalStrictPointedHomEquiv {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌) :
    (strictVertexObject (Y := B) b ⟶ strictVertexObject (Y := A) a) ≃
      (originalPointedObject (Y := A) a ⟶ originalPointedObject (Y := B) b) :=
  let f := originalStrictPointedToOpFullyFaithful.{u}.homEquiv
    (X := strictVertexObject (Y := B) b) (Y := strictVertexObject (Y := A) a)
  let g := Equiv.cast (congrArg₂ (fun (s t : (pointedNerve.{u}).HomotopyCategoryᵒᵖ) => s ⟶ t)
    (comparedVertexObject_op (Y := B) b) (comparedVertexObject_op (Y := A) a))
  f.trans (g.trans (CategoryTheory.opEquiv (op (originalPointedObject b)) (op (originalPointedObject a))))

private theorem originalPointedHom_cast {C : Type v} [Category.{w} C] {x y X Y : C}
    (hx : x = X) (hy : y = Y) (f : x ⟶ y) :
    Equiv.cast (congrArg₂ (fun (s t : C) => s ⟶ t) hx hy) f =
      eqToHom hx.symm ≫ f ≫ eqToHom hy := by
  subst X Y
  simp

private theorem originalStrictPointedHomEquiv_readback {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (f : strictVertexObject (Y := B) b ⟶ strictVertexObject (Y := A) a) :
    (originalStrictPointedHomEquiv a b f).op =
      eqToHom (comparedVertexObject_op (Y := B) b).symm ≫ originalStrictPointedToOp.{u}.map f ≫
        eqToHom (comparedVertexObject_op (Y := A) a) :=
  originalPointedHom_cast (C := (pointedNerve.{u}).HomotopyCategoryᵒᵖ) (comparedVertexObject_op b)
    (comparedVertexObject_op a) (originalStrictPointedToOp.{u}.map f)

private theorem originalStrictPointedHomEquiv_comp {A B C : KanCat.{u}} (a : A.obj _⦋0⦌)
    (b : B.obj _⦋0⦌) (c : C.obj _⦋0⦌)
    (f : strictVertexObject (Y := B) b ⟶ strictVertexObject (Y := A) a)
    (g : strictVertexObject (Y := C) c ⟶ strictVertexObject (Y := B) b) :
    originalStrictPointedHomEquiv a c (g ≫ f) =
      originalStrictPointedHomEquiv a b f ≫ originalStrictPointedHomEquiv b c g := by
  apply Quiver.Hom.op_inj
  rw [op_comp, originalStrictPointedHomEquiv_readback, originalStrictPointedHomEquiv_readback,
    originalStrictPointedHomEquiv_readback, Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The exact compact-sphere Hom value commutes with the fully faithful
strict comparison on its expressed ordinary pointed maps. -/
theorem originalPointedSphereHomEquiv_strict (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌)
    (h : strictVertexObject (Y := Z) z ⟶ strictVertexObject (Y := sourceSphere n) (sourceSphereVertex n)) :
    originalPointedSphereHomEquiv n z (originalStrictPointedHomEquiv (sourceSphereVertex n) z h) =
      originalStrictSphereGroupValue n z h := by
  let e := originalStrictPointedHomEquiv (A := sourceSphere n) (sourceSphereVertex n) z
  change originalStrictSphereGroupValue n z (e.symm (e h)) = _
  exact congrArg (originalStrictSphereGroupValue n z) (e.symm_apply_apply h)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
