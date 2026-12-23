module

public import HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X T S : SSet.{u}} {B D E : SmallSimplicialCategory.{u}}

private theorem coneFree_labelTransport (r : X ⟶ S) {φ ψ : coherentRealization.obj S ⟶ B}
    (h : φ = ψ) :
    coneFree r φ ≫ eqToHom (congrArg (coherentRelativeCone r) h) = coneFree r ψ := by
  subst ψ
  simp

private theorem coneBase_labelTransport (r : X ⟶ S) {φ ψ : coherentRealization.obj S ⟶ B}
    (h : φ = ψ) :
    coherentRelativeConeBase r φ ≫ eqToHom (congrArg (coherentRelativeCone r) h) =
      coherentRelativeConeBase r ψ := by
  subst ψ
  simp

/-- The actual map of relative cones for a composite change of label
is the composite of the two original cone maps. -/
private theorem coneTargetMap_composite (r : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (j : D ⟶ E) :
    coneTargetMap φ i r ≫ coneTargetMap (φ ≫ i) j r ≫
        eqToHom (congrArg (coherentRelativeCone r) (Category.assoc φ i j)) =
      coneTargetMap φ (i ≫ j) r := by
  let e := Category.assoc φ i j
  let t := eqToHom (congrArg (coherentRelativeCone r) e)
  apply pushout.hom_ext
  · change coneFree r φ ≫ (coneTargetMap φ i r ≫ coneTargetMap (φ ≫ i) j r ≫ t) =
      coneFree r φ ≫ coneTargetMap φ (i ≫ j) r
    calc
      _ = coneFree r (φ ≫ i) ≫ (coneTargetMap (φ ≫ i) j r ≫ t) := by
        rw [← Category.assoc (coneFree r φ), coneTargetMap_free]
      _ = coneFree r ((φ ≫ i) ≫ j) ≫ t := by
        rw [← Category.assoc (coneFree r (φ ≫ i)), coneTargetMap_free]
      _ = _ := (coneFree_labelTransport r e).trans (coneTargetMap_free φ (i ≫ j) r).symm
  · change coherentRelativeConeBase r φ ≫ (coneTargetMap φ i r ≫ coneTargetMap (φ ≫ i) j r ≫ t) =
      coherentRelativeConeBase r φ ≫ coneTargetMap φ (i ≫ j) r
    calc
      _ = i ≫ (coherentRelativeConeBase r (φ ≫ i) ≫ coneTargetMap (φ ≫ i) j r ≫ t) := by
        rw [← Category.assoc (coherentRelativeConeBase r φ), coneTargetMap_base, Category.assoc i]
      _ = (i ≫ j) ≫ coherentRelativeConeBase r (φ ≫ i ≫ j) := by
        rw [← Category.assoc (coherentRelativeConeBase r (φ ≫ i)), coneTargetMap_base,
          Category.assoc j, coneBase_labelTransport r e, Category.assoc i]
      _ = _ := (coneTargetMap_base φ (i ≫ j) r).symm

/-- The actual source and target changes commute on their original
relative cones, including the original cone vertex and label leg. -/
private theorem coherentRelativeConeSourceTargetChange (r : X ⟶ T) (p : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) :
    coneTargetMap φ i (r ≫ p) ≫ (coherentRelativeConeSourceChange p (φ ≫ i) r).hom =
    (coherentRelativeConeSourceChange p φ r).hom ≫
      coneTargetMap (coherentRealization.map p ≫ φ) i r ≫
        eqToHom (congrArg (coherentRelativeCone r) (Category.assoc (coherentRealization.map p) φ i)) := by
  let e := Category.assoc (coherentRealization.map p) φ i
  let t := eqToHom (congrArg (coherentRelativeCone r) e)
  let u := (coherentRelativeConeSourceChange p φ r).hom
  let v := (coherentRelativeConeSourceChange p (φ ≫ i) r).hom
  let x := coneTargetMap φ i (r ≫ p)
  let y := coneTargetMap (coherentRealization.map p ≫ φ) i r
  apply pushout.hom_ext
  · change coneFree (r ≫ p) φ ≫ (x ≫ v) = coneFree (r ≫ p) φ ≫ (u ≫ y ≫ t)
    have hx : coneFree (r ≫ p) φ ≫ x = coneFree (r ≫ p) (φ ≫ i) :=
      coneTargetMap_free φ i (r ≫ p)
    have hy : coneFree r (coherentRealization.map p ≫ φ) ≫ y =
        coneFree r ((coherentRealization.map p ≫ φ) ≫ i) :=
      coneTargetMap_free _ i r
    have hu : coneFree (r ≫ p) φ ≫ u = coneFree r (coherentRealization.map p ≫ φ) :=
      coherentRelativeConeSourceChange_inl p φ r
    have hv : coneFree (r ≫ p) (φ ≫ i) ≫ v = coneFree r (coherentRealization.map p ≫ φ ≫ i) :=
      coherentRelativeConeSourceChange_inl p (φ ≫ i) r
    rw [← Category.assoc (coneFree (r ≫ p) φ) x, hx, hv,
      ← Category.assoc (coneFree (r ≫ p) φ) u, hu,
      ← Category.assoc (coneFree r (coherentRealization.map p ≫ φ)), hy, coneFree_labelTransport r e]
  · change coherentRelativeConeBase (r ≫ p) φ ≫ (x ≫ v) =
      coherentRelativeConeBase (r ≫ p) φ ≫ (u ≫ y ≫ t)
    have hx : coherentRelativeConeBase (r ≫ p) φ ≫ x = i ≫ coherentRelativeConeBase (r ≫ p) (φ ≫ i) :=
      coneTargetMap_base φ i (r ≫ p)
    have hy : coherentRelativeConeBase r (coherentRealization.map p ≫ φ) ≫ y =
        i ≫ coherentRelativeConeBase r ((coherentRealization.map p ≫ φ) ≫ i) :=
      coneTargetMap_base _ i r
    have hu : coherentRelativeConeBase (r ≫ p) φ ≫ u =
        coherentRelativeConeBase r (coherentRealization.map p ≫ φ) :=
      coherentRelativeConeSourceChange_base p φ r
    have hv : coherentRelativeConeBase (r ≫ p) (φ ≫ i) ≫ v =
        coherentRelativeConeBase r (coherentRealization.map p ≫ φ ≫ i) :=
      coherentRelativeConeSourceChange_base p (φ ≫ i) r
    rw [← Category.assoc (coherentRelativeConeBase (r ≫ p) φ) x, hx, Category.assoc i, hv,
      ← Category.assoc (coherentRelativeConeBase (r ≫ p) φ) u, hu,
      ← Category.assoc (coherentRelativeConeBase r (coherentRealization.map p ≫ φ)), hy,
      Category.assoc i, coneBase_labelTransport r e]

end
end HigherToposTheory
