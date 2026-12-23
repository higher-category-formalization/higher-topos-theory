module

public import HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
public import HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.MarkedSliceSharpAttachment

section

open CategoryTheory HomotopicalAlgebra Limits SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- Lift an actual overlap edge along the fibrational restriction and
glue its chosen endpoints in the original pullback. -/
private theorem exists_pullbackVertex_of_overlapEdge
    {P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (s : IsPullback a b f g) [Fibration f]
    (x : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ Z)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = x ≫ f)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = y ≫ g) :
    ∃ (w : (Δ[0] : SSet.{u}) ⟶ P) (d : (Δ[1] : SSet.{u}) ⟶ X),
      w ≫ b = y ∧ stdSimplex.δ (1 : Fin 2) ≫ d = x ∧
        stdSimplex.δ (0 : Fin 2) ≫ d = w ≫ a ∧ d ≫ f = e := by
  let q := stdSimplex.δ.{u} (1 : Fin 2)
  have h : HasLiftingProperty q f := endpoint_isAnodyne (1 : Fin 2) f (mem_fibrations f)
  have sq : CommSq x q f e := ⟨h₀.symm⟩
  obtain ⟨d⟩ := (h.sq_hasLift sq).exists_lift
  let x' := stdSimplex.δ (0 : Fin 2) ≫ d.l
  have h' : x' ≫ f = y ≫ g := (Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·)
    d.fac_right).trans h₁)
  exact ⟨s.lift x' y h', d.l, s.lift_snd .., d.fac_left, (s.lift_fst ..).symm, d.fac_right⟩

namespace MarkedSSet

/-- The glued vertex is a map in the original marked slice. The
chosen overlap edge is lifted across the original monomorphic leg. -/
private theorem exists_sharpSliceAttachmentVertex
    {A B T S : SSet.{u}} (X Y : MarkedSSetOver S) (hY : markedAnodyne.rlp Y.hom)
    {i : A ⟶ T} [Mono i] {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S} (s : IsPushout i j l r)
    (x : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X l) (sharpMappingPullback Y l) : SSet.{u}))
    (y : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X r) (sharpMappingPullback Y r) : SSet.{u}))
    (e : (Δ[1] : SSet.{u}) ⟶
      (sharpMapOver (sharpMappingPullback X (i ≫ l)) (sharpMappingPullback Y (i ≫ l)) : SSet.{u}))
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = x ≫ sharpMapOverBaseRestrictionTo X Y l i rfl)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = y ≫ sharpMapOverBaseRestrictionTo X Y r j s.w.symm) :
    ∃ (w : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u}))
      (d : (Δ[1] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X l) (sharpMappingPullback Y l) : SSet.{u})),
      w ≫ sharpMapOverBaseRestriction X Y r = y ∧
      stdSimplex.δ (1 : Fin 2) ≫ d = x ∧
      stdSimplex.δ (0 : Fin 2) ≫ d = w ≫ sharpMapOverBaseRestriction X Y l ∧
      d ≫ sharpMapOverBaseRestrictionTo X Y l i rfl = e := by
  let X' := sharpMappingPullback X l
  let Y' := sharpMappingPullback Y l
  have hY' : markedAnodyne.rlp Y'.hom :=
    markedAnodyne.rlp.of_isPullback (sharpMappingPullback_isPullback Y l) hY
  let : Fibration (sharpMapOverBaseRestrictionTo X Y l i rfl) :=
    fibration_sharpMapOverRestriction_of_markedPullback X' Y' hY'
      (sharpMappingPullbackTo_isPullback X l i rfl) (sharpMappingPullbackTo_isPullback Y l i rfl)
  exact exists_pullbackVertex_of_overlapEdge (isPullback_sharpMapOverBaseRestriction X Y s) x y e h₀ h₁

end MarkedSSet
end
end HigherToposTheory
