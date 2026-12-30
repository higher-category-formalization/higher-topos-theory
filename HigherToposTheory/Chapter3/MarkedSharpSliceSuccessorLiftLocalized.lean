module

public import HigherToposTheory.Chapter3.MarkedSharpSlicePointGluing
public import HigherToposTheory.Chapter3.MarkedSharpSlicePostcompLifting
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointGluing
import all HigherToposTheory.Chapter3.MarkedSharpSlicePostcompLifting
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
import all HigherToposTheory.Chapter3.SharpPointHomotopyEdge
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentVertexGluing

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
  [ModelCategory (MarkedSSetOver A)] [ModelCategory (MarkedSSetOver B)]
  {X Y : MarkedSSetOver B} {Z : MarkedSSetOver A} [IsFibrant Y] [IsFibrant Z]

/-- Localized compatibility at a monomorphic successor can be made
strict by lifting the actual overlap path. The new map remains a
Cartesian equivalence and uses the same marked slice objects. -/
private theorem exists_successor_compatibleCartesianMap_preservingLocalized
    (hCA : cofibrations (MarkedSSetOver A) = cofibrationsOver A)
    (hCB : cofibrations (MarkedSSetOver B) = cofibrationsOver B)
    (hWA : weakEquivalences (MarkedSSetOver A) = cartesianEquivalences A)
    (hWB : weakEquivalences (MarkedSSetOver B) = cartesianEquivalences B)
    (hAllA : ∀ U : MarkedSSetOver A, IsCofibrant U)
    (hAllB : ∀ U : MarkedSSetOver B, IsCofibrant U)
    (hY : markedAnodyne.rlp Y.hom)
    (t : sharpMappingPullback Y i ⟶ Z) (ht : trivialFibrations (MarkedSSetOver A) t)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) (g : sharpMappingPullback X i ⟶ Z)
    (h : Q[MarkedSSetOver A].map (sharpPullbackMap f i ≫ t) = Q[MarkedSSetOver A].map g) :
    ∃ f' : X ⟶ Y, IsCartesianEquivalence f' ∧ sharpPullbackMap f' i ≫ t = g ∧
      Q[MarkedSSetOver B].map f' = Q[MarkedSSetOver B].map f := by
  let W := sharpMappingPullback X i
  let φ := sharpMapOverBaseRestriction X Y i
  let ψ := sharpMapOverPostcomp W t
  let u := φ ≫ ψ
  have hfib : Fibration φ := fibration_sharpMapOverRestriction_of_markedPullback X Y hY
    (sharpMappingPullback_isPullback X i) (sharpMappingPullback_isPullback Y i)
  let : Fibration φ := hfib
  let : Fibration ψ := fibration_sharpMapOverPostcomp_of_trivialFibration W t hCA ht
  let : Fibration u := inferInstanceAs (Fibration (φ ≫ ψ))
  let a := (sharpSlicePointMap X Y).symm f
  let b := (sharpSlicePointMap W Z).symm g
  have ha : sharpSlicePointMap X Y a = f := Equiv.apply_symm_apply _ _
  have hb : sharpSlicePointMap W Z b = g := Equiv.apply_symm_apply _ _
  have hu (v : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u})) :
      sharpSlicePointMap W Z (v ≫ u) = sharpPullbackMap (sharpSlicePointMap X Y v) i ≫ t := by
    change sharpSlicePointMap W Z (v ≫ φ ≫ ψ) = _
    rw [← Category.assoc, sharpSlicePointMap_postcomp, sharpSlicePointMap_restriction]
  have hq : Q[MarkedSSetOver A].map (sharpSlicePointMap W Z (a ≫ u)) =
      Q[MarkedSSetOver A].map (sharpSlicePointMap W Z b) := by
    rw [hu, ha, hb, h]
  have hh := (sharpSlicePointMap_localized_iff_homotopy W Z hCA hWA hAllA (a ≫ u) b).1 hq
  obtain ⟨e, he₀, he₁⟩ := (sharpPointHomotopy_iff_edge (a ≫ u) b).1 hh
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  have lift : HasLiftingProperty k u := endpoint_isAnodyne (1 : Fin 2) u (mem_fibrations u)
  let sq : CommSq a k u e := ⟨he₀.symm⟩
  obtain ⟨d⟩ := (lift.sq_hasLift sq).exists_lift
  let a' := stdSimplex.δ (0 : Fin 2) ≫ d.l
  have h' : a' ≫ u = b :=
    (Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) d.fac_right).trans he₁)
  refine ⟨sharpSlicePointMap X Y a', ?_, ?_, ?_⟩
  · exact isCartesianEquivalence_sharpSlicePointMap_of_edge X Y hCB hWB hAllB d.l d.fac_left rfl (ha.symm ▸ hf)
  · exact (hu a').symm.trans ((congrArg (sharpSlicePointMap W Z) h').trans hb)
  · rw [← ha]
    exact ((sharpSlicePointMap_localized_iff_homotopy X Y hCB hWB hAllB a a').2
      ((sharpPointHomotopy_iff_edge a a').2 ⟨d.l, d.fac_left, rfl⟩)).symm

end
end HigherToposTheory
