module

public import HigherToposTheory.Chapter3.MarkedLocalizedSliceOverlap
public import HigherToposTheory.Chapter3.MarkedSharpSlicePointGluing
public import HigherToposTheory.Chapter3.MarkedOriginalFibrantImage
import all HigherToposTheory.Chapter3.MarkedLocalizedSliceOverlap
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointGluing
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
import all HigherToposTheory.Chapter3.MarkedOriginalFibrantImage
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S} [Mono i]
  (s : IsPushout i j l r)
  [ModelCategory (MarkedSSetOver A)] [ModelCategory (MarkedSSetOver T)] [ModelCategory (MarkedSSetOver B)]

/-- Localized compatible isomorphisms in the original Cartesian slices
give a weak comparison map of the original objects on the pushout. -/
private theorem exists_cartesianEquivalence_of_compatibleLocalizedSliceIsos
    (hCA : cofibrations (MarkedSSetOver A) = cofibrationsOver A)
    (hCT : cofibrations (MarkedSSetOver T) = cofibrationsOver T)
    (hWA : weakEquivalences (MarkedSSetOver A) = cartesianEquivalences A)
    (hWT : weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T)
    (hWB : weakEquivalences (MarkedSSetOver B) = cartesianEquivalences B)
    (hAllA : ∀ Z : MarkedSSetOver A, IsCofibrant Z)
    (hAllT : ∀ Z : MarkedSSetOver T, IsCofibrant Z)
    (hAllB : ∀ Z : MarkedSSetOver B, IsCofibrant Z)
    (qi : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map i)))
    (qj : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map j)))
    (X Y : MarkedSSetOver S) (hY : markedAnodyne.rlp Y.hom)
    [IsFibrant (sharpMappingPullback X l)] [IsFibrant (sharpMappingPullback Y l)]
    [IsFibrant (sharpMappingPullback X r)] [IsFibrant (sharpMappingPullback Y r)]
    [IsFibrant (sharpMappingPullback Y (i ≫ l))]
    (eL : Q[MarkedSSetOver T].obj (sharpMappingPullback X l) ≅ Q[MarkedSSetOver T].obj (sharpMappingPullback Y l))
    (eR : Q[MarkedSSetOver B].obj (sharpMappingPullback X r) ≅ Q[MarkedSSetOver B].obj (sharpMappingPullback Y r))
    (h : localizedCanonicalSliceOverlap l i (i ≫ l) rfl qi eL =
      localizedCanonicalSliceOverlap r j (i ≫ l) s.w.symm qj eR) :
    ∃ f : X ⟶ Y, IsCartesianEquivalence f := by
  let XL := sharpMappingPullback X l
  let XR := sharpMappingPullback X r
  let YL := sharpMappingPullback Y l
  let YR := sharpMappingPullback Y r
  let XA := sharpMappingPullback X (i ≫ l)
  let YA := sharpMappingPullback Y (i ≫ l)
  let : IsCofibrant XL := hAllT XL
  let : IsCofibrant XR := hAllB XR
  obtain ⟨p, hp, hpQ⟩ := exists_weakEquivalence_representingLocalizedIso eL
  obtain ⟨q, hq, hqQ⟩ := exists_weakEquivalence_representingLocalizedIso eR
  let a := (sharpSlicePointMap XL YL).symm p
  let b := (sharpSlicePointMap XR YR).symm q
  have ha : sharpSlicePointMap XL YL a = p := Equiv.apply_symm_apply _ _
  have hb : sharpSlicePointMap XR YR b = q := Equiv.apply_symm_apply _ _
  have hap : IsCartesianEquivalence (sharpSlicePointMap XL YL a) := by
    rw [ha]
    change cartesianEquivalences T p
    exact hWT ▸ (weakEquivalence_iff p).1 hp
  have hbq : IsCartesianEquivalence (sharpSlicePointMap XR YR b) := by
    rw [hb]
    change cartesianEquivalences B q
    exact hWB ▸ (weakEquivalence_iff q).1 hq
  have hp' := localizedCanonicalSliceOverlap_pointMap l i (i ≫ l) rfl qi eL a
    ((congrArg Q[MarkedSSetOver T].map ha).trans hpQ)
  have hq' := localizedCanonicalSliceOverlap_pointMap r j (i ≫ l) s.w.symm qj eR b
    ((congrArg Q[MarkedSSetOver B].map hb).trans hqQ)
  let qA := sharpSlicePointMap XA YA (b ≫ sharpMapOverBaseRestrictionTo X Y r j s.w.symm)
  let : IsIso (Q[MarkedSSetOver A].map qA) := hq'.symm ▸ inferInstanceAs
    (IsIso (localizedCanonicalSliceOverlap r j (i ≫ l) s.w.symm qj eR).hom)
  have hqA : IsCartesianEquivalence qA := by
    change cartesianEquivalences A qA
    exact hWA ▸ (weakEquivalence_iff qA).1 ((weakEquivalence_iff_localization_isIso _).2 inferInstance)
  exact exists_cartesianEquivalence_of_compatibleAttachmentVertices X Y s hY hCT hCA hWT hWA hAllT hAllA
    a b hap hbq hqA (hp'.trans ((congrArg Iso.hom h).trans hq'.symm))

end
end HigherToposTheory
