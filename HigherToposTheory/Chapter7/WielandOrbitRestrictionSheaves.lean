module

public import HigherToposTheory.Chapter7.WielandNativeRightKanSheafDescent
import all HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators

/-! # Restriction of Wieland finite-action sheaves to the original orbit site

For the finite-action presentation of [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, printed p. 736), each original covering map has a matching finite-action
covering map. The native adjunction and its unit on finite-action sheaves transfer
descent on that finite cover to descent for the original covering map.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

/-- Literal restriction along the original quotient-action inclusion takes
finite-action space sheaves to sheaves on the original orbit site. -/
theorem orbitRestrictionPreservesSheaves (p : ℕ) [Fact p.Prime]
    (G : (presheaves (nerve (FiniteSite p))) _⦋0⦌)
    (hG : GrothendieckSiteSheaves.IsSheaf (finiteInfinityTopology p) G) :
    GrothendieckSiteSheaves.IsSheaf (wielandInfinityTopology p)
      ((orbitRestriction p).app (op ⦋0⦌) G) := by
  let F := (orbitRestriction p).app (op ⦋0⦌) G
  let R := orbitRightExtension p
  have hAdj : IsQuasicategoryLeftAdjoint (orbitRestriction p) R :=
    orbitRightExtension_adjunction p
  let G₀ : (finiteInfinitySheaves p) _⦋0⦌ :=
    ⟨G, (GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).2 hG⟩
  let η := (orbitRightExtensionUnit p).component G₀.val
  let : IsIso (homMk η) := isIso_orbitRightExtensionUnit p G₀
  have hRF : GrothendieckSiteSheaves.IsSheaf (finiteInfinityTopology p) (R.app (op ⦋0⦌) F) :=
    (isLocal_iff_of_iso (asIso (homMk η))).1 hG
  apply (GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition _ _).2
  intro w hw
  obtain ⟨v, hv, h⟩ := exists_finiteCover_matching_orbitCover p w hw
  exact (h F).2 ((nativePrecomposition_rightExtension_iff p hAdj F v).1
    ((GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition _ _).1 hRF v hv))

end HigherToposTheory.WielandProfiniteSite.SieveComponents
