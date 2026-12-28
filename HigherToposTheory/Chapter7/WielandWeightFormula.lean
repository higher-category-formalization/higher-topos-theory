module

public import HigherToposTheory.Chapter7.WielandWeightMixed
import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.WielandWeightBits
import all HigherToposTheory.Chapter7.WielandWeightCount
import all HigherToposTheory.Chapter7.WielandWeightCuts
import all HigherToposTheory.Chapter7.WielandWeightParity
import all HigherToposTheory.Chapter7.WielandWeightSlots

/-!
# Mixed coefficients of the two alternating strings

The overlap sets contributing to the cup product split into two
independent families of paired tuples. In each family the nonfixed
tuples cancel modulo two.
-/

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod

/-- The two cochain degrees can be different. -/
public theorem formula : Weight := by
  intro p i s t h hs ht
  let e := (cuts p i s t h hs ht).trans (slots i (s-i) (t-i))
  rw [collapse, count, Finset.card_eq_of_equiv e, Finset.card_product, Nat.cast_mul,
    parity _ _ _ (by decide), parity _ _ _ (by decide),
    Nat.sub_add_cancel (show i ≤ s by omega), Nat.sub_add_cancel (show i ≤ t by omega)]

/-- Recover the actual weight in the off-diagonal part of a shuffle row. -/
public theorem mixed_coefficient {p q n : ℕ} (z : MixIndex p q n) :
    let s := z.val.1.val
    let t := z.val.2.val
    let i := s + t - p
    (∑ x : ZMod 2, ∑ y : ZMod 2,
      cupKFun (N := p) (k := i) (Nat.add_sub_of_le z.property.2.2.1).symm
        (alt p s x) (alt p t y) (𝟙 ⦋p⦌)) = mixIndexWeight z :=
  mixed formula z

end HigherToposTheory.WielandTower.ShuffleWeight
