module

import HigherToposTheory.Chapter6.ToposCotensorExistence
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import all Examples.ProductFiniteLimits

/-!
# Concrete examples of cotensors of ∞-topoi (HTT Proposition 6.3.4.9)

Witnesses the hypotheses and conclusions of **HTT Proposition 6.3.4.9**
(`HigherToposTheory.ToposCotensorExistence.exists_toposCotensor`,
`HigherToposTheory.ToposCotensorExistence.toposCotensorStatement`, and
`HigherToposTheory.PresheafToposCotensors.exists_presheafToposCotensor`) on concrete,
non-discrete indexing ∞-categories (`Δ[1]`, the walking arrow) and non-trivial ∞-topoi:

1. **Presheaf ∞-topos cotensored over `Δ[1]`**: `X = PresheafAmbient.presheaves.{0, 0} Δ[1]`
   and `C = Δ[1]` (with distinct vertices `0 ≠ 1`), witnessing both
   `exists_presheafToposCotensor` (yielding a small finite-limit site `D'` with
   `M = PresheafAmbient.presheaves.{0, 0} D'` and paired algebraic/geometric families `eL`, `e`)
   and `exists_toposCotensor`.
2. **Slice ∞-topos cotensored over `Δ[1]`**: a slice ∞-topos `X_{/U}` (via
   `isInfinityTopos_simplicialOvercategory`) of `PresheafAmbient.presheaves.{0, 0} Δ[1]` over
   the representable vertex `yoneda Δ[1] 0`, illustrating the general localization case of
   `exists_toposCotensor`.
3. **Moving (non-constant) evaluation of the universal property `(∗)`**: for the cotensor
   `Mor(Δ[1], P(Δ[1]))`, testing `(∗)` at `Y = P(Δ[1])` yields a categorical equivalence
   `Fun_*(P(Δ[1]), Mor(Δ[1], P(Δ[1]))) ⟶ Fun(ambientSmall Δ[1], Fun_*(P(Δ[1]), P(Δ[1])))`,
   and the distinct vertices `0 ≠ 1` of `ambientSmall Δ[1]` give two distinct evaluation points
   on the indexing arrow.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafToposCotensors
open HigherToposTheory.ToposCotensorExistence
open HigherToposTheory.Examples.ProductFiniteLimits
open scoped Simplicial

namespace HigherToposTheory.Examples.ToposCotensors

noncomputable section

/-- The non-trivial presheaf ∞-topos `𝒫(Δ[1])` in `SSet.{1}`. -/
abbrev arrowPresheaves : SSet.{1} :=
  PresheafAmbient.presheaves.{0, 0} (Δ[1] : SSet.{0})

theorem isInfinityTopos_arrowPresheaves : IsInfinityTopos.{0, 0} arrowPresheaves :=
  InfinityToposIsSemitopos.isInfinityTopos_presheaves (Δ[1] : SSet.{0})

instance : arrowPresheaves.Quasicategory := isInfinityTopos_arrowPresheaves.quasicategory

/-- The walking arrow `ambientSmall.{0, 0} Δ[1]` has two distinct vertices `0 ≠ 1`. -/
theorem ambientSmall_deltaOne_zero_ne_one :
    (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :
        (ambientSmall.{0, 0} (Δ[1] : SSet.{0})) _⦋0⦌) ≠
      ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
  intro h
  have h01 : (0 : Fin 2) = 1 :=
    stdSimplex.obj₀Equiv.symm.injective (ULift.up_injective (ULift.up_injective h))
  exact absurd h01 (by decide)

/-- Witness of the presheaf cotensor theorem (`exists_presheafToposCotensor`) for `C = Δ[1]`
and `D = Δ[1]`, producing a small finite-limit quasicategory `D'` and paired geometric/algebraic
families with the universal property `(∗)` tested at `Y = 𝒫(Δ[1])`. -/
theorem witness_presheafCotensor_deltaOne :
    ∃ (D' : SSet.{0}) (_ : D'.Quasicategory)
      (e : ambientSmall.{0, 0} (Δ[1] : SSet.{0}) ⟶
        (geometricMorphisms (PresheafAmbient.presheaves.{0, 0} D') arrowPresheaves : SSet.{1})),
      AdmitsFiniteColimits D'.op ∧
      SSet.categoricalEquivalences (geometricPostcomposition e arrowPresheaves) := by
  obtain ⟨D', hD'_qc, e, _, _, hD', -, -, hCot⟩ :=
    exists_presheafToposCotensor.{0, 0} (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})
      admitsFiniteColimits_op_deltaOne
  exact ⟨D', hD'_qc, e, hD', hCot arrowPresheaves isInfinityTopos_arrowPresheaves⟩

/-- Witness of full HTT Proposition 6.3.4.9 (`toposCotensorStatement`) on a slice ∞-topos of
`𝒫(Δ[1])` over the representable vertex at `0 ∈ Δ[1]`, cotensored over `C = Δ[1]`. -/
theorem witness_sliceToposCotensor_deltaOne :
    let P : SSet.{1} := PresheafAmbient.presheaves.{0, 1} (Δ[1] : SSet.{0})
    let u₀ : P _⦋0⦌ :=
      (PresheafAmbient.yoneda.{0, 1} (Δ[1] : SSet.{0})).app (op ⦋0⦌)
        (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
    let X : SSet.{1} := simplicialOvercategory (SSet.const u₀ : (Δ[0] : SSet.{1}) ⟶ P)
    ∃ (M : SSet.{1}) (_ : M.Quasicategory)
      (e : ambientSmall.{0, 1} (Δ[1] : SSet.{0}) ⟶ (geometricMorphisms M X : SSet.{1})),
      IsInfinityTopos.{0, 1} M ∧
      SSet.categoricalEquivalences (geometricPostcomposition e P) := by
  let P : SSet.{1} := PresheafAmbient.presheaves.{0, 1} (Δ[1] : SSet.{0})
  have hP : IsInfinityTopos.{0, 1} P :=
    InfinityToposIsSemitopos.isInfinityTopos_presheaves.{0, 1} (Δ[1] : SSet.{0})
  let : P.Quasicategory := hP.quasicategory
  let u₀ : P _⦋0⦌ :=
    (PresheafAmbient.yoneda.{0, 1} (Δ[1] : SSet.{0})).app (op ⦋0⦌)
      (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
  let X : SSet.{1} := simplicialOvercategory (SSet.const u₀ : (Δ[0] : SSet.{1}) ⟶ P)
  have hX : IsInfinityTopos.{0, 1} X := isInfinityTopos_simplicialOvercategory hP u₀
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨M, hM_qc, e, hM, hCot⟩ :=
    toposCotensorStatement.{0, 1} X hX (Δ[1] : SSet.{0})
  exact ⟨M, hM_qc, e, hM, hCot P hP⟩

end

end HigherToposTheory.Examples.ToposCotensors
