module

public import HigherToposTheory.Chapter6.ProductInfinityTopos
public import HigherToposTheory.Chapter6.ProductConnectivity
public import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Homotopy dimension of a product of ∞-topoi

[HTT 7.2.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736): the product of a small
family of ∞-topoi has homotopy dimension at most `n` if and only if every factor does. The degree
`n = -1` is included, and so is the empty family, whose product is the point.

An object of the product is `n`-connective if and only if its components are, and a family of
sections of the components is a section. For the converse, an object `x` of `Xᵢ` is tested on the
object of the product with component `x` at `i` and final components elsewhere.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Identities are `n`-connective for every `n`, including `n = ∞`. -/
theorem ConnectivityAmbient.isNConnective_id {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (x : C _⦋0⦌) (n : WithBot (WithTop ℕ)) : IsNConnective n (Edge.id x) := by
  let := hC.quasicategory
  cases n with
  | bot => exact isNConnective_bot _
  | coe n =>
    refine (isNConnective_coe_iff _ _).2 ⟨isEffectiveEpimorphism_id x, fun k _ ↦ ?_⟩
    let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let v := overcategoryVertex (Edge.id x)
    -- Constant spheres at the final object `v` of the slice form a limit cone with apex `v`.
    have h : IsConstantConeMorphism v
        (SSet.const v : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[k + 1] : SSet.{u}) ⟶ _)
        (SSet.const v) := ⟨SSet.comp_const _ _, SSet.comp_const _ _⟩
    refine (hC.hasTrivialHomotopyGroup_iff h
      (isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_)).2 ?_
    · have hz : (SSet.const v : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[k + 1] : SSet.{u}) ⟶
          _).app (op ⦋0⦌) z = v := by
        simp [SimplexCategory.const_eq_id]
      exact Eq.mpr (congrArg (IsFinal _) hz) (isFinal_overcategoryVertex_id x)
    let p := simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    have he : (SSet.yonedaEquiv.symm (h.apexEdge.map p).edge : (Δ[1] : SSet.{u}) ⟶ C) =
        SSet.yonedaEquiv.symm (Edge.id (p.app (op ⦋0⦌) v)).edge := by
      calc _ = SSet.yonedaEquiv.symm h.apexEdge.edge ≫ p := (SSet.yonedaEquiv_symm_comp _ _).symm
        _ = SSet.const (p.app (op ⦋0⦌) v) := by
          rw [h.yonedaEquiv_symm_apexEdge_edge, SSet.comp_const, SSet.const_comp]
        _ = _ := by
          rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
            SSet.comp_const]
    refine (isEffectiveEpimorphism_iff_of_areHomotopic ?_).2
      (isEffectiveEpimorphism_id (p.app (op ⦋0⦌) v))
    rw [he]
    exact AreHomotopic.refl _

section Products

variable {ι : Type u} {X : ι → SSet.{u}}

/-- **Homotopy dimension of a product.** Suppose that the product `∏ Xᵢ` and its factors have the
exactness properties of ∞-topoi. Then the product has homotopy dimension at most `n` if and only if
every factor does. The case `n = -1` is included. -/
theorem hasHomotopyDimensionLE_pi_iff_of_connectivityAmbient (hP : ConnectivityAmbient (∏ᶜ X))
    (hX : ∀ i, ConnectivityAmbient (X i)) (t : (∏ᶜ X) _⦋0⦌) (n : WithBot ℕ) :
    HasHomotopyDimensionLE (∏ᶜ X) t n ↔
      ∀ i, HasHomotopyDimensionLE (X i) ((Pi.π X i).app (op ⦋0⦌) t) n := by
  classical
  have hQ (i : ι) := (hX i).quasicategory
  constructor
  · intro h i x f hf
    -- The object with component `x` at `i` and with the components of `t` elsewhere.
    have key (j : ι) : ∃ (y : X j _⦋0⦌) (g : Edge y ((Pi.π X j).app (op ⦋0⦌) t)),
        IsNConnective (n.map fun k : ℕ ↦ (k : WithTop ℕ)) g ∧
          (i = j → Nonempty (Edge ((Pi.π X j).app (op ⦋0⦌) t) y) →
            Nonempty (Edge ((Pi.π X i).app (op ⦋0⦌) t) x)) := by
      by_cases hj : i = j
      · subst hj
        exact ⟨x, f, hf, fun _ ↦ id⟩
      · exact ⟨_, Edge.id _, (hX j).isNConnective_id _ _, fun h ↦ (hj h).elim⟩
    choose y g hg hy using key
    obtain ⟨z, hz⟩ := exists_pi_simplex y
    obtain rfl : (fun j ↦ (Pi.π X j).app (op ⦋0⦌) z) = y := funext hz
    obtain ⟨e, he⟩ := exists_pi_edge g
    obtain ⟨s⟩ := h z e ((isNConnective_pi_iff hP hX e _).2 fun j ↦
      (isNConnective_iff_of_edge_eq (he j) _).2 (hg j))
    exact hy i rfl ⟨s.map (Pi.π X i)⟩
  · intro h x f hf
    have hs (i : ι) := h i _ (f.map (Pi.π X i)) ((isNConnective_pi_iff hP hX f _).1 hf i)
    exact ⟨(exists_pi_edge fun i ↦ (hs i).some).choose⟩

end Products

variable {ι : Type (u + 1)} [Small.{u} ι] {X : ι → SSet.{u + 1}}

/-- **HTT 7.2.1.5.** Let `Xᵢ` be a small family of ∞-topoi. The product `∏ Xᵢ` has
homotopy dimension at most `n` if and only if every `Xᵢ` does, for every `n ≥ -1`. The object `t`
at which the dimension is tested is final in the source; the statement holds for every `t`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_pi_iff
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (t : (∏ᶜ X) _⦋0⦌) (n : WithBot ℕ) :
    HasHomotopyDimensionLE (∏ᶜ X) t n ↔
      ∀ i, HasHomotopyDimensionLE (X i) ((Pi.π X i).app (op ⦋0⦌) t) n :=
  hasHomotopyDimensionLE_pi_iff_of_connectivityAmbient (isInfinityTopos_pi hX).connectivityAmbient
    (fun i ↦ (hX i).connectivityAmbient) t n

end

end HigherToposTheory
