module

public import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import HigherToposTheory.Chapter3.MarkedLimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.MarkedSSet
open HigherToposTheory.ParametrizedFatOvercategory
open LeanFormalizations.Quasicategories (lastOuterHornFinalEdge lastOuterHornFinalEdge_comp_inclusion)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A parametrized last outer horn with pointwise Cartesian final edge fills
relative to any monomorphism in its parameter. The base and the entire
prescribed partial simplex are retained. -/
public theorem fillRelativeCartesianOuterHorn {K L X S : SSet.{u}} (i : K ⟶ L) [Mono i]
    {p : X ⟶ S} (hp : IsCartesianFibration p) (n : ℕ)
    (d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ (ihom L).obj X)
    (a : (Δ[0 + n + 2] : SSet.{u}) ⟶ (ihom K).obj X)
    (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ (ihom L).obj S)
    (h₁ : d ≫ (pre i).app X = (horn _ _).ι ≫ a)
    (h₂ : d ≫ (ihom L).map p = (horn _ _).ι ≫ b)
    (h₃ : a ≫ (ihom K).map p = b ≫ (pre i).app S)
    (he : ∀ x : L _⦋0⦌, IsCartesianEdge p
      (lastOuterHornFinalEdge n ≫ d ≫ evalAtVertex x X)) :
    ∃ l : (Δ[0 + n + 2] : SSet.{u}) ⟶ (ihom L).obj X,
      (horn _ _).ι ≫ l = d ∧ l ≫ (pre i).app X = a ∧ l ≫ (ihom L).map p = b := by
  let P := naturalHom p hp
  let R := relativeRestriction i P
  let M := relativeRestrictionTarget i P
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let A := (flatHomEquiv _ (flatExp K (natural p hp))).symm a
  let B := (flatHomEquiv _ (flatExp L (sharp.obj S))).symm b
  have hAB : A ≫ flatExpMap K P = B ≫ flatExpPre i (sharp.obj S) := MarkedSSet.hom_ext h₃
  let c := pullback.lift A B hAB
  let π₁ := pullback.fst (flatExpMap K P) (flatExpPre i (sharp.obj S))
  let π₂ := pullback.snd (flatExpMap K P) (flatExpPre i (sharp.obj S))
  have hR₁ : R ≫ π₁ = flatExpPre i (natural p hp) := pullback.lift_fst _ _ _
  have hR₂ : R ≫ π₂ = flatExpMap L P := pullback.lift_snd _ _ _
  have hc₁ : c ≫ π₁ = A := pullback.lift_fst _ _ _
  have hc₂ : c ≫ π₂ = B := pullback.lift_snd _ _ _
  have hw : d ≫ R.hom = j ≫ c.hom := by
    have hw' : (flatHomEquiv _ (flatExp L (natural p hp))).symm d ≫ R = flat.map j ≫ c := by
      apply pullback.hom_ext
      · change _ ≫ R ≫ π₁ = _ ≫ c ≫ π₁
        rw [hR₁, hc₁]
        exact MarkedSSet.hom_ext h₁
      · change _ ≫ R ≫ π₂ = _ ≫ c ≫ π₂
        rw [hR₂, hc₂]
        exact MarkedSSet.hom_ext h₂
    exact congrArg MarkedSSet.Hom.hom hw'
  have hd : lastOuterHornFinalEdge n ≫ d ∈ (flatExp L (natural p hp)).marked := by
    apply (mem_flatExp_marked_iff _ _ _).2
    exact he
  have hE : lastOuterHornFinalEdge n ≫ j = finalEdge (0 + n + 1) :=
    lastOuterHornFinalEdge_comp_inclusion n
  have hc : finalEdge (0 + n + 1) ≫ c.hom ∈ M.marked := by
    rw [← hE, Category.assoc, ← hw, ← Category.assoc]
    exact R.map_mem hd
  obtain ⟨l, hl, hlc, _⟩ := (hasLiftingProperty_lastHornInclusion_iff R (0 + n + 1)).1
    ((rlp_relativeRestriction i P (rlp_markedAnodyne_naturalHom hp)) _
      (markedAnodyne_lastHornInclusion (0 + n + 1))) d c.hom hw (fun e he' ↦ by
        rw [show e = lastOuterHornFinalEdge n from (cancel_mono j).1 (he'.trans hE.symm)]
        exact hd) hc
  refine ⟨l, hl, ?_, ?_⟩
  · have h := congrArg (· ≫ π₁.hom) hlc
    rw [Category.assoc, ← comp_hom, ← comp_hom, hR₁, hc₁] at h
    exact h
  · have h := congrArg (· ≫ π₂.hom) hlc
    rw [Category.assoc, ← comp_hom, ← comp_hom, hR₂, hc₂] at h
    exact h

end

end HigherToposTheory.AdjointFunctorCategories
