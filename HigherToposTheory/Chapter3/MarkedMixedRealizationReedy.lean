module

public import HigherToposTheory.Chapter1.GeometricKanLifting
public import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.CompleteSegalSpaces SSet

variable {X Y P Q : SimplicialObject SSet.{u}} {i : X ⟶ Y} {p : P ⟶ Q}

/-- The exact relative degreewise latching inclusion is Kan anodyne
when all the original components are Kan anodyne. -/
theorem anodyneExtensions_relativeLatchingStage
    (hi : ∀ n : ℕ, SSet.anodyneExtensions (i.app (op ⦋n⦌)))
    (n k : ℕ) (hk : k ≤ n) :
    SSet.anodyneExtensions (relativeLatchingStage i n k).ι := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hzero (d : ℕ) : SSet.anodyneExtensions (relativeLatchingStage i d 0).ι := by
    rw [relativeLatchingStage_zero, anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences]
    obtain ⟨hm, hw⟩ := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 (hi d)
    let : Mono (i.app (op ⦋d⦌)) := hm
    let t := SSet.Subcomplex.toRange (i.app (op ⦋d⦌))
    have ht : W t := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map t).2 inferInstance
    exact ⟨inferInstance, W.of_precomp t _ ht hw⟩
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hzero _
  | succ n ih =>
    induction k with
    | zero => exact hzero _
    | succ k step =>
      let j : Fin (n + 1) := ⟨k, hk⟩
      have h := SSet.anodyneExtensions.of_isPushout
        (relativeLatchingStage.isPushout i j) (ih k (by omega))
      obtain ⟨_, hw⟩ := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 h
      have hs := ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (step (by omega))).2
      apply (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
      refine ⟨inferInstance, W.of_precomp _ _ hw ?_⟩
      rw [relativeLatchingStage.step_ι]
      exact hs

/-- The actual Reedy lifting construction applies to every rowwise
Kan anodyne map and every map with Kan relative matching maps. -/
theorem hasLiftingProperty_of_anodyneExtensions_relativeMatching
    (hi : ∀ n : ℕ, SSet.anodyneExtensions (i.app (op ⦋n⦌)))
    (hp : ∀ n : ℕ, SSet.anodyneExtensions.rlp (relativeMatchingMap p n)) : HasLiftingProperty i p := by
  apply hasLiftingProperty_of_relativeLatching_relativeMatching
  · exact fun n ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 (hi n)).1
  · exact fun n ↦ hp n _ (anodyneExtensions_relativeLatchingStage hi n n le_rfl)

end HigherToposTheory
