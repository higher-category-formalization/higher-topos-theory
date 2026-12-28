module

public import HigherToposTheory.Chapter7.WielandPairProfile

/-!
# A matching with one extra vertex

For the face test in HTT Warning 7.2.2.31, join both endpoints of each
matched edge to the last vertex. Each edge then gives a triangle, and
the last row records the support of the matching.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- Realize a profile as the last deleted row, with each other row either
zero or supported on the partner and the last vertex. -/
theorem matching_matrix {n : ℕ} (v : Fin (n+2) → ZMod 2) (p : Fin (n+2) → Fin (n+2))
    (hp : Function.Involutive p) (hs : ∀ i, p i ≠ i ↔ v i ≠ 0) :
    ∃ G : Fin (n+3) → Fin (n+3) → ZMod 2, (∀ i j, G i j = G j i) ∧
      (∀ i, G i i = 0) ∧ deletedRow G (Fin.last (n+2)) = v ∧
      ∀ i : Fin (n+2), G i.castSucc = if v i = 0 then 0 else pairProfile (p i).val (n+2) := by
  let hub : Fin (n+3) → ZMod 2 := Fin.lastCases (motive := fun _ => ZMod 2) 0 v
  let G : Fin (n+3) → Fin (n+3) → ZMod 2 :=
    Fin.lastCases (motive := fun _ => Fin (n+3) → ZMod 2) hub
      (fun i => if v i = 0 then 0 else pairProfile (p i).val (n+2))
  have row (i : Fin (n+2)) :
      G i.castSucc = if v i = 0 then 0 else pairProfile (p i).val (n+2) := by
    simp only [G, Fin.lastCases_castSucc]
  have spoke (i : Fin (n+2)) : G i.castSucc (Fin.last (n+2)) = G (Fin.last (n+2)) i.castSucc := by
    rw [row]
    have bit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    by_cases h : v i = 0
    · simp [h, G, hub]
    · simp [pairProfile, G, hub, bit _ h]
  have edge (i j : Fin (n+2)) :
      G i.castSucc j.castSucc = if j = p i ∧ j ≠ i then 1 else 0 := by
    rw [row]
    by_cases h : j = p i
    · subst j
      by_cases hi : v i = 0
      · have he : p i = i := not_not.mp fun hn => (hs i).mp hn hi
        simp [hi, he]
      · simp [hi, pairProfile, (hs i).mpr hi]
    · by_cases hi : v i = 0
      · simp [hi, h]
      · simp [hi, pairProfile, Fin.val_inj, h, j.isLt.ne]
  refine ⟨G, ?_, ?_, ?_, row⟩
  · intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j => exact (spoke j).symm
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact spoke i
      | cast j =>
        have iffPartner : j = p i ↔ i = p j :=
          ⟨fun h => by rw [h, hp i], fun h => by rw [h, hp j]⟩
        simp only [edge, iffPartner, ne_comm (a := j) (b := i)]
  · intro i
    cases i using Fin.lastCases with
    | last => simp [G, hub]
    | cast i => simp [edge]
  · funext j
    simp [deletedRow, G, hub]

end HigherToposTheory.WielandTower
