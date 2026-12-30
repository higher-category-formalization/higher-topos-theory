module

import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Order.UpperLower.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Left fibrations given by inclusions of simplicial subsets

For any simplicial set X, its subcomplex A is a left fibration over X precisely
when membership in A is detected at the initial vertex. Over the standard
simplex these subcomplexes are exactly the faces spanned by final segments,
including the empty face. This is an application of HTT Definition 2.0.0.3.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (leftAnodyneExtensions_initialVertex)
open scoped Simplicial

universe u

namespace LeftFibrantSubcomplexes

/-- No fibrancy assumption on the base is needed. -/
theorem iff_initial_vertex {X : SSet.{u}} (A : X.Subcomplex) :
    IsLeftFibration A.ι ↔ ∀ {n : ℕ} (x : X _⦋n⦌),
      x ∈ A.obj (op ⦋n⦌) ↔ X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x ∈ A.obj (op ⦋0⦌) := by
  constructor
  · intro h n x
    refine ⟨fun hx ↦ A.map _ hx, fun hx ↦ ?_⟩
    let v := stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    let g : Δ[n] ⟶ X := yonedaEquiv.symm x
    have hv : Subcomplex.range (v ≫ g) ≤ A := by
      dsimp only [v, g]
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
        ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact hx
    have sq : CommSq (Subcomplex.lift _ hv) v A.ι g := ⟨rfl⟩
    have hl := leftAnodyneExtensions_initialVertex n A.ι
      ((isLeftFibration_iff_leftFibrations _).mp h)
    obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
    have hg : yonedaEquiv g ∈ A.obj (op ⦋n⦌) := by
      rw [← l.fac_right]
      exact (yonedaEquiv l.l).property
    simpa only [g, Equiv.apply_symm_apply] using hg
  · intro h m i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    -- Every left horn contains vertex zero, even in dimension one.
    let v : (Δ[m + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hv : v ∈ (horn (m + 1) i).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      refine ⟨Fin.last (m + 1), ne_of_gt hi, ?_⟩
      rintro ⟨k, hk⟩
      exact (ne_of_lt Fin.last_pos') (show (0 : Fin (m + 2)) = Fin.last (m + 1) from hk)
    have hb : Subcomplex.range b ≤ A := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, h, yonedaEquiv_naturality]
      have he := NatTrans.congr_app sq.w (op ⦋0⦌)
      have he' := ConcreteCategory.congr_hom he ⟨v, hv⟩
      change (a.app _ ⟨v, hv⟩).val = b.app _ v at he'
      change b.app _ v ∈ _
      rw [← he']
      exact (a.app _ ⟨v, hv⟩).property
    refine CommSq.HasLift.mk' ⟨Subcomplex.lift b hb, ?_, rfl⟩
    rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, sq.w]

variable {n : ℕ}

private theorem initialVertex_eq {d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op x =
      stdSimplex.obj₀Equiv.symm (x 0) := by
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- Upward closure of the vertices and fullness of the face are both necessary. -/
theorem iff_upper_face (A : (Δ[n] : SSet.{u}).Subcomplex) :
    IsLeftFibration A.ι ↔
      ∃ V : Finset (Fin (n + 1)), IsUpperSet (V : Set (Fin (n + 1))) ∧ A = stdSimplex.face V := by
  rw [iff_initial_vertex]
  simp only [initialVertex_eq]
  constructor
  · intro h
    classical
    let V := Finset.univ.filter (fun a : Fin (n + 1) ↦
      stdSimplex.obj₀Equiv.symm a ∈ A.obj (op ⦋0⦌))
    have hv (a : Fin (n + 1)) : a ∈ V ↔
        stdSimplex.obj₀Equiv.symm a ∈ A.obj (op ⦋0⦌) := by simp [V]
    have hu : IsUpperSet (V : Set (Fin (n + 1))) := by
      intro a b hab ha
      let e : (Δ[n] : SSet.{u}) _⦋1⦌ := stdSimplex.edge n a b hab
      have he : e ∈ A.obj (op ⦋1⦌) := (h e).mpr ((hv a).mp ha)
      have hend : (Δ[n] : SSet.{u}).δ 0 e = stdSimplex.obj₀Equiv.symm b := by
        apply stdSimplex.obj₀Equiv.injective
        rfl
      apply (hv b).mpr
      rw [← hend]
      exact A.map _ he
    refine ⟨V, hu, ?_⟩
    ext ⟨⟨d⟩⟩ x
    rw [h x, ← hv, stdSimplex.mem_face_iff]
    exact ⟨fun hx i ↦ hu (stdSimplex.monotone_apply x i.zero_le) hx, fun hx ↦ hx 0⟩
  · rintro ⟨V, hu, rfl⟩ d x
    rw [stdSimplex.mem_face_iff, stdSimplex.obj₀Equiv_symm_mem_face_iff]
    exact ⟨fun hx ↦ hx 0, fun hx i ↦ hu (stdSimplex.monotone_apply x i.zero_le) hx⟩

/-- Cut at r, with the last possible cut reserved for the empty subcomplex. -/
def finalFace (r : Fin (n + 2)) : (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.univ.filter (fun i : Fin (n + 1) ↦ r ≤ i.castSucc))

theorem finalFace_left (r : Fin (n + 2)) : IsLeftFibration (finalFace.{u} r).ι := by
  refine (iff_upper_face _).mpr ⟨_, ?_, rfl⟩
  intro i j hij hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact le_trans hi (Fin.castSucc_le_castSucc_iff.mpr hij)

theorem finalFace_last (n : ℕ) : finalFace.{u} (Fin.last (n + 1)) = ⊥ := by
  have hempty : Finset.univ.filter (fun i : Fin (n + 1) ↦ Fin.last (n + 1) ≤ i.castSucc) = ∅ := by
    ext i
    simp
  rw [finalFace, hempty, stdSimplex.face_empty]

/-- Inclusion of the faces reverses the order on cuts. -/
theorem finalFace_le_iff (r s : Fin (n + 2)) : finalFace.{u} r ≤ finalFace s ↔ s ≤ r := by
  rw [finalFace, finalFace, stdSimplex.face_le_face_iff]
  change (∀ ⦃i : Fin (n + 1)⦄, i ∈ _ → i ∈ _) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ?_, fun h _ hi ↦ h.trans hi⟩
  induction r using Fin.lastCases with
  | last => exact Fin.le_last _
  | cast i => exact h (i := i) le_rfl

/-- There are exactly n + 2 possibilities, with a unique cut even for the empty face. -/
theorem iff_unique_cut (A : (Δ[n] : SSet.{u}).Subcomplex) :
    IsLeftFibration A.ι ↔ ∃! r : Fin (n + 2), A = finalFace r := by
  constructor
  · intro h
    obtain ⟨V, hu, rfl⟩ := (iff_upper_face _).mp h
    have hex : ∃ r : Fin (n + 2), stdSimplex.face.{u} V = finalFace r := by
      rcases hu.eq_empty_or_Ici with hempty | ⟨a, ha⟩
      · refine ⟨Fin.last (n + 1), ?_⟩
        rw [Finset.coe_eq_empty.mp hempty, stdSimplex.face_empty, finalFace_last]
      · refine ⟨a.castSucc, ?_⟩
        unfold finalFace
        congr 1
        ext i
        have hi : i ∈ V ↔ a ≤ i := Set.ext_iff.mp ha i
        simp [hi]
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, hr, fun s hs ↦ le_antisymm ?_ ?_⟩
    · exact (finalFace_le_iff.{u} r s).mp (hr.symm.trans hs).le
    · exact (finalFace_le_iff.{u} s r).mp (hs.symm.trans hr).le
  · rintro ⟨r, rfl, _⟩
    exact finalFace_left r

/-- Count actual subcomplexes, including the empty one, in every dimension. -/
theorem count (n : ℕ) :
    Nat.card {A : (Δ[n] : SSet.{u}).Subcomplex // IsLeftFibration A.ι} = n + 2 := by
  let f : Fin (n + 2) → {A : (Δ[n] : SSet.{u}).Subcomplex // IsLeftFibration A.ι} :=
    fun r ↦ ⟨finalFace r, finalFace_left r⟩
  have hf : Function.Bijective f := by
    constructor
    · intro r s h
      have he : finalFace.{u} r = finalFace s := congrArg Subtype.val h
      exact ((iff_unique_cut _).mp (finalFace_left.{u} r)).unique rfl he
    · rintro ⟨A, hA⟩
      obtain ⟨r, hr, _⟩ := (iff_unique_cut A).mp hA
      exact ⟨r, Subtype.ext hr.symm⟩
  exact (Nat.card_eq_of_bijective f hf).symm.trans (Nat.card_fin _)

/-- All vertices of a positive-dimensional simplex are in its boundary.
The missing identity simplex rules out a left fibration. -/
theorem boundary_not_left (n : ℕ) : ¬ IsLeftFibration (boundary.{u} (n + 1)).ι := by
  intro h
  apply stdSimplex.notMem_boundary.{u} (n + 1)
  apply ((iff_initial_vertex _).mp h _).mpr
  rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
  exact Set.mem_univ _

end LeftFibrantSubcomplexes
