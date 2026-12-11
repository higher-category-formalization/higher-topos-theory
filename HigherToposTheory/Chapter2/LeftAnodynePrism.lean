module

public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!

# Left anodyne maps and initial-endpoint prisms

HTT Proposition 2.1.2.6 compares lifting against left horns, standard
initial-endpoint prisms, and the pushout-product of any monomorphism with the
initial endpoint of the interval.

-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The subcomplex of the interval supported at the initial vertex. -/
@[expose] def initialEndpoint : (Δ[1] : SSet.{u}).Subcomplex :=
  stdSimplex.face {0}

/-- The domain of the initial-endpoint prism inclusion. -/
@[expose] def initialPrism (m : ℕ) :
    (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (boundary m).unionProd initialEndpoint

private theorem mem_initialEndpoint {d : ℕ} (x : (Δ[1] : SSet.{u}) _⦋d⦌) :
    x ∈ initialEndpoint.obj (op ⦋d⦌) ↔ ∀ j, x j = 0 := by
  simp [initialEndpoint, stdSimplex.mem_face_iff]

/-- The chain through the lower vertices up to `k` and the upper vertices
from `k` onward. The two vertices over `k` are consecutive. -/
@[expose] def prismWalk {m : ℕ} (k : Fin (m + 1)) :
    Fin (m + 2) →o Fin (m + 1) × Fin 2 where
  toFun a :=
    if h : a.val ≤ k.val then
      (⟨a.val, by omega⟩, 0)
    else (⟨a.val - 1, by omega⟩, 1)
  monotone' a b hab := by
    simp only [Fin.le_def] at hab
    dsimp only
    split_ifs with ha hb hb
    all_goals
      constructor
      · apply Fin.le_def.mpr
        dsimp only
        omega
      · first
        | exact (show (0 : Fin 2) ≤ 0 by decide)
        | exact (show (0 : Fin 2) ≤ 1 by decide)
        | exact (show (1 : Fin 2) ≤ 1 by decide)
        | omega

private theorem prismWalk_apply {m : ℕ} (k : Fin (m + 1)) (a : Fin (m + 2)) :
    prismWalk k a = if h : a.val ≤ k.val then (⟨a.val, by omega⟩, 0)
      else (⟨a.val - 1, by omega⟩, 1) := rfl

private theorem prismWalk_index {m : ℕ} (k : Fin (m + 1)) (a : Fin (m + 2)) :
    (prismWalk k a).1.val + (prismWalk k a).2.val = a.val := by
  by_cases h : a.val ≤ k.val
  · simp [prismWalk_apply, h]
  · simp [prismWalk_apply, h]
    omega

private theorem prismWalk_injective {m : ℕ} (k : Fin (m + 1)) :
    Function.Injective (prismWalk k) := by
  intro a b h
  apply Fin.ext
  rw [← prismWalk_index k a, h, prismWalk_index]

private theorem mem_range_prismWalk {m : ℕ} (k : Fin (m + 1))
    (a : Fin (m + 1)) (t : Fin 2) :
    (a, t) ∈ Set.range (prismWalk k) ↔
      (t = 0 → a ≤ k) ∧ (t = 1 → k ≤ a) := by
  constructor
  · rintro ⟨b, e⟩
    rw [prismWalk_apply] at e
    split_ifs at e with h
    · have hf : b.val = a.val := congrArg (fun q => q.1.val) e
      have ht : (0 : Fin 2) = t := congrArg Prod.snd e
      exact ⟨fun _ => Fin.le_def.mpr (by omega), fun h' => ((by decide : (0 : Fin 2) ≠ 1) (ht.trans h')).elim⟩
    · have hf : b.val - 1 = a.val := congrArg (fun q => q.1.val) e
      have ht : (1 : Fin 2) = t := congrArg Prod.snd e
      exact ⟨fun h' => ((by decide : (1 : Fin 2) ≠ 0) (ht.trans h')).elim, fun _ => Fin.le_def.mpr (by omega)⟩
  · rintro ⟨h₀, h₁⟩
    by_cases ht : t = 0
    · subst t
      exact ⟨a.castSucc, by simp [prismWalk_apply, Fin.le_def.mp (h₀ rfl)]⟩
    · have ht' : t = 1 := Fin.ext (by
        have hne : t.val ≠ 0 := fun e => ht (Fin.ext e)
        have := t.isLt
        change t.val = 1
        omega)
      subst t
      have h : ¬a.val + 1 ≤ k.val := by
        have := Fin.le_def.mp (h₁ rfl)
        omega
      exact ⟨a.succ, by simp [prismWalk_apply, h]⟩

/-- The actual `(m+1)`-simplex of the prism at step `k`. -/
@[expose] def prismSimplex {m : ℕ} (k : Fin (m + 1)) :
    (Δ[m + 1] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1] :=
  yonedaEquiv.symm (prodStdSimplex.objEquiv.symm (prismWalk k))

/-- On vertices the simplex at `k` acts by its ordinal chain. -/
theorem prismSimplex_app {m d : ℕ} (k : Fin (m + 1))
    (x : (Δ[m + 1] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    prodStdSimplex.objEquiv ((prismSimplex k).app _ x) j = prismWalk k (x j) := rfl

private instance {m : ℕ} (k : Fin (m + 1)) : Mono (prismSimplex.{u} k) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨d⟩⟩
  apply (mono_iff_injective _).2
  intro x y h
  apply stdSimplex.ext
  intro j
  apply prismWalk_injective k
  rw [← prismSimplex_app k x j, ← prismSimplex_app k y j, h]

set_option backward.isDefEq.respectTransparency false in
private theorem mem_range_prismSimplex {m d : ℕ} (k : Fin (m + 1))
    (x : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) :
    x ∈ (Subcomplex.range (prismSimplex k)).obj (op ⦋d⦌) ↔
      ∀ j, prodStdSimplex.objEquiv x j ∈ Set.range (prismWalk k) := by
  rw [Subcomplex.range_eq_ofSimplex,
    ← Subcomplex.ofSimplex_le_iff]
  rw [prismSimplex, Equiv.apply_symm_apply, prodStdSimplex.ofSimplex_le_ofSimplex_iff,
    prodStdSimplex.objEquiv_apply_symm_apply, Set.range_subset_iff]

/-- Stage `k` consists of the initial prism together with the chains whose
vertical steps occur at positions at least `k`. -/
@[expose] def prismStage (m k : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  initialPrism m ⊔ ⨆ (j : {j : Fin (m + 1) // k ≤ j.val}),
    Subcomplex.range (prismSimplex j.val)

private theorem range_le_prismStage {m k : ℕ} (j : Fin (m + 1)) (h : k ≤ j.val) :
    Subcomplex.range (prismSimplex.{u} j) ≤ prismStage m k :=
  le_sup_of_le_right (le_iSup (fun l : {l : Fin (m + 1) // k ≤ l.val} =>
    Subcomplex.range (prismSimplex l.val)) ⟨j, h⟩)

private theorem prismStage_step {m : ℕ} (k : Fin (m + 1)) :
    prismStage.{u} m (k.val + 1) ⊔ Subcomplex.range (prismSimplex k) =
      prismStage m k.val := by
  apply le_antisymm
  · apply sup_le
    · apply sup_le (le_sup_left)
      apply iSup_le
      intro j
      exact range_le_prismStage j.val (by have := j.property; omega)
    · exact range_le_prismStage k le_rfl
  · apply sup_le (le_sup_of_le_left le_sup_left)
    apply iSup_le
    intro j
    by_cases h : j.val = k
    · simpa only [h] using
        (le_sup_right : Subcomplex.range (prismSimplex.{u} k) ≤ _)
    · have hj := j.property
      have hne : j.val.val ≠ k.val := fun e => h (Fin.ext e)
      exact le_sup_of_le_left (range_le_prismStage j.val (by omega))

private theorem prismStage_start (m : ℕ) :
    prismStage.{u} m (m + 1) = initialPrism m := by
  have : IsEmpty {j : Fin (m + 1) // m + 1 ≤ j.val} :=
    ⟨fun j => (Nat.not_le_of_lt j.val.isLt) j.property⟩
  simp [prismStage]

private theorem prismStage_end (m : ℕ) : prismStage.{u} m 0 = ⊤ := by
  apply top_unique
  rintro ⟨⟨d⟩⟩ x -
  let lower : Fin (d + 1) → ℕ := fun j => if x.2 j = 0 then (x.1 j).val else 0
  let k := Finset.univ.sup lower
  have hle (j : Fin (d + 1)) : lower j ≤ k := Finset.le_sup (Finset.mem_univ j)
  have hbound : k ≤ m := Finset.sup_le (fun j _ => by
    dsimp [lower]
    have := (x.1 j).isLt
    split_ifs <;> omega)
  let j : Fin (m + 1) := ⟨k, by omega⟩
  apply range_le_prismStage j (Nat.zero_le _) _
  refine (mem_range_prismSimplex j x).2 (fun b => ?_)
  rw [← Prod.eta (prodStdSimplex.objEquiv x b), mem_range_prismWalk]
  change (x.2 b = 0 → x.1 b ≤ j) ∧ (x.2 b = 1 → j ≤ x.1 b)
  constructor
  · intro hb
    change (x.1 b).val ≤ k
    simpa [lower, hb] using hle b
  · intro hb
    change k ≤ (x.1 b).val
    apply Finset.sup_le
    intro a _
    dsimp [lower]
    split_ifs with ha
    · apply Fin.le_def.mp
      exact stdSimplex.monotone_apply x.1 (le_of_not_ge (fun h => by
        have ht : x.2 b ≤ x.2 a := stdSimplex.monotone_apply x.2 h
        rw [hb, ha] at ht
        exact (by decide : ¬(1 : Fin 2) ≤ 0) ht))
    · exact Nat.zero_le _

private theorem prismWalk_fst_of_le {m : ℕ} (k : Fin (m + 1)) (a : Fin (m + 2))
    (h : a.val ≤ k.val) : (prismWalk k a).1.val = a.val := by
  simp [prismWalk_apply, h]

private theorem prismWalk_fst_of_lt {m : ℕ} (k : Fin (m + 1)) (a : Fin (m + 2))
    (h : k.val < a.val) : (prismWalk k a).1.val = a.val - 1 := by
  simp [prismWalk_apply, Nat.not_le_of_lt h]

private theorem prismWalk_snd_of_le {m : ℕ} (k : Fin (m + 1)) (a : Fin (m + 2))
    (h : a.val ≤ k.val) : (prismWalk k a).2 = 0 := by
  simp [prismWalk_apply, h]

private theorem prismWalk_snd_of_lt {m : ℕ} (k : Fin (m + 1)) (a : Fin (m + 2))
    (h : k.val < a.val) : (prismWalk k a).2 = 1 := by
  simp [prismWalk_apply, Nat.not_le_of_lt h]

private theorem prismWalk_unique_fst {m : ℕ} (k : Fin (m + 1))
    {a b : Fin (m + 2)} (ha : a ≠ k.castSucc) (ha' : a ≠ k.succ)
    (h : (prismWalk k b).1 = (prismWalk k a).1) : b = a := by
  have ha₁ : a.val ≠ k.val := fun e => ha (Fin.ext e)
  have ha₂ : a.val ≠ k.val + 1 := fun e => ha' (Fin.ext e)
  have hval := congrArg Fin.val h
  apply Fin.ext
  rcases le_or_gt a.val k.val with h₁ | h₁ <;>
    rcases le_or_gt b.val k.val with h₂ | h₂
  · rw [prismWalk_fst_of_le k b h₂, prismWalk_fst_of_le k a h₁] at hval
    exact hval
  · rw [prismWalk_fst_of_lt k b h₂, prismWalk_fst_of_le k a h₁] at hval
    omega
  · rw [prismWalk_fst_of_le k b h₂, prismWalk_fst_of_lt k a h₁] at hval
    omega
  · rw [prismWalk_fst_of_lt k b h₂, prismWalk_fst_of_lt k a h₁] at hval
    omega

private theorem prismWalk_at_upper {m : ℕ} (k : Fin (m + 1)) :
    prismWalk k k.succ = (k, 1) := by
  simp [prismWalk_apply]

/-- The intersection of the simplex at `k` with the preceding stage is
the horn omitting the lower vertex over `k`. -/
theorem prismStage_preimage {m : ℕ} (k : Fin (m + 1)) :
    (prismStage m (k.val + 1)).preimage (prismSimplex.{u} k) =
      horn (m + 1) k.castSucc := by
  ext ⟨⟨d⟩⟩ x
  let y : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋d⦌ := (prismSimplex k).app (op ⦋d⦌) x
  change y ∈ (prismStage m (k.val + 1)).obj _ ↔ x ∈ (horn _ _).obj _
  rw [mem_horn_iff_notMem_range]
  have missUpper {j : Fin (d + 1)} (e : x j = k.succ) :
      prodStdSimplex.objEquiv y j = (k, 1) := by
    rw [show prodStdSimplex.objEquiv y j = prismWalk k (x j) from
      prismSimplex_app k x j, e, prismWalk_at_upper]
  constructor
  · intro hy
    change y ∈ (initialPrism m).obj _ ∨
      y ∈ (⨆ (j : {j : Fin (m + 1) // k.val + 1 ≤ j.val}),
        Subcomplex.range (prismSimplex j.val) : (Δ[m] ⊗ Δ[1]).Subcomplex).obj _ at hy
    rcases hy with hy | hy
    · have hparts : y.2 ∈ initialEndpoint.obj _ ∨ y.1 ∈ (boundary m).obj _ :=
        (Subcomplex.mem_unionProd_iff (boundary m) initialEndpoint y).1 hy
      rcases hparts with hy | hy
      · refine ⟨k.succ, fun e => by have h : k.val + 1 = k.val := congrArg Fin.val e; omega, ?_⟩
        rintro ⟨j, hj⟩
        have ht := congrArg Prod.snd (missUpper hj)
        change y.2 j = 1 at ht
        exact (by decide : (0 : Fin 2) ≠ 1) (((mem_initialEndpoint y.2).1 hy j).symm.trans ht)
      · obtain ⟨a, ha⟩ := (mem_boundary_iff_notMem_range y.1).1 hy
        by_cases h : a.val < k.val
        · refine ⟨a.castSucc, fun e => (Nat.ne_of_lt h) (congrArg (Fin.val : Fin (m + 2) → ℕ) e), ?_⟩
          rintro ⟨j, hj⟩
          apply ha
          refine ⟨j, Fin.ext ?_⟩
          rw [← prodStdSimplex.objEquiv_apply_fst y j, show prodStdSimplex.objEquiv y j =
            prismWalk k (x j) from prismSimplex_app k x j, hj]
          exact prismWalk_fst_of_le k _ h.le
        · refine ⟨a.succ, fun e => ?_, ?_⟩
          · have he : a.val + 1 = k.val := congrArg Fin.val e
            omega
          · rintro ⟨j, hj⟩
            apply ha
            refine ⟨j, Fin.ext ?_⟩
            rw [← prodStdSimplex.objEquiv_apply_fst y j, show prodStdSimplex.objEquiv y j =
              prismWalk k (x j) from prismSimplex_app k x j, hj,
              prismWalk_fst_of_lt k _ (show k.val < a.val + 1 by omega)]
            exact Nat.add_sub_cancel _ _
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨a, ha⟩ := hy
      refine ⟨k.succ, fun e => by have h : k.val + 1 = k.val := congrArg Fin.val e; omega, ?_⟩
      rintro ⟨j, hj⟩
      have hmem := (mem_range_prismSimplex a.val y).1 ha j
      rw [missUpper hj, mem_range_prismWalk] at hmem
      have hle := hmem.2 rfl
      exact (Nat.not_le_of_lt a.property) (Fin.le_def.mp hle)
  · rintro ⟨a, ha, hmiss⟩
    have appAt (j : Fin (d + 1)) :
        prodStdSimplex.objEquiv y j = prismWalk k (x j) := prismSimplex_app k x j
    by_cases ha' : a = k.succ
    · subst a
      by_cases h : k.val < m
      · let l : Fin (m + 1) := ⟨k.val + 1, by omega⟩
        apply range_le_prismStage l (show k.val + 1 ≤ l.val from le_rfl) _
        apply (mem_range_prismSimplex l y).2
        intro j
        rw [appAt, ← Prod.eta (prismWalk k (x j)), mem_range_prismWalk]
        rcases le_or_gt (x j).val k.val with hj | hj
        · rw [prismWalk_snd_of_le k _ hj]
          refine ⟨fun _ => Fin.le_def.mpr ?_, fun e => ((by decide : (0 : Fin 2) ≠ 1) e).elim⟩
          rw [prismWalk_fst_of_le k _ hj]
          exact Nat.le_trans hj (Nat.le_succ _)
        · rw [prismWalk_snd_of_lt k _ hj]
          refine ⟨fun e => ((by decide : (1 : Fin 2) ≠ 0) e).elim, fun _ => Fin.le_def.mpr ?_⟩
          rw [prismWalk_fst_of_lt k _ hj]
          have hne : (x j).val ≠ k.val + 1 := fun e => hmiss ⟨j, Fin.ext e⟩
          change k.val + 1 ≤ (x j).val - 1
          omega
      · apply (le_sup_left : initialPrism m ≤ prismStage m (k.val + 1)) _
        apply (Subcomplex.mem_unionProd_iff _ _ y).2
        left
        apply (mem_initialEndpoint y.2).2
        intro j
        rw [← prodStdSimplex.objEquiv_apply_snd y j, appAt]
        apply prismWalk_snd_of_le
        have hne : (x j).val ≠ k.val + 1 := fun e => hmiss ⟨j, Fin.ext e⟩
        have hb := (x j).isLt
        omega
    · apply (le_sup_left : initialPrism m ≤ prismStage m (k.val + 1)) _
      apply (Subcomplex.mem_unionProd_iff _ _ y).2
      right
      apply (mem_boundary_iff_notMem_range y.1).2
      refine ⟨(prismWalk k a).1, ?_⟩
      rintro ⟨j, hj⟩
      rw [← prodStdSimplex.objEquiv_apply_fst y j, appAt] at hj
      exact hmiss ⟨j, prismWalk_unique_fst k ha ha' hj⟩

/-- The preceding stage includes into the stage after attaching the simplex at `k`. -/
theorem prismStage_step_le {m : ℕ} (k : Fin (m + 1)) :
    prismStage.{u} m (k.val + 1) ≤ prismStage m k.val :=
  le_sup_left.trans_eq (prismStage_step k)

/-- The simplex at `k` factors through the stage in which it is attached. -/
theorem prismSimplex_range_le_stage {m : ℕ} (k : Fin (m + 1)) :
    Subcomplex.range (prismSimplex.{u} k) ≤ prismStage m k.val :=
  le_sup_right.trans_eq (prismStage_step k)

/-- Restrict the simplex at `k` to its attaching horn in the preceding stage. -/
noncomputable def prismAttachingMap {m : ℕ} (k : Fin (m + 1)) :
    (horn (m + 1) k.castSucc : SSet.{u}) ⟶ prismStage m (k.val + 1) :=
  Subcomplex.lift ((horn (m + 1) k.castSucc).ι ≫ prismSimplex k) (by
    rw [Subcomplex.range_comp, show Subcomplex.range (horn (m + 1) k.castSucc).ι =
      horn (m + 1) k.castSucc from Subfunctor.range_ι _, Subcomplex.image_le_iff,
      prismStage_preimage])

/-- Each stage is obtained by pushing out the actual left horn in the simplex
with vertical step at `k`. -/
theorem prismStage_isPushout {m : ℕ} (k : Fin (m + 1)) :
    IsPushout (horn (m + 1) k.castSucc).ι (prismAttachingMap.{u} k)
      ((prismStage m k.val).lift (prismSimplex k) (prismSimplex_range_le_stage k))
      (Subcomplex.homOfLE (prismStage_step_le k)) := by
  let A := prismStage.{u} m (k.val + 1)
  let f := prismSimplex.{u} k
  let h := (horn (m + 1) k.castSucc).ι
  have inf_eq : Subcomplex.range f ⊓ A = Subcomplex.range (h ≫ f) := by
    rw [Subcomplex.range_comp, show Subcomplex.range h = horn (m + 1) k.castSucc
      from Subfunctor.range_ι _, ← prismStage_preimage k]
    ext d y
    change (∃ x, f.app d x = y) ∧ y ∈ A.obj d ↔
      ∃ x, x ∈ (A.preimage f).obj d ∧ f.app d x = y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
  let sq : Subcomplex.BicartSq (Subcomplex.range (h ≫ f)) (Subcomplex.range f)
      A (prismStage m k.val) := ⟨by rw [sup_comm]; exact prismStage_step k, inf_eq⟩
  refine sq.isPushout.of_iso' (asIso (Subcomplex.toRange (h ≫ f)))
    (asIso (Subcomplex.toRange f)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals
    first
    | apply (cancel_mono (Subcomplex.range f).ι).1
    | apply (cancel_mono A.ι).1
    | apply (cancel_mono (prismStage m k.val).ι).1
    rfl

private theorem prism_lifts_of_isLeftFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : IsLeftFibration p) (m : ℕ) : HasLiftingProperty (initialPrism m).ι p := by
  have step (k : Fin (m + 1)) :
      HasLiftingProperty (Subcomplex.homOfLE (prismStage_step_le.{u} k)) p := by
    have := hp m k.castSucc (by
      change k.val < m + 1
      exact k.isLt)
    exact (prismStage_isPushout k).flip.hasLiftingProperty p
  have extend (k : ℕ) (hk : k ≤ m + 1) :
      HasLiftingProperty
        (Subcomplex.homOfLE (show initialPrism m ≤ prismStage m (m + 1 - k) from
          le_sup_left)) p := by
    induction k with
    | zero =>
      have base (A : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex)
          (e : A = initialPrism m) (h : initialPrism m ≤ A) :
          HasLiftingProperty (Subcomplex.homOfLE h) p := by
        subst A
        rw [Subcomplex.homOfLE_refl]
        infer_instance
      exact base _ (prismStage_start m) _
    | succ k ih =>
      let j : Fin (m + 1) := ⟨m + 1 - (k + 1), by omega⟩
      have ej : j.val + 1 = m + 1 - k := by dsimp [j]; omega
      have h₁ (h : initialPrism m ≤ prismStage.{u} m (j.val + 1)) :
          HasLiftingProperty (Subcomplex.homOfLE h) p := by
        revert h
        rw [ej]
        intro _
        exact ih (by omega)
      have := h₁ le_sup_left
      have := step j
      exact (show HasLiftingProperty
        (Subcomplex.homOfLE (show initialPrism m ≤ prismStage m (j.val + 1) from le_sup_left) ≫
          Subcomplex.homOfLE (prismStage_step_le j)) p from inferInstance)
  have h := extend (m + 1) le_rfl
  have he : prismStage.{u} m (m + 1 - (m + 1)) = ⊤ := by
    rw [Nat.sub_self, prismStage_end]
  have : IsIso (prismStage.{u} m (m + 1 - (m + 1))).ι := by
    rw [he]
    infer_instance
  exact (show HasLiftingProperty
    (Subcomplex.homOfLE (show initialPrism m ≤ prismStage m (m + 1 - (m + 1)) from
      le_sup_left) ≫ (prismStage m (m + 1 - (m + 1))).ι) p from inferInstance)

private theorem initialPushoutProduct_lifts_of_prism_lifting
    {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : ∀ m : ℕ, HasLiftingProperty (initialPrism m).ι p)
    {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    HasLiftingProperty (f □ initialEndpoint.ι).hom p := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom initialEndpoint.ι p
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.π := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    let sq := Subcomplex.unionProd.pushoutObjObj (boundary.{u} m) initialEndpoint
    have h := hp m
    change HasLiftingProperty sq.ι p at h
    have h' := (HasLiftingProperty.iff_of_arrow_iso_left
      (show Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι from
        Arrow.isoMk (Iso.refl _) (β_ _ _)) p).1 h
    exact (internalHomAdjunction₂.hasLiftingProperty_iff sq.flipTensor q).1 h'
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f initialEndpoint.ι
  change HasLiftingProperty sq.ι p
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _)) p).2
  exact (internalHomAdjunction₂.hasLiftingProperty_iff sq.flipTensor q).2
    (hq f inferInstance)

private def hornFoldAtZero {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2)) :
    Fin (n + 2) :=
  if a = i.succ then i.castSucc else a

private theorem hornFoldAtZero_le {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2)) :
    hornFoldAtZero i a ≤ a := by
  unfold hornFoldAtZero
  split_ifs with h
  · subst a
    exact i.castSucc_le_succ
  · rfl

private theorem hornFoldAtZero_monotone {n : ℕ} (i : Fin (n + 1)) :
    Monotone (hornFoldAtZero i) := by
  intro a b hab
  by_cases hb : b = i.succ
  · subst b
    by_cases ha : a = i.succ
    · subst a
      rfl
    · have hlt := lt_of_le_of_ne hab ha
      simpa [hornFoldAtZero, ha] using
        (show a ≤ i.castSucc from Fin.le_def.mpr (by
          change a.val ≤ i.val
          have h : a.val < i.val + 1 := hlt
          omega))
  · simpa [hornFoldAtZero, hb] using (hornFoldAtZero_le i a).trans hab

private def hornFold {n : ℕ} (i : Fin (n + 1)) :
    Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun a := if a.2 = 0 then hornFoldAtZero i a.1 else a.1
  monotone' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact hornFoldAtZero_monotone i hab.1
    · exact (hornFoldAtZero_le i a.1).trans hab.1
    · exact (ha (le_antisymm (hb ▸ hab.2) (Fin.zero_le _))).elim
    · exact hab.1

private theorem hornFold_apply {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2) × Fin 2) :
    hornFold i a = if a.2 = 0 then hornFoldAtZero i a.1 else a.1 := rfl

private def hornPrismRetraction {n : ℕ} (i : Fin (n + 1)) :
    (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app d := ↾fun x =>
    stdSimplex.objMk ((hornFold i).comp (prodStdSimplex.objEquiv (n := d.unop.len) x))
  naturality := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    ext x j
    rfl

private theorem hornPrismRetraction_app {n d : ℕ} (i : Fin (n + 1))
    (x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    ((hornPrismRetraction i).app _ x) j = hornFold i (x.1 j, x.2 j) := rfl

private def hornPrismSection (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] ⊗ Δ[1] :=
  yonedaEquiv.symm
    (prodStdSimplex.objEquiv.symm (OrderHom.prod .id (OrderHom.const _ 1)))

private theorem hornPrismSection_app {n d : ℕ} (x : (Δ[n + 1] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    prodStdSimplex.objEquiv ((hornPrismSection n).app _ x) j = (x j, 1) := rfl

private theorem hornPrismRetraction_mem {n d : ℕ} (i : Fin (n + 1))
    (x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋d⦌)
    (hx : x ∈ ((horn (n + 1) i.castSucc).unionProd initialEndpoint).obj (op ⦋d⦌)) :
    (hornPrismRetraction i).app _ x ∈ (horn (n + 1) i.castSucc).obj (op ⦋d⦌) := by
  have hne : i.succ ≠ i.castSucc := fun e => by
    have h : i.val + 1 = i.val := congrArg Fin.val e
    omega
  rw [mem_horn_iff_notMem_range]
  rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with h₀ | hh
  · refine ⟨i.succ, hne, ?_⟩
    rintro ⟨a, ha⟩
    rw [hornPrismRetraction_app, hornFold_apply, (mem_initialEndpoint x.2).1 h₀ a, ite_eq_left rfl,
      hornFoldAtZero] at ha
    split_ifs at ha
    · exact hne ha.symm
    · contradiction
  · obtain ⟨b, hb, hmiss⟩ := (mem_horn_iff_notMem_range x.1 _).1 hh
    refine ⟨b, hb, ?_⟩
    rintro ⟨a, ha⟩
    rw [hornPrismRetraction_app, hornFold_apply, hornFoldAtZero] at ha
    split_ifs at ha
    · exact hb ha.symm
    all_goals exact hmiss ⟨a, ha⟩

/-- Every left horn inclusion is a retract of its pushout-product with the
initial endpoint. The section is at the terminal endpoint. -/
noncomputable def leftHornPrismRetract {n : ℕ} (i : Fin (n + 1)) :
    RetractArrow (horn (n + 1) i.castSucc).ι
      ((horn (n + 1) i.castSucc).unionProd initialEndpoint.{u}).ι := by
  let H := horn.{u} (n + 1) i.castSucc
  let P := H.unionProd initialEndpoint
  let s := hornPrismSection.{u} n
  let r := hornPrismRetraction.{u} i
  have hs : Subcomplex.range (H.ι ≫ s) ≤ P := by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    apply (Subcomplex.mem_unionProd_iff H initialEndpoint _).2
    right
    have h : (((H.ι ≫ s).app (op ⦋d⦌) x).1) = x.val := by
      apply stdSimplex.ext
      intro j
      exact congrArg Prod.fst (hornPrismSection_app x.val j)
    rw [h]
    exact x.property
  have hr : Subcomplex.range (P.ι ≫ r) ≤ H := by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    exact hornPrismRetraction_mem i x.val x.property
  have hsr : s ≫ r = 𝟙 _ := by
    ext ⟨⟨d⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change (r.app _ (s.app (op ⦋d⦌) x)) j = x j
    rw [hornPrismRetraction_app, show ((s.app (op ⦋d⦌) x).1 j, (s.app (op ⦋d⦌) x).2 j) =
      (x j, 1) from hornPrismSection_app x j, hornFold_apply]
    exact ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)
  refine ⟨Arrow.homMk (P.lift (H.ι ≫ s) hs) s rfl,
    Arrow.homMk (H.lift (P.ι ≫ r) hr) r rfl, ?_⟩
  apply Arrow.hom_ext
  · apply (cancel_mono H.ι).1
    change (P.lift (H.ι ≫ s) hs ≫ H.lift (P.ι ≫ r) hr) ≫ H.ι = 𝟙 _ ≫ H.ι
    simp [Category.assoc, hsr]
  · exact hsr

/-- The initial-endpoint pushout-products with all monomorphisms detect left
fibrations (HTT Proposition 2.1.2.6). -/
theorem isLeftFibration_iff_initialEndpoint_pushoutProduct {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsLeftFibration p ↔
      ∀ {A B : SSet.{u}} (f : A ⟶ B) [Mono f],
        HasLiftingProperty (f □ initialEndpoint.ι).hom p := by
  constructor
  · intro hp A B f hf
    exact initialPushoutProduct_lifts_of_prism_lifting (prism_lifts_of_isLeftFibration hp) f
  · intro hp n i hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
    let H := horn.{u} (n + 1) j.castSucc
    have := (HasLiftingProperty.iff_of_arrow_iso_left
      (Subcomplex.unionProd.ιIso H initialEndpoint) p).2 (hp H.ι)
    exact (leftHornPrismRetract j).leftLiftingProperty p

/-- The inclusions of the standard initial-endpoint prisms detect left
fibrations (HTT Proposition 2.1.2.6). -/
theorem isLeftFibration_iff_initialPrism {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsLeftFibration p ↔ ∀ m : ℕ, HasLiftingProperty (initialPrism m).ι p :=
  ⟨prism_lifts_of_isLeftFibration, fun h =>
    (isLeftFibration_iff_initialEndpoint_pushoutProduct p).2
      (fun f => initialPushoutProduct_lifts_of_prism_lifting h f)⟩

end HigherToposTheory
