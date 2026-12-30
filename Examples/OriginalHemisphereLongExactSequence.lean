module

import all HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Moving nonconstant witness for the long exact sequence (HTT Remark 6.5.1.5)

This file constructs the universal 2-sheeted covering fiber sequence
`E(ℤ/2) --p--> B(ℤ/2) --q--> Δ[0]` of Kan complexes and proves unconditionally:

1. **Moving / nonconstant covering data**:
   - `E(ℤ/2)` and `B(ℤ/2)` are Kan complexes, `p` is a Kan fibration (hence a
     left fibration), and `q` is a Kan fibration.
   - `p` maps the non-degenerate edge `0 ⟶ 1` of `E(ℤ/2)` to the nontrivial loop
     `1 ≠ 0` of `B(ℤ/2)`.
   - The strict fiber `F_p` has two distinct connected components `c₀ ≠ c₁`
     (distinguished by a well-defined `ZMod 2`-valued parity invariant on `π₀(F_p)`),
     which have the same image in `π₀(F_{p ≫ q})`.
2. **Full strict Kan long exact sequence (`strictKan_longExactSequence`)**:
   - Exactness at `p^* π_{i+1}(q)`, `π_n(p ≫ q)`, and `π_i(p)` for all degrees,
     together with degree-0 loop-action orbit exactness.
3. **Nontrivial pointed-set tail and boundary map**:
   - There exists a nontrivial loop `ℓ ≠ 1` in `Aut(pt) = π₁(B(ℤ/2))` acting
     nontrivially on `π₀(F_p)` via `degreeOneFiberComponentAction` (`ℓ • c₀ = c₁`).
   - The degree-1 boundary map `δ₁ = strictFiberBoundaryComponents p q 0 a₀` is
     nonconstant (`∃ γ₀ γ₁, δ₁ γ₀ ≠ δ₁ γ₁`).
4. **Pointwise presheaf & `spaces.{0}` exactness witness (Milestones 2 & 3)**:
   - `mapπ₀ p` is surjective, so `PointSurjective (spacesEdge p)` holds in `spaces.{0}`.
   - The nonconstant presheaf `coveringPresheaf : Δ[1] ⟶ spaces.{0}` (evaluating to
     `E(ℤ/2)` at vertex `0` and `B(ℤ/2)` at vertex `1` along `spacesEdge p`) admits a
     nonconstant morphism `coveringPresheafEdge : const(E(ℤ/2)) ⟶ coveringPresheaf` in
     `functorSimplicialSet Δ[1] spaces.{0}` that evaluates to `𝟙 E(ℤ/2)` at vertex `0`
     and `spacesEdge p` at vertex `1`, is pointwise `PointSurjective`, and is therefore
     an effective epimorphism in `functorSimplicialSet Δ[1] spaces.{0}` via
     `isEffectiveEpimorphism_functorSpaces_of_pointSurjective`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereLongExactSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

/-!
## 1. The universal 2-sheeted covering `E(ℤ/2) --p--> B(ℤ/2) --q--> Δ[0]`
-/

/-- The indiscrete (codiscrete) groupoid on `ZMod 2`, whose nerve is `E(ℤ/2)`. -/
private structure EGCat where
  val : ZMod 2
  deriving DecidableEq

private instance : SmallCategory EGCat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance : Quiver.IsThin EGCat := fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩

private instance : IsGroupoid EGCat where
  all_isIso := fun _ ↦ ⟨⟨PUnit.unit, rfl, rfl⟩⟩

private abbrev G := SingleObj (Multiplicative (ZMod 2))
private abbrev EG : SSet.{0} := nerve EGCat
private abbrev BG : SSet.{0} := nerve G
private abbrev Pt : SSet.{0} := (Δ[0] : SSet.{0})

/-- The 2-sheeted covering functor `EGCat ⥤ SingleObj (Multiplicative (ZMod 2))` sending
the unique arrow `a ⟶ b` to `b - a ∈ ℤ/2`. -/
private def coveringFunctor : EGCat ⥤ G where
  obj _ := SingleObj.star _
  map {a b} _ := Multiplicative.ofAdd (b.val - a.val)
  map_id a := by
    change Multiplicative.ofAdd (a.val - a.val) = Multiplicative.ofAdd (0 : ZMod 2)
    simp
  map_comp {a b c} _ _ := by
    change Multiplicative.ofAdd (c.val - a.val) =
      Multiplicative.ofAdd ((c.val - b.val) + (b.val - a.val))
    congr 1
    abel

/-- The universal covering map `p : E(ℤ/2) ⟶ B(ℤ/2)`. -/
private abbrev p : EG ⟶ BG := nerveMap coveringFunctor

/-- The terminal map `q : B(ℤ/2) ⟶ Δ[0]`. -/
private abbrev q : BG ⟶ Pt := stdSimplex.isTerminalObj₀.from BG

private theorem nerve_kanComplex_of_isGroupoid {C : Type} [SmallCategory C] [IsGroupoid C] :
    (nerve C).KanComplex := by
  apply kanComplex_of_quasicategory_of_invStruct
  suffices ∀ {x y : (nerve C) _⦋0⦌} (e : Edge x y), Nonempty e.InvStruct from
    fun e ↦ this (Edge.mk' e)
  intro x y e
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have : IsIso f := IsGroupoid.all_isIso f
  refine ⟨⟨nerve.edgeMk (inv f), ?_, ?_⟩⟩
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 a)).2 (IsIso.hom_inv_id f)).some
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 b)).2 (IsIso.inv_hom_id f)).some

private instance : EG.KanComplex := nerve_kanComplex_of_isGroupoid
private instance : BG.KanComplex := nerve_kanComplex_of_isGroupoid
private instance : Pt.KanComplex := kanComplex_standardPoint

private instance : Fibration q :=
  (HomotopicalAlgebra.isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance

/-- Two simplicial maps into `EG = nerve EGCat` are equal iff they agree on all vertices. -/
private theorem eg_hom_ext {X : SSet.{0}} {f g : X ⟶ EG}
    (h : ∀ x : X _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ rfl)
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    have hg := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    have h0 := h (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x)
    exact (congrArg (fun y : ComposableArrows EGCat 0 ↦ y.obj 0) hf.symm).trans
      (h0.trans (congrArg (fun y : ComposableArrows EGCat 0 ↦ y.obj 0) hg))

private theorem mem_horn_of_exists_avoid {n d : ℕ} {k : Fin (n + 2)}
    {x : (Δ[n + 1] : SSet.{0}) _⦋d⦌}
    (r : Fin (n + 2)) (hrk : r ≠ k) (hrx : ∀ t : Fin (d + 1), stdSimplex.asOrderHom x t ≠ r) :
    x ∈ (SSet.horn (n + 1) k).obj (op ⦋d⦌) := by
  intro hUniv
  have hr : r ∈ Set.range (stdSimplex.asOrderHom x) ∪ {k} := hUniv ▸ Set.mem_univ r
  rcases hr with ⟨t, ht⟩ | hk
  · exact hrx t ht
  · exact hrk hk

private theorem horn_one_vertex_eq {k j : Fin 2}
    (hx : stdSimplex.obj₀Equiv.symm j ∈ (SSet.horn 1 k).obj (op ⦋0⦌)) : j = k := by
  by_contra hne
  apply hx
  ext r
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases hr : r = k
  · exact Or.inr hr
  · left
    refine ⟨0, ?_⟩
    change j = r
    fin_cases j <;> fin_cases k <;> fin_cases r <;> simp_all

private theorem exists_fin_ne_two (m : ℕ) (k j : Fin (m + 3)) :
    ∃ r : Fin (m + 3), r ≠ k ∧ r ≠ j := by
  by_cases h0 : (0 : Fin (m + 3)) ≠ k ∧ (0 : Fin (m + 3)) ≠ j
  · exact ⟨0, h0.1, h0.2⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ k ∧ (⟨1, by omega⟩ : Fin (m + 3)) ≠ j
    · exact ⟨⟨1, by omega⟩, h1.1, h1.2⟩
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h
        have hk : k.val = 2 := congrArg Fin.val h.symm
        have h0' : j.val = 0 := by
          rcases not_and_or.1 h0 with hk0 | hj0
          · have : k.val = 0 := congrArg Fin.val (not_ne_iff.1 hk0).symm; omega
          · exact congrArg Fin.val (not_ne_iff.1 hj0).symm
        have h1' : j.val = 1 := by
          rcases not_and_or.1 h1 with hk1 | hj1
          · have : k.val = 1 := congrArg Fin.val (not_ne_iff.1 hk1).symm; omega
          · exact congrArg Fin.val (not_ne_iff.1 hj1).symm
        omega
      · intro h
        have hj : j.val = 2 := congrArg Fin.val h.symm
        have h0' : k.val = 0 := by
          rcases not_and_or.1 h0 with hk0 | hj0
          · exact congrArg Fin.val (not_ne_iff.1 hk0).symm
          · have : j.val = 0 := congrArg Fin.val (not_ne_iff.1 hj0).symm; omega
        have h1' : k.val = 1 := by
          rcases not_and_or.1 h1 with hk1 | hj1
          · exact congrArg Fin.val (not_ne_iff.1 hk1).symm
          · have : j.val = 1 := congrArg Fin.val (not_ne_iff.1 hj1).symm; omega
        omega

private def mkEdgeHom {m : ℕ} (a b : Fin (m + 3)) (hab : a ≤ b) : ⦋1⦌ ⟶ ⦋m + 2⦌ :=
  SimplexCategory.Hom.mk ⟨fun t : Fin 2 ↦ if t = 0 then a else b, by
    intro x y hxy
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact le_rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact hab
    | ⟨1, _⟩, ⟨0, _⟩ => simp at hxy
    | ⟨1, _⟩, ⟨1, _⟩ => exact le_rfl⟩

set_option maxHeartbeats 600000 in
/-- `p : E(ℤ/2) ⟶ B(ℤ/2)` is a Kan fibration (every horn lifts uniquely). -/
private instance fibration_p : Fibration p := by
  rw [HomotopicalAlgebra.fibration_iff, SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  constructor
  intro u v sq
  let vChain : ComposableArrows G (n + 1) := SSet.yonedaEquiv v
  let label (j : Fin (n + 2)) : ZMod 2 :=
    Multiplicative.toAdd (vChain.map (homOfLE (Fin.zero_le j)))
  have hLabelDiff {i j : Fin (n + 2)} (hij : i ≤ j) :
      Multiplicative.toAdd (vChain.map (homOfLE hij)) = label j - label i := by
    have hcomp : vChain.map (homOfLE (Fin.zero_le i)) ≫ vChain.map (homOfLE hij) =
        vChain.map (homOfLE (Fin.zero_le j)) := by
      rw [← vChain.map_comp]; rfl
    have hadd : label i + Multiplicative.toAdd (vChain.map (homOfLE hij)) = label j := by
      have h1 := congrArg Multiplicative.toAdd hcomp
      change Multiplicative.toAdd (vChain.map (homOfLE hij)) + label i = label j at h1
      rwa [add_comm] at h1
    exact eq_sub_of_add_eq' hadd
  have hkMem : stdSimplex.obj₀Equiv.symm k ∈ (SSet.horn (n + 1) k).obj (op ⦋0⦌) := by
    by_cases hk0 : k = 0
    · refine mem_horn_of_exists_avoid ⟨1, by omega⟩ (by subst hk0; intro h; simp at h)
        (fun _ ↦ ?_)
      change k ≠ ⟨1, by omega⟩
      subst hk0; intro h; simp at h
    · refine mem_horn_of_exists_avoid 0 (Ne.symm hk0) (fun _ ↦ ?_)
      change k ≠ 0
      exact hk0
  let u₀ : EGCat := (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hkMem⟩).obj 0
  let wChain : ComposableArrows EGCat (n + 1) :=
    { obj := fun j ↦ ⟨u₀.val + label j - label k⟩
      map := fun _ ↦ PUnit.unit }
  let w : (Δ[n + 1] : SSet.{0}) ⟶ EG := SSet.yonedaEquiv.symm wChain
  have hwRight : w ≫ p = v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
    have hi' : i < n + 1 := hi
    let i0 : Fin (n + 2) := ⟨i, Nat.lt_succ_of_lt hi'⟩
    let i1 : Fin (n + 2) := ⟨i + 1, Nat.succ_lt_succ hi'⟩
    change Multiplicative.ofAdd ((u₀.val + label i1 - label k) - (u₀.val + label i0 - label k)) =
      eqToHom rfl ≫ vChain.map (homOfLE (show i0 ≤ i1 from Nat.le_succ i)) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, hLabelDiff (show i0 ≤ i1 from Nat.le_succ i)]
    abel
  have hwLeft : (SSet.horn (n + 1) k).ι ≫ w = u := by
    apply eg_hom_ext
    rintro ⟨x, hx⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hLHS : (((SSet.horn (n + 1) k).ι ≫ w).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hx⟩).obj 0 =
        ⟨u₀.val + label j - label k⟩ := by
      change (w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)).obj 0 = _
      have h2 : w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
          SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ w) := by
        rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rw [h2]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ Δ[n + 1]) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hconst, SSet.yonedaEquiv_comp]
      change (EG.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j).op wChain).obj 0 = _
      rfl
    rw [hLHS]
    cases n with
    | zero =>
      have hjk : j = k := horn_one_vertex_eq hx
      subst hjk
      have hSub : u₀.val + label j - label j = u₀.val := by abel
      exact congrArg EGCat.mk hSub
    | succ m =>
      by_cases hjk : j = k
      · subst hjk
        have hSub : u₀.val + label j - label j = u₀.val := by abel
        exact congrArg EGCat.mk hSub
      · obtain ⟨r, hrk, hrj⟩ := exists_fin_ne_two m k j
        let a : Fin (m + 3) := min k j
        let b : Fin (m + 3) := max k j
        have hab : a ≤ b := min_le_max
        have har : a ≠ r := by
          dsimp only [a]
          rcases min_choice k j with ha | ha <;> rw [ha]
          · exact hrk.symm
          · exact hrj.symm
        have hbr : b ≠ r := by
          dsimp only [b]
          rcases max_choice k j with hb | hb <;> rw [hb]
          · exact hrk.symm
          · exact hrj.symm
        let eHom : ⦋1⦌ ⟶ ⦋m + 2⦌ := mkEdgeHom a b hab
        let eSimp : (Δ[m + 2] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm eHom
        have heMem : eSimp ∈ (SSet.horn (m + 2) k).obj (op ⦋1⦌) :=
          mem_horn_of_exists_avoid r hrk (fun t ↦ match t with
            | ⟨0, _⟩ => har
            | ⟨1, _⟩ => hbr)
        let uEdge : ComposableArrows EGCat 1 := u.app (op ⦋1⦌) ⟨eSimp, heMem⟩
        have haMem : stdSimplex.obj₀Equiv.symm a ∈ (SSet.horn (m + 2) k).obj (op ⦋0⦌) :=
          mem_horn_of_exists_avoid r hrk (fun _ ↦ har)
        have hbMem : stdSimplex.obj₀Equiv.symm b ∈ (SSet.horn (m + 2) k).obj (op ⦋0⦌) :=
          mem_horn_of_exists_avoid r hrk (fun _ ↦ hbr)
        have hEnd0 : uEdge.obj 0 = (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, haMem⟩).obj 0 := by
          have hNat := ConcreteCategory.congr_hom
            (u.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ⟨eSimp, heMem⟩
          exact (congrArg (fun y : ComposableArrows EGCat 0 ↦ y.obj 0) hNat).symm
        have hEnd1 : uEdge.obj 1 = (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm b, hbMem⟩).obj 0 := by
          have hNat := ConcreteCategory.congr_hom
            (u.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ⟨eSimp, heMem⟩
          exact (congrArg (fun y : ComposableArrows EGCat 0 ↦ y.obj 0) hNat).symm
        have hSqEdge := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋1⦌)) ⟨eSimp, heMem⟩
        have hvEdge : v.app (op ⦋1⦌) eSimp = BG.map eHom.op vChain := by
          have hNat := ConcreteCategory.congr_hom (v.naturality eHom.op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋m + 2⦌))
          have hId : (Δ[m + 2] : SSet.{0}).map eHom.op (stdSimplex.objEquiv.symm (𝟙 ⦋m + 2⦌)) =
              eSimp := by
            apply stdSimplex.objEquiv.injective
            change eHom ≫ 𝟙 ⦋m + 2⦌ = eHom
            exact Category.comp_id eHom
          have hv0 : v.app (op ⦋m + 2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m + 2⦌)) = vChain := rfl
          change v.app (op ⦋1⦌)
            ((Δ[m + 2] : SSet.{0}).map eHom.op (stdSimplex.objEquiv.symm (𝟙 ⦋m + 2⦌))) =
            BG.map eHom.op (v.app (op ⦋m + 2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m + 2⦌))) at hNat
          rwa [hId, hv0] at hNat
        have hDiff : (uEdge.obj 1).val - (uEdge.obj 0).val = label b - label a := by
          have h1 : p.app (op ⦋1⦌) uEdge = BG.map eHom.op vChain := hSqEdge.trans hvEdge
          have h2 := congrArg (fun c : ComposableArrows G 1 ↦ Multiplicative.toAdd (c.map' 0 1)) h1
          change Multiplicative.toAdd (Multiplicative.ofAdd ((uEdge.obj 1).val - (uEdge.obj 0).val)) =
            Multiplicative.toAdd (vChain.map (homOfLE hab)) at h2
          rw [toAdd_ofAdd] at h2
          exact h2.trans (hLabelDiff hab)
        rcases le_total k j with hle | hle
        · have ha : a = k := min_eq_left hle
          have hb : b = j := max_eq_right hle
          have h0 : uEdge.obj 0 = u₀ := by
            rw [hEnd0]; congr 2; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm ha
          have h1 : uEdge.obj 1 = (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hx⟩).obj 0 := by
            rw [hEnd1]; congr 2; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm hb
          rw [h0, h1, ha, hb] at hDiff
          cases hU : (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hx⟩).obj 0 with
          | mk uv =>
            rw [hU] at hDiff
            congr 1
            have : uv = u₀.val + label j - label k := eq_sub_of_add_eq (by
              calc uv + label k = (uv - u₀.val) + u₀.val + label k := by abel
                _ = (label j - label k) + u₀.val + label k := by rw [hDiff]
                _ = u₀.val + label j := by abel)
            exact this.symm
        · have ha : a = j := min_eq_right hle
          have hb : b = k := max_eq_left hle
          have h0 : uEdge.obj 0 = (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hx⟩).obj 0 := by
            rw [hEnd0]; congr 2; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm ha
          have h1 : uEdge.obj 1 = u₀ := by
            rw [hEnd1]; congr 2; apply Subtype.ext; exact congrArg stdSimplex.obj₀Equiv.symm hb
          rw [h0, h1, ha, hb] at hDiff
          cases hU : (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hx⟩).obj 0 with
          | mk uv =>
            rw [hU] at hDiff
            congr 1
            have : uv = u₀.val + label j - label k := by
              calc uv = u₀.val - (u₀.val - uv) := by abel
                _ = u₀.val - (label k - label j) := by rw [hDiff]
                _ = u₀.val + label j - label k := by abel
            exact this.symm
  exact ⟨⟨w, hwLeft, hwRight⟩⟩

private theorem leftFibrations_p : leftFibrations p :=
  (kanFibrations_eq_left_inf_right.le _ ((fibration_iff p).1 inferInstance)).1

/-!
## 2. Moving nonconstant data and nontrivial `π₀(F_p)` / `π₁(B(ℤ/2))`
-/

/-- Basepoint `0 : Δ[0] ⟶ E(ℤ/2)`. -/
private def a₀ : Pt ⟶ EG := SSet.const (nerveVertex (⟨0⟩ : EGCat))

/-- The non-degenerate edge `0 ⟶ 1` in `E(ℤ/2)`. -/
private def edge01 : EG _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := (⟨0⟩ : EGCat)) (X₁ := (⟨1⟩ : EGCat)) PUnit.unit

/-- The degenerate identity edge `0 ⟶ 0` in `E(ℤ/2)`. -/
private def edge00 : EG _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := (⟨0⟩ : EGCat)) (X₁ := (⟨0⟩ : EGCat)) PUnit.unit

/-- `p` is genuinely moving: it maps `edge01` to the nontrivial loop `1 ∈ ℤ/2` and
`edge00` to the identity loop `0 ∈ ℤ/2`. -/
private theorem p_moves_edge01 : p.app (op ⦋1⦌) edge01 ≠ p.app (op ⦋1⦌) edge00 := by
  intro h
  have h1 := congrArg (fun c : ComposableArrows G 1 ↦ Multiplicative.toAdd (c.map' 0 1)) h
  change Multiplicative.toAdd (Multiplicative.ofAdd ((1 : ZMod 2) - 0)) =
    Multiplicative.toAdd (Multiplicative.ofAdd ((0 : ZMod 2) - 0)) at h1
  rw [toAdd_ofAdd, toAdd_ofAdd] at h1
  revert h1
  decide

private abbrev strictFiberBase : Pt ⟶ BG :=
  SSet.yonedaEquiv.symm ((qFiberProjection q (SSet.yonedaEquiv (a₀ ≫ p ≫ q))).app (op ⦋0⦌)
    (strictSecondFiberPoint p q a₀))

private abbrev strictFiberP : SSet.{0} := pullback p strictFiberBase

private theorem strictFiberBase_eq : strictFiberBase = a₀ ≫ p :=
  strictSecondFiberPoint_proj p q a₀

/-- Construct a vertex of the strict fiber `F_p` lying over `c : ZMod 2` in `E(ℤ/2)`. -/
private def fiberVertex (c : ZMod 2) : strictFiberP _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const (nerveVertex (⟨c⟩ : EGCat))) (𝟙 Pt) (by
    rw [Category.id_comp, strictFiberBase_eq]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, a₀, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const]
    exact ComposableArrows.ext₀ rfl))

/-- Well-defined `ZMod 2`-valued parity invariant on `π₀ (pullback p b)` for any `b : Δ[0] ⟶ BG`. -/
private def fiberParityGen (b : Pt ⟶ BG) : π₀ (pullback p b) → ZMod 2 :=
  π₀.lift (fun w ↦ (((pullback.fst p b).app (op ⦋0⦌) w).obj 0).val) (by
    intro w₁ w₂ e
    let eEG : ComposableArrows EGCat 1 := (pullback.fst p b).app (op ⦋1⦌) e.edge
    have h0 : (eEG.obj 0).val = (((pullback.fst p b).app (op ⦋0⦌) w₁).obj 0).val := by
      have hNat := ConcreteCategory.congr_hom
        ((pullback.fst p b).naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge
      have hsrc : (pullback p b).δ 1 e.edge = w₁ := e.src_eq
      rw [← hsrc]
      exact (congrArg (fun c : ComposableArrows EGCat 0 ↦ (c.obj 0).val) hNat).symm
    have h1 : (eEG.obj 1).val = (((pullback.fst p b).app (op ⦋0⦌) w₂).obj 0).val := by
      have hNat := ConcreteCategory.congr_hom
        ((pullback.fst p b).naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge
      have htgt : (pullback p b).δ 0 e.edge = w₂ := e.tgt_eq
      rw [← htgt]
      exact (congrArg (fun c : ComposableArrows EGCat 0 ↦ (c.obj 0).val) hNat).symm
    have hCond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := p) (g := b)) (op ⦋1⦌)) e.edge
    have hZero : Multiplicative.toAdd ((p.app (op ⦋1⦌) eEG).map' 0 1) = 0 := by
      have hPt : ((pullback.snd p b).app (op ⦋1⦌) e.edge) =
          Pt.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0) := by
        apply stdSimplex.ext; intro i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      have hDeg : b.app (op ⦋1⦌) ((pullback.snd p b).app (op ⦋1⦌) e.edge) =
          BG.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        rw [hPt]
        exact ConcreteCategory.congr_hom
          (b.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
          (stdSimplex.obj₀Equiv.symm 0)
      have hEq : p.app (op ⦋1⦌) eEG =
          BG.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
        hCond.trans hDeg
      have h2 := congrArg (fun c : ComposableArrows G 1 ↦ Multiplicative.toAdd (c.map' 0 1)) hEq
      have hOne : (BG.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).map' 0 1 = 𝟙 _ :=
        (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).map_id 0
      exact h2.trans (by rw [hOne]; exact toAdd_one)
    have hDiff : (eEG.obj 1).val - (eEG.obj 0).val = 0 := hZero
    rw [← h0, ← h1]
    exact (sub_eq_zero.1 hDiff).symm)

private abbrev fiberParity : π₀ strictFiberP → ZMod 2 :=
  fiberParityGen strictFiberBase

private theorem fiberParity_vertex (c : ZMod 2) :
    fiberParity (π₀.mk (fiberVertex c)) = c := by
  dsimp only [fiberParity, fiberParityGen]
  rw [π₀.lift_mk]
  dsimp only [fiberVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  rfl

/-- The two components `π₀.mk (fiberVertex 0)` and `π₀.mk (fiberVertex 1)` in `π₀(F_p)` are
distinct. -/
private theorem fiberVertex_zero_ne_one :
    π₀.mk (fiberVertex 0) ≠ π₀.mk (fiberVertex 1) := by
  intro h
  have h1 := congrArg fiberParity h
  rw [fiberParity_vertex 0, fiberParity_vertex 1] at h1
  revert h1
  decide

/-- Both fiber components map to the SAME connected component in `π₀(F_{p ≫ q})`. -/
private theorem fiberVertex_sameImage_composite :
    mapπ₀ (strictFiberInclusionAt p q a₀) (π₀.mk (fiberVertex 0)) =
      mapπ₀ (strictFiberInclusionAt p q a₀) (π₀.mk (fiberVertex 1)) := by
  rw [mapπ₀_mk, mapπ₀_mk]
  let eMap : (Δ[1] : SSet.{0}) ⟶ pullback (p ≫ q) (a₀ ≫ p ≫ q) :=
    pullback.lift (SSet.yonedaEquiv.symm edge01) (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let e : (pullback (p ≫ q) (a₀ ≫ p ≫ q)) _⦋1⦌ := SSet.yonedaEquiv eMap
  have h1 : (pullback (p ≫ q) (a₀ ≫ p ≫ q)).δ 1 e =
      (strictFiberInclusionAt p q a₀).app (op ⦋0⦌) (fiberVertex 0) := by
    dsimp only [e, fiberVertex]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, strictFiberInclusionAt,
        pullback.lift_fst, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h0 : (pullback (p ≫ q) (a₀ ≫ p ≫ q)).δ 0 e =
      (strictFiberInclusionAt p q a₀).app (op ⦋0⦌) (fiberVertex 1) := by
    dsimp only [e, fiberVertex]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, strictFiberInclusionAt,
        pullback.lift_fst, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact π₀.sound (Edge.mk e h1 h0)

private theorem mapπ₀_comp_apply {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : π₀ X) :
    mapπ₀ g (mapπ₀ f x) = mapπ₀ (f ≫ g) x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]
  rfl

private theorem mapπ₀_id_apply {X : SSet.{0}} (x : π₀ X) :
    mapπ₀ (𝟙 X) x = x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [mapπ₀_mk]
  rfl

/-!
## 3. Main unconditional moving witness theorems
-/

/-- **Unconditional moving nonconstant witness for HTT Remark 6.5.1.5**:
for the universal 2-sheeted covering fiber sequence `E(ℤ/2) --p--> B(ℤ/2) --q--> Δ[0]`:
1. `p` moves `edge01` to the nontrivial loop `1 ≠ 0` of `B(ℤ/2)`.
2. The strict fiber `F_p` has two distinct connected components `c₀ ≠ c₁` that collapse to
   the same component in `π₀(F_{p ≫ q})`.
3. The full long exact sequence `strictKan_longExactSequence p q a₀` holds
   at all `n ≥ 1` and at the `n = 0` pointed-set tail.
4. There is a **nontrivial** loop `ℓ ≠ 1` in `Aut(pt) = π₁(B(ℤ/2))` acting nontrivially
   on `π₀(F_p)` via `degreeOneFiberComponentAction` (`ℓ • c₀ = c₁`).
5. The degree-1 boundary map `δ₁ = strictFiberBoundaryComponents p q 0 a₀` is **nonconstant**
   (`∃ γ₀ γ₁, δ₁ γ₀ ≠ δ₁ γ₁`). -/
theorem covering_longExactSequence_moving_witness :
    p.app (op ⦋1⦌) edge01 ≠ p.app (op ⦋1⦌) edge00 ∧
    π₀.mk (fiberVertex 0) ≠ π₀.mk (fiberVertex 1) ∧
    mapπ₀ (strictFiberInclusionAt p q a₀) (π₀.mk (fiberVertex 0)) =
      mapπ₀ (strictFiberInclusionAt p q a₀) (π₀.mk (fiberVertex 1)) ∧
    (∃ ℓ : Aut (HomotopyCategory.mk (strictSecondFiberPoint p q a₀)),
      ℓ ≠ 1 ∧
      (degreeOneFiberComponentAction p leftFibrations_p q (SSet.yonedaEquiv (a₀ ≫ p ≫ q))
        (strictSecondFiberPoint p q a₀)).smul ℓ (π₀.mk (fiberVertex 0)) =
        π₀.mk (fiberVertex 1)) ∧
    (∃ γ₀ γ₁ : π₀ (kanFiber (strictPulledBackEquatorOver p q 1) a₀),
      strictFiberBoundaryComponents p q 0 a₀ γ₀ ≠
        strictFiberBoundaryComponents p q 0 a₀ γ₁) := by
  have hLES := strictKan_longExactSequence p q a₀
  refine ⟨p_moves_edge01, fiberVertex_zero_ne_one, fiberVertex_sameImage_composite, ?_, ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := (hLES.2.2.2 (π₀.mk (fiberVertex 0)) (π₀.mk (fiberVertex 1))).1
      fiberVertex_sameImage_composite
    refine ⟨ℓ, ?_, hℓ⟩
    intro hOne
    rw [hOne] at hℓ
    let : MulAction (Aut (HomotopyCategory.mk (strictSecondFiberPoint p q a₀)))
        (π₀ strictFiberP) :=
      degreeOneFiberComponentAction p leftFibrations_p q (SSet.yonedaEquiv (a₀ ≫ p ≫ q))
        (strictSecondFiberPoint p q a₀)
    have hId : (1 : Aut (HomotopyCategory.mk (strictSecondFiberPoint p q a₀))) •
        π₀.mk (fiberVertex 0) = π₀.mk (fiberVertex 0) :=
      one_smul _ _
    exact fiberVertex_zero_ne_one (hId.symm.trans hℓ)
  · let eP := strictEquatorZeroFiberIso p a₀
    let ePQ := strictEquatorZeroFiberIso (p ≫ q) a₀
    let eqPb : strictFiberP ≅ pullback p (a₀ ≫ p) :=
      pullback.congrHom rfl strictFiberBase_eq
    have hEqPb_incl : eqPb.inv ≫ strictFiberInclusionAt p q a₀ = strictFiberInclusion p q a₀ := by
      apply pullback.hom_ext
      · simp [eqPb, strictFiberInclusionAt, strictFiberInclusion]
      · simp [eqPb, strictFiberInclusionAt, strictFiberInclusion]
    let α₀ : π₀ (kanFiber (strictEquatorOver p 0) a₀) :=
      mapπ₀ (eqPb.hom ≫ eP.inv) (π₀.mk (fiberVertex 0))
    let α₁ : π₀ (kanFiber (strictEquatorOver p 0) a₀) :=
      mapπ₀ (eqPb.hom ≫ eP.inv) (π₀.mk (fiberVertex 1))
    have hαNe : α₀ ≠ α₁ := by
      intro hEq
      have h1 := congrArg (mapπ₀ (eP.hom ≫ eqPb.inv)) hEq
      dsimp only [α₀, α₁] at h1
      rw [mapπ₀_comp_apply, mapπ₀_comp_apply, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id, mapπ₀_id_apply, mapπ₀_id_apply] at h1
      exact fiberVertex_zero_ne_one h1
    have hBp : α₀ = π₀.mk (kanFiberBasepoint (strictEquatorPoint p 0) a₀) := by
      have hInj : Function.Injective (mapπ₀ eP.hom) := by
        intro x y hxy
        have h := congrArg (mapπ₀ eP.inv) hxy
        rw [mapπ₀_comp_apply, mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply, mapπ₀_id_apply] at h
        exact h
      apply hInj
      dsimp only [α₀]
      rw [mapπ₀_comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id, mapπ₀_mk, mapπ₀_mk,
        strictEquatorZeroFiberIso_basepoint p a₀]
      congr 1
      dsimp only [fiberVertex, strictFiberBasepoint, eqPb]
      rw [← SSet.yonedaEquiv_comp]
      congr 1
      apply pullback.hom_ext
      · simp [a₀]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hSamePQ : mapπ₀ (kanFiberMap (strictInclusionMap p q 0) a₀) α₁ =
        π₀.mk (kanFiberBasepoint (strictEquatorPoint (p ≫ q) 0) a₀) := by
      have hSame : mapπ₀ (kanFiberMap (strictInclusionMap p q 0) a₀) α₀ =
          mapπ₀ (kanFiberMap (strictInclusionMap p q 0) a₀) α₁ := by
        have hInj : Function.Injective (mapπ₀ ePQ.hom) := by
          intro x y hxy
          have h := congrArg (mapπ₀ ePQ.inv) hxy
          rw [mapπ₀_comp_apply, mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply, mapπ₀_id_apply] at h
          exact h
        apply hInj
        have hComp : eqPb.hom ≫ eP.inv ≫ kanFiberMap (strictInclusionMap p q 0) a₀ ≫ ePQ.hom =
            strictFiberInclusionAt p q a₀ := by
          rw [strictEquatorZeroFiberIso_inclusion p q a₀, ← Category.assoc eP.inv,
            Iso.inv_hom_id, Category.id_comp, ← hEqPb_incl, ← Category.assoc eqPb.hom,
            Iso.hom_inv_id, Category.id_comp]
        dsimp only [α₀, α₁]
        simp only [mapπ₀_comp_apply, Category.assoc, hComp]
        exact fiberVertex_sameImage_composite
      rw [← hSame, hBp]
      exact mapπ₀_kanFiberMap_basepoint (strictEquatorPoint p 0) (strictEquatorPoint (p ≫ q) 0)
        (strictInclusionMap p q 0) (strictEquatorPoint_inclusionMap p q 0) a₀
    obtain ⟨γ₁, hγ₁⟩ := (hLES.2.2.1 0 α₁).1 hSamePQ
    refine ⟨π₀.mk (kanFiberBasepoint (strictPulledBackEquatorPoint p q 1) a₀), γ₁, ?_⟩
    rw [strictFiberBoundaryComponents_basepoint p q 0 a₀, hγ₁, ← hBp]
    exact hαNe

private def minHom : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ Δ[1] :=
  NatTrans.mk (fun _ ↦ ↾fun ⟨x, y⟩ ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i ↦
      min (stdSimplex.asOrderHom x i) (stdSimplex.asOrderHom y i), by
      intro a b hab
      exact min_le_min ((stdSimplex.asOrderHom x).monotone hab)
        ((stdSimplex.asOrderHom y).monotone hab)⟩)) (by
    intro d₁ d₂ f; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    apply stdSimplex.ext; intro i; rfl)

private theorem minHom_comp_apply {X : SSet.{1}} (f : X ⟶ (Δ[1] : SSet.{1}) ⊗ Δ[1])
    {d : SimplexCategory} (z : X.obj (op d)) (i : Fin (d.len + 1)) :
    (stdSimplex.objEquiv ((f ≫ minHom).app (op d) z)).toOrderHom i =
      min ((stdSimplex.objEquiv ((f ≫ fst (Δ[1] : SSet.{1}) Δ[1]).app (op d) z)).toOrderHom i)
        ((stdSimplex.objEquiv ((f ≫ snd (Δ[1] : SSet.{1}) Δ[1]).app (op d) z)).toOrderHom i) := rfl

private theorem minHom_δ1_right :
    ((Δ[1] : SSet.{1}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ minHom =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
  apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  apply stdSimplex.objEquiv.injective; ext i
  rw [minHom_comp_apply, whiskerLeft_snd]
  have h0 : (stdSimplex.objEquiv
      ((snd (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ stdSimplex.δ (1 : Fin 2)).app (op d) z)).toOrderHom i = 0 := by
    change Fin.succAbove (1 : Fin 2)
      ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})).app (op d) z)).toOrderHom i) = 0
    rw [Fin.eq_zero ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})).app (op d) z)).toOrderHom i)]
    rfl
  have hR : (stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{1}) ⊗ Δ[0]) ≫
      stdSimplex.δ (1 : Fin 2)).app (op d) z)).toOrderHom i = 0 := by
    change Fin.succAbove (1 : Fin 2)
      ((stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from _).app (op d) z)).toOrderHom i) = 0
    rw [Fin.eq_zero ((stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from _).app (op d) z)).toOrderHom i)]
    rfl
  rw [h0, hR]
  exact min_eq_right (Fin.zero_le _)

private theorem minHom_δ0_right :
    ((Δ[1] : SSet.{1}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ minHom =
      fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) := by
  apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  apply stdSimplex.objEquiv.injective; ext i
  rw [minHom_comp_apply, whiskerLeft_fst, whiskerLeft_snd]
  have h1 : (stdSimplex.objEquiv
      ((snd (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ stdSimplex.δ (0 : Fin 2)).app (op d) z)).toOrderHom i = 1 := by
    change Fin.succAbove (0 : Fin 2)
      ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})).app (op d) z)).toOrderHom i) = 1
    rw [Fin.eq_zero ((stdSimplex.objEquiv ((snd (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1})).app (op d) z)).toOrderHom i)]
    rfl
  rw [h1]
  exact min_eq_left (Fin.le_last _)

private theorem minHom_v0_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{1}) ⟶ Δ[1])
      (𝟙 (Δ[1] : SSet.{1})) ≫ minHom =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
  apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  apply stdSimplex.objEquiv.injective; ext i
  rw [minHom_comp_apply, lift_fst]
  have h0 : (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{1}) ⟶ Δ[1]).app
        (op d) z)).toOrderHom i = 0 := rfl
  have hR : (stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫
      stdSimplex.δ (1 : Fin 2)).app (op d) z)).toOrderHom i = 0 := by
    change Fin.succAbove (1 : Fin 2)
      ((stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from _).app (op d) z)).toOrderHom i) = 0
    rw [Fin.eq_zero ((stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from _).app (op d) z)).toOrderHom i)]
    rfl
  rw [h0, hR]
  exact min_eq_left (Fin.zero_le _)

private theorem minHom_v1_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{1}) ⟶ Δ[1])
      (𝟙 (Δ[1] : SSet.{1})) ≫ minHom = 𝟙 (Δ[1] : SSet.{1}) := by
  apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  apply stdSimplex.objEquiv.injective; ext i
  rw [minHom_comp_apply, lift_fst, lift_snd]
  have h1 : (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{1}) ⟶ Δ[1]).app
        (op d) z)).toOrderHom i = 1 := rfl
  rw [h1]
  exact min_eq_right (Fin.le_last _)

private theorem pointSurjective_of_edge_eq {x y x' y' : spaces.{0} _⦋0⦌}
    (f : Edge x y) (g : Edge x' y') (hx : x = x') (hy : y = y')
    (he : f.edge = g.edge) (hg : PointSurjective g) : PointSurjective f := by
  subst hx; subst hy
  have hfg : f = g := Edge.ext he
  rwa [hfg]

private theorem pointSurjective_id (x : spaces.{0} _⦋0⦌) : PointSurjective (Edge.id x) :=
  fun t ↦ ⟨t, by rw [HomotopyCategory.homMk_id, Category.comp_id]⟩

set_option maxHeartbeats 600000 in
/-- Given any point-surjective edge `e : Edge x y` in `spaces.{0}`, the nonconstant
natural transformation `const(x) ⟶ e` in `functorSimplicialSet Δ[1] spaces.{0}` evaluates
to `𝟙 x` at vertex `0` and `e` at vertex `1`, is pointwise point-surjective, and is an
effective epimorphism. -/
private theorem presheafEdge_of_pointSurjective {x y : spaces.{0} _⦋0⦌}
    (e : Edge x y) (he : PointSurjective e) :
    let v0 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v1 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let constXMap : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
      curry (SSet.const x : (Δ[1] : SSet.{1}) ⊗ Δ[0] ⟶ spaces.{0})
    let covPshMap : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
      curry (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ SSet.yonedaEquiv.symm e.edge)
    let constX : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}) _⦋0⦌ :=
      SSet.yonedaEquiv constXMap
    let covPsh : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}) _⦋0⦌ :=
      SSet.yonedaEquiv covPshMap
    (evalAtVertex v0 spaces.{0}).app (op ⦋0⦌) covPsh = x ∧
    (evalAtVertex v1 spaces.{0}).app (op ⦋0⦌) covPsh = y ∧
    ∃ (η : Edge constX covPsh),
      (∀ s : (Δ[1] : SSet.{1}) _⦋0⦌, PointSurjective (η.map (evalAtVertex s spaces.{0}))) ∧
      IsEffectiveEpimorphism η := by
  intro v0 v1 constXMap covPshMap constX covPsh
  have hEval0 : (evalAtVertex v0 spaces.{0}).app (op ⦋0⦌) covPsh = x := by
    change (evalAtVertex v0 spaces.{0}).app (op ⦋0⦌) (SSet.yonedaEquiv covPshMap) = x
    rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex]
    dsimp only [covPshMap]
    rw [uncurry_curry, ← Category.assoc, lift_fst, ← stdSimplex.δ_one_eq_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have hEval1 : (evalAtVertex v1 spaces.{0}).app (op ⦋0⦌) covPsh = y := by
    change (evalAtVertex v1 spaces.{0}).app (op ⦋0⦌) (SSet.yonedaEquiv covPshMap) = y
    rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex]
    dsimp only [covPshMap]
    rw [uncurry_curry, ← Category.assoc, lift_fst, ← stdSimplex.δ_zero_eq_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  let ηMap : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
    curry (minHom ≫ SSet.yonedaEquiv.symm e.edge)
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.src_eq
  have hSrc : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}).δ 1 (SSet.yonedaEquiv ηMap) =
      constX := by
    change ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).δ 1 (SSet.yonedaEquiv ηMap) =
      SSet.yonedaEquiv constXMap
    rw [← stdSimplex.yonedaEquiv_δ_comp ηMap (1 : Fin 2)]
    congr 1
    apply uncurry_injective
    dsimp only [ηMap, constXMap]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, minHom_δ1_right,
      Category.assoc, hδ1, SSet.comp_const]
  have hTgt : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}).δ 0 (SSet.yonedaEquiv ηMap) =
      covPsh := by
    change ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).δ 0 (SSet.yonedaEquiv ηMap) =
      SSet.yonedaEquiv covPshMap
    rw [← stdSimplex.yonedaEquiv_δ_comp ηMap (0 : Fin 2)]
    congr 1
    apply uncurry_injective
    dsimp only [ηMap, covPshMap]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, minHom_δ0_right]
  let η : Edge constX covPsh := ⟨SSet.yonedaEquiv ηMap, hSrc, hTgt⟩
  have hPtSurjAll : ∀ s : (Δ[1] : SSet.{1}) _⦋0⦌,
      PointSurjective (η.map (evalAtVertex s spaces.{0})) := by
    intro s
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    match k with
    | ⟨0, _⟩ =>
      have hEdge0 : (η.map (evalAtVertex v0 spaces.{0})).edge = (Edge.id x).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Edge.map_edge]
        change SSet.yonedaEquiv.symm ((evalAtVertex v0 spaces.{0}).app (op ⦋1⦌)
          (SSet.yonedaEquiv ηMap)) = _
        rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, comp_evalAtVertex]
        dsimp only [ηMap]
        rw [uncurry_curry, ← Category.assoc, minHom_v0_left, Category.assoc, hδ1, SSet.comp_const,
          Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
      have hTgtEq : (evalAtVertex v0 spaces.{0}).app (op ⦋0⦌) covPsh = x := hEval0
      have hSrcEq : (evalAtVertex v0 spaces.{0}).app (op ⦋0⦌) constX = x := by
        rw [← (Edge.id x).src_eq, ← hEdge0]
        exact (η.map (evalAtVertex v0 spaces.{0})).src_eq.symm
      exact pointSurjective_of_edge_eq (η.map (evalAtVertex v0 spaces.{0})) (Edge.id x)
        hSrcEq hTgtEq hEdge0 (pointSurjective_id x)
    | ⟨1, _⟩ =>
      have hEdge1 : (η.map (evalAtVertex v1 spaces.{0})).edge = e.edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Edge.map_edge]
        change SSet.yonedaEquiv.symm ((evalAtVertex v1 spaces.{0}).app (op ⦋1⦌)
          (SSet.yonedaEquiv ηMap)) = _
        rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, comp_evalAtVertex]
        dsimp only [ηMap]
        rw [uncurry_curry, ← Category.assoc, minHom_v1_left, Category.id_comp]
      have hSrcEq : (evalAtVertex v1 spaces.{0}).app (op ⦋0⦌) constX = x := by
        rw [← e.src_eq, ← hEdge1]
        exact (η.map (evalAtVertex v1 spaces.{0})).src_eq.symm
      have hTgtEq : (evalAtVertex v1 spaces.{0}).app (op ⦋0⦌) covPsh = y := hEval1
      exact pointSurjective_of_edge_eq (η.map (evalAtVertex v1 spaces.{0})) e
        hSrcEq hTgtEq hEdge1 he
  exact ⟨hEval0, hEval1, η, hPtSurjAll,
    isEffectiveEpimorphism_functorSpaces_of_pointSurjective η hPtSurjAll⟩

/-- **`PointSurjective` and nonconstant presheaf witness (Milestones 2 & 3)**:
1. `mapπ₀ p : π₀(E(ℤ/2)) → π₀(B(ℤ/2))` is surjective, so `PointSurjective (spacesEdge p)` holds.
2. The nonconstant presheaf `coveringPresheaf : Δ[1] ⟶ spaces.{0}` classifying `spacesEdge p`
   evaluates to `E(ℤ/2)` at vertex `0` and `B(ℤ/2)` at vertex `1` (two distinct vertices of
   `spaces.{0}`).
3. The nonconstant natural transformation `const(E(ℤ/2)) ⟶ coveringPresheaf` in
   `functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}` evaluates to `𝟙 E(ℤ/2)` at vertex `0`
   and `spacesEdge p` at vertex `1`, is pointwise `PointSurjective` at every vertex of `Δ[1]`,
   and is therefore an effective epimorphism in `functorSimplicialSet Δ[1] spaces.{0}` (via
   `isEffectiveEpimorphism_functorSpaces_of_pointSurjective`). -/
theorem covering_presheaf_pointwise_effectiveEpimorphism :
    let v0 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v1 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let egV : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of EG)
    let bgV : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of BG)
    let constEGMap : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
      curry (SSet.const egV : (Δ[1] : SSet.{1}) ⊗ Δ[0] ⟶ spaces.{0})
    let covPshMap : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
      curry (fst (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ≫
        SSet.yonedaEquiv.symm (spacesEdge p).edge)
    let constEG : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}) _⦋0⦌ :=
      SSet.yonedaEquiv constEGMap
    let covPsh : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}) _⦋0⦌ :=
      SSet.yonedaEquiv covPshMap
    Function.Surjective (mapπ₀ p) ∧
    PointSurjective (spacesEdge p) ∧
    (evalAtVertex v0 spaces.{0}).app (op ⦋0⦌) covPsh = egV ∧
    (evalAtVertex v1 spaces.{0}).app (op ⦋0⦌) covPsh = bgV ∧
    ∃ (η : Edge constEG covPsh),
      (∀ s : (Δ[1] : SSet.{1}) _⦋0⦌, PointSurjective (η.map (evalAtVertex s spaces.{0}))) ∧
      IsEffectiveEpimorphism η := by
  have hSurjP : Function.Surjective (mapπ₀ p) := by
    intro y
    obtain ⟨v, rfl⟩ := π₀.mk_surjective y
    refine ⟨π₀.mk (nerveVertex (⟨0⟩ : EGCat)), ?_⟩
    rw [mapπ₀_mk]
    congr 1
    exact ComposableArrows.ext₀ (Subsingleton.elim (α := G) _ _)
  have hPtSurjP : PointSurjective (spacesEdge p) := (pointSurjective_spacesEdge_iff p).2 hSurjP
  exact ⟨hSurjP, hPtSurjP, presheafEdge_of_pointSurjective (spacesEdge p) hPtSurjP⟩

end

end HigherToposTheory.Examples.OriginalHemisphereLongExactSequence
