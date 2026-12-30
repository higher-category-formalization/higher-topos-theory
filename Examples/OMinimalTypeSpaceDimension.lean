module

public import HigherToposTheory.Chapter7.OMinimalTypeSpaceDimension
public import HigherToposTheory.Chapter7.UnaryOMinimalTypeSpace
public import Mathlib.ModelTheory.Skolem

/-!
# Moving example: Complete n-type spaces of DLO (HTT Example 7.2.4.21)

Proves that the theory `Language.order.dlo` of dense linear orders without endpoints is an
o-minimal theory (`IsOMinimalTheory`) via downward Löwenheim–Skolem and ultrahomogeneity of
countable DLOs (`Language.order.isFraisseLimit_of_countable_nonempty_dlo`).

Instantiates `isHeytingSpace_completeType_of_isOMinimalTheory` and
`hasHeytingDimLE_completeType_fin_of_isOMinimalTheory` to obtain:
1. For every `n : ℕ`, `(Language.order.dlo).CompleteType (Fin n)` with `FormulaLoci.coarseTypes`
   is a Heyting space of Heyting dimension at most `n`.
2. For `n = 2`, the Heyting dimension is strictly positive (not `≤ 0`), witnessed by the
   uniformly open formula `x₀ < x₁` whose locus in `ℚ²` is open and not closed.
-/

@[expose] public section

open Set Topology TopologicalSpace FirstOrder Language Language.Theory HigherToposTheory
open HigherToposTheory.OMinimal HigherToposTheory.FormulaLoci
open HigherToposTheory.OrderedFrontierRank HigherToposTheory.UnaryOMinimalTransfer
open scoped FirstOrder Cardinal

namespace HigherToposTheory.Examples.OMinimalTypeSpaceDimension

/-- Any two elements of a DLO lying on the same side of every element of a finite parameter tuple
realize the same `Language.order`-formulas over those parameters. -/
private theorem dlo_realize_iff_of_same_cut {M : Type*} [Language.order.Structure M]
    [LinearOrder M] [Language.order.OrderedStructure M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    {p : ℕ} (params : Fin p → M) (φ : Language.order.Formula (Fin p ⊕ Unit))
    {x y : M}
    (hcut : ∀ i : Fin p, (params i < x ↔ params i < y) ∧ (x < params i ↔ y < params i)) :
    φ.Realize (Sum.elim params (fun _ ↦ x)) ↔ φ.Realize (Sum.elim params (fun _ ↦ y)) := by
  classical
  -- If `x` equals some parameter `params i₀`, then `hcut i₀` forces `y = x`.
  by_cases hxp : ∃ i : Fin p, params i = x
  · obtain ⟨i, hi⟩ := hxp
    have hxy : x = y := by
      have h1 : ¬ (params i < y) := (hcut i).1.not.mp (by rw [hi]; exact lt_irrefl _)
      have h2 : ¬ (y < params i) := (hcut i).2.not.mp (by rw [hi]; exact lt_irrefl _)
      rw [← hi]
      exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hxy; rfl
  push Not at hxp
  have hyp : ∀ i : Fin p, params i ≠ y := fun i hi ↦ by
    rcases lt_or_gt_of_ne (hxp i) with hlt | hgt
    · exact lt_irrefl y (hi ▸ (hcut i).1.mp hlt)
    · exact lt_irrefl y (hi ▸ (hcut i).2.mp hgt)
  -- Downward Löwenheim–Skolem: pick a countable elementary substructure `N ≼ M` containing
  -- `x`, `y`, and all parameters `params i`.
  let s : Set M := insert x (insert y (Set.range params))
  have hs_fin : s.Finite := ((Set.finite_range params).insert y).insert x
  have : Infinite M := by
    apply Infinite.of_not_fintype
    intro hfin
    obtain ⟨m⟩ := ‹Nonempty M›
    have hne : (Finset.univ : Finset M).Nonempty := ⟨m, Finset.mem_univ m⟩
    obtain ⟨g, hg⟩ := exists_gt (Finset.univ.max' hne)
    exact not_lt_of_ge (Finset.le_max' _ g (Finset.mem_univ g)) hg
  have h1 : (ℵ₀ : Cardinal.{0}) ≤ ℵ₀ := le_rfl
  have hs_card : Cardinal.lift.{0} #s ≤ Cardinal.lift.{_} (ℵ₀ : Cardinal.{0}) := by
    have hlt : #s < ℵ₀ := Cardinal.lt_aleph0_iff_finite.mpr hs_fin.to_subtype
    exact le_of_lt (by rw [Cardinal.lift_uzero, Cardinal.lift_aleph0]; exact hlt)
  have hL_card : Cardinal.lift.{0} Language.order.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
    have : IsEmpty (Σ n, Language.order.Functions n) := ⟨fun ⟨_, f⟩ ↦ f.elim⟩
    have : Finite (Σ n, Language.order.Functions n) := inferInstance
    have : Finite (Σ n, Language.order.Relations n) := inferInstance
    have hlt : Language.order.card < ℵ₀ := by
      unfold Language.card
      exact Cardinal.add_lt_aleph0 (Cardinal.lt_aleph0_of_finite _) (Cardinal.lt_aleph0_of_finite _)
    exact le_of_lt (by rw [Cardinal.lift_uzero, Cardinal.lift_uzero]; exact hlt)
  have hM_ge : Cardinal.lift.{_} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #M := by
    simp [Cardinal.aleph0_le_mk]
  obtain ⟨N, hsN, hN_card⟩ :=
    Language.exists_elementarySubstructure_card_eq (L := Language.order) (M := M) s ℵ₀
      h1 hs_card hL_card hM_ge
  let : Countable N := Cardinal.mk_le_aleph0_iff.mp
    (Cardinal.lift_le.mp (by rw [hN_card]; simp))
  let : Nonempty N := ⟨⟨x, hsN (Set.mem_insert _ _)⟩⟩
  let : N ⊨ Language.order.dlo := N.theory_model
  let xN : N := ⟨x, hsN (Set.mem_insert _ _)⟩
  let yN : N := ⟨y, hsN (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let paramsN : Fin p → N := fun i ↦ ⟨params i, hsN (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_range_self i)))⟩
  -- Finite substructure `S ⊆ N` with carrier `{xN} ∪ range paramsN`.
  let A : Set N := insert xN (Set.range paramsN)
  let S : Language.order.Substructure N :=
    { carrier := A
      fun_mem := fun {_} f _ _ ↦ f.elim }
  have hS_fg : S.FG := by
    refine ⟨insert xN (Finset.univ.image paramsN), ?_⟩
    apply le_antisymm
    · rw [Language.Substructure.closure_le]
      intro a ha
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] at ha
      exact ha
    · intro a ha
      apply Language.Substructure.subset_closure
      change a ∈ insert xN (Set.range paramsN) at ha
      simpa only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] using ha
  -- Build the `Language.order`-embedding `f : S ↪[Language.order] N` fixing `paramsN` and sending `xN ↦ yN`.
  let fFun : S → N := fun a ↦ if a.1 = xN then yN else a.1
  have hf_val : ∀ a : S, (fFun a : M) = if (a.1 : M) = x then y else (a.1 : M) := by
    intro a
    dsimp only [fFun]
    by_cases h1 : a.1 = xN
    · have h2 : (a.1 : M) = x := congrArg Subtype.val h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : (a.1 : M) ≠ x := fun hc ↦ h1 (Subtype.ext hc)
      rw [ite_eq_right h1, ite_eq_right h2]
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    have hval : (fFun a : M) = (fFun b : M) := congrArg Subtype.val hab
    rw [hf_val, hf_val] at hval
    have ha_mem : (a.1 : M) = x ∨ ∃ i, params i = (a.1 : M) := by
      rcases a.2 with h | ⟨i, hi⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ⟨i, congrArg Subtype.val hi⟩
    have hb_mem : (b.1 : M) = x ∨ ∃ i, params i = (b.1 : M) := by
      rcases b.2 with h | ⟨i, hi⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ⟨i, congrArg Subtype.val hi⟩
    apply Subtype.ext; apply Subtype.ext
    rcases ha_mem with ha | ⟨ia, hia⟩ <;> rcases hb_mem with hb | ⟨ib, hib⟩
    · exact ha.trans hb.symm
    · exfalso
      simp only [ha, ↓reduceIte, ← hib, hxp ib] at hval
      exact hyp ib hval.symm
    · exfalso
      simp only [hb, ↓reduceIte, ← hia, hxp ia] at hval
      exact hyp ia hval
    · simp only [← hia, ← hib, hxp ia, hxp ib, ↓reduceIte] at hval
      rw [← hia, ← hib, hval]
  have hf_le : ∀ a b : S, ((a.1 : M) ≤ (b.1 : M)) ↔ ((fFun a : M) ≤ (fFun b : M)) := by
    intro a b
    rw [hf_val, hf_val]
    have ha_mem : (a.1 : M) = x ∨ ∃ i, params i = (a.1 : M) := by
      rcases a.2 with h | ⟨i, hi⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ⟨i, congrArg Subtype.val hi⟩
    have hb_mem : (b.1 : M) = x ∨ ∃ i, params i = (b.1 : M) := by
      rcases b.2 with h | ⟨i, hi⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ⟨i, congrArg Subtype.val hi⟩
    rcases ha_mem with ha | ⟨ia, hia⟩ <;> rcases hb_mem with hb | ⟨ib, hib⟩
    · simp [ha, hb]
    · simp only [ha, ← hib, hxp ib, ↓reduceIte]
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
      simp only [(hcut ib).2, Ne.symm (hxp ib), Ne.symm (hyp ib), or_false]
    · simp only [hb, ← hia, hxp ia, ↓reduceIte]
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
      simp only [(hcut ia).1, hxp ia, hyp ia, or_false]
    · simp only [← hia, ← hib, hxp ia, hxp ib, ↓reduceIte]
  let f : S ↪[Language.order] N :=
    { toFun := fFun
      inj' := hf_inj
      map_fun' := fun {_} fn _ ↦ fn.elim
      map_rel' := fun {_} r v ↦ by
        cases r
        have hrelS : Language.Structure.RelMap (L := Language.order) (M := S)
            Language.orderRel.le v ↔ ((v 0).1 : M) ≤ ((v 1).1 : M) := by
          change Language.Structure.RelMap (L := Language.order) (M := M)
            Language.orderRel.le (fun i ↦ ((v i).1 : M)) ↔ _
          exact Language.OrderedStructure.relMap_leSymb _
        have hrelN : Language.Structure.RelMap (L := Language.order) (M := N)
            Language.orderRel.le (fFun ∘ v) ↔ (fFun (v 0) : M) ≤ (fFun (v 1) : M) := by
          change Language.Structure.RelMap (L := Language.order) (M := M)
            Language.orderRel.le (fun i ↦ (fFun (v i) : M)) ↔ _
          exact Language.OrderedStructure.relMap_leSymb _
        rw [hrelS, hrelN]
        exact (hf_le (v 0) (v 1)).symm }
  -- Apply ultrahomogeneity of the countable DLO `N`!
  have hhomog := (FirstOrder.Language.isFraisseLimit_of_countable_nonempty_dlo N).ultrahomogeneous
  obtain ⟨g, hg⟩ := hhomog S hS_fg f
  have hgx : g xN = yN := by
    have h := congrFun (congrArg DFunLike.coe hg) ⟨xN, Or.inl rfl⟩
    change fFun ⟨xN, Or.inl rfl⟩ = g xN at h
    simpa [fFun] using h.symm
  have hgp : ∀ i : Fin p, g (paramsN i) = paramsN i := by
    intro i
    have h := congrFun (congrArg DFunLike.coe hg) ⟨paramsN i, Or.inr ⟨i, rfl⟩⟩
    change fFun ⟨paramsN i, Or.inr ⟨i, rfl⟩⟩ = g (paramsN i) at h
    have hne : paramsN i ≠ xN := fun hc ↦ hxp i (congrArg Subtype.val hc)
    simpa [fFun, hne] using h.symm
  have hcomp : g.toElementaryEmbedding ∘ Sum.elim paramsN (fun _ : Unit ↦ xN) =
      Sum.elim paramsN (fun _ : Unit ↦ yN) := by
    funext u; cases u with
    | inl i => exact hgp i
    | inr _ => exact hgx
  have hN_eq : φ.Realize (Sum.elim paramsN (fun _ : Unit ↦ xN)) ↔
      φ.Realize (Sum.elim paramsN (fun _ : Unit ↦ yN)) := by
    have hmap := g.toElementaryEmbedding.map_formula φ (Sum.elim paramsN (fun _ : Unit ↦ xN))
    rw [hcomp] at hmap
    exact hmap.symm
  have hMx : φ.Realize (Sum.elim params (fun _ : Unit ↦ x)) ↔
      φ.Realize (Sum.elim paramsN (fun _ : Unit ↦ xN)) := by
    have h := N.subtype.map_formula φ (Sum.elim paramsN (fun _ : Unit ↦ xN))
    have hc : N.subtype ∘ Sum.elim paramsN (fun _ : Unit ↦ xN) =
        Sum.elim params (fun _ : Unit ↦ x) := by
      funext u; cases u <;> rfl
    rwa [hc] at h
  have hMy : φ.Realize (Sum.elim params (fun _ : Unit ↦ y)) ↔
      φ.Realize (Sum.elim paramsN (fun _ : Unit ↦ yN)) := by
    have h := N.subtype.map_formula φ (Sum.elim paramsN (fun _ : Unit ↦ yN))
    have hc : N.subtype ∘ Sum.elim paramsN (fun _ : Unit ↦ yN) =
        Sum.elim params (fun _ : Unit ↦ y) := by
      funext u; cases u <;> rfl
    rwa [hc] at h
  exact hMx.trans (hN_eq.trans hMy.symm)

/-- **`Language.order.dlo` is an o-minimal theory** (at every universe level `w`). -/
theorem dlo_isOMinimalTheory :
    IsOMinimalTheory.{0, 0, w} Language.order Language.order.dlo (fun M ↦ M.is_model) := by
  classical
  intro M
  let : (M : Type _) ⊨ Language.order.dlo := M.is_model
  let : LinearOrder M := FormulaLoci.modelOrderFromDLO Language.order.dlo (fun N ↦ N.is_model) M
  let : Language.order.OrderedStructure M := by
    change @Language.order.OrderedStructure M _ (Language.order.leOfStructure M) _
    infer_instance
  let : NoBotOrder M := Language.noBotOrder_of_dlo (L := Language.order) (M := (M : Type _))
  let : NoTopOrder M := Language.noTopOrder_of_dlo (L := Language.order) (M := (M : Type _))
  let : DenselyOrdered M := Language.denselyOrdered_of_dlo (L := Language.order) (M := (M : Type _))
  let : NoMinOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_ge x⟩
  let : NoMaxOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_le x⟩
  intro s hs
  -- Extract finitely many parameters `params : Fin p → M` and a formula `φ` defining `s`.
  have hs' : (Set.univ : Set M).Definable Language.order
      { v : (Fin 0 ⊕ Unit) → M | (v ∘ Sum.inl, v (Sum.inr ())) ∈ { q : (Fin 0 → M) × M | q.2 ∈ s } } := by
    have h1 := hs.preimage_comp (fun _ : Fin 1 ↦ Sum.inr () : Fin 1 → Fin 0 ⊕ Unit)
    convert h1 using 1; ext v; simp
  obtain ⟨p, params, φ, hφ⟩ := definable_exists_paramFree_formula hs'
  let φ' : Language.order.Formula (Fin p ⊕ Unit) :=
    φ.relabel (Sum.map (Sum.elim id Fin.elim0) id)
  have hφ' : ∀ y : M, y ∈ s ↔ φ'.Realize (Sum.elim params (fun _ ↦ y)) := by
    intro y
    have h := hφ Fin.elim0 y
    simp only [Set.mem_ofPred_eq] at h
    rw [h]
    simp only [φ', Formula.realize_relabel]
    have hc : Sum.elim params (fun _ : Unit ↦ y) ∘ Sum.map (Sum.elim id Fin.elim0) id =
        Sum.elim (Sum.elim params Fin.elim0) (fun _ : Unit ↦ y) := by
      funext u; rcases u with (i | j) | u
      · rfl
      · exact Fin.elim0 j
      · rfl
    rw [hc]
  -- Sort the finite parameter set `P := image params` into `a 0 < a 1 < ... < a (k - 1)`.
  let P : Finset M := Finset.univ.image params
  let k : ℕ := P.card
  let a : Fin k ↪o M := P.orderEmbOfFin rfl
  have ha_mem : ∀ i : Fin p, ∃ j : Fin k, a j = params i := by
    intro i
    have hmem : params i ∈ (P : Set M) := Finset.mem_image_of_mem params (Finset.mem_univ i)
    rw [← Finset.range_orderEmbOfFin P rfl] at hmem
    exact hmem
  -- Define the `k` point pieces and `k + 1` open-interval pieces partitioning `M`.
  let loOpt (j : Fin (k + 1)) : Option M :=
    if h0 : j.1 = 0 then none else some (a ⟨j.1 - 1, by omega⟩)
  let hiOpt (j : Fin (k + 1)) : Option M :=
    if hlt : j.1 < k then some (a ⟨j.1, hlt⟩) else none
  let allPieces : Finset (Piece M) :=
    (Finset.univ.image fun i : Fin k ↦ Piece.point (a i)) ∪
    (Finset.univ.image fun j : Fin (k + 1) ↦ Piece.interval (loOpt j) (hiOpt j))
  -- Every piece in `allPieces` is either contained in `s` or disjoint from `s`.
  have hconst : ∀ q ∈ allPieces, ∀ x ∈ q.carrier, ∀ y ∈ q.carrier, x ∈ s ↔ y ∈ s := by
    intro q hq x hx y hy
    rcases Finset.mem_union.mp hq with hpt | hint
    · rcases Finset.mem_image.mp hpt with ⟨i, _, rfl⟩
      have hx' : x = a i := hx
      have hy' : y = a i := hy
      rw [hx', hy']
    · rcases Finset.mem_image.mp hint with ⟨j, _, rfl⟩
      rw [hφ' x, hφ' y]
      apply dlo_realize_iff_of_same_cut params φ'
      intro i
      obtain ⟨r, hr⟩ := ha_mem i
      rw [← hr]
      have hx_lo : ∀ h0 : j.1 ≠ 0, a ⟨j.1 - 1, by omega⟩ < x := by
        intro h0
        have hlo : loOpt j = some (a ⟨j.1 - 1, by omega⟩) := by simp only [loOpt, dite_eq_right h0]
        rw [hlo] at hx
        cases hhi : hiOpt j <;> rw [hhi] at hx
        · exact hx
        · exact hx.1
      have hx_hi : ∀ hlt : j.1 < k, x < a ⟨j.1, hlt⟩ := by
        intro hlt
        have hhi : hiOpt j = some (a ⟨j.1, hlt⟩) := by simp only [hiOpt, dite_eq_left hlt]
        rw [hhi] at hx
        cases hlo : loOpt j <;> rw [hlo] at hx
        · exact hx
        · exact hx.2
      have hy_lo : ∀ h0 : j.1 ≠ 0, a ⟨j.1 - 1, by omega⟩ < y := by
        intro h0
        have hlo : loOpt j = some (a ⟨j.1 - 1, by omega⟩) := by simp only [loOpt, dite_eq_right h0]
        rw [hlo] at hy
        cases hhi : hiOpt j <;> rw [hhi] at hy
        · exact hy
        · exact hy.1
      have hy_hi : ∀ hlt : j.1 < k, y < a ⟨j.1, hlt⟩ := by
        intro hlt
        have hhi : hiOpt j = some (a ⟨j.1, hlt⟩) := by simp only [hiOpt, dite_eq_left hlt]
        rw [hhi] at hy
        cases hlo : loOpt j <;> rw [hlo] at hy
        · exact hy
        · exact hy.2
      by_cases hrj : r.1 < j.1
      · have h0 : j.1 ≠ 0 := by omega
        have hle : a r ≤ a ⟨j.1 - 1, by omega⟩ := a.monotone (Fin.mk_le_mk.mpr (by omega))
        have hax : a r < x := lt_of_le_of_lt hle (hx_lo h0)
        have hay : a r < y := lt_of_le_of_lt hle (hy_lo h0)
        exact ⟨⟨fun _ ↦ hay, fun _ ↦ hax⟩,
          ⟨fun h ↦ (lt_asymm hax h).elim, fun h ↦ (lt_asymm hay h).elim⟩⟩
      · have hjlt : j.1 < k := by omega
        have hle : a ⟨j.1, hjlt⟩ ≤ a r := a.monotone (Fin.mk_le_mk.mpr (by omega))
        have hxa : x < a r := lt_of_lt_of_le (hx_hi hjlt) hle
        have hya : y < a r := lt_of_lt_of_le (hy_hi hjlt) hle
        exact ⟨⟨fun h ↦ (lt_asymm hxa h).elim, fun h ↦ (lt_asymm hya h).elim⟩,
          ⟨fun _ ↦ hya, fun _ ↦ hxa⟩⟩
  -- Every `x : M` lies in some piece of `allPieces`.
  have hcover : ∀ x : M, ∃ q ∈ allPieces, x ∈ q.carrier := by
    intro x
    by_cases hxP : x ∈ P
    · have hxP' : x ∈ (P : Set M) := hxP
      rw [← Finset.range_orderEmbOfFin P rfl] at hxP'
      obtain ⟨i, hi⟩ := hxP'
      exact ⟨Piece.point (a i),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi.symm⟩
    · let below := Finset.univ.filter fun i : Fin k ↦ a i < x
      let j : Fin (k + 1) := ⟨below.card, Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ below)⟩
      have hbelow_iff : ∀ i : Fin k, i ∈ below ↔ i.1 < j.1 := by
        intro i
        have hdown : ∀ i₁ i₂ : Fin k, i₁.1 ≤ i₂.1 → i₂ ∈ below → i₁ ∈ below := by
          intro i₁ i₂ hle h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt (a.monotone hle) (Finset.mem_filter.mp h2).2⟩
        constructor
        · intro hi
          have hsub : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1) ⊆ below :=
            fun t ht ↦ hdown t i (Finset.mem_filter.mp ht).2 hi
          have hle := Finset.card_le_card hsub
          have hcard : (Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1)).card = i.1 + 1 := by
            have hbi : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1) =
                (Finset.range (i.1 + 1)).attach.image fun t ↦ ⟨t.1, by
                  have := Finset.mem_range.mp t.2; omega⟩ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro ht; exact ⟨t.1, by omega, rfl⟩
              · rintro ⟨u, hu, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
            rw [hbi, Finset.card_image_of_injective _ (fun u v h ↦ by
              ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
          dsimp only [j]; omega
        · intro hlt
          by_contra hi
          have hsub : below ⊆ Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1) := by
            intro t ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            exact hi (hdown i t hge ht)
          have hle := Finset.card_le_card hsub
          have hcard : (Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1)).card = i.1 := by
            have hbi : Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1) =
                (Finset.range i.1).attach.image fun t ↦ ⟨t.1, by
                  have := Finset.mem_range.mp t.2; omega⟩ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro ht; exact ⟨t.1, ht, rfl⟩
              · rintro ⟨u, hu, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
            rw [hbi, Finset.card_image_of_injective _ (fun u v h ↦ by
              ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
          dsimp only [j] at hlt; omega
      refine ⟨Piece.interval (loOpt j) (hiOpt j),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
      have hlo_lt : ∀ h0 : j.1 ≠ 0, a ⟨j.1 - 1, by omega⟩ < x := fun h0 ↦
        (Finset.mem_filter.mp ((hbelow_iff ⟨j.1 - 1, by omega⟩).mpr (by dsimp; omega))).2
      have hhi_gt : ∀ hlt : j.1 < k, x < a ⟨j.1, hlt⟩ := fun hlt ↦ by
        have hnot : ¬ a ⟨j.1, hlt⟩ < x := fun hc ↦ by
          have := (hbelow_iff ⟨j.1, hlt⟩).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          dsimp at this; omega
        have hne : a ⟨j.1, hlt⟩ ≠ x := fun hc ↦
          hxP (hc ▸ Finset.orderEmbOfFin_mem P rfl ⟨j.1, hlt⟩)
        exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
      by_cases h0 : j.1 = 0 <;> by_cases hlt : j.1 < k
      · simp only [loOpt, hiOpt, dite_eq_left h0, dite_eq_left hlt, Piece.carrier, Set.mem_Iio]
        exact hhi_gt hlt
      · simp only [loOpt, hiOpt, dite_eq_left h0, dite_eq_right hlt, Piece.carrier, Set.mem_univ]
      · simp only [loOpt, hiOpt, dite_eq_right h0, dite_eq_left hlt, Piece.carrier, Set.mem_Ioo]
        exact ⟨hlo_lt h0, hhi_gt hlt⟩
      · simp only [loOpt, hiOpt, dite_eq_right h0, dite_eq_right hlt, Piece.carrier, Set.mem_Ioi]
        exact hlo_lt h0
  refine ⟨allPieces.filter fun q ↦ q.carrier ⊆ s, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
  constructor
  · intro hx
    obtain ⟨q, hq, hxq⟩ := hcover x
    exact ⟨q, ⟨hq, fun y hy ↦ (hconst q hq x hxq y hy).mp hx⟩, hxq⟩
  · rintro ⟨q, ⟨_, hsub⟩, hxq⟩
    exact hsub hxq

/-- For every `n : ℕ`, the space of complete `n`-types of `Language.order.dlo` equipped with the
coarse topology is a Heyting space. -/
theorem dlo_completeType_isHeytingSpace (n : ℕ) :
    let := FormulaLoci.coarseTypes Language.order.dlo (fun M ↦ M.is_model) (α := Fin n)
    HigherToposTheory.IsHeytingSpace (Language.order.dlo.CompleteType (Fin n)) :=
  isHeytingSpace_completeType_of_isOMinimalTheory dlo_isOMinimalTheory

/-- For every `n : ℕ`, the space of complete `n`-types of `Language.order.dlo` equipped with the
coarse topology has Heyting dimension at most `n`. -/
theorem dlo_completeType_dimLE (n : ℕ) :
    let := FormulaLoci.coarseTypes Language.order.dlo (fun M ↦ M.is_model) (α := Fin n)
    HigherToposTheory.HasHeytingDimLE (Language.order.dlo.CompleteType (Fin n))
      ((n : Ordinal.{0}) : WithBot Ordinal) :=
  hasHeytingDimLE_completeType_fin_of_isOMinimalTheory n dlo_isOMinimalTheory

/-- Moving witness: the complete 2-type space of `Language.order.dlo` does NOT have Heyting
dimension `≤ 0`, witnessed by the uniformly open formula `x₀ < x₁` whose locus in `ℚ²` is open
and not closed. -/
theorem dlo_completeType_fin2_not_dimZero :
    let := FormulaLoci.coarseTypes Language.order.dlo (fun M ↦ M.is_model) (α := Fin 2)
    ¬ HigherToposTheory.HasHeytingDimLE (Language.order.dlo.CompleteType (Fin 2))
      ((0 : Ordinal.{0}) : WithBot Ordinal) := by
  dsimp only
  intro h0
  let φ : Language.order.Formula (Fin 2) := FormulaLoci.atomLt 0 1
  have hφ_open : ∀ M : FormulaLoci.Models.{0, 0, 0} Language.order.dlo,
      (FormulaLoci.orderedTupleTop Language.order.dlo (fun N ↦ N.is_model) M).IsOpen
        (FormulaLoci.locus Language.order.dlo φ M) := by
    intro M
    let : (M : Type _) ⊨ Language.order.dlo := M.is_model
    let : LinearOrder M := FormulaLoci.modelOrderFromDLO Language.order.dlo (fun N ↦ N.is_model) M
    let : Language.order.OrderedStructure M := by
      change @Language.order.OrderedStructure M _ (Language.order.leOfStructure M) _
      infer_instance
    let : TopologicalSpace M := Preorder.topology M
    let : OrderTopology M := ⟨rfl⟩
    change IsOpen { x : Fin 2 → M | φ.Realize x }
    have hEq : { x : Fin 2 → M | φ.Realize x } = { x : Fin 2 → M | x 0 < x 1 } := by
      ext x; exact FormulaLoci.realize_atomLt 0 1 x
    rw [hEq]
    exact isOpen_lt (continuous_apply 0) (continuous_apply 1)
  have hclosed_all := (FormulaLoci.dimZero_iff_all_open_formula_loci_closed
    Language.order.dlo (FormulaLoci.orderedTupleTop Language.order.dlo (fun N ↦ N.is_model))).mp
    h0 φ hφ_open
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  let : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  let : ℚ ⊨ Language.order.dlo := Language.model_dlo
  let Q : FormulaLoci.Models.{0, 0, 0} Language.order.dlo :=
    FirstOrder.Language.Theory.ModelType.of Language.order.dlo ℚ
  have hclosedQ := hclosed_all Q
  let : (Q : Type) ⊨ Language.order.dlo := Q.is_model
  let : LinearOrder Q := FormulaLoci.modelOrderFromDLO Language.order.dlo (fun N ↦ N.is_model) Q
  let : Language.order.OrderedStructure Q := by
    change @Language.order.OrderedStructure Q _ (Language.order.leOfStructure Q) _
    infer_instance
  let : NoBotOrder Q := Language.noBotOrder_of_dlo (L := Language.order) (M := (Q : Type))
  let : NoTopOrder Q := Language.noTopOrder_of_dlo (L := Language.order) (M := (Q : Type))
  let : DenselyOrdered Q := Language.denselyOrdered_of_dlo (L := Language.order) (M := (Q : Type))
  let : NoMinOrder Q := ⟨fun x ↦ by simpa only [not_le] using exists_not_ge x⟩
  let : NoMaxOrder Q := ⟨fun x ↦ by simpa only [not_le] using exists_not_le x⟩
  let : TopologicalSpace Q := Preorder.topology Q
  let : OrderTopology Q := ⟨rfl⟩
  have hEqQ : FormulaLoci.locus Language.order.dlo φ Q = { x : Fin 2 → Q | x 0 < x 1 } := by
    ext x
    change φ.Realize x ↔ x 0 < x 1
    exact FormulaLoci.realize_atomLt 0 1 x
  -- Any diagonal point `(q₀, q₀)` lies in the closure of `{(x₀, x₁) | x₀ < x₁}` but not in it.
  let q₀ : Q := (0 : ℚ)
  have h00_not : (fun _ : Fin 2 ↦ q₀) ∉ FormulaLoci.locus Language.order.dlo φ Q := by
    rw [hEqQ]; exact lt_irrefl q₀
  have h00_cl : (fun _ : Fin 2 ↦ q₀) ∈ closure (FormulaLoci.locus Language.order.dlo φ Q) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi] at hU
    obtain ⟨I, _, t, ht, hsub⟩ := Filter.mem_pi.mp hU
    have ht1 : t 1 ∈ 𝓝 q₀ := ht 1
    obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht1
    obtain ⟨ε, hε0, hεb⟩ := exists_between hb
    let x : Fin 2 → Q := ![q₀, ε]
    have hxU : x ∈ U := hsub fun i _ ↦ by
      fin_cases i
      · exact mem_of_mem_nhds (ht 0)
      · exact hab ⟨ha.trans hε0, hεb⟩
    have hxL : x ∈ FormulaLoci.locus Language.order.dlo φ Q := by
      rw [hEqQ]; exact hε0
    exact ⟨x, hxU, hxL⟩
  exact h00_not (hclosedQ.closure_eq ▸ h00_cl)

end HigherToposTheory.Examples.OMinimalTypeSpaceDimension
