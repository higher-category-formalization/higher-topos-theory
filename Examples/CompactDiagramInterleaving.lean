module

import HigherToposTheory.Chapter5.CompactDiagramInterleaving
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.FilteredPosets
import LeanFormalizations.Quasicategories.FilteredVertexCones
import Mathlib.Basic.Real.Basic

/-! The real line is the union of its countable subsets closed under `x ↦ x + 1`, and also of its
countable subsets closed under `x ↦ 2 * x`. Countable sets are `ℵ₁`-compact in the poset of all
subsets, so HTT Lemma 5.5.4.13 interleaves the two presentations. An alternating sequence of
translation-closed and doubling-closed sets has a union that is closed under both maps, hence every
countable set of reals lies in a countable set closed under both. -/

open CategoryTheory Limits Opposite SSet Simplicial MorphismProperty
open LeanFormalizations.Quasicategories hiding IsKappaFiltered IsFiltered
open scoped Cardinal

namespace HigherToposTheory.Examples.CompactDiagramInterleaving

noncomputable section

/-! ### Undercategories in the nerve of a poset -/

section Poset

variable {P : Type} [PartialOrder P]

private abbrev underProj (x : (nerve P) _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{0}) ⟶ nerve P)

private theorem eval_const (x : (nerve P) _⦋0⦌) (k : (Δ[0] : SSet.{0}) _⦋0⦌) :
    posetNerveEval (SSet.const x : (Δ[0] : SSet.{0}) ⟶ nerve P) k = nerveEquiv x := rfl

private theorem le_eval_comp_underProj (x : (nerve P) _⦋0⦌) {T : SSet.{0}}
    (g : T ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{0}) ⟶ nerve P)) (t : T _⦋0⦌) :
    nerveEquiv x ≤ posetNerveEval (g ≫ underProj x) t := by
  let f := simplicialUndercategoryHomEquiv _ T g
  have h := (nervePosetJoinHomEquiv _ _ P f.val).2 (stdSimplex.obj₀Equiv.symm 0) t
  change posetNerveEval (simplicialJoinInl _ T ≫ f.val) _ ≤
    posetNerveEval (simplicialJoinInr _ T ≫ f.val) t at h
  rwa [f.2, ← simplicialUndercategoryProjection_homEquiv] at h

private theorem exists_lift_underProj (x : (nerve P) _⦋0⦌) {T : SSet.{0}} (f : T ⟶ nerve P)
    (h : ∀ t, nerveEquiv x ≤ posetNerveEval f t) : ∃ g, g ≫ underProj x = f := by
  let j := (nervePosetJoinHomEquiv Δ[0] T P).symm ⟨(SSet.const x, f), fun _ t ↦ h t⟩
  refine ⟨(simplicialUndercategoryHomEquiv _ T).symm ⟨j, nervePosetJoinHomEquiv_symm_inl _⟩, ?_⟩
  rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  exact nervePosetJoinHomEquiv_symm_inr _

private instance (x : (nerve P) _⦋0⦌) : Mono (underProj x) where
  right_cancellation g g' h := by
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    apply nerve_poset_join_hom_ext
    · exact (simplicialUndercategoryHomEquiv _ _ g).2.trans
        (simplicialUndercategoryHomEquiv _ _ g').2.symm
    · rwa [← simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryProjection_homEquiv]

/-- The part of a filtered diagram that lies above `x` is empty or weakly contractible. -/
private theorem isWeaklyContractible_above {J W : SSet.{0}} (hJ : IsFiltered J)
    (q : J ⟶ nerve P) (x : (nerve P) _⦋0⦌) {i : W ⟶ J}
    {r : W ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{0}) ⟶ nerve P)}
    (sq : IsPullback r i (underProj x) q) (w : W _⦋0⦌) : IsWeaklyContractible W := by
  refine isWeaklyContractible_of_extend_simplicialRightCone fun K hK f ↦ ?_
  by_cases hk : IsEmpty (K _⦋0⦌)
  · refine ⟨SSet.const w, SSet.hom_ext fun d ↦ ?_⟩
    apply ConcreteCategory.hom_ext
    intro z
    exact (hk.false (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op z)).elim
  obtain ⟨k₀⟩ := not_isEmpty_iff.1 hk
  obtain ⟨g, hg⟩ := ((isFiltered_iff J).1 hJ).2 hK (f ≫ i)
  have hbase (k : K _⦋0⦌) :
      nerveEquiv x ≤ posetNerveEval (simplicialRightConeDiagram.app K ≫ g ≫ q) k := by
    rw [← Category.assoc, hg, Category.assoc, ← sq.w, ← Category.assoc]
    exact le_eval_comp_underProj x (f ≫ r) k
  have hcone (z : (simplicialRightCone K) _⦋0⦌) : nerveEquiv x ≤ posetNerveEval (g ≫ q) z := by
    rcases simplicialJoin_vertex_mem_range K Δ[0] z with ⟨k, rfl⟩ | ⟨l, rfl⟩
    · exact hbase k
    · exact (hbase k₀).trans ((nervePosetJoinHomEquiv K Δ[0] P (g ≫ q)).2 k₀ l)
  obtain ⟨g', hg'⟩ := exists_lift_underProj x (g ≫ q) hcone
  refine ⟨sq.lift g' g hg', sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, ← cancel_mono (underProj x), Category.assoc, hg',
      Category.assoc, sq.w, ← Category.assoc, hg, Category.assoc]
  · rw [Category.assoc, sq.lift_snd, hg]

end Poset

/-! ### Countable sets are compact -/

variable (X : Type)

private abbrev subsets : SSet.{0} := nerve (Set X)

private theorem hasFilteredColimits {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{0, 0, 0} (subsets X) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit _ p := hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) _ p

variable {X}

private abbrev vertex (S : Set X) : (subsets X) _⦋0⦌ := nerveEquiv.symm S

private theorem isRegular_aleph_one : (ℵ₁ : Cardinal.{0}).IsRegular := Cardinal.isRegular_aleph_one

private theorem hasCardinalLT_aleph_one {S : Type} [Countable S] :
    HasCardinalLT S (ℵ₁ : Cardinal.{0}) := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact (Cardinal.mk_le_aleph0_iff.2 inferInstance).trans_lt Cardinal.aleph0_lt_aleph_one

private theorem countable_of_hasCardinalLT {S : Type} (hS : HasCardinalLT S (ℵ₁ : Cardinal.{0})) :
    Countable S := by
  rw [hasCardinalLT_iff_cardinal_mk_lt] at hS
  exact Cardinal.mk_le_aleph0_iff.1 (Cardinal.lt_aleph_one_iff.1 hS)

private theorem isKappaCompactObject_of_countable {S : Set X} (hS : S.Countable) :
    IsKappaCompactObject.{0, 0, 0} ℵ₁ (vertex S) := by
  refine (isKappaCompactObject_iff_geometric _).2 ⟨hasFilteredColimits X isRegular_aleph_one, ?_⟩
  intro K _ hK c hc
  have : Countable S := hS
  let : K.Quasicategory := hK.1
  have hLUB := (isColimitDiagram_nerve_iff c).1 hc
  -- A countable set below the union of a filtered diagram lies in one of its terms.
  have stage (h : S ≤ rightConeApex c) :
      ∃ k, S ≤ posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k := by
    have hmem (s : S) : ∃ k, s.val ∈ posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k := by
      have h₁ : s.val ∈ sSup (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c))) :=
        (hLUB.unique (isLUB_sSup _)) ▸ h s.2
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h₁
      exact ⟨k, hk⟩
    choose k hk using hmem
    obtain ⟨l, hl⟩ := ((isKappaFiltered_iff_shared _ _).1 hK).exists_commonTarget
      hasCardinalLT_aleph_one k
    refine ⟨l, fun s hs ↦ ?_⟩
    obtain ⟨e⟩ := hl ⟨s, hs⟩
    exact leOfHom (nerve.homEquiv (e.map (simplicialRightConeDiagram.app K ≫ c))) (hk ⟨s, hs⟩)
  let q := pullback.snd (underProj (vertex S)) c
  have sqU : IsPullback _ q (underProj (vertex S)) c := IsPullback.of_hasPullback _ _
  have sqV := (IsPullback.of_hasPullback q (simplicialRightConeDiagram.app K)).paste_horiz sqU
  by_cases hU : IsEmpty ((pullback (underProj (vertex S)) c) _⦋0⦌)
  · -- No stage lies above `S`, so both sides are empty.
    have empty (d : SimplexCategoryᵒᵖ) : IsEmpty ((pullback (underProj (vertex S)) c).obj d) :=
      ⟨fun z ↦ hU.false ((pullback (underProj (vertex S)) c).map
        (SimplexCategory.const ⦋0⦌ d.unop 0).op z)⟩
    have : IsIso (pullback.fst q (simplicialRightConeDiagram.app K)) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨fun a ↦ ?_, ?_⟩
      · exact ((empty d).false ((pullback.fst q (simplicialRightConeDiagram.app K)).app d a)).elim
      · exact fun z ↦ ((empty d).false z).elim
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · -- Otherwise both sides are filtered.
    obtain ⟨z⟩ := not_isEmpty_iff.1 hU
    have hz : S ≤ posetNerveEval c (q.app (op ⦋0⦌) z) := by
      have h := le_eval_comp_underProj (vertex S) (pullback.fst (underProj (vertex S)) c) z
      rw [sqU.w] at h
      exact h
    have hle : S ≤ rightConeApex c := by
      refine hz.trans ?_
      generalize q.app (op ⦋0⦌) z = t
      rcases simplicialJoin_vertex_mem_range K Δ[0] t with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · exact hLUB.1 ⟨k, rfl⟩
      · obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
        rw [Fin.eq_zero m]
        exact le_rfl
    obtain ⟨k, hk⟩ := stage hle
    obtain ⟨t, ht⟩ := exists_lift_underProj (vertex S)
      ((SSet.const k : (Δ[0] : SSet.{0}) ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ c) fun _ ↦ by
        rw [SSet.const_comp]
        exact hk
    have hpoint : IsFiltered (Δ[0] : SSet.{0}) :=
      ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      (isWeaklyContractible_above (hK.of_le Cardinal.isRegular_aleph0
        Cardinal.aleph0_lt_aleph_one.le) _ _ sqV (SSet.yonedaEquiv (sqV.lift t _ ht)))
      (isWeaklyContractible_above (isKappaFiltered_simplicialJoin K hpoint) _ _ sqU z)

/-! ### Two presentations by closed countable sets -/

/-- The countable subsets of `X` closed under `f`. -/
private abbrev Closed (f : X → X) : Type := {S : Set X // S.Countable ∧ Set.MapsTo f S S}

private theorem exists_closed_superset (f : X → X) {S : Set X} (hS : S.Countable) :
    ∃ T : Closed f, S ⊆ T.val := by
  refine ⟨⟨⋃ n : ℕ, f^[n] '' S, Set.countable_iUnion fun n ↦ hS.image _, ?_⟩,
    fun x hx ↦ Set.mem_iUnion.2 ⟨0, x, hx, rfl⟩⟩
  intro x hx
  obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨n + 1, y, hy, Function.iterate_succ_apply' f n y⟩

private theorem isKappaFiltered_closed (f : X → X) :
    IsKappaFiltered (nerve (Closed f)) (ℵ₁ : Cardinal.{0}) := by
  refine (HigherToposTheory.isKappaFiltered_nerve_iff (A := Closed f) isRegular_aleph_one).2
    fun U hU ↦ ?_
  have hU' : Countable U := countable_of_hasCardinalLT hU
  refine ⟨⟨⋃ S : U, S.val.val, Set.countable_iUnion fun S ↦ S.val.2.1, fun x hx ↦ ?_⟩,
    fun S hS x hx ↦ Set.mem_iUnion.2 ⟨⟨S, hS⟩, hx⟩⟩
  obtain ⟨S, hS⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨S, S.val.2.2 hS⟩

private def inclusion (f : X → X) : nerve (Closed f) ⟶ subsets X :=
  nerveMap (show Monotone (Subtype.val : Closed f → Set X) from fun _ _ h ↦ h).functor

/-- The diagram of closed countable sets, with values in the compact objects. -/
private def diagram (f : X → X) :
    nerve (Closed f) ⟶ (kappaCompactObjects.{0, 0, 0} (subsets X) ℵ₁ : SSet.{0}) :=
  Subcomplex.lift (inclusion f) (by
    rintro d _ ⟨z, rfl⟩
    refine (mem_kappaCompactObjects_obj _).2 fun a ↦ ?_
    have h : (subsets X).map a.op ((inclusion f).app d z) = vertex (z.obj (a.toOrderHom 0)).val :=
      ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (by subsingleton)
    rw [h]
    exact isKappaCompactObject_of_countable (z.obj (a.toOrderHom 0)).2.1)

private theorem diagram_ι (f : X → X) :
    diagram f ≫ (kappaCompactObjects.{0, 0, 0} (subsets X) ℵ₁).ι = inclusion f :=
  Subcomplex.lift_ι _ _

/-- The apex of a colimit of sets is their union. -/
private theorem colimitConeApex_eq {K : SSet.{0}} {p : K ⟶ subsets X}
    {d : simplicialRightCone K ⟶ subsets X} (hd : simplicialRightConeDiagram.app _ ≫ d = p)
    (hc : IsColimitDiagram d) : nerveEquiv (colimitConeApex d) = ⋃ k, posetNerveEval p k := by
  have h₀ : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.objEquiv.injective
    ext t
    fin_cases t
    rfl
  have h : nerveEquiv (colimitConeApex d) = rightConeApex d :=
    congrArg (fun l ↦ nerveEquiv (d.app _ ((simplicialJoinInr K Δ[0]).app _ l))) h₀
  rw [h, ← hd]
  exact ((isColimitDiagram_nerve_iff d).1 hc).unique (isLUB_iSup (f := posetNerveEval _))

private theorem iUnion_eval_restriction {f : X → X} (T : Set (Closed f)) :
    ⋃ k, posetNerveEval (nerveSubsetInclusion T ≫ inclusion f) k = ⋃ S ∈ T, S.val := by
  have h (S : T) : posetNerveEval (nerveSubsetInclusion T ≫ inclusion f) (nerveEquiv.symm S) =
      S.val.val := congrArg Subtype.val
    (nerveSubsetInclusion_app_obj T (d := op ⦋0⦌) (nerveEquiv.symm S) (0 : Fin 1))
  rw [Set.biUnion_eq_iUnion, ← Set.iUnion_congr h]
  exact (nerveEquiv (C := T)).symm.surjective.iUnion_comp
    (fun k ↦ posetNerveEval (nerveSubsetInclusion T ≫ inclusion f) k) |>.symm

private theorem iUnion_eval_inclusion (f : X → X) :
    ⋃ k, posetNerveEval (inclusion f) k = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨T, hT⟩ := exists_closed_superset f (Set.countable_singleton x)
  exact Set.mem_iUnion.2 ⟨nerveEquiv.symm T, hT rfl⟩

/-- Countable families of `f`-closed and of `g`-closed countable sets can be enlarged to countable
families with the same union. -/
theorem exists_families_with_equal_union (f g : X → X) (S₀ : Set (Closed f)) (S₁ : Set (Closed g))
    (hS₀ : S₀.Countable) (hS₁ : S₁.Countable) :
    ∃ (T₀ : Set (Closed f)) (T₁ : Set (Closed g)), S₀ ⊆ T₀ ∧ S₁ ⊆ T₁ ∧
      T₀.Countable ∧ T₁.Countable ∧ ⋃ S ∈ T₀, S.val = ⋃ S ∈ T₁, S.val := by
  have hC := hasFilteredColimits X Cardinal.isRegular_aleph0
  have : Countable S₀ := hS₀
  have : Countable S₁ := hS₁
  obtain ⟨c₀, hb₀, hc₀⟩ := hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) _
    (inclusion f)
  obtain ⟨c₁, hb₁, hc₁⟩ := hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) _
    (inclusion g)
  have e : colimitConeApex c₀ = colimitConeApex c₁ := nerveEquiv.injective
    (((colimitConeApex_eq hb₀ hc₀).trans (iUnion_eval_inclusion f)).trans
      ((colimitConeApex_eq hb₁ hc₁).trans (iUnion_eval_inclusion g)).symm)
  obtain ⟨T₀, T₁, h₀, h₁, hT₀, hT₁, -, -, ⟨d₀, hd₀, hdc₀⟩, ⟨d₁, hd₁, hdc₁⟩, h⟩ :=
    exists_small_filtered_subsets_of_iso_colimitConeApex.{0, 0, 0} hC Cardinal.aleph0_lt_aleph_one
      (isKappaFiltered_closed f) (isKappaFiltered_closed g) (diagram f) (diagram g)
      (hb₀.trans (diagram_ι f).symm) (hb₁.trans (diagram_ι g).symm) hc₀ hc₁
      ⟨eqToIso (congrArg HomotopyCategory.mk e)⟩ S₀ S₁ hasCardinalLT_aleph_one
      hasCardinalLT_aleph_one
  obtain ⟨i⟩ := h d₀ d₁ hd₀ hd₁ hdc₀ hdc₁
  have le {a b : (subsets X) _⦋0⦌} (t : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      nerveEquiv a ≤ nerveEquiv b := by
    obtain ⟨r, -⟩ := exists_edge_of_homotopyCategory_hom t
    exact leOfHom (nerve.homEquiv r)
  have hEq := le_antisymm (le i.hom) (le i.inv)
  rw [diagram_ι] at hd₀ hd₁
  exact ⟨T₀, T₁, h₀, h₁, countable_of_hasCardinalLT hT₀, countable_of_hasCardinalLT hT₁,
    ((colimitConeApex_eq hd₀ hdc₀).trans (iUnion_eval_restriction T₀)).symm.trans
      (hEq.trans ((colimitConeApex_eq hd₁ hdc₁).trans (iUnion_eval_restriction T₁)))⟩

/-- Every countable set of reals lies in a countable set closed under translation by one and under
doubling. The set is a union of translation-closed sets and also of doubling-closed sets. -/
theorem exists_countable_closed_under_both {S : Set ℝ} (hS : S.Countable) :
    ∃ T : Set ℝ, T.Countable ∧ S ⊆ T ∧ (∀ x ∈ T, x + 1 ∈ T) ∧ ∀ x ∈ T, 2 * x ∈ T := by
  obtain ⟨S₀, hS₀⟩ := exists_closed_superset (fun x : ℝ ↦ x + 1) hS
  obtain ⟨T₀, T₁, h₀, -, hT₀, -, h⟩ := exists_families_with_equal_union (fun x : ℝ ↦ x + 1)
    (fun x ↦ 2 * x) {S₀} ∅ (Set.countable_singleton _) Set.countable_empty
  refine ⟨⋃ S ∈ T₀, S.val, hT₀.biUnion fun S _ ↦ S.2.1,
    hS₀.trans (Set.subset_biUnion_of_mem (u := Subtype.val) (h₀ rfl)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨R, hR, hx⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨R, hR, R.2.2 hx⟩
  · rw [h] at hx ⊢
    obtain ⟨R, hR, hx⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨R, hR, R.2.2 hx⟩

end

end HigherToposTheory.Examples.CompactDiagramInterleaving
