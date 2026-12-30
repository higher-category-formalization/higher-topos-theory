module

import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.CompactLeftFibrationStages
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter6.CompactOvercategoryCofinality
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
HTT Lemma 5.4.6.1 for the poset `Set ℕ` of subsets of `ℕ`, at `κ = τ = ℵ₀`. The compact objects
of its nerve are the finite subsets, and every subset is the filtered colimit of its finite
subsets, so the nerve is `ℵ₀`-accessible. The functor `A ↦ {n | ⌊n / 2⌋ ∈ A}` preserves unions and
finite subsets, and its values are the unions of pairs `{2 k, 2 k + 1}`. At the noncompact object
`ℕ`, the lemma says that finite unions of pairs are cofinal among all finite subsets of `ℕ`. They
form a proper part, since `{0}` is not a union of pairs. As a consequence, the colimit over all
finite subsets of a functor that does not preserve unions is computed on the unions of pairs.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

noncomputable section

namespace CompactOvercategoryCofinalityExamples

/-- The ∞-category of subsets of `ℕ`. -/
private abbrev Subsets : SSet.{0} := nerve (Set ℕ)

/-- A diagram of subsets of `a` extends to a cone with apex `a`. -/
private theorem exists_cone {K : SSet.{0}} (p : K ⟶ Subsets) (a : Set ℕ)
    (h : ∀ k, posetNerveEval p k ⊆ a) : ∃ c : simplicialRightCone K ⟶ Subsets,
      simplicialJoinInl K Δ[0] ≫ c = p ∧
        simplicialJoinInr K Δ[0] ≫ c = SSet.const (nerveVertex a) ∧ rightConeApex c = a := by
  let d : { pq : (K ⟶ Subsets) × ((Δ[0] : SSet.{0}) ⟶ Subsets) //
      ∀ k l, posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
    ⟨(p, SSet.const (nerveVertex a)), fun k _ ↦ h k⟩
  let c := (nervePosetJoinHomEquiv K Δ[0] (Set ℕ)).symm d
  have hc : nervePosetJoinHomEquiv K Δ[0] (Set ℕ) c = d := Equiv.apply_symm_apply _ d
  have h₂ : simplicialJoinInr K Δ[0] ≫ c = SSet.const (nerveVertex a) :=
    congrArg (fun e ↦ e.val.2) hc
  refine ⟨c, congrArg (fun e ↦ e.val.1) hc, h₂, ?_⟩
  change posetNerveEval (simplicialJoinInr K Δ[0] ≫ c) _ = a
  rw [h₂]
  rfl

private theorem isColimit_iff {K : SSet.{0}} (c : simplicialRightCone K ⟶ Subsets) :
    IsColimitDiagram c ↔
      ⋃ k, posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k = rightConeApex c :=
  (isColimitDiagram_nerve_iff c).trans ⟨fun h ↦ isLUB_iSup.unique h, fun h ↦ h ▸ isLUB_iSup⟩

private theorem hasFilteredColimits :
    HasSmallKappaFilteredColimits.{0, 0, 0} Subsets Cardinal.aleph0 where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit _ p := by
    obtain ⟨c, hc, -, ha⟩ := exists_cone p _ (Set.subset_iUnion (posetNerveEval p))
    exact ⟨c, hc, (isColimit_iff c).2 (by rw [hc, ha])⟩

/-- In a filtered diagram of subsets, a finite subset of the union lies in one term. -/
private theorem exists_stage {K : SSet.{0}} (hK : IsFiltered K) (p : K ⟶ Subsets) {F : Set ℕ}
    (hF : F.Finite) (h : F ⊆ ⋃ k, posetNerveEval p k) : ∃ k, F ⊆ posetNerveEval p k := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    let E : SSet.{0} := (⊥ : (Δ[0] : SSet.{0}).Subcomplex)
    have hE : IsEmpty E.N := ⟨fun s ↦ s.simplex.2⟩
    obtain ⟨g, -⟩ := hK.2.2 (K := E) (hasCardinalLT_of_finite _ _ le_rfl)
      (Subcomplex.isInitialBot.to K)
    exact ⟨g.app _ (simplicialRightConeVertex E), Set.empty_subset _⟩
  | @insert a F _ _ ih =>
    obtain ⟨k, hk⟩ := ih ((Set.subset_insert a F).trans h)
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (h (Set.mem_insert a F))
    obtain ⟨q, hq, r, hr, hqr⟩ := finiteConeWithVertex hK
      (inferInstance : (Δ[0] : SSet.{0}).Finite) (SSet.const k) l
    let v : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hle (g : simplicialRightCone (Δ[0] : SSet.{0}) ⟶ K) (j : K _⦋0⦌)
        (hg : simplicialRightConeDiagram.app Δ[0] ≫ g = SSet.const j) :
        posetNerveEval p j ⊆
          posetNerveEval p ((simplicialRightConePoint.app Δ[0] ≫ g).app _ v) := by
      have h : posetNerveEval (simplicialJoinInl Δ[0] Δ[0] ≫ g ≫ p) v ⊆
          posetNerveEval (simplicialJoinInr Δ[0] Δ[0] ≫ g ≫ p) v :=
        (nervePosetJoinHomEquiv Δ[0] Δ[0] (Set ℕ) (g ≫ p)).2 v v
      have h₁ : simplicialJoinInl Δ[0] Δ[0] ≫ g ≫ p = SSet.const j ≫ p :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hg)
      rw [h₁, SSet.const_comp] at h
      exact h
    exact ⟨(simplicialRightConePoint.app Δ[0] ≫ q).app _ v,
      Set.insert_subset (hqr ▸ hle r l hr hl) (hk.trans (hle q k hq))⟩

private theorem isKappaFiltered_point : IsFiltered (Δ[0] : SSet.{0}) :=
  ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- Finite subsets are compact objects. -/
private theorem compact_of_finite {F : Set ℕ} (hF : F.Finite) :
    IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0 (nerveVertex F : Subsets _⦋0⦌) := by
  refine (isKappaCompactObject_iff_geometric _).2 ⟨hasFilteredColimits, fun {K} _ hK c hc ↦ ?_⟩
  let : K.Quasicategory := hK.1
  have hc' := (isColimit_iff c).1 hc
  let e : pullback (underProjection F) c ≅ (upperSupport c F : SSet.{0}) :=
    pullbackSymmetry _ _ ≪≫ (underPullbackIso c F).symm
  let i := simplicialRightConeDiagram.app K
  let e' : pullback (pullback.snd (underProjection F) c) i ≅ (upperSupport (i ≫ c) F : SSet.{0}) :=
    pullbackLeftPullbackSndIso _ _ _ ≪≫ pullbackSymmetry _ _ ≪≫ (underPullbackIso (i ≫ c) F).symm
  by_cases h : F ⊆ rightConeApex c
  · rw [← hc'] at h
    obtain ⟨k, hk⟩ := exists_stage hK _ hF h
    have hpt : IsFiltered (Δ[0] : SSet.{0}) :=
      isKappaFiltered_point
    exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      ((isWeaklyContractible_iff_of_iso e').2
        (weaklyContractible_upperSupport _ hK F k ⟨homOfLE hk⟩))
      ((isWeaklyContractible_iff_of_iso e).2
        (weaklyContractible_upperSupport c (isKappaFiltered_simplicialJoin K hpt) F
          (i.app _ k) ⟨homOfLE hk⟩))
  · have hle (v) : posetNerveEval c v ⊆ rightConeApex c := by
      rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨k, rfl⟩ | ⟨t, rfl⟩
      · rw [← hc']
        exact Set.subset_iUnion (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c)) k
      · rw [stdSimplex.obj₀Equiv.injective (a₁ := t) (a₂ := stdSimplex.obj₀Equiv.symm 0)
          (Fin.ext (by omega))]
        exact subset_rfl
    have empty (d) : IsEmpty ((pullback (underProjection F) c).obj d) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨u⟩ := (e.hom.app d x).2 (SimplexCategory.const _ _ 0)
      exact h ((leOfHom u).trans (hle _))
    have : IsIso (pullback.fst (pullback.snd (underProjection F) c) i) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
      · exact fun x ↦ ((empty d).false (((pullback.fst (pullback.snd _ c) i)).app d x)).elim
      · exact fun x ↦ ((empty d).false x).elim
    exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance

private theorem compact_vertex (x : Subsets _⦋0⦌) (hx : (nerveEquiv x).Finite) :
    IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0 x := by
  rw [← nerveEquiv.symm_apply_apply x]
  exact compact_of_finite hx

/-! ### Finite subsets of a set -/

/-- The finite subsets of `A`. -/
private abbrev FiniteSubset (A : Set ℕ) : Type := {F : Set ℕ // F.Finite ∧ F ⊆ A}

private theorem isFiltered_finiteSubsets (A : Set ℕ) : IsFiltered (nerve (FiniteSubset A)) := by
  have : Nonempty (FiniteSubset A) := ⟨⟨∅, Set.finite_empty, Set.empty_subset _⟩⟩
  have : IsDirectedOrder (FiniteSubset A) := ⟨fun F G ↦ ⟨⟨F.1 ∪ G.1, F.2.1.union G.2.1,
    Set.union_subset F.2.2 G.2.2⟩, Set.subset_union_left, Set.subset_union_right⟩⟩
  exact isFiltered_nerve_of_directed _

private abbrev inclusion {P Q : Set ℕ → Prop} (h : ∀ F, P F → Q F) :
    nerve {F // P F} ⟶ nerve {F // Q F} :=
  nerveMap (Monotone.functor (f := fun F : {F // P F} ↦ (⟨F.1, h _ F.2⟩ : {F // Q F}))
    fun _ _ h ↦ h)

private abbrev forget (P : Set ℕ → Prop) : nerve {F // P F} ⟶ Subsets :=
  nerveMap (Monotone.functor (f := fun F : {F // P F} ↦ F.1) fun _ _ h ↦ h)

private theorem forget_property {P : Set ℕ → Prop} (F : (nerve {F // P F}) _⦋0⦌) :
    P (posetNerveEval (forget P) F) :=
  (show {F // P F} from nerveEquiv F).2

/-- Every set of natural numbers is the colimit of its finite subsets. -/
private theorem exists_finiteCone (A : Set ℕ) :
    ∃ c : simplicialRightCone (nerve (FiniteSubset A)) ⟶ Subsets,
      simplicialRightConeDiagram.app _ ≫ c = forget _ ∧ IsColimitDiagram c ∧
        c.app _ (simplicialRightConeVertex _) = nerveVertex A := by
  obtain ⟨c, hc, -, ha⟩ := exists_cone (forget _) A fun F ↦
    (forget_property (P := fun F ↦ F.Finite ∧ F ⊆ A) F).2
  refine ⟨c, hc, (isColimit_iff c).2 ?_, ?_⟩
  · rw [hc, ha]
    apply Set.Subset.antisymm (Set.iUnion_subset fun F ↦ (forget_property F).2)
    intro n hn
    exact Set.mem_iUnion.2 ⟨nerveVertex (⟨{n}, Set.finite_singleton n,
      Set.singleton_subset_iff.2 hn⟩ : FiniteSubset A), rfl⟩
  · apply nerveEquiv.injective
    refine Eq.trans ?_ ha
    exact congrArg (fun t ↦ nerveEquiv (c.app _ ((simplicialJoinInr _ Δ[0]).app _ t)))
      (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))

/-- `N(Set ℕ)` is accessible at `ℵ₀`, generated by the finite subsets. -/
private theorem accessible : IsKappaAccessibleQuasicategory.{0, 0, 0} Subsets Cardinal.aleph0 := by
  refine ⟨hasFilteredColimits, nerve {F : Set ℕ // F.Finite}, inferInstance, inferInstance,
    forget _, isFullyFaithful_nerveMap
      { preimage := fun {x y} f ↦ homOfLE (leOfHom f) },
    fun F ↦ compact_vertex _ (forget_property F),
    fun x ↦ ?_⟩
  obtain ⟨c, hc, hc', ha⟩ := exists_finiteCone (nerveEquiv x)
  refine ⟨_, inferInstance, isFiltered_finiteSubsets _, inclusion fun _ h ↦ h.1, c, hc, hc', ?_⟩
  exact ⟨eqToIso (congrArg _ (ha.trans (nerveEquiv.symm_apply_apply x)))⟩

/-- The compact objects of `N(Set ℕ)` are the finite subsets. If `A` is compact, its identity
descends to a stage of the diagram of finite subsets. -/
private theorem compact_iff_finite (A : Set ℕ) :
    IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0 (nerveVertex A : Subsets _⦋0⦌) ↔ A.Finite := by
  refine ⟨fun hA ↦ ?_, compact_of_finite⟩
  obtain ⟨c, hc, hc', ha⟩ := exists_finiteCone A
  obtain ⟨z, hz⟩ := (underProjection_app_range A (nerveVertex A)).2 ⟨𝟙 A⟩
  obtain ⟨F, z', hz', -⟩ := ((isKappaCompactObject_iff_isKappaCompactLeftFibration _).1
    hA).exists_edge_from_stage (isFiltered_finiteSubsets A) c hc' z
      (eqToIso (congrArg _ (ha.trans hz.symm)))
  obtain ⟨u⟩ := (underProjection_app_range A _).1 ⟨z', hz'⟩
  have hF := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) F
  refine (forget_property F).1.subset ((leOfHom u).trans (le_of_eq ?_))
  exact congrArg nerveEquiv hF

/-! ### Unions of pairs -/

/-- The functor `A ↦ {n | ⌊n / 2⌋ ∈ A}`, whose values are unions of pairs `{2 k, 2 k + 1}`. -/
private abbrev pairs : Subsets ⟶ Subsets :=
  nerveMap (Set.monotone_preimage (f := fun n : ℕ ↦ n / 2)).functor

private theorem pairs_continuous :
    IsSmallKappaContinuous.{0, 0, 0} pairs Cardinal.aleph0 where
  domain := hasFilteredColimits
  codomain := inferInstance
  preserves_colimit _ c hc := by
    refine (isColimit_iff _).2 ?_
    have h := congrArg (Set.preimage fun n : ℕ ↦ n / 2) ((isColimit_iff c).1 hc)
    rw [Set.preimage_iUnion] at h
    exact h

private theorem pairs_compact (c : Subsets _⦋0⦌)
    (hc : IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0 c) :
    IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0 (pairs.app (op ⦋0⦌) c) :=
  compact_vertex _ (((compact_iff_finite (nerveEquiv c)).1
    ((nerveEquiv.symm_apply_apply c).symm ▸ hc)).preimage' fun b _ ↦
      (Set.finite_Iic (2 * b + 1)).subset fun n (hn : n / 2 = b) ↦ by
        change n ≤ 2 * b + 1
        omega)

private theorem sharp_aleph0 : HasSharpCardinalBound Cardinal.aleph0.{0} Cardinal.aleph0 :=
  fun _ ha _ hb ↦ Cardinal.power_lt_aleph0 ha hb

private abbrev all : (Δ[0] : SSet.{0}) ⟶ Subsets := SSet.const (nerveVertex Set.univ)

/-- The ∞-category of finite subsets of `ℕ`, as compact objects over the object `ℕ`. -/
private abbrev CompactOverAll : SSet.{0} := compactOvercategory.{0, 0, 0} Cardinal.aleph0 all

/-- The functor on compact objects over `ℕ` induced by `pairs`, which sends `ℕ` to `ℕ`. -/
private abbrev pairsOverAll : CompactOverAll ⟶ CompactOverAll :=
  compactOvercategoryMap.{0, 0, 0} pairs pairs_compact all (SSet.const_comp _ _ : _ = all)

/-- The finite subset underlying a compact object over `ℕ`. -/
private abbrev underlying : CompactOverAll ⟶ Subsets :=
  (compactOvercategory.{0, 0, 0} Cardinal.aleph0 all).ι ≫ simplicialOvercategoryProjection all

private theorem exists_underlying_eq {A : Set ℕ} (hA : A.Finite) :
    ∃ y, posetNerveEval underlying y = A := by
  obtain ⟨c, hc, hc', -⟩ := exists_cone (SSet.const (nerveVertex A) : (Δ[0] : SSet.{0}) ⟶ _)
    Set.univ fun _ ↦ Set.subset_univ _
  let y := (simplicialOvercategoryHomEquiv all Δ[0]).symm ⟨c, hc'⟩
  have hy : y ≫ simplicialOvercategoryProjection all = SSet.const (nerveVertex A) := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, hc]
  have hr : Subcomplex.range y ≤ compactOvercategory.{0, 0, 0} Cardinal.aleph0 all :=
    range_le_compactOvercategory y fun v ↦ by
      rw [hy]
      exact compact_of_finite hA
  refine ⟨SSet.yonedaEquiv (Subcomplex.lift y hr), ?_⟩
  rw [posetNerveEval, ← SSet.yonedaEquiv_comp, ← Category.assoc, Subcomplex.lift_ι, hy]
  rfl

private theorem underlying_pairsOverAll (x : CompactOverAll _⦋0⦌) :
    posetNerveEval underlying (pairsOverAll.app (op ⦋0⦌) x) =
      (fun n ↦ n / 2) ⁻¹' posetNerveEval underlying x := by
  have h : pairsOverAll ≫ underlying = underlying ≫ pairs := by
    refine (compactOvercategoryMap_ι_assoc pairs pairs_compact all _ _).trans ?_
    rw [simplicialOvercategoryChange_projection, Category.assoc]
  exact congrArg (fun t ↦ posetNerveEval t x) h

/-- The object `{0}` is not in the image of `pairsOverAll`, even up to equivalence: its underlying
subset is not a union of pairs, and equivalent objects of the poset `Set ℕ` are equal. -/
private theorem exists_not_mem_image : ∃ y, posetNerveEval underlying y = {0} ∧
    ∀ x, posetNerveEval underlying (pairsOverAll.app (op ⦋0⦌) x) ≠ posetNerveEval underlying y := by
  obtain ⟨y, hy⟩ := exists_underlying_eq (Set.finite_singleton 0)
  refine ⟨y, hy, fun x hx ↦ ?_⟩
  rw [underlying_pairsOverAll, hy] at hx
  have h₀ : (0 : ℕ) ∈ (fun n ↦ n / 2) ⁻¹' posetNerveEval underlying x := hx ▸ rfl
  have h₁ : (1 : ℕ) ∈ (fun n ↦ n / 2) ⁻¹' posetNerveEval underlying x := h₀
  rw [hx] at h₁
  exact one_ne_zero h₁

/-- The object `ℕ` is not compact, and the functor induced by `pairs` on compact objects over it is
not surjective on objects. By HTT Lemma 5.4.6.1 it is cofinal: every finite subset of `ℕ` is
contained in a finite union of pairs, compatibly with finite diagrams. -/
example : ¬ IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0 (nerveVertex Set.univ : Subsets _⦋0⦌) ∧
    ¬ Function.Surjective (pairsOverAll.app (op ⦋0⦌)) ∧
    IsKappaCofinal pairsOverAll Cardinal.aleph0.{0} := by
  refine ⟨fun h ↦ Set.infinite_univ ((compact_iff_finite _).1 h), fun h ↦ ?_,
    (isKappaCofinal_compactOvercategoryMap_of_accessible sharp_aleph0 accessible accessible
      pairs_continuous pairs_compact (nerveVertex Set.univ)).2.2⟩
  obtain ⟨y, -, hy⟩ := exists_not_mem_image
  obtain ⟨x, hx⟩ := h y
  exact hy x (congrArg (posetNerveEval underlying) hx)

/-! ### A colimit computed on unions of pairs -/

/-- The canonical cone from the finite subsets of `ℕ` to `ℕ`. -/
private abbrev canonicalCone : simplicialRightCone CompactOverAll ⟶ Subsets :=
  (simplicialOvercategoryHomEquiv all _ (compactOvercategory.{0, 0, 0} Cardinal.aleph0 all).ι).val

private theorem apex_canonicalCone : rightConeApex canonicalCone = Set.univ :=
  congrArg (fun t ↦ posetNerveEval t (stdSimplex.obj₀Equiv.symm 0))
    (simplicialOvercategoryHomEquiv all _ _).property

private theorem inl_canonicalCone : simplicialJoinInl _ _ ≫ canonicalCone = underlying :=
  (simplicialOvercategoryProjection_homEquiv all _).symm

/-- `ℕ` is the colimit of its finite subsets: each singleton occurs. -/
private theorem isColimit_canonicalCone : IsColimitDiagram canonicalCone := by
  refine (isColimit_iff _).2 ?_
  rw [apex_canonicalCone, Set.eq_univ_iff_forall]
  intro n
  obtain ⟨y, hy⟩ := exists_underlying_eq (Set.finite_singleton n)
  exact Set.mem_iUnion.2 ⟨y, (congrArg (fun t ↦ posetNerveEval t y) inl_canonicalCone).trans hy ▸
    Set.mem_singleton n⟩

private theorem monotone_fullPairs :
    Monotone fun A : Set ℕ ↦ {k | 2 * k ∈ A ∧ 2 * k + 1 ∈ A} :=
  fun _ _ h _ hk ↦ ⟨h hk.1, h hk.2⟩

/-- The functor sending `A` to the set of `k` whose pair `{2 k, 2 k + 1}` is contained in `A`. -/
private abbrev fullPairs : Subsets ⟶ Subsets := nerveMap monotone_fullPairs.functor

/-- The functor `fullPairs` does not preserve the union `{0} ∪ {1}`. -/
example : (∀ n : ℕ, posetNerveEval fullPairs (nerveVertex {n}) = ∅) ∧
    0 ∈ posetNerveEval fullPairs (nerveVertex ({0} ∪ {1})) := by
  refine ⟨fun n ↦ Set.eq_empty_of_forall_notMem fun k hk ↦ ?_, Or.inl rfl, Or.inr rfl⟩
  have h₀ : 2 * k = n := hk.1
  have h₁ : 2 * k + 1 = n := hk.2
  omega

private theorem pairs_fullPairs : pairs ≫ fullPairs = 𝟙 Subsets := by
  have h : (Set.monotone_preimage (f := fun n : ℕ ↦ n / 2)).functor ⋙
      monotone_fullPairs.functor = 𝟭 (Set ℕ) := by
    refine CategoryTheory.Functor.ext (fun A ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    ext k
    change (2 * k / 2 ∈ A ∧ (2 * k + 1) / 2 ∈ A) ↔ k ∈ A
    rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, and_self]
  exact congrArg nerveMap h

/-- The functor `fullPairs` does not preserve unions, and it is empty on singletons. Its colimit
over all finite subsets of `ℕ` is nevertheless `ℕ`: by cofinality it can be computed on the finite
unions of pairs, where the diagram becomes the diagram of all finite subsets of `ℕ`. -/
example : IsColimitDiagram (canonicalCone ≫ fullPairs) ∧
    rightConeApex (canonicalCone ≫ fullPairs) = Set.univ := by
  have h : simplicialRightConeFunctor.map pairsOverAll ≫ canonicalCone = canonicalCone ≫ pairs := by
    refine (simplicialOvercategoryHomEquiv_naturality all pairsOverAll _).symm.trans ?_
    refine (congrArg (fun t ↦ (simplicialOvercategoryHomEquiv all _ t).val)
      (compactOvercategoryMap_ι _ _ _ _)).trans ?_
    refine (simplicialOvercategoryHomEquiv_change _ _ _ _ _).trans ?_
    exact (congrArg (· ≫ _) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)
  have h' : simplicialRightConeFunctor.map pairsOverAll ≫ canonicalCone ≫ fullPairs =
      canonicalCone := by
    rw [← Category.assoc, h, Category.assoc, pairs_fullPairs, Category.comp_id]
  have hF : IsCofinal pairsOverAll := isCofinal_compactOvercategoryMap pairs_continuous
    pairs_compact hasFilteredColimits all _ (accessible.isFilteredColimitOfCompactObjects _)
  refine ⟨(hF.isColimitDiagram_reindex_iff _).1 (h'.symm ▸ isColimit_canonicalCone), ?_⟩
  change {k | 2 * k ∈ rightConeApex canonicalCone ∧
    2 * k + 1 ∈ rightConeApex canonicalCone} = _
  rw [apex_canonicalCone]
  exact Set.eq_univ_of_forall fun _ ↦ ⟨trivial, trivial⟩

end CompactOvercategoryCofinalityExamples
