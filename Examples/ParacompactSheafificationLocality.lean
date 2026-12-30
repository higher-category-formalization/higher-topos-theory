module

import HigherToposTheory.Chapter7.ParacompactSheafificationLocality
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedOpenCells
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf

/-!
# Examples for arbitrary-space HTT Lemma 7.1.4.2 on the Sierpiński space

Let `Sierpinski` be the two-point Sierpiński space (`closed`, `openPt`), whose open sets are
`∅`, `{openPt}`, and `Set.univ`.

1. **Non-Hausdorff and non-basis discriminators**:
   - `not_t2Space_sierpinski`: `Sierpinski` is **not** Hausdorff (`¬ T2Space Sierpinski`), so the
     paracompact Hausdorff theorems of `RelativeSingularSheafification` do not apply.
   - `not_isTopologicalBasis_paracompactOpens_sierpinski`: its open `F_σ` site
     `paracompactOpens (TopCat.of Sierpinski)` consists solely of `{⊥, ⊤}` (since `{openPt}` is
     open but not `F_σ`), so `paracompactOpens` is **not** a topological basis of `Sierpinski`.
2. **Non-contractible positive witness** (`F_nonContractible`):
   Define `F_nonContractible : (paracompactOpens X)ᵒᵖ ⥤ SSet.{0}` by
   `F_nonContractible(⊤) = ∂Δ[1]` and `F_nonContractible(⊥) = Δ[1]` with restriction `(∂Δ[1]).ι`.
   - `F_nonContractible(⊤)` is **not** weakly contractible
     (`not_isWeaklyContractible_F_nonContractible_top`).
   - `F_nonContractible` is projectively cofibrant and a homotopy sheaf on `paracompactOpens X`.
   - Invoking `isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσ` yields
     `WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_nonContractible)`
     (`example_sierpinski_lemma_7_1_4_2_positive`), and `relativeSheafUnitWeakEquivalence_of_topCat`
     supplies `RelativeSheafUnitWeakEquivalence X`
     (`example_sierpinski_relativeSheafUnitWeakEquivalence`).
3. **Negative control** (`F_bad`):
   Define `F_bad(⊤) = ∅` and `F_bad(⊥) = ∂Δ[1]`. Then `F_bad` is projectively cofibrant, yet
   `F_bad(⊥) = ∂Δ[1]` is not weakly contractible while `Sing_X(|F_bad|_X)(⊥)` is terminal; hence
   its adjunction unit is **not** a projective weak equivalence and `F_bad` is **not** a homotopy
   sheaf (`example_sierpinski_lemma_7_1_4_2_negative`).
-/

namespace HigherToposTheory.Examples.ParacompactSheafificationLocality

/-- Two-point carrier for the Sierpiński space (`closed` is closed, `openPt` is open). -/
private inductive Sierpinski : Type
  | closed
  | openPt
  deriving DecidableEq

open CategoryTheory Convexity HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.RelativeSingularSheafification
open HigherToposTheory.ParacompactSheafificationLocality
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

/-! ### 1. The Sierpiński space and its open `F_σ` site -/

/-- The Sierpiński topology: `s` is open iff `closed ∈ s → openPt ∈ s`. -/
local instance instTopologicalSpaceSierpinski : TopologicalSpace Sierpinski where
  IsOpen s := Sierpinski.closed ∈ s → Sierpinski.openPt ∈ s
  isOpen_univ _ := Set.mem_univ _
  isOpen_inter _ _ hs ht h := ⟨hs h.1, ht h.2⟩
  isOpen_sUnion _ hS := fun ⟨s, hsS, hfs⟩ ↦ ⟨s, hsS, hS s hsS hfs⟩

private abbrev X : TopCat.{0} := TopCat.of Sierpinski
private abbrev B : Set (Opens X) := paracompactOpens X
private abbrev bd1 : SSet.{0} := (∂Δ[1] : SSet.{0})

private def botB : B := ⟨⊥, empty_mem_paracompactOpenBasis⟩
private def topB : B := ⟨⊤, univ_mem_paracompactOpenBasis⟩

private theorem topB_ne_botB : topB ≠ botB := by
  intro h
  have hmem : Sierpinski.openPt ∈ (botB.1 : Set Sierpinski) := by
    rw [← h]; exact trivial
  exact hmem

private theorem not_topB_le_botB : ¬ (topB ≤ botB) := fun h ↦ h (x := Sierpinski.openPt) trivial

/-- The Sierpiński space is not Hausdorff. -/
theorem not_t2Space_sierpinski : ¬ T2Space Sierpinski := by
  intro hT2
  obtain ⟨u, v, hu, hv, hfu, htv, hdisj⟩ :=
    t2_separation (show Sierpinski.closed ≠ Sierpinski.openPt by decide)
  have htu : Sierpinski.openPt ∈ u := hu hfu
  exact Set.disjoint_left.1 hdisj htu htv

/-- Every open `F_σ` subset of `Sierpinski` is either `⊥` or `⊤`. -/
private theorem paracompactOpens_sierpinski_eq_bot_or_top (W : B) :
    W = botB ∨ W = topB := by
  by_cases hc : Sierpinski.closed ∈ (W.1 : Set Sierpinski)
  · right
    apply Subtype.ext; apply Opens.ext; ext p
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    cases p with
    | closed => exact hc
    | openPt => exact W.1.isOpen hc
  · left
    apply Subtype.ext; apply Opens.ext; ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ False.elim hp⟩
    cases p with
    | closed => exact False.elim (hc hp)
    | openPt =>
      obtain ⟨_, K, hKclosed, hKunion⟩ := W.2
      have hpU : Sierpinski.openPt ∈ ⋃ n, K n := hKunion ▸ hp
      obtain ⟨n, htn⟩ := Set.mem_iUnion.1 hpU
      have hKnOpenCompl : IsOpen (K n)ᶜ := isOpen_compl_iff.2 (hKclosed n)
      have hcn : Sierpinski.closed ∈ K n := by
        by_contra hnc
        exact (hKnOpenCompl hnc) htn
      have hcW : Sierpinski.closed ∈ (W.1 : Set Sierpinski) :=
        hKunion.symm ▸ Set.mem_iUnion.2 ⟨n, hcn⟩
      exact False.elim (hc hcW)

/-- `{openPt}` is open in `Sierpinski`, yet not an open `F_σ` subset; hence `paracompactOpens X`
is **not** a topological basis of `Sierpinski`. -/
theorem not_isTopologicalBasis_paracompactOpens_sierpinski :
    ¬ IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set Sierpinski)) := by
  intro hBasis
  have hOpen : IsOpen ({Sierpinski.openPt} : Set Sierpinski) := by
    intro h
    exact Sierpinski.noConfusion h
  obtain ⟨U, ⟨W, rfl⟩, htW, hWsub⟩ := hBasis.exists_subset_of_mem_open rfl hOpen
  rcases paracompactOpens_sierpinski_eq_bot_or_top W with rfl | rfl
  · exact htW
  · have hcf : Sierpinski.closed ∈ ({Sierpinski.openPt} : Set Sierpinski) := hWsub trivial
    exact Sierpinski.noConfusion hcf

/-! ### 2. Non-contractibility of `∂Δ[1]` -/

/-- `∂Δ[1]` is not weakly contractible (its geometric realization maps onto discrete `Bool`). -/
theorem not_isWeaklyContractible_boundary1 :
    ¬ IsWeaklyContractible bd1 := by
  intro hWC
  let : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  let constSimp (b : Bool) (m : SimplexCategoryᵒᵖ) :
      (TopCat.toSSet.obj (TopCat.of Bool)).obj m :=
    (TopCat.toSSetObjEquiv (TopCat.of Bool) m).symm (ContinuousMap.const _ b)
  let χ : bd1 ⟶ TopCat.toSSet.obj (TopCat.of Bool) :=
    { app := fun m ↦ TypeCat.ofHom fun x ↦
        constSimp (decide ((stdSimplex.objEquiv x.1).toOrderHom 0 = 1)) m
      naturality := fun m n f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        have hConst : ∀ (i : Fin (m.unop.len + 1)),
            (stdSimplex.objEquiv x.1).toOrderHom i = (stdSimplex.objEquiv x.1).toOrderHom 0 := by
          intro i
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
          generalize h0v : (stdSimplex.objEquiv x.1).toOrderHom 0 = a0
          generalize hiv : (stdSimplex.objEquiv x.1).toOrderHom i = ai
          have ha0 : a0 ≠ j := fun h ↦ hj ⟨0, h0v.trans h⟩
          have hai : ai ≠ j := fun h ↦ hj ⟨i, hiv.trans h⟩
          fin_cases j <;> fin_cases a0 <;> fin_cases ai <;> simp_all
        have hEq0 : (stdSimplex.objEquiv (bd1.map f x).1).toOrderHom 0 =
            (stdSimplex.objEquiv x.1).toOrderHom 0 := by
          change (stdSimplex.objEquiv x.1).toOrderHom (f.unop.toOrderHom 0) = _
          exact hConst (f.unop.toOrderHom 0)
        apply (TopCat.toSSetObjEquiv (TopCat.of Bool) n).injective
        ext t
        change decide ((stdSimplex.objEquiv (bd1.map f x).1).toOrderHom 0 = 1) =
          decide ((stdSimplex.objEquiv x.1).toOrderHom 0 = 1)
        rw [hEq0] }
  let g : |bd1| ⟶ TopCat.of Bool :=
    (sSetTopAdj.homEquiv bd1 (TopCat.of Bool)).symm χ
  let v0 : bd1 _⦋0⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩), by
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨1, ?_⟩
      rintro ⟨i, hi⟩
      exact Fin.zero_ne_one hi⟩
  let v1 : bd1 _⦋0⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩), by
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨0, ?_⟩
      rintro ⟨i, hi⟩
      exact Fin.zero_ne_one hi.symm⟩
  let p0 : |bd1| :=
    (TopCat.toSSetObjEquiv |bd1| (op ⦋0⦌) ((sSetTopAdj.unit.app bd1).app (op ⦋0⦌) v0))
      (StdSimplex.single 0)
  let p1 : |bd1| :=
    (TopCat.toSSetObjEquiv |bd1| (op ⦋0⦌) ((sSetTopAdj.unit.app bd1).app (op ⦋0⦌) v1))
      (StdSimplex.single 0)
  have hTargetSub : Subsingleton (ZerothHomotopy |(Δ[0] : SSet.{0})|) := by
    refine ⟨fun c d ↦ ?_⟩
    refine Quot.inductionOn c fun x ↦ Quot.inductionOn d fun y ↦ ?_
    have hPt : ∀ z : |(Δ[0] : SSet.{0})|,
        z = realizationPoint (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) (StdSimplex.single 0) := by
      intro z
      obtain ⟨c, w, rfl⟩ := exists_positive_realizationPoint (Δ[0] : SSet.{0}) z
      let φ : ⦋c.dim⦌ ⟶ ⦋0⦌ := SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
      have ha : c.simplex = (Δ[0] : SSet.{0}).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        have h1 : ((stdSimplex.objEquiv c.simplex).toOrderHom i).val < 1 :=
          ((stdSimplex.objEquiv c.simplex).toOrderHom i).isLt
        have h2 : ((stdSimplex.objEquiv ((Δ[0] : SSet.{0}).map φ.op
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).toOrderHom i).val < 1 :=
          ((stdSimplex.objEquiv ((Δ[0] : SSet.{0}).map φ.op
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).toOrderHom i).isLt
        omega
      rw [ha, realizationPoint_map]
      have ht : w.val.map φ.toOrderHom = StdSimplex.single 0 := by
        apply StdSimplex.weights_inj.1; ext i; fin_cases i
        have htot := (w.val.map φ.toOrderHom).total
        simpa [Finsupp.sum_fintype] using htot
      rw [ht]
    rw [hPt x, hPt y]
  have hSamePC : (Quot.mk _ p0 : ZerothHomotopy |bd1|) = Quot.mk _ p1 :=
    hWC.1.1 (Subsingleton.elim _ _)
  let gQuot : ZerothHomotopy |bd1| → Bool :=
    Quot.lift (fun x : |bd1| ↦ g x) (fun x y hxy ↦ by
      obtain ⟨γ⟩ := hxy
      have hCont : Continuous (fun t : unitInterval ↦ g (γ t)) :=
        g.hom.continuous.comp γ.continuous
      have hClopen : IsClopen ((fun t : unitInterval ↦ g (γ t)) ⁻¹' {g x}) :=
        ⟨(isClosed_discrete _).preimage hCont, (isOpen_discrete _).preimage hCont⟩
      have hAll : (fun t : unitInterval ↦ g (γ t)) ⁻¹' {g x} = Set.univ :=
        hClopen.eq_univ ⟨0, by simp [γ.source]⟩
      have h1 : (1 : unitInterval) ∈ (fun t : unitInterval ↦ g (γ t)) ⁻¹' {g x} := by
        rw [hAll]; trivial
      simpa [γ.target] using h1.symm)
  have hSameG : g p0 = g p1 := congrArg gQuot hSamePC
  have hgEval : ∀ (v : bd1 _⦋0⦌),
      g ((TopCat.toSSetObjEquiv |bd1| (op ⦋0⦌) ((sSetTopAdj.unit.app bd1).app (op ⦋0⦌) v))
        (StdSimplex.single 0)) =
        decide ((stdSimplex.objEquiv v.1).toOrderHom 0 = 1) := by
    intro v
    have hChi : (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)) (χ.app (op ⦋0⦌) v) =
        ContinuousMap.const _ (decide ((stdSimplex.objEquiv v.1).toOrderHom 0 = 1)) := by
      simp [χ, constSimp]
    have hUnit : (TopCat.toSSet.map g).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app bd1).app (op ⦋0⦌) v) = χ.app (op ⦋0⦌) v :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app ((sSetTopAdj.homEquiv bd1 (TopCat.of Bool)).apply_symm_apply χ) (op ⦋0⦌)) v
    have hEval := congrArg
      (fun s ↦ (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌) s) (StdSimplex.single 0)) hUnit
    rw [hChi] at hEval
    exact hEval
  have hg0 : g p0 = false := (hgEval v0).trans (by
    change decide (((stdSimplex.objEquiv (stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun _ ↦ (0 : Fin 2), fun _ _ _ ↦ le_rfl⟩))).toOrderHom 0) = 1) = false
    rw [Equiv.apply_symm_apply]; decide)
  have hg1 : g p1 = true := (hgEval v1).trans (by
    change decide (((stdSimplex.objEquiv (stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun _ ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩))).toOrderHom 0) = 1) = true
    rw [Equiv.apply_symm_apply]; decide)
  rw [hg0, hg1] at hSameG
  exact Bool.noConfusion hSameG

/-! ### 3. Two-object presheaves on `paracompactOpens Sierpinski` -/

open Classical in
private def isTopB (W : B) : Bool := decide (W = topB)

private theorem isTopB_topB : isTopB topB = true := by
  simp [isTopB]

private theorem isTopB_botB : isTopB botB = false := by
  simp [isTopB, topB_ne_botB.symm]

private theorem eq_topB_of_isTopB_eq_true {W : B} (h : isTopB W = true) : W = topB := by
  simpa [isTopB] using h

private theorem eq_botB_of_isTopB_eq_false {W : B} (h : isTopB W = false) : W = botB := by
  rcases paracompactOpens_sierpinski_eq_bot_or_top W with rfl | rfl
  · rfl
  · simp [isTopB] at h

private theorem isTopB_mono {W₁ W₂ : B} (h : W₂ ≤ W₁) : isTopB W₂ = true → isTopB W₁ = true := by
  intro h₂
  rcases paracompactOpens_sierpinski_eq_bot_or_top W₁ with rfl | rfl
  · rw [eq_topB_of_isTopB_eq_true h₂] at h
    exact False.elim (not_topB_le_botB h)
  · exact isTopB_topB

private def twoObjMap (A C : SSet.{0}) (i : A ⟶ C)
    (b₁ b₂ : Bool) (h : b₂ = true → b₁ = true) : cond b₁ A C ⟶ cond b₂ A C := by
  cases b₁ with
  | true =>
    cases b₂ with
    | true => exact 𝟙 A
    | false => exact i
  | false =>
    cases b₂ with
    | true => exact False.elim (Bool.noConfusion (h rfl))
    | false => exact 𝟙 C

private theorem twoObjMap_id (A C : SSet.{0}) (i : A ⟶ C) (b : Bool) (h : b = true → b = true) :
    twoObjMap A C i b b h = 𝟙 (cond b A C) := by
  cases b <;> rfl

private theorem twoObjMap_comp (A C : SSet.{0}) (i : A ⟶ C)
    (b₁ b₂ b₃ : Bool) (h₁₂ : b₂ = true → b₁ = true) (h₂₃ : b₃ = true → b₂ = true)
    (h₁₃ : b₃ = true → b₁ = true) :
    twoObjMap A C i b₁ b₃ h₁₃ = twoObjMap A C i b₁ b₂ h₁₂ ≫ twoObjMap A C i b₂ b₃ h₂₃ := by
  cases b₁ <;> cases b₂ <;> cases b₃
  · exact (Category.id_comp _).symm
  · exact False.elim (Bool.noConfusion (h₂₃ rfl))
  · exact False.elim (Bool.noConfusion (h₁₂ rfl))
  · exact False.elim (Bool.noConfusion (h₁₂ rfl))
  · exact (Category.comp_id _).symm
  · exact False.elim (Bool.noConfusion (h₂₃ rfl))
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

/-- Construct a simplicial presheaf on `B = {⊥, ⊤}` from a single restriction map `i : A ⟶ C`. -/
private def twoObjPresheaf (A C : SSet.{0}) (i : A ⟶ C) : Bᵒᵖ ⥤ SSet.{0} where
  obj W := cond (isTopB W.unop) A C
  map {W₁ W₂} f := twoObjMap A C i (isTopB W₁.unop) (isTopB W₂.unop) (isTopB_mono (leOfHom f.unop))
  map_id W := twoObjMap_id A C i (isTopB W.unop) _
  map_comp {W₁ W₂ W₃} _ _ :=
    twoObjMap_comp A C i (isTopB W₁.unop) (isTopB W₂.unop) (isTopB W₃.unop) _ _ _

private theorem mono_initial_to_sset (K : SSet.{0}) : Mono (initial.to K) := by
  have hEq : initial.to K =
      (initialIsInitial.uniqueUpToIso (Subcomplex.isInitialBot (X := K))).hom ≫
        (⊥ : K.Subcomplex).ι :=
    initialIsInitial.hom_ext _ _
  rw [hEq]
  infer_instance

/-- Any presheaf on `B = {⊥, ⊤}` whose single restriction map `i : A ⟶ C` is a monomorphism is
projectively cofibrant. -/
private theorem isCofibrant_twoObjPresheaf (A C : SSet.{0}) (i : A ⟶ C) [Mono i] :
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant (twoObjPresheaf A C i) := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let P := twoObjPresheaf A C i
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro E D p hp
  have hpTriv : ∀ W : Bᵒᵖ, trivialFibrations SSet.{0} (p.app W) := fun W ↦ by
    refine ⟨?_, ?_⟩
    · have h := hp.1
      rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at h
      exact h W
    · have h := hp.2
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
      exact h W
  have hLlpOfMono : ∀ {K L : SSet.{0}} (j : K ⟶ L) [Mono j] (W : Bᵒᵖ),
      HasLiftingProperty j (p.app W) := by
    intro K L j _ W
    have hCof : cofibrations SSet.{0} j := by
      rw [SSet.modelCategoryQuillen.cofibrations_eq]
      exact inferInstance
    rw [← trivialFibrations_llp] at hCof
    exact hCof (p.app W) (hpTriv W)
  constructor
  intro u v _
  have hPtop : P.obj (op topB) = A := by simp [P, twoObjPresheaf, isTopB_topB]
  have hPbot : P.obj (op botB) = C := by simp [P, twoObjPresheaf, isTopB_botB]
  have : Mono (initial.to (P.obj (op topB))) := mono_initial_to_sset _
  have : HasLiftingProperty (initial.to (P.obj (op topB))) (p.app (op topB)) :=
    hLlpOfMono (initial.to (P.obj (op topB))) (op topB)
  have hSqTop : CommSq (initial.to (E.obj (op topB)))
      (initial.to (P.obj (op topB))) (p.app (op topB)) (v.app (op topB)) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨fillTop⟩ := (HasLiftingProperty.sq_hasLift hSqTop).exists_lift
  let fbt : op topB ⟶ op botB := (homOfLE (show botB ≤ topB from fun _ hx ↦ False.elim hx)).op
  have hMapFbt : P.map fbt = eqToHom hPtop ≫ i ≫ eqToHom hPbot.symm := by
    have hGen : ∀ (bt bb : Bool) (ht : bt = true) (hb : bb = false)
        (hmono : bb = true → bt = true),
        twoObjMap A C i bt bb hmono =
          eqToHom (by rw [ht]; rfl) ≫ i ≫ eqToHom (by rw [hb]; rfl) := by
      rintro bt bb rfl rfl _; simp [twoObjMap]
    exact hGen (isTopB topB) (isTopB botB) isTopB_topB isTopB_botB _
  have : Mono (P.map fbt) := by rw [hMapFbt]; infer_instance
  have : HasLiftingProperty (P.map fbt) (p.app (op botB)) := hLlpOfMono (P.map fbt) (op botB)
  have hSqBot : CommSq (fillTop.l ≫ E.map fbt) (P.map fbt)
      (p.app (op botB)) (v.app (op botB)) := by
    constructor
    rw [Category.assoc, p.naturality fbt, ← Category.assoc, fillTop.fac_right, v.naturality fbt]
  obtain ⟨fillBot⟩ := (HasLiftingProperty.sq_hasLift hSqBot).exists_lift
  let lApp (W : Bᵒᵖ) : P.obj W ⟶ E.obj W :=
    match h : isTopB W.unop with
    | true =>
      have e : W = op topB := by rcases W with ⟨W⟩; exact congrArg op (eq_topB_of_isTopB_eq_true h)
      eqToHom (by rw [e]) ≫ fillTop.l ≫ eqToHom (by rw [e])
    | false =>
      have e : W = op botB := by rcases W with ⟨W⟩; exact congrArg op (eq_botB_of_isTopB_eq_false h)
      eqToHom (by rw [e]) ≫ fillBot.l ≫ eqToHom (by rw [e])
  have hlTop : lApp (op topB) = fillTop.l := by
    dsimp only [lApp]
    split
    · simp
    · rename_i h; rw [isTopB_topB] at h; exact Bool.noConfusion h
  have hlBot : lApp (op botB) = fillBot.l := by
    dsimp only [lApp]
    split
    · rename_i h; rw [isTopB_botB] at h; exact Bool.noConfusion h
    · simp
  refine ⟨⟨{
    l := {
      app := lApp
      naturality := fun {W₁ W₂} k ↦ by
        rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
        rcases paracompactOpens_sierpinski_eq_bot_or_top W₁ with rfl | rfl <;>
        rcases paracompactOpens_sierpinski_eq_bot_or_top W₂ with rfl | rfl
        · have hk : k = 𝟙 _ := Subsingleton.elim _ _
          subst hk; simp
        · exfalso; exact not_topB_le_botB (leOfHom k.unop)
        · have hk : k = fbt := Subsingleton.elim _ _
          subst hk
          rw [hlTop, hlBot]
          exact fillBot.fac_left
        · have hk : k = 𝟙 _ := Subsingleton.elim _ _
          subst hk; simp }
    fac_left := initial.hom_ext _ _
    fac_right := by
      apply NatTrans.ext; funext W
      rcases W with ⟨W⟩
      rcases paracompactOpens_sierpinski_eq_bot_or_top W with rfl | rfl
      · change lApp (op botB) ≫ p.app (op botB) = v.app (op botB)
        rw [hlBot]; exact fillBot.fac_right
      · change lApp (op topB) ≫ p.app (op topB) = v.app (op topB)
        rw [hlTop]; exact fillTop.fac_right }⟩⟩

/-! ### 4. Non-contractible projectively cofibrant homotopy sheaf on `Sierpinski` -/

/-- Projectively cofibrant non-contractible homotopy sheaf on `paracompactOpens Sierpinski`:
`F(⊤) = ∂Δ[1]`, `F(⊥) = Δ[1]`, with restriction `(∂Δ[1]).ι : ∂Δ[1] ⟶ Δ[1]`. -/
private def F_nonContractible : Bᵒᵖ ⥤ SSet.{0} :=
  twoObjPresheaf bd1 (Δ[1] : SSet.{0}) (∂Δ[1]).ι

/-- The global sections `F_nonContractible(⊤) = ∂Δ[1]` are not weakly contractible. -/
theorem not_isWeaklyContractible_F_nonContractible_top :
    ¬ IsWeaklyContractible (F_nonContractible.obj (op topB)) := by
  have hEq : F_nonContractible.obj (op topB) = bd1 := by
    simp [F_nonContractible, twoObjPresheaf, isTopB_topB]
  rw [hEq]
  exact not_isWeaklyContractible_boundary1

private theorem isCofibrant_F_nonContractible :
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant F_nonContractible :=
  isCofibrant_twoObjPresheaf bd1 (Δ[1] : SSet.{0}) (∂Δ[1]).ι

private theorem isHomotopySheaf_F_nonContractible :
    letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    IsHomotopySheaf (basisOpensCover (B := B)) F_nonContractible := by
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  rw [isHomotopySheaf_iff_singReal]
  let G : Bᵒᵖ ⥤ SSet.{0} := F_nonContractible ⋙ SSet.toTop ⋙ TopCat.toSSet
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have hKanG : ∀ W : Bᵒᵖ, (G.obj W).KanComplex := fun _ ↦ singularSet_kanComplex _
  intro U S hS hU hCover
  by_cases hUS : U ∈ S
  · -- Maximal sieve (`U ∈ S`): `sieveInclusion hS hU` is an isomorphism!
    have hIso : IsIso (sieveInclusion hS hU) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro W
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      refine ⟨fun a b _ ↦ by rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩; rfl, fun y ↦ ?_⟩
      rcases y with ⟨⟨hWU⟩⟩
      exact ⟨ULift.up (PLift.up (hS hWU hUS)), rfl⟩
    let a : representableSimplicialPresheaf U ⟶ sieveSimplicialPresheaf S hS :=
      (asIso (sieveInclusion hS hU)).inv
    have : IsCofibrant (representableSimplicialPresheaf U) :=
      isProjectivelyCofibrant_representableSimplicialPresheaf U
    have : WeakEquivalence a := inferInstance
    rw [isLocalAtCoveringSieve_iff_of_cofibrant G hKanG hS hU a]
    have hComp : a ≫ sieveInclusion hS hU = 𝟙 (representableSimplicialPresheaf U) :=
      (asIso (sieveInclusion hS hU)).inv_hom_id
    rw [hComp, simplicialPresheafMappingPrecomp_id]
    exact simplicialGeometricWeakEquivalences.id_mem _
  · have hUbot : U = botB := by
      rcases paracompactOpens_sierpinski_eq_bot_or_top U with rfl | rfl
      · rfl
      · exfalso
        obtain ⟨W, hWS, htW⟩ := hCover ⟨Sierpinski.openPt, trivial⟩
        rcases paracompactOpens_sierpinski_eq_bot_or_top W with rfl | rfl
        · exact htW
        · exact hUS hWS
    subst hUbot
    have hSempty : S = ∅ := by
      ext V; refine ⟨fun hVS ↦ ?_, fun h ↦ False.elim h⟩
      rcases paracompactOpens_sierpinski_eq_bot_or_top V with rfl | rfl
      · exact hUS hVS
      · exact not_topB_le_botB (hU topB hVS)
    subst hSempty
    let : LinearOrder PEmpty.{1} :=
      { le := fun a _ ↦ PEmpty.elim a
        lt := fun a _ ↦ PEmpty.elim a
        le_refl := fun a ↦ PEmpty.elim a
        le_trans := fun a _ _ ↦ PEmpty.elim a
        le_antisymm := fun a _ ↦ PEmpty.elim a
        le_total := fun a _ ↦ PEmpty.elim a
        lt_iff_le_not_ge := fun a _ ↦ PEmpty.elim a
        toDecidableLE := fun a _ ↦ PEmpty.elim a
        toDecidableEq := fun a _ ↦ PEmpty.elim a
        toDecidableLT := fun a _ ↦ PEmpty.elim a
        min := fun a _ ↦ PEmpty.elim a
        max := fun a _ ↦ PEmpty.elim a
        min_def := fun a _ ↦ PEmpty.elim a
        max_def := fun a _ ↦ PEmpty.elim a }
    have hGen : GeneratesCoveringSieve (PEmpty.elim : PEmpty.{1} → B) ∅ := fun V ↦
      ⟨fun h ↦ False.elim h, fun ⟨i, _⟩ ↦ PEmpty.elim i⟩
    rw [isLocalAtCoveringSieve_iff_coveringNerveRestriction G hKanG hS hU hGen]
    have hWC_src : IsWeaklyContractible (G.obj (op botB)) := by
      have hBotEq : F_nonContractible.obj (op botB) = (Δ[1] : SSet.{0}) := by
        simp [F_nonContractible, twoObjPresheaf, isTopB_botB]
      have hWC0 : IsWeaklyContractible (F_nonContractible.obj (op botB)) := by
        rw [hBotEq]; exact isWeaklyContractible_stdSimplex ⦋1⦌
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_unit _)).1 hWC0
    have hTerm_tgt : IsTerminal
        (coveringNerveEval G (PEmpty.elim : PEmpty.{1} → B)) := by
      refine IsTerminal.ofUniqueHom (fun K ↦ {
        app := fun n ↦ TypeCat.ofHom fun _ ↦
          { app := fun W ↦
              { app := fun m ↦ TypeCat.ofHom fun z ↦
                  PEmpty.elim (orderedSimplexEquiv m.unop z.1 0).1
                naturality := fun _ _ _ ↦ by
                  apply ConcreteCategory.hom_ext; intro z
                  exact PEmpty.elim (orderedSimplexEquiv _ z.1 0).1 }
            naturality := fun _ _ _ ↦ by
              apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
              exact PEmpty.elim (orderedSimplexEquiv _ z.1 0).1 }
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          apply NatTrans.ext; funext W; apply NatTrans.ext; funext m
          apply ConcreteCategory.hom_ext; intro z
          exact PEmpty.elim (orderedSimplexEquiv _ z.1 0).1 }) ?_
      intro K f
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
      apply NatTrans.ext; funext W; apply NatTrans.ext; funext m
      apply ConcreteCategory.hom_ext; intro z
      exact PEmpty.elim (orderedSimplexEquiv _ z.1 0).1
    have hWC_tgt : IsWeaklyContractible
        (coveringNerveEval G (PEmpty.elim : PEmpty.{1} → B)) := by
      let e := IsTerminal.uniqueUpToIso hTerm_tgt stdSimplex.isTerminalObj₀
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (isWeakHomotopyEquivalence_of_isIso (toTop.map e.hom))).2
        (isWeaklyContractible_stdSimplex ⦋0⦌)
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from (G.obj (op botB)))) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hWC_src
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from
          (coveringNerveEval G (PEmpty.elim : PEmpty.{1} → B)))) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hWC_tgt
    let hEmptyLe : ∀ i : PEmpty.{1}, (PEmpty.elim : PEmpty.{1} → B) i ≤ botB :=
      fun i ↦ PEmpty.elim i
    have hComp : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (coveringNerveRestriction G hEmptyLe) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (stdSimplex.isTerminalObj₀.from
            (coveringNerveEval G (PEmpty.elim : PEmpty.{1} → B))) =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (stdSimplex.isTerminalObj₀.from (G.obj (op botB))) := by
      rw [← Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext
        (_ ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (coveringNerveRestriction G hEmptyLe) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (stdSimplex.isTerminalObj₀.from
            (coveringNerveEval G (PEmpty.elim : PEmpty.{1} → B)))) := by
      rw [hComp]; infer_instance
    exact IsIso.of_isIso_comp_right
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (coveringNerveRestriction G hEmptyLe))
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from
          (coveringNerveEval G (PEmpty.elim : PEmpty.{1} → B))))

/-- **Positive witness for arbitrary-space HTT Lemma 7.1.4.2 on the Sierpiński space**:
on the non-Hausdorff, non-basis open `F_σ` site `paracompactOpens (TopCat.of Sierpinski)`, the
non-contractible projectively cofibrant homotopy sheaf `F_nonContractible` has a projective weak
equivalence unit `F_nonContractible ⟶ Sing_X(|F_nonContractible|_X)`. -/
theorem example_sierpinski_lemma_7_1_4_2_positive :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_nonContractible) := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant F_nonContractible := isCofibrant_F_nonContractible
  exact isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσ
    F_nonContractible isHomotopySheaf_F_nonContractible

/-- **Receiver witness**: `relativeSheafUnitWeakEquivalence_of_topCat` applies directly to the
non-Hausdorff Sierpiński space. -/
theorem example_sierpinski_relativeSheafUnitWeakEquivalence :
    RelativeSheafUnitWeakEquivalence X :=
  relativeSheafUnitWeakEquivalence_of_topCat X

/-! ### 5. Negative control on `Sierpinski`: dropping the homotopy-sheaf hypothesis fails -/

/-- Projectively cofibrant presheaf on `paracompactOpens Sierpinski` with `F_bad(⊤) = ∅` and
`F_bad(⊥) = ∂Δ[1]` (not weakly contractible at `⊥`). -/
private def F_bad : Bᵒᵖ ⥤ SSet.{0} :=
  twoObjPresheaf (⊥_ SSet.{0}) bd1 (initial.to bd1)

private theorem isCofibrant_F_bad :
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant F_bad := by
  have : Mono (initial.to bd1) := mono_initial_to_sset bd1
  exact isCofibrant_twoObjPresheaf (⊥_ SSet.{0}) bd1 (initial.to bd1)

/-- **Negative control on `Sierpinski`**: `F_bad` is projectively cofibrant, yet its adjunction
unit `F_bad ⟶ Sing_X(|F_bad|_X)` is **not** a projective weak equivalence (its component at `⊥`
maps `∂Δ[1]` to a terminal simplicial set) and `F_bad` is **not** a homotopy sheaf. -/
theorem example_sierpinski_lemma_7_1_4_2_negative :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    ¬ WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_bad) ∧
    ¬ IsHomotopySheaf (basisOpensCover (B := B)) F_bad := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  have hNotWeq : ¬ WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_bad) := by
    intro hW
    have hBot : simplicialGeometricWeakEquivalences
        (((relativeRealizationAdjunction X B).unit.app F_bad).app (op botB)) := by
      have h := (weakEquivalence_iff _).1 hW
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
      exact h (op botB)
    have hTerm : IsTerminal
        ((((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
          ((relativeRealizationFunctor X B).obj F_bad))).obj (op botB)) := by
      refine IsTerminal.ofUniqueHom (fun K ↦ {
        app := fun m ↦ TypeCat.ofHom fun _ ↦
          ⟨⟨fun q ↦ False.elim q.1.2, continuous_iff_continuousAt.2 fun q ↦ False.elim q.1.2⟩,
            fun q ↦ False.elim q.1.2⟩
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          apply Subtype.ext; apply ContinuousMap.ext; intro q; exact False.elim q.1.2 }) ?_
      intro K f
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro _
      apply Subtype.ext; apply ContinuousMap.ext; intro q; exact False.elim q.1.2
    have hWC_tgt : IsWeaklyContractible
        ((((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
          ((relativeRealizationFunctor X B).obj F_bad))).obj (op botB)) := by
      let e := IsTerminal.uniqueUpToIso hTerm stdSimplex.isTerminalObj₀
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (isWeakHomotopyEquivalence_of_isIso (toTop.map e.hom))).2
        (isWeaklyContractible_stdSimplex ⦋0⦌)
    have hWC_src : IsWeaklyContractible (F_bad.obj (op botB)) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hBot).2 hWC_tgt
    have hEq : F_bad.obj (op botB) = bd1 := by
      simp [F_bad, twoObjPresheaf, isTopB_botB]
    rw [hEq] at hWC_src
    exact not_isWeaklyContractible_boundary1 hWC_src
  refine ⟨hNotWeq, fun hSheaf ↦ ?_⟩
  have : IsCofibrant F_bad := isCofibrant_F_bad
  exact hNotWeq (isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσ F_bad hSheaf)

end

end HigherToposTheory.Examples.ParacompactSheafificationLocality
