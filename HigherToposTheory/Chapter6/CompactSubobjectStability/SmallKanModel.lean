module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
public import HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.SmallCartesianTotal
public import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.SmallInnerHornMaps
import HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
import all HigherToposTheory.Chapter5.SmallCartesianTotal
import all HigherToposTheory.Chapter5.SmallInnerHornMaps
import all HigherToposTheory.Chapter5.SmallQuasicategoryReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.SmallObject.Construction

/-!
# Small Kan models, retract smallness, and filtered slice cofinality

Foundational smallness and homotopy-type lemmas supporting
[HTT Proposition 5.4.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444),
[HTT Lemma 5.4.7.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474),
and [HTT Proposition 5.4.7.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=473):

* `smallKanReplacement`: countable horn-attachment Kan replacement preserving `IsKappaSmall`
  for uncountable regular `τ`.
* `exists_isKappaSmall_kanModel_of_retract`: any Kan complex that is a retract in
  `toKanHomotopyCategory` of a `τ`-small Kan complex admits a `τ`-small Kan model
  (via `minimalModel` and `IsMinimalQuasicategory.isIso_of_categoricalEquivalences`).
* `isKappaSmall_undercategory_const`, `isKappaSmall_pullback`, and
  `isEssentiallySmallSpace_of_isKappaSmall_kanModel`.
* `kanIso_rightMappingSpace_filteredColimit`: for a `κ`-compact generator `f(b)` and a
  `κ`-filtered colimit `c : K▷ ⟶ X` factoring through `d ≫ f` with apex `y`, the right
  mapping space `Hom^R_X(f(b), y)` is isomorphic in `toKanHomotopyCategory` to `K ×_B B_{b/}`.
* `isCofinal_toSlicePullback_of_filteredColimit`: when `K = nerve (ULift A)` is a `κ`-filtered
  poset, the canonical lift `φ : K ⟶ B_{/y}` is cofinal (`IsCofinal φ`).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Small Kan replacement -/

section SmallKanReplacement

private abbrev AllHornIndex := Σ n : ℕ, Fin (n + 2)

private abbrev allHornInclusion (i : AllHornIndex) :
    (Λ[i.1 + 1, i.2] : SSet.{u}) ⟶ Δ[i.1 + 1] :=
  Λ[i.1 + 1, i.2].ι

private abbrev KanCell (X : SSet.{u}) :=
  SmallObject.FunctorObjIndex allHornInclusion (terminal.from X)

private theorem hasCardinalLT_allHornMaps {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ)
    (n : ℕ) (i : Fin (n + 2)) :
    HasCardinalLT ((Λ[n + 1, i] : SSet.{u}) ⟶ X) κ := by
  classical
  cases n with
  | zero =>
    refine (hasCardinalLT_simplices hX 0).of_injective
      (fun f ↦ f.app (op ⦋0⦌) (SSet.horn.face i i.rev (by fin_cases i <;> decide))) ?_
    intro f g h
    exact SSet.horn.hom_ext f g fun j hj ↦ by
      have hj' : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
      subst hj'
      exact h
  | succ m =>
    exact hasCardinalLT_hornMaps hκ hX m i

private theorem hasCardinalLT_kanCells {X : SSet.{u}} {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) : HasCardinalLT (KanCell X) κ := by
  have hAll : HasCardinalLT (Σ i : AllHornIndex, (Λ[i.1 + 1, i.2] : SSet.{u}) ⟶ X) κ := by
    have hIdx : HasCardinalLT AllHornIndex κ :=
      hasCardinalLT_sigma (fun n : ℕ ↦ Fin (n + 2)) κ
        (by simpa [HasCardinalLT] using hκ)
        (fun n ↦ hasCardinalLT_of_finite (Fin (n + 2)) κ hκ.le)
    exact hasCardinalLT_sigma _ κ hIdx (fun i ↦ hasCardinalLT_allHornMaps hκ hX i.1 i.2)
  refine hAll.of_injective (fun c : KanCell X ↦ ⟨c.i, c.t⟩) ?_
  rintro ⟨i, t, b, w⟩ ⟨i', t', b', w'⟩ h
  cases h
  have : b = b' := Subsingleton.elim _ _
  subst b'
  rfl

private abbrev attachAllHorns (X : SSet.{u}) : SSet.{u} :=
  SmallObject.functorObj allHornInclusion (terminal.from X)

private abbrev attachAllHornsInclusion (X : SSet.{u}) :
    X ⟶ attachAllHorns X :=
  SmallObject.ιFunctorObj allHornInclusion (terminal.from X)

private abbrev attachAllHornsCell {X : SSet.{u}} (c : KanCell X) :
    (Δ[c.i.1 + 1] : SSet.{u}) ⟶ attachAllHorns X :=
  Sigma.ι (SmallObject.functorObjTgtFamily allHornInclusion (terminal.from X)) c ≫
    SmallObject.ρFunctorObj allHornInclusion (terminal.from X)

private theorem attachAllHorns_cellular (X : SSet.{u}) :
    (coproducts.{u} SSet.anodyneExtensions.{u}).pushouts (attachAllHornsInclusion X) := by
  refine pushouts_monotone (coproducts_monotone ?_) _
    (SmallObject.attachCellsιFunctorObj allHornInclusion (terminal.from X)).pushouts_coproducts
  rintro _ _ _ ⟨i⟩
  exact SSet.anodyneExtensions.horn_ι i.2

private theorem isKappaSmall_attachAllHorns {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) :
    IsKappaSmall (attachAllHorns X) κ := by
  let A : Option (KanCell X) → (attachAllHorns X).Subcomplex :=
    fun i ↦ i.elim (Subcomplex.range (attachAllHornsInclusion X))
      (fun c ↦ Subcomplex.range (attachAllHornsCell c))
  have hcover : (⨆ i, A i) = ⊤ := by
    ext n x
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
    have sq := ((evaluation _ _).obj n).map_isPushout
      (SmallObject.functorObj_isPushout allHornInclusion (terminal.from X))
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout sq x
    · exact ⟨none, y, hy⟩
    · have hy' : x ∈ (Subcomplex.range
          (SmallObject.ρFunctorObj allHornInclusion (terminal.from X))).obj n := ⟨y, hy⟩
      rw [range_eq_iSup_sigma_ι, Subfunctor.iSup_obj, Set.mem_iUnion] at hy'
      obtain ⟨i, hi⟩ := hy'
      exact ⟨some i, hi⟩
  have hs := IsKappaSmall.iSup A
    ((hasCardinalLT_option_iff _ _ hκ.le).2 (hasCardinalLT_kanCells hκ hX)) (by
      intro i
      cases i with
      | none => exact isKappaSmall_range hX _
      | some c =>
        exact hasCardinalLT_of_finite (Subcomplex.range (attachAllHornsCell c)).toSSet.N κ hκ.le)
  rw [hcover] at hs
  exact hs.of_mono (Subcomplex.topIso (attachAllHorns X)).inv

private abbrev kanReplStage (K : SSet.{u}) : ℕ → SSet.{u} :=
  Nat.rec K (fun _ X ↦ attachAllHorns X)

private abbrev kanReplSequence (K : SSet.{u}) : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (fun n ↦ attachAllHornsInclusion (kanReplStage K n))

private theorem kanReplSequence_map_succ (K : SSet.{u}) (n : ℕ) :
    (kanReplSequence K).map (homOfLE (Nat.le_add_right n 1)) =
      attachAllHornsInclusion (kanReplStage K n) :=
  Functor.ofSequence_map_homOfLE_succ (X := kanReplStage K) _ n

/-- Countable horn-attachment Kan replacement preserving `IsKappaSmall` for uncountable regular
cardinals. -/
def smallKanReplacement (K : SSet.{u}) : SSet.{u} :=
  colimit (kanReplSequence K)

/-- The canonical anodyne map `K ⟶ smallKanReplacement K`. -/
def smallKanReplacementUnit (K : SSet.{u}) : K ⟶ smallKanReplacement K :=
  colimit.ι (kanReplSequence K) 0

private def kanReplCellularComposition (K : SSet.{u}) :
    ((coproducts.{u} SSet.anodyneExtensions.{u}).pushouts).TransfiniteCompositionOfShape
      ℕ (smallKanReplacementUnit K) where
  F := kanReplSequence K
  isoBot := Iso.refl K
  incl := (colimit.cocone (kanReplSequence K)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  map_mem n _ := by
    change (coproducts.{u} SSet.anodyneExtensions.{u}).pushouts
      ((kanReplSequence K).map (homOfLE (Nat.le_add_right n 1)))
    rw [kanReplSequence_map_succ]
    exact attachAllHorns_cellular _

attribute [local instance] Cardinal.orderBotAleph0OrdToType in
theorem anodyneExtensions_smallKanReplacementUnit (K : SSet.{u}) :
    SSet.anodyneExtensions (smallKanReplacementUnit K) := by
  have hStep : (coproducts.{u} SSet.anodyneExtensions.{u}).pushouts ≤
      SSet.anodyneExtensions.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  exact SSet.anodyneExtensions.{u}.transfiniteCompositionsOfShape_le _ _
    ⟨((kanReplCellularComposition K).ofLE hStep).ofOrderIso e.symm⟩

theorem simplicialGeometricWeakEquivalences_smallKanReplacementUnit (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (smallKanReplacementUnit K) :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_smallKanReplacementUnit K)

instance (K : SSet.{u}) : (smallKanReplacement K).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  obtain ⟨m, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u}
    (colimit.isColimit (kanReplSequence K)) f
  let c : KanCell (kanReplStage K m) := ⟨⟨n, i⟩, g, terminal.from _, Subsingleton.elim _ _⟩
  refine ⟨attachAllHornsCell c ≫ colimit.ι (kanReplSequence K) (m + 1), ?_⟩
  have hc : Λ[n + 1, i].ι ≫ attachAllHornsCell c =
      g ≫ attachAllHornsInclusion (kanReplStage K m) := c.comm
  have hm := colimit.w (kanReplSequence K) (homOfLE (Nat.le_add_right m 1))
  rw [kanReplSequence_map_succ] at hm
  change g ≫ colimit.ι (kanReplSequence K) m = f at hg
  have hgm := congrArg (g ≫ ·) hm.symm
  have hgc := congrArg (· ≫ colimit.ι (kanReplSequence K) (m + 1)) hc.symm
  exact (hg.symm.trans (hgm.trans ((Category.assoc g _ _).symm.trans (hgc.trans (Category.assoc _ _ _))))).symm

theorem isKappaSmall_smallKanReplacement {K : SSet.{u}} {τ : Cardinal.{v}}
    (hτreg : τ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hK : IsKappaSmall K τ) :
    IsKappaSmall (smallKanReplacement K) τ := by
  let : Fact τ.IsRegular := ⟨hτreg⟩
  have hstage (n : ℕ) : IsKappaSmall (kanReplStage K n) τ := by
    induction n with
    | zero => exact hK
    | succ n ih => exact isKappaSmall_attachAllHorns hτ ih
  let c := colimit.cocone (kanReplSequence K)
  have hcover : (⨆ n, Subcomplex.range (c.ι.app n)) = ⊤ :=
    iSup_range_eq_top_of_isColimit (colimit.isColimit (kanReplSequence K))
  have hs := IsKappaSmall.iSup (fun n ↦ Subcomplex.range (c.ι.app n))
    (show HasCardinalLT ℕ τ by simpa [HasCardinalLT] using hτ)
    (fun n ↦ isKappaSmall_range (hstage n) (c.ι.app n))
  rw [hcover] at hs
  change IsKappaSmall (colimit (kanReplSequence K)) τ
  exact hs.of_mono (Subcomplex.topIso (colimit (kanReplSequence K))).inv

end SmallKanReplacement

/-! ### Retract stability, smallness of slices/pullbacks, and universe transfer -/

section SmallnessHelpers

/-- Any Kan complex that is a retract in `toKanHomotopyCategory` of a `τ`-small Kan complex
admits a `τ`-small minimal Kan model. -/
theorem exists_isKappaSmall_kanModel_of_retract {Z A : SSet.{u}} [Z.KanComplex] [A.KanComplex]
    {τ : Cardinal.{v}} (hA : IsKappaSmall A τ)
    (hRet : Nonempty (Retract (toKanHomotopyCategory.{u}.obj Z) (toKanHomotopyCategory.{u}.obj A))) :
    ∃ M : KanCat.{u}, IsKappaSmall M.obj τ ∧
      Nonempty (toKanHomotopyCategory.{u}.obj M.obj ≅ toKanHomotopyCategory.{u}.obj Z) := by
  obtain ⟨ret⟩ := hRet
  obtain ⟨i, hi⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory ret.i
  obtain ⟨p, hp⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory ret.r
  let q := terminal.from Z
  let : InnerFibration q := (SSet.quasicategory_iff_innerFibration Z).1 inferInstance
  let M := (minimalModel q).toSSet
  let ι : M ⟶ Z := (minimalModel q).ι
  let r : Z ⟶ M := minimalModelRetraction q
  have hιr : ι ≫ r = 𝟙 M := ι_minimalModelRetraction q
  have hMin : IsMinimalQuasicategory M := by
    have w : terminal.from M = ι ≫ q := terminal.hom_ext _ _
    change IsMinimalInnerFibration (terminal.from M)
    rw [w]
    exact isMinimalInnerFibration_minimalModel q
  have hMkan : M.KanComplex := by
    apply (kanComplex_iff_hornFilling M).2
    intro n j f
    obtain ⟨g, hg⟩ := (kanComplex_iff_hornFilling Z).1 inferInstance n j (f ≫ ι)
    exact ⟨g ≫ r, by rw [← Category.assoc, hg, Category.assoc, hιr, Category.comp_id]⟩
  have hιEq : SSet.categoricalEquivalences ι := minimalModelEquivalence q
  let g : M ⟶ M := (ι ≫ i) ≫ (p ≫ r)
  have hgKan : IsIso (toKanHomotopyCategory.{u}.map g) := by
    have hmap : toKanHomotopyCategory.{u}.map g = 𝟙 _ := by
      dsimp only [g]
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hi, hp, Category.assoc,
        ← Category.assoc ret.i ret.r, ret.retract, Category.id_comp, ← Functor.map_comp, hιr]
      exact toKanHomotopyCategory.{u}.map_id M
    rw [hmap]
    infer_instance
  have hgCat : SSet.categoricalEquivalences g :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan g).1 hgKan)
  let : IsIso g := hMin.isIso_of_categoricalEquivalences hMin hgCat
  have hSplit : (ι ≫ i) ≫ ((p ≫ r) ≫ inv g) = 𝟙 M := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  let : Epi ((p ≫ r) ≫ inv g) := SplitEpi.epi ⟨ι ≫ i, hSplit⟩
  have hMsmall : IsKappaSmall M τ := hasCardinalLT_nonDegenerate_of_epi ((p ≫ r) ≫ inv g) hA
  have hιIso : IsIso (toKanHomotopyCategory.{u}.map ι) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hιEq
  exact ⟨⟨M, hMkan⟩, hMsmall, ⟨asIso (toKanHomotopyCategory.{u}.map ι)⟩⟩

private theorem isKappaSmall_of_degrees' {X : SSet.{u}} {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hX : ∀ n : ℕ, HasCardinalLT (X _⦋n⦌) τ) :
    IsKappaSmall X τ := by
  refine (hasCardinalLT_sigma _ τ (show HasCardinalLT ℕ τ from by simpa [HasCardinalLT] using hτ) hX).of_injective
    (fun x : X.N ↦ ⟨x.dim, x.simplex⟩) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : X.nonDegenerate n ↦ SSet.N.mk z.1 z.2)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

/-- For uncountable regular `τ`, the point undercategory `B_{b/}` of a `τ`-small simplicial set `B`
is `τ`-small. -/
theorem isKappaSmall_undercategory_const {B : SSet.{u}} {τ : Cardinal.{v}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ) (hB : IsKappaSmall B τ) (b : B _⦋0⦌) :
    IsKappaSmall (simplicialUndercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) τ := by
  apply isKappaSmall_of_degrees' hτ
  intro n
  refine (hasCardinalLT_simplices hB (0 + n + 1)).of_injective
    (fun s ↦ SSet.yonedaEquiv ((simplicialJoinStdIso 0 n).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const b) Δ[n] (SSet.yonedaEquiv.symm s)).val)) ?_
  intro s₁ s₂ h
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv (SSet.const b) Δ[n]).injective
  apply Subtype.ext
  exact (cancel_epi (simplicialJoinStdIso 0 n).inv).1 (SSet.yonedaEquiv.injective h)

/-- For uncountable regular `τ`, a pullback of `τ`-small simplicial sets is `τ`-small. -/
theorem isKappaSmall_pullback {A B C : SSet.{u}} (p : A ⟶ C) (q : B ⟶ C)
    {τ : Cardinal.{v}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    (hA : IsKappaSmall A τ) (hB : IsKappaSmall B τ) :
    IsKappaSmall (pullback p q) τ := by
  apply isKappaSmall_of_degrees' hτ
  intro n
  have hProd : HasCardinalLT (A _⦋n⦌ × B _⦋n⦌) τ :=
    hasCardinalLT_prod hτ.le (hasCardinalLT_simplices hA n) (hasCardinalLT_simplices hB n)
  refine hProd.of_injective (fun s ↦ ((pullback.fst p q).app (op ⦋n⦌) s,
      (pullback.snd p q).app (op ⦋n⦌) s)) ?_
  intro s₁ s₂ h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (Prod.mk.inj h).1
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (Prod.mk.inj h).2

/-- A `τ`-small simplicial set (`τ : Cardinal.{u}`) is degreewise `u`-small. -/
theorem small_of_isKappaSmall {A : SSet.{u + 1}} {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hA : IsKappaSmall A τ) : FunctorToTypes.Small.{u} A := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  intro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    have hlt : HasCardinalLT (A _⦋n⦌) τ := hasCardinalLT_simplices hA n
    have hle : Cardinal.mk (A _⦋n⦌) ≤ Cardinal.mk (ULift.{u + 1, u} τ.out) := by
      have h1 : Cardinal.lift.{u, u + 1} (Cardinal.mk (A _⦋n⦌)) < Cardinal.lift.{u + 1, u} τ := hlt
      rw [Cardinal.lift_id'.{u, u + 1}] at h1
      rw [Cardinal.mk_uLift, Cardinal.mk_out]
      exact h1.le
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
    exact small_of_injective (f := fun x ↦ (f x).down) (fun x y h ↦ f.injective (ULift.ext h))

/-- If a Kan complex `Z : SSet.{u + 1}` is weakly equivalent to a `τ`-small Kan complex for some
`τ : Cardinal.{u}`, then `Z` is essentially `u`-small (`IsEssentiallySmallSpace.{u} Z`). -/
theorem isEssentiallySmallSpace_of_isKappaSmall_kanModel {Z : SSet.{u + 1}} [Z.KanComplex]
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hM : ∃ A : KanCat.{u + 1}, IsKappaSmall A.obj τ ∧
      Nonempty (toKanHomotopyCategory.{u + 1}.obj A.obj ≅ toKanHomotopyCategory.{u + 1}.obj Z)) :
    IsEssentiallySmallSpace.{u} Z := by
  obtain ⟨A, hA, ⟨e⟩⟩ := hM
  let : A.obj.KanComplex := A.property
  let : FunctorToTypes.Small.{u} A.obj := small_of_isKappaSmall hτ hA
  obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory e.hom
  have hfIso : IsIso (toKanHomotopyCategory.map f) := by
    rw [hf]; infer_instance
  exact ⟨A.obj, inferInstance, inferInstance, f,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hfIso⟩

/-- Characterization of `IsEssentiallyCardinalSmallSpace.{u + 1, u} τ (spaces.ofKan ⟨Z, _⟩)`
in terms of `toKanHomotopyCategory.{u + 1}` models. -/
theorem isEssentiallyCardinalSmallSpace_ofKan_iff {Z : SSet.{u + 1}} [Z.KanComplex]
    {τ : Cardinal.{u}} (hτ : τ.IsRegular) :
    IsEssentiallyCardinalSmallSpace.{u + 1, u} τ (spaces.ofKan ⟨Z, inferInstance⟩) ↔
      ∃ A : KanCat.{u + 1}, IsKappaSmall A.obj τ ∧
        Nonempty (toKanHomotopyCategory.{u + 1}.obj A.obj ≅ toKanHomotopyCategory.{u + 1}.obj Z) := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    rw [spaces.vertexEquiv_ofKan] at e
    let : A.obj.KanComplex := A.property
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A.obj).KanComplex := kanComplex_ulift A.obj
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).KanComplex := kanComplex_ulift Z
    obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization
      toKanHomotopyCategory.{u + 2} e.hom
    have hfIso : IsIso (toKanHomotopyCategory.{u + 2}.map f) := by rw [hf]; infer_instance
    have hfGeom : simplicialGeometricWeakEquivalences f :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hfIso
    let g : A.obj ⟶ Z :=
      { app d := TypeCat.ofHom fun x ↦ (f.app d (ULift.up.{u + 2, u + 1} x)).down
        naturality d₁ d₂ u := by
          apply ConcreteCategory.hom_ext
          intro x
          exact congrArg ULift.down
            (congrArg (fun k : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A.obj).obj d₁ ⟶
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).obj d₂ ↦
              k (ULift.up.{u + 2, u + 1} x)) (f.naturality u)) }
    have hg : (SSet.uliftFunctor.{u + 2, u + 1}).map g = f := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨x⟩
      rfl
    have hgGeom : simplicialGeometricWeakEquivalences g := by
      rw [← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} g, hg]
      exact hfGeom
    have hgIso : IsIso (toKanHomotopyCategory.{u + 1}.map g) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1 hgGeom
    exact ⟨A, hA, ⟨asIso (toKanHomotopyCategory.{u + 1}.map g)⟩⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    let : A.obj.KanComplex := A.property
    obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory.{u + 1} e.hom
    have hgIso : IsIso (toKanHomotopyCategory.{u + 1}.map g) := by rw [hg]; infer_instance
    have hgGeom : simplicialGeometricWeakEquivalences g :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2 hgIso
    have hLift : simplicialGeometricWeakEquivalences ((SSet.uliftFunctor.{u + 2, u + 1}).map g) :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} g).2 hgGeom
    have hLiftIso : IsIso (toKanHomotopyCategory.{u + 2}.map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map g)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hLift
    refine ⟨A, hA, ⟨?_⟩⟩
    rw [spaces.vertexEquiv_ofKan]
    exact asIso (toKanHomotopyCategory.{u + 2}.map ((SSet.uliftFunctor.{u + 2, u + 1}).map g))

/-- Converting an `IsEssentiallyCardinalSmallSpace` bound on a Kan complex `Z` into a `τ`-small
quasicategory categorical-equivalence model `Q ⟶ Z` (for HTT Proposition 5.4.1.4). -/
theorem exists_smallCategoricalModel_of_kanModel {Z : SSet.{u + 1}} [Z.KanComplex]
    {τ : Cardinal.{u}}
    (hM : ∃ A : KanCat.{u + 1}, IsKappaSmall A.obj τ ∧
      Nonempty (toKanHomotopyCategory.{u + 1}.obj A.obj ≅ toKanHomotopyCategory.{u + 1}.obj Z)) :
    ∃ (Q : SSet.{u + 1}) (g : Q ⟶ Z),
      Q.Quasicategory ∧ IsKappaSmall Q τ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  obtain ⟨A, hA, ⟨e⟩⟩ := hM
  let : A.obj.KanComplex := A.property
  obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory.{u + 1} e.hom
  have hgIso : IsIso (toKanHomotopyCategory.{u + 1}.map g) := by rw [hg]; infer_instance
  have hgCat : SSet.categoricalEquivalences g :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan g).1 hgIso)
  exact ⟨A.obj, g, inferInstance, hA,
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g hgCat⟩

end SmallnessHelpers

/-! ### Mapping spaces of κ-filtered colimits from κ-compact generators -/

section FilteredColimitMappingSpaces

set_option backward.isDefEq.respectTransparency false in
/-- When `f : B ⟶ X` is fully faithful and `d : K ⟶ B`, the induced map of left fibrations
`K ×_B B_{b/} ⟶ K ×_X X_{f(b)/}` is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_pullback_undercategory_of_fullyFaithful
    {K B X : SSet.{u}} [B.Quasicategory] [X.Quasicategory]
    (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f) (d : K ⟶ B) (b : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (pullback.lift
        (f := simplicialUndercategoryProjection
          (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X))
        (g := d ≫ f)
        (pullback.fst (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) d ≫
          simplicialUndercategoryChange (r := SSet.const (f.app (op ⦋0⦌) b))
            (SSet.const b) (𝟙 (Δ[0] : SSet.{u})) f
            (by rw [Category.id_comp, SSet.const_comp]))
        (pullback.snd (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) d)
        (by
          rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
            pullback.condition, Category.assoc])) := by
  let pB := simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  let pX := simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X)
  let qB := pullback.snd pB d
  let qX := pullback.snd pX (d ≫ f)
  have hqB : leftFibrations qB :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pB d)
      ((isLeftFibration_iff_leftFibrations pB).1 (isLeftFibration_simplicialUndercategoryProjection _))
  have hqX : leftFibrations qX :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pX (d ≫ f))
      ((isLeftFibration_iff_leftFibrations pX).1 (isLeftFibration_simplicialUndercategoryProjection _))
  let m : Over.mk qB ⟶ Over.mk qX :=
    sliceRestrictionMap (SSet.const b) d f (𝟙 Δ[0]) (by rw [Category.id_comp, SSet.const_comp]) rfl
  have hcov : covariantHEquivalences K m := by
    rw [covariantHEquivalences_iff_geometric_vertexFibres m hqB hqX]
    intro v
    let W := simplicialGeometricWeakEquivalences.{u}
    change W _
    refine (W.cancel_right_of_respectsIso _
      (sliceRestrictionFiberIso (SSet.const (f.app (op ⦋0⦌) b)) (d ≫ f) v).hom).mp ?_
    rw [sliceRestrictionFiberIso_naturality, W.cancel_left_of_respectsIso]
    obtain ⟨k, rfl⟩ : ∃ k : K _⦋0⦌, SSet.const k = v :=
      ⟨SSet.yonedaEquiv v, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    let bk := d.app (op ⦋0⦌) k
    have hdk : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ d = SSet.const bk := SSet.const_comp k d
    have hAux : ∀ (a : (Δ[0] : SSet.{u}) ⟶ B) (a' : (Δ[0] : SSet.{u}) ⟶ X) (ha : a ≫ f = a'),
        simplicialGeometricWeakEquivalences
          (simplicialUndercategoryFiberChange (r := SSet.const (f.app (op ⦋0⦌) b))
            (SSet.const b) (𝟙 Δ[0]) f (by rw [Category.id_comp, SSet.const_comp]) a ha) := by
      intro a a' ha
      obtain ⟨z, rfl⟩ : ∃ z : B _⦋0⦌, SSet.const z = a :=
        ⟨SSet.yonedaEquiv a, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
      have he : a' = SSet.const (f.app (op ⦋0⦌) z) := ha.symm.trans (SSet.const_comp z f)
      subst he
      have hff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp f).1
        hf b z
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
          f b z).2 hff)
    exact hAux (SSet.const k ≫ d) (SSet.const k ≫ d ≫ f) (by rw [Category.assoc])
  exact simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration m hqX hcov

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a left fibration `q : E ⟶ K▷` along the cone point inclusion `Δ[0] ⟶ K▷`
induces a geometric weak equivalence on total spaces. -/
theorem simplicialGeometricWeakEquivalences_pullback_rightConePoint {K E : SSet.{u}}
    (q : E ⟶ simplicialRightCone K) (hq : leftFibrations q) :
    simplicialGeometricWeakEquivalences (pullback.fst q (simplicialRightConePoint.app K)) :=
  simplicialGeometricWeakEquivalences_of_isCofinal
    ((isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K)).of_isPullback_isSmooth
      (IsPullback.of_hasPullback q (simplicialRightConePoint.app K)).flip
      (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations q).2 hq)))

set_option backward.isDefEq.respectTransparency false in
/-- For a `κ`-compact generator `f(b)` and a small `κ`-filtered colimit cone `c : K▷ ⟶ X`
factoring through `d ≫ f` with apex `y`, the right mapping space `Hom^R_X(f(b), y)` is
isomorphic in `toKanHomotopyCategory` to `K ×_B B_{b/}`. -/
theorem kanIso_rightMappingSpace_filteredColimit {K B X : SSet.{u + 1}}
    [B.Quasicategory] [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{u}} (hK : IsKappaFiltered K κ) (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (b : B _⦋0⦌) (hb : IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (d : K ⟶ B) (c : simplicialRightCone K ⟶ X)
    (hcd : simplicialRightConeDiagram.app K ≫ c = d ≫ f) (hc : IsColimitDiagram c)
    {y : X _⦋0⦌} (hy : simplicialRightConePoint.app K ≫ c = SSet.const y) :
    Nonempty (toKanHomotopyCategory.{u + 1}.obj
      (pullback (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)) d) ≅
      toKanHomotopyCategory.{u + 1}.obj (rightMappingSpace (f.app (op ⦋0⦌) b) y)) := by
  let fb := f.app (op ⦋0⦌) b
  let pB := simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let pX := simplicialUndercategoryProjection (SSet.const fb : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let q := pullback.snd pX c
  have hq : leftFibrations q :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pX c)
      ((isLeftFibration_iff_leftFibrations pX).1 (isLeftFibration_simplicialUndercategoryProjection _))
  -- Step 1: `K ×_B B_{b/} ⟶ K ×_X X_{fb/}` is a geometric weak equivalence.
  let φ₁ : pullback pB d ⟶ pullback pX (d ≫ f) := pullback.lift
    (pullback.fst pB d ≫ simplicialUndercategoryChange (r := SSet.const fb)
      (SSet.const b) (𝟙 Δ[0]) f (by rw [Category.id_comp, SSet.const_comp]))
    (pullback.snd pB d)
    (by rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
      pullback.condition, Category.assoc])
  have h₁ : IsIso (toKanHomotopyCategory.{u + 1}.map φ₁) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map φ₁).1
      (simplicialGeometricWeakEquivalences_pullback_undercategory_of_fullyFaithful f hf d b)
  -- Step 2: `K ×_X X_{fb/} ≅ K ×_{K▷} (K▷ ×_X X_{fb/}) ⟶ K▷ ×_X X_{fb/}` is a geometric weak equiv.
  let eBase : pullback pX (d ≫ f) ≅ pullback q (simplicialRightConeDiagram.app K) :=
    (eqToIso (congrArg (fun t ↦ pullback pX t) hcd.symm)) ≪≫
      (pullbackLeftPullbackSndIso pX c (simplicialRightConeDiagram.app K)).symm
  have h₂ : IsIso (toKanHomotopyCategory.{u + 1}.map
      (pullback.fst q (simplicialRightConeDiagram.app K))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((isColimitDiagram_compactTestCone_iff fb c).1 (hb.2 hK c hc))
  -- Step 3: `leftMappingSpace fb y ≅ Δ[0] ×_{K▷} (K▷ ×_X X_{fb/}) ⟶ K▷ ×_X X_{fb/}` is a weak equiv.
  let eUnd := simplicialUndercategoryIsoShared (SSet.const fb : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let ePt : pullback q (simplicialRightConePoint.app K) ≅ leftMappingSpace fb y :=
    pullbackLeftPullbackSndIso pX c (simplicialRightConePoint.app K) ≪≫
      eqToIso (congrArg (fun t ↦ pullback pX t) hy) ≪≫
      pullback.congrHom (simplicialUndercategoryIsoShared_projection _).symm rfl ≪≫
      (IsPullback.of_hasPullback (eUnd.hom ≫ joinExtensionsProjection (SSet.const fb))
        (SSet.const y)).isoPullback.symm ≪≫
      { hom := pullback.map (eUnd.hom ≫ joinExtensionsProjection _) (SSet.const y)
          (joinExtensionsProjection _) (SSet.const y) eUnd.hom (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
        inv := pullback.map (joinExtensionsProjection _) (SSet.const y)
          (eUnd.hom ≫ joinExtensionsProjection _) (SSet.const y) eUnd.inv (𝟙 _) (𝟙 _)
          (by rw [← Category.assoc, eUnd.inv_hom_id, Category.id_comp, Category.comp_id])
          ((Category.comp_id _).trans (Category.id_comp _).symm)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
  have h₃ : IsIso (toKanHomotopyCategory.{u + 1}.map
      (pullback.fst q (simplicialRightConePoint.app K))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_pullback_rightConePoint q hq)
  -- Step 4: `rightMappingSpace fb y ≃ leftMappingSpace fb y`.
  obtain ⟨rLR, hrLR⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace fb y
  have h₄ : IsIso (toKanHomotopyCategory.{u + 1}.map rLR) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map rLR).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hrLR)
  exact ⟨asIso (toKanHomotopyCategory.{u + 1}.map φ₁) ≪≫
    toKanHomotopyCategory.{u + 1}.mapIso eBase ≪≫
    asIso (toKanHomotopyCategory.{u + 1}.map (pullback.fst q (simplicialRightConeDiagram.app K))) ≪≫
    (asIso (toKanHomotopyCategory.{u + 1}.map (pullback.fst q (simplicialRightConePoint.app K)))).symm ≪≫
    toKanHomotopyCategory.{u + 1}.mapIso ePt ≪≫
    (asIso (toKanHomotopyCategory.{u + 1}.map rLR)).symm⟩

end FilteredColimitMappingSpaces

end

end HigherToposTheory
