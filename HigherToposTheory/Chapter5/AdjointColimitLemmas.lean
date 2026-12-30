module

public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.LeftFibrationTransport
public import HigherToposTheory.Chapter2.UndercategoryFibers
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import LeanFormalizations.Quasicategories.EdgeTransportComposition
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.UndercategoryFiberLimitHomotopy
import HigherToposTheory.Chapter2.UndercategoryFiberPushoutHomotopy
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedPrismFiltration
import HigherToposTheory.Chapter3.SimplicialCylinderPrismComparison
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EdgeTransportNaturality
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import LeanFormalizations.Quasicategories.TriangleEndpointEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Colimit preservation lemmas for correspondences over `Δ¹`

HTT Lemmas 5.2.3.1, 5.2.3.2, 5.2.3.3, and 5.2.3.4 (April 9, 2017, printed pp. 345–349,
[PDF pp. 363–367](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=363)), together with
the correspondence-level colimit-preservation theorem preparing Proposition 5.2.3.5.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse KanHomotopyCategory
  hasSimplicialHomotopyInverse_of_iso_square hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
  hasSimplicialHomotopyInverse_limMap_of_kanTowers
  isIso_kanHomotopyClass_of_isIso kanFibration_pullback_snd
  leftCylinderEndpoint rlp_monomorphisms_of_fibration_of_homotopyInverse
  rightAnodyneExtensions_cartesianPushoutProduct
  ι₀_braiding_eq_leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Fiberwise trivial Kan fibration criterion for left fibrations -/

private theorem trivialKanFibrations_iff_rlp_monomorphisms {A B : SSet.{u}} (f : A ⟶ B) :
    trivialKanFibrations f ↔ (monomorphisms SSet.{u}).rlp f := by
  rw [trivialKanFibrations, SSet.rlp_monomorphisms]

/-- A left fibration `φ : X ⟶ Y` over a left fibration `q : Y ⟶ B` is a trivial Kan fibration
whenever for every vertex `b : Δ[0] ⟶ B`, the induced map on strict fibers
`pullback (φ ≫ q) b ⟶ pullback q b` has a simplicial homotopy inverse. -/
private theorem trivialKanFibrations_of_isLeftFibration_of_vertexFibers
    {X Y B : SSet.{u}} {φ : X ⟶ Y} {q : Y ⟶ B}
    (hφ : IsLeftFibration φ) (hq : IsLeftFibration q)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B,
      HasSimplicialHomotopyInverse
        (pullback.lift (pullback.fst (φ ≫ q) b ≫ φ) (pullback.snd (φ ≫ q) b)
          (by rw [Category.assoc, pullback.condition]) :
          pullback (φ ≫ q) b ⟶ pullback q b)) :
    trivialKanFibrations φ := by
  apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers φ hφ
  intro y
  let b : (Δ[0] : SSet.{u}) ⟶ B := y ≫ q
  let φb : pullback (φ ≫ q) b ⟶ pullback q b :=
    pullback.lift (pullback.fst (φ ≫ q) b ≫ φ) (pullback.snd (φ ≫ q) b)
      (by rw [Category.assoc, pullback.condition])
  have pb₁ : IsPullback φb (pullback.fst (φ ≫ q) b) (pullback.fst q b) φ := by
    have outer : IsPullback (φb ≫ pullback.snd q b) (pullback.fst (φ ≫ q) b) b (φ ≫ q) := by
      simpa only [φb, pullback.lift_snd] using (IsPullback.of_hasPullback (φ ≫ q) b).flip
    exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q b).flip
  have hφb_left : IsLeftFibration φb := fun n i hi ↦ by
    have : HasLiftingProperty (horn (n + 1) i).ι φ := hφ n i hi
    exact pb₁.flip.hasLiftingProperty (horn (n + 1) i).ι
  have hYb_kan : (pullback q b).KanComplex := by
    have : (Δ[0] : SSet.{u}).KanComplex :=
      (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hpb_left : IsLeftFibration (pullback.snd q b) := fun n i hi ↦ by
      have : HasLiftingProperty (horn (n + 1) i).ι q := hq n i hi
      exact (IsPullback.of_hasPullback q b).hasLiftingProperty (horn (n + 1) i).ι
    have : Fibration (pullback.snd q b) := fibration_of_isLeftFibration_of_kanComplex _ hpb_left
    exact isFibrant_of_fibration (pullback.snd q b)
  have : Fibration φb := fibration_of_isLeftFibration_of_kanComplex φb hφb_left
  have : (pullback (φ ≫ q) b).KanComplex := isFibrant_of_fibration φb
  have hφb_triv : (monomorphisms SSet.{u}).rlp φb := by
    obtain ⟨g, ⟨hg₁⟩, ⟨hg₂⟩⟩ := hfib b
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse φb g hg₁ hg₂
  let yb : (Δ[0] : SSet.{u}) ⟶ pullback q b := pullback.lift y (𝟙 _) rfl
  have hpb_comb : IsPullback
      (pullback.fst φb yb ≫ pullback.fst (φ ≫ q) b)
      (pullback.snd φb yb) φ y := by
    simpa only [yb, pullback.lift_fst] using (IsPullback.of_hasPullback φb yb).paste_horiz pb₁.flip
  have htriv_snd : (monomorphisms SSet.{u}).rlp (pullback.snd φb yb) :=
    fun _ _ i hi ↦ by
      have : HasLiftingProperty i φb := hφb_triv i hi
      exact (IsPullback.of_hasPullback φb yb).hasLiftingProperty i
  have htriv_term : (monomorphisms SSet.{u}).rlp (terminal.from (pullback φ y)) := by
    let e : pullback φ y ≅ pullback φb yb := hpb_comb.isoPullback.symm
    let e0 : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
      stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have heq : terminal.from (pullback φ y) = e.hom ≫ pullback.snd φb yb ≫ e0.hom :=
      terminal.hom_ext _ _
    rw [heq]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (rlp_of_isIso (monomorphisms SSet.{u}) _)
      ((monomorphisms SSet.{u}).rlp.comp_mem _ _ htriv_snd
        (rlp_of_isIso (monomorphisms SSet.{u}) _))
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htriv_term

private theorem isLeftFibration_of_isPullback {P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (hf : IsLeftFibration f) :
    IsLeftFibration b := fun n i hi ↦ by
  have : HasLiftingProperty (horn (n + 1) i).ι f := hf n i hi
  exact h.hasLiftingProperty (horn (n + 1) i).ι

private theorem hasSimplicialHomotopyInverse_of_trivialKanFibrations {A B : SSet.{u}}
    {f : A ⟶ B} (hf : trivialKanFibrations f) : HasSimplicialHomotopyInverse f :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms f
    ((trivialKanFibrations_iff_rlp_monomorphisms f).1 hf)

private theorem hasSimplicialHomotopyInverse_of_comp_right {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  let kA : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let kB : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let kC : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  have : IsIso (classOf (X := kB) (Y := kC) g) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  have : IsIso (classOf (X := kA) (Y := kB) f ≫ classOf (X := kB) (Y := kC) g) := by
    rw [← classOf_comp]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hfg
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kA) (Y := kB) f).1
    (IsIso.of_isIso_comp_right _ (classOf (X := kB) (Y := kC) g))

private theorem hasSimplicialHomotopyInverse_comp {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  let kA : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let kB : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let kC : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  have : IsIso (classOf (X := kA) (Y := kB) f) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  have : IsIso (classOf (X := kB) (Y := kC) g) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kA) (Y := kC) (f ≫ g)).1
    (by rw [classOf_comp (Y := kB)]; infer_instance)

/-! ### Section 2: Maps into `Δ[1]` and joins with initial vertex `0` -/

private abbrev deltaOneZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private abbrev deltaOneOne : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

private theorem deltaOneZero_eq_δ_one :
    deltaOneZero.{u} = stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem deltaOneOne_eq_δ_zero :
    deltaOneOne.{u} = stdSimplex.δ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

/-- A map `X ⟶ Δ[1]` is determined by its action on `0`-simplices. -/
private theorem hom_stdSimplex_one_ext {X : SSet.{u}} {f g : X ⟶ Δ[1]}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  let pt : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ i
  have hf := congrArg (fun x ↦ x 0) (ConcreteCategory.congr_hom (f.naturality pt.op) z)
  have hg := congrArg (fun x ↦ x 0) (ConcreteCategory.congr_hom (g.naturality pt.op) z)
  change (f.app (op ⦋0⦌) (X.map pt.op z)) 0 = (f.app (op ⦋d⦌) z) i at hf
  change (g.app (op ⦋0⦌) (X.map pt.op z)) 0 = (g.app (op ⦋d⦌) z) i at hg
  rw [← hf, ← hg, h]

/-- Two maps `simplicialJoin X Y ⟶ Δ[1]` agree if their restrictions to `X` and `Y` agree. -/
private theorem simplicialJoin_hom_stdSimplex_one_ext {X Y : SSet.{u}}
    {f g : simplicialJoin X Y ⟶ Δ[1]}
    (hl : simplicialJoinInl X Y ≫ f = simplicialJoinInl X Y ≫ g)
    (hr : simplicialJoinInr X Y ≫ f = simplicialJoinInr X Y ≫ g) : f = g := by
  apply hom_stdSimplex_one_ext
  intro z
  rcases simplicialJoin_vertex_mem_range X Y z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) y

/-- The canonical map `K ⋆ T ⟶ Δ[1]` sending `K` to `0` and `T` via `u : T ⟶ Δ[1]`. -/
private def initialZeroJoinMap {K T : SSet.{u}} (u : T ⟶ Δ[1]) :
    simplicialJoin K T ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ u) ≫
    (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))

private theorem initialZeroJoinMap_inl {K T : SSet.{u}} (u : T ⟶ Δ[1]) :
    simplicialJoinInl K T ≫ initialZeroJoinMap u =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [initialZeroJoinMap, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl]
  have h0 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = deltaOneZero := by
    rw [deltaOneZero_eq_δ_one, ← Functor.map_comp]
    apply congrArg stdSimplex.map
    decide
  rw [h0, deltaOneZero, SSet.comp_const]

private theorem initialZeroJoinMap_inr {K T : SSet.{u}} (u : T ⟶ Δ[1]) :
    simplicialJoinInr K T ≫ initialZeroJoinMap u = u := by
  rw [initialZeroJoinMap, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr]
  have h1 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 Δ[1] := by
    rw [← Functor.map_comp, ← stdSimplex.map_id]
    apply congrArg stdSimplex.map
    decide
  rw [h1, Category.comp_id]

/-- The canonical map `K ⋆ T ⟶ Δ[1]` sending `K` via `v : K ⟶ Δ[1]` and `T` to `1`. -/
private def terminalOneJoinMap {K T : SSet.{u}} (v : K ⟶ Δ[1]) :
    simplicialJoin K T ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (v ×ₘ stdSimplex.isTerminalObj₀.from T) ≫
    (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private theorem terminalOneJoinMap_inl {K T : SSet.{u}} (v : K ⟶ Δ[1]) :
    simplicialJoinInl K T ≫ terminalOneJoinMap v = v := by
  rw [terminalOneJoinMap, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl]
  have h0 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1] := by
    rw [← Functor.map_comp, ← stdSimplex.map_id]
    apply congrArg stdSimplex.map
    decide
  rw [h0, Category.comp_id]

private theorem terminalOneJoinMap_inr {K T : SSet.{u}} (v : K ⟶ Δ[1]) :
    simplicialJoinInr K T ≫ terminalOneJoinMap v =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [terminalOneJoinMap, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr]
  have h1 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = deltaOneOne := by
    rw [deltaOneOne_eq_δ_zero, ← Functor.map_comp]
    apply congrArg stdSimplex.map
    decide
  rw [h1, deltaOneOne, SSet.comp_const]

/-! ### Section 3: HTT Lemma 5.2.3.1 -/

section Lemma5231

private theorem simplicialUndercategoryChange_eq_joinExtensionsRestrict
    {A B X : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) :
    simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 X) (by simp) =
      LeanFormalizations.Quasicategories.joinExtensionsRestrict k p := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  let x : SSet.stdSimplex.obj d.unop ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm s
  have ht := (simplicialUndercategoryHomEquiv_change p k (𝟙 X) (r := k ≫ p) (by simp) x).trans
    (congrArg (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ ·) (Category.comp_id _))
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right,
    simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at ht
  exact ht

private theorem simplicialUndercategoryChange_eq_joinExtensionsPostcomp
    {B X Y : SSet.{u}} (p : B ⟶ X) (q : X ⟶ Y) :
    simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp) =
      LeanFormalizations.Quasicategories.joinExtensionsPostcomp p q := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  let x : SSet.stdSimplex.obj d.unop ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm s
  have ht := simplicialUndercategoryHomEquiv_change p (𝟙 B) q (r := p ≫ q) (by simp) x
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right,
    simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at ht
  have hid : simplicialJoinBifunctor.map (𝟙 B ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) = 𝟙 _ := by
    change simplicialJoinBifunctor.map (𝟙 (B, SSet.stdSimplex.obj d.unop)) = 𝟙 _
    exact simplicialJoinBifunctor.map_id _
  exact ht.trans (by rw [hid, Category.id_comp]; rfl)

private theorem simplicialUndercategoryChange_eq_joinExtensionsPostcomp_assoc
    {A B X Y : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ Y) :
    simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by simp) =
      LeanFormalizations.Quasicategories.joinExtensionsPostcomp (k ≫ p) q ≫
        (LeanFormalizations.Quasicategories.joinExtensionsAssocIso k p q).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  let x : SSet.stdSimplex.obj d.unop ⟶ simplicialUndercategory (k ≫ p) := SSet.yonedaEquiv.symm s
  have ht := simplicialUndercategoryHomEquiv_change (k ≫ p) (𝟙 A) q (r := k ≫ p ≫ q) (by simp) x
  rw [simplicialUndercategoryHomEquiv_stdSimplex_right,
    simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at ht
  have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) = 𝟙 _ := by
    change simplicialJoinBifunctor.map (𝟙 (A, SSet.stdSimplex.obj d.unop)) = 𝟙 _
    exact simplicialJoinBifunctor.map_id _
  refine ht.trans ?_
  rw [hid, Category.id_comp]
  change s.right ≫ q = (s.right ≫ q) ≫ 𝟙 Y
  rw [Category.comp_id]

/-- Point case (`K = Δ[0]`) of HTT Lemma 5.2.3.1 on strict vertex fibers over `1`:
if `e : Δ[1] ⟶ M` is a `q`-coCartesian edge and `d : Δ[0] ⟶ M` lies over `1`,
then `M_{e/} ×_M {d} ⟶ M_{(δ 1 ≫ e)/} ×_M {d}` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_undercategoryFiberRestrict_of_isCocartesianEdge
    {M : SSet.{u}} {q : M ⟶ Δ[1]} {e : (Δ[1] : SSet.{u}) ⟶ M}
    (he : IsCocartesianEdge q e)
    {d : (Δ[0] : SSet.{u}) ⟶ M} (hd : d ≫ q = deltaOneOne) :
    trivialKanFibrations
      (simplicialUndercategoryFiberRestrict e (stdSimplex.δ (1 : Fin 2)) d) := by
  have hcomp_triv : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2)) e q) := by
    have hrlp : (monomorphisms SSet.{u}).rlp
        (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison
          (stdSimplex.δ (1 : Fin 2)) e q) := (isCocartesianEdge_iff_shared q e).1 he
    let f₁ := simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e ≫ q)
      (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 _) q (by simp)
    let f₂ := simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e ≫ q)
      (e ≫ q) (stdSimplex.δ (1 : Fin 2)) (𝟙 _) (by simp)
    let f₁' : simplicialUndercategory (stdSimplex.δ (1 : Fin 2) ≫ e) ⟶
        simplicialUndercategory (stdSimplex.δ (1 : Fin 2) ≫ e ≫ q) :=
      LeanFormalizations.Quasicategories.joinExtensionsPostcomp
        (stdSimplex.δ (1 : Fin 2) ≫ e) q ≫
        (LeanFormalizations.Quasicategories.joinExtensionsAssocIso (stdSimplex.δ (1 : Fin 2)) e q).hom
    let f₂' : simplicialUndercategory (e ≫ q) ⟶
        simplicialUndercategory (stdSimplex.δ (1 : Fin 2) ≫ e ≫ q) :=
      LeanFormalizations.Quasicategories.joinExtensionsRestrict
        (stdSimplex.δ (1 : Fin 2)) (e ≫ q)
    have hL : f₁ = f₁' :=
      simplicialUndercategoryChange_eq_joinExtensionsPostcomp_assoc (stdSimplex.δ (1 : Fin 2)) e q
    have hR : f₂ = f₂' :=
      simplicialUndercategoryChange_eq_joinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) (e ≫ q)
    let rhsHom : pullback f₁ f₂ ⟶ pullback f₁' f₂' :=
      pullback.lift (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        (by rw [← hL, ← hR]; exact pullback.condition)
    let rhsInv : pullback f₁' f₂' ⟶ pullback f₁ f₂ :=
      pullback.lift (pullback.fst f₁' f₂') (pullback.snd f₁' f₂')
        (by rw [hL, hR]; exact pullback.condition)
    have hr_hi : rhsHom ≫ rhsInv = 𝟙 (pullback f₁ f₂) := by
      apply pullback.hom_ext
      · dsimp only [rhsHom, rhsInv]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · dsimp only [rhsHom, rhsInv]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
    have hr_ih : rhsInv ≫ rhsHom = 𝟙 (pullback f₁' f₂') := by
      apply pullback.hom_ext
      · dsimp only [rhsHom, rhsInv]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · dsimp only [rhsHom, rhsInv]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
    let cmpShared : simplicialUndercategory e ⟶ pullback f₁' f₂' :=
      LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison
        (stdSimplex.δ (1 : Fin 2)) e q
    have hsq : simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2)) e q ≫ rhsHom =
        cmpShared := by
      apply pullback.hom_ext
      · dsimp only [rhsHom, cmpShared]
        rw [Category.assoc, pullback.lift_fst, simplicialUndercategoryRelativeComparison_fst]
        exact (simplicialUndercategoryChange_eq_joinExtensionsRestrict _ _).trans
          (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison_fst _ _ _).symm
      · dsimp only [rhsHom, cmpShared]
        rw [Category.assoc, pullback.lift_snd, simplicialUndercategoryRelativeComparison_snd]
        exact (simplicialUndercategoryChange_eq_joinExtensionsPostcomp _ _).trans
          (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison_snd _ _ _).symm
    have hEq : simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2)) e q =
        cmpShared ≫ rhsInv := by
      rw [← hsq, Category.assoc, hr_hi, Category.comp_id]
    have : IsIso rhsInv := ⟨⟨rhsHom, hr_ih, hr_hi⟩⟩
    rw [trivialKanFibrations_iff_rlp_monomorphisms, hEq]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hrlp
      (rlp_of_isIso (monomorphisms SSet.{u}) _)
  let g₁ := simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e ≫ q)
    (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 _) q (by simp)
  let g₂ := simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e ≫ q)
    (e ≫ q) (stdSimplex.δ (1 : Fin 2)) (𝟙 _) (by simp)
  let rel := pullback g₁ g₂
  let cmp : simplicialUndercategory e ⟶ rel :=
    simplicialUndercategoryRelativeComparison (stdSimplex.δ (1 : Fin 2)) e q
  let relProj : rel ⟶ M :=
    pullback.fst g₁ g₂ ≫ simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ e)
  let relFiber := pullback relProj d
  let toBaseFiber : relFiber ⟶ simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ e) d :=
    pullback.lift
      (pullback.fst relProj d ≫ pullback.fst g₁ g₂)
      (pullback.snd relProj d)
      (by rw [Category.assoc, ← pullback.condition])
  let basePt : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (e ≫ q) :=
    (simplicialUndercategoryHomEquiv (e ≫ q) Δ[0]).symm
      ⟨terminalOneJoinMap (e ≫ q), terminalOneJoinMap_inl (e ≫ q)⟩
  have hbasePt_proj : basePt ≫ simplicialUndercategoryProjection (e ≫ q) = deltaOneOne := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, terminalOneJoinMap_inr]
  let fromBaseFiber : simplicialUndercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ e) d ⟶ relFiber :=
    pullback.lift
      (pullback.lift
        (pullback.fst _ d)
        (pullback.snd _ d ≫ basePt)
        (by
          apply (simplicialUndercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ q) _).injective
          apply Subtype.ext
          apply simplicialJoin_hom_stdSimplex_one_ext
          · rw [(simplicialUndercategoryHomEquiv _ _ _).property,
              (simplicialUndercategoryHomEquiv _ _ _).property]
          · rw [← simplicialUndercategoryProjection_homEquiv,
              ← simplicialUndercategoryProjection_homEquiv, Category.assoc,
              simplicialUndercategoryChange_projection, Category.assoc,
              simplicialUndercategoryChange_projection, Category.comp_id,
              ← Category.assoc (pullback.fst _ d), pullback.condition, Category.assoc, hd,
              Category.assoc, hbasePt_proj]))
      (pullback.snd _ d)
      (by rw [pullback.lift_fst_assoc, pullback.condition])
  have hIso : IsIso toBaseFiber := by
    refine ⟨⟨fromBaseFiber, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc, toBaseFiber, fromBaseFiber, pullback.lift_fst,
            Category.id_comp]
        · simp only [Category.assoc, toBaseFiber, fromBaseFiber, pullback.lift_fst_assoc,
            pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
          apply (simplicialUndercategoryHomEquiv (e ≫ q) relFiber).injective
          apply Subtype.ext
          apply simplicialJoin_hom_stdSimplex_one_ext
          · rw [(simplicialUndercategoryHomEquiv _ _ _).property,
              (simplicialUndercategoryHomEquiv _ _ _).property]
          · rw [← simplicialUndercategoryProjection_homEquiv,
              ← simplicialUndercategoryProjection_homEquiv, Category.assoc, hbasePt_proj]
            have h1 : pullback.fst g₁ g₂ ≫ simplicialUndercategoryProjection _ ≫ q =
                pullback.snd g₁ g₂ ≫ simplicialUndercategoryProjection (e ≫ q) := by
              have hc := congrArg (· ≫ simplicialUndercategoryProjection _)
                (pullback.condition (f := g₁) (g := g₂))
              simp only [g₁, g₂, Category.assoc, simplicialUndercategoryChange_projection,
                Category.comp_id] at hc
              exact hc
            have h2 := congrArg (pullback.fst relProj d ≫ ·) h1
            simp only [← Category.assoc] at h2
            rw [← h2]
            change _ = (pullback.fst relProj d ≫ relProj) ≫ q
            rw [pullback.condition, Category.assoc, hd]
      · simp only [Category.assoc, toBaseFiber, fromBaseFiber, pullback.lift_snd,
          Category.id_comp]
    · apply pullback.hom_ext
      · simp only [Category.assoc, toBaseFiber, fromBaseFiber, pullback.lift_fst,
          pullback.lift_fst_assoc, Category.id_comp]
      · simp only [Category.assoc, toBaseFiber, fromBaseFiber, pullback.lift_snd,
          Category.id_comp]
  let liftToRel : simplicialUndercategoryFiber e d ⟶ relFiber :=
    pullback.lift
      (pullback.fst _ d ≫ cmp)
      (pullback.snd _ d)
      (by
        change (pullback.fst _ d ≫ cmp) ≫
            pullback.fst _ _ ≫ simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ e) = _
        rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst_assoc,
          simplicialUndercategoryChange_projection, Category.comp_id, pullback.condition])
  have hpb_lift : IsPullback liftToRel (pullback.fst (simplicialUndercategoryProjection e) d)
      (pullback.fst relProj d) cmp := by
    have outer : IsPullback
        (liftToRel ≫ pullback.snd relProj d)
        (pullback.fst (simplicialUndercategoryProjection e) d)
        d (cmp ≫ relProj) := by
      have hproj : cmp ≫ relProj = simplicialUndercategoryProjection e := by
        change cmp ≫ pullback.fst _ _ ≫
            simplicialUndercategoryProjection (stdSimplex.δ (1 : Fin 2) ≫ e) = _
        rw [simplicialUndercategoryRelativeComparison_fst_assoc,
          simplicialUndercategoryChange_projection, Category.comp_id]
      rw [hproj]
      simpa only [liftToRel, pullback.lift_snd] using
        (IsPullback.of_hasPullback (simplicialUndercategoryProjection e) d).flip
    exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback relProj d).flip
  have hlift_triv : trivialKanFibrations liftToRel := by
    rw [trivialKanFibrations_iff]
    intro n
    have : HasLiftingProperty (boundary n).ι cmp := (trivialKanFibrations_iff _).1 hcomp_triv n
    exact hpb_lift.flip.hasLiftingProperty (boundary n).ι
  have hfac : simplicialUndercategoryFiberRestrict e (stdSimplex.δ (1 : Fin 2)) d =
      liftToRel ≫ toBaseFiber := by
    apply pullback.hom_ext
    · simp only [Category.assoc, toBaseFiber, liftToRel, pullback.lift_fst,
        pullback.lift_fst_assoc, simplicialUndercategoryFiberChange_fst]
      rw [simplicialUndercategoryRelativeComparison_fst]
    · simp only [Category.assoc, toBaseFiber, liftToRel, pullback.lift_snd,
        simplicialUndercategoryFiberChange_snd]
  rw [hfac, trivialKanFibrations_iff_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    ((trivialKanFibrations_iff_rlp_monomorphisms _).1 hlift_triv)
    (rlp_of_isIso (monomorphisms SSet.{u}) _)

/-- Functor `Over (ihom Δ[1] M) ⥤ Over M` sending `(K, P')` to `(Δ[1] ⊗ K, uncurry P')`. -/
private def leftCylOverFunctor (M : SSet.{u}) :
    Over ((ihom (Δ[1] : SSet.{u})).obj M) ⥤ Over M where
  obj X := Over.mk (MonoidalClosed.uncurry X.hom)
  map {X Y} f := Over.homMk ((Δ[1] : SSet.{u}) ◁ f.left) (by
    change ((Δ[1] : SSet.{u}) ◁ f.left) ≫ MonoidalClosed.uncurry Y.hom =
      MonoidalClosed.uncurry X.hom
    rw [← MonoidalClosed.uncurry_natural_left, Over.w f])
  map_id X := by apply Over.OverMorphism.ext; exact whiskerLeft_id (Δ[1] : SSet.{u}) X.left
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact (whiskerLeft_comp (Δ[1] : SSet.{u}) f.left g.left).symm

/-- Functor `Over (ihom Δ[1] M) ⥤ Over M` sending `(K, P')` to `(K, leftCylinderEndpoint 0 K ≫ uncurry P')`. -/
private def leftBaseOverFunctor (M : SSet.{u}) :
    Over ((ihom (Δ[1] : SSet.{u})).obj M) ⥤ Over M where
  obj X := Over.mk (leftCylinderEndpoint 0 X.left ≫ MonoidalClosed.uncurry X.hom)
  map {X Y} f := Over.homMk f.left (by
    change f.left ≫ leftCylinderEndpoint 0 Y.left ≫ MonoidalClosed.uncurry Y.hom =
      leftCylinderEndpoint 0 X.left ≫ MonoidalClosed.uncurry X.hom
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc, ← Category.assoc, ← SSet.ι₀_comp, Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalClosed.uncurry_natural_left, Over.w f, Category.assoc])
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl

/-- Natural transformation `leftBaseOverFunctor M ⟶ leftCylOverFunctor M` given by `leftCylinderEndpoint 0`. -/
private def leftCylEndpointNatTrans (M : SSet.{u}) :
    leftBaseOverFunctor M ⟶ leftCylOverFunctor M where
  app X := Over.homMk (leftCylinderEndpoint 0 X.left) rfl
  naturality _ _ f := by
    apply Over.OverMorphism.ext
    change f.left ≫ leftCylinderEndpoint 0 _ =
      leftCylinderEndpoint 0 _ ≫ ((Δ[1] : SSet.{u}) ◁ f.left)
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint,
      Category.assoc, ← BraidedCategory.braiding_naturality_left, SSet.ι₀_comp_assoc]

/-- `leftCylOverFunctor M` preserves all colimits (since `Δ[1] ⊗ (-)` is a left adjoint). -/
private def isColimit_mapCocone_leftCylOverFunctor {J : Type*} [Category J] {M : SSet.{u}}
    {F : J ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M)} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((leftCylOverFunctor M).mapCocone c) := by
  apply isColimitOfReflects (Over.forget M)
  have hcForget : IsColimit ((Over.forget _).mapCocone c) :=
    isColimitOfPreserves (Over.forget _) hc
  have hTensor : IsColimit ((MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})).mapCocone
      ((Over.forget _).mapCocone c)) :=
    isColimitOfPreserves (MonoidalCategory.tensorLeft (Δ[1] : SSet.{u})) hcForget
  exact IsColimit.ofIsoColimit hTensor
    (Cocone.ext (Iso.refl _) fun j ↦ by simp [leftCylOverFunctor])

/-- `leftBaseOverFunctor M` preserves all colimits. -/
private def isColimit_mapCocone_leftBaseOverFunctor {J : Type*} [Category J] {M : SSet.{u}}
    {F : J ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M)} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((leftBaseOverFunctor M).mapCocone c) := by
  apply isColimitOfReflects (Over.forget M)
  have hcForget : IsColimit ((Over.forget _).mapCocone c) :=
    isColimitOfPreserves (Over.forget _) hc
  exact IsColimit.ofIsoColimit hcForget
    (Cocone.ext (Iso.refl _) fun j ↦ by simp [leftBaseOverFunctor])

private instance preservesColimit_leftCylOverFunctor {J : Type*} [Category J] {M : SSet.{u}}
    (F : J ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M)) :
    PreservesColimit F (leftCylOverFunctor M) :=
  ⟨fun hc ↦ ⟨isColimit_mapCocone_leftCylOverFunctor hc⟩⟩

private instance preservesColimit_leftBaseOverFunctor {J : Type*} [Category J] {M : SSet.{u}}
    (F : J ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M)) :
    PreservesColimit F (leftBaseOverFunctor M) :=
  ⟨fun hc ↦ ⟨isColimit_mapCocone_leftBaseOverFunctor hc⟩⟩

private abbrev cylFiberFunctor {M : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ M) :
    (Over ((ihom (Δ[1] : SSet.{u})).obj M))ᵒᵖ ⥤ SSet.{u} :=
  (leftCylOverFunctor M).op ⋙ simplicialUndercategoryStrictFiberFunctor d

private abbrev baseFiberFunctor {M : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ M) :
    (Over ((ihom (Δ[1] : SSet.{u})).obj M))ᵒᵖ ⥤ SSet.{u} :=
  (leftBaseOverFunctor M).op ⋙ simplicialUndercategoryStrictFiberFunctor d

private abbrev cylToBaseNatTrans {M : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ M) :
    cylFiberFunctor d ⟶ baseFiberFunctor d :=
  Functor.whiskerRight (NatTrans.op (leftCylEndpointNatTrans M))
    (simplicialUndercategoryStrictFiberFunctor d)

private theorem mono_whiskerLeft_tensor {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono ((Δ[1] : SSet.{u}) ◁ f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  rintro ⟨t₁, a₁⟩ ⟨t₂, a₂⟩ h
  have h' : (t₁, f.app d a₁) = (t₂, f.app d a₂) := h
  have hf := (mono_iff_injective (f.app d)).1 inferInstance
  exact Prod.ext (Prod.mk.inj h').1 (hf (Prod.mk.inj h').2)

private theorem cylFiberFunctor_kan {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    (X : Over ((ihom (Δ[1] : SSet.{u})).obj M)) :
    ((cylFiberFunctor d).obj (op X)).KanComplex :=
  kanComplex_simplicialUndercategoryFiber _ d

private theorem baseFiberFunctor_kan {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    (X : Over ((ihom (Δ[1] : SSet.{u})).obj M)) :
    ((baseFiberFunctor d).obj (op X)).KanComplex :=
  kanComplex_simplicialUndercategoryFiber _ d

private theorem cylFiberFunctor_fibration {M : SSet.{u}} [M.Quasicategory]
    (d : (Δ[0] : SSet.{u}) ⟶ M) {A B : Over ((ihom (Δ[1] : SSet.{u})).obj M)}
    (f : A ⟶ B) [Mono f.left] :
    Fibration ((cylFiberFunctor d).map f.op) := by
  have : Mono ((Δ[1] : SSet.{u}) ◁ f.left) := mono_whiskerLeft_tensor f.left
  exact fibration_simplicialUndercategoryFiberRestrictTo _ ((Δ[1] : SSet.{u}) ◁ f.left)
    (Over.w ((leftCylOverFunctor M).map f)) d

private theorem baseFiberFunctor_fibration {M : SSet.{u}} [M.Quasicategory]
    (d : (Δ[0] : SSet.{u}) ⟶ M) {A B : Over ((ihom (Δ[1] : SSet.{u})).obj M)}
    (f : A ⟶ B) [Mono f.left] :
    Fibration ((baseFiberFunctor d).map f.op) :=
  fibration_simplicialUndercategoryFiberRestrictTo _ f.left
    (Over.w ((leftBaseOverFunctor M).map f)) d

private theorem isGood_of_isPushout {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    {A B L K : Over ((ihom (Δ[1] : SSet.{u})).obj M)}
    {i : A ⟶ B} {g : A ⟶ L} {l : B ⟶ K} {r : L ⟶ K}
    [Mono i.left] (po : IsPushout i g l r)
    (hA : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op A)))
    (hB : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op B)))
    (hL : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op L))) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op K)) := by
  have poCyl : IsPushout ((leftCylOverFunctor M).map i) ((leftCylOverFunctor M).map g)
      ((leftCylOverFunctor M).map l) ((leftCylOverFunctor M).map r) :=
    po.map (leftCylOverFunctor M)
  have poBase : IsPushout ((leftBaseOverFunctor M).map i) ((leftBaseOverFunctor M).map g)
      ((leftBaseOverFunctor M).map l) ((leftBaseOverFunctor M).map r) :=
    po.map (leftBaseOverFunctor M)
  have pbCyl : IsPullback
      ((cylFiberFunctor d).map l.op) ((cylFiberFunctor d).map r.op)
      ((cylFiberFunctor d).map i.op) ((cylFiberFunctor d).map g.op) :=
    isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout
      (poCyl.map (Over.forget M))
      (Over.w ((leftCylOverFunctor M).map l))
      (Over.w ((leftCylOverFunctor M).map r))
      (Over.w ((leftCylOverFunctor M).map i))
      (Over.w ((leftCylOverFunctor M).map g)) d
  have pbBase : IsPullback
      ((baseFiberFunctor d).map l.op) ((baseFiberFunctor d).map r.op)
      ((baseFiberFunctor d).map i.op) ((baseFiberFunctor d).map g.op) :=
    isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout
      (poBase.map (Over.forget M))
      (Over.w ((leftBaseOverFunctor M).map l))
      (Over.w ((leftBaseOverFunctor M).map r))
      (Over.w ((leftBaseOverFunctor M).map i))
      (Over.w ((leftBaseOverFunctor M).map g)) d
  have : Fibration ((cylFiberFunctor d).map i.op) := cylFiberFunctor_fibration d i
  have : Fibration ((baseFiberFunctor d).map i.op) := baseFiberFunctor_fibration d i
  have : ((cylFiberFunctor d).obj (op A)).KanComplex := cylFiberFunctor_kan d A
  have : ((cylFiberFunctor d).obj (op B)).KanComplex := cylFiberFunctor_kan d B
  have : ((cylFiberFunctor d).obj (op L)).KanComplex := cylFiberFunctor_kan d L
  have : ((cylFiberFunctor d).obj (op K)).KanComplex := cylFiberFunctor_kan d K
  have : ((baseFiberFunctor d).obj (op A)).KanComplex := baseFiberFunctor_kan d A
  have : ((baseFiberFunctor d).obj (op B)).KanComplex := baseFiberFunctor_kan d B
  have : ((baseFiberFunctor d).obj (op L)).KanComplex := baseFiberFunctor_kan d L
  have : ((baseFiberFunctor d).obj (op K)).KanComplex := baseFiberFunctor_kan d K
  let e := pbCyl.isoPullback
  let e' := pbBase.isoPullback
  let α := cylToBaseNatTrans d
  let m := pullback.map
    ((cylFiberFunctor d).map i.op) ((cylFiberFunctor d).map g.op)
    ((baseFiberFunctor d).map i.op) ((baseFiberFunctor d).map g.op)
    (α.app (op B)) (α.app (op L)) (α.app (op A))
    (α.naturality i.op) (α.naturality g.op)
  have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (α.app (op L)) (α.app (op B)) (α.app (op A))
    (α.naturality g.op).symm (α.naturality i.op).symm hL hB hA
  have hf : α.app (op K) ≫ e'.hom = e.hom ≫ m := by
    apply pullback.hom_ext
    · simp only [Category.assoc, m, pullback.map, pullback.lift_fst, e, e',
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc, α.naturality l.op]
    · simp only [Category.assoc, m, pullback.map, pullback.lift_snd, e, e',
        IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd_assoc, α.naturality r.op]
  have : Fibration (pullback.snd ((cylFiberFunctor d).map i.op) ((cylFiberFunctor d).map g.op)) :=
    kanFibration_pullback_snd _ _
  have : Fibration (pullback.snd ((baseFiberFunctor d).map i.op) ((baseFiberFunctor d).map g.op)) :=
    kanFibration_pullback_snd _ _
  have : (pullback ((cylFiberFunctor d).map i.op) ((cylFiberFunctor d).map g.op)).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _)
  have : (pullback ((baseFiberFunctor d).map i.op) ((baseFiberFunctor d).map g.op)).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _)
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ e.inv e'.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hf.symm) hm

private theorem isGood_of_discreteColimit {J : Type u} {M : SSet.{u}} [M.Quasicategory]
    (d : (Δ[0] : SSet.{u}) ⟶ M)
    {F : Discrete J ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M)} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j : Discrete J, HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (F.obj j)))) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op c.pt)) := by
  let cs := (simplicialUndercategoryStrictFiberFunctor d).mapCone ((leftCylOverFunctor M).mapCocone c).op
  let ct := (simplicialUndercategoryStrictFiberFunctor d).mapCone ((leftBaseOverFunctor M).mapCocone c).op
  have hcs : IsLimit cs :=
    isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit d
      (isColimit_mapCocone_leftCylOverFunctor hc)
  have hct : IsLimit ct :=
    isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit d
      (isColimit_mapCocone_leftBaseOverFunctor hc)
  let α := cylToBaseNatTrans d
  choose inv hleft hright using fun j : Discrete J ↦ h j
  let g : ct.pt ⟶ cs.pt := hcs.lift
    { pt := ct.pt
      π :=
        { app := fun j ↦ ct.π.app j ≫ inv j.unop
          naturality := fun j k f ↦ by
            obtain rfl : j = k := by
              cases j; cases k; congr 1; apply Discrete.ext; exact (Discrete.eq_of_hom f.unop).symm
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf; simp } }
  have hg (j : Discrete J) : g ≫ cs.π.app (op j) = ct.π.app (op j) ≫ inv j := hcs.fac _ (op j)
  refine ⟨g, ?_, ?_⟩
  · let H (j : Discrete J) := (hleft j).some
    let Hmap : cs.pt ⊗ (Δ[1] : SSet.{u}) ⟶ cs.pt := hcs.lift
      { pt := cs.pt ⊗ (Δ[1] : SSet.{u})
        π :=
          { app := fun j ↦ (cs.π.app j ▷ (Δ[1] : SSet.{u})) ≫ (H j.unop).h
            naturality := fun j k f ↦ by
              obtain rfl : j = k := by
                cases j; cases k; congr 1; apply Discrete.ext; exact (Discrete.eq_of_hom f.unop).symm
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf; simp } }
    refine ⟨{
      h := Hmap
      h₀ := by
        apply hcs.hom_ext
        intro j
        rw [Category.assoc, hcs.fac, SSet.ι₀_comp_assoc, (H j.unop).h₀]
        change cs.π.app j ≫ (cylToBaseNatTrans d).app (op (F.obj j.unop)) ≫ inv j.unop =
          (α.app (op c.pt) ≫ g) ≫ cs.π.app j
        rw [Category.assoc, hg j.unop, ← Category.assoc]
        have hnat : cs.π.app j ≫ α.app (op (F.obj j.unop)) = α.app (op c.pt) ≫ ct.π.app j :=
          α.naturality (c.ι.app j.unop).op
        change cs.π.app j ≫ α.app (op (F.obj j.unop)) ≫ inv j.unop =
          (α.app (op c.pt) ≫ ct.π.app j) ≫ inv j.unop
        rw [← Category.assoc, hnat]
      h₁ := by
        apply hcs.hom_ext
        intro j
        rw [Category.assoc, hcs.fac, SSet.ι₁_comp_assoc, (H j.unop).h₁]
        change cs.π.app j ≫ 𝟙 _ = 𝟙 _ ≫ cs.π.app j
        rw [Category.comp_id, Category.id_comp]
      rel := by
        apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
        rintro ⟨v, _⟩; exact v.property.elim }⟩
  · let H (j : Discrete J) := (hright j).some
    let Hmap : ct.pt ⊗ (Δ[1] : SSet.{u}) ⟶ ct.pt := hct.lift
      { pt := ct.pt ⊗ (Δ[1] : SSet.{u})
        π :=
          { app := fun j ↦ (ct.π.app j ▷ (Δ[1] : SSet.{u})) ≫ (H j.unop).h
            naturality := fun j k f ↦ by
              obtain rfl : j = k := by
                cases j; cases k; congr 1; apply Discrete.ext; exact (Discrete.eq_of_hom f.unop).symm
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf; simp } }
    refine ⟨{
      h := Hmap
      h₀ := by
        apply hct.hom_ext
        intro j
        rw [Category.assoc, hct.fac, SSet.ι₀_comp_assoc, (H j.unop).h₀]
        change ct.π.app j ≫ inv j.unop ≫ α.app (op (F.obj j.unop)) =
          (g ≫ α.app (op c.pt)) ≫ ct.π.app j
        have hnat : cs.π.app j ≫ α.app (op (F.obj j.unop)) = α.app (op c.pt) ≫ ct.π.app j :=
          α.naturality (c.ι.app j.unop).op
        change ct.π.app j ≫ inv j.unop ≫ α.app (op (F.obj j.unop)) =
          g ≫ (α.app (op c.pt) ≫ ct.π.app j)
        rw [← hnat, ← Category.assoc, ← Category.assoc, hg j.unop]
      h₁ := by
        apply hct.hom_ext
        intro j
        rw [Category.assoc, hct.fac, SSet.ι₁_comp_assoc, (H j.unop).h₁]
        change ct.π.app j ≫ 𝟙 _ = 𝟙 _ ≫ ct.π.app j
        rw [Category.comp_id, Category.id_comp]
      rel := by
        apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
        rintro ⟨v, _⟩; exact v.property.elim }⟩

private def isLimit_strictFiber_natColimit {M : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ M)
    {F : ℕ ⥤ Over M} {c : Cocone F} (hc : IsColimit c) :
    IsLimit ((simplicialUndercategoryStrictFiberFunctor d).mapCone c.op) := by
  let e : AsSmall.{u} ℕ ≌ ℕ := AsSmall.equiv.symm
  have hd' : IsLimit ((simplicialUndercategoryStrictFiberFunctor d).mapCone
      (c.whisker e.functor).op) :=
    isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit d (hc.whiskerEquivalence e)
  exact IsLimit.ofWhiskerEquivalence e.op (hd'.ofIsoLimit (Cone.ext (Iso.refl _) fun j ↦ by simp))

private theorem isGood_of_natColimit {M : SSet.{u}} [M.Quasicategory]
    (d : (Δ[0] : SSet.{u}) ⟶ M)
    {F : ℕ ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M)} {c : Cocone F} (hc : IsColimit c)
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE (Nat.le_add_right n 1))).left)
    (h : ∀ n : ℕ, HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (F.obj n)))) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op c.pt)) := by
  let cCyl := (leftCylOverFunctor M).mapCocone c
  let cBase := (leftBaseOverFunctor M).mapCocone c
  let cs := (simplicialUndercategoryStrictFiberFunctor d).mapCone cCyl.op
  let ct := (simplicialUndercategoryStrictFiberFunctor d).mapCone cBase.op
  have hcs : IsLimit cs :=
    isLimit_strictFiber_natColimit d (isColimit_mapCocone_leftCylOverFunctor hc)
  have hct : IsLimit ct :=
    isLimit_strictFiber_natColimit d (isColimit_mapCocone_leftBaseOverFunctor hc)
  let F1 : ℕᵒᵖ ⥤ SSet.{u} := (F ⋙ leftCylOverFunctor M).op ⋙ simplicialUndercategoryStrictFiberFunctor d
  let F2 : ℕᵒᵖ ⥤ SSet.{u} := (F ⋙ leftBaseOverFunctor M).op ⋙ simplicialUndercategoryStrictFiberFunctor d
  let g : F1 ⟶ F2 :=
    { app := fun j ↦ (cylToBaseNatTrans d).app (op (F.obj j.unop))
      naturality := fun _ _ f ↦ (cylToBaseNatTrans d).naturality (F.map f.unop).op }
  have hlim : HasSimplicialHomotopyInverse (limMap g) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers g
      (fun n ↦ cylFiberFunctor_kan d (F.obj n))
      (fun n ↦ baseFiberFunctor_kan d (F.obj n))
      (fun n ↦ by
        have : Mono (F.map (homOfLE (Nat.le_add_right n 1))).left := hmono n
        exact cylFiberFunctor_fibration d (F.map (homOfLE (Nat.le_add_right n 1))))
      (fun n ↦ by
        have : Mono (F.map (homOfLE (Nat.le_add_right n 1))).left := hmono n
        exact baseFiberFunctor_fibration d (F.map (homOfLE (Nat.le_add_right n 1))))
      h
  let a : limit F1 ≅ (cylFiberFunctor d).obj (op c.pt) :=
    (limit.isLimit F1).conePointUniqueUpToIso hcs
  let b : limit F2 ≅ (baseFiberFunctor d).obj (op c.pt) :=
    (limit.isLimit F2).conePointUniqueUpToIso hct
  have ha (j : ℕᵒᵖ) : a.hom ≫ cs.π.app j = limit.π F1 j :=
    (limit.isLimit F1).conePointUniqueUpToIso_hom_comp hcs j
  have hb (j : ℕᵒᵖ) : b.hom ≫ ct.π.app j = limit.π F2 j :=
    (limit.isLimit F2).conePointUniqueUpToIso_hom_comp hct j
  have w : limMap g ≫ b.hom = a.hom ≫ (cylToBaseNatTrans d).app (op c.pt) := by
    apply hct.hom_ext
    intro j
    rw [Category.assoc, hb, limMap_π, Category.assoc]
    have hnat : cs.π.app j ≫ g.app j = (cylToBaseNatTrans d).app (op c.pt) ≫ ct.π.app j :=
      (cylToBaseNatTrans d).naturality (c.ι.app j.unop).op
    rw [← hnat, ← Category.assoc, ha]
  have : ((cylFiberFunctor d).obj (op c.pt)).KanComplex := cylFiberFunctor_kan d c.pt
  have : ((baseFiberFunctor d).obj (op c.pt)).KanComplex := baseFiberFunctor_kan d c.pt
  have : Fibration a.hom := inferInstance
  have : Fibration b.hom := inferInstance
  have : (limit F1).KanComplex := isFibrant_of_fibration a.hom
  have : (limit F2).KanComplex := isFibrant_of_fibration b.hom
  exact hasSimplicialHomotopyInverse_of_iso_square (limMap g) _ a.hom b.hom w hlim

private theorem isGood_of_iso {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    {A B : Over ((ihom (Δ[1] : SSet.{u})).obj M)} (e : A ≅ B)
    (hA : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op A))) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op B)) := by
  have : ((cylFiberFunctor d).obj (op A)).KanComplex := cylFiberFunctor_kan d A
  have : ((cylFiberFunctor d).obj (op B)).KanComplex := cylFiberFunctor_kan d B
  have : ((baseFiberFunctor d).obj (op A)).KanComplex := baseFiberFunctor_kan d A
  have : ((baseFiberFunctor d).obj (op B)).KanComplex := baseFiberFunctor_kan d B
  exact hasSimplicialHomotopyInverse_of_iso_square _ _
    ((cylFiberFunctor d).mapIso e.op).inv ((baseFiberFunctor d).mapIso e.op).inv
    (by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (cylToBaseNatTrans d).naturality e.hom.op)
    hA

private def isInitial_tensor_right {X E : SSet.{u}} (hE : IsInitial E) :
    IsInitial (X ⊗ E) := by
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (E.obj d) := ⟨fun e ↦ by
    let iso := hE.uniqueUpToIso (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u})))
    exact (iso.hom.app d e).property⟩
  refine IsInitial.ofUniqueHom (fun T ↦ ⟨fun d ↦ ↾fun p ↦ (hEmpty d).elim p.2, by
    intro d₁ d₂ f; apply ConcreteCategory.hom_ext; intro p; exact (hEmpty d₁).elim p.2⟩)
    (fun T m ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      exact (hEmpty d).elim p.2)

private def isInitial_tensor_left {E Y : SSet.{u}} (hE : IsInitial E) :
    IsInitial (E ⊗ Y) :=
  (isInitial_tensor_right (X := Y) hE).ofIso (β_ Y E)

private theorem isRightAnodyne_whiskerLeft {X A B : SSet.{u}} {v : A ⟶ B}
    (hv : IsRightAnodyne v) : IsRightAnodyne (X ◁ v) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hv ⊢
  let i : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X := (⊥ : X.Subcomplex).ι
  have hI₀ : IsInitial (((⊥ : X.Subcomplex) : SSet.{u}) ⊗ A) :=
    isInitial_tensor_left (SSet.Subcomplex.isInitialBot (X := X))
  have hI₁ : IsInitial (((⊥ : X.Subcomplex) : SSet.{u}) ⊗ B) :=
    isInitial_tensor_left (SSet.Subcomplex.isInitialBot (X := X))
  let sq : (curriedTensor SSet.{u}).PushoutObjObj i v :=
    { pt := X ⊗ A
      inl := 𝟙 (X ⊗ A)
      inr := hI₁.to (X ⊗ A)
      isPushout :=
        { w := hI₀.hom_ext _ _
          isColimit' := ⟨PushoutCocone.IsColimit.mk _
            (fun s ↦ s.inl)
            (fun s ↦ Category.id_comp s.inl)
            (fun s ↦ hI₁.hom_ext _ _)
            (fun s m hm _ ↦ (Category.id_comp m).symm.trans hm)⟩ }
      ι := X ◁ v
      inl_ι := Category.id_comp _
      inr_ι := hI₁.hom_ext _ _ }
  exact rightAnodyneExtensions_cartesianPushoutProduct hv sq

private theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrictTo_of_rightAnodyne
    {A B M : SSet.{u}} [M.Quasicategory] (p : B ⟶ M) (k : A ⟶ B) {r : A ⟶ M} (hr : k ≫ p = r)
    (hk : IsRightAnodyne k) (d : (Δ[0] : SSet.{u}) ⟶ M) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrictTo p k hr d) := by
  subst hr
  exact hasSimplicialHomotopyInverse_of_trivialKanFibrations
    (trivialKanFibrations_simplicialUndercategoryFiberRestrict p k hk d)

private theorem isGood_simplex {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    {K : SSet.{u}} (P' : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M)
    (hpt : ∀ v : (Δ[0] : SSet.{u}) ⟶ K,
      HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk (v ≫ P')))))
    (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ K) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk (σ ≫ P')))) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hvRight : IsRightAnodyne v := isRightAnodyne_const_stdSimplex_last n
  have hvCylRight : IsRightAnodyne ((Δ[1] : SSet.{u}) ◁ v) :=
    isRightAnodyne_whiskerLeft hvRight
  let fOver : Over.mk ((v ≫ σ) ≫ P') ⟶ Over.mk (σ ≫ P') :=
    Over.homMk v (Category.assoc v σ P')
  have h1 : HasSimplicialHomotopyInverse ((cylFiberFunctor d).map fOver.op) :=
    hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrictTo_of_rightAnodyne
      (MonoidalClosed.uncurry (σ ≫ P')) ((Δ[1] : SSet.{u}) ◁ v)
      (Over.w ((leftCylOverFunctor M).map fOver)) hvCylRight d
  have h2 : HasSimplicialHomotopyInverse ((baseFiberFunctor d).map fOver.op) :=
    hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrictTo_of_rightAnodyne
      (leftCylinderEndpoint 0 Δ[n] ≫ MonoidalClosed.uncurry (σ ≫ P')) v
      (Over.w ((leftBaseOverFunctor M).map fOver)) hvRight d
  have : ((cylFiberFunctor d).obj (op (Over.mk (σ ≫ P')))).KanComplex :=
    cylFiberFunctor_kan d _
  have : ((cylFiberFunctor d).obj (op (Over.mk ((v ≫ σ) ≫ P')))).KanComplex :=
    cylFiberFunctor_kan d _
  have : ((baseFiberFunctor d).obj (op (Over.mk (σ ≫ P')))).KanComplex :=
    baseFiberFunctor_kan d _
  have : ((baseFiberFunctor d).obj (op (Over.mk ((v ≫ σ) ≫ P')))).KanComplex :=
    baseFiberFunctor_kan d _
  exact hasSimplicialHomotopyInverse_of_comp_right h2 (by
    rw [← (cylToBaseNatTrans d).naturality fOver.op]
    exact hasSimplicialHomotopyInverse_comp h1 (hpt (v ≫ σ)))

private theorem isGood_of_initial {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    {E : SSet.{u}} (hE : IsInitial E) (P' : E ⟶ (ihom (Δ[1] : SSet.{u})).obj M) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk P'))) := by
  have hTerm {E' : SSet.{u}} (hE' : IsInitial E') (r : E' ⟶ M) :
      IsTerminal (simplicialUndercategoryFiber r d) := by
    refine IsTerminal.ofUniqueHom (fun T ↦ ?_) (fun T m ↦ ?_)
    · let eL := simplicialJoinLeftUnitIso hE' T
      refine pullback.lift
        ((simplicialUndercategoryHomEquiv r T).symm
          ⟨eL.inv ≫ stdSimplex.isTerminalObj₀.from T ≫ d, hE'.hom_ext _ _⟩)
        (stdSimplex.isTerminalObj₀.from T) ?_
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
        ← Category.assoc]
      change (eL.hom ≫ eL.inv) ≫ _ = _
      rw [eL.hom_inv_id, Category.id_comp]
    · apply pullback.hom_ext
      · apply (simplicialUndercategoryHomEquiv r T).injective
        apply Subtype.ext
        let eL := simplicialJoinLeftUnitIso hE' T
        apply (cancel_epi eL.hom).1
        rw [simplicialJoinLeftUnitIso_hom hE' T, ← simplicialUndercategoryProjection_homEquiv,
          Category.assoc, pullback.condition, pullback.lift_fst, Equiv.apply_symm_apply]
        change _ = (eL.hom ≫ eL.inv) ≫ stdSimplex.isTerminalObj₀.from T ≫ d
        rw [eL.hom_inv_id, Category.id_comp]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (m ≫ pullback.snd _ d)
          (stdSimplex.isTerminalObj₀.from T)]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEcyl : IsInitial ((Δ[1] : SSet.{u}) ⊗ E) := isInitial_tensor_right hE
  have : IsIso ((cylToBaseNatTrans d).app (op (Over.mk P'))) :=
    isIso_of_isTerminal (hTerm hEcyl _) (hTerm hE _) _
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)

private theorem isGood_of_coproduct {J : Type u} {M : SSet.{u}} [M.Quasicategory]
    (d : (Δ[0] : SSet.{u}) ⟶ M) (X : J → SSet.{u})
    (p : (∐ X) ⟶ (ihom (Δ[1] : SSet.{u})).obj M)
    (h : ∀ j : J, HasSimplicialHomotopyInverse
      ((cylToBaseNatTrans d).app (op (Over.mk (Sigma.ι X j ≫ p))))) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk p))) := by
  let F : Discrete J ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M) :=
    Discrete.functor fun j ↦ Over.mk (Sigma.ι X j ≫ p)
  let c : Cocone F :=
    { pt := Over.mk p
      ι := Discrete.natTrans fun j ↦ Over.homMk (Sigma.ι X j.as) rfl }
  have hc : IsColimit c :=
    IsColimit.mk
      (fun s ↦ Over.homMk (Sigma.desc fun j ↦ (s.ι.app ⟨j⟩).left) (by
        apply Limits.Sigma.hom_ext
        intro j
        rw [Sigma.ι_comp_desc_assoc]
        exact Over.w (s.ι.app ⟨j⟩)))
      (fun s ⟨j⟩ ↦ by apply Over.OverMorphism.ext; exact Sigma.ι_comp_desc _ j)
      (fun s m hm ↦ by
        apply Over.OverMorphism.ext
        apply Limits.Sigma.hom_ext
        intro j
        change Sigma.ι X j ≫ m.left = Sigma.ι X j ≫ Sigma.desc fun k ↦ (s.ι.app ⟨k⟩).left
        rw [Sigma.ι_comp_desc]
        exact congrArg Over.Hom.left (hm ⟨j⟩))
  have h' : ∀ j : Discrete J,
      HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (F.obj j))) :=
    fun ⟨j⟩ ↦ h j
  exact isGood_of_discreteColimit d (F := F) (c := c) hc h'

private theorem isGood_of_skeleton {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    {K : SSet.{u}} (P' : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M)
    (hpt : ∀ v : (Δ[0] : SSet.{u}) ⟶ K,
      HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk (v ≫ P')))))
    (n : ℕ) {L : SSet.{u}} (f : L ⟶ K) :
    HasSimplicialHomotopyInverse
      ((cylToBaseNatTrans d).app
        (op (Over.mk ((SSet.skeletonOfMono (⊥ : L.Subcomplex).ι n).ι ≫ f ≫ P')))) := by
  induction n generalizing L with
  | zero =>
    have hz : SSet.skeletonOfMono (⊥ : L.Subcomplex).ι 0 = ⊥ :=
      (SSet.skeletonOfMono_zero (⊥ : L.Subcomplex).ι).trans (Subfunctor.range_ι _)
    let I : IsInitial ((SSet.skeletonOfMono (⊥ : L.Subcomplex).ι 0) : SSet.{u}) :=
      (SSet.Subcomplex.isInitialBot (X := L)).ofIso (Subcomplex.eqToIso hz.symm)
    exact isGood_of_initial d I _
  | succ n ih =>
    let i : ((⊥ : L.Subcomplex) : SSet.{u}) ⟶ L := (⊥ : L.Subcomplex).ι
    let inc : (SSet.skeletonOfMono i (n + 1) : SSet.{u}) ⟶ L := (SSet.skeletonOfMono i (n + 1)).ι
    let Q : Over ((ihom (Δ[1] : SSet.{u})).obj M) := Over.mk (inc ≫ f ≫ P')
    let poSSet := (SSet.relativeCellComplexOfMono.isPushout i n).flip
    let fA := SSet.relativeCellComplexOfMono.l i n
    let fB := SSet.relativeCellComplexOfMono.b i n
    let fL := SSet.relativeCellComplexOfMono.r i n
    let fT := SSet.relativeCellComplexOfMono.t i n
    let OA : Over ((ihom (Δ[1] : SSet.{u})).obj M) := Over.mk (fA ≫ fB ≫ Q.hom)
    let OB : Over ((ihom (Δ[1] : SSet.{u})).obj M) := Over.mk (fB ≫ Q.hom)
    let OL : Over ((ihom (Δ[1] : SSet.{u})).obj M) := Over.mk (fL ≫ Q.hom)
    let iO : OA ⟶ OB := Over.homMk fA rfl
    let gO : OA ⟶ OL := Over.homMk fT (by
      change fT ≫ fL ≫ Q.hom = fA ≫ fB ≫ Q.hom
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ Q.hom) (SSet.relativeCellComplexOfMono.w i n))
    let lO : OB ⟶ Q := Over.homMk fB rfl
    let rO : OL ⟶ Q := Over.homMk fL rfl
    have poO : IsPushout iO gO lO rO := by
      refine ⟨⟨by apply Over.OverMorphism.ext; exact (SSet.relativeCellComplexOfMono.w i n).symm⟩,
        ⟨PushoutCocone.IsColimit.mk _
          (fun s ↦
            have hcond : fA ≫ s.inl.left = fT ≫ s.inr.left := congrArg Over.Hom.left s.condition
            Over.homMk (poSSet.desc s.inl.left s.inr.left hcond) (by
              apply poSSet.hom_ext
              · rw [← Category.assoc, poSSet.inl_desc]; exact Over.w s.inl
              · rw [← Category.assoc, poSSet.inr_desc]; exact Over.w s.inr))
          (fun s ↦ by apply Over.OverMorphism.ext; exact poSSet.inl_desc _ _ _)
          (fun s ↦ by apply Over.OverMorphism.ext; exact poSSet.inr_desc _ _ _)
          (fun s m h1 h2 ↦ by
            apply Over.OverMorphism.ext
            apply poSSet.hom_ext
            · exact (congrArg Over.Hom.left h1).trans (poSSet.inl_desc _ _ _).symm
            · exact (congrArg Over.Hom.left h2).trans (poSSet.inr_desc _ _ _).symm)⟩⟩
    have hOL : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op OL)) := by
      have h : fL ≫ inc = (SSet.skeletonOfMono i n).ι := Subcomplex.homOfLE_ι _
      have hEq : OL = Over.mk ((SSet.skeletonOfMono i n).ι ≫ f ≫ P') := by
        change Over.mk (fL ≫ inc ≫ f ≫ P') = _
        rw [← Category.assoc fL, h]
      rw [hEq]
      exact ih f
    have hOB : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op OB)) := by
      let J := SSet.relativeCellComplexOfMono.Cell i n
      exact isGood_of_coproduct d (fun _ : J ↦ (Δ[n] : SSet.{u})) (fB ≫ Q.hom) fun j ↦ by
        have hassoc : Sigma.ι (fun _ : J ↦ (Δ[n] : SSet.{u})) j ≫ fB ≫ Q.hom =
            (Sigma.ι (fun _ : J ↦ (Δ[n] : SSet.{u})) j ≫ fB ≫ inc ≫ f) ≫ P' := by
          simp only [Q, Category.assoc]; rfl
        rw [hassoc]
        exact isGood_simplex d P' hpt n _
    have hOA : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op OA)) := by
      let J := SSet.relativeCellComplexOfMono.Cell i n
      let B : SSet.{u} := ∂Δ[n]
      exact isGood_of_coproduct d (fun _ : J ↦ B) (fA ≫ fB ≫ Q.hom) fun j ↦ by
        let fB' : B ⟶ K := Sigma.ι (fun _ : J ↦ B) j ≫ fA ≫ fB ≫ inc ≫ f
        have hb : SSet.skeletonOfMono (⊥ : B.Subcomplex).ι n = ⊤ := by
          apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
          intro d' hd' _ _
          rw [SSet.skeletonOfMono_obj_eq_top _ hd']
          exact Set.mem_univ _
        let eB : (SSet.skeletonOfMono (⊥ : B.Subcomplex).ι n : SSet.{u}) ≅ B :=
          Subcomplex.eqToIso hb ≪≫ Subcomplex.topIso B
        have heB : eB.hom = (SSet.skeletonOfMono (⊥ : B.Subcomplex).ι n).ι :=
          Subcomplex.homOfLE_ι hb.le
        let eO : Over.mk ((SSet.skeletonOfMono (⊥ : B.Subcomplex).ι n).ι ≫ fB' ≫ P') ≅
            Over.mk (fB' ≫ P') := Over.isoMk eB (by rw [heB]; rfl)
        have hassoc : Sigma.ι (fun _ : J ↦ B) j ≫ fA ≫ fB ≫ Q.hom = fB' ≫ P' := by
          simp only [fB', Q, Category.assoc]; rfl
        rw [hassoc]
        exact isGood_of_iso d eO (ih fB')
    have : Mono iO.left := inferInstanceAs (Mono (SSet.relativeCellComplexOfMono.l i n))
    exact isGood_of_isPushout d poO hOA hOB hOL

private theorem isGood_of_points {M : SSet.{u}} [M.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ M)
    {K : SSet.{u}} (P' : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M)
    (hpt : ∀ v : (Δ[0] : SSet.{u}) ⟶ K,
      HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk (v ≫ P'))))) :
    HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk P'))) := by
  let R := SSet.relativeCellComplex K
  let F : ℕ ⥤ Over ((ihom (Δ[1] : SSet.{u})).obj M) :=
    { obj := fun n ↦ Over.mk (R.incl.app n ≫ P')
      map := fun {n m} f ↦ Over.homMk (R.F.map f) (by
        change R.F.map f ≫ R.incl.app m ≫ P' = R.incl.app n ≫ P'
        have hnat : R.F.map f ≫ R.incl.app m = R.incl.app n := by simp
        rw [← Category.assoc, hnat])
      map_id := fun n ↦ by apply Over.OverMorphism.ext; exact R.F.map_id n
      map_comp := fun f g ↦ by apply Over.OverMorphism.ext; exact R.F.map_comp f g }
  let dC : Cocone F :=
    { pt := Over.mk P'
      ι :=
        { app := fun n ↦ Over.homMk (R.incl.app n) rfl
          naturality := fun n m f ↦ by
            apply Over.OverMorphism.ext
            change R.F.map f ≫ R.incl.app m = R.incl.app n ≫ 𝟙 K
            simp } }
  let toRF (s : Cocone F) : Cocone R.F :=
    { pt := s.pt.left
      ι :=
        { app := fun n ↦ (s.ι.app n).left
          naturality := fun n m f ↦ by
            change R.F.map f ≫ (s.ι.app m).left = (s.ι.app n).left ≫ 𝟙 s.pt.left
            exact congrArg Over.Hom.left (s.ι.naturality f) } }
  have hdC : IsColimit dC :=
    IsColimit.mk
      (fun s ↦
        Over.homMk (R.isColimit.desc (toRF s)) (by
          apply R.isColimit.hom_ext
          intro n
          rw [← Category.assoc]
          change (R.incl.app n ≫ R.isColimit.desc (toRF s)) ≫ s.pt.hom = R.incl.app n ≫ P'
          rw [R.isColimit.fac (toRF s) n]
          exact Over.w (s.ι.app n)))
      (fun s n ↦ by
        apply Over.OverMorphism.ext
        exact R.isColimit.fac (toRF s) n)
      (fun s m hm ↦ by
        apply Over.OverMorphism.ext
        apply R.isColimit.hom_ext
        intro n
        exact (congrArg Over.Hom.left (hm n)).trans (R.isColimit.fac (toRF s) n).symm)
  exact isGood_of_natColimit d (F := F) (c := dC) hdC
    (fun n ↦ by
      have : Mono (R.F.map (homOfLE (Nat.le_add_right n 1))) :=
        Subcomplex.mono_homOfLE ((SSet.skeletonOfMono (⊥ : K.Subcomplex).ι).monotone
          (Nat.le_add_right n 1))
      exact this)
    (fun n ↦ by
      have h1 : (R.incl.app n ≫ P') =
          (SSet.skeletonOfMono (⊥ : K.Subcomplex).ι n).ι ≫ 𝟙 K ≫ P' := by
        rw [Category.id_comp]; rfl
      exact (congrArg (fun h' ↦ HasSimplicialHomotopyInverse
        ((cylToBaseNatTrans d).app (op (Over.mk h')))) h1).mpr
          (isGood_of_skeleton d P' hpt n (𝟙 K)))

private theorem hasSimplicialHomotopyInverse_undercategoryFiberRestrict_cocartesianFamily
    {K M : SSet.{u}} [M.Quasicategory] {q : M ⟶ Δ[1]} (P : K ⊗ (Δ[1] : SSet.{u}) ⟶ M)
    (hCocart : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P))
    {d : (Δ[0] : SSet.{u}) ⟶ M} (hd : d ≫ q = deltaOneOne) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict P SSet.ι₀ d) := by
  -- Translate `P : K ⊗ Δ[1] ⟶ M` via braiding to `P_L : Δ[1] ⊗ K ⟶ M` and curry to `P'`
  let P_L : (Δ[1] : SSet.{u}) ⊗ K ⟶ M := (β_ (Δ[1] : SSet.{u}) K).hom ≫ P
  let P' : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M := MonoidalClosed.curry P_L
  have hP' : MonoidalClosed.uncurry P' = P_L := MonoidalClosed.uncurry_curry P_L
  have hMainL : HasSimplicialHomotopyInverse ((cylToBaseNatTrans d).app (op (Over.mk P'))) := by
    apply isGood_of_points d P'
    intro v
    let k : K _⦋0⦌ := SSet.yonedaEquiv v
    have hv : v = SSet.const k := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let eBar : (Δ[1] : SSet.{u}) ⟶ M := lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P
    have heBar_triv := trivialKanFibrations_undercategoryFiberRestrict_of_isCocartesianEdge
      (hCocart k) hd
    let iso10 : (Δ[1] : SSet.{u}) ⊗ Δ[0] ≅ Δ[1] :=
      { hom := fst Δ[1] Δ[0]
        inv := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from Δ[1])
        hom_inv_id := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := CartesianMonoidalCategory.lift_fst _ _ }
    have heq1 : MonoidalClosed.uncurry (v ≫ P') = iso10.hom ≫ eBar := by
      rw [MonoidalClosed.uncurry_natural_left, hP']
      change ((Δ[1] : SSet.{u}) ◁ v) ≫ (β_ Δ[1] K).hom ≫ P =
        iso10.hom ≫ lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
          CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_fst, hv,
          SSet.comp_const]
      · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_snd,
          Category.comp_id]
        rfl
    have heq0 : leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) ≫ iso10.hom = stdSimplex.δ (1 : Fin 2) := by
      rw [← deltaOneZero_eq_δ_one, ← ι₀_braiding_eq_leftCylinderEndpoint]
      apply SSet.yonedaEquiv.injective
      ext i; fin_cases i; rfl
    let o1 : (leftCylOverFunctor M).obj (Over.mk (v ≫ P')) ≅ Over.mk eBar :=
      Over.isoMk iso10 heq1.symm
    let o2 : (leftBaseOverFunctor M).obj (Over.mk (v ≫ P')) ≅
        Over.mk (stdSimplex.δ (1 : Fin 2) ≫ eBar) :=
      Over.isoMk (Iso.refl (Δ[0] : SSet.{u})) (by
        change 𝟙 Δ[0] ≫ stdSimplex.δ (1 : Fin 2) ≫ eBar =
          leftCylinderEndpoint 0 Δ[0] ≫ MonoidalClosed.uncurry (v ≫ P')
        rw [Category.id_comp, heq1]
        exact ((congrArg (· ≫ eBar) heq0).symm).trans (Category.assoc _ _ _))
    let i1 := (simplicialUndercategoryStrictFiberFunctor d).mapIso o1.op
    let i2 := (simplicialUndercategoryStrictFiberFunctor d).mapIso o2.op
    let fBar : Over.mk (stdSimplex.δ (1 : Fin 2) ≫ eBar) ⟶ Over.mk eBar :=
      Over.homMk (stdSimplex.δ (1 : Fin 2)) rfl
    have hsqOver : o2.hom ≫ fBar =
        (leftCylEndpointNatTrans M).app (Over.mk (v ≫ P')) ≫ o1.hom := by
      apply Over.OverMorphism.ext
      change 𝟙 Δ[0] ≫ stdSimplex.δ (1 : Fin 2) = leftCylinderEndpoint 0 Δ[0] ≫ iso10.hom
      rw [Category.id_comp, heq0]
    have hcomm : (simplicialUndercategoryStrictFiberFunctor d).map fBar.op ≫ i2.hom =
        i1.hom ≫ (cylToBaseNatTrans d).app (op (Over.mk (v ≫ P'))) := by
      have h := congrArg (fun g ↦ (simplicialUndercategoryStrictFiberFunctor d).map g.op) hsqOver
      rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
      exact h
    have : ((simplicialUndercategoryStrictFiberFunctor d).obj (op (Over.mk eBar))).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ d
    have : ((simplicialUndercategoryStrictFiberFunctor d).obj
        (op (Over.mk (stdSimplex.δ (1 : Fin 2) ≫ eBar)))).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ d
    have : ((simplicialUndercategoryStrictFiberFunctor d).obj
        (op ((leftCylOverFunctor M).obj (Over.mk (v ≫ P'))))).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ d
    have : ((simplicialUndercategoryStrictFiberFunctor d).obj
        (op ((leftBaseOverFunctor M).obj (Over.mk (v ≫ P'))))).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ d
    have : ((cylFiberFunctor d).obj (op (Over.mk (v ≫ P')))).KanComplex :=
      cylFiberFunctor_kan d _
    have : ((baseFiberFunctor d).obj (op (Over.mk (v ≫ P')))).KanComplex :=
      baseFiberFunctor_kan d _
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ i1.hom i2.hom hcomm
      (hasSimplicialHomotopyInverse_of_trivialKanFibrations heBar_triv)
  -- Transport across braiding `(β_ Δ[1] K).hom : Δ[1] ⊗ K ≅ K ⊗ Δ[1]`
  let oBr : (leftCylOverFunctor M).obj (Over.mk P') ≅ Over.mk P :=
    Over.isoMk (β_ (Δ[1] : SSet.{u}) K) hP'.symm
  let oBase : (leftBaseOverFunctor M).obj (Over.mk P') ≅ Over.mk (SSet.ι₀ ≫ P) :=
    Over.isoMk (Iso.refl K) (by
      change 𝟙 K ≫ SSet.ι₀ ≫ P = leftCylinderEndpoint 0 K ≫ MonoidalClosed.uncurry P'
      rw [Category.id_comp, hP', ← ι₀_braiding_eq_leftCylinderEndpoint]
      change SSet.ι₀ ≫ P = (SSet.ι₀ ≫ (β_ K Δ[1]).hom) ≫ (β_ Δ[1] K).hom ≫ P
      rw [Category.assoc, SymmetricCategory.symmetry_assoc])
  let eBr := (simplicialUndercategoryStrictFiberFunctor d).mapIso oBr.op
  let eBase := (simplicialUndercategoryStrictFiberFunctor d).mapIso oBase.op
  let fP : Over.mk (SSet.ι₀ ≫ P) ⟶ Over.mk P := Over.homMk SSet.ι₀ rfl
  have hsqOverP : oBase.hom ≫ fP = (leftCylEndpointNatTrans M).app (Over.mk P') ≫ oBr.hom := by
    apply Over.OverMorphism.ext
    change 𝟙 K ≫ SSet.ι₀ = leftCylinderEndpoint 0 K ≫ (β_ (Δ[1] : SSet.{u}) K).hom
    rw [Category.id_comp, ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
  have hsqBr : (simplicialUndercategoryStrictFiberFunctor d).map fP.op ≫ eBase.hom =
      eBr.hom ≫ (cylToBaseNatTrans d).app (op (Over.mk P')) := by
    have h := congrArg (fun g ↦ (simplicialUndercategoryStrictFiberFunctor d).map g.op) hsqOverP
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
    exact h
  have : ((simplicialUndercategoryStrictFiberFunctor d).obj (op (Over.mk P))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : ((simplicialUndercategoryStrictFiberFunctor d).obj
      (op (Over.mk (SSet.ι₀ ≫ P)))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : ((simplicialUndercategoryStrictFiberFunctor d).obj
      (op ((leftCylOverFunctor M).obj (Over.mk P')))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : ((simplicialUndercategoryStrictFiberFunctor d).obj
      (op ((leftBaseOverFunctor M).obj (Over.mk P')))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have hsqBr' : (cylToBaseNatTrans d).app (op (Over.mk P')) ≫ eBase.inv =
      eBr.inv ≫ (simplicialUndercategoryStrictFiberFunctor d).map fP.op := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hsqBr.symm
  have : (simplicialUndercategoryFiber P d).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : (simplicialUndercategoryFiber (SSet.ι₀ ≫ P) d).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : ((cylFiberFunctor d).obj (op (Over.mk P'))).KanComplex := cylFiberFunctor_kan d _
  have : ((baseFiberFunctor d).obj (op (Over.mk P'))).KanComplex := baseFiberFunctor_kan d _
  change HasSimplicialHomotopyInverse ((simplicialUndercategoryStrictFiberFunctor d).map fP.op)
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ eBr.inv eBase.inv hsqBr' hMainL

/-- The restriction map `M_{P/} ×_{Δ[1]} {1} ⟶ M_{(ι₀ ≫ P)/} ×_{Δ[1]} {1}` over the vertex `1`
of `Δ[1]`, appearing in HTT Lemma 5.2.3.1. -/
def simplicialUndercategoryFiberOneRestrict {K M : SSet.{u}} {q : M ⟶ Δ[1]}
    (P : K ⊗ (Δ[1] : SSet.{u}) ⟶ M) :
    pullback (simplicialUndercategoryProjection P ≫ q)
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) ⟶
      pullback (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q)
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) :=
  pullback.lift
    (pullback.fst (simplicialUndercategoryProjection P ≫ q)
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) ≫
      simplicialUndercategoryChange (r := SSet.ι₀ ≫ P) P SSet.ι₀ (𝟙 M)
        (congrArg (SSet.ι₀ ≫ ·) (Category.comp_id P)))
    (pullback.snd (simplicialUndercategoryProjection P ≫ q)
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (by
      have hproj : simplicialUndercategoryChange (r := SSet.ι₀ ≫ P) P SSet.ι₀ (𝟙 M)
            (congrArg (SSet.ι₀ ≫ ·) (Category.comp_id P)) ≫
          simplicialUndercategoryProjection (SSet.ι₀ ≫ P) =
          simplicialUndercategoryProjection P := by
        rw [simplicialUndercategoryChange_projection, Category.comp_id]
      rw [Category.assoc, reassoc_of% hproj, pullback.condition])

/-- **HTT Lemma 5.2.3.1** (April 9, 2017, printed pp. 345–346, PDF pp. 363–364).
Let `q : M ⟶ Δ[1]` be a map of simplicial sets with `M` an ∞-category, and let
`P : K ⊗ Δ[1] ⟶ M` be a diagram such that `P|_{{k} × Δ[1]}` is `q`-coCartesian for every vertex
`k` of `K` (in particular, this holds for any diagram `P` over `Δ[1]` with `P ≫ q = snd K Δ[1]`).
Let `p = ι₀ ≫ P : K ⟶ M`. Then the induced restriction `M_{P/} ×_{Δ[1]} {1} ⟶ M_{p/} ×_{Δ[1]} {1}`
over the vertex `1` of `Δ[1]` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategory_cocartesianFamily_fiberOne
    {K M : SSet.{u}} [M.Quasicategory] {q : M ⟶ Δ[1]} (P : K ⊗ (Δ[1] : SSet.{u}) ⟶ M)
    (hCocart : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P)) :
    trivialKanFibrations (simplicialUndercategoryFiberOneRestrict (q := q) P) := by
  let ψ : simplicialUndercategory P ⟶ simplicialUndercategory (SSet.ι₀ ≫ P) :=
    simplicialUndercategoryChange (r := SSet.ι₀ ≫ P) P SSet.ι₀ (𝟙 M)
      (congrArg (SSet.ι₀ ≫ ·) (Category.comp_id P))
  have hψ_proj : ψ ≫ simplicialUndercategoryProjection (SSet.ι₀ ≫ P) =
      simplicialUndercategoryProjection P := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  let ψ₁ : pullback (simplicialUndercategoryProjection P ≫ q) deltaOneOne ⟶
      pullback (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne :=
    pullback.lift (pullback.fst _ _ ≫ ψ) (pullback.snd _ _)
      (by rw [Category.assoc, ← Category.assoc ψ, hψ_proj, pullback.condition])
  have hψ₁_fst : ψ₁ ≫ pullback.fst (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q)
      deltaOneOne = pullback.fst (simplicialUndercategoryProjection P ≫ q) deltaOneOne ≫ ψ :=
    pullback.lift_fst _ _ _
  let D := pullback q deltaOneOne
  let r₁ : pullback (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne ⟶ D :=
    pullback.lift
      (pullback.fst _ _ ≫ simplicialUndercategoryProjection (SSet.ι₀ ≫ P))
      (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have pbψ₁ : IsPullback
      ψ₁ (pullback.fst (simplicialUndercategoryProjection P ≫ q) deltaOneOne)
      (pullback.fst (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne) ψ := by
    have outer : IsPullback
        (ψ₁ ≫ pullback.snd _ deltaOneOne)
        (pullback.fst (simplicialUndercategoryProjection P ≫ q) deltaOneOne)
        deltaOneOne (ψ ≫ simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) := by
      rw [← Category.assoc ψ, hψ_proj]
      simpa only [ψ₁, pullback.lift_snd] using
        (IsPullback.of_hasPullback (simplicialUndercategoryProjection P ≫ q) deltaOneOne).flip
    exact outer.of_right hψ₁_fst
      (IsPullback.of_hasPullback (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne).flip
  have pbr₁ : IsPullback
      r₁ (pullback.fst (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne)
      (pullback.fst q deltaOneOne) (simplicialUndercategoryProjection (SSet.ι₀ ≫ P)) := by
    have outer : IsPullback
        (r₁ ≫ pullback.snd q deltaOneOne)
        (pullback.fst (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne)
        deltaOneOne (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) := by
      simpa only [r₁, pullback.lift_snd] using
        (IsPullback.of_hasPullback (simplicialUndercategoryProjection (SSet.ι₀ ≫ P) ≫ q) deltaOneOne).flip
    exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q deltaOneOne).flip
  have : Mono (SSet.ι₀ (X := K)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x y h
    exact (Prod.mk.inj h).1
  have hψ_left : IsLeftFibration ψ := isLeftFibration_simplicialUndercategoryRestrict SSet.ι₀ P
  have hψ₁_left : IsLeftFibration ψ₁ := isLeftFibration_of_isPullback pbψ₁.flip hψ_left
  have hr₁_left : IsLeftFibration r₁ :=
    isLeftFibration_of_isPullback pbr₁.flip (isLeftFibration_simplicialUndercategoryProjection _)
  change trivialKanFibrations ψ₁
  apply trivialKanFibrations_of_isLeftFibration_of_vertexFibers hψ₁_left hr₁_left
  intro b
  let d : (Δ[0] : SSet.{u}) ⟶ M := b ≫ pullback.fst q deltaOneOne
  have hd : d ≫ q = deltaOneOne := by
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  have pbrP : IsPullback
      (pullback.fst (simplicialUndercategoryProjection P ≫ q) deltaOneOne)
      (ψ₁ ≫ r₁) (simplicialUndercategoryProjection P) (pullback.fst q deltaOneOne) := by
    have hcomp : ψ ≫ simplicialUndercategoryProjection (SSet.ι₀ ≫ P) =
        simplicialUndercategoryProjection P := hψ_proj
    simpa only [hcomp] using pbψ₁.flip.paste_vert pbr₁.flip
  let eSrc : pullback (ψ₁ ≫ r₁) b ≅ simplicialUndercategoryFiber P d :=
    ((IsPullback.of_hasPullback (ψ₁ ≫ r₁) b).paste_horiz pbrP).isoPullback
  let eTgt : pullback r₁ b ≅ simplicialUndercategoryFiber (SSet.ι₀ ≫ P) d :=
    ((IsPullback.of_hasPullback r₁ b).paste_horiz pbr₁.flip).isoPullback
  have hsq : pullback.lift (pullback.fst (ψ₁ ≫ r₁) b ≫ ψ₁) (pullback.snd (ψ₁ ≫ r₁) b)
        (by rw [Category.assoc, pullback.condition]) ≫ eTgt.hom =
      eSrc.hom ≫ simplicialUndercategoryFiberRestrict P SSet.ι₀ d := by
    apply pullback.hom_ext
    · simp only [Category.assoc, eTgt, eSrc, simplicialUndercategoryFiberChange_fst]
      rw [IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc,
        pullback.lift_fst_assoc, Category.assoc, hψ₁_fst, ← Category.assoc]
    · simp only [Category.assoc, eTgt, eSrc, simplicialUndercategoryFiberChange_snd]
      rw [IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
  have hMain : HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict P SSet.ι₀ d) :=
    hasSimplicialHomotopyInverse_undercategoryFiberRestrict_cocartesianFamily P hCocart hd
  have : (simplicialUndercategoryFiber P d).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : (simplicialUndercategoryFiber (SSet.ι₀ ≫ P) d).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ d
  have : (pullback (ψ₁ ≫ r₁) b).KanComplex := isFibrant_of_fibration eSrc.hom
  have : (pullback r₁ b).KanComplex := isFibrant_of_fibration eTgt.hom
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ eSrc.inv eTgt.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hsq.symm) hMain

end Lemma5231

/-! ### Section 4: HTT Lemma 5.2.3.2 -/

section Lemma5232

/-- Every constant edge in an inner fibration over `Δ[1]` is Cartesian (HTT Corollary 2.4.1.6). -/
private theorem isCartesianEdge_const_deltaOne {M : SSet.{u}} {q : M ⟶ Δ[1]}
    [InnerFibration q] (y : M _⦋0⦌) :
    IsCartesianEdge q (SSet.const y : (Δ[1] : SSet.{u}) ⟶ M) := by
  have : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  have hEdge : (SSet.Edge.id y).edge = SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{u}) ⟶ M) := by
    change M.map (SimplexCategory.σ (0 : Fin 1)).op y = _
    have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by decide
    rw [hσ]
    rfl
  exact (isCartesianEdge_iff_shared q _).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct q (SSet.const y)
      ⟨(SSet.Edge.InvStruct.invStructId y).ofEq hEdge⟩)

/-- **HTT Lemma 5.2.3.2 (1)** (April 9, 2017, printed p. 346, PDF p. 364).
Let `q : M ⟶ Δ[1]` be an inner fibration, `p : K ⟶ M` a diagram in the fiber `q⁻¹{0}`,
`f : c ⟶ d` a `q`-Cartesian edge of `M`, and `dBar` a vertex of `M_{p/}` lying over `d`.
Then there exists an edge `fBar : Δ[1] ⟶ M_{p/}` with target `dBar` lifting `f` along
`r = simplicialUndercategoryProjection p : M_{p/} ⟶ M`. -/
theorem exists_simplicialUndercategory_lift_of_isCartesianEdge
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {f : (Δ[1] : SSet.{u}) ⟶ M} (hf : IsCartesianEdge q f)
    (dBar : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p)
    (hdBar : dBar ≫ simplicialUndercategoryProjection p = stdSimplex.δ (0 : Fin 2) ≫ f) :
    ∃ fBar : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p,
      stdSimplex.δ (0 : Fin 2) ≫ fBar = dBar ∧
        fBar ≫ simplicialUndercategoryProjection p = f := by
  let u := (simplicialUndercategoryHomEquiv p Δ[0] dBar).val
  have hu_inl : simplicialJoinInl K Δ[0] ≫ u = p :=
    (simplicialUndercategoryHomEquiv p Δ[0] dBar).property
  have hu_inr : simplicialJoinInr K Δ[0] ≫ u = stdSimplex.δ (0 : Fin 2) ≫ f := by
    rw [← simplicialUndercategoryProjection_homEquiv, hdBar]
  let d' : K ⟶ simplicialOvercategory (stdSimplex.δ (0 : Fin 2) ≫ f) :=
    (simplicialOvercategoryHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) K).symm ⟨u, hu_inr⟩
  let baseLift : K ⟶ simplicialOvercategory (f ≫ q) :=
    (simplicialOvercategoryHomEquiv (f ≫ q) K).symm
      ⟨initialZeroJoinMap (f ≫ q), initialZeroJoinMap_inr (f ≫ q)⟩
  let rhs : K ⟶ relativeSimplicialOvercategory (stdSimplex.δ (0 : Fin 2)) f q :=
    pullback.lift d' baseLift (by
      apply (simplicialOvercategoryHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ f ≫ q) K).injective
      apply Subtype.ext
      apply simplicialJoin_hom_stdSimplex_one_ext
      · rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc,
          simplicialJoinInl_naturality, Category.id_comp]
        change simplicialJoinInl K _ ≫ u ≫ q =
          simplicialJoinInl K _ ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ _) ≫ initialZeroJoinMap _
        rw [← Category.assoc, hu_inl, hp, ← Category.assoc, simplicialJoinInl_naturality,
          Category.id_comp, initialZeroJoinMap_inl]
      · rw [(simplicialOvercategoryHomEquiv _ _ _).property,
          (simplicialOvercategoryHomEquiv _ _ _).property])
  have htriv : (monomorphisms SSet.{u}).rlp
      (simplicialOvercategoryRelativeComparison (stdSimplex.δ (0 : Fin 2)) f q) :=
    (trivialKanFibrations_iff_rlp_monomorphisms _).1 hf
  let bot : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ simplicialOvercategory f :=
    (SSet.Subcomplex.isInitialBot (X := K)).to _
  have sq : CommSq bot (⊥ : K.Subcomplex).ι
      (simplicialOvercategoryRelativeComparison (stdSimplex.δ (0 : Fin 2)) f q) rhs :=
    ⟨(SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _⟩
  obtain ⟨ℓ⟩ := ((htriv (⊥ : K.Subcomplex).ι (monomorphisms.infer_property _)).sq_hasLift
    sq).exists_lift
  let v := (simplicialOvercategoryHomEquiv f K ℓ.l).val
  have hv_inr : simplicialJoinInr K Δ[1] ≫ v = f :=
    (simplicialOvercategoryHomEquiv f K ℓ.l).property
  have hv_res : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ v = u := by
    have h1 := congrArg (· ≫ pullback.fst _ _) ℓ.fac_right
    simp only [Category.assoc, simplicialOvercategoryRelativeComparison_fst, rhs,
      pullback.lift_fst] at h1
    have h2 := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) K z).val) h1
    simpa only [simplicialOvercategoryHomEquiv_restrict, d', Equiv.apply_symm_apply] using h2
  have hv_inl : simplicialJoinInl K Δ[1] ≫ v = p := by
    have h1 : simplicialJoinInl K Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) =
        simplicialJoinInl K Δ[1] :=
      (simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).trans (Category.id_comp _)
    rw [← h1, Category.assoc, hv_res, hu_inl]
  let fBar : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p Δ[1]).symm ⟨v, hv_inl⟩
  refine ⟨fBar, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hv_res
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hv_inr

/-- **HTT Lemma 5.2.3.2 (2)** (April 9, 2017, printed p. 346, PDF p. 364).
In the setting of Lemma 5.2.3.2, every edge `fBar : Δ[1] ⟶ M_{p/}` lifting a `q`-Cartesian
edge `f` is `r`-Cartesian for `r = simplicialUndercategoryProjection p`. -/
theorem isCartesianEdge_simplicialUndercategoryProjection_of_isCartesianEdge
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {fBar : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p}
    (hf : IsCartesianEdge q (fBar ≫ simplicialUndercategoryProjection p)) :
    IsCartesianEdge (simplicialUndercategoryProjection p) fBar := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n g₀ g sq hfBar
  let m := 0 + n + 2
  let hornInc : (Λ[m, Fin.last m] : SSet.{u}) ⟶ Δ[m] := (horn m (Fin.last m)).ι
  have hma : MarkedSSet.markedAnodyne (MarkedSSet.lastHornInclusion.{u} (0 + n + 1)) :=
    MarkedSSet.markedAnodyne_lastHornInclusion (0 + n + 1)
  have hmarked : ∀ e ∈ (MarkedSSet.stdSimplexFinalEdgeMarked.{u} (0 + n + 1)).marked,
      IsCartesianEdge q (e ≫ g) := by
    intro e he
    rcases he with rfl | hdeg
    · have heq : MarkedSSet.finalEdge.{u} (0 + n + 1) =
          LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ hornInc :=
        (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n).symm
      rw [heq, Category.assoc, ← sq.w, ← Category.assoc, hfBar]
      exact hf
    · obtain ⟨y, rfl⟩ := hdeg
      rw [SSet.const_comp]
      exact isCartesianEdge_const_deltaOne _
  have htriv : (monomorphisms SSet.{u}).rlp
      (simplicialOvercategoryRelativeComparison hornInc g q) :=
    (trivialKanFibrations_iff_rlp_monomorphisms _).1
      (MarkedSSet.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne
        hma q g hmarked)
  let u := (simplicialUndercategoryHomEquiv p _ g₀).val
  have hu_inl : simplicialJoinInl K _ ≫ u = p :=
    (simplicialUndercategoryHomEquiv p _ g₀).property
  have hu_inr : simplicialJoinInr K _ ≫ u = hornInc ≫ g := by
    rw [← simplicialUndercategoryProjection_homEquiv, sq.w]
  let topOver : K ⟶ simplicialOvercategory (hornInc ≫ g) :=
    (simplicialOvercategoryHomEquiv (hornInc ≫ g) K).symm ⟨u, hu_inr⟩
  let baseOver : K ⟶ simplicialOvercategory (g ≫ q) :=
    (simplicialOvercategoryHomEquiv (g ≫ q) K).symm
      ⟨initialZeroJoinMap (g ≫ q), initialZeroJoinMap_inr (g ≫ q)⟩
  let rhs : K ⟶ relativeSimplicialOvercategory hornInc g q :=
    pullback.lift topOver baseOver (by
      apply (simplicialOvercategoryHomEquiv (hornInc ≫ g ≫ q) K).injective
      apply Subtype.ext
      apply simplicialJoin_hom_stdSimplex_one_ext
      · rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc,
          simplicialJoinInl_naturality, Category.id_comp]
        change simplicialJoinInl K _ ≫ u ≫ q =
          simplicialJoinInl K _ ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ _) ≫ initialZeroJoinMap _
        rw [← Category.assoc, hu_inl, hp, ← Category.assoc, simplicialJoinInl_naturality,
          Category.id_comp, initialZeroJoinMap_inl]
      · rw [(simplicialOvercategoryHomEquiv _ _ _).property,
          (simplicialOvercategoryHomEquiv _ _ _).property])
  let bot : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ simplicialOvercategory g :=
    (SSet.Subcomplex.isInitialBot (X := K)).to _
  have sqLift : CommSq bot (⊥ : K.Subcomplex).ι
      (simplicialOvercategoryRelativeComparison hornInc g q) rhs :=
    ⟨(SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _⟩
  obtain ⟨ℓ⟩ := ((htriv (⊥ : K.Subcomplex).ι (monomorphisms.infer_property _)).sq_hasLift
    sqLift).exists_lift
  let v := (simplicialOvercategoryHomEquiv g K ℓ.l).val
  have hv_inr : simplicialJoinInr K Δ[m] ≫ v = g :=
    (simplicialOvercategoryHomEquiv g K ℓ.l).property
  have hv_res : simplicialJoinBifunctor.map (𝟙 K ×ₘ hornInc) ≫ v = u := by
    have h1 := congrArg (· ≫ pullback.fst _ _) ℓ.fac_right
    simp only [Category.assoc, simplicialOvercategoryRelativeComparison_fst, rhs,
      pullback.lift_fst] at h1
    have h2 := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (hornInc ≫ g) K z).val) h1
    simpa only [simplicialOvercategoryHomEquiv_restrict, topOver, Equiv.apply_symm_apply] using h2
  have hv_inl : simplicialJoinInl K Δ[m] ≫ v = p := by
    have h1 : simplicialJoinInl K _ ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ hornInc) =
        simplicialJoinInl K Δ[m] :=
      (simplicialJoinInl_naturality (𝟙 K) hornInc).trans (Category.id_comp _)
    rw [← h1, Category.assoc, hv_res, hu_inl]
  let gBar : (Δ[m] : SSet.{u}) ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p Δ[m]).symm ⟨v, hv_inl⟩
  refine CommSq.HasLift.mk' ⟨gBar, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hv_res
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hv_inr

end Lemma5232

/-! ### Section 5: HTT Lemma 5.2.3.3 -/

section Lemma5233

/-- An inner fibration into `Δ[1]` has a quasicategory as its domain. -/
private theorem quasicategory_of_innerFibration_deltaOne {M : SSet.{u}} {q : M ⟶ Δ[1]}
    [InnerFibration q] : M.Quasicategory := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  exact SSet.quasicategory_of_innerFibration q

/-- The edge `(m + 1, 0) ⟶ (m + 1, 1)` of `Δ[m + 1] ⊗ Δ[1]` projects to `𝟙 Δ[1]`. -/
private theorem finalEdge_comp_prismSimplex_last_snd (m : ℕ) :
    MarkedSSet.finalEdge.{u} (m + 1) ≫ prismSimplex (Fin.last (m + 1)) ≫
        snd (Δ[m + 1] : SSet.{u}) Δ[1] = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  · change (prismWalk (Fin.last (m + 1)) (Fin.last (m + 1)).castSucc).2 = 0
    exact prismWalk_snd_of_le (Fin.last (m + 1)) (Fin.last (m + 1)).castSucc le_rfl
  · change (prismWalk (Fin.last (m + 1)) (Fin.last (m + 2))).2 = 1
    exact prismWalk_snd_of_lt (Fin.last (m + 1)) (Fin.last (m + 2)) (by show m + 1 < m + 2; omega)

/-- Lifting against `Λ[m + 2, Fin.last (m + 2)] ↪ Δ[m + 2]` whenever every lift of the final edge
is Cartesian. -/
private theorem hasLift_lastOuterHorn_of_lifts_cartesian {X M : SSet.{u}} {r : X ⟶ M}
    (m : ℕ) {d : (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) ⟶ X}
    {c : (Δ[m + 2] : SSet.{u}) ⟶ M}
    (sq : CommSq d (horn (m + 2) (Fin.last (m + 2))).ι r c)
    (hCart : ∀ fBar : (Δ[1] : SSet.{u}) ⟶ X,
      fBar ≫ r = MarkedSSet.finalEdge.{u} (m + 1) ≫ c → IsCartesianEdge r fBar) :
    sq.HasLift := by
  have hAux : ∀ (k : ℕ) (_ : 0 + m = k)
      {d : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ X}
      {c : (Δ[k + 2] : SSet.{u}) ⟶ M}
      (sq : CommSq d (horn (k + 2) (Fin.last (k + 2))).ι r c),
      (∀ fBar : (Δ[1] : SSet.{u}) ⟶ X,
        fBar ≫ r = MarkedSSet.finalEdge.{u} (k + 1) ≫ c → IsCartesianEdge r fBar) →
      sq.HasLift := by
    rintro _ rfl d c sq hCart
    have hEdgeBase : (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge m ≫ d) ≫ r =
        MarkedSSet.finalEdge.{u} (0 + m + 1) ≫ c := by
      rw [Category.assoc, sq.w, ← Category.assoc,
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion m]
    exact (isCartesianEdge_iff_hasLift_lastOuterHorn r _).1 (hCart _ hEdgeBase) m sq rfl
  exact hAux m (Nat.zero_add m) sq hCart

/-- For a left fibration `r : X ⟶ M`, lifting a cylinder from `terminalPrism (m + 1)` to
`Δ[m + 1] ⊗ Δ[1]` over a fixed edge `f : Δ[1] ⟶ M` succeeds whenever every lift of `f` to `X`
is `r`-Cartesian. -/
private theorem hasLift_terminalPrism_of_lifts_cartesian {X M : SSet.{u}}
    {r : X ⟶ M} (hr : IsLeftFibration r) {f : (Δ[1] : SSet.{u}) ⟶ M}
    (hCart : ∀ fBar : (Δ[1] : SSet.{u}) ⟶ X, fBar ≫ r = f → IsCartesianEdge r fBar)
    (m : ℕ) {a : (terminalPrism (m + 1) : SSet.{u}) ⟶ X}
    (ha : a ≫ r = (terminalPrism (m + 1)).ι ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ f) :
    ∃ H : (Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (terminalPrism (m + 1)).ι ≫ H = a ∧
      H ≫ r = snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ f := by
  have hStage : ∀ k : ℕ, k ≤ m + 2 →
      ∃ Fk : (terminalPrismStage (m + 1) k : SSet.{u}) ⟶ X,
        Subcomplex.homOfLE (terminalPrism_le_stage (m + 1) k) ≫ Fk = a ∧
        Fk ≫ r = (terminalPrismStage (m + 1) k).ι ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ f := by
    intro k hk
    induction k with
    | zero =>
      let e0 : (terminalPrismStage (m + 1) 0 : SSet.{u}) ≅ (terminalPrism (m + 1) : SSet.{u}) :=
        Subcomplex.eqToIso (terminalPrismStage_zero (m + 1))
      refine ⟨e0.hom ≫ a, ?_, ?_⟩
      · have hId : Subcomplex.homOfLE (terminalPrism_le_stage (m + 1) 0) ≫ e0.hom =
            𝟙 (terminalPrism (m + 1) : SSet.{u}) := by
          apply (cancel_mono (terminalPrism (m + 1)).ι).1
          rw [Category.id_comp, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
            Subcomplex.homOfLE_ι]
        rw [← Category.assoc, hId, Category.id_comp]
      · rw [Category.assoc, ha, ← Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
    | succ k ih =>
      obtain ⟨Fk, hFk_init, hFk_r⟩ := ih (Nat.le_of_succ_le hk)
      let kf : Fin (m + 2) := ⟨k, hk⟩
      have po := terminalPrismStage_isPushout (m := m + 1) kf
      let hornMap : (Λ[m + 2, kf.succ] : SSet.{u}) ⟶ X :=
        ((terminalPrismStage (m + 1) k).lift _ (range_horn_le_terminalPrismStage kf)) ≫ Fk
      let baseSimp : (Δ[m + 2] : SSet.{u}) ⟶ M :=
        prismSimplex kf ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ f
      have hsq : CommSq hornMap (horn (m + 2) kf.succ).ι r baseSimp := by
        refine ⟨?_⟩
        rw [Category.assoc, hFk_r, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
      have hLift : hsq.HasLift := by
        by_cases hlast : k < m + 1
        · have h1 : kf.succ < Fin.last (m + 2) := by
            show k + 1 < m + 2; omega
          exact (hr (m + 1) kf.succ h1).sq_hasLift hsq
        · have hkEq : k = m + 1 := by omega
          subst hkEq
          refine hasLift_lastOuterHorn_of_lifts_cartesian m hsq fun fBar hfBar ↦ hCart fBar ?_
          rw [hfBar]
          change MarkedSSet.finalEdge (m + 1) ≫
              prismSimplex (Fin.last (m + 1)) ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ f = f
          rw [← Category.assoc (prismSimplex _), ← Category.assoc (MarkedSSet.finalEdge _),
            finalEdge_comp_prismSimplex_last_snd m, Category.id_comp]
      obtain ⟨ℓ⟩ := hLift.exists_lift
      let Fsucc : (terminalPrismStage (m + 1) (k + 1) : SSet.{u}) ⟶ X :=
        po.desc ℓ.l Fk ℓ.fac_left
      refine ⟨Fsucc, ?_, ?_⟩
      · have hcomp : Subcomplex.homOfLE (terminalPrism_le_stage (m + 1) (k + 1)) =
            Subcomplex.homOfLE (terminalPrism_le_stage (m + 1) k) ≫
              Subcomplex.homOfLE (terminalPrismStage_le_succ kf) := by
          apply (cancel_mono (terminalPrismStage (m + 1) (k + 1)).ι).1
          rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι]
        rw [hcomp, Category.assoc, po.inr_desc, hFk_init]
      · apply po.hom_ext
        · rw [po.inl_desc_assoc, ℓ.fac_right, ← Category.assoc, ← Category.assoc, Subcomplex.lift_ι,
            Category.assoc]
        · rw [po.inr_desc_assoc, hFk_r, ← Category.assoc, ← Category.assoc, Subcomplex.homOfLE_ι,
            Category.assoc]
  obtain ⟨Ftop, hFtop_init, hFtop_r⟩ := hStage (m + 2) le_rfl
  let eTop : ((Δ[m + 1] : SSet.{u}) ⊗ Δ[1]) ≅ (terminalPrismStage (m + 1) (m + 2) : SSet.{u}) :=
    (Subcomplex.topIso _).symm ≪≫ Subcomplex.eqToIso (terminalPrismStage_last (m + 1)).symm
  have heTop_ι : eTop.hom ≫ (terminalPrismStage (m + 1) (m + 2)).ι = 𝟙 _ := by
    change (Subcomplex.topIso _).inv ≫
        (Subcomplex.eqToIso (terminalPrismStage_last (m + 1)).symm).hom ≫
        (terminalPrismStage (m + 1) (m + 2)).ι = 𝟙 _
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
    exact (Subcomplex.topIso _).inv_hom_id
  refine ⟨eTop.hom ≫ Ftop, ?_, ?_⟩
  · have hEq : (terminalPrism (m + 1)).ι ≫ eTop.hom =
        Subcomplex.homOfLE (terminalPrism_le_stage (m + 1) (m + 2)) := by
      apply (cancel_mono (terminalPrismStage (m + 1) (m + 2)).ι).1
      rw [Category.assoc, heTop_ι, Category.comp_id, Subcomplex.homOfLE_ι]
    rw [← Category.assoc, hEq, hFtop_init]
  · rw [Category.assoc, hFtop_r, ← Category.assoc, heTop_ι, Category.id_comp]

/-- **HTT Lemma 5.2.3.3 (trivial Kan fibration on target evaluation)** (April 9, 2017,
printed p. 348, PDF p. 366).
For an inner fibration `q : M ⟶ Δ[1]`, a diagram `p : K ⟶ M` in `q⁻¹{0}`, and a `q`-Cartesian
edge `f : c ⟶ d` of `M`, the target evaluation `v : (M_{p/})^{Δ¹} ×_{M^{Δ¹}} {f} ⟶ M_{p/} ×_M {d}`
is a trivial Kan fibration. -/
theorem trivialKanFibrations_edgeTargetEvaluation_simplicialUndercategory
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c d : M _⦋0⦌} (f : SSet.Edge c d)
    (hf : IsCartesianEdge q (SSet.yonedaEquiv.symm f.edge)) :
    trivialKanFibrations
      (edgeTargetEvaluation (simplicialUndercategoryProjection p) f) := by
  have : M.Quasicategory := quasicategory_of_innerFibration_deltaOne (q := q)
  let r := simplicialUndercategoryProjection p
  have hr : IsLeftFibration r := isLeftFibration_simplicialUndercategoryProjection p
  let fe : (Δ[1] : SSet.{u}) ⟶ M := SSet.yonedaEquiv.symm f.edge
  have hfe_target : stdSimplex.δ (0 : Fin 2) ≫ fe = SSet.yonedaEquiv.symm d :=
    edgeMap_target f
  rw [trivialKanFibrations_iff]
  intro n
  refine ⟨fun {a b} sq ↦ ?_⟩
  cases n with
  | zero =>
    let dBar : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
      b ≫ pullback.fst r (SSet.yonedaEquiv.symm d)
    have hdBar : dBar ≫ r = stdSimplex.δ (0 : Fin 2) ≫ fe := by
      have hsnd : b ≫ pullback.snd r (SSet.yonedaEquiv.symm d) = 𝟙 (Δ[0] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [Category.assoc, pullback.condition, hfe_target, ← Category.assoc, hsnd, Category.id_comp]
    obtain ⟨fBar, hfBar_tgt, hfBar_r⟩ :=
      exists_simplicialUndercategory_lift_of_isCartesianEdge p hp hf dBar hdBar
    let fCyl : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ simplicialUndercategory p := fst Δ[1] Δ[0] ≫ fBar
    have hfCyl_r : fCyl ≫ r = fst Δ[1] Δ[0] ≫ fe := by
      rw [Category.assoc, hfBar_r]
    let ℓ : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.sectionSpace r fe :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe Δ[0]).symm ⟨fCyl, hfCyl_r⟩
    have hBot : IsInitial ((boundary 0 : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).ofIso
        (Subcomplex.eqToIso SSet.boundary_zero.symm)
    refine CommSq.HasLift.mk' ⟨ℓ, hBot.hom_ext _ _, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, edgeTargetEvaluation_fst,
        LeanFormalizations.Quasicategories.edgeSectionEvaluationToTotal_comp]
      change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]) ≫
          (stdSimplex.δ (0 : Fin 2) ▷ Δ[0])) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe Δ[0] ℓ).val = dBar
      rw [Equiv.apply_symm_apply]
      change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]) ≫
          (stdSimplex.δ (0 : Fin 2) ▷ Δ[0])) ≫ fst Δ[1] Δ[0] ≫ fBar = dBar
      rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.lift_fst_assoc]
      have h0 : SSet.const (stdSimplex.obj₀Equiv.symm 0) = 𝟙 (Δ[0] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0, Category.id_comp, hfBar_tgt]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  | succ m =>
    let sideL : (Δ[1] : SSet.{u}) ⊗ (boundary (m + 1) : SSet.{u}) ⟶ simplicialUndercategory p :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe _ a).val
    have hsideL_r : sideL ≫ r = fst Δ[1] _ ≫ fe :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe _ a).property
    let side : (boundary (m + 1) : SSet.{u}) ⊗ Δ[1] ⟶ simplicialUndercategory p :=
      (β_ _ Δ[1]).hom ≫ sideL
    have hside_r : side ≫ r = snd _ Δ[1] ≫ fe := by
      rw [Category.assoc, hsideL_r, CartesianMonoidalCategory.braiding_hom_fst_assoc]
    let top : (Δ[m + 1] : SSet.{u}) ⟶ simplicialUndercategory p :=
      b ≫ pullback.fst r (SSet.yonedaEquiv.symm d)
    have htop_r : top ≫ r = SSet.ι₁ ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ fe := by
      have hsnd : b ≫ pullback.snd r (SSet.yonedaEquiv.symm d) =
          stdSimplex.isTerminalObj₀.from Δ[m + 1] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have hι₁ : SSet.ι₁ ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] =
          stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ stdSimplex.δ (0 : Fin 2) := by
        rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd, ← hfe_target,
        ← Category.assoc, ← hι₁, Category.assoc]
    have hoverlap : (boundary (m + 1)).ι ≫ top = SSet.ι₁ ≫ side := by
      have hsq_fst := congrArg (· ≫ pullback.fst r (SSet.yonedaEquiv.symm d)) sq.w
      simp only [Category.assoc] at hsq_fst
      rw [edgeTargetEvaluation_fst,
        LeanFormalizations.Quasicategories.edgeSectionEvaluationToTotal_comp] at hsq_fst
      rw [← hsq_fst]
      change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          (stdSimplex.δ (0 : Fin 2) ▷ _)) ≫ sideL = SSet.ι₁ ≫ (β_ _ Δ[1]).hom ≫ sideL
      rw [← Category.assoc]
      congr 1
    have po := SimplicialCylinderPrismComparison.isPushout_terminalPrism (boundary (m + 1))
    let prismMap : (terminalPrism (m + 1) : SSet.{u}) ⟶ simplicialUndercategory p :=
      po.desc top side hoverlap
    have hprismMap_r : prismMap ≫ r =
        (terminalPrism (m + 1)).ι ≫ snd (Δ[m + 1] : SSet.{u}) Δ[1] ≫ fe := by
      apply po.hom_ext
      · rw [po.inl_desc_assoc, htop_r, ← Category.assoc]
        dsimp only [terminalPrism]
        rw [← Category.assoc, SimplicialCylinderPrismComparison.terminalIn_ι, Category.assoc]
      · rw [po.inr_desc_assoc, hside_r, ← Category.assoc, Subcomplex.unionProd.ι₂_ι,
          CartesianMonoidalCategory.whiskerRight_snd_assoc]
    have hLiftsCart : ∀ fBar : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p,
        fBar ≫ r = fe → IsCartesianEdge r fBar := fun fBar hfBar ↦
      isCartesianEdge_simplicialUndercategoryProjection_of_isCartesianEdge p hp
        (by rw [hfBar]; exact hf)
    obtain ⟨H, hH_prism, hH_r⟩ :=
      hasLift_terminalPrism_of_lifts_cartesian hr hLiftsCart m hprismMap_r
    let HL : (Δ[1] : SSet.{u}) ⊗ Δ[m + 1] ⟶ simplicialUndercategory p := (β_ Δ[1] _).hom ≫ H
    have hHL_r : HL ≫ r = fst Δ[1] _ ≫ fe := by
      rw [Category.assoc, hH_r, CartesianMonoidalCategory.braiding_hom_snd_assoc]
    let ℓ : (Δ[m + 1] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.sectionSpace r fe :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe _).symm ⟨HL, hHL_r⟩
    refine CommSq.HasLift.mk' ⟨ℓ, ?_, ?_⟩
    · apply (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe _).injective
      apply Subtype.ext
      change uncurry (((boundary (m + 1)).ι ≫ ℓ) ≫ pullback.fst _ _) = sideL
      rw [Category.assoc, uncurry_natural_left]
      change ((Δ[1] : SSet.{u}) ◁ (boundary (m + 1)).ι) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe _ ℓ).val = sideL
      rw [Equiv.apply_symm_apply]
      change ((Δ[1] : SSet.{u}) ◁ (boundary (m + 1)).ι) ≫ (β_ Δ[1] _).hom ≫ H = sideL
      rw [BraidedCategory.braiding_naturality_right_assoc]
      have hsideEq : ((boundary (m + 1)).ι ▷ (Δ[1] : SSet.{u})) ≫ H = side := by
        rw [← Subcomplex.unionProd.ι₂_ι (boundary (m + 1)) terminalEndpoint, Category.assoc,
          hH_prism, po.inr_desc]
      rw [hsideEq]
      exact SymmetricCategory.symmetry_assoc _ _ sideL
    · apply pullback.hom_ext
      · rw [Category.assoc, edgeTargetEvaluation_fst,
          LeanFormalizations.Quasicategories.edgeSectionEvaluationToTotal_comp]
        change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            (stdSimplex.δ (0 : Fin 2) ▷ _)) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv r fe _ ℓ).val = top
        rw [Equiv.apply_symm_apply]
        have htopEq : SSet.ι₁ ≫ H = top := by
          rw [← SimplicialCylinderPrismComparison.terminalIn_ι (boundary (m + 1)), Category.assoc,
            hH_prism, po.inl_desc]
        rw [← htopEq]
        change (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            (stdSimplex.δ (0 : Fin 2) ▷ _)) ≫ (β_ Δ[1] _).hom ≫ H = SSet.ι₁ ≫ H
        rw [← Category.assoc]
        congr 1
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **HTT Lemma 5.2.3.3** (April 9, 2017, printed p. 348, PDF p. 366).
In the setting of Lemma 5.2.3.2, the transport morphism `f_! : M_{p/} ×_M {c} ⟶ M_{p/} ×_M {d}`
in the homotopy category of Kan complexes induced by a `q`-Cartesian edge `f : c ⟶ d` (Lemma 2.1.1.4)
is an isomorphism. -/
theorem isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c d : M _⦋0⦌} (f : SSet.Edge c d)
    (hf : IsCartesianEdge q (SSet.yonedaEquiv.symm f.edge)) :
    let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
    let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
    IsIso ((leftFibrationTransport (simplicialUndercategoryProjection p)
      (isLeftFibration_simplicialUndercategoryProjection p)).map
        (SSet.HomotopyCategory.homMk f)) := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
  let r := simplicialUndercategoryProjection p
  have hr : IsLeftFibration r := isLeftFibration_simplicialUndercategoryProjection p
  have hr' := (isLeftFibration_iff_leftFibrations r).1 hr
  have hu : (monomorphisms SSet.{u}).rlp (edgeSourceEvaluation r f) := by
    unfold edgeSourceEvaluation
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_edgeSectionEvaluation_source r hr'
        (SSet.yonedaEquiv.symm f.edge))
      (rlp_of_isIso _ _)
  have hv : (monomorphisms SSet.{u}).rlp (edgeTargetEvaluation r f) :=
    (trivialKanFibrations_iff_rlp_monomorphisms _).1
      (trivialKanFibrations_edgeTargetEvaluation_simplicialUndercategory p hp f hf)
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hu
  have hKanC : (pullback r (SSet.yonedaEquiv.symm c)).KanComplex :=
    (vertexFiber r hr' (SSet.yonedaEquiv.symm c)).isKan
  have hKanD : (pullback r (SSet.yonedaEquiv.symm d)).KanComplex :=
    (vertexFiber r hr' (SSet.yonedaEquiv.symm d)).isKan
  have hFibU : Fibration (edgeSourceEvaluation r f) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      ((MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms) _ hu)
  have hKanX : (LeanFormalizations.Quasicategories.sectionSpace r
      (SSet.yonedaEquiv.symm f.edge)).KanComplex :=
    isFibrant_of_fibration (edgeSourceEvaluation r f)
  let kC : KanHomotopyCategory.{u} := vertexFiber r hr' (SSet.yonedaEquiv.symm c)
  let kD : KanHomotopyCategory.{u} := vertexFiber r hr' (SSet.yonedaEquiv.symm d)
  let kX : KanHomotopyCategory.{u} := ⟨_, hKanX⟩
  let uMap : kX.obj ⟶ kC.obj := edgeSourceEvaluation r f
  let vMap : kX.obj ⟶ kD.obj := edgeTargetEvaluation r f
  let sMap : kC.obj ⟶ kX.obj := s
  have hIsoU : IsIso (classOf (X := kX) (Y := kC) uMap) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse uMap).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms uMap hu)
  have hIsoV : IsIso (classOf (X := kX) (Y := kD) vMap) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse vMap).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms vMap hv)
  have hIsoS : IsIso (classOf (X := kC) (Y := kX) sMap) := by
    have hs' : sMap ≫ uMap = 𝟙 kC.obj := hs
    have hcomp : classOf (X := kC) (Y := kX) sMap ≫ classOf (X := kX) (Y := kC) uMap = 𝟙 kC := by
      rw [← classOf_comp (X := kC) (Y := kX) (Z := kC) sMap uMap, hs', classOf_id]
    have : IsIso (classOf (X := kC) (Y := kX) sMap ≫ classOf (X := kX) (Y := kC) uMap) := by
      rw [hcomp]
      infer_instance
    exact IsIso.of_isIso_comp_right (classOf (X := kC) (Y := kX) sMap)
      (classOf (X := kX) (Y := kC) uMap)
  dsimp only
  rw [leftFibrationTransport_map_homMk,
    ← transportOnEdge_eq_of_sourceSection r hr' f s hs]
  change IsIso (classOf (X := kC) (Y := kD) (sMap ≫ vMap))
  rw [classOf_comp (X := kC) (Y := kX) (Z := kD) sMap vMap]
  infer_instance

/-- **HTT Lemma 5.2.3.3 (homotopy equivalence form)**: any representative `k : M_{p/} ×_M {c} ⟶
M_{p/} ×_M {d}` of the transport map induced by a `q`-Cartesian edge `f : c ⟶ d` has a simplicial
homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_of_eq_leftFibrationTransport_simplicialUndercategory
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q]
    (p : K ⟶ M) (hp : p ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c d : M _⦋0⦌} (f : SSet.Edge c d)
    (hf : IsCartesianEdge q (SSet.yonedaEquiv.symm f.edge))
    (k : pullback (simplicialUndercategoryProjection p) (SSet.yonedaEquiv.symm c) ⟶
      pullback (simplicialUndercategoryProjection p) (SSet.yonedaEquiv.symm d))
    (hk :
      let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
      let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
      classOf (X := (leftFibrationTransport (simplicialUndercategoryProjection p)
        (isLeftFibration_simplicialUndercategoryProjection p)).obj (.mk c))
        (Y := (leftFibrationTransport (simplicialUndercategoryProjection p)
          (isLeftFibration_simplicialUndercategoryProjection p)).obj (.mk d)) k =
      (leftFibrationTransport (simplicialUndercategoryProjection p)
        (isLeftFibration_simplicialUndercategoryProjection p)).map
          (SSet.HomotopyCategory.homMk f)) :
    HasSimplicialHomotopyInverse k := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
  have hIso := isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge p hp f hf
  dsimp only at hIso hk
  rw [← hk] at hIso
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := (leftFibrationTransport (simplicialUndercategoryProjection p)
      (isLeftFibration_simplicialUndercategoryProjection p)).obj (.mk c))
    (Y := (leftFibrationTransport (simplicialUndercategoryProjection p)
      (isLeftFibration_simplicialUndercategoryProjection p)).obj (.mk d)) k).1 hIso

end Lemma5233

/-! ### Section 6: HTT Lemma 5.2.3.4 and correspondence-level colimit preservation -/

section Lemma5234

private theorem mono_simplicialJoinInl (X Y : SSet.{u}) :
    Mono (simplicialJoinInl X Y) := by
  let i := initial.to Y
  let : Mono i := inferInstanceAs (Mono (initial.to Y))
  have : IsIso (simplicialJoinInl X (⊥_ SSet.{u})) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial X
  have : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ i)) := simplicialJoin_map_mono (𝟙 X) i
  have h := simplicialJoinInl_naturality (𝟙 X) i
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

@[reassoc]
private theorem pullback_congrHom_hom_fst {X Y Z : SSet.{u}}
    {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.fst f₂ g₂ = pullback.fst f₁ g₁ := by
  subst hf; subst hg; simp

@[reassoc]
private theorem pullback_congrHom_hom_snd {X Y Z : SSet.{u}}
    {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.snd f₂ g₂ = pullback.snd f₁ g₁ := by
  subst hf; subst hg; simp

/-- For a map `q : M ⟶ Δ[1]`, every vertex of `M` lies in the fiber over `0` or the fiber over `1`. -/
private theorem deltaOne_vertex_cases {M : SSet.{u}} (q : M ⟶ Δ[1]) (d : (Δ[0] : SSet.{u}) ⟶ M) :
    d ≫ q = deltaOneZero ∨ d ≫ q = deltaOneOne := by
  have hv : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (d ≫ q)) = 0 ∨
      stdSimplex.obj₀Equiv (SSet.yonedaEquiv (d ≫ q)) = 1 := by
    have h := (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (d ≫ q))).isLt
    cases hval : (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (d ≫ q))).val with
    | zero => left; exact Fin.ext hval
    | succ n =>
      right
      apply Fin.ext
      change (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (d ≫ q))).val = 1
      omega
  rcases hv with h0 | h1
  · left
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h0, deltaOneZero, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  · right
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h1, deltaOneOne, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

/-- For `q : M ⟶ Δ[1]` and `ι : pullback q (const v) ⟶ M` (`v = 0` or `v = 1`), any diagram
`r : A ⟶ pullback q (const v)` and vertex `d : Δ[0] ⟶ pullback q (const v)` have isomorphic
strict undercategory fibers in the fiber and in `M`. -/
private theorem isIso_simplicialUndercategoryFiberPostcomp_fiber
    {A M : SSet.{u}} (q : M ⟶ Δ[1]) (v : Fin 2)
    (r : A ⟶ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm v)))
    (d : (Δ[0] : SSet.{u}) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm v))) :
    IsIso (simplicialUndercategoryFiberPostcomp r
      (pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm v))) d) := by
  let cv : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm v)
  let F := pullback q cv
  let ι : F ⟶ M := pullback.fst q cv
  have hιq : ι ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm v) := by
    rw [pullback.condition, SSet.comp_const]
  let invFst : simplicialUndercategoryFiber (r ≫ ι) (d ≫ ι) ⟶ simplicialUndercategory r :=
    (simplicialUndercategoryHomEquiv r (simplicialUndercategoryFiber (r ≫ ι) (d ≫ ι))).symm
      ⟨pullback.lift
          (simplicialUndercategoryHomEquiv (r ≫ ι) _ (pullback.fst _ _)).val
          (stdSimplex.isTerminalObj₀.from _)
          (by
            apply simplicialJoin_hom_stdSimplex_one_ext
            · rw [← Category.assoc, (simplicialUndercategoryHomEquiv _ _ _).property,
                Category.assoc, hιq, SSet.comp_const, SSet.comp_const, SSet.comp_const]
            · rw [← Category.assoc, ← simplicialUndercategoryProjection_homEquiv,
                pullback.condition, Category.assoc, Category.assoc, hιq,
                SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]),
        by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst,
              (simplicialUndercategoryHomEquiv _ _ _).property]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let invMap : simplicialUndercategoryFiber (r ≫ ι) (d ≫ ι) ⟶ simplicialUndercategoryFiber r d :=
    pullback.lift invFst (pullback.snd _ _) (by
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [invFst]
      rw [Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← simplicialUndercategoryProjection_homEquiv,
          pullback.condition, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  let post := simplicialUndercategoryFiberPostcomp r ι d
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (simplicialUndercategoryHomEquiv r (simplicialUndercategoryFiber r d)).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      dsimp only [invFst]
      rw [Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst,
          ← simplicialUndercategoryHomEquiv_naturality (r ≫ ι) post (pullback.fst _ _)]
        change (simplicialUndercategoryHomEquiv (r ≫ ι) _
            (simplicialUndercategoryFiberPostcomp r ι d ≫ pullback.fst _ _)).val = _
        rw [simplicialUndercategoryFiberChange_fst, simplicialUndercategoryHomEquiv_change]
        have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (simplicialUndercategoryFiber r d)) = 𝟙 _ := by
          change simplicialJoinBifunctor.map (𝟙 (A, simplicialUndercategoryFiber r d)) = 𝟙 _
          exact simplicialJoinBifunctor.map_id _
        rw [hid, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, simplicialUndercategoryFiberChange_snd, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialUndercategoryFiberChange_fst, Category.id_comp]
      let T := simplicialUndercategoryFiber (r ≫ ι) (d ≫ ι)
      apply (simplicialUndercategoryHomEquiv (r ≫ ι) T).injective
      apply Subtype.ext
      rw [← Category.assoc]
      have h1 : (simplicialUndercategoryHomEquiv (r ≫ ι) T
          ((invMap ≫ pullback.fst (simplicialUndercategoryProjection r) d) ≫
            simplicialUndercategoryChange (r := r ≫ ι) r (𝟙 A) ι (by simp))).val =
          simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 T) ≫
            (simplicialUndercategoryHomEquiv r T
              (invMap ≫ pullback.fst (simplicialUndercategoryProjection r) d)).val ≫ ι :=
        simplicialUndercategoryHomEquiv_change r (𝟙 A) ι (by simp) _
      rw [h1, pullback.lift_fst]
      have h2 : (simplicialUndercategoryHomEquiv r T invFst).val ≫ ι =
          (simplicialUndercategoryHomEquiv (r ≫ ι) T (pullback.fst _ _)).val := by
        dsimp only [invFst]
        rw [Equiv.apply_symm_apply, pullback.lift_fst]
      rw [h2]
      have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 T) = 𝟙 _ := by
        change simplicialJoinBifunctor.map (𝟙 (A, T)) = 𝟙 _
        exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Strict undercategory fiber isomorphism along equal diagrams and equal base vertices. -/
private def simplicialUndercategoryFiberEqIso {A X : SSet.{u}} {r₁ r₂ : A ⟶ X} (hr : r₁ = r₂)
    {d₁ d₂ : (Δ[0] : SSet.{u}) ⟶ X} (hd : d₁ = d₂) :
    simplicialUndercategoryFiber r₁ d₁ ≅ simplicialUndercategoryFiber r₂ d₂ :=
  eqToIso (by subst hr; subst hd; rfl)

private theorem simplicialUndercategoryFiberEqIso_hom_fst {A X : SSet.{u}} {r₁ r₂ : A ⟶ X}
    (hr : r₁ = r₂) {d₁ d₂ : (Δ[0] : SSet.{u}) ⟶ X} (hd : d₁ = d₂) :
    (simplicialUndercategoryFiberEqIso hr hd).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ eqToHom (congrArg simplicialUndercategory hr) := by
  subst hr; subst hd; simp [simplicialUndercategoryFiberEqIso]

private theorem simplicialUndercategoryFiberRestrictTo_comp_postcomp {A B X Y : SSet.{u}}
    (pBar : B ⟶ X) (i : A ⟶ B) {r : A ⟶ X} (hr : i ≫ pBar = r) (f : X ⟶ Y)
    (d : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialUndercategoryFiberRestrictTo pBar i hr d ≫
        simplicialUndercategoryFiberPostcomp r f d =
      simplicialUndercategoryFiberPostcomp pBar f d ≫
        simplicialUndercategoryFiberRestrictTo (pBar ≫ f) i
          (by rw [← Category.assoc, hr]) (d ≫ f) := by
  let L₁ := simplicialUndercategoryFiberRestrictTo pBar i hr d
  let L₂ := simplicialUndercategoryFiberPostcomp r f d
  let R₁ := simplicialUndercategoryFiberPostcomp pBar f d
  let R₂ := simplicialUndercategoryFiberRestrictTo (pBar ≫ f) i
    (by rw [← Category.assoc, hr]) (d ≫ f)
  change L₁ ≫ L₂ = R₁ ≫ R₂
  apply pullback.hom_ext
  · rw [Category.assoc L₁ L₂, Category.assoc R₁ R₂]
    dsimp only [L₁, L₂, R₁, R₂, simplicialUndercategoryFiberRestrictTo,
      simplicialUndercategoryFiberPostcomp]
    rw [simplicialUndercategoryFiberChange_fst, simplicialUndercategoryFiberChange_fst,
      ← Category.assoc, simplicialUndercategoryFiberChange_fst,
      ← Category.assoc, simplicialUndercategoryFiberChange_fst]
    let T := simplicialUndercategoryFiber pBar d
    apply (simplicialUndercategoryHomEquiv (r ≫ f) T).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
    have hid1 : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 T) = 𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (A, T)) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    have hid2 : simplicialJoinBifunctor.map (𝟙 B ×ₘ 𝟙 T) = 𝟙 _ := by
      change simplicialJoinBifunctor.map (𝟙 (B, T)) = 𝟙 _
      exact simplicialJoinBifunctor.map_id _
    rw [hid1, hid2, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
      Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem pullback_lift_change_comp_eqIso {A B X : SSet.{u}}
    (pBar : B ⟶ X) (i : A ⟶ B) {r : A ⟶ X} (hr : i ≫ pBar = r)
    {d₁ d₂ : (Δ[0] : SSet.{u}) ⟶ X} (hd : d₁ = d₂) :
    let φ := simplicialUndercategoryChange (r := i ≫ pBar) pBar i (𝟙 X) (by simp)
    have hφ : φ ≫ simplicialUndercategoryProjection (i ≫ pBar) =
        simplicialUndercategoryProjection pBar := by
      rw [simplicialUndercategoryChange_projection, Category.comp_id]
    pullback.lift (pullback.fst (φ ≫ simplicialUndercategoryProjection (i ≫ pBar)) d₁ ≫ φ)
        (pullback.snd (φ ≫ simplicialUndercategoryProjection (i ≫ pBar)) d₁)
        (by rw [Category.assoc, pullback.condition]) ≫
      (simplicialUndercategoryFiberEqIso hr hd).hom =
    (pullback.congrHom hφ hd).hom ≫
      simplicialUndercategoryFiberRestrictTo pBar i hr d₂ := by
  subst hr; subst hd
  intro φ hφ
  apply pullback.hom_ext
  · rw [Category.assoc, simplicialUndercategoryFiberEqIso_hom_fst, eqToHom_refl, Category.comp_id,
      pullback.lift_fst, Category.assoc, simplicialUndercategoryFiberChange_fst,
      pullback_congrHom_hom_fst_assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Naturality of left-fibration transport in `KanHomotopyCategory` for a morphism `φ : X ⟶ Y`
over a common base `M`. -/
private theorem leftFibrationTransport_naturality_square {X Y M : SSet.{u}} [M.Quasicategory]
    {pX : X ⟶ M} {pY : Y ⟶ M} (hpX : IsLeftFibration pX) (hpY : IsLeftFibration pY)
    (φ : X ⟶ Y) (hφ : φ ≫ pY = pX) {c d : M _⦋0⦌} (f : SSet.Edge c d) :
    let φc : pullback pX (SSet.yonedaEquiv.symm c) ⟶ pullback pY (SSet.yonedaEquiv.symm c) :=
      pullback.lift (pullback.fst pX _ ≫ φ) (pullback.snd pX _)
        (by rw [Category.assoc, hφ, pullback.condition])
    let φd : pullback pX (SSet.yonedaEquiv.symm d) ⟶ pullback pY (SSet.yonedaEquiv.symm d) :=
      pullback.lift (pullback.fst pX _ ≫ φ) (pullback.snd pX _)
        (by rw [Category.assoc, hφ, pullback.condition])
    classOf (X := (leftFibrationTransport pX hpX).obj (.mk c))
        (Y := (leftFibrationTransport pY hpY).obj (.mk c)) φc ≫
      (leftFibrationTransport pY hpY).map (SSet.HomotopyCategory.homMk f) =
    (leftFibrationTransport pX hpX).map (SSet.HomotopyCategory.homMk f) ≫
      classOf (X := (leftFibrationTransport pX hpX).obj (.mk d))
        (Y := (leftFibrationTransport pY hpY).obj (.mk d)) φd := by
  intro φc φd
  rw [leftFibrationTransport_map_homMk, leftFibrationTransport_map_homMk]
  exact (transportOnEdge_natural pX ((isLeftFibration_iff_leftFibrations pX).1 hpX)
    pY ((isLeftFibration_iff_leftFibrations pY).1 hpY) φ hφ f).symm

/-- **HTT Lemma 5.2.3.4** (April 9, 2017, printed pp. 348–349, PDF pp. 366–367).
Let `q : M ⟶ Δ[1]` be a Cartesian fibration and let `C = q⁻¹{0}` with inclusion `ιC : C ⟶ M`.
Then `ιC` preserves all colimits which exist in `C`: if `pBar : K ⋆ Δ[0] ⟶ C` is a colimit diagram
in `C`, then `pBar ≫ ιC : K ⋆ Δ[0] ⟶ M` is a colimit diagram in `M`. -/
theorem IsCartesianFibration.isColimitDiagram_comp_fiberZeroInclusion
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} (hq : IsCartesianFibration q)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫
      pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))) := by
  let : InnerFibration q := hq.innerFibration
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
  let ιC := pullback.fst q deltaOneZero
  let p := simplicialJoinInl K Δ[0] ≫ pBar
  have hιCq : ιC ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [pullback.condition, SSet.comp_const]
  have hpBar_triv : trivialKanFibrations
      (simplicialUndercategoryChange (r := p) pBar (simplicialJoinInl K Δ[0]) (𝟙 _)
        (by rw [Category.comp_id])) :=
    (isColimitDiagram_iff_trivialKanFibrations_restrict pBar).1 hpBar
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict]
  let φ := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)
    (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) (𝟙 M) (by simp)
  have hφ_proj : φ ≫ simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC) =
      simplicialUndercategoryProjection (pBar ≫ ιC) := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := mono_simplicialJoinInl K Δ[0]
  have hφ_left : IsLeftFibration φ :=
    isLeftFibration_simplicialUndercategoryRestrict (simplicialJoinInl K Δ[0]) (pBar ≫ ιC)
  have hr_left : IsLeftFibration
      (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) :=
    isLeftFibration_simplicialUndercategoryProjection _
  have hFibZero : ∀ d : (Δ[0] : SSet.{u}) ⟶ M, d ≫ q = deltaOneZero →
      HasSimplicialHomotopyInverse
        (pullback.lift
          (pullback.fst (φ ≫ simplicialUndercategoryProjection _) d ≫ φ)
          (pullback.snd (φ ≫ simplicialUndercategoryProjection _) d)
          (by rw [Category.assoc, pullback.condition])) := by
    intro d hd
    let dC : (Δ[0] : SSet.{u}) ⟶ pullback q deltaOneZero :=
      pullback.lift d (𝟙 Δ[0]) (by rw [hd, Category.id_comp])
    have hdC : dC ≫ ιC = d := pullback.lift_fst _ _ _
    let φC := simplicialUndercategoryChange (r := p) pBar (simplicialJoinInl K Δ[0]) (𝟙 _)
      (by rw [Category.comp_id])
    have hFibC : HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict pBar (simplicialJoinInl K Δ[0]) dC) := by
      have hpb : IsPullback
          (simplicialUndercategoryFiberRestrict pBar (simplicialJoinInl K Δ[0]) dC)
          (pullback.fst (simplicialUndercategoryProjection pBar) dC)
          (pullback.fst (simplicialUndercategoryProjection p) dC) φC := by
        have outer : IsPullback
            (simplicialUndercategoryFiberRestrict pBar (simplicialJoinInl K Δ[0]) dC ≫
              pullback.snd (simplicialUndercategoryProjection p) dC)
            (pullback.fst (simplicialUndercategoryProjection pBar) dC) dC
            (φC ≫ simplicialUndercategoryProjection p) := by
          have hcomp : φC ≫ simplicialUndercategoryProjection p =
              simplicialUndercategoryProjection pBar := by
            rw [simplicialUndercategoryChange_projection, Category.comp_id]
          rw [hcomp, simplicialUndercategoryFiberChange_snd]
          exact (IsPullback.of_hasPullback (simplicialUndercategoryProjection pBar) dC).flip
        exact outer.of_right (simplicialUndercategoryFiberChange_fst _ _ _ _ _ _)
          (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) dC).flip
      have htriv : trivialKanFibrations
          (simplicialUndercategoryFiberRestrict pBar (simplicialJoinInl K Δ[0]) dC) := by
        rw [trivialKanFibrations_iff]
        intro n
        have : HasLiftingProperty (boundary n).ι φC := (trivialKanFibrations_iff _).1 hpBar_triv n
        exact hpb.flip.hasLiftingProperty (boundary n).ι
      exact hasSimplicialHomotopyInverse_of_trivialKanFibrations htriv
    have hIso1 : IsIso (simplicialUndercategoryFiberPostcomp pBar ιC dC) :=
      isIso_simplicialUndercategoryFiberPostcomp_fiber q 0 pBar dC
    have hIso2 : IsIso (simplicialUndercategoryFiberPostcomp p ιC dC) :=
      isIso_simplicialUndercategoryFiberPostcomp_fiber q 0 p dC
    have hSq : simplicialUndercategoryFiberRestrict pBar (simplicialJoinInl K Δ[0]) dC ≫
          simplicialUndercategoryFiberPostcomp p ιC dC =
        simplicialUndercategoryFiberPostcomp pBar ιC dC ≫
          simplicialUndercategoryFiberRestrictTo (pBar ≫ ιC) (simplicialJoinInl K Δ[0])
            (Category.assoc _ _ _).symm (dC ≫ ιC) :=
      simplicialUndercategoryFiberRestrictTo_comp_postcomp pBar (simplicialJoinInl K Δ[0]) rfl ιC dC
    have hKan1 : (simplicialUndercategoryFiber (pBar ≫ ιC) (dC ≫ ιC)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    have hKan2 : (simplicialUndercategoryFiber (p ≫ ιC) (dC ≫ ιC)).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    have hKanC1 : (simplicialUndercategoryFiber pBar dC).KanComplex :=
      isFibrant_of_fibration (simplicialUndercategoryFiberPostcomp pBar ιC dC)
    have hKanC2 : (simplicialUndercategoryFiber p dC).KanComplex :=
      isFibrant_of_fibration (simplicialUndercategoryFiberPostcomp p ιC dC)
    have hFibM : HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrictTo (pBar ≫ ιC) (simplicialJoinInl K Δ[0])
          (Category.assoc _ _ _).symm (dC ≫ ιC)) :=
      hasSimplicialHomotopyInverse_of_iso_square _ _
        (simplicialUndercategoryFiberPostcomp pBar ιC dC)
        (simplicialUndercategoryFiberPostcomp p ιC dC) hSq hFibC
    let eSrc : pullback (φ ≫ simplicialUndercategoryProjection _) d ≅
        simplicialUndercategoryFiber (pBar ≫ ιC) (dC ≫ ιC) :=
      pullback.congrHom hφ_proj hdC.symm
    let eTgt : pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) d ≅
        simplicialUndercategoryFiber (p ≫ ιC) (dC ≫ ιC) :=
      simplicialUndercategoryFiberEqIso (Category.assoc (simplicialJoinInl K Δ[0]) pBar ιC).symm
        hdC.symm
    have hKanS : (pullback (φ ≫ simplicialUndercategoryProjection _) d).KanComplex :=
      isFibrant_of_fibration eSrc.hom
    have hKanT : (pullback (simplicialUndercategoryProjection
        (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) d).KanComplex :=
      isFibrant_of_fibration eTgt.hom
    have hSq2 :
        pullback.lift
            (pullback.fst (φ ≫ simplicialUndercategoryProjection _) d ≫ φ)
            (pullback.snd (φ ≫ simplicialUndercategoryProjection _) d)
            (by rw [Category.assoc, pullback.condition]) ≫ eTgt.hom =
          eSrc.hom ≫ simplicialUndercategoryFiberRestrictTo (pBar ≫ ιC)
            (simplicialJoinInl K Δ[0]) (Category.assoc _ _ _).symm (dC ≫ ιC) :=
      pullback_lift_change_comp_eqIso (pBar ≫ ιC) (simplicialJoinInl K Δ[0])
        (Category.assoc (simplicialJoinInl K Δ[0]) pBar ιC).symm hdC.symm
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ eSrc.inv eTgt.inv
      (by
        rw [Iso.comp_inv_eq, Category.assoc eSrc.inv, Iso.eq_inv_comp]
        exact hSq2.symm) hFibM
  apply trivialKanFibrations_of_isLeftFibration_of_vertexFibers hφ_left hr_left
  intro d
  rcases deltaOne_vertex_cases q d with hd0 | hd1
  · exact hFibZero d hd0
  · have hd1' : d ≫ q = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1] := by
      rw [Category.comp_id, ← deltaOneOne_eq_δ_zero, hd1]
    obtain ⟨fMap, hfMap_tgt, hfMap_q, hfMap_cart⟩ := hq.2 (𝟙 Δ[1]) d hd1'
    let fEdge := SSet.Edge.mk' (SSet.yonedaEquiv fMap)
    have hfEdge_symm : SSet.yonedaEquiv.symm fEdge.edge = fMap := Equiv.symm_apply_apply _ _
    have hc_eq : SSet.yonedaEquiv.symm (M.δ (1 : Fin 2) (SSet.yonedaEquiv fMap)) =
        stdSimplex.δ (1 : Fin 2) ≫ fMap := by
      rw [← edgeMap_source fEdge, hfEdge_symm]
    have hd_eq : SSet.yonedaEquiv.symm (M.δ (0 : Fin 2) (SSet.yonedaEquiv fMap)) = d := by
      rw [← edgeMap_target fEdge, hfEdge_symm, hfMap_tgt]
    have hc0 : (stdSimplex.δ (1 : Fin 2) ≫ fMap) ≫ q = deltaOneZero := by
      rw [Category.assoc, hfMap_q, Category.comp_id, deltaOneZero_eq_δ_one]
    have hFibC := hFibZero (stdSimplex.δ (1 : Fin 2) ≫ fMap) hc0
    have hpBar_q : (pBar ≫ ιC) ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Category.assoc, hιCq, SSet.comp_const]
    have hp_q : (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC) ≫ q =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Category.assoc, hpBar_q, SSet.comp_const]
    have hIsoTop := isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge
      (pBar ≫ ιC) hpBar_q fEdge (by rwa [hfEdge_symm])
    have hIsoBot := isIso_leftFibrationTransport_simplicialUndercategory_of_isCartesianEdge
      (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC) hp_q fEdge (by rwa [hfEdge_symm])
    have hNat := leftFibrationTransport_naturality_square
      (isLeftFibration_simplicialUndercategoryProjection (pBar ≫ ιC)) hr_left φ hφ_proj fEdge
    let φc := pullback.lift
      (pullback.fst (simplicialUndercategoryProjection (pBar ≫ ιC))
          (SSet.yonedaEquiv.symm (M.δ (1 : Fin 2) (SSet.yonedaEquiv fMap))) ≫ φ)
      (pullback.snd _ _) (by rw [Category.assoc, hφ_proj, pullback.condition])
    let φd := pullback.lift
      (pullback.fst (simplicialUndercategoryProjection (pBar ≫ ιC))
          (SSet.yonedaEquiv.symm (M.δ (0 : Fin 2) (SSet.yonedaEquiv fMap))) ≫ φ)
      (pullback.snd _ _) (by rw [Category.assoc, hφ_proj, pullback.condition])
    have hφc_hi : HasSimplicialHomotopyInverse φc := by
      let e1 : pullback (φ ≫ simplicialUndercategoryProjection _)
          (stdSimplex.δ (1 : Fin 2) ≫ fMap) ≅
          pullback (simplicialUndercategoryProjection (pBar ≫ ιC))
            (SSet.yonedaEquiv.symm (M.δ (1 : Fin 2) (SSet.yonedaEquiv fMap))) :=
        pullback.congrHom hφ_proj hc_eq.symm
      let e2 : pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
          (stdSimplex.δ (1 : Fin 2) ≫ fMap) ≅
          pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
            (SSet.yonedaEquiv.symm (M.δ (1 : Fin 2) (SSet.yonedaEquiv fMap))) :=
        pullback.congrHom rfl hc_eq.symm
      have : (pullback (simplicialUndercategoryProjection (pBar ≫ ιC))
          (SSet.yonedaEquiv.symm (M.δ (1 : Fin 2) (SSet.yonedaEquiv fMap)))).KanComplex :=
        kanComplex_simplicialUndercategoryFiber _ _
      have : (pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
          (SSet.yonedaEquiv.symm (M.δ (1 : Fin 2) (SSet.yonedaEquiv fMap)))).KanComplex :=
        kanComplex_simplicialUndercategoryFiber _ _
      have : (pullback (φ ≫ simplicialUndercategoryProjection _)
          (stdSimplex.δ (1 : Fin 2) ≫ fMap)).KanComplex := isFibrant_of_fibration e1.hom
      have : (pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
          (stdSimplex.δ (1 : Fin 2) ≫ fMap)).KanComplex := isFibrant_of_fibration e2.hom
      refine hasSimplicialHomotopyInverse_of_iso_square _ φc e1.hom e2.hom ?_ hFibC
      apply pullback.hom_ext
      · rw [Category.assoc, pullback_congrHom_hom_fst, pullback.lift_fst, Category.assoc,
          pullback.lift_fst, pullback_congrHom_hom_fst_assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hIsoφc : IsIso (classOf
        (X := (leftFibrationTransport (simplicialUndercategoryProjection (pBar ≫ ιC))
          (isLeftFibration_simplicialUndercategoryProjection _)).obj (.mk _))
        (Y := (leftFibrationTransport _ hr_left).obj (.mk _)) φc) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hφc_hi
    have hIsoφd : IsIso (classOf
        (X := (leftFibrationTransport (simplicialUndercategoryProjection (pBar ≫ ιC))
          (isLeftFibration_simplicialUndercategoryProjection _)).obj (.mk _))
        (Y := (leftFibrationTransport _ hr_left).obj (.mk _)) φd) := by
      have hCompIso : IsIso ((leftFibrationTransport (simplicialUndercategoryProjection (pBar ≫ ιC))
          (isLeftFibration_simplicialUndercategoryProjection _)).map
            (SSet.HomotopyCategory.homMk fEdge) ≫
          classOf (X := (leftFibrationTransport (simplicialUndercategoryProjection (pBar ≫ ιC))
            (isLeftFibration_simplicialUndercategoryProjection _)).obj (.mk _))
            (Y := (leftFibrationTransport _ hr_left).obj (.mk _)) φd) := by
        rw [← hNat]
        infer_instance
      exact IsIso.of_isIso_comp_left
        ((leftFibrationTransport (simplicialUndercategoryProjection (pBar ≫ ιC))
          (isLeftFibration_simplicialUndercategoryProjection _)).map
            (SSet.HomotopyCategory.homMk fEdge)) _
    have hφd_hi : HasSimplicialHomotopyInverse φd :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hIsoφd
    let e1 : pullback (simplicialUndercategoryProjection (pBar ≫ ιC))
        (SSet.yonedaEquiv.symm (M.δ (0 : Fin 2) (SSet.yonedaEquiv fMap))) ≅
        pullback (φ ≫ simplicialUndercategoryProjection _) d :=
      pullback.congrHom hφ_proj.symm hd_eq
    let e2 : pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
        (SSet.yonedaEquiv.symm (M.δ (0 : Fin 2) (SSet.yonedaEquiv fMap))) ≅
        pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) d :=
      pullback.congrHom rfl hd_eq
    have : (pullback (simplicialUndercategoryProjection (pBar ≫ ιC))
        (SSet.yonedaEquiv.symm (M.δ (0 : Fin 2) (SSet.yonedaEquiv fMap)))).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    have : (pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
        (SSet.yonedaEquiv.symm (M.δ (0 : Fin 2) (SSet.yonedaEquiv fMap)))).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    have : (pullback (φ ≫ simplicialUndercategoryProjection _) d).KanComplex :=
      isFibrant_of_fibration e1.inv
    have : (pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC))
        d).KanComplex := isFibrant_of_fibration e2.inv
    refine hasSimplicialHomotopyInverse_of_iso_square φd _ e1.hom e2.hom ?_ hφd_hi
    apply pullback.hom_ext
    · rw [Category.assoc, pullback_congrHom_hom_fst, pullback.lift_fst, Category.assoc,
        pullback.lift_fst, pullback_congrHom_hom_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Right-anodyne inclusion `ι₁ : A ⟶ A ⊗ Δ[1]`. -/
private theorem isRightAnodyne_ι₁ (A : SSet.{u}) : IsRightAnodyne (SSet.ι₁ (X := A)) := by
  have hδ0 : IsRightAnodyne (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [stdSimplex.δ_zero_eq_const]
    exact isRightAnodyne_const_stdSimplex_last 1
  have h1 : IsRightAnodyne (A ◁ (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    isRightAnodyne_whiskerLeft hδ0
  let e : A ≅ A ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
      inv := fst A Δ[0]
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hEq : SSet.ι₁ (X := A) = e.hom ≫ (A ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e, SSet.ι₁]
    · simp [e, SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [isRightAnodyne_iff_rightAnodyneExtensions, hEq]
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at h1
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  change LeanFormalizations.Quasicategories.rightFibrations.llp _ at h1
  have : IsIso e.hom := Iso.isIso_hom e
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ e.hom) h1

/-- Pointwise fiber chase over `d ∈ q⁻¹{1}` comparing the strict undercategory fibers of
`pBar ≫ ιC` and `pBar ≫ f ≫ ιD` via a `q`-coCartesian natural transformation `F`. -/
private theorem hasSimplicialHomotopyInverse_fiberOne_of_cocartesianNatTrans
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} [InnerFibration q] [M.Quasicategory]
    (f : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (F : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) ⊗
        (Δ[1] : SSet.{u}) ⟶ M)
    (hF₀ : SSet.ι₀ ≫ F =
      pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hF₁ : SSet.ι₁ ≫ F =
      f ≫ pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (hCocart : ∀ c : (pullback q
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ F))
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (d : (Δ[0] : SSet.{u}) ⟶ M) (hd : d ≫ q = deltaOneOne)
    (hVertC : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo
        (pBar ≫ pullback.fst q deltaOneZero) (simplicialJoinInl K Δ[0])
        (Category.assoc _ _ _).symm d)) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo
        (pBar ≫ f ≫ pullback.fst q deltaOneOne) (simplicialJoinInl K Δ[0])
        (Category.assoc _ _ _).symm d) := by
  let ιC := pullback.fst q deltaOneZero
  let ιD := pullback.fst q deltaOneOne
  let p := simplicialJoinInl K Δ[0] ≫ pBar
  let PBar : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ M := (pBar ▷ Δ[1]) ≫ F
  let P : K ⊗ Δ[1] ⟶ M := (p ▷ Δ[1]) ≫ F
  have hPBar_cocart : ∀ v : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ PBar) := by
    intro v
    have hEq : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ PBar =
        lift (SSet.const (pBar.app (op ⦋0⦌) v)) (𝟙 (Δ[1] : SSet.{u})) ≫ F := by
      dsimp only [PBar]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hEq]
    exact hCocart _
  have hP_cocart : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P) := by
    intro k
    have hEq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P =
        lift (SSet.const (p.app (op ⦋0⦌) k)) (𝟙 (Δ[1] : SSet.{u})) ≫ F := by
      dsimp only [P]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hEq]
    exact hCocart _
  have hPBar_ι₀ : SSet.ι₀ ≫ PBar = pBar ≫ ιC := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hF₀]
  have hP_ι₀ : SSet.ι₀ ≫ P = p ≫ ιC := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hF₀]
  have hPBar_ι₁ : SSet.ι₁ ≫ PBar = pBar ≫ f ≫ ιD := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hF₁]
  have hP_ι₁ : SSet.ι₁ ≫ P = p ≫ f ≫ ιD := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hF₁]
  have hP_res : (simplicialJoinInl K Δ[0] ▷ (Δ[1] : SSet.{u})) ≫ PBar = P := by
    dsimp only [PBar, P, p]
    rw [← Category.assoc, ← comp_whiskerRight]
  have hι₀_PBar : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo PBar SSet.ι₀ hPBar_ι₀ d) := by
    have h := hasSimplicialHomotopyInverse_undercategoryFiberRestrict_cocartesianFamily
      PBar hPBar_cocart hd
    have hE : ∀ {r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ M} (hr : SSet.ι₀ ≫ PBar = r),
        HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrictTo PBar SSet.ι₀ hr d) := by
      intro r hr; subst hr; exact h
    exact hE hPBar_ι₀
  have hι₀_P : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo P SSet.ι₀ hP_ι₀ d) := by
    have h := hasSimplicialHomotopyInverse_undercategoryFiberRestrict_cocartesianFamily
      P hP_cocart hd
    have hE : ∀ {r : K ⟶ M} (hr : SSet.ι₀ ≫ P = r),
        HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrictTo P SSet.ι₀ hr d) := by
      intro r hr; subst hr; exact h
    exact hE hP_ι₀
  have hι₁_PBar : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo PBar SSet.ι₁ hPBar_ι₁ d) :=
    hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrictTo_of_rightAnodyne
      PBar SSet.ι₁ hPBar_ι₁ (isRightAnodyne_ι₁ _) d
  have hι₁_P : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo P SSet.ι₁ hP_ι₁ d) :=
    hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrictTo_of_rightAnodyne
      P SSet.ι₁ hP_ι₁ (isRightAnodyne_ι₁ _) d
  let g₀ : Over.mk (p ≫ ιC) ⟶ Over.mk (pBar ≫ ιC) :=
    Over.homMk (simplicialJoinInl K Δ[0]) (Category.assoc _ _ _).symm
  let gP : Over.mk P ⟶ Over.mk PBar := Over.homMk (simplicialJoinInl K Δ[0] ▷ Δ[1]) hP_res
  let g₁ : Over.mk (p ≫ f ≫ ιD) ⟶ Over.mk (pBar ≫ f ≫ ιD) :=
    Over.homMk (simplicialJoinInl K Δ[0]) (Category.assoc _ _ _).symm
  let i0Bar : Over.mk (pBar ≫ ιC) ⟶ Over.mk PBar := Over.homMk SSet.ι₀ hPBar_ι₀
  let i0P : Over.mk (p ≫ ιC) ⟶ Over.mk P := Over.homMk SSet.ι₀ hP_ι₀
  let i1Bar : Over.mk (pBar ≫ f ≫ ιD) ⟶ Over.mk PBar := Over.homMk SSet.ι₁ hPBar_ι₁
  let i1P : Over.mk (p ≫ f ≫ ιD) ⟶ Over.mk P := Over.homMk SSet.ι₁ hP_ι₁
  let m_i0Bar : simplicialUndercategoryFiber PBar d ⟶ simplicialUndercategoryFiber (pBar ≫ ιC) d :=
    simplicialUndercategoryFiberRestrictTo PBar SSet.ι₀ hPBar_ι₀ d
  let m_i0P : simplicialUndercategoryFiber P d ⟶ simplicialUndercategoryFiber (p ≫ ιC) d :=
    simplicialUndercategoryFiberRestrictTo P SSet.ι₀ hP_ι₀ d
  let m_g0 : simplicialUndercategoryFiber (pBar ≫ ιC) d ⟶ simplicialUndercategoryFiber (p ≫ ιC) d :=
    simplicialUndercategoryFiberRestrictTo (pBar ≫ ιC) (simplicialJoinInl K Δ[0])
      (Category.assoc _ _ _).symm d
  let m_gP : simplicialUndercategoryFiber PBar d ⟶ simplicialUndercategoryFiber P d :=
    simplicialUndercategoryFiberRestrictTo PBar (simplicialJoinInl K Δ[0] ▷ Δ[1]) hP_res d
  let m_i1Bar : simplicialUndercategoryFiber PBar d ⟶ simplicialUndercategoryFiber (pBar ≫ f ≫ ιD) d :=
    simplicialUndercategoryFiberRestrictTo PBar SSet.ι₁ hPBar_ι₁ d
  let m_i1P : simplicialUndercategoryFiber P d ⟶ simplicialUndercategoryFiber (p ≫ f ≫ ιD) d :=
    simplicialUndercategoryFiberRestrictTo P SSet.ι₁ hP_ι₁ d
  let m_g1 : simplicialUndercategoryFiber (pBar ≫ f ≫ ιD) d ⟶
      simplicialUndercategoryFiber (p ≫ f ≫ ιD) d :=
    simplicialUndercategoryFiberRestrictTo (pBar ≫ f ≫ ιD) (simplicialJoinInl K Δ[0])
      (Category.assoc _ _ _).symm d
  have hSq0 : m_i0Bar ≫ m_g0 = m_gP ≫ m_i0P := by
    have hOver : g₀ ≫ i0Bar = i0P ≫ gP := Over.OverMorphism.ext (SSet.ι₀_comp _).symm
    have h := congrArg (fun u ↦ (simplicialUndercategoryStrictFiberFunctor d).map u.op) hOver
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
    exact h
  have hSq1 : m_i1Bar ≫ m_g1 = m_gP ≫ m_i1P := by
    have hOver : g₁ ≫ i1Bar = i1P ≫ gP := Over.OverMorphism.ext (SSet.ι₁_comp _).symm
    have h := congrArg (fun u ↦ (simplicialUndercategoryStrictFiberFunctor d).map u.op) hOver
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
    exact h
  let kPBar : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber PBar d⟩
  let kP : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber P d⟩
  let kCBar : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber (pBar ≫ ιC) d⟩
  let kC : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber (p ≫ ιC) d⟩
  let kDBar : KanHomotopyCategory.{u} :=
    ⟨_, kanComplex_simplicialUndercategoryFiber (pBar ≫ f ≫ ιD) d⟩
  let kD : KanHomotopyCategory.{u} :=
    ⟨_, kanComplex_simplicialUndercategoryFiber (p ≫ f ≫ ιD) d⟩
  have hIso_i0Bar : IsIso (classOf (X := kPBar) (Y := kCBar) m_i0Bar) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kPBar) (Y := kCBar) m_i0Bar).2 hι₀_PBar
  have hIso_g0 : IsIso (classOf (X := kCBar) (Y := kC) m_g0) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kCBar) (Y := kC) m_g0).2 hVertC
  have hIso_i0P : IsIso (classOf (X := kP) (Y := kC) m_i0P) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kP) (Y := kC) m_i0P).2 hι₀_P
  have hIso_gP : IsIso (classOf (X := kPBar) (Y := kP) m_gP) := by
    have hComp : IsIso (classOf (X := kPBar) (Y := kP) m_gP ≫
        classOf (X := kP) (Y := kC) m_i0P) := by
      rw [← classOf_comp (X := kPBar) (Y := kP) (Z := kC) m_gP m_i0P, ← hSq0,
        classOf_comp (X := kPBar) (Y := kCBar) (Z := kC) m_i0Bar m_g0]
      infer_instance
    exact IsIso.of_isIso_comp_right (classOf (X := kPBar) (Y := kP) m_gP)
      (classOf (X := kP) (Y := kC) m_i0P)
  have hIso_i1Bar : IsIso (classOf (X := kPBar) (Y := kDBar) m_i1Bar) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kPBar) (Y := kDBar) m_i1Bar).2 hι₁_PBar
  have hIso_i1P : IsIso (classOf (X := kP) (Y := kD) m_i1P) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kP) (Y := kD) m_i1P).2 hι₁_P
  have hIso_g1 : IsIso (classOf (X := kDBar) (Y := kD) m_g1) := by
    have hComp : IsIso (classOf (X := kPBar) (Y := kDBar) m_i1Bar ≫
        classOf (X := kDBar) (Y := kD) m_g1) := by
      rw [← classOf_comp (X := kPBar) (Y := kDBar) (Z := kD) m_i1Bar m_g1, hSq1,
        classOf_comp (X := kPBar) (Y := kP) (Z := kD) m_gP m_i1P]
      infer_instance
    exact IsIso.of_isIso_comp_left (classOf (X := kPBar) (Y := kDBar) m_i1Bar)
      (classOf (X := kDBar) (Y := kD) m_g1)
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := kDBar) (Y := kD) m_g1).1 hIso_g1

/-- **Correspondence-level colimit preservation** (preparing HTT Proposition 5.2.3.5,
April 9, 2017, printed pp. 349–350, PDF pp. 367–368).
Let `q : M ⟶ Δ[1]` be a Cartesian fibration with fibers `C = q⁻¹{0}` and `D = q⁻¹{1}` (inclusions
`ιC : C ⟶ M`, `ιD : D ⟶ M`), and let `f : C ⟶ D` be a functor equipped with a `q`-coCartesian
natural transformation `F : C ⊗ Δ[1] ⟶ M` from `ιC` to `f ≫ ιD`.
Then `f` preserves all colimits which exist in `C`. -/
theorem IsCartesianFibration.isColimitDiagram_of_cocartesianNatTrans
    {K M : SSet.{u}} {q : M ⟶ Δ[1]} (hq : IsCartesianFibration q)
    (f : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (F : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) ⊗
        (Δ[1] : SSet.{u}) ⟶ M)
    (hF₀ : SSet.ι₀ ≫ F =
      pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hF₁ : SSet.ι₁ ≫ F =
      f ≫ pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)))
    (hCocart : ∀ c : (pullback q
        (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ F))
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)))
    (hpBar : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ f) := by
  let : InnerFibration q := hq.innerFibration
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : M.Quasicategory := SSet.quasicategory_of_innerFibration q
  let C := pullback q deltaOneZero
  let D := pullback q deltaOneOne
  let ιC : C ⟶ M := pullback.fst q deltaOneZero
  let ιD : D ⟶ M := pullback.fst q deltaOneOne
  have hιDq : ιD ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [pullback.condition, SSet.comp_const]
  have hD_qcat : D.Quasicategory := by
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    have : InnerFibration (pullback.snd q deltaOneOne) :=
      ⟨innerFibrations.pullback_snd q deltaOneOne ((innerFibration_iff q).1 hq.innerFibration)⟩
    exact SSet.quasicategory_of_innerFibration (pullback.snd q deltaOneOne)
  have hpBarM : IsColimitDiagram (pBar ≫ ιC) := hq.isColimitDiagram_comp_fiberZeroInclusion pBar hpBar
  have hpBarM_triv : trivialKanFibrations
      (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)
        (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) (𝟙 M) (by simp)) :=
    (isColimitDiagram_iff_trivialKanFibrations_restrict (pBar ≫ ιC)).1 hpBarM
  let p := simplicialJoinInl K Δ[0] ≫ pBar
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict]
  let φD := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ f)
    (pBar ≫ f) (simplicialJoinInl K Δ[0]) (𝟙 D) (by rw [Category.comp_id])
  have hφD_proj : φD ≫ simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ f) =
      simplicialUndercategoryProjection (pBar ≫ f) := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := mono_simplicialJoinInl K Δ[0]
  have hφD_left : IsLeftFibration φD :=
    isLeftFibration_simplicialUndercategoryRestrict (simplicialJoinInl K Δ[0]) (pBar ≫ f)
  have hrD_left : IsLeftFibration
      (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ f)) :=
    isLeftFibration_simplicialUndercategoryProjection _
  apply trivialKanFibrations_of_isLeftFibration_of_vertexFibers hφD_left hrD_left
  intro dD
  let d : (Δ[0] : SSet.{u}) ⟶ M := dD ≫ ιD
  have hd : d ≫ q = deltaOneOne := by rw [Category.assoc, hιDq, SSet.comp_const]
  have hVertC : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo (pBar ≫ ιC) (simplicialJoinInl K Δ[0])
        (Category.assoc _ _ _).symm d) := by
    let φM := simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)
      (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) (𝟙 M) (by simp)
    have hpb : IsPullback
        (simplicialUndercategoryFiberRestrict (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) d)
        (pullback.fst (simplicialUndercategoryProjection (pBar ≫ ιC)) d)
        (pullback.fst (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) d)
        φM := by
      have outer : IsPullback
          (simplicialUndercategoryFiberRestrict (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) d ≫
            pullback.snd (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) d)
          (pullback.fst (simplicialUndercategoryProjection (pBar ≫ ιC)) d) d
          (φM ≫ simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) := by
        have hcomp : φM ≫ simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC) =
            simplicialUndercategoryProjection (pBar ≫ ιC) := by
          rw [simplicialUndercategoryChange_projection, Category.comp_id]
        rw [hcomp, simplicialUndercategoryFiberChange_snd]
        exact (IsPullback.of_hasPullback (simplicialUndercategoryProjection (pBar ≫ ιC)) d).flip
      exact outer.of_right (simplicialUndercategoryFiberChange_fst _ _ _ _ _ _)
        (IsPullback.of_hasPullback
          (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC)) d).flip
    have htriv : trivialKanFibrations
        (simplicialUndercategoryFiberRestrict (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) d) := by
      rw [trivialKanFibrations_iff]
      intro n
      have : HasLiftingProperty (boundary n).ι φM := (trivialKanFibrations_iff _).1 hpBarM_triv n
      exact hpb.flip.hasLiftingProperty (boundary n).ι
    have hE : ∀ {r : K ⟶ M} (hr : simplicialJoinInl K Δ[0] ≫ pBar ≫ ιC = r),
        HasSimplicialHomotopyInverse
          (simplicialUndercategoryFiberRestrictTo (pBar ≫ ιC) (simplicialJoinInl K Δ[0]) hr d) := by
      intro r hr; subst hr
      exact hasSimplicialHomotopyInverse_of_trivialKanFibrations htriv
    exact hE (Category.assoc _ _ _).symm
  have hVertD : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrictTo (pBar ≫ f ≫ ιD) (simplicialJoinInl K Δ[0])
        (Category.assoc _ _ _).symm d) :=
    hasSimplicialHomotopyInverse_fiberOne_of_cocartesianNatTrans f F hF₀ hF₁ hCocart pBar d hd hVertC
  have hIsoD1 : IsIso (simplicialUndercategoryFiberPostcomp (pBar ≫ f) ιD dD) :=
    isIso_simplicialUndercategoryFiberPostcomp_fiber q 1 (pBar ≫ f) dD
  have hIsoD2 : IsIso (simplicialUndercategoryFiberPostcomp (p ≫ f) ιD dD) :=
    isIso_simplicialUndercategoryFiberPostcomp_fiber q 1 (p ≫ f) dD
  let eq1 : simplicialUndercategoryFiber ((pBar ≫ f) ≫ ιD) d ≅
      simplicialUndercategoryFiber (pBar ≫ f ≫ ιD) d :=
    eqToIso (congrArg (fun r ↦ simplicialUndercategoryFiber r d) (Category.assoc pBar f ιD))
  let eq2 : simplicialUndercategoryFiber ((p ≫ f) ≫ ιD) d ≅
      simplicialUndercategoryFiber (p ≫ f ≫ ιD) d :=
    eqToIso (congrArg (fun r ↦ simplicialUndercategoryFiber r d) (Category.assoc p f ιD))
  let e1 : pullback (φD ≫ simplicialUndercategoryProjection _) dD ≅
      simplicialUndercategoryFiber (pBar ≫ f ≫ ιD) d :=
    pullback.congrHom hφD_proj rfl ≪≫
      asIso (simplicialUndercategoryFiberPostcomp (pBar ≫ f) ιD dD) ≪≫ eq1
  let eqPf : pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ f)) dD ≅
      simplicialUndercategoryFiber (p ≫ f) dD :=
    simplicialUndercategoryFiberEqIso (Category.assoc (simplicialJoinInl K Δ[0]) pBar f).symm rfl
  let e2 : pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ f)) dD ≅
      simplicialUndercategoryFiber (p ≫ f ≫ ιD) d :=
    eqPf ≪≫ asIso (simplicialUndercategoryFiberPostcomp (p ≫ f) ιD dD) ≪≫ eq2
  let liftD : pullback (φD ≫ simplicialUndercategoryProjection _) dD ⟶
      pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ f)) dD :=
    pullback.lift
      (pullback.fst (φD ≫ simplicialUndercategoryProjection _) dD ≫ φD)
      (pullback.snd (φD ≫ simplicialUndercategoryProjection _) dD)
      (by rw [Category.assoc, pullback.condition])
  let postBar := simplicialUndercategoryFiberPostcomp (pBar ≫ f) ιD dD
  let postP := simplicialUndercategoryFiberPostcomp (p ≫ f) ιD dD
  let c0 := (pullback.congrHom hφD_proj (rfl : dD = dD)).hom
  let rD := simplicialUndercategoryFiberRestrictTo (pBar ≫ f) (simplicialJoinInl K Δ[0])
    (Category.assoc _ _ _).symm dD
  let rMid := simplicialUndercategoryFiberRestrictTo ((pBar ≫ f) ≫ ιD) (simplicialJoinInl K Δ[0])
    (by rw [← Category.assoc, ← Category.assoc]) d
  let rFinal := simplicialUndercategoryFiberRestrictTo (pBar ≫ f ≫ ιD) (simplicialJoinInl K Δ[0])
    (Category.assoc _ _ _).symm d
  have hSqFinal : liftD ≫ e2.hom = e1.hom ≫ rFinal := by
    have hAssocComp : ∀ {A₁ A₂ : SSet.{u}} {r₁ r₂ : A₁ ⟶ M} (hr : r₁ = r₂)
        {s₁ s₂ : A₂ ⟶ M} (hs : s₁ = s₂) (k : A₂ ⟶ A₁) (hk₁ : k ≫ r₁ = s₁) (hk₂ : k ≫ r₂ = s₂),
        simplicialUndercategoryFiberRestrictTo r₁ k hk₁ d ≫
            (eqToIso (congrArg (fun r ↦ simplicialUndercategoryFiber r d) hs)).hom =
          (eqToIso (congrArg (fun r ↦ simplicialUndercategoryFiber r d) hr)).hom ≫
            simplicialUndercategoryFiberRestrictTo r₂ k hk₂ d := by
      intro _ _ _ _ hr _ _ hs _ _ _; subst hr; subst hs; simp
    have hSqMid : rD ≫ postP = postBar ≫ rMid :=
      simplicialUndercategoryFiberRestrictTo_comp_postcomp (pBar ≫ f) (simplicialJoinInl K Δ[0])
        (Category.assoc _ _ _).symm ιD dD
    have hSqTop : liftD ≫ eqPf.hom = c0 ≫ rD :=
      pullback_lift_change_comp_eqIso (pBar ≫ f) (simplicialJoinInl K Δ[0])
        (Category.assoc (simplicialJoinInl K Δ[0]) pBar f).symm rfl
    have hSqBot : rMid ≫ eq2.hom = eq1.hom ≫ rFinal :=
      hAssocComp (Category.assoc pBar f ιD) (Category.assoc p f ιD)
        (simplicialJoinInl K Δ[0]) _ (Category.assoc _ _ _).symm
    have he1 : e1.hom = c0 ≫ postBar ≫ eq1.hom := rfl
    have he2 : e2.hom = eqPf.hom ≫ postP ≫ eq2.hom := rfl
    rw [he1, he2]
    calc
      liftD ≫ eqPf.hom ≫ postP ≫ eq2.hom
          = (liftD ≫ eqPf.hom) ≫ postP ≫ eq2.hom := by rw [Category.assoc liftD]
      _ = (c0 ≫ rD) ≫ postP ≫ eq2.hom := by rw [hSqTop]
      _ = c0 ≫ (rD ≫ postP) ≫ eq2.hom := by rw [Category.assoc c0, Category.assoc rD]
      _ = c0 ≫ (postBar ≫ rMid) ≫ eq2.hom := by rw [hSqMid]
      _ = c0 ≫ postBar ≫ (rMid ≫ eq2.hom) := by rw [Category.assoc postBar]
      _ = c0 ≫ postBar ≫ (eq1.hom ≫ rFinal) := by rw [hSqBot]
      _ = (c0 ≫ postBar ≫ eq1.hom) ≫ rFinal := by rw [Category.assoc c0, Category.assoc postBar]
  have : (simplicialUndercategoryFiber (pBar ≫ f ≫ ιD) d).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  have : (simplicialUndercategoryFiber (p ≫ f ≫ ιD) d).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  have : (pullback (φD ≫ simplicialUndercategoryProjection _) dD).KanComplex :=
    isFibrant_of_fibration e1.hom
  have : (pullback (simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ pBar ≫ f))
      dD).KanComplex := isFibrant_of_fibration e2.hom
  exact hasSimplicialHomotopyInverse_of_iso_square rFinal liftD e1.inv e2.inv
    (by
      rw [Iso.comp_inv_eq, Category.assoc e1.inv, Iso.eq_inv_comp]
      exact hSqFinal.symm) hVertD

end Lemma5234

end

end HigherToposTheory
