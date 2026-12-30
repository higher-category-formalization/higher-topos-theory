module

public import HigherToposTheory.Chapter6.InfinityToposTruncations
public import HigherToposTheory.Chapter6.KanArrowPushout

import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.KanJoyalModelComparison
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.OrdinalDiagramWeakEquivalences
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.KanTruncationCharacterization
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.SpacesCotensorPoints
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.SpacesDescent
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.LocalBoundaryFillers
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.FixedSourceArrows
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.StandardSimplexCylinderCollapse
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import all HigherToposTheory.Chapter6.MoorePostnikovTruncation
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Delooping of `k`-connective `k`-truncated Kan complexes

For a `k`-connective `k`-truncated Kan complex `F` (`k ≥ 2`), the canonical map from `F` to the
loop space of the `(k + 1)`-truncation of its unreduced suspension `Σ F = Δ[0] ⨿_F Δ[0]` is a
homotopy equivalence in `spaces.{u}`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible rightMappingSpace
  simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor simplicialJoinStdIso
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local instance kanSuspensionModelCategory : ModelCategory SSet.{u} := kanQuillenModelCategory

/-! ### Section 1: Boundary lifting, skeletal lifting above `N`, and Moore–Postnikov equivalences -/

section LiftingAndMoorePostnikov

/-- A constant simplicial set on a type is a `0`-truncated Kan complex. -/
private theorem isHomotopyTruncated_zero_discreteKan (A : Type u) :
    IsHomotopyTruncated (0 : ℤ) (discreteKan A).obj := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm g
  have hm2 : 2 ≤ m := by omega
  let v₀ : (∂Δ[m] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      rw [SSet.boundary_obj_eq_univ 0 m (by omega)]
      trivial⟩
  let a : A := g.app (op ⦋0⦌) v₀
  refine ⟨SSet.const a, ?_⟩
  ext ⟨⟨d⟩⟩ x
  change a = g.app (op ⦋d⦌) x
  let vx : (∂Δ[m] : SSet.{u}) _⦋0⦌ :=
    (∂Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op x
  have hxEq : g.app (op ⦋d⦌) x = g.app (op ⦋0⦌) vx :=
    (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op) x).symm
  rw [hxEq]
  let k : Fin (m + 1) := stdSimplex.obj₀Equiv vx.val
  let eRaw : (Δ[m] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun t : Fin 2 ↦ if t = 0 then 0 else k, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩)
  let e : (∂Δ[m] : SSet.{u}) _⦋1⦌ :=
    ⟨eRaw, by
      rw [SSet.boundary_obj_eq_univ 1 m (by omega)]
      trivial⟩
  have he0 : (∂Δ[m] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e = v₀ := by
    apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
  have he1 : (∂Δ[m] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e = vx := by
    apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
  have h0 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
  have h1 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
  simp only [types_comp_apply, he0, he1] at h0 h1
  exact h0.trans h1.symm

/-- **Converse boundary lifting for connective Kan complexes.** If `F` is a `k`-connective Kan
complex in `spaces.{u}`, then `F ⟶ Δ[0]` has the right lifting property against `(∂Δ[j]).ι` for
all `j ≤ k`. -/
theorem hasLiftingProperty_boundary_of_isNConnective_spaces
    {F : SSet.{u}} [F.KanComplex] {k : ℕ}
    (hConn : let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ))
        (spacesEdge (stdSimplex.isTerminalObj₀.from F)))
    {j : ℕ} (hj : j ≤ k) :
    HasLiftingProperty (SSet.boundary.{u} j).ι (stdSimplex.isTerminalObj₀.from F) := by
  let hS : ConnectivityAmbient spaces.{u} := isInfinityTopos_spaces.{u}.connectivityAmbient
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have ht : LeanFormalizations.Quasicategories.IsFinal spaces.{u}
      (spaces.ofKan (KanCat.of (Δ[0] : SSet.{u}))) := by
    rw [← isTruncatedObject_neg_two_iff_isFinal, isTruncatedObject_spaces_iff,
      isHomotopyTruncated_iff_exists_simplex_extension]
    intro m _ _
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  cases j with
  | zero =>
    have hSurj : Function.Surjective (SSet.mapπ₀ (stdSimplex.isTerminalObj₀.from F)) :=
      (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ _).1
        ((isNConnective_coe_iff _ _).1 hConn).1
    obtain ⟨c, -⟩ := hSurj (SSet.π₀.mk (stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨x₀, _⟩ := SSet.π₀.mk_surjective c
    refine CommSq.HasLift.mk' ⟨SSet.const x₀, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hInit : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot
    exact hInit.hom_ext _ _
  | succ m =>
    have hTriv : HasTrivialHomotopyGroup (spaces.ofKan (KanCat.of F)) m := by
      refine hConn.hasTrivialHomotopyGroup_source ht ?_
      exact_mod_cast (show m < k by omega)
    obtain ⟨q, hq, hlim, -⟩ := id hTriv
    let x := spaces.ofKan (KanCat.of F)
    let aObj := SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)
    have ha : simplicialLeftConePoint.app _ ≫ q = SSet.const aObj := by
      apply SSet.yonedaEquiv.injective
      exact (SSet.yonedaEquiv_const aObj).symm
    let ev : SSet.Edge aObj x := sphereEvaluation q hq
    have hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge m ≫ q :=
      yonedaEquiv_symm_sphereEvaluation_edge q hq
    let jIso := boundaryULiftIso.{u} (m + 1)
    let cl := conePointClass jIso q ha hq
    let P (c : SSet.π₀ (spaces.vertexEquiv aObj).obj) : ULift.{u} Prop :=
      ⟨∃ y : (spaces.vertexEquiv x).obj _⦋0⦌, cl c = simplicialMapClass (SSet.const y)⟩
    let T := discreteKan (ULift.{u} Prop)
    have hT0 : IsTruncatedObject (0 : ℤ) (spaces.ofKan T) :=
      (isTruncatedObject_spaces_iff 0 T.obj).2 (isHomotopyTruncated_zero_discreteKan _)
    obtain ⟨φHom, hφHom⟩ :=
      (bijective_spacesπ₀_map (x := aObj) (y := spaces.ofKan T) (A := ULift.{u} Prop) rfl).2
        (TypeCat.ofHom fun c ↦ SSet.π₀.mk (X := T.obj) (P c))
    obtain ⟨χHom, hχHom⟩ := hTriv.exists_sphereEvaluation_comp_eq
      hS.isCartesianFibration ht hq hlim hev hT0 φHom
    let g : (∂Δ[m + 1] : SSet.{u}) ⟶ (spaces.vertexEquiv x).obj := a
    let y : (spaces.vertexEquiv x).obj _⦋0⦌ := g.app (op ⦋0⦌) (boundaryLastVertex m)
    obtain ⟨c, hc⟩ := (conePointClass_bijective jIso q ha hq hlim).2 (simplicialMapClass g)
    obtain ⟨c', hc'⟩ := (conePointClass_bijective jIso q ha hq hlim).2
      (simplicialMapClass (SSet.const y))
    have hevLeg : SSet.yonedaEquiv.symm ev.edge =
        simplicialLeftConeLeg (jIso.hom.app (op ⦋0⦌) (ULift.up (boundaryLastVertex m))) ≫ q := by
      rw [boundaryULiftIso_hom_boundaryLastVertex, simplicialLeftConeLeg_boundaryLastVertex]
      exact hev
    have hEval : SSet.mapπ₀ (spacesHom ev).hom c = SSet.mapπ₀ (spacesHom ev).hom c' := by
      rw [← mapπ₀_eval_conePointClass jIso q ha hq (boundaryLastVertex m) ev hevLeg c,
        ← mapπ₀_eval_conePointClass jIso q ha hq (boundaryLastVertex m) ev hevLeg c',
        hc, hc', mapπ₀_eval_simplicialMapClass, mapπ₀_eval_simplicialMapClass]
      exact congrArg SSet.π₀.mk (by
        change g.app (op ⦋0⦌) (boundaryLastVertex m) =
          (spaces.vertexEquiv x).obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y
        rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply])
    have hπ₀Eq : (spacesπ₀.map φHom) c = (spacesπ₀.map φHom) c' := by
      rw [← hχHom, Functor.map_comp]
      change (spacesπ₀.map χHom) ((spacesπ₀.map (homMk ev)) c) =
        (spacesπ₀.map χHom) ((spacesπ₀.map (homMk ev)) c')
      rw [spacesπ₀_map_homMk, spacesπ₀_map_homMk, hEval]
    have hP : P c = P c' := by
      have h1 : (spacesπ₀.map φHom) c = SSet.π₀.mk (X := T.obj) (P c) := congrFun hφHom c
      have h2 : (spacesπ₀.map φHom) c' = SSet.π₀.mk (X := T.obj) (P c') := congrFun hφHom c'
      have h3 : SSet.π₀.mk (X := (discreteKan (ULift.{u, 0} Prop)).obj) (P c) =
          SSet.π₀.mk (X := (discreteKan (ULift.{u, 0} Prop)).obj) (P c') :=
        h1.symm.trans (hπ₀Eq.trans h2)
      exact congrArg (π₀DiscreteKanEquiv (ULift.{u, 0} Prop)) h3
    have hPc : (P c).down := (congrArg ULift.down hP).mpr ⟨y, hc'⟩
    obtain ⟨z, hz⟩ := hPc
    let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
    obtain ⟨w, hw⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const g).2
      ⟨z, hc.symm.trans hz⟩
    exact CommSq.HasLift.mk' ⟨w, hw, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Inductive lifting along a `ℕ`-indexed chain of simplicial sets. -/
private def liftNatChainAbove {F : ℕ ⥤ SSet.{u}} {B X Y : SSet.{u}}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y) {p : X ⟶ Y}
    (l₀ : F.obj 0 ⟶ X) (hl₀ : l₀ ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p) :
    ∀ n : ℕ, { l : F.obj n ⟶ X // l ≫ p = incl.app n ≫ g } :=
  fun n ↦ Nat.rec ⟨l₀, hl₀⟩
    (fun k prev ↦
      let sq : CommSq prev.1 (F.map (homOfLE (Nat.le_succ k))) p (incl.app (k + 1) ≫ g) :=
        ⟨by rw [prev.2, ← Category.assoc, incl.naturality]; simp⟩
      let fill := ((hstep k).sq_hasLift sq).exists_lift.some
      ⟨fill.l, fill.fac_right⟩) n

private theorem liftNatChainAbove_succ {F : ℕ ⥤ SSet.{u}} {B X Y : SSet.{u}}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y) {p : X ⟶ Y}
    (l₀ : F.obj 0 ⟶ X) (hl₀ : l₀ ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p) (n : ℕ) :
    F.map (homOfLE (Nat.le_succ n)) ≫ (liftNatChainAbove incl g l₀ hl₀ hstep (n + 1)).1 =
      (liftNatChainAbove incl g l₀ hl₀ hstep n).1 := by
  let prev := liftNatChainAbove incl g l₀ hl₀ hstep n
  let sq : CommSq prev.1 (F.map (homOfLE (Nat.le_succ n))) p (incl.app (n + 1) ≫ g) :=
    ⟨by rw [prev.2, ← Category.assoc, incl.naturality]; simp⟩
  exact ((hstep n).sq_hasLift sq).exists_lift.some.fac_left

private theorem liftNatChainAbove_map {F : ℕ ⥤ SSet.{u}} {B X Y : SSet.{u}}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y) {p : X ⟶ Y}
    (l₀ : F.obj 0 ⟶ X) (hl₀ : l₀ ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    {a b : ℕ} (h : a ⟶ b) :
    F.map h ≫ (liftNatChainAbove incl g l₀ hl₀ hstep b).1 =
      (liftNatChainAbove incl g l₀ hl₀ hstep a).1 := by
  have hab : a ≤ b := leOfHom h
  obtain rfl : h = homOfLE hab := Subsingleton.elim _ _
  induction hab with
  | refl =>
    rw [show homOfLE (le_refl a) = 𝟙 a from Subsingleton.elim _ _, F.map_id, Category.id_comp]
  | @step k hle ih =>
    rw [← homOfLE_comp hle (Nat.le_succ k), F.map_comp, Category.assoc,
      liftNatChainAbove_succ, ih]

/-- **Skeletal lifting above degree `N`.** If a monomorphism `i : A ⟶ B` is surjective in all
degrees `< N` and `p : X ⟶ Y` has the right lifting property against `(∂Δ[d]).ι` for all
`d ≥ N`, then `p` has the right lifting property against `i`. -/
theorem hasLiftingProperty_of_mono_of_surjective_lt {A B X Y : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : X ⟶ Y) (N : ℕ)
    (hSurj : ∀ d : ℕ, d < N → Function.Surjective (i.app (op ⦋d⦌)))
    (hp : ∀ d : ℕ, N ≤ d → HasLiftingProperty (SSet.boundary.{u} d).ι p) :
    HasLiftingProperty i p := by
  let R := SSet.relativeCellComplexOfMono i
  have hstep (n : ℕ) : HasLiftingProperty (R.F.map (homOfLE (Nat.le_succ n))) p := by
    have hpo := SSet.relativeCellComplexOfMono.isPushout i n
    have hl : HasLiftingProperty (SSet.relativeCellComplexOfMono.l i n) p := by
      refine ⟨fun {f g} sq ↦ ?_⟩
      by_cases hNn : N ≤ n
      · have hbn : HasLiftingProperty (SSet.boundary.{u} n).ι p := hp n hNn
        have hlift (c : SSet.relativeCellComplexOfMono.Cell i n) :
            CommSq.HasLift ⟨show (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                (SSet.boundary.{u} n : SSet.{u})) c ≫ f) ≫ p =
              (SSet.boundary n).ι ≫
                (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                  (Δ[n] : SSet.{u})) c ≫ g) by
              rw [Category.assoc, sq.w, ← Category.assoc]
              exact congrArg (· ≫ g) (Sigma.ι_map _ c) |>.trans (Category.assoc _ _ _)⟩ :=
          hbn.sq_hasLift _
        refine CommSq.HasLift.mk'
          ⟨Sigma.desc (fun c ↦ (hlift c).exists_lift.some.l), ?_, ?_⟩
        · apply Sigma.hom_ext; intro c
          change Sigma.ι _ c ≫ Limits.Sigma.map _ ≫ _ = _
          rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          exact (hlift c).exists_lift.some.fac_left
        · apply Sigma.hom_ext; intro c
          rw [Sigma.ι_comp_desc_assoc]
          exact (hlift c).exists_lift.some.fac_right
      · have hnlt : n < N := by omega
        have hEmpty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i n) := by
          refine ⟨fun c ↦ ?_⟩
          obtain ⟨a, ha⟩ := hSurj n hnlt c.simplex
          exact c.notMem ⟨a, ha⟩
        have hInit : IsInitial (∐ fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
            (Δ[n] : SSet.{u})) :=
          IsInitial.ofUniqueHom (fun Z ↦ Sigma.desc fun c ↦ hEmpty.elim c)
            (fun Z k ↦ Sigma.hom_ext _ _ fun c ↦ hEmpty.elim c)
        refine CommSq.HasLift.mk' ⟨hInit.to X, ?_, hInit.hom_ext _ _⟩
        apply Sigma.hom_ext; intro c; exact hEmpty.elim c
    change HasLiftingProperty (SSet.relativeCellComplexOfMono.r i n) p
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hsq1 : CommSq (SSet.relativeCellComplexOfMono.t i n ≫ f)
        (SSet.relativeCellComplexOfMono.l i n) p
        (SSet.relativeCellComplexOfMono.b i n ≫ g) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hpo.w, Category.assoc]⟩
    obtain ⟨fill⟩ := (hl.sq_hasLift hsq1).exists_lift
    let L := hpo.desc f fill.l fill.fac_left.symm
    refine CommSq.HasLift.mk' ⟨L, hpo.inl_desc _ _ _, hpo.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hpo.inl_desc, sq.w]
    · rw [← Category.assoc, hpo.inr_desc, fill.fac_right]
  refine ⟨fun {f g} sq ↦ ?_⟩
  let e0 : A ≅ R.F.obj 0 := R.isoBot.symm
  have he0 : e0.hom ≫ R.incl.app 0 = i := R.fac
  have hl0 : (e0.inv ≫ f) ≫ p = R.incl.app 0 ≫ g := by
    rw [Category.assoc, sq.w]
    have h1 : e0.inv ≫ i = R.incl.app 0 := (Iso.inv_comp_eq e0).2 he0.symm
    rw [← Category.assoc, h1]
  let cX : Cocone R.F :=
    { pt := X
      ι :=
        { app := fun n ↦ (liftNatChainAbove R.incl g (e0.inv ≫ f) hl0 hstep n).1
          naturality := fun a b h ↦ by
            rw [Functor.const_obj_map]
            exact (liftNatChainAbove_map R.incl g (e0.inv ≫ f) hl0 hstep h).trans
              (Category.comp_id _).symm } }
  let L : B ⟶ X := R.isColimit.desc cX
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · calc i ≫ L = (e0.hom ≫ R.incl.app 0) ≫ L := congrArg (· ≫ L) he0.symm
      _ = e0.hom ≫ (R.incl.app 0 ≫ L) := Category.assoc _ _ _
      _ = e0.hom ≫ cX.ι.app 0 := congrArg (e0.hom ≫ ·) (R.isColimit.fac cX 0)
      _ = e0.hom ≫ e0.inv ≫ f := rfl
      _ = f := by rw [Iso.hom_inv_id_assoc]
  · refine R.isColimit.hom_ext fun n ↦ ?_
    change R.incl.app n ≫ L ≫ p = R.incl.app n ≫ g
    rw [← Category.assoc, R.isColimit.fac cX n]
    exact (liftNatChainAbove R.incl g (e0.inv ≫ f) hl0 hstep n).2

/-- If `K` is an `n`-truncated Kan complex, then `moorePostnikovProj n K` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_moorePostnikovProj_of_isHomotopyTruncated (n : ℕ)
    (K : SSet.{u}) [K.KanComplex] (hK : IsHomotopyTruncated (n : ℤ) K) :
    trivialKanFibrations (moorePostnikovProj n K) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  let : Mono i := hi
  refine hasLiftingProperty_of_mono_of_surjective_lt i (moorePostnikovProj n K) 0
    (fun d hd ↦ (Nat.not_lt_zero d hd).elim) fun d _ ↦ ?_
  by_cases hd : d ≤ n + 1
  · exact hasLiftingProperty_boundary_moorePostnikovProj n K hd
  · refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨w, hw⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (k := (n : ℤ))
      (K := K)).1 hK d (by omega) a
    refine CommSq.HasLift.mk' ⟨w, hw, ?_⟩
    apply moorePostnikovObj_hom_ext
    intro j hj α
    have hCard : (Finset.univ.image (fun t : Fin (j + 1) ↦ α.toOrderHom t)).card <
        (Finset.univ : Finset (Fin (d + 1))).card := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      simp; omega
    obtain ⟨r, _, hrNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
    have hrNot' : ∀ t : Fin (j + 1), α.toOrderHom t ≠ r := fun t h ↦
      hrNot (Finset.mem_image.2 ⟨t, Finset.mem_univ t, h⟩)
    cases d with
    | zero => omega
    | succ d' =>
      let α' : ⦋j⦌ ⟶ ⦋d'⦌ := SimplexCategory.Hom.mk
        ⟨fun t ↦ finPredAbove r (α.toOrderHom t), fun t₁ t₂ ht ↦
          finPredAbove_monotone r (α.toOrderHom.monotone ht)⟩
      have hα : α' ≫ SimplexCategory.δ r = α := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
        exact succAbove_finPredAbove (hrNot' t)
      calc stdSimplex.map α ≫ w ≫ moorePostnikovProj n K
          = stdSimplex.map α' ≫ (SSet.boundary.ι r ≫ (SSet.boundary (d' + 1)).ι) ≫
              w ≫ moorePostnikovProj n K := by
            rw [SSet.boundary.ι_ι, ← hα, stdSimplex.map_comp, Category.assoc]; rfl
        _ = stdSimplex.map α' ≫ SSet.boundary.ι r ≫ a ≫ moorePostnikovProj n K := by
            rw [Category.assoc, ← Category.assoc (SSet.boundary _).ι, hw]
        _ = stdSimplex.map α' ≫ (SSet.boundary.ι r ≫ (SSet.boundary (d' + 1)).ι) ≫ b := by
            rw [sq.w, Category.assoc]
        _ = stdSimplex.map α ≫ b := by
            rw [SSet.boundary.ι_ι, ← hα, stdSimplex.map_comp, Category.assoc]; rfl

/-- If `q : W ⟶ B` is a Kan fibration between Kan complexes with the right lifting property
against `(∂Δ[d]).ι` for all `d ≤ n + 1`, then `moorePostnikovMap n q` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_moorePostnikovMap (n : ℕ) {W B : SSet.{u}}
    [W.KanComplex] [B.KanComplex] (q : W ⟶ B) [Fibration q]
    (hq : ∀ d : ℕ, d ≤ n + 1 → HasLiftingProperty (SSet.boundary.{u} d).ι q) :
    trivialKanFibrations (moorePostnikovMap n q) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A C i hi
  let : Mono i := hi
  refine hasLiftingProperty_of_mono_of_surjective_lt i (moorePostnikovMap n q) 0
    (fun d hd ↦ (Nat.not_lt_zero d hd).elim) fun d _ ↦ ?_
  refine ⟨fun {a b} sq ↦ ?_⟩
  by_cases hd : d ≤ n + 1
  · -- Lift `b : Δ[d] ⟶ moorePostnikovObj n B` to `b' : Δ[d] ⟶ B`.
    obtain ⟨bRaw, hbRaw⟩ := moorePostnikovProj_surjective n B (op ⦋d⦌) (SSet.yonedaEquiv b)
    let b' : Δ[d] ⟶ B := SSet.yonedaEquiv.symm bRaw
    have hb' : b' ≫ moorePostnikovProj n B = b := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hbRaw)
    -- Lift `a : ∂Δ[d] ⟶ moorePostnikovObj n W` to `a' : ∂Δ[d] ⟶ W` (unique since `∂Δ[d]` has
    -- dimension `≤ n`).
    let : (∂Δ[d] : SSet.{u}).HasDimensionLE n := by
      cases d with
      | zero =>
        refine ⟨fun m _ ↦ ?_⟩
        ext x
        have hbot : x.1 ∈ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
          SSet.boundary_zero.{u} ▸ x.2
        exact False.elim hbot
      | succ d' =>
        have hle : d' ≤ n := by omega
        exact (∂Δ[d' + 1] : SSet.{u}).hasDimensionLT_of_le (d' + 1) (n + 1) (by omega)
    have hLiftProj : HasLiftingProperty (SSet.boundary.{u} d).ι (moorePostnikovProj n W) :=
      hasLiftingProperty_boundary_moorePostnikovProj n W hd
    -- Lift `a : ∂Δ[d] ⟶ moorePostnikovObj n W` along `moorePostnikovProj n W` via the initial map
    -- `⊥ ⟶ ∂Δ[d]` using `hasLiftingProperty_of_mono_of_hasDimensionLE`.
    have hProjAll : HasLiftingProperty (initial.to (∂Δ[d] : SSet.{u})) (moorePostnikovProj n W) :=
      hasLiftingProperty_of_mono_of_hasDimensionLE (moorePostnikovProj n W) n
        (fun k hk ↦ hasLiftingProperty_boundary_moorePostnikovProj n W (by omega))
        (initial.to (∂Δ[d] : SSet.{u}))
    have hsqA : CommSq (initial.to W) (initial.to (∂Δ[d] : SSet.{u})) (moorePostnikovProj n W) a :=
      ⟨initialIsInitial.hom_ext _ _⟩
    obtain ⟨fillA⟩ := (hProjAll.sq_hasLift hsqA).exists_lift
    let a' : (∂Δ[d] : SSet.{u}) ⟶ W := fillA.l
    have ha' : a' ≫ moorePostnikovProj n W = a := fillA.fac_right
    have hsq' : CommSq a' (SSet.boundary.{u} d).ι q b' := by
      refine ⟨?_⟩
      cases d with
      | zero =>
        have hInit : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
          SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot
        exact hInit.hom_ext _ _
      | succ d' =>
        refine SSet.boundary.hom_ext fun r ↦ ?_
        apply SSet.yonedaEquiv.injective
        apply (moorePostnikovProj_bijective_of_le n B (r := op ⦋d'⦌) (by change d' ≤ n; omega)).1
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
          Category.assoc (SSet.boundary.ι r), Category.assoc (SSet.boundary (d' + 1)).ι b', hb',
          moorePostnikovProj_naturality, ← Category.assoc a', ha']
        have hsqW := congrArg (fun u ↦ SSet.yonedaEquiv (SSet.boundary.ι r ≫ u)) sq.w
        simpa only [Category.assoc, SSet.boundary.ι_ι] using hsqW
    obtain ⟨fillQ⟩ := ((hq d hd).sq_hasLift hsq').exists_lift
    refine CommSq.HasLift.mk' ⟨fillQ.l ≫ moorePostnikovProj n W, ?_, ?_⟩
    · rw [← Category.assoc, fillQ.fac_left, ha']
    · rw [Category.assoc, ← moorePostnikovProj_naturality, ← Category.assoc, fillQ.fac_right, hb']
  · -- For `d ≥ n + 2`, `moorePostnikovObj n W` fills `∂Δ[d]` and `moorePostnikovObj n B` is
    -- `(n + 1)`-coskeletal.
    obtain ⟨w, hw⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (k := (n : ℤ))
      (K := moorePostnikovObj n W)).1 (isHomotopyTruncated_moorePostnikovObj n W) d (by omega) a
    refine CommSq.HasLift.mk' ⟨w, hw, ?_⟩
    apply moorePostnikovObj_hom_ext
    intro j hj α
    have hCard : (Finset.univ.image (fun t : Fin (j + 1) ↦ α.toOrderHom t)).card <
        (Finset.univ : Finset (Fin (d + 1))).card := by
      refine lt_of_le_of_lt Finset.card_image_le ?_; simp; omega
    obtain ⟨r, _, hrNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
    have hrNot' : ∀ t : Fin (j + 1), α.toOrderHom t ≠ r := fun t h ↦
      hrNot (Finset.mem_image.2 ⟨t, Finset.mem_univ t, h⟩)
    cases d with
    | zero => omega
    | succ d' =>
      let α' : ⦋j⦌ ⟶ ⦋d'⦌ := SimplexCategory.Hom.mk
        ⟨fun t ↦ finPredAbove r (α.toOrderHom t), fun t₁ t₂ ht ↦
          finPredAbove_monotone r (α.toOrderHom.monotone ht)⟩
      have hα : α' ≫ SimplexCategory.δ r = α := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
        exact succAbove_finPredAbove (hrNot' t)
      calc stdSimplex.map α ≫ w ≫ moorePostnikovMap n q
          = stdSimplex.map α' ≫ (SSet.boundary.ι r ≫ (SSet.boundary (d' + 1)).ι) ≫
              w ≫ moorePostnikovMap n q := by
            rw [SSet.boundary.ι_ι, ← hα, stdSimplex.map_comp, Category.assoc]; rfl
        _ = stdSimplex.map α' ≫ SSet.boundary.ι r ≫ a ≫ moorePostnikovMap n q := by
            rw [Category.assoc, ← Category.assoc (SSet.boundary _).ι, hw]
        _ = stdSimplex.map α' ≫ (SSet.boundary.ι r ≫ (SSet.boundary (d' + 1)).ι) ≫ b := by
            rw [sq.w, Category.assoc]
        _ = stdSimplex.map α ≫ b := by
            rw [SSet.boundary.ι_ι, ← hα, stdSimplex.map_comp, Category.assoc]; rfl

end LiftingAndMoorePostnikov

/-! ### Section 2: Eilenberg subcomplex and based loop space -/

section EilenbergSubcomplex

/-- The degenerate `r`-simplex of `F` at a vertex `x₀`. -/
@[expose] def constSimplex {F : SSet.{u}} (x₀ : F _⦋0⦌) (r : SimplexCategory) : F.obj (op r) :=
  F.map (SimplexCategory.const r ⦋0⦌ 0).op x₀

theorem map_constSimplex {F : SSet.{u}} (x₀ : F _⦋0⦌) {r s : SimplexCategory}
    (α : s ⟶ r) : F.map α.op (constSimplex x₀ r) = constSimplex x₀ s := by
  dsimp only [constSimplex]
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
  have h : α ≫ SimplexCategory.const r ⦋0⦌ 0 = SimplexCategory.const s ⦋0⦌ 0 := by
    ext t; exact congrArg Fin.val (Fin.eq_zero _)
  rw [h]

/-- The `k`-th Eilenberg subcomplex of `F` at `x₀`: simplices whose `(k - 1)`-skeleton is constant
at `x₀`. -/
@[expose] def eilenbergSubcomplex (k : ℕ) (F : SSet.{u}) (x₀ : F _⦋0⦌) : F.Subcomplex where
  obj r := Set.ofPred fun σ : F.obj r ↦
    ∀ (d : SimplexCategory), d.len < k → ∀ (α : d ⟶ r.unop),
      F.map α.op σ = constSimplex x₀ d
  map {r s} β σ hσ := by
    intro d hd α
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← Quiver.Hom.op_unop β, ← op_comp]
    exact hσ d hd (α ≫ β.unop)

/-- The constant simplex at `x₀` belongs to `eilenbergSubcomplex k F x₀`. -/
theorem const_mem_eilenbergSubcomplex (k : ℕ) (F : SSet.{u}) (x₀ : F _⦋0⦌)
    (r : SimplexCategory) :
    constSimplex x₀ r ∈ (eilenbergSubcomplex k F x₀).obj (op r) :=
  fun _ _ α ↦ map_constSimplex x₀ α

/-- In degrees `< k`, `eilenbergSubcomplex k F x₀` has a unique simplex. -/
theorem subsingleton_eilenbergSubcomplex_obj (k : ℕ) (F : SSet.{u}) (x₀ : F _⦋0⦌)
    {d : ℕ} (hd : d < k) :
    Subsingleton ((eilenbergSubcomplex k F x₀ : SSet.{u}) _⦋d⦌) := by
  refine ⟨fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ Subtype.ext ?_⟩
  have h1 := hσ ⦋d⦌ hd (𝟙 ⦋d⦌)
  have h2 := hτ ⦋d⦌ hd (𝟙 ⦋d⦌)
  simp only [op_id, F.map_id, ConcreteCategory.id_apply] at h1 h2
  exact h1.trans h2.symm

/-- The basepoint vertex of `eilenbergSubcomplex k F x₀`. -/
def eilenbergBasepoint (k : ℕ) (F : SSet.{u}) (x₀ : F _⦋0⦌) :
    (eilenbergSubcomplex k F x₀ : SSet.{u}) _⦋0⦌ :=
  ⟨x₀, by
    have h := const_mem_eilenbergSubcomplex k F x₀ ⦋0⦌
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext t; fin_cases t; rfl
    simpa only [constSimplex, hid, op_id, F.map_id, ConcreteCategory.id_apply] using h⟩

/-- The Eilenberg subcomplex of a Kan complex is a Kan complex. -/
instance kanComplex_eilenbergSubcomplex (k : ℕ) (F : SSet.{u}) [F.KanComplex] (x₀ : F _⦋0⦌) :
    (eilenbergSubcomplex k F x₀ : SSet.{u}).KanComplex := by
  rw [SSet.KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B u hu
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hu
  obtain ⟨m, ⟨i⟩⟩ := hu
  refine ⟨fun {h b} sq ↦ ?_⟩
  by_cases hm : m < k
  · let c : (Δ[m + 1] : SSet.{u}) ⟶ (eilenbergSubcomplex k F x₀ : SSet.{u}) :=
      SSet.const (eilenbergBasepoint k F x₀)
    refine CommSq.HasLift.mk' ⟨c, ?_, terminal.hom_ext _ _⟩
    refine SSet.horn.hom_ext' fun j hj ↦ ?_
    apply SSet.yonedaEquiv.injective
    exact (subsingleton_eilenbergSubcomplex_obj k F x₀ hm).elim _ _
  · obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling (h ≫ (eilenbergSubcomplex k F x₀).ι)
    have hwMem : SSet.yonedaEquiv w ∈ (eilenbergSubcomplex k F x₀).obj (op ⦋m + 1⦌) := by
      intro d hd α
      let img : Finset (Fin (m + 2)) := Finset.univ.image (fun t : Fin (d.len + 1) ↦ α.toOrderHom t)
      have hcard : img.card ≤ d.len + 1 := Finset.card_image_le.trans (by simp)
      have hlt : (img ∪ {i}).card < (Finset.univ : Finset (Fin (m + 2))).card := by
        have h1 : (img ∪ {i}).card ≤ img.card + 1 := (Finset.card_union_le _ _).trans (by simp)
        have h2 : (Finset.univ : Finset (Fin (m + 2))).card = m + 2 := by simp
        omega
      obtain ⟨r, _, hrNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hri : r ≠ i := fun hEq ↦ hrNot (Finset.mem_union_right _ (Finset.mem_singleton.2 hEq))
      have hrImg : ∀ t : Fin (d.len + 1), α.toOrderHom t ≠ r := fun t ht ↦
        hrNot (Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, Finset.mem_univ t, ht⟩))
      let α' : d ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
        ⟨fun t ↦ finPredAbove r (α.toOrderHom t), fun t₁ t₂ ht ↦
          finPredAbove_monotone r (α.toOrderHom.monotone ht)⟩
      have hα : α' ≫ SimplexCategory.δ r = α := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
        exact succAbove_finPredAbove (hrImg t)
      have hFace : stdSimplex.δ r ≫ w = horn.ι i r hri ≫ h ≫ (eilenbergSubcomplex k F x₀).ι := by
        rw [← horn.ι_ι i r hri, Category.assoc, ← hw]
      have hFaceVal : F.map (SimplexCategory.δ r).op (SSet.yonedaEquiv w) =
          (SSet.yonedaEquiv (horn.ι i r hri ≫ h)).val := by
        have h1 := congrArg SSet.yonedaEquiv hFace
        rw [stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h1
        exact h1
      rw [← hα, op_comp, F.map_comp, ConcreteCategory.comp_apply, hFaceVal]
      exact (SSet.yonedaEquiv (horn.ι i r hri ≫ h)).property d hd α'
    let wSub : (Δ[m + 1] : SSet.{u}) ⟶ (eilenbergSubcomplex k F x₀ : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv w, hwMem⟩
    have hwSub : wSub ≫ (eilenbergSubcomplex k F x₀).ι = w :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
    refine CommSq.HasLift.mk' ⟨wSub, (cancel_mono (eilenbergSubcomplex k F x₀).ι).1 ?_,
      terminal.hom_ext _ _⟩
    rw [Category.assoc, hwSub, ← hw]

/-- `A ⊗ Δ[1]` has dimension `≤ k` whenever `A` has dimension `< k` (`k ≥ 1`). -/
private theorem hasDimensionLE_tensor_interval {A : SSet.{u}} {k : ℕ} (hk : 1 ≤ k)
    [A.HasDimensionLT k] : (A ⊗ (Δ[1] : SSet.{u})).HasDimensionLE k := by
  refine ⟨fun n hn ↦ ?_⟩
  ext ⟨a, β⟩
  simp only [Set.top_eq_univ]
  obtain ⟨d, f, _, y, hy⟩ := A.exists_nonDegenerate a
  have hd : d < k := A.dim_lt_of_nonDegenerate y k
  have hkn : k + 1 ≤ n := hn
  let g : ⦋n⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv β
  have hStep : ∃ i : Fin n,
      f.toOrderHom i.castSucc = f.toOrderHom i.succ ∧
      g.toOrderHom i.castSucc = g.toOrderHom i.succ := by
    by_contra hAll
    push Not at hAll
    have hStrict : ∀ t : ℕ, (ht : t < n + 1) →
        t ≤ (f.toOrderHom ⟨t, ht⟩).val + (g.toOrderHom ⟨t, ht⟩).val := by
      intro t
      induction t with
      | zero => intro _; omega
      | succ t ih =>
        intro ht
        have ht' : t < n := by omega
        have hPrev := ih (by omega)
        let i0 : Fin n := ⟨t, ht'⟩
        have hCast : i0.castSucc = (⟨t, by omega⟩ : Fin (n + 1)) := rfl
        have hSucc : i0.succ = (⟨t + 1, ht⟩ : Fin (n + 1)) := rfl
        have hfm : (f.toOrderHom i0.castSucc).val ≤ (f.toOrderHom i0.succ).val :=
          f.toOrderHom.monotone (Fin.castSucc_le_succ i0)
        have hgm : (g.toOrderHom i0.castSucc).val ≤ (g.toOrderHom i0.succ).val :=
          g.toOrderHom.monotone (Fin.castSucc_le_succ i0)
        have hNe := hAll i0
        have hInc : (f.toOrderHom i0.castSucc).val < (f.toOrderHom i0.succ).val ∨
            (g.toOrderHom i0.castSucc).val < (g.toOrderHom i0.succ).val := by
          by_contra hNot
          push Not at hNot
          exact hNe (Fin.ext (le_antisymm hfm hNot.1)) (Fin.ext (le_antisymm hgm hNot.2))
        rw [hCast, hSucc] at hfm hgm hInc
        omega
    have hLast := hStrict n (Nat.lt_succ_self n)
    have hfLt : (f.toOrderHom ⟨n, Nat.lt_succ_self n⟩).val ≤ d :=
      Nat.le_of_lt_succ (f.toOrderHom _).isLt
    have hgLt : (g.toOrderHom ⟨n, Nat.lt_succ_self n⟩).val ≤ 1 :=
      Nat.le_of_lt_succ (g.toOrderHom _).isLt
    omega
  obtain ⟨i, hfi, hgi⟩ := hStep
  cases n with
  | zero => omega
  | succ n' =>
    have hFac {m : ℕ} (h : ⦋n' + 1⦌ ⟶ ⦋m⦌)
        (hi : h.toOrderHom i.castSucc = h.toOrderHom i.succ) :
        SimplexCategory.σ i ≫ (SimplexCategory.δ i.castSucc ≫ h) = h := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
      change h.toOrderHom (i.castSucc.succAbove (i.predAbove t)) = h.toOrderHom t
      by_cases hti : t.val ≤ i.val
      · have hle : t ≤ i.castSucc := hti
        by_cases hEq : t = i.castSucc
        · subst hEq
          rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
          exact hi.symm
        · have hlt : t.val < i.val := lt_of_le_of_ne hti (fun hv ↦ hEq (Fin.ext hv))
          have h1 : i.predAbove t = t.castPred (by
            intro hLast; have : t.val = n' + 1 := congrArg Fin.val hLast; omega) := by
            rw [Fin.predAbove_of_le_castSucc _ _ hle]
          rw [h1, Fin.succAbove_of_castSucc_lt _ _ (by
            change t.val < i.val; exact hlt), Fin.castSucc_castPred]
      · have hgt : i.castSucc < t := by change i.val < t.val; omega
        by_cases hEq : t = i.succ
        · subst hEq
          rw [Fin.predAbove_succ_self, Fin.succAbove_castSucc_self]
        · have h1 : i.predAbove t =
              t.pred (by intro h0; subst h0; exact (Fin.not_lt_zero _ hgt)) :=
            Fin.predAbove_of_castSucc_lt _ _ hgt
          have h2 : i.val < t.val - 1 := by
            have : t.val ≠ i.val + 1 := fun hv ↦ hEq (Fin.ext hv)
            omega
          rw [h1, Fin.succAbove_of_le_castSucc _ _ (by
            change i.val ≤ t.val - 1; omega)]
          simp [Fin.succ_pred]
    let prev : ((A ⊗ (Δ[1] : SSet.{u})) : SSet.{u}) _⦋n'⦌ :=
      (A.map (SimplexCategory.δ i.castSucc ≫ f).op y.1,
        stdSimplex.objEquiv.symm (SimplexCategory.δ i.castSucc ≫ g))
    refine iff_of_true ((SSet.mem_degenerate_iff (A ⊗ (Δ[1] : SSet.{u}))
      (show ((A ⊗ (Δ[1] : SSet.{u})) : SSet.{u}) _⦋n' + 1⦌ from (a, β))).2
      ⟨n', Nat.lt_succ_self n', SimplexCategory.σ i, inferInstance, ⟨prev, ?_⟩⟩) trivial
    apply Prod.ext
    · change A.map (SimplexCategory.σ i).op (A.map (SimplexCategory.δ i.castSucc ≫ f).op y.1) = a
      rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp, hFac f hfi]
      exact hy.symm
    · change (Δ[1] : SSet.{u}).map (SimplexCategory.σ i).op
        (stdSimplex.objEquiv.symm (SimplexCategory.δ i.castSucc ≫ g)) = β
      apply stdSimplex.objEquiv.injective
      exact hFac g hgi

private theorem one_anodyne_local : anodyneExtensions (stdSimplex.δ.{u} (n := 0) (0 : Fin 2)) := by
  have hr : Subcomplex.range (stdSimplex.δ.{u} (n := 0) (0 : Fin 2)) = Λ[1, 1] := by
    rw [stdSimplex.range_δ]
    refine le_antisymm (SSet.face_le_horn (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)) ?_
    rw [SSet.horn_eq_iSup]
    refine iSup_le fun j ↦ ?_
    have hj : j.val = 0 := by
      have hh : j.val ≠ 1 := j.property
      exact (by decide : ∀ t : Fin 2, t ≠ 1 → t = 0) _ hh
    rw [hj]
  have ha : anodyneExtensions (Subcomplex.range (stdSimplex.δ.{u} (n := 0) (0 : Fin 2))).ι := by
    rw [hr]
    exact anodyneExtensions.horn_ι _
  rw [← Subcomplex.toRange_ι (stdSimplex.δ.{u} (n := 0) (0 : Fin 2))]
  intro E B p hp
  have := ha p hp
  infer_instance

private theorem subcomplex_isPushout_inf_sup {X : SSet.{u}} (A B : X.Subcomplex) :
    IsPushout (Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  classical
  let c : PushoutCocone (Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) :=
    PushoutCocone.mk (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) rfl
  let memOr {r} {x : X.obj r} (hx : x ∈ (A ⊔ B).obj r) : x ∈ A.obj r ∨ x ∈ B.obj r := hx
  refine IsPushout.of_isColimit (show IsColimit c from PushoutCocone.IsColimit.mk c.condition
    (fun s ↦
      { app := fun r ↦ TypeCat.ofHom fun x ↦
          if hx : x.1 ∈ A.obj r then s.inl.app r ⟨x.1, hx⟩
          else s.inr.app r ⟨x.1, (memOr x.2).resolve_left hx⟩
        naturality := fun {r t} α ↦ by
          ext ⟨x, hx⟩
          dsimp only [types_comp_apply, TypeCat.Fun.toFun_apply]
          by_cases hA : x ∈ A.obj r
          · have hA' : X.map α x ∈ A.obj t := A.map α hA
            change (if hx' : X.map α x ∈ A.obj t then _ else _) =
              s.pt.map α (if hx' : x ∈ A.obj r then _ else _)
            simp only [hA, hA', ↓reduceDIte]
            exact ConcreteCategory.congr_hom (s.inl.naturality α) ⟨x, hA⟩
          · have hB : x ∈ B.obj r := (memOr hx).resolve_left hA
            have hB' : X.map α x ∈ B.obj t := B.map α hB
            change (if hx' : X.map α x ∈ A.obj t then _ else _) =
              s.pt.map α (if hx' : x ∈ A.obj r then _ else _)
            by_cases hA' : X.map α x ∈ A.obj t
            · simp only [hA, hA', ↓reduceDIte]
              have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition t)
                ⟨X.map α x, ⟨hA', hB'⟩⟩
              exact hEq.trans (ConcreteCategory.congr_hom (s.inr.naturality α) ⟨x, hB⟩)
            · simp only [hA, hA', ↓reduceDIte]
              exact ConcreteCategory.congr_hom (s.inr.naturality α) ⟨x, hB⟩ })
    (fun s ↦ by
      ext r ⟨x, hx⟩
      change (if hx' : x ∈ A.obj r then _ else _) = _
      simp only [hx, ↓reduceDIte]; rfl)
    (fun s ↦ by
      ext r ⟨x, hx⟩
      change (if hx' : x ∈ A.obj r then _ else _) = _
      by_cases hA : x ∈ A.obj r
      · simp only [hA, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition r) ⟨x, ⟨hA, hx⟩⟩
      · simp only [hA, ↓reduceDIte]; rfl)
    (fun s m h1 h2 ↦ by
      ext r ⟨x, hx⟩
      change m.app r ⟨x, hx⟩ = if hx' : x ∈ A.obj r then _ else _
      by_cases hA : x ∈ A.obj r
      · simp only [hA, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 r) ⟨x, hA⟩
      · simp only [hA, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 r) ⟨x, (memOr hx).resolve_left hA⟩))

/-- **Strong deformation retraction onto the Eilenberg subcomplex.** If `F` is a Kan complex
whose map to `Δ[0]` lifts against `(∂Δ[j]).ι` for all `j ≤ k` (`k ≥ 1`), then the inclusion
`eilenbergSubcomplex k F x₀ ↪ F` has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι {k : ℕ} (hk : 1 ≤ k)
    {F : SSet.{u}} [F.KanComplex] (x₀ : F _⦋0⦌)
    (hLift : ∀ j : ℕ, j ≤ k →
      HasLiftingProperty (SSet.boundary.{u} j).ι (stdSimplex.isTerminalObj₀.from F)) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (eilenbergSubcomplex k F x₀).ι := by
  let E := eilenbergSubcomplex k F x₀
  let K := F.skeleton k
  let U : F.Subcomplex := E ⊔ K
  let S₀ : ((K : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
    Subcomplex.range (SSet.ι₀ : (K : SSet.{u}) ⟶ (K : SSet.{u}) ⊗ Δ[1]) ⊔
    Subcomplex.range (SSet.ι₁ : (K : SSet.{u}) ⟶ (K : SSet.{u}) ⊗ Δ[1]) ⊔
    Subcomplex.range (((E ⊓ K).homOfLE inf_le_right) ▷ (Δ[1] : SSet.{u}))
  have hAgree_EK (r : SimplexCategoryᵒᵖ) (x : (E ⊓ K : F.Subcomplex).obj r) :
      x.val = constSimplex x₀ r.unop := by
    obtain ⟨d, f, _, y, hy⟩ := F.exists_nonDegenerate x.val
    let : IsSplitEpi f := isSplitEpi_of_epi f
    let sec : ⦋d⦌ ⟶ r.unop := section_ f
    have hSec : sec ≫ f = 𝟙 ⦋d⦌ := IsSplitEpi.id f
    have hyEq : y.1 = F.map sec.op x.val := by
      rw [hy, ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, hSec, op_id,
        F.map_id, ConcreteCategory.id_apply]
    have hInK : y.1 ∈ K.obj (op ⦋d⦌) := hyEq ▸ K.map sec.op x.2.2
    have hd : d < k := (F.mem_skeleton_obj_iff_of_nonDegenerate y k).1 hInK
    have hE := x.2.1 ⦋d⦌ hd sec
    rw [← hyEq] at hE
    rw [hy, hE]
    exact map_constSimplex x₀ f
  let c0 (r : SimplexCategory) : (Δ[1] : SSet.{u}).obj (op r) :=
    constSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) r
  let c1 (r : SimplexCategory) : (Δ[1] : SSet.{u}).obj (op r) :=
    constSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) r
  -- Prescribe `g₀ : S₀ ⟶ F`: `const x₀` at time `0`, `K.ι` at time `1`, and `fst ≫ (E ⊓ K).ι`
  -- on `(E ⊓ K) ⊗ Δ[1]`.
  have hS₀ : ∃ g₀ : (S₀ : SSet.{u}) ⟶ F,
      S₀.lift SSet.ι₀ (le_sup_left.trans le_sup_left) ≫ g₀ = SSet.const x₀ ∧
      S₀.lift SSet.ι₁ (le_sup_right.trans le_sup_left) ≫ g₀ = K.ι ∧
      S₀.lift (((E ⊓ K).homOfLE inf_le_right) ▷ Δ[1]) le_sup_right ≫ g₀ =
        fst _ _ ≫ (E ⊓ K).ι := by
    let g₀ : (S₀ : SSet.{u}) ⟶ F :=
      { app := fun r ↦ TypeCat.ofHom fun p ↦
          if p.1.2 = c0 r.unop then constSimplex x₀ r.unop else p.1.1.val
        naturality := fun {r s} α ↦ by
          ext ⟨⟨⟨y, hyK⟩, β⟩, hp⟩
          dsimp only [types_comp_apply, TypeCat.Fun.toFun_apply]
          by_cases h0 : β = c0 r.unop
          · have h0' : (Δ[1] : SSet.{u}).map α (c0 r.unop) = c0 s.unop :=
              map_constSimplex _ α.unop
            change (if (Δ[1] : SSet.{u}).map α β = c0 s.unop then constSimplex x₀ s.unop else _) =
              F.map α (if β = c0 r.unop then constSimplex x₀ r.unop else y)
            simp only [h0, h0', ↓reduceIte]
            exact (map_constSimplex x₀ α.unop).symm
          · change (if (Δ[1] : SSet.{u}).map α β = c0 s.unop then constSimplex x₀ s.unop else _) =
              F.map α (if β = c0 r.unop then constSimplex x₀ r.unop else y)
            simp only [h0, ↓reduceIte]
            by_cases h0' : (Δ[1] : SSet.{u}).map α β = c0 s.unop
            · simp only [h0', ↓reduceIte]
              have h1 : β ≠ c1 r.unop := by
                intro hEq
                have h1' : (Δ[1] : SSet.{u}).map α β = c1 s.unop := by
                  rw [hEq]; exact map_constSimplex _ α.unop
                have hContra := h0'.symm.trans h1'
                have hv := congrArg (fun u ↦ (stdSimplex.objEquiv u).toOrderHom 0) hContra
                exact (by decide : (0 : Fin 2) ≠ 1) hv
              have hyE : y ∈ E.obj r := by
                rcases hp with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨⟨⟨u, huEK⟩, _⟩, hu⟩
                · exfalso; exact h0 (congrArg Prod.snd hu).symm
                · exfalso; exact h1 (congrArg Prod.snd hu).symm
                · have hyu : u = y := congrArg (fun z ↦ z.1.val) hu
                  exact hyu ▸ huEK.1
              have hMapEK : F.map α y ∈ (E ⊓ K).obj s := ⟨E.map α hyE, K.map α hyK⟩
              exact (hAgree_EK s ⟨F.map α y, hMapEK⟩).symm
            · simp only [h0', ↓reduceIte]
              rfl }
    refine ⟨g₀, ?_, ?_, ?_⟩
    · ext ⟨⟨d⟩⟩ ⟨y, hy⟩
      let pt : (K : SSet.{u}) _⦋d⦌ := ⟨y, hy⟩
      change (if ((SSet.ι₀ (X := (K : SSet.{u}))).app (op ⦋d⦌) pt).2 = c0 ⦋d⦌
          then constSimplex x₀ ⦋d⦌ else y) = constSimplex x₀ ⦋d⦌
      have hEq : ((SSet.ι₀ (X := (K : SSet.{u}))).app (op ⦋d⦌) pt).2 = c0 ⦋d⦌ := rfl
      simp only [hEq, ↓reduceIte]
    · ext ⟨⟨d⟩⟩ ⟨y, hy⟩
      let pt : (K : SSet.{u}) _⦋d⦌ := ⟨y, hy⟩
      change (if ((SSet.ι₁ (X := (K : SSet.{u}))).app (op ⦋d⦌) pt).2 = c0 ⦋d⦌
          then constSimplex x₀ ⦋d⦌ else y) = y
      have hne : ((SSet.ι₁ (X := (K : SSet.{u}))).app (op ⦋d⦌) pt).2 ≠ c0 ⦋d⦌ := fun hEq ↦
        (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun u ↦ (stdSimplex.objEquiv u).toOrderHom 0) hEq)
      simp only [hne, ↓reduceIte]
    · ext ⟨⟨d⟩⟩ ⟨⟨y, hyEK⟩, β⟩
      change (if β = c0 ⦋d⦌ then constSimplex x₀ ⦋d⦌ else y) = y
      split_ifs with h
      · exact (hAgree_EK (op ⦋d⦌) ⟨y, hyEK⟩).symm
      · rfl
  obtain ⟨g₀, hg₀0, hg₀1, hg₀EK⟩ := hS₀
  have : (K : SSet.{u}).HasDimensionLT k := by
    refine ⟨fun n hn ↦ ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true, K.mem_degenerate_iff]
    by_contra hnd
    have hlt := (F.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, hnd⟩ k).1 hx
    omega
  have : ((K : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).HasDimensionLE k := hasDimensionLE_tensor_interval hk
  have hLiftK : HasLiftingProperty S₀.ι (stdSimplex.isTerminalObj₀.from F) :=
    hasLiftingProperty_of_mono_of_hasDimensionLE (stdSimplex.isTerminalObj₀.from F) k hLift S₀.ι
  have hsqK : CommSq g₀ S₀.ι (stdSimplex.isTerminalObj₀.from F)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨fillK⟩ := (hLiftK.sq_hasLift hsqK).exists_lift
  let HK : (K : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ F := fillK.l
  have hHK0 : SSet.ι₀ ≫ HK = SSet.const x₀ := by
    rw [← hg₀0, ← fillK.fac_left, ← Category.assoc, Subcomplex.lift_ι]
  have hHK1 : SSet.ι₁ ≫ HK = K.ι := by
    rw [← hg₀1, ← fillK.fac_left, ← Category.assoc, Subcomplex.lift_ι]
  have hHKEK : (((E ⊓ K).homOfLE inf_le_right) ▷ Δ[1]) ≫ HK = fst _ _ ≫ (E ⊓ K).ι := by
    rw [← hg₀EK, ← fillK.fac_left, ← Category.assoc, Subcomplex.lift_ι]
  have hPushU : IsPushout ((E ⊓ K).homOfLE inf_le_left) ((E ⊓ K).homOfLE inf_le_right)
      (E.homOfLE le_sup_left) (K.homOfLE le_sup_right) :=
    subcomplex_isPushout_inf_sup E K
  have hPushUΔ : IsPushout (((E ⊓ K).homOfLE inf_le_left) ▷ (Δ[1] : SSet.{u}))
      (((E ⊓ K).homOfLE inf_le_right) ▷ (Δ[1] : SSet.{u}))
      ((E.homOfLE le_sup_left) ▷ (Δ[1] : SSet.{u}))
      ((K.homOfLE le_sup_right) ▷ (Δ[1] : SSet.{u})) :=
    hPushU.map (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
  let HU : (U : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ F :=
    hPushUΔ.desc (fst _ _ ≫ E.ι) HK (by
      rw [hHKEK, ← Category.assoc, whiskerRight_fst, Category.assoc]
      rfl)
  have hHU_E : ((E.homOfLE le_sup_left) ▷ Δ[1]) ≫ HU = fst _ _ ≫ E.ι := hPushUΔ.inl_desc _ _ _
  have hHU_K : ((K.homOfLE le_sup_right) ▷ Δ[1]) ≫ HU = HK := hPushUΔ.inr_desc _ _ _
  have hHU1 : SSet.ι₁ ≫ HU = U.ι := by
    refine hPushU.hom_ext ?_ ?_
    · rw [← SSet.ι₁_comp_assoc, hHU_E, ← Category.assoc, SSet.ι₁_fst, Category.id_comp]; rfl
    · rw [← SSet.ι₁_comp_assoc, hHU_K, hHK1]; rfl
  -- Step 2: Extend `(fst, HU)` from the pushout-product of `U.ι` and `δ 0 : Δ[0] ↪ Δ[1]` (`{1} ↪ Δ[1]`)
  -- to `H : F ⊗ Δ[1] ⟶ F` using `anodyneExtensions_pushoutObjObjι`.
  let i1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) U.ι i1
  have hAnP : anodyneExtensions P.ι :=
    SSet.anodyneExtensions_pushoutObjObjι P one_anodyne_local
  have hI1 : ∀ X : SSet.{u}, (X ◁ i1) = fst X (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := fun X ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simp [i1]
    · simp only [Category.assoc, SSet.ι₁_snd, SSet.comp_const, whiskerLeft_snd, i1,
        stdSimplex.δ_zero_eq_const]
  have hComm : (U.ι ▷ (Δ[0] : SSet.{u})) ≫ fst F (Δ[0] : SSet.{u}) =
      ((U : SSet.{u}) ◁ i1) ≫ HU := by
    rw [whiskerRight_fst, hI1 U, Category.assoc, hHU1]
  let baseMap : P.pt ⟶ F := pushout.desc (fst F (Δ[0] : SSet.{u})) HU hComm
  have hsqF : CommSq baseMap P.ι (stdSimplex.isTerminalObj₀.from F)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let : Fibration (stdSimplex.isTerminalObj₀.from F) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro A B i hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨m, ⟨j⟩⟩ := hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling a
    exact CommSq.HasLift.mk' ⟨w, hw.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨fillH⟩ := (hAnP (stdSimplex.isTerminalObj₀.from F)
    ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)).sq_hasLift hsqF |>.exists_lift
  let H : F ⊗ (Δ[1] : SSet.{u}) ⟶ F := fillH.l
  have hH1 : SSet.ι₁ ≫ H = 𝟙 F := by
    have hL : (F ◁ i1) ≫ H = fst F (Δ[0] : SSet.{u}) := by
      have hfac := congrArg (pushout.inl _ _ ≫ ·) fillH.fac_left
      simpa [P, baseMap, Functor.PushoutObjObj.ofHasPushout] using hfac
    calc SSet.ι₁ ≫ H
        = lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F) ≫ (F ◁ i1) ≫ H := by
          rw [hI1 F, ← Category.assoc, ← Category.assoc, lift_fst, Category.id_comp]
      _ = lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F) ≫ fst F (Δ[0] : SSet.{u}) := by rw [hL]
      _ = 𝟙 F := lift_fst _ _
  have hHU : (U.ι ▷ (Δ[1] : SSet.{u})) ≫ H = HU := by
    have hfac := congrArg (pushout.inr _ _ ≫ ·) fillH.fac_left
    simpa [P, baseMap, Functor.PushoutObjObj.ofHasPushout] using hfac
  have hHE : (E.ι ▷ (Δ[1] : SSet.{u})) ≫ H = fst _ _ ≫ E.ι := by
    calc (E.ι ▷ (Δ[1] : SSet.{u})) ≫ H
        = ((E.homOfLE le_sup_left ≫ U.ι) ▷ (Δ[1] : SSet.{u})) ≫ H := rfl
      _ = ((E.homOfLE le_sup_left) ▷ Δ[1]) ≫ (U.ι ▷ Δ[1]) ≫ H := by
          rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = fst _ _ ≫ E.ι := by rw [hHU, hHU_E]
  have hHK_H : (K.ι ▷ (Δ[1] : SSet.{u})) ≫ H = HK := by
    calc (K.ι ▷ (Δ[1] : SSet.{u})) ≫ H
        = ((K.homOfLE le_sup_right ≫ U.ι) ▷ (Δ[1] : SSet.{u})) ≫ H := rfl
      _ = ((K.homOfLE le_sup_right) ▷ Δ[1]) ≫ (U.ι ▷ Δ[1]) ≫ H := by
          rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = HK := by rw [hHU, hHU_K]
  have hIm0 : Subcomplex.range (SSet.ι₀ ≫ H) ≤ E := by
    rintro ⟨r⟩ _ ⟨σ, rfl⟩
    intro d hd α
    have hMemK : F.map α.op σ ∈ K.obj (op d) := F.mem_skeleton (F.map α.op σ) hd
    have hNat := ConcreteCategory.congr_hom ((SSet.ι₀ ≫ H).naturality α.op) σ
    change F.map α.op ((SSet.ι₀ ≫ H).app (op r) σ) = constSimplex x₀ d
    change (SSet.ι₀ ≫ H).app (op d) (F.map α.op σ) = F.map α.op ((SSet.ι₀ ≫ H).app (op r) σ) at hNat
    rw [← hNat]
    have hAtK : (SSet.ι₀ ≫ H).app (op d) (F.map α.op σ) =
        (K.ι ≫ SSet.ι₀ ≫ H).app (op d) ⟨F.map α.op σ, hMemK⟩ := rfl
    rw [hAtK, ← SSet.ι₀_comp_assoc, hHK_H, hHK0]
    rfl
  let r : F ⟶ (E : SSet.{u}) := E.lift (SSet.ι₀ ≫ H) hIm0
  have hrE : r ≫ E.ι = SSet.ι₀ ≫ H := E.lift_ι _ _
  have hEr : E.ι ≫ r = 𝟙 (E : SSet.{u}) := by
    apply (cancel_mono E.ι).1
    rw [Category.assoc, hrE, Category.id_comp, ← SSet.ι₀_comp_assoc, hHE, ← Category.assoc,
      SSet.ι₀_fst, Category.id_comp]
  have hRefl : SSet.Homotopy (𝟙 (E : SSet.{u})) (𝟙 (E : SSet.{u})) :=
    { h := fst (E : SSet.{u}) (Δ[1] : SSet.{u})
      h₀ := SSet.ι₀_fst _
      h₁ := SSet.ι₁_fst _
      rel := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, hBot⟩, _⟩; exact False.elim hBot }
  exact ⟨r, ⟨hEr.symm ▸ hRefl⟩,
    ⟨{ h := H
       h₀ := hrE.symm
       h₁ := hH1
       rel := by
         apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
         rintro ⟨⟨_, hBot⟩, _⟩; exact False.elim hBot }⟩⟩

end EilenbergSubcomplex

/-! ### Section 3: Fiberwise boundary lifting, join connectivity, and loop space triviality -/

section JoinConnectivity

private theorem isCofibrant_sset (X : SSet.{u}) : IsCofibrant X :=
  (isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial).2
    ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private theorem fibration_toPoint_of_kan (K : SSet.{u}) [K.KanComplex] :
    Fibration (stdSimplex.isTerminalObj₀.from K) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨j⟩⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling a
  exact CommSq.HasLift.mk' ⟨w, hw.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem kanComplex_of_fibration_toPoint {K : SSet.{u}}
    (h : Fibration (stdSimplex.isTerminalObj₀.from K)) : K.KanComplex := by
  rw [SSet.KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have hL : HasLiftingProperty i (stdSimplex.isTerminalObj₀.from K) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 h i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq' : CommSq a i (stdSimplex.isTerminalObj₀.from K) (stdSimplex.isTerminalObj₀.from B) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨fill⟩ := (hL.sq_hasLift sq').exists_lift
  exact CommSq.HasLift.mk' ⟨fill.l, fill.fac_left, terminal.hom_ext _ _⟩

private theorem whiskerLeft_δ_one_local (A : SSet.{u}) :
    A ◁ stdSimplex.δ.{u} (n := 0) (1 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.ι₀_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]

private theorem whiskerLeft_δ_zero_local (A : SSet.{u}) :
    A ◁ stdSimplex.δ.{u} (n := 0) (0 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.ι₁_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]

private theorem zero_anodyne_local : anodyneExtensions (stdSimplex.δ.{u} (n := 0) (1 : Fin 2)) :=
  LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne

/-- If `a, a' : ∂Δ[d] ⟶ K` are homotopic in a Kan complex `K` and `a'` extends to `Δ[d]`,
then `a` also extends to `Δ[d]`. -/
private theorem exists_boundary_extension_of_homotopic {K : SSet.{u}} [K.KanComplex]
    {d : ℕ} {a a' : (∂Δ[d] : SSet.{u}) ⟶ K}
    (H : (∂Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ K)
    (h₀ : SSet.ι₀ ≫ H = a) (h₁ : SSet.ι₁ ≫ H = a')
    {w' : (Δ[d] : SSet.{u}) ⟶ K} (hw' : (SSet.boundary d).ι ≫ w' = a') :
    ∃ w : (Δ[d] : SSet.{u}) ⟶ K, (SSet.boundary d).ι ≫ w = a := by
  let i := (SSet.boundary.{u} d).ι
  let j := stdSimplex.δ.{u} (n := 0) (0 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hAnP : anodyneExtensions P.ι := SSet.anodyneExtensions_pushoutObjObjι P one_anodyne_local
  have hComm : (i ▷ (Δ[0] : SSet.{u})) ≫ (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w') =
      ((∂Δ[d] : SSet.{u}) ◁ j) ≫ H := by
    rw [← Category.assoc, whiskerRight_fst, Category.assoc, hw', whiskerLeft_δ_zero_local,
      Category.assoc, h₁]
  let base : P.pt ⟶ K := P.isPushout.desc (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w') H hComm
  have hsq : CommSq base P.ι (stdSimplex.isTerminalObj₀.from K)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hFib := (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_toPoint_of_kan K)
  obtain ⟨fill⟩ := ((hAnP _ hFib).sq_hasLift hsq).exists_lift
  refine ⟨SSet.ι₀ ≫ fill.l, ?_⟩
  have hR : P.inr ≫ P.ι = i ▷ (Δ[1] : SSet.{u}) := P.inr_ι
  have hDesc : P.inr ≫ base = H := P.isPushout.inr_desc _ _ _
  calc i ≫ SSet.ι₀ ≫ fill.l
      = SSet.ι₀ ≫ (i ▷ (Δ[1] : SSet.{u})) ≫ fill.l := by rw [← SSet.ι₀_comp_assoc]
    _ = SSet.ι₀ ≫ P.inr ≫ P.ι ≫ fill.l := by rw [← hR, Category.assoc]
    _ = SSet.ι₀ ≫ P.inr ≫ base := by rw [fill.fac_left]
    _ = SSet.ι₀ ≫ H := by rw [hDesc]
    _ = a := h₀

/-- Transporting boundary-lifting against `K ⟶ Δ[0]` across a Kan–Quillen weak equivalence
between Kan complexes. -/
private theorem hasLiftingProperty_boundary_of_weakEquivalence_kan {J' J : SSet.{u}}
    [J'.KanComplex] [J.KanComplex] (f : J' ⟶ J) [WeakEquivalence f] {d : ℕ}
    (hJ' : HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from J')) :
    HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from J) := by
  have hIso : IsIso (toKanHomotopyCategory.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1
      ((weakEquivalence_iff f).1 inferInstance)
  obtain ⟨g, _, ⟨hGF⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 hIso
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq' : CommSq (a ≫ g) (SSet.boundary d).ι (stdSimplex.isTerminalObj₀.from J')
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨fill'⟩ := (hJ'.sq_hasLift sq').exists_lift
  -- `hGF.h` goes from `g ≫ f` to `𝟙 J`; reverse by precomposing with `a`? Wait: `hGF` is
  -- `SSet.Homotopy (g ≫ f) (𝟙 J)`, so `ι₀` is `g ≫ f` and `ι₁` is `𝟙 J`.
  -- Actually `exists_boundary_extension_of_homotopic` extends from `ι₁` to `ι₀`; let's use
  -- `a ≫ g ≫ f` at `ι₀` or flip via `SSet.Homotopy.symm`? Wait: we only need `ι₀` to `ι₁`!
  -- Here `a' = a ≫ g ≫ f` has extension `fill'.l ≫ f`. Use `hGF.symm` or flip `{0}`/`{1}`!
  let i := (SSet.boundary.{u} d).ι
  let j := stdSimplex.δ.{u} (n := 0) (1 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hAnP : anodyneExtensions P.ι := SSet.anodyneExtensions_pushoutObjObjι P zero_anodyne_local
  have hComm : (i ▷ (Δ[0] : SSet.{u})) ≫
        (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fill'.l ≫ f) =
      ((∂Δ[d] : SSet.{u}) ◁ j) ≫ ((a ▷ (Δ[1] : SSet.{u})) ≫ hGF.h) := by
    rw [← Category.assoc, whiskerRight_fst, Category.assoc, ← Category.assoc i, fill'.fac_left,
      whiskerLeft_δ_one_local, Category.assoc (fst _ _), SSet.ι₀_comp_assoc, hGF.h₀, Category.assoc]
  let base : P.pt ⟶ J :=
    P.isPushout.desc (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fill'.l ≫ f)
      ((a ▷ (Δ[1] : SSet.{u})) ≫ hGF.h) hComm
  have hsq : CommSq base P.ι (stdSimplex.isTerminalObj₀.from J)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hFib := (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_toPoint_of_kan J)
  obtain ⟨fill⟩ := ((hAnP _ hFib).sq_hasLift hsq).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ fill.l, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hR : P.inr ≫ P.ι = i ▷ (Δ[1] : SSet.{u}) := P.inr_ι
  have hDesc : P.inr ≫ base = (a ▷ (Δ[1] : SSet.{u})) ≫ hGF.h := P.isPushout.inr_desc _ _ _
  calc i ≫ SSet.ι₁ ≫ fill.l
      = SSet.ι₁ ≫ (i ▷ (Δ[1] : SSet.{u})) ≫ fill.l := by rw [← SSet.ι₁_comp_assoc]
    _ = SSet.ι₁ ≫ P.inr ≫ P.ι ≫ fill.l := by rw [← hR, Category.assoc]
    _ = SSet.ι₁ ≫ P.inr ≫ base := by rw [fill.fac_left]
    _ = SSet.ι₁ ≫ (a ▷ (Δ[1] : SSet.{u})) ≫ hGF.h := by rw [hDesc]
    _ = a ≫ SSet.ι₁ ≫ hGF.h := by rw [SSet.ι₁_comp_assoc]
    _ = a := by rw [hGF.h₁, Category.comp_id]

/-- **Fiberwise boundary lifting for Kan fibrations.** If `p : X ⟶ Y` is a Kan fibration and every
strict vertex fiber `pullback p v` lifts against `(∂Δ[d]).ι`, then `p` lifts against `(∂Δ[d]).ι`.
Adapted from the prism contraction argument in `LeftFibrationContractibleFibers.lean`. -/
private theorem hasLiftingProperty_boundary_of_fibration_of_vertexFiber {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] (d : ℕ)
    (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from (pullback p v))) :
    HasLiftingProperty (SSet.boundary.{u} d).ι p := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  refine ⟨fun {a g} sq ↦ ?_⟩
  let A : SSet.{u} := SSet.boundary.{u} d
  let i : A ⟶ Δ[d] := (SSet.boundary.{u} d).ι
  have hsq : a ≫ p = i ≫ g := sq.w
  let c : (Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[d] := standardSimplexCylinderCollapse.{u} d
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[d] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hc₀ : SSet.ι₀ ≫ c = stdSimplex.isTerminalObj₀.from _ ≫ v := by
    rw [(standardSimplexCylinderCollapse_endpoints.{u} d).1, SSet.comp_const]
  have hc₁ : SSet.ι₁ ≫ c = 𝟙 _ := (standardSimplexCylinderCollapse_endpoints.{u} d).2
  let sq₁ : CommSq (fst A (Δ[0] : SSet.{u}) ≫ a) (A ◁ stdSimplex.δ (0 : Fin 2)) p
      (i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g) := ⟨by
    simp only [whiskerLeft_δ_zero_local, Category.assoc, SSet.ι₁_comp_assoc, reassoc_of% hc₁, hsq]⟩
  obtain ⟨fill₁⟩ := ((one_anodyne_local.whiskerLeft A p hp).sq_hasLift sq₁).exists_lift
  let F : A ⊗ (Δ[1] : SSet.{u}) ⟶ X := fill₁.l
  have hF : F ≫ p = i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g := fill₁.fac_right
  have hF₁ : SSet.ι₁ ≫ F = a := by
    have h : fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ F = fst A (Δ[0] : SSet.{u}) ≫ a := by
      rw [← Category.assoc, ← whiskerLeft_δ_zero_local]
      exact fill₁.fac_left
    let e : A ⟶ A ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
    have he : e ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A := lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h
  have hF₀ : (SSet.ι₀ ≫ F) ≫ p = stdSimplex.isTerminalObj₀.from A ≫ v ≫ g := by
    rw [Category.assoc, hF, SSet.ι₀_comp_assoc, reassoc_of% hc₀, ← Category.assoc i,
      stdSimplex.isTerminalObj₀.hom_ext (i ≫ _) (stdSimplex.isTerminalObj₀.from A)]
  let φ : A ⟶ pullback p (v ≫ g) := pullback.lift (SSet.ι₀ ≫ F) (stdSimplex.isTerminalObj₀.from A) hF₀
  let sq₂ : CommSq φ i (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨fill₂⟩ := ((hfib (v ≫ g)).sq_hasLift sq₂).exists_lift
  let E : (Δ[d] : SSet.{u}) ⟶ X := fill₂.l ≫ pullback.fst p (v ≫ g)
  have hE₁ : i ≫ E = SSet.ι₀ ≫ F := by
    change i ≫ fill₂.l ≫ pullback.fst p (v ≫ g) = _
    rw [← Category.assoc, fill₂.fac_left]
    exact pullback.lift_fst _ _ _
  have hE₂ : E ≫ p = SSet.ι₀ ≫ c ≫ g := by
    change (fill₂.l ≫ pullback.fst p (v ≫ g)) ≫ p = _
    rw [Category.assoc, pullback.condition, reassoc_of% hc₀, ← Category.assoc fill₂.l,
      stdSimplex.isTerminalObj₀.hom_ext (fill₂.l ≫ _) (stdSimplex.isTerminalObj₀.from _)]
  let j := stdSimplex.δ.{u} (n := 0) (1 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let lower := fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E
  have compat : i ▷ (Δ[0] : SSet.{u}) ≫ lower = A ◁ j ≫ F := by
    change i ▷ (Δ[0] : SSet.{u}) ≫ fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E =
      A ◁ stdSimplex.δ (1 : Fin 2) ≫ F
    rw [whiskerLeft_δ_one_local, ← Category.assoc (i ▷ _), whiskerRight_fst, Category.assoc, hE₁,
      Category.assoc]
  let a' := pp.isPushout.desc lower F compat
  let sq₃ : CommSq a' pp.ι p (c ≫ g) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E) ≫ p =
        (Δ[d] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ c ≫ g
      rw [whiskerLeft_δ_one_local, Category.assoc, hE₂, Category.assoc]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι, hF]
      rfl⟩
  obtain ⟨fill₃⟩ := ((SSet.anodyneExtensions_pushoutObjObjι pp zero_anodyne_local p hp).sq_hasLift
    sq₃).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ fill₃.l, ?_, ?_⟩
  · have hRight : pp.inr ≫ pp.ι = i ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
    have hDesc : pp.inr ≫ a' = F := pp.isPushout.inr_desc _ _ _
    change i ≫ SSet.ι₁ ≫ fill₃.l = a
    rw [← SSet.ι₁_comp_assoc, ← hRight, Category.assoc, fill₃.fac_left, hDesc, hF₁]
  · rw [Category.assoc, fill₃.fac_right, reassoc_of% hc₁]

/-- For an `m`-truncated Kan complex `T`, the path endpoint fibration `arrowEndpoints T` lifts
against `(∂Δ[d]).ι` for all `d ≥ m + 1`. -/
private theorem hasLiftingProperty_boundary_arrowEndpoints_of_isHomotopyTruncated
    {T : SSet.{u}} [T.KanComplex] {m : ℕ} (hT : IsHomotopyTruncated (m : ℤ) T)
    {d : ℕ} (hd : m + 1 ≤ d) :
    HasLiftingProperty (SSet.boundary.{u} d).ι (arrowEndpoints T) := by
  let : Fibration (arrowEndpoints T) := fibration_arrowEndpoints T
  refine hasLiftingProperty_boundary_of_fibration_of_vertexFiber (arrowEndpoints T) d fun v ↦ ?_
  let x : T _⦋0⦌ := (SSet.yonedaEquiv v).1
  let y : T _⦋0⦌ := (SSet.yonedaEquiv v).2
  have hv : v = SSet.const (X := (Δ[0] : SSet.{u})) (Y := T ⊗ T) (x, y) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      change (SSet.yonedaEquiv v).1 = T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
      rw [SimplexCategory.const_eq_id, op_id, T.map_id, ConcreteCategory.id_apply]
    · apply SSet.yonedaEquiv.injective
      change (SSet.yonedaEquiv v).2 = T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y
      rw [SimplexCategory.const_eq_id, op_id, T.map_id, ConcreteCategory.id_apply]
  let e : pullback (arrowEndpoints T) v ≅ cylinderMappingFiber x y :=
    pullback.congrHom rfl hv
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  have hPathTr : IsHomotopyTruncated ((m : ℤ) - 1) (cylinderMappingFiber x y) :=
    (kan_isHomotopyTruncated_iff_pathComplexes (n := (m : ℤ)) (by omega)).1 hT x y
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨w, hw⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (k := (m : ℤ) - 1)
    (K := cylinderMappingFiber x y)).1 hPathTr d (by omega) (a ≫ e.hom)
  refine CommSq.HasLift.mk' ⟨w ≫ e.inv, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [← Category.assoc, hw, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The fat join comparison `X ⋄ Y ⟶ X ⋆ Y` is a Kan–Quillen weak equivalence. -/
private theorem weakEquivalence_fatJoinComparison (X Y : SSet.{u}) :
    WeakEquivalence (fatJoinComparison X Y) :=
  (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
        (categoricalEquivalences_fatJoinComparison X Y)))

private def tensorPointRightIso (A : SSet.{u}) : A ⊗ (Δ[0] : SSet.{u}) ≅ A where
  hom := fst A (Δ[0] : SSet.{u})
  inv := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := lift_fst _ _

private def tensorPointLeftIso (A : SSet.{u}) : (Δ[0] : SSet.{u}) ⊗ A ≅ A where
  hom := snd (Δ[0] : SSet.{u}) A
  inv := lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := lift_snd _ _

private theorem hasLiftingProperty_of_trivCof_fib {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : trivialCofibrations SSet.{u} i) (hp : fibrations SSet.{u} p) :
    HasLiftingProperty i p := by
  rw [← fibrations_llp] at hi
  exact hi p hp

private theorem trivialCofibration_of_anodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) : trivialCofibrations SSet.{u} i := by
  rw [← fibrations_llp]
  intro X Y p hp
  exact hi p ((SSet.modelCategoryQuillen.fibration_iff p).1 ((fibration_iff p).2 hp))

private theorem trivialCofibration_of_isPushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f g i j) (hf : trivialCofibrations SSet.{u} f) :
    trivialCofibrations SSet.{u} j := by
  rw [← fibrations_llp] at hf ⊢
  intro X Y p hp
  have hfp : HasLiftingProperty f p := hf p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq' : CommSq (g ≫ a) f p (i ≫ b) := ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← h.w, Category.assoc]⟩
  obtain ⟨fill⟩ := (hfp.sq_hasLift sq').exists_lift
  let l : D ⟶ X := h.desc fill.l a fill.fac_left
  refine CommSq.HasLift.mk' ⟨l, h.inr_desc _ _ _, ?_⟩
  refine h.hom_ext ?_ ?_
  · rw [← Category.assoc, h.inl_desc, fill.fac_right]
  · rw [← Category.assoc, h.inr_desc, sq.w]

private theorem trivialCofibration_ι₀ (A : SSet.{u}) :
    trivialCofibrations SSet.{u} (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) := by
  have hEq : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) =
      (tensorPointRightIso A).inv ≫ (A ◁ stdSimplex.δ.{u} (n := 0) (1 : Fin 2)) := by
    rw [whiskerLeft_δ_one_local]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [tensorPointRightIso]
  rw [hEq]
  have hTriv := trivialCofibration_of_anodyne (zero_anodyne_local.whiskerLeft A)
  exact MorphismProperty.comp_mem _ _ _
    ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
      (weakEquivalence_iff _).1 inferInstance⟩ hTriv

private theorem trivialCofibration_ι₁ (A : SSet.{u}) :
    trivialCofibrations SSet.{u} (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) := by
  have hEq : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) =
      (tensorPointRightIso A).inv ≫ (A ◁ stdSimplex.δ.{u} (n := 0) (0 : Fin 2)) := by
    rw [whiskerLeft_δ_zero_local]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [tensorPointRightIso]
  rw [hEq]
  have hTriv := trivialCofibration_of_anodyne (one_anodyne_local.whiskerLeft A)
  exact MorphismProperty.comp_mem _ _ _
    ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
      (weakEquivalence_iff _).1 inferInstance⟩ hTriv

/-- `Δ[0] ⋆ X` is weakly contractible in the Kan–Quillen model structure. -/
private theorem weakEquivalence_simplicialJoin_point_left (X : SSet.{u}) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) X)) := by
  let : IsCofibrant ((Δ[0] : SSet.{u}) ⊗ X) := isCofibrant_sset _
  let : IsCofibrant X := isCofibrant_sset _
  have hInr1 : trivialCofibrations SSet.{u}
      (pushout.inr (SSet.ι₀ : ((Δ[0] : SSet.{u}) ⊗ X) ⟶ ((Δ[0] : SSet.{u}) ⊗ X) ⊗ Δ[1])
        (fst (Δ[0] : SSet.{u}) X)) :=
    trivialCofibration_of_isPushout (IsPushout.of_hasPushout _ _) (trivialCofibration_ι₀ _)
  let : WeakEquivalence (pushout.inr (SSet.ι₀ : ((Δ[0] : SSet.{u}) ⊗ X) ⟶ _)
      (fst (Δ[0] : SSet.{u}) X)) := (weakEquivalence_iff _).2 hInr1.2
  have : IsIso (snd (Δ[0] : SSet.{u}) X) := by
    change IsIso (tensorPointLeftIso X).hom; infer_instance
  let : WeakEquivalence (snd (Δ[0] : SSet.{u}) X) := inferInstance
  let : Mono (fatJoinUpperEnd (Δ[0] : SSet.{u}) X) := mono_fatJoinUpperEnd _ _
  let : Cofibration (fatJoinUpperEnd (Δ[0] : SSet.{u}) X) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let : WeakEquivalence (pushout.inl (fatJoinUpperEnd (Δ[0] : SSet.{u}) X)
      (snd (Δ[0] : SSet.{u}) X)) :=
    weakEquivalence_of_isPushout_of_cofibrant (IsPushout.of_hasPushout _ _)
  let : WeakEquivalence (fatJoinInl (Δ[0] : SSet.{u}) X) := by
    unfold fatJoinInl; infer_instance
  let : WeakEquivalence (fatJoinComparison (Δ[0] : SSet.{u}) X) :=
    weakEquivalence_fatJoinComparison _ _
  have hFac : (fatJoinInl (Δ[0] : SSet.{u}) X ≫ fatJoinComparison (Δ[0] : SSet.{u}) X) ≫
      stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) X) = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact weakEquivalence_of_precomp_of_fac hFac

/-- `X ⋆ Δ[0]` is weakly contractible in the Kan–Quillen model structure. -/
private theorem weakEquivalence_simplicialJoin_point_right (X : SSet.{u}) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (simplicialJoin X (Δ[0] : SSet.{u}))) := by
  have : IsIso (fst X (Δ[0] : SSet.{u})) := by
    change IsIso (tensorPointRightIso X).hom; infer_instance
  have hInlIso : IsIso (pushout.inl (SSet.ι₀ : (X ⊗ (Δ[0] : SSet.{u})) ⟶ _)
      (fst X (Δ[0] : SSet.{u}))) := by
    refine ⟨⟨pushout.desc (𝟙 _) ((tensorPointRightIso X).inv ≫ SSet.ι₀)
      (by
        rw [Category.comp_id, ← Category.assoc]
        change SSet.ι₀ = ((tensorPointRightIso X).hom ≫ (tensorPointRightIso X).inv) ≫ SSet.ι₀
        rw [(tensorPointRightIso X).hom_inv_id, Category.id_comp]), ?_, ?_⟩⟩
    · simp
    · apply pushout.hom_ext
      · simp
      · simp only [pushout.inr_desc_assoc, Category.comp_id]
        rw [Category.assoc, pushout.condition]
        change ((tensorPointRightIso X).inv ≫ (tensorPointRightIso X).hom) ≫ _ = _
        rw [(tensorPointRightIso X).inv_hom_id, Category.id_comp]
  have hUpper : trivialCofibrations SSet.{u} (fatJoinUpperEnd X (Δ[0] : SSet.{u})) :=
    MorphismProperty.comp_mem _ _ _ (trivialCofibration_ι₁ _)
      ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
        (weakEquivalence_iff _).1 inferInstance⟩
  have hInr : trivialCofibrations SSet.{u} (fatJoinInr X (Δ[0] : SSet.{u})) :=
    trivialCofibration_of_isPushout (IsPushout.of_hasPushout _ _) hUpper
  let : WeakEquivalence (fatJoinInr X (Δ[0] : SSet.{u})) := (weakEquivalence_iff _).2 hInr.2
  let : WeakEquivalence (fatJoinComparison X (Δ[0] : SSet.{u})) :=
    weakEquivalence_fatJoinComparison _ _
  have hFac : (fatJoinInr X (Δ[0] : SSet.{u}) ≫ fatJoinComparison X (Δ[0] : SSet.{u})) ≫
      stdSimplex.isTerminalObj₀.from (simplicialJoin X (Δ[0] : SSet.{u})) = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact weakEquivalence_of_precomp_of_fac hFac

/-- Comparing two pushouts along cofibrations (monomorphisms) via pointwise Kan–Quillen weak
equivalences gives a Kan–Quillen weak equivalence on the pushouts. -/
private theorem weakEquivalence_pushout_desc_of_mono
    {A B C D A' B' C' D' : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (h : IsPushout f g i j) (h' : IsPushout f' g' i' j')
    [Mono f] [Mono f']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c]
    (hfa : f ≫ b = a ≫ f') (hga : g ≫ c = a ≫ g')
    (hid : i ≫ d = b ≫ i') (hjd : j ≫ d = c ≫ j') :
    WeakEquivalence d := by
  let : Cofibration f := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let : Cofibration f' := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let R := CofibrantSpanResolution.ofSpan g f
  let : WeakEquivalence R.π := R.weakEquivalence_π
  let : WeakEquivalence R.π₀ := R.weakEquivalence_π₀
  let : WeakEquivalence R.π₁ := R.weakEquivalence_π₁
  let R' : CofibrantSpanResolution g' f' :=
    { apex := R.apex, left := R.left, right := R.right, i := R.i, j := R.j
      π := R.π ≫ a, π₀ := R.π₀ ≫ c, π₁ := R.π₁ ≫ b
      i_π₀ := by rw [← Category.assoc, R.i_π₀, Category.assoc, hga, Category.assoc]
      j_π₁ := by rw [← Category.assoc, R.j_π₁, Category.assoc, hfa, Category.assoc]
      cofibrant_apex := R.cofibrant_apex
      cofibration_i := R.cofibration_i
      cofibration_j := R.cofibration_j
      weakEquivalence_π := inferInstance
      weakEquivalence_π₀ := inferInstance
      weakEquivalence_π₁ := inferInstance }
  let : WeakEquivalence (R.comparison h.flip.toCommSq) :=
    (isHomotopyPushout_iff h.flip.toCommSq R).1
      (isHomotopyPushout_of_isPushout h.flip (.inl ⟨isCofibrant_sset _, isCofibrant_sset _⟩))
  have hh : R.comparison h.flip.toCommSq ≫ d = R'.comparison h'.flip.toCommSq := by
    apply pushout.hom_ext
    · rw [CofibrantSpanResolution.inl_comparison_assoc, hjd]
      simpa only [R', Category.assoc] using
        (CofibrantSpanResolution.inl_comparison R' h'.flip.toCommSq).symm
    · rw [CofibrantSpanResolution.inr_comparison_assoc, hid]
      simpa only [R', Category.assoc] using
        (CofibrantSpanResolution.inr_comparison R' h'.flip.toCommSq).symm
  let : WeakEquivalence (R'.comparison h'.flip.toCommSq) :=
    (isHomotopyPushout_iff h'.flip.toCommSq R').1
      (isHomotopyPushout_of_isPushout h'.flip (.inl ⟨isCofibrant_sset _, isCofibrant_sset _⟩))
  exact weakEquivalence_of_precomp_of_fac hh

/-- **Combinatorial Join Connectivity.** If `p ≥ 1` and `A : SSet.{u}` has a vertex `a₀` and a
unique simplex in every degree `< p`, then any Kan fibrant replacement `J` of `simplicialJoin A A`
lifts against `(∂Δ[d]).ι` for all `d ≤ 2 * p + 1`. -/
private theorem hasLiftingProperty_boundary_simplicialJoin_of_trivialSkeleton
    {p : ℕ} {A : SSet.{u}} (a₀ : A _⦋0⦌)
    (hA : ∀ d : ℕ, d < p → Subsingleton (A _⦋d⦌))
    {J : SSet.{u}} [J.KanComplex] (w : simplicialJoin A A ⟶ J) [WeakEquivalence w] :
    ∀ d : ℕ, d ≤ 2 * p + 1 →
      HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from J) := by
  -- First reduce to a trivial-cofibration fibrant replacement `i : A ⋆ A ⟶ J'`.
  let fac := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
    (stdSimplex.isTerminalObj₀.from (simplicialJoin A A))
  let J' := fac.Z
  let i : simplicialJoin A A ⟶ J' := fac.i
  let : Cofibration i := (cofibration_iff i).2 fac.hi.1
  let : WeakEquivalence i := (weakEquivalence_iff i).2 fac.hi.2
  have hFibP : Fibration (stdSimplex.isTerminalObj₀.from J') := by
    have : fac.p = stdSimplex.isTerminalObj₀.from J' := stdSimplex.isTerminalObj₀.hom_ext _ _
    exact this ▸ (fibration_iff fac.p).2 fac.hp
  let : J'.KanComplex := kanComplex_of_fibration_toPoint hFibP
  -- Extend `w` along trivial cofibration `i` to a weak equivalence `f : J' ⟶ J`.
  let sqExt : CommSq w i (stdSimplex.isTerminalObj₀.from J) (stdSimplex.isTerminalObj₀.from J') :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hLiftExt : HasLiftingProperty i (stdSimplex.isTerminalObj₀.from J) :=
    hasLiftingProperty_of_trivCof_fib fac.hi ((fibration_iff _).1 (fibration_toPoint_of_kan J))
  obtain ⟨fillExt⟩ := (hLiftExt.sq_hasLift sqExt).exists_lift
  let f : J' ⟶ J := fillExt.l
  let : WeakEquivalence f := weakEquivalence_of_precomp_of_fac fillExt.fac_left
  suffices hJ' : ∀ d : ℕ, d ≤ 2 * p + 1 →
      HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from J') by
    exact fun d hd ↦ hasLiftingProperty_boundary_of_weakEquivalence_kan f (hJ' d hd)
  -- Subcomplex `C = (A₀ ⋆ A) ∪ (A ⋆ A₀) ⊆ A ⋆ A`, where `A₀ = {a₀} ≅ Δ[0]`.
  let A₀ : A.Subcomplex := Subcomplex.range (SSet.const (X := (Δ[0] : SSet.{u})) a₀)
  let eA₀ : (Δ[0] : SSet.{u}) ≅ (A₀ : SSet.{u}) :=
    { hom := Subcomplex.toRange (SSet.const (X := (Δ[0] : SSet.{u})) a₀)
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply (cancel_mono A₀.ι).1
        rw [Category.id_comp, Category.assoc, Subcomplex.toRange_ι]
        ext ⟨r⟩ ⟨u, v, hv⟩
        change constSimplex a₀ r = u
        rw [← hv]
        rfl }
  let C : (simplicialJoin A A).Subcomplex :=
    Subcomplex.range (simplicialJoinBifunctor.map (A₀.ι ×ₘ 𝟙 A)) ⊔
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 A ×ₘ A₀.ι))
  -- 1. `C` is weakly contractible.
  have hPushC : IsPushout
      (simplicialJoinBifunctor.map (𝟙 (A₀ : SSet.{u}) ×ₘ A₀.ι))
      (simplicialJoinBifunctor.map (A₀.ι ×ₘ 𝟙 (A₀ : SSet.{u})))
      (C.lift (simplicialJoinBifunctor.map (A₀.ι ×ₘ 𝟙 A)) le_sup_left)
      (C.lift (simplicialJoinBifunctor.map (𝟙 A ×ₘ A₀.ι)) le_sup_right) :=
    simplicialJoin_subcomplex_isPushout A₀ A₀ rfl
  have hWeakA₀A : WeakEquivalence (stdSimplex.isTerminalObj₀.from (simplicialJoin (A₀ : SSet.{u}) A)) := by
    let e := simplicialJoinBifunctor.mapIso (eA₀.prod (Iso.refl A))
    let : WeakEquivalence (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) A)) :=
      weakEquivalence_simplicialJoin_point_left A
    have hFac : e.hom ≫ stdSimplex.isTerminalObj₀.from (simplicialJoin (A₀ : SSet.{u}) A) =
        stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) A) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact weakEquivalence_of_precomp_of_fac hFac
  have hWeakAA₀ : WeakEquivalence (stdSimplex.isTerminalObj₀.from (simplicialJoin A (A₀ : SSet.{u}))) := by
    let e := simplicialJoinBifunctor.mapIso ((Iso.refl A).prod eA₀)
    let : WeakEquivalence (stdSimplex.isTerminalObj₀.from (simplicialJoin A (Δ[0] : SSet.{u}))) :=
      weakEquivalence_simplicialJoin_point_right A
    have hFac : e.hom ≫ stdSimplex.isTerminalObj₀.from (simplicialJoin A (A₀ : SSet.{u})) =
        stdSimplex.isTerminalObj₀.from (simplicialJoin A (Δ[0] : SSet.{u})) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact weakEquivalence_of_precomp_of_fac hFac
  have hWeakA₀A₀ : WeakEquivalence
      (stdSimplex.isTerminalObj₀.from (simplicialJoin (A₀ : SSet.{u}) (A₀ : SSet.{u}))) := by
    let e := simplicialJoinBifunctor.mapIso (eA₀.prod (Iso.refl (A₀ : SSet.{u})))
    let : WeakEquivalence
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) (A₀ : SSet.{u}))) :=
      weakEquivalence_simplicialJoin_point_left _
    have hFac : e.hom ≫ stdSimplex.isTerminalObj₀.from (simplicialJoin (A₀ : SSet.{u}) (A₀ : SSet.{u})) =
        stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) (A₀ : SSet.{u})) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact weakEquivalence_of_precomp_of_fac hFac
  have hWeakLeftLeg : WeakEquivalence (simplicialJoinBifunctor.map (𝟙 (A₀ : SSet.{u}) ×ₘ A₀.ι)) := by
    have hFac : simplicialJoinBifunctor.map (𝟙 (A₀ : SSet.{u}) ×ₘ A₀.ι) ≫
        stdSimplex.isTerminalObj₀.from (simplicialJoin (A₀ : SSet.{u}) A) =
        stdSimplex.isTerminalObj₀.from (simplicialJoin (A₀ : SSet.{u}) (A₀ : SSet.{u})) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact weakEquivalence_of_postcomp_of_fac hFac
  let : IsCofibrant (simplicialJoin (A₀ : SSet.{u}) (A₀ : SSet.{u})) := isCofibrant_sset _
  let : IsCofibrant (simplicialJoin (A₀ : SSet.{u}) A) := isCofibrant_sset _
  let : Mono (simplicialJoinBifunctor.map (A₀.ι ×ₘ 𝟙 (A₀ : SSet.{u}))) :=
    simplicialJoin_map_mono A₀.ι (𝟙 _)
  let : Cofibration (simplicialJoinBifunctor.map (A₀.ι ×ₘ 𝟙 (A₀ : SSet.{u}))) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let : WeakEquivalence (C.lift (simplicialJoinBifunctor.map (𝟙 A ×ₘ A₀.ι)) le_sup_right) :=
    weakEquivalence_of_isPushout_of_cofibrant hPushC.flip
  have hWeakC : WeakEquivalence (stdSimplex.isTerminalObj₀.from (C : SSet.{u})) := by
    have hFac : C.lift (simplicialJoinBifunctor.map (𝟙 A ×ₘ A₀.ι)) le_sup_right ≫
        stdSimplex.isTerminalObj₀.from (C : SSet.{u}) =
        stdSimplex.isTerminalObj₀.from (simplicialJoin A (A₀ : SSet.{u})) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact weakEquivalence_of_precomp_of_fac hFac
  -- 2. `C.ι` is surjective in all degrees `< 2 * p + 1`.
  have hSurjC : ∀ d : ℕ, d < 2 * p + 1 → Function.Surjective (C.ι.app (op ⦋d⦌)) := by
    intro d hd z
    obtain ⟨⟨c, pair⟩, rfl⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv A A (op ⦋d⦌)).surjective z
    have hAugSurj : ∀ (K : AugmentedSimplexCategoryᵒᵖ),
        AugmentedSimplexCategory.vertexCount K.unop ≤ p →
        ∀ y : (LeanFormalizations.Quasicategories.terminalAugmentation.obj A).obj K,
          y ∈ Set.range
            ((LeanFormalizations.Quasicategories.terminalAugmentation.map A₀.ι).app K) := by
      rintro ⟨K⟩ hK y
      cases K with
      | star => exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
      | of r =>
        rcases r with ⟨m⟩
        have hm : m < p := by
          have hv : AugmentedSimplexCategory.vertexCount (WithInitial.of ⦋m⦌) = m + 1 := rfl
          change AugmentedSimplexCategory.vertexCount (WithInitial.of ⦋m⦌) ≤ p at hK
          omega
        let aConst : (A₀ : SSet.{u}) _⦋m⦌ :=
          ⟨constSimplex a₀ ⦋m⦌,
            ⟨(Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0),
              rfl⟩⟩
        exact ⟨aConst, (hA m hm).elim _ _⟩
    have hMem : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv A A (op ⦋d⦌) ⟨c, pair⟩ ∈
        C.obj (op ⦋d⦌) := by
      have hCut := LeanFormalizations.Quasicategories.joinCutObject_left
        (WithInitial.of ⦋d⦌) (c : Fin (d + 2))
      by_cases hc : c.val ≤ p
      · left
        have hMem' : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv A A (op ⦋d⦌) ⟨c, pair⟩ ∈
            Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (A₀.ι ×ₘ 𝟙 A)).app (op ⦋d⦌)) := by
          rw [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
          refine ⟨?_, ⟨pair.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩
          have h1 : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋d⦌) c).left.1 =
              op (AugmentedSimplexCategory.ofVertexCount c.val) := congrArg Prod.fst hCut
          have hv : AugmentedSimplexCategory.vertexCount
              (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋d⦌) c).left.1.unop ≤ p := by
            rw [congrArg Opposite.unop h1, Opposite.unop_op,
              AugmentedSimplexCategory.vertexCount_ofVertexCount]
            exact hc
          exact hAugSurj _ hv pair.1
        exact hMem'
      · right
        have hc' : d + 1 - c.val ≤ p := by omega
        have hMem' : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv A A (op ⦋d⦌) ⟨c, pair⟩ ∈
            Set.range ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 A ×ₘ A₀.ι)).app (op ⦋d⦌)) := by
          rw [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
          refine ⟨⟨pair.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩, ?_⟩
          have h2 : (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋d⦌) c).left.2 =
              op (AugmentedSimplexCategory.ofVertexCount (d + 1 - c.val)) := congrArg Prod.snd hCut
          have hv : AugmentedSimplexCategory.vertexCount
              (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋d⦌) c).left.2.unop ≤ p := by
            rw [congrArg Opposite.unop h2, Opposite.unop_op,
              AugmentedSimplexCategory.vertexCount_ofVertexCount]
            exact hc'
          exact hAugSurj _ hv pair.2
        exact hMem'
    exact ⟨⟨_, hMem⟩, rfl⟩
  -- 3. `T := moorePostnikovObj (2 * p) J'` is contractible: build a homotopy from `η` to `const t₀`.
  let T := moorePostnikovObj (2 * p) J'
  let η : J' ⟶ T := moorePostnikovProj (2 * p) J'
  let : Fibration (arrowEndpoints T) := fibration_arrowEndpoints T
  let ptA₀ : (Δ[0] : SSet.{u}) ⟶ (A₀ : SSet.{u}) := eA₀.hom
  let ptC : (Δ[0] : SSet.{u}) ⟶ (C : SSet.{u}) :=
    (simplicialJoinInl (A₀ : SSet.{u}) A |> (ptA₀ ≫ ·)) ≫
      C.lift (simplicialJoinBifunctor.map (A₀.ι ×ₘ 𝟙 A)) le_sup_left
  have hPtC_WE : WeakEquivalence ptC := by
    have hFac : ptC ≫ stdSimplex.isTerminalObj₀.from (C : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact weakEquivalence_of_postcomp_of_fac hFac
  let : Mono ptC := stdSimplex.isTerminalObj₀.mono_from ptC
  have hPtC_trivCof : trivialCofibrations SSet.{u} ptC :=
    ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff ptC).2 inferInstance),
      (weakEquivalence_iff ptC).1 hPtC_WE⟩
  let t₀ : T _⦋0⦌ := SSet.yonedaEquiv (ptC ≫ C.ι ≫ i ≫ η)
  let reflT₀ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj T :=
    MonoidalClosed.curry (SSet.const t₀)
  have hReflEndpoints : reflT₀ ≫ arrowEndpoints T =
      ptC ≫ lift (C.ι ≫ i ≫ η) (SSet.const t₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, arrowEndpoints, lift_fst, curry_arrowEndpoint, Category.assoc, lift_fst,
        SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      change T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t₀ = t₀
      rw [SimplexCategory.const_eq_id, op_id, T.map_id, ConcreteCategory.id_apply]
    · rw [Category.assoc, arrowEndpoints, lift_snd, curry_arrowEndpoint, Category.assoc, lift_snd,
        SSet.comp_const, SSet.comp_const]
  -- Lifting square 1: homotopy `hC` on `C`.
  let sqC : CommSq reflT₀ ptC (arrowEndpoints T) (lift (C.ι ≫ i ≫ η) (SSet.const t₀)) :=
    ⟨hReflEndpoints⟩
  obtain ⟨fillC⟩ := ((hasLiftingProperty_of_trivCof_fib hPtC_trivCof
    ((fibration_iff _).1 inferInstance)).sq_hasLift sqC).exists_lift
  -- Lifting square 2: extend `hC` across `C.ι` to `hJoin` on `A ⋆ A`.
  have hLiftC : HasLiftingProperty C.ι (arrowEndpoints T) :=
    hasLiftingProperty_of_mono_of_surjective_lt C.ι (arrowEndpoints T) (2 * p + 1) hSurjC
      (fun d hd ↦ hasLiftingProperty_boundary_arrowEndpoints_of_isHomotopyTruncated
        (isHomotopyTruncated_moorePostnikovObj (2 * p) J') hd)
  let sqJoin : CommSq fillC.l C.ι (arrowEndpoints T) (lift (i ≫ η) (SSet.const t₀)) := ⟨by
    rw [fillC.fac_right]
    apply CartesianMonoidalCategory.hom_ext <;> simp⟩
  obtain ⟨fillJoin⟩ := (hLiftC.sq_hasLift sqJoin).exists_lift
  -- Lifting square 3: extend `hJoin` across trivial cofibration `i : A ⋆ A ⟶ J'` to `H` on `J'`.
  let sqJ' : CommSq fillJoin.l i (arrowEndpoints T) (lift η (SSet.const t₀)) := ⟨by
    rw [fillJoin.fac_right]
    apply CartesianMonoidalCategory.hom_ext <;> simp⟩
  obtain ⟨fillH⟩ := ((hasLiftingProperty_of_trivCof_fib fac.hi
    ((fibration_iff _).1 inferInstance)).sq_hasLift sqJ').exists_lift
  -- Uncurry `fillH.l` to a simplicial homotopy `H' : J' ⊗ Δ[1] ⟶ T` from `η` to `const t₀`.
  let H' : J' ⊗ (Δ[1] : SSet.{u}) ⟶ T := (β_ J' (Δ[1] : SSet.{u})).hom ≫ uncurry fillH.l
  have hH'₀ : SSet.ι₀ ≫ H' = η := by
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    simpa [arrowEndpoints] using congrArg (· ≫ fst T T) fillH.fac_right
  have hH'₁ : SSet.ι₁ ≫ H' = SSet.const t₀ := by
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    simpa [arrowEndpoints] using congrArg (· ≫ snd T T) fillH.fac_right
  -- Deduce that `T ⟶ Δ[0]` lifts against `(∂Δ[d]).ι` for all `d ≤ 2 * p + 1`.
  have hLiftT : ∀ d : ℕ, d ≤ 2 * p + 1 →
      HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from T) := by
    intro d hd
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hDim : (∂Δ[d] : SSet.{u}).HasDimensionLE (2 * p) := by
      cases d with
      | zero =>
        refine ⟨fun m _ ↦ ?_⟩
        ext x; have hbot : x.1 ∈ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).obj _ :=
          SSet.boundary_zero ▸ x.2
        exact False.elim hbot
      | succ d' =>
        exact SSet.hasDimensionLT_of_le (∂Δ[d' + 1] : SSet.{u}) (d' + 1) (2 * p + 1) hd
    have hLiftη : HasLiftingProperty (initial.to (∂Δ[d] : SSet.{u})) η :=
      hasLiftingProperty_of_mono_of_hasDimensionLE η (2 * p)
        (fun m hm ↦ hasLiftingProperty_boundary_moorePostnikovProj (2 * p) J' (by omega))
        (initial.to _)
    obtain ⟨fillA⟩ := (hLiftη.sq_hasLift
      (⟨initialIsInitial.hom_ext _ _⟩ : CommSq (initial.to J') (initial.to _) η a)).exists_lift
    have ha' : fillA.l ≫ η = a := fillA.fac_right
    obtain ⟨w, hw⟩ := exists_boundary_extension_of_homotopic
      ((fillA.l ▷ (Δ[1] : SSet.{u})) ≫ H')
      (by rw [SSet.ι₀_comp_assoc, hH'₀, ha'])
      (by rw [SSet.ι₁_comp_assoc, hH'₁, SSet.comp_const])
      (w' := SSet.const t₀) (by rw [SSet.comp_const])
    exact CommSq.HasLift.mk' ⟨w, hw, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  -- Compose `η` and `stdSimplex.isTerminalObj₀.from T` to conclude for `J'`.
  intro d hd
  have hComp : stdSimplex.isTerminalObj₀.from J' = η ≫ stdSimplex.isTerminalObj₀.from T :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hComp]
  let : HasLiftingProperty (SSet.boundary.{u} d).ι η :=
    hasLiftingProperty_boundary_moorePostnikovProj (2 * p) J' hd
  let : HasLiftingProperty (SSet.boundary.{u} d).ι (stdSimplex.isTerminalObj₀.from T) :=
    hLiftT d hd
  infer_instance

/-- The source evaluation `arrowEndpoint K 0 : (ihom Δ[1]).obj K ⟶ K` is a trivial Kan fibration
for any Kan complex `K`. -/
private theorem trivialKanFibrations_arrowEndpoint_zero (K : SSet.{u}) [K.KanComplex] :
    trivialKanFibrations (arrowEndpoint K 0) := by
  rw [trivialKanFibrations_iff]
  intro d
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i := (SSet.boundary.{u} d).ι
  let j := stdSimplex.δ.{u} (n := 0) (1 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hAnP : anodyneExtensions P.ι := SSet.anodyneExtensions_pushoutObjObjι P zero_anodyne_local
  have hComm : (i ▷ (Δ[0] : SSet.{u})) ≫ (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ b) =
      ((∂Δ[d] : SSet.{u}) ◁ j) ≫ ((β_ (∂Δ[d] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ uncurry a) := by
    rw [← Category.assoc, whiskerRight_fst, Category.assoc, ← sq.w, whiskerLeft_δ_one_local,
      Category.assoc, ← Category.assoc SSet.ι₀, ι₀_braiding_eq_leftCylinderEndpoint,
      ← curry_arrowEndpoint, curry_uncurry]
  let base : P.pt ⟶ K := P.isPushout.desc
    (fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ b)
    ((β_ (∂Δ[d] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ uncurry a) hComm
  have hsq : CommSq base P.ι (stdSimplex.isTerminalObj₀.from K)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hFib := (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_toPoint_of_kan K)
  obtain ⟨fill⟩ := ((hAnP _ hFib).sq_hasLift hsq).exists_lift
  refine CommSq.HasLift.mk'
    ⟨MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[d] : SSet.{u})).hom ≫ fill.l), ?_, ?_⟩
  · have hUnc : uncurry (i ≫ MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[d] : SSet.{u})).hom ≫
        fill.l)) = uncurry a := by
      rw [uncurry_natural_left, uncurry_curry]
      have hR : P.inr ≫ P.ι = i ▷ (Δ[1] : SSet.{u}) := P.inr_ι
      have hDesc : P.inr ≫ base =
          (β_ (∂Δ[d] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ uncurry a := P.isPushout.inr_desc _ _ _
      have hBr : ((Δ[1] : SSet.{u}) ◁ i) ≫ (β_ (Δ[1] : SSet.{u}) (Δ[d] : SSet.{u})).hom =
          (β_ (Δ[1] : SSet.{u}) (∂Δ[d] : SSet.{u})).hom ≫ (i ▷ (Δ[1] : SSet.{u})) :=
        (BraidedCategory.braiding_naturality_right (Δ[1] : SSet.{u}) i).symm
      rw [← Category.assoc, hBr, Category.assoc, ← hR, Category.assoc, fill.fac_left, hDesc,
        ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    simpa only [curry_uncurry] using congrArg MonoidalClosed.curry hUnc
  · rw [curry_arrowEndpoint, ← Category.assoc, ← ι₀_braiding_eq_leftCylinderEndpoint,
      Category.assoc SSet.ι₀, SymmetricCategory.symmetry, Category.comp_id]
    have hL : P.inl ≫ P.ι = (Δ[d] : SSet.{u}) ◁ j := P.inl_ι
    have hDescL : P.inl ≫ base = fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ b :=
      P.isPushout.inl_desc _ _ _
    have hEq : fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₀ ≫ fill.l =
        fst (Δ[d] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ b := by
      rw [← Category.assoc, ← whiskerLeft_δ_one_local, ← hL, Category.assoc, fill.fac_left, hDescL]
    let e : (Δ[d] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    simpa only [← Category.assoc, show e ≫ fst _ _ = 𝟙 _ from lift_fst _ _, Category.id_comp]
      using congrArg (e ≫ ·) hEq

/-- The based path space `fixedSourceArrows x` of a Kan complex `K` has a trivial Kan fibration
to `Δ[0]`. -/
private theorem trivialKanFibrations_fixedSourceArrows_from {K : SSet.{u}} [K.KanComplex]
    (x : K _⦋0⦌) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (fixedSourceArrows x)) := by
  rw [trivialKanFibrations_iff]
  intro d
  have hEv0 := (trivialKanFibrations_iff _).1 (trivialKanFibrations_arrowEndpoint_zero K) d
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq' : CommSq (a ≫ fixedSourceArrowsInclusion x) (SSet.boundary d).ι (arrowEndpoint K 0)
      (SSet.const x) := ⟨by
    have hCond : fixedSourceArrowsInclusion x ≫ arrowEndpoint K 0 = SSet.const x := by
      have h1 := pullback.condition (f := arrowEndpoint K 0) (g := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K))
      exact h1.trans (SSet.comp_const _ _)
    rw [Category.assoc, hCond, SSet.comp_const, SSet.comp_const]⟩
  obtain ⟨fill⟩ := (hEv0.sq_hasLift sq').exists_lift
  let w : (Δ[d] : SSet.{u}) ⟶ fixedSourceArrows x :=
    pullback.lift fill.l (stdSimplex.isTerminalObj₀.from _)
      (by rw [fill.fac_right, SSet.comp_const])
  refine CommSq.HasLift.mk' ⟨w, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply (fixedSourceArrowsHomEquiv x).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_uncurry, fixedSourceArrowsHomEquiv_uncurry, Category.assoc]
  have hW : w ≫ fixedSourceArrowsInclusion x = fill.l := pullback.lift_fst _ _ _
  rw [hW, fill.fac_left]

/-- The target evaluation `fixedSourceArrowsTarget x : fixedSourceArrows x ⟶ K` of a Kan complex
is a Kan fibration. -/
private theorem fibration_fixedSourceArrowsTarget {K : SSet.{u}} [K.KanComplex] (x : K _⦋0⦌) :
    Fibration (fixedSourceArrowsTarget x) := by
  let : Fibration (arrowEndpoints K) := fibration_arrowEndpoints K
  exact (fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback
    (isPullback_fixedSourceArrowsTarget x) ((fibration_iff _).1 inferInstance))

/-- If `E` has a unique simplex in every degree `< k`, then its based loop space
`cylinderMappingFiber e₀ e₀` has a unique simplex in every degree `< k - 1`. -/
private theorem subsingleton_cylinderMappingFiber_of_lt {k : ℕ} {E : SSet.{u}} (e₀ : E _⦋0⦌)
    (hE : ∀ r : ℕ, r < k → Subsingleton (E _⦋r⦌))
    {d : ℕ} (hd : d + 1 < k) :
    Subsingleton ((cylinderMappingFiber e₀ e₀) _⦋d⦌) := by
  refine ⟨fun σ τ ↦ ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  apply (cylinderMappingFiberHomEquiv e₀ e₀).injective
  apply Subtype.ext
  have hConst (f : (Δ[1] : SSet.{u}) ⊗ (Δ[d] : SSet.{u}) ⟶ E) : f = SSet.const e₀ := by
    let : (Δ[d] : SSet.{u}).HasDimensionLT (d + 1) := inferInstance
    let : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).HasDimensionLE (d + 1) :=
      hasDimensionLE_tensor_interval (Nat.succ_le_succ (Nat.zero_le d))
    apply SSet.hom_ext
    rintro ⟨m⟩
    apply ConcreteCategory.hom_ext
    intro x
    let g : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E := (β_ _ _).hom ≫ f
    let x' : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op m) := (x.2, x.1)
    obtain ⟨r, α, _, y, hy⟩ := ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).exists_nonDegenerate x'
    have hr : r ≤ d + 1 := by
      by_contra hgt
      have hDeg := SSet.HasDimensionLT.degenerate_eq_top
        (X := ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) (d := d + 2) (n := r) (by omega)
      have hMem : y.1 ∈ ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).degenerate r := by
        rw [hDeg]; trivial
      exact y.2 hMem
    have hYr : g.app (op ⦋r⦌) y.1 = constSimplex e₀ ⦋r⦌ :=
      (hE r (by omega)).elim _ _
    have hNat := ConcreteCategory.congr_hom (g.naturality α.op) y.1
    change f.app (op m) x = constSimplex e₀ m
    have hx : f.app (op m) x = g.app (op m) x' := rfl
    rw [hx, hy]
    change ((((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map α.op ≫ g.app (op m)) y.1) = _
    rw [hNat]
    change E.map α.op (g.app (op ⦋r⦌) y.1) = constSimplex e₀ m
    rw [hYr, map_constSimplex]
  exact (hConst _).trans (hConst _).symm

end JoinConnectivity

end

end HigherToposTheory
