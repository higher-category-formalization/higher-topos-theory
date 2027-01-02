module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.Cofinality
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Cofinality into a Kan complex coincides with weak homotopy equivalence

This module formalizes
[HTT Corollary 4.1.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248)
(April 9, 2017, printed p. 230, PDF p. 248) and its immediate consequences:

- **HTT Corollary 4.1.2.6** (`isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex`):
  for any Kan complex `S` and any simplicial map `p : X ⟶ S`, `IsCofinal p` holds if and only if
  `p` is a weak homotopy equivalence (`simplicialGeometricWeakEquivalences p`).
  The forward implication is `simplicialGeometricWeakEquivalences_of_isCofinal` (HTT Proposition
  4.1.1.3(3), already formalized in `HigherToposTheory.Chapter4.QuillenTheoremA`).
  - *Proof route*: Rather than passing through the contravariant model structure (Proposition
    4.1.2.5 and Proposition 3.1.5.7), we factor `p = i ≫ q` into a right anodyne map `i` and a
    right fibration `q`. Since `S` is a Kan complex, `q` is a Kan fibration between Kan complexes
    (HTT Lemma 2.1.3.3), and a geometric weak homotopy equivalence by right cancellation, hence a
    trivial Kan fibration (`rlp_monomorphisms_of_simplicialGeometricWeakEquivalences`). Corollary
    4.1.1.12 then yields `IsCofinal p`.
- **Dual cofinality (`op`) into a Kan complex** (`isCofinal_op_iff_simplicialGeometricWeakEquivalences_of_kanComplex`
  and `isLeftCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex`): for any Kan complex
  `S`, `IsCofinal (SSet.opFunctor.map p)` (equivalently `IsLeftCofinal p`) holds if and only if
  `simplicialGeometricWeakEquivalences p`.
- **Weak contractibility = cofinality to a point** (`isCofinal_terminal_iff_isWeaklyContractible`
  and `isLeftCofinal_terminal_iff_isWeaklyContractible`): for any simplicial set `X`,
  `X ⟶ Δ[0]` is cofinal (and left-cofinal) iff `IsWeaklyContractible X`.
- **Monomorphisms into a Kan complex**: for a monomorphism `p : X ⟶ S` into a Kan complex `S`,
  `IsRightAnodyne p`, `IsLeftAnodyne p`, `SSet.anodyneExtensions p`, and
  `simplicialGeometricWeakEquivalences p` are all equivalent.
- **Constant colimit and limit diagrams over weakly contractible shapes**
  (`isColimitDiagram_const_of_isWeaklyContractible`, `isLimitCone_const_of_isWeaklyContractible`,
  `isInfinityLimit_const_of_isWeaklyContractible`):
  for any ∞-category `C`, weakly contractible simplicial set `K`, and vertex `x : C _⦋0⦌`, the
  constant right cone `K ⋆ Δ[0] ⟶ C` at `x` is a colimit diagram and the constant left cone
  `Δ[0] ⋆ K ⟶ C` at `x` is a limit cone (and ∞-limit).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
  (IsLeftCofinal rightAnodyneExtensions rightFibrations leftAnodyneExtensions leftFibrations
   rightAnodyneExtensions_le_anodyneExtensions leftAnodyneExtensions_le_anodyneExtensions
   fibration_of_rightFibrations_of_kanComplex fibration_of_leftFibrations_of_kanComplex
   hasSimplicialHomotopyInverse_of_rlp_monomorphisms
   isLeftCofinal_of_leftAnodyne isLeftCofinal_of_rlp_monomorphisms
   isLeftCofinal_comp_iff_of_leftAnodyne isLeftCofinal_iff_rlp_leftFactor
   pointUndercategoryIdentity isInitial_pointUndercategoryIdentity
   pointOvercategoryIdentity isFinal_pointOvercategoryIdentity)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Helper: geometric weak equivalences from right/left anodyne maps and trivial fibrations -/

private theorem simplicialGeometricWeakEquivalences_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : simplicialGeometricWeakEquivalences f) (hg : simplicialGeometricWeakEquivalences g) :
    simplicialGeometricWeakEquivalences (f ≫ g) := by
  change IsWeakHomotopyEquivalence (toTop.map (f ≫ g)).hom
  rw [toTop.map_comp, TopCat.hom_comp]
  exact IsWeakHomotopyEquivalence.comp hg hf

private theorem simplicialGeometricWeakEquivalences_of_left_comp {X Y Z : SSet.{u}}
    {i : X ⟶ Y} {q : Y ⟶ Z}
    (hi : simplicialGeometricWeakEquivalences i)
    (hiq : simplicialGeometricWeakEquivalences (i ≫ q)) :
    simplicialGeometricWeakEquivalences q := by
  have e : (toTop.map q).hom.comp (toTop.map i).hom = (toTop.map (i ≫ q)).hom := by
    rw [toTop.map_comp, TopCat.hom_comp]
  change IsWeakHomotopyEquivalence (toTop.map q).hom
  rw [← IsWeakHomotopyEquivalence.comp_right_iff hi, e]
  exact hiq

private theorem trivialKanFibrations_op_of_trivialKanFibrations {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : trivialKanFibrations g) : trivialKanFibrations (SSet.opFunctor.map g) := by
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hg ⊢
  exact (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff g).2 hg

private theorem isRightAnodyne_op_of_isLeftAnodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsLeftAnodyne i) : IsRightAnodyne (SSet.opFunctor.map i) :=
  (isLeftAnodyne_iff_op_isRightAnodyne i).1 hi

private theorem isLeftCofinal_iff_isCofinal_op {X S : SSet.{u}} (p : X ⟶ S) :
    IsLeftCofinal p ↔ IsCofinal (SSet.opFunctor.map p) := by
  constructor
  · intro hp
    let F := factorizationData leftAnodyneExtensions leftFibrations p
    have htriv : trivialKanFibrations F.p := by
      rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
      exact (isLeftCofinal_iff_rlp_leftFactor p F).1 hp
    have hi : IsRightAnodyne (SSet.opFunctor.map F.i) :=
      isRightAnodyne_op_of_isLeftAnodyne ((isLeftAnodyne_iff_leftAnodyneExtensions F.i).2 F.hi)
    have htriv' : trivialKanFibrations (SSet.opFunctor.map F.p) :=
      trivialKanFibrations_op_of_trivialKanFibrations htriv
    rw [isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations]
    exact ⟨F.Z.op, SSet.opFunctor.map F.i, SSet.opFunctor.map F.p, hi, htriv', by
      rw [← Functor.map_comp, F.fac]⟩
  · intro hp
    obtain ⟨Y, i, g, hi, hg, hfac⟩ :=
      (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations (SSet.opFunctor.map p)).1 hp
    let eX : X ≅ X.op.op := (SSet.opFunctorCompOpFunctorIso.app X).symm
    let eS : S ≅ S.op.op := (SSet.opFunctorCompOpFunctorIso.app S).symm
    have hp_fac : (eX.hom ≫ SSet.opFunctor.map i) ≫ (SSet.opFunctor.map g ≫ eS.inv) = p := by
      rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map i), ← Functor.map_comp, hfac]
      change SSet.opFunctorCompOpFunctorIso.inv.app X ≫
        (SSet.opFunctor ⋙ SSet.opFunctor).map p ≫ SSet.opFunctorCompOpFunctorIso.hom.app S = p
      rw [SSet.opFunctorCompOpFunctorIso.hom.naturality p]
      change (SSet.opFunctorCompOpFunctorIso.app X).inv ≫
        (SSet.opFunctorCompOpFunctorIso.app X).hom ≫ p = p
      rw [Iso.inv_hom_id_assoc]
    have hi' : leftAnodyneExtensions (eX.hom ≫ SSet.opFunctor.map i) :=
      leftFibrations.llp.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 (isLeftAnodyne_op_of_isRightAnodyne hi))
    have hg' : (monomorphisms SSet.{u}).rlp (SSet.opFunctor.map g ≫ eS.inv) := by
      have hg1 : (monomorphisms SSet.{u}).rlp (SSet.opFunctor.map g) := by
        rw [SSet.rlp_monomorphisms]
        exact trivialKanFibrations_op_of_trivialKanFibrations hg
      exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hg1 (MorphismProperty.of_isIso _ _)
    rw [← hp_fac]
    exact (isLeftCofinal_comp_iff_of_leftAnodyne hi' _).2 (isLeftCofinal_of_rlp_monomorphisms hg')

/-! ### HTT Corollary 4.1.2.6 -/

/-- **HTT Corollary 4.1.2.6 (April 9, 2017, printed p. 230, PDF p. 248).**
Let `p : X ⟶ S` be a map of simplicial sets where `S` is a Kan complex. Then `p` is cofinal if
and only if `p` is a weak homotopy equivalence (`simplicialGeometricWeakEquivalences p`). -/
theorem isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex {X S : SSet.{u}}
    [S.KanComplex] (p : X ⟶ S) :
    IsCofinal p ↔ simplicialGeometricWeakEquivalences p := by
  refine ⟨simplicialGeometricWeakEquivalences_of_isCofinal, fun hp ↦ ?_⟩
  let F := factorizationData rightAnodyneExtensions rightFibrations p
  have hi : IsRightAnodyne F.i := (isRightAnodyne_iff_rightAnodyneExtensions F.i).2 F.hi
  have hi_weq : simplicialGeometricWeakEquivalences F.i :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ F.hi)
  have hq_weq : simplicialGeometricWeakEquivalences F.p :=
    simplicialGeometricWeakEquivalences_of_left_comp hi_weq (F.fac.symm ▸ hp)
  have hq_fib : Fibration F.p := fibration_of_rightFibrations_of_kanComplex F.p F.hp
  have hZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hq_triv : trivialKanFibrations F.p := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hq_weq
  exact (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations p).2
    ⟨F.Z, F.i, F.p, hi, hq_triv, F.fac⟩

/-- Dual of HTT Corollary 4.1.2.6 (left cofinality): a map `p : X ⟶ S` into a Kan complex `S` is
left-cofinal if and only if it is a weak homotopy equivalence. -/
theorem isLeftCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex {X S : SSet.{u}}
    [S.KanComplex] (p : X ⟶ S) :
    IsLeftCofinal p ↔ simplicialGeometricWeakEquivalences p := by
  constructor
  · intro hp
    let F := factorizationData leftAnodyneExtensions leftFibrations p
    have htriv : trivialKanFibrations F.p := by
      rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
      exact (isLeftCofinal_iff_rlp_leftFactor p F).1 hp
    rw [← F.fac]
    exact simplicialGeometricWeakEquivalences_comp
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (leftAnodyneExtensions_le_anodyneExtensions _ F.hi))
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations htriv)
  · intro hp
    let F := factorizationData leftAnodyneExtensions leftFibrations p
    have hi_weq : simplicialGeometricWeakEquivalences F.i :=
      simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (leftAnodyneExtensions_le_anodyneExtensions _ F.hi)
    have hq_weq : simplicialGeometricWeakEquivalences F.p :=
      simplicialGeometricWeakEquivalences_of_left_comp hi_weq (F.fac.symm ▸ hp)
    have hq_fib : Fibration F.p := fibration_of_leftFibrations_of_kanComplex F.p F.hp
    have hZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
    have hq_rlp : (monomorphisms SSet.{u}).rlp F.p :=
      rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hq_weq
    rw [← F.fac]
    exact (isLeftCofinal_comp_iff_of_leftAnodyne F.hi F.p).2
      (isLeftCofinal_of_rlp_monomorphisms hq_rlp)

/-- Dual of HTT Corollary 4.1.2.6 in terms of `SSet.opFunctor`: for a Kan complex `S`,
`SSet.opFunctor.map p` is cofinal iff `p` is a weak homotopy equivalence. -/
theorem isCofinal_op_iff_simplicialGeometricWeakEquivalences_of_kanComplex {X S : SSet.{u}}
    [S.KanComplex] (p : X ⟶ S) :
    IsCofinal (SSet.opFunctor.map p) ↔ simplicialGeometricWeakEquivalences p :=
  (isLeftCofinal_iff_isCofinal_op p).symm.trans
    (isLeftCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex p)

/-! ### Immediate consequences: weak contractibility and anodyne maps into Kan complexes -/

/-- A simplicial set `X` is weakly contractible if and only if `X ⟶ Δ[0]` is cofinal. -/
theorem isCofinal_terminal_iff_isWeaklyContractible (X : SSet.{u}) :
    IsCofinal (SSet.stdSimplex.isTerminalObj₀.from X) ↔ IsWeaklyContractible X := by
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex _

/-- A simplicial set `X` is weakly contractible if and only if `X ⟶ Δ[0]` is left-cofinal. -/
theorem isLeftCofinal_terminal_iff_isWeaklyContractible (X : SSet.{u}) :
    IsLeftCofinal (SSet.stdSimplex.isTerminalObj₀.from X) ↔ IsWeaklyContractible X := by
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact isLeftCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex _

/-- For a monomorphism `p : X ⟶ S` into a Kan complex `S`, `p` is right anodyne if and only if
`p` is a weak homotopy equivalence. -/
theorem isRightAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex
    {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) [Mono p] :
    IsRightAnodyne p ↔ simplicialGeometricWeakEquivalences p :=
  (isCofinal_iff_isRightAnodyne_of_mono p).symm.trans
    (isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex p)

/-- For a monomorphism `p : X ⟶ S` into a Kan complex `S`, `p` is left anodyne if and only if
`p` is a weak homotopy equivalence. -/
theorem isLeftAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex
    {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) [Mono p] :
    IsLeftAnodyne p ↔ simplicialGeometricWeakEquivalences p := by
  constructor
  · intro hp
    exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _
        ((isLeftAnodyne_iff_leftAnodyneExtensions p).1 hp))
  · intro hp
    let F := factorizationData leftAnodyneExtensions leftFibrations p
    have hi_weq : simplicialGeometricWeakEquivalences F.i :=
      simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (leftAnodyneExtensions_le_anodyneExtensions _ F.hi)
    have hq_weq : simplicialGeometricWeakEquivalences F.p :=
      simplicialGeometricWeakEquivalences_of_left_comp hi_weq (F.fac.symm ▸ hp)
    have hq_fib : Fibration F.p := fibration_of_leftFibrations_of_kanComplex F.p F.hp
    have hZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
    have hq_rlp : (monomorphisms SSet.{u}).rlp F.p :=
      rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hq_weq
    have hsq : CommSq F.i p F.p (𝟙 S) := ⟨by rw [F.fac, Category.comp_id]⟩
    have := hq_rlp p (monomorphisms.infer_property p)
    have hret : RetractArrow p F.i :=
      { i := Arrow.homMk (𝟙 X) hsq.lift (by simp [hsq.fac_left])
        r := Arrow.homMk (𝟙 X) F.p (by simp [F.fac])
        retract := CommaMorphism.ext (by simp) (by simp [hsq.fac_right]) }
    rw [isLeftAnodyne_iff_leftAnodyneExtensions]
    exact leftFibrations.llp.of_retract hret F.hi

/-- For a monomorphism `p : X ⟶ S` into a Kan complex `S`, `p` is Kan anodyne if and only if
`p` is a weak homotopy equivalence. -/
theorem anodyneExtensions_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex
    {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) [Mono p] :
    SSet.anodyneExtensions p ↔ simplicialGeometricWeakEquivalences p :=
  ⟨simplicialGeometricWeakEquivalences_of_anodyneExtensions, fun hp ↦
    rightAnodyneExtensions_le_anodyneExtensions _
      ((isRightAnodyne_iff_rightAnodyneExtensions p).1
        ((isRightAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex p).2 hp))⟩

/-- Into a Kan complex `S`, right anodyne, left anodyne, and Kan anodyne maps coincide. -/
theorem isRightAnodyne_iff_anodyneExtensions_of_kanComplex {X S : SSet.{u}} [S.KanComplex]
    (p : X ⟶ S) : IsRightAnodyne p ↔ SSet.anodyneExtensions p :=
  ⟨fun h ↦ rightAnodyneExtensions_le_anodyneExtensions _
      ((isRightAnodyne_iff_rightAnodyneExtensions p).1 h),
   fun h ↦ by
    have : Mono p := anodyneExtensions_le_monomorphisms _ h
    exact (isRightAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex p).2
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions h)⟩

theorem isLeftAnodyne_iff_anodyneExtensions_of_kanComplex {X S : SSet.{u}} [S.KanComplex]
    (p : X ⟶ S) : IsLeftAnodyne p ↔ SSet.anodyneExtensions p :=
  ⟨fun h ↦ leftAnodyneExtensions_le_anodyneExtensions _
      ((isLeftAnodyne_iff_leftAnodyneExtensions p).1 h),
   fun h ↦ by
    have : Mono p := anodyneExtensions_le_monomorphisms _ h
    exact (isLeftAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex p).2
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions h)⟩

/-! ### Constant colimit and limit diagrams over weakly contractible shapes -/

/-- For any ∞-category `C`, any weakly contractible simplicial set `K`, and any object `x : C _⦋0⦌`,
the constant right cone `SSet.const x : K ⋆ Δ[0] ⟶ C` is a colimit diagram. -/
theorem isColimitDiagram_const_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (x : C _⦋0⦌) :
    IsColimitDiagram (SSet.const x : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) := by
  let t : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  have ht : IsCofinal t := (isCofinal_terminal_iff_isWeaklyContractible K).2 hK
  let p₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let c₀ : (simplicialUndercategory p₀) _⦋0⦌ := pointUndercategoryIdentity x
  have hc₀_init : IsInfinityColimit p₀ c₀ := isInitial_pointUndercategoryIdentity x
  have hrest_init := (ht.isInitial_simplicialUndercategoryRestrict_iff p₀ c₀).1 hc₀_init
  let c : (simplicialUndercategory (t ≫ p₀)) _⦋0⦌ :=
    (simplicialUndercategoryChange (r := t ≫ p₀) p₀ t (𝟙 C) (by simp)).app (op ⦋0⦌) c₀
  have hc_eq : c = (simplicialUndercategoryVertexEquiv (t ≫ p₀)).symm
      ⟨SSet.const x, by rw [SSet.comp_const, SSet.comp_const]⟩ := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (simplicialUndercategoryHomEquiv (t ≫ p₀) Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have hcomp : SSet.yonedaEquiv.symm c =
        SSet.yonedaEquiv.symm c₀ ≫
          simplicialUndercategoryChange (r := t ≫ p₀) p₀ t (𝟙 C) (by simp) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, simplicialUndercategoryHomEquiv_change, Category.comp_id]
    have hc₀_val : (simplicialUndercategoryHomEquiv p₀ Δ[0] (SSet.yonedaEquiv.symm c₀)).val =
        SSet.const x := by
      rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
      change (pointUndercategoryIdentity x).right = SSet.const x
      have hop := LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_right
        x (op ⦋0⦌) (SSet.opObjEquiv.symm (pointUndercategoryIdentity x))
      rw [LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_identity,
        LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right,
        Equiv.apply_symm_apply] at hop
      let e₁ := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((Iso.refl (Δ[0] : SSet.{u})).prod (SSet.stdSimplex.opIso ⦋0⦌).symm)
      let e₂ := (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Δ[0] ⦋0⦌).symm
      have h1 : e₂.hom ≫ SSet.opFunctor.map (pointUndercategoryIdentity x).right =
          SSet.const (SSet.opObjEquiv.symm x) := by
        have h := congrArg (e₁.inv ≫ ·) hop.symm
        dsimp only [Opposite.unop_op] at h
        change e₁.inv ≫ e₁.hom ≫ e₂.hom ≫
            SSet.opFunctor.map (pointUndercategoryIdentity x).right =
          e₁.inv ≫ SSet.const (SSet.opObjEquiv.symm x) at h
        rwa [Iso.inv_hom_id_assoc, SSet.comp_const] at h
      have hop_map : SSet.opFunctor.map (pointUndercategoryIdentity x).right =
          SSet.opFunctor.map (SSet.const x) := by
        have h := congrArg (e₂.inv ≫ ·) h1
        rw [Iso.inv_hom_id_assoc, SSet.comp_const] at h
        exact h.trans (by ext d s; rfl)
      let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
      exact SSet.opFunctor.map_injective hop_map
    rw [hc₀_val, SSet.comp_const]
  have hcolim_val : (simplicialUndercategoryVertexEquiv (t ≫ p₀) c).val = SSet.const x := by
    rw [hc_eq, Equiv.apply_symm_apply]
  have hcolim : IsColimitDiagram (simplicialUndercategoryVertexEquiv (t ≫ p₀) c).val :=
    (isInfinityColimit_iff_isColimitDiagram (t ≫ p₀) c).1 hrest_init
  rwa [hcolim_val] at hcolim

/-- Dual: for any ∞-category `C`, any weakly contractible simplicial set `K`, and any object
`x : C _⦋0⦌`, the constant left cone `SSet.const x : Δ[0] ⋆ K ⟶ C` is a limit cone for the
constant diagram `SSet.const x : K ⟶ C`. -/
theorem isLimitCone_const_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsLimitCone (SSet.const x : K ⟶ C)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const x : K ⟶ C) ⦋0⦌).symm
        ⟨SSet.const x, SSet.comp_const _ _⟩) := by
  let t : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  have ht : IsLeftCofinal t := (isLeftCofinal_terminal_iff_isWeaklyContractible K).2 hK
  let p₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  have hlim₀ : LeanFormalizations.Quasicategories.IsLimitCone p₀ (pointOvercategoryIdentity x) :=
    isFinal_pointOvercategoryIdentity x
  have hlim_shared : LeanFormalizations.Quasicategories.IsLimitCone (t ≫ p₀)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict t p₀).app (op ⦋0⦌)
        (pointOvercategoryIdentity x)) :=
    (ht.isLimitCone_iff p₀ (pointOvercategoryIdentity x)).1 hlim₀
  have hp_eq : t ≫ p₀ = SSet.const x := SSet.comp_const t x
  have hlim_to : LeanFormalizations.Quasicategories.IsLimitCone (SSet.const x : K ⟶ C)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo t hp_eq).app (op ⦋0⦌)
        (pointOvercategoryIdentity x)) := by
    have hiso := LeanFormalizations.Quasicategories.IsFinal.map_iso hlim_shared
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hp_eq))
    exact hiso
  have hcone_eq :
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo t hp_eq).app (op ⦋0⦌)
        (pointOvercategoryIdentity x) =
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const x : K ⟶ C) ⦋0⦌).symm
        ⟨SSet.const x, SSet.comp_const _ _⟩ := by
    apply Under.UnderMorphism.ext
    rw [LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_app_right,
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right]
    exact SSet.comp_const (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ t)) x
  rwa [hcone_eq] at hlim_to

/-- Book-overcategory form of `isLimitCone_const_of_isWeaklyContractible`: the constant left cone
viewed as a vertex of `simplicialOvercategory (SSet.const x)` is an ∞-limit of `SSet.const x`. -/
theorem isInfinityLimit_const_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (x : C _⦋0⦌) :
    IsInfinityLimit (SSet.const x : K ⟶ C)
      ((simplicialOvercategoryIsoShared (SSet.const x : K ⟶ C)).inv.app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
            (SSet.const x : K ⟶ C) ⦋0⦌).symm
          ⟨SSet.const x, SSet.comp_const _ _⟩)) := by
  rw [isInfinityLimit_iff_isLimitCone]
  have heq :
      (simplicialOvercategoryIsoShared (SSet.const x : K ⟶ C)).hom.app (op ⦋0⦌)
        ((simplicialOvercategoryIsoShared (SSet.const x : K ⟶ C)).inv.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
              (SSet.const x : K ⟶ C) ⦋0⦌).symm
            ⟨SSet.const x, SSet.comp_const _ _⟩)) =
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const x : K ⟶ C) ⦋0⦌).symm
        ⟨SSet.const x, SSet.comp_const _ _⟩ :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryIsoShared (SSet.const x : K ⟶ C)).inv_hom_id
        (op ⦋0⦌)) _
  rw [heq]
  exact isLimitCone_const_of_isWeaklyContractible hK x

end

end HigherToposTheory
