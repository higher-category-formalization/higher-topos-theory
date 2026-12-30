module

public import HigherToposTheory.Chapter7.HeytingVanishing
public import HigherToposTheory.Chapter7.NisnevichDistinguishedSquare
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# The Nisnevich Homotopy-Dimension Vanishing Theorem (HTT Remark 7.2.4.22)

This module proves the Nisnevich Kan-sheaf vanishing theorem on a Noetherian scheme `X` of finite
Krull dimension `≤ d`, adapting **HTT §7.2.4** (April 9, 2017,
[PDF p. 767](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767), printed p. 749;
cf. DAG XI Theorem 2.19 and SAG Theorem 3.7.7.1):

- **`IsNisnevichKanSheaf`**: a presheaf `F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}` of Kan complexes such that
  `F(⊥)` is weakly contractible and every Nisnevich distinguished square in `EtaleQc X` is sent to
  a homotopy Cartesian square (`IsHomotopyCartesian`).
- **`IsLocallyNisnevichConnective`**: pointwise Nisnevich-local `k`-connectivity on `EtaleQc X`
  (every boundary `∂Δ[r] ⟶ F(U)` with `r ≤ k` extends on an étale neighborhood lifting any chosen
  residue-field point `Spec(κ(x)) ⟶ U`).
- **`extend_mono_finite`**: any monomorphism `i : A ⟶ B` of finite simplicial sets of dimension
  `≤ k` extends on a single étale neighborhood lifting `Spec(κ(x))`.
- **`nisnevichFiberSheaf`**: stability of `IsNisnevichKanSheaf` and `IsLocallyNisnevichConnective`
  under taking relative fibers `relFiber (boundary m).ι`.
- **`exists_section_away_from_coheight`**: by induction on `c ≤ k + 1` (eliminating irreducible
  components of coheight `c - 1` using `NisnevichDistinguishedSquare.exists_local_nisnevichSquare_at_component`,
  `NisnevichDistinguishedSquare.shrink_nisnevichSquare_avoiding_closed`, `nisnevichFiberSheaf`, and
  `exists_vertex_sameComponent_of_isHomotopyCartesian`), every locally `k`-connective Nisnevich
  Kan sheaf admits a section away from a closed locus of coheight `≥ c`.
- **`nonempty_globalSections_of_locallyNisnevichConnective`** and
  **`nonempty_sections_of_locallyNisnevichConnective`**: if `topologicalKrullDim X ≤ d` and `F` is
  a locally `d`-connective Nisnevich Kan sheaf on `EtaleQc X`, then `F(U)` is nonempty for every
  `U ∈ EtaleQc X`.
- **`isKanConnective_sections_of_locallyNisnevichConnective`**: if `topologicalKrullDim X ≤ d` and
  `F` is locally `(k + d)`-connective, then `F(U)` is `k`-connective for every `U ∈ EtaleQc X`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open HigherToposTheory.NisnevichDistinguishedSquare
open HigherToposTheory.NisnevichEtalePointHeight
open HigherToposTheory.NisnevichGeometricCover
open HigherToposTheory.NisnevichSite
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.NisnevichHomotopyDimension

noncomputable section

/-! ### Section 1: Nisnevich Kan sheaves and local connectivity on `EtaleQc X` -/

/-- A presheaf `F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}` is a **Nisnevich Kan sheaf** if every value `F(U)`
is a Kan complex, `F(⊥)` is weakly contractible, and every Nisnevich distinguished square in
`EtaleQc X` is sent to a homotopy Cartesian square of Kan complexes. -/
structure IsNisnevichKanSheaf {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}) : Prop where
  kan : ∀ U : EtaleQc X, (F.obj (op U)).KanComplex
  empty_contractible : IsWeaklyContractible (F.obj (op (EtaleQc.bot X)))
  distinguished :
    ∀ {U W V : EtaleQc X} (j : W ⟶ U) (p : V ⟶ U),
      IsNisnevichDistinguished j.hom.left p.hom.left →
      letI := kan U
      letI := kan W
      letI := kan V
      letI := kan (EtaleQc.pb j p)
      IsHomotopyCartesian
        (F.map j.op) (F.map p.op)
        (F.map (EtaleQc.pbFst j p).op) (F.map (EtaleQc.pbSnd j p).op)

/-- A presheaf `F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}` is **Nisnevich-locally `k`-connective** if for every
`U ∈ EtaleQc X`, every point `x : U.scheme`, every `r ≤ k`, and every boundary
`ζ : ∂Δ[r] ⟶ F(U)`, there exists an étale neighborhood `p : V ⟶ U` in `EtaleQc X` lifting
`Spec(κ(x)) ⟶ U` over which `ζ` extends to `Δ[r] ⟶ F(V)`. -/
@[expose]
def IsLocallyNisnevichConnective {X : Scheme.{u}} (F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}) (k : ℕ) : Prop :=
  ∀ (U : EtaleQc X) (x : U.scheme) (r : ℕ), r ≤ k →
    ∀ (ζ : (∂Δ[r] : SSet.{v}) ⟶ F.obj (op U)),
      ∃ (V : EtaleQc X) (p : V ⟶ U) (t : Spec (U.scheme.residueField x) ⟶ V.scheme),
        t ≫ p.hom.left = U.scheme.fromSpecResidueField x ∧
        ∃ (ψ : (Δ[r] : SSet.{v}) ⟶ F.obj (op V)),
          (boundary r).ι ≫ ψ = ζ ≫ F.map p.op

/-- Local connectivity is monotone downward in `k`. -/
theorem IsLocallyNisnevichConnective.mono {X : Scheme.{u}} {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}}
    {k₁ k₂ : ℕ} (hF : IsLocallyNisnevichConnective F k₂) (hle : k₁ ≤ k₂) :
    IsLocallyNisnevichConnective F k₁ :=
  fun U x r hr ζ ↦ hF U x r (hr.trans hle) ζ

/-- Helper: every weakly contractible Kan complex has a simplicial homotopy inverse for
`stdSimplex.isTerminalObj₀.from X`. -/
private theorem hasSimplicialHomotopyInverse_to_point_of_isWeaklyContractible
    {A : SSet.{v}} [A.KanComplex] (hA : IsWeaklyContractible A) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (stdSimplex.isTerminalObj₀.from A)).1
    ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map A).1 hA)

/-- Helper: if `stdSimplex.isTerminalObj₀.from A` has a simplicial homotopy inverse, then `A` is
weakly contractible. -/
private theorem isWeaklyContractible_of_hasSimplicialHomotopyInverse_to_point
    {A : SSet.{v}} (h : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A)) :
    IsWeaklyContractible A :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse h

/-- Helper: weak contractibility of Kan complexes is invariant under isomorphism. -/
private theorem isWeaklyContractible_of_iso {A B : SSet.{v}} [A.KanComplex] [B.KanComplex]
    (e : A ≅ B) (hB : IsWeaklyContractible B) : IsWeaklyContractible A := by
  have h1 := hasSimplicialHomotopyInverse_to_point_of_isWeaklyContractible hB
  have hEq : stdSimplex.isTerminalObj₀.from A = e.hom ≫ stdSimplex.isTerminalObj₀.from B :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let A₀ : KanHomotopyCategory.{v} := ⟨A, inferInstance⟩
  let B₀ : KanHomotopyCategory.{v} := ⟨B, inferInstance⟩
  let C₀ : KanHomotopyCategory.{v} := ⟨Δ[0], kanComplex_standardPoint⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A₀) (Y := B₀) e.hom) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_isIso e.hom)
  have : IsIso (KanHomotopyCategory.classOf (X := B₀) (Y := C₀)
      (stdSimplex.isTerminalObj₀.from B)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h1
  have hInv : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A) := by
    rw [hEq]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := A₀) (Y := C₀) _).1
      (by rw [KanHomotopyCategory.classOf_comp (Y := B₀)]; infer_instance)
  exact isWeaklyContractible_of_hasSimplicialHomotopyInverse_to_point hInv

/-- Helper: `yonedaEquiv` on `stdSimplex.δ i ≫ σ` computes the `i`-th face. -/
private theorem yonedaEquiv_delta_comp {A : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (σ : (Δ[n + 1] : SSet.{v}) ⟶ A) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = A.δ i (SSet.yonedaEquiv σ) := by
  rw [SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (stdSimplex.δ i) =
      (Δ[n + 1] : SSet.{v}).map (SimplexCategory.δ i).op (stdSimplex.objMk .id) := by
    apply stdSimplex.objEquiv.injective
    rfl
  rw [h1]
  exact NatTrans.naturality_apply σ (SimplexCategory.δ i).op (stdSimplex.objMk .id)

/-- Restricting a Nisnevich Kan sheaf along `EtaleQc.restrictBase U` preserves
`IsNisnevichKanSheaf`. -/
theorem IsNisnevichKanSheaf.restrictBase {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} (hF : IsNisnevichKanSheaf F) (U : EtaleQc X) :
    IsNisnevichKanSheaf ((EtaleQc.restrictBase U).op ⋙ F) where
  kan V := hF.kan ((EtaleQc.restrictBase U).obj V)
  empty_contractible := by
    have := hF.kan (EtaleQc.bot X)
    have := hF.kan ((EtaleQc.restrictBase U).obj (EtaleQc.bot U.scheme))
    let e : (EtaleQc.restrictBase U).obj (EtaleQc.bot U.scheme) ≅ EtaleQc.bot X :=
      { hom := EtaleQc.homMk (𝟙 (⊥_ Scheme.{u})) (initial.hom_ext _ _)
        inv := EtaleQc.homMk (𝟙 (⊥_ Scheme.{u})) (initial.hom_ext _ _)
        hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
        inv_hom_id := EtaleQc.hom_ext (Category.id_comp _) }
    exact isWeaklyContractible_of_iso (F.mapIso e.symm.op) hF.empty_contractible
  distinguished {U' W' V'} j p hDist := by
    let R := EtaleQc.restrictBase U
    have hDist' : IsNisnevichDistinguished (R.map j).hom.left (R.map p).hom.left := hDist
    exact hF.distinguished (R.map j) (R.map p) hDist'

/-- Restricting a locally `k`-connective presheaf along `EtaleQc.restrictBase U` preserves
`IsLocallyNisnevichConnective`. -/
theorem IsLocallyNisnevichConnective.restrictBase {X : Scheme.{u}}
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} {k : ℕ}
    (hF : IsLocallyNisnevichConnective F k) (U : EtaleQc X) :
    IsLocallyNisnevichConnective ((EtaleQc.restrictBase U).op ⋙ F) k := by
  intro V x r hr ζ
  obtain ⟨W, p, t, ht, ψ, hψ⟩ := hF ((EtaleQc.restrictBase U).obj V) x r hr ζ
  let pL : W.scheme ⟶ V.scheme := p.hom.left
  have : Etale pL := EtaleQc.instEtaleMor p
  have : Etale (pL ≫ V.hom) := inferInstance
  let W' : EtaleQc U.scheme := EtaleQc.mk (pL ≫ V.hom)
  let p' : W' ⟶ V := EtaleQc.homMk pL rfl
  let eW : (EtaleQc.restrictBase U).obj W' ≅ W :=
    { hom := EtaleQc.homMk (𝟙 W.scheme) (by
        change 𝟙 W.scheme ≫ W.hom = (pL ≫ V.hom) ≫ U.hom
        rw [Category.id_comp, Category.assoc]
        exact (EtaleQc.hom_w p).symm)
      inv := EtaleQc.homMk (𝟙 W.scheme) (by
        change 𝟙 W.scheme ≫ (pL ≫ V.hom) ≫ U.hom = W.hom
        rw [Category.id_comp, Category.assoc]
        exact EtaleQc.hom_w p)
      hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
      inv_hom_id := EtaleQc.hom_ext (Category.id_comp _) }
  have hp_eq : eW.hom ≫ p = (EtaleQc.restrictBase U).map p' :=
    EtaleQc.hom_ext (Category.id_comp _)
  refine ⟨W', p', t, ht, ψ ≫ F.map eW.hom.op, ?_⟩
  rw [← Category.assoc, hψ, Category.assoc, ← F.map_comp, ← op_comp, hp_eq]
  rfl

/-! ### Section 2: Étale-neighborhood algebra and finite simplicial cell extension -/

/-- Transitivity of étale neighborhoods lifting residue-field points. -/
theorem etaleNbhd_comp {X : Scheme.{u}} {U V₁ V₂ : EtaleQc X}
    (p₁ : V₁ ⟶ U) (p₂ : V₂ ⟶ V₁) {x : U.scheme}
    (t₁ : Spec (U.scheme.residueField x) ⟶ V₁.scheme)
    (ht₁ : t₁ ≫ p₁.hom.left = U.scheme.fromSpecResidueField x)
    (t₂ : Spec (V₁.scheme.residueField (t₁ (IsLocalRing.closedPoint _))) ⟶ V₂.scheme)
    (ht₂ : t₂ ≫ p₂.hom.left = V₁.scheme.fromSpecResidueField (t₁ (IsLocalRing.closedPoint _))) :
    ∃ t : Spec (U.scheme.residueField x) ⟶ V₂.scheme,
      t ≫ (p₂ ≫ p₁).hom.left = U.scheme.fromSpecResidueField x := by
  let K := U.scheme.residueField x
  let r := Scheme.SpecToEquivOfField K V₁.scheme t₁
  have hr : Spec.map r.2 ≫ V₁.scheme.fromSpecResidueField r.1 = t₁ :=
    (Scheme.SpecToEquivOfField K V₁.scheme).symm_apply_apply t₁
  refine ⟨Spec.map r.2 ≫ t₂, ?_⟩
  change (Spec.map r.2 ≫ t₂) ≫ p₂.hom.left ≫ p₁.hom.left = U.scheme.fromSpecResidueField x
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map r.2 ≫ ·)
      ((Category.assoc t₂ p₂.hom.left p₁.hom.left).symm.trans
        (congrArg (· ≫ p₁.hom.left) ht₂))).trans
      ((Category.assoc (Spec.map r.2) _ p₁.hom.left).symm.trans
        ((congrArg (· ≫ p₁.hom.left) hr).trans ht₁)))

/-- Binary fiber product of étale neighborhoods lifting the same residue-field point. -/
theorem etaleNbhd_pb {X : Scheme.{u}} [IsLocallyNoetherian X] {U V₁ V₂ : EtaleQc X}
    (p₁ : V₁ ⟶ U) (p₂ : V₂ ⟶ U) {x : U.scheme}
    (t₁ : Spec (U.scheme.residueField x) ⟶ V₁.scheme)
    (ht₁ : t₁ ≫ p₁.hom.left = U.scheme.fromSpecResidueField x)
    (t₂ : Spec (U.scheme.residueField x) ⟶ V₂.scheme)
    (ht₂ : t₂ ≫ p₂.hom.left = U.scheme.fromSpecResidueField x) :
    ∃ t : Spec (U.scheme.residueField x) ⟶ (EtaleQc.pb p₁ p₂).scheme,
      t ≫ (EtaleQc.pbFst p₁ p₂ ≫ p₁).hom.left = U.scheme.fromSpecResidueField x := by
  let t : Spec (U.scheme.residueField x) ⟶ (EtaleQc.pb p₁ p₂).scheme :=
    pullback.lift t₁ t₂ (ht₁.trans ht₂.symm)
  refine ⟨t, ?_⟩
  change t ≫ pullback.fst p₁.hom.left p₂.hom.left ≫ p₁.hom.left = U.scheme.fromSpecResidueField x
  exact (Category.assoc t (pullback.fst p₁.hom.left p₂.hom.left) p₁.hom.left).symm.trans
    ((congrArg (· ≫ p₁.hom.left) (pullback.lift_fst t₁ t₂ _)).trans ht₁)

/-- **Finite simplicial cell extension for locally `k`-connective presheaves.**
If `F` is locally `k`-connective on `EtaleQc X` (`[IsLocallyNoetherian X]`), `i : A ⟶ B` is a
monomorphism of simplicial sets with `B` finite of dimension `≤ m ≤ k`, `U ∈ EtaleQc X`,
`x : U.scheme`, and `ζ : A ⟶ F(U)`, then there exists a single étale neighborhood `(V, p, t)` of
`x` over which `ζ` extends to `ψ : B ⟶ F(V)`. -/
theorem IsLocallyNisnevichConnective.extend_mono_finite {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} {k : ℕ} (hF : IsLocallyNisnevichConnective F k)
    {A B : SSet.{v}} (i : A ⟶ B) [Mono i] [B.Finite] {m : ℕ} [B.HasDimensionLT (m + 1)]
    (hm : m ≤ k) (U : EtaleQc X) (x : U.scheme) (ζ : A ⟶ F.obj (op U)) :
    ∃ (V : EtaleQc X) (p : V ⟶ U) (t : Spec (U.scheme.residueField x) ⟶ V.scheme),
      t ≫ p.hom.left = U.scheme.fromSpecResidueField x ∧
      ∃ (ψ : B ⟶ F.obj (op V)), i ≫ ψ = ζ ≫ F.map p.op := by
  -- Induct on skeleton stage `d ≤ m + 1` of `SSet.skeletonOfMono i d`.
  have hStage : ∀ d : ℕ, d ≤ m + 1 →
      ∃ (V : EtaleQc X) (p : V ⟶ U) (t : Spec (U.scheme.residueField x) ⟶ V.scheme),
        t ≫ p.hom.left = U.scheme.fromSpecResidueField x ∧
        ∃ (η : ((SSet.skeletonOfMono i d : B.Subcomplex) : SSet.{v}) ⟶ F.obj (op V)),
          (SSet.Subcomplex.toRange i ≫
            SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
              (SSet.skeletonOfMono i).monotone (Nat.zero_le d))) ≫ η =
            ζ ≫ F.map p.op := by
    intro d
    induction d with
    | zero =>
      intro _
      let e0 : A ⟶ ((SSet.skeletonOfMono i 0 : B.Subcomplex) : SSet.{v}) :=
        SSet.Subcomplex.toRange i ≫ SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i).ge
      have hEq : SSet.skeletonOfMono i 0 = SSet.Subcomplex.range i := SSet.skeletonOfMono_zero i
      have : IsIso (SSet.Subcomplex.toRange i) := inferInstance
      have : IsIso (SSet.Subcomplex.homOfLE hEq.ge) := by
        rw [show SSet.Subcomplex.homOfLE hEq.ge = (SSet.Subcomplex.eqToIso hEq).inv from rfl]
        infer_instance
      have : IsIso e0 := inferInstance
      refine ⟨U, 𝟙 U, U.scheme.fromSpecResidueField x, Category.comp_id _, inv e0 ≫ ζ, ?_⟩
      change e0 ≫ inv e0 ≫ ζ = ζ ≫ F.map (𝟙 (op U))
      rw [IsIso.hom_inv_id_assoc, F.map_id, Category.comp_id]
    | succ d ih =>
      intro hd
      have hdm : d ≤ m := Nat.le_of_succ_le_succ hd
      obtain ⟨V₀, p₀, t₀, ht₀, η₀, hη₀⟩ := ih (Nat.le_trans hdm (Nat.le_succ m))
      have hFinCell : Finite (SSet.relativeCellComplexOfMono.Cell i d) := by
        let f : SSet.relativeCellComplexOfMono.Cell i d → B.N :=
          fun c ↦ SSet.N.mk c.simplex c.nonDegenerate
        have hf : Function.Injective f := fun c₁ c₂ h ↦ by
          cases c₁; cases c₂
          have hS := congrArg (fun q : B.N ↦ q.toS) h
          dsimp only [f, SSet.N.mk] at hS
          injection hS with _ hSimp
          cases hSimp; rfl
        exact Finite.of_injective f hf
      classical
      have : Fintype (SSet.relativeCellComplexOfMono.Cell i d) := Fintype.ofFinite _
      let x₀ : V₀.scheme := t₀ (IsLocalRing.closedPoint _)
      -- For each `d`-cell `c`, extend `∂Δ[d] ⟶ F(V₀)` on an étale neighborhood of `x₀`.
      have hCell : ∀ c : SSet.relativeCellComplexOfMono.Cell i d,
          ∃ (Vc : EtaleQc X) (pc : Vc ⟶ V₀)
            (tc : Spec (V₀.scheme.residueField x₀) ⟶ Vc.scheme),
            tc ≫ pc.hom.left = V₀.scheme.fromSpecResidueField x₀ ∧
            ∃ (ψc : (Δ[d] : SSet.{v}) ⟶ F.obj (op Vc)),
              (boundary d).ι ≫ ψc =
                (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ η₀) ≫
                  F.map pc.op := fun c ↦
        hF V₀ x₀ d (hdm.trans hm)
          (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ η₀)
      choose Vc pc tc htc ψc hψc using hCell
      -- Take a single finite fiber product of the étale neighborhoods over `V₀`.
      have hFinPb : ∀ s : Finset (SSet.relativeCellComplexOfMono.Cell i d),
          ∃ (Vs : EtaleQc X) (ps : Vs ⟶ V₀)
            (ts : Spec (V₀.scheme.residueField x₀) ⟶ Vs.scheme),
            ts ≫ ps.hom.left = V₀.scheme.fromSpecResidueField x₀ ∧
            ∀ c ∈ s, ∃ (qc : Vs ⟶ Vc c), qc ≫ pc c = ps := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          exact ⟨V₀, 𝟙 V₀, V₀.scheme.fromSpecResidueField x₀, Category.comp_id _,
            fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert c s' _ ihs =>
          obtain ⟨Vs', ps', ts', hts', hq'⟩ := ihs
          obtain ⟨tPb, htPb⟩ := etaleNbhd_pb ps' (pc c) ts' hts' (tc c) (htc c)
          refine ⟨EtaleQc.pb ps' (pc c), EtaleQc.pbFst ps' (pc c) ≫ ps', tPb, htPb, ?_⟩
          intro c' hc'
          rcases Finset.mem_insert.mp hc' with rfl | hc''
          · exact ⟨EtaleQc.pbSnd ps' (pc c'), (EtaleQc.pb_condition ps' (pc c')).symm⟩
          · obtain ⟨q, hq⟩ := hq' c' hc''
            exact ⟨EtaleQc.pbFst ps' (pc c) ≫ q, by rw [Category.assoc, hq]⟩
      obtain ⟨V₁, p₁, t₁, ht₁, hq⟩ := hFinPb Finset.univ
      -- Pull back every `ψc` to `V₁` and glue via `SSet.relativeCellComplexOfMono.isPushout i d`.
      have hCellsV₁ : ∀ c : SSet.relativeCellComplexOfMono.Cell i d,
          ∃ ψ : (Δ[d] : SSet.{v}) ⟶ F.obj (op V₁),
            (boundary d).ι ≫ ψ =
              (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ η₀) ≫ F.map p₁.op := by
        intro c
        obtain ⟨q, hq_eq⟩ := hq c (Finset.mem_univ c)
        refine ⟨ψc c ≫ F.map q.op, ?_⟩
        rw [← Category.assoc, hψc c, Category.assoc, ← F.map_comp, ← op_comp, hq_eq]
      choose ψV₁ hψV₁ using hCellsV₁
      have hPush := SSet.relativeCellComplexOfMono.isPushout i d
      let ψSum : SSet.relativeCellComplexOfMono.sigmaStdSimplex i d ⟶ F.obj (op V₁) :=
        Sigma.desc ψV₁
      have hComm : SSet.relativeCellComplexOfMono.t i d ≫ (η₀ ≫ F.map p₁.op) =
          SSet.relativeCellComplexOfMono.l i d ≫ ψSum := by
        apply Limits.Sigma.hom_ext
        intro c
        calc Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i d ↦ (∂Δ[d] : SSet.{v})) c ≫
              SSet.relativeCellComplexOfMono.t i d ≫ (η₀ ≫ F.map p₁.op)
            = (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ η₀) ≫ F.map p₁.op := by
                simp only [Category.assoc]
          _ = (boundary d).ι ≫ ψV₁ c := (hψV₁ c).symm
          _ = (boundary d).ι ≫
                (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i d ↦ (Δ[d] : SSet.{v})) c ≫
                  ψSum) := by
                congr 1
                exact (Limits.Sigma.ι_comp_desc ψV₁ c).symm
          _ = (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i d ↦ (∂Δ[d] : SSet.{v})) c ≫
                SSet.relativeCellComplexOfMono.l i d) ≫ ψSum := by
                rw [← Category.assoc]; congr 1
                exact (Limits.Sigma.ι_map
                  (fun _ : SSet.relativeCellComplexOfMono.Cell i d ↦ (boundary d).ι) c).symm
          _ = Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i d ↦ (∂Δ[d] : SSet.{v})) c ≫
                SSet.relativeCellComplexOfMono.l i d ≫ ψSum := Category.assoc _ _ _
      let η₁ : ((SSet.skeletonOfMono i (d + 1) : B.Subcomplex) : SSet.{v}) ⟶ F.obj (op V₁) :=
        hPush.desc (η₀ ≫ F.map p₁.op) ψSum hComm
      obtain ⟨t₁', ht₁'⟩ := etaleNbhd_comp p₀ p₁ t₀ ht₀ t₁ ht₁
      refine ⟨V₁, p₁ ≫ p₀, t₁', ht₁', η₁, ?_⟩
      have hLeft : SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
            (SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) =
          SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
            (SSet.skeletonOfMono i).monotone (Nat.zero_le d)) ≫
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.le_succ d)) := rfl
      rw [hLeft, ← Category.assoc (SSet.Subcomplex.toRange i), Category.assoc,
        show SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.le_succ d)) ≫ η₁ =
          η₀ ≫ F.map p₁.op from hPush.inl_desc _ _ _,
        ← Category.assoc, hη₀, Category.assoc, ← F.map_comp, ← op_comp]
  -- At stage `m + 1`, `skeletonOfMono i (m + 1) = ⊤` because `B.HasDimensionLT (m + 1)`.
  obtain ⟨V, p, t, ht, η, hη⟩ := hStage (m + 1) le_rfl
  have hTop : SSet.skeletonOfMono i (m + 1) = ⊤ := by
    apply le_antisymm le_top
    intro ⟨⟨n⟩⟩ x _
    obtain ⟨d, f, _, s, rfl⟩ := B.exists_nonDegenerate x
    have hdl : d < m + 1 := B.dim_lt_of_nonDegenerate s (m + 1)
    have hMem : s.1 ∈ (SSet.skeletonOfMono i (m + 1)).obj (op ⦋d⦌) := by
      have hSub : SSet.skeletonOfMono i (d + 1) ≤ SSet.skeletonOfMono i (m + 1) :=
        (SSet.skeletonOfMono i).monotone (Nat.succ_le_of_lt hdl)
      exact hSub _ (by
        have hRange : (SSet.Subcomplex.ofSimplex s.1 : B.Subcomplex) ≤
            SSet.skeletonOfMono i (d + 1) := by
          rw [SSet.Subcomplex.ofSimplex_le_iff]
          by_cases hs : s.1 ∈ (SSet.Subcomplex.range i).obj (op ⦋d⦌)
          · exact ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) _
              (by rwa [SSet.skeletonOfMono_zero])
          · let c : SSet.relativeCellComplexOfMono.Cell i d := ⟨s.1, s.2, hs⟩
            have h1 := c.b_app_ι_app_objEquiv_symm_val (𝟙 ⦋d⦌)
            rw [op_id, B.map_id, types_id_apply] at h1
            dsimp only [c] at h1
            exact h1 ▸ ((SSet.relativeCellComplexOfMono.b i d).app (op ⦋d⦌)
              (c.ιSigmaStdSimplex.app (op ⦋d⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)))).2
        exact hRange _ (SSet.Subcomplex.mem_ofSimplex_obj s.1))
    exact (SSet.skeletonOfMono i (m + 1)).map f.op hMem
  let eTop : ((SSet.skeletonOfMono i (m + 1) : B.Subcomplex) : SSet.{v}) ≅ B :=
    SSet.Subcomplex.eqToIso hTop ≪≫ SSet.Subcomplex.topIso B
  refine ⟨V, p, t, ht, eTop.inv ≫ η, ?_⟩
  have hFac : i ≫ eTop.inv = SSet.Subcomplex.toRange i ≫
      SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
        (SSet.skeletonOfMono i).monotone (Nat.zero_le (m + 1))) := by
    rw [← cancel_mono eTop.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h1 : eTop.hom = (SSet.skeletonOfMono i (m + 1)).ι := rfl
    rw [h1, Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]
  rw [← Category.assoc, hFac, hη]

/-! ### Section 3: Relative-fiber sheaf `nisnevichFiberSheaf` -/

/-- Helper: `eqToHom` on `relFiber` commutes with `pullback.fst`. -/
private theorem eqToHom_relFiber_fst {A B Y : SSet.{v}} (i : A ⟶ B) {ζ₁ ζ₂ : A ⟶ Y}
    (h : ζ₁ = ζ₂) :
    eqToHom (congrArg (relFiber i) h) ≫
        pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ₂) =
      pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ₁) := by
  subst h; simp

/-- Helper: `relFiberMap` followed by `eqToHom` commutes with `pullback.fst`. -/
private theorem relFiberMap_eqToHom_fst {A B Y Z : SSet.{v}} (i : A ⟶ B)
    {ζ₁ : A ⟶ Y} {ζ₂ : A ⟶ Z} (f : Y ⟶ Z) (h : ζ₁ ≫ f = ζ₂) :
    (relFiberMap i ζ₁ f ≫ eqToHom (congrArg (relFiber i) h)) ≫
        pullback.fst ((pre i).app Z) (functionSpaceDiagramPoint ζ₂) =
      pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ₁) ≫ (ihom B).map f := by
  rw [Category.assoc, eqToHom_relFiber_fst i h, relFiberMap_fst]

/-- Helper: `EtaleQc.toBase` commutes with every morphism in `EtaleQc X`. -/
private theorem toBase_comp {X : Scheme.{u}} [CompactSpace X] {U V : EtaleQc X} (f : U ⟶ V) :
    f ≫ EtaleQc.toBase V = EtaleQc.toBase U :=
  EtaleQc.hom_ext (EtaleQc.hom_w f)

/-- Helper: `uncurry` commutes with `(pre i).app Y`. -/
private theorem uncurry_pre_app {A B C Y : SSet.{v}} (i : A ⟶ B) (g : C ⟶ (ihom B).obj Y) :
    uncurry (g ≫ (pre i).app Y) = (i ▷ C) ≫ uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

/-- Helper: `uncurry` of `const ≫ functionSpaceDiagramPoint ζ` is `fst ≫ ζ`. -/
private theorem uncurry_const_functionSpaceDiagramPoint {A C Y : SSet.{v}} (ζ : A ⟶ Y) :
    uncurry (stdSimplex.isTerminalObj₀.from C ≫ functionSpaceDiagramPoint ζ) =
      CartesianMonoidalCategory.fst A C ≫ ζ := by
  have hConst : stdSimplex.isTerminalObj₀.from C =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hConst]
  exact uncurry_functionSpaceDiagramPoint ζ C

/-- Helper: `isHomotopyCartesian_relFiber` specialized to arbitrary equal boundary maps
`ζA, ζB, ζC, ζD` via `subst` (avoiding `whnf` unfolding of `EtaleQc`). -/
private theorem isHomotopyCartesian_relFiber_of_comm {A B C D : SSet.{v}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    {fj : A ⟶ B} {fp : A ⟶ C} {f1 : B ⟶ D} {f2 : C ⟶ D}
    (hHC : IsHomotopyCartesian fj fp f1 f2)
    {m : ℕ} (ζA : (∂Δ[m] : SSet.{v}) ⟶ A) (ζB : (∂Δ[m] : SSet.{v}) ⟶ B)
    (ζC : (∂Δ[m] : SSet.{v}) ⟶ C) (ζD : (∂Δ[m] : SSet.{v}) ⟶ D)
    (hB : ζA ≫ fj = ζB) (hC : ζA ≫ fp = ζC) (h1 : ζB ≫ f1 = ζD) (h2 : ζC ≫ f2 = ζD) :
    IsHomotopyCartesian
      (relFiberMap (boundary m).ι ζA fj ≫ eqToHom (congrArg (relFiber (boundary m).ι) hB))
      (relFiberMap (boundary m).ι ζA fp ≫ eqToHom (congrArg (relFiber (boundary m).ι) hC))
      (relFiberMap (boundary m).ι ζB f1 ≫ eqToHom (congrArg (relFiber (boundary m).ι) h1))
      (relFiberMap (boundary m).ι ζC f2 ≫ eqToHom (congrArg (relFiber (boundary m).ι) h2)) := by
  subst hB; subst hC; subst h1
  simpa only [eqToHom_refl, Category.comp_id] using
    isHomotopyCartesian_relFiber (boundary m).ι hHC ζA

/-- Relative fiber sheaf `U ↦ relFiber (boundary m).ι (η|_U)` on `EtaleQc X`. -/
def nisnevichFiberSheaf {X : Scheme.{u}} [CompactSpace X]
    (F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}) {m : ℕ}
    (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op (EtaleQc.base X))) :
    (EtaleQc X)ᵒᵖ ⥤ SSet.{v} where
  obj U := relFiber (boundary m).ι (η ≫ F.map (EtaleQc.toBase U.unop).op)
  map {U V} f :=
    relFiberMap (boundary m).ι (η ≫ F.map (EtaleQc.toBase U.unop).op) (F.map f) ≫
      eqToHom (congrArg (relFiber (boundary m).ι) (by
        rw [Category.assoc, ← F.map_comp, ← Quiver.Hom.op_unop f, ← op_comp, toBase_comp]))
  map_id U := by
    apply pullback.hom_ext
    · rw [relFiberMap_eqToHom_fst (h := by simp), F.map_id, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  map_comp {U V W} f g := by
    have hf : (η ≫ F.map (EtaleQc.toBase U.unop).op) ≫ F.map f =
        η ≫ F.map (EtaleQc.toBase V.unop).op := by
      rw [Category.assoc, ← F.map_comp, ← Quiver.Hom.op_unop f, ← op_comp, toBase_comp]
    have hg : (η ≫ F.map (EtaleQc.toBase V.unop).op) ≫ F.map g =
        η ≫ F.map (EtaleQc.toBase W.unop).op := by
      rw [Category.assoc, ← F.map_comp, ← Quiver.Hom.op_unop g, ← op_comp, toBase_comp]
    have hfg : (η ≫ F.map (EtaleQc.toBase U.unop).op) ≫ F.map (f ≫ g) =
        η ≫ F.map (EtaleQc.toBase W.unop).op := by
      rw [F.map_comp, ← Category.assoc, hf, hg]
    apply pullback.hom_ext
    · rw [relFiberMap_eqToHom_fst (h := hfg), Category.assoc, relFiberMap_eqToHom_fst (h := hg),
        ← Category.assoc, relFiberMap_eqToHom_fst (h := hf), Category.assoc,
        ← CategoryTheory.Functor.map_comp, ← F.map_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Helper: explicit formula for `(nisnevichFiberSheaf F η).map f.op`. -/
private theorem nisnevichFiberSheaf_map_eq {X : Scheme.{u}} [CompactSpace X]
    (F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}) {m : ℕ}
    (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op (EtaleQc.base X)))
    {U V : EtaleQc X} (f : V ⟶ U)
    (h : (η ≫ F.map (EtaleQc.toBase U).op) ≫ F.map f.op = η ≫ F.map (EtaleQc.toBase V).op) :
    (nisnevichFiberSheaf F η).map f.op =
      relFiberMap (boundary m).ι (η ≫ F.map (EtaleQc.toBase U).op) (F.map f.op) ≫
        eqToHom (congrArg (relFiber (boundary m).ι) h) := rfl

/-- `nisnevichFiberSheaf` preserves `IsNisnevichKanSheaf`. -/
theorem nisnevichFiberSheaf_isNisnevichKanSheaf {X : Scheme.{u}} [IsNoetherian X]
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} (hF : IsNisnevichKanSheaf F) {m : ℕ}
    (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op (EtaleQc.base X))) :
    IsNisnevichKanSheaf (nisnevichFiberSheaf F η) where
  kan U := by
    have := hF.kan U
    exact kanComplex_relFiber (boundary m).ι _
  empty_contractible := by
    have := hF.kan (EtaleQc.bot X)
    exact isWeaklyContractible_relFiber (boundary m).ι hF.empty_contractible _
  distinguished {U W V} j p hDist := by
    have := hF.kan U; have := hF.kan W; have := hF.kan V; have := hF.kan (EtaleQc.pb j p)
    have hB : (η ≫ F.map (EtaleQc.toBase U).op) ≫ F.map j.op = η ≫ F.map (EtaleQc.toBase W).op := by
      rw [Category.assoc, ← F.map_comp, ← op_comp, toBase_comp]
    have hC : (η ≫ F.map (EtaleQc.toBase U).op) ≫ F.map p.op = η ≫ F.map (EtaleQc.toBase V).op := by
      rw [Category.assoc, ← F.map_comp, ← op_comp, toBase_comp]
    have h1 : (η ≫ F.map (EtaleQc.toBase W).op) ≫ F.map (EtaleQc.pbFst j p).op =
        η ≫ F.map (EtaleQc.toBase (EtaleQc.pb j p)).op := by
      rw [Category.assoc, ← F.map_comp, ← op_comp, toBase_comp]
    have h2 : (η ≫ F.map (EtaleQc.toBase V).op) ≫ F.map (EtaleQc.pbSnd j p).op =
        η ≫ F.map (EtaleQc.toBase (EtaleQc.pb j p)).op := by
      rw [Category.assoc, ← F.map_comp, ← op_comp, toBase_comp]
    have hMain := isHomotopyCartesian_relFiber_of_comm (hF.distinguished j p hDist)
      (η ≫ F.map (EtaleQc.toBase U).op)
      (η ≫ F.map (EtaleQc.toBase W).op)
      (η ≫ F.map (EtaleQc.toBase V).op)
      (η ≫ F.map (EtaleQc.toBase (EtaleQc.pb j p)).op)
      hB hC h1 h2
    rw [nisnevichFiberSheaf_map_eq F η j hB, nisnevichFiberSheaf_map_eq F η p hC,
      nisnevichFiberSheaf_map_eq F η (EtaleQc.pbFst j p) h1,
      nisnevichFiberSheaf_map_eq F η (EtaleQc.pbSnd j p) h2]
    exact hMain

/-- `nisnevichFiberSheaf` shifts local connectivity downward by `m`. -/
theorem IsLocallyNisnevichConnective.nisnevichFiberSheaf_sub {X : Scheme.{u}} [IsNoetherian X]
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} {k m : ℕ}
    (hF : IsLocallyNisnevichConnective F (k + m))
    (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op (EtaleQc.base X))) :
    IsLocallyNisnevichConnective (nisnevichFiberSheaf F η) k := by
  intro U x n hn ζ
  let ηU : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U) := η ≫ F.map (EtaleQc.toBase U).op
  let ζ0 : (∂Δ[n] : SSet.{v}) ⟶ relFiber (boundary m).ι ηU := ζ
  let hPush := SSet.Subcomplex.unionProd.pushoutObjObj (boundary m) (boundary n)
  let topMap : (∂Δ[m] : SSet.{v}) ⊗ (Δ[n] : SSet.{v}) ⟶ F.obj (op U) :=
    CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) (Δ[n] : SSet.{v}) ≫ ηU
  let botMap : (Δ[m] : SSet.{v}) ⊗ (∂Δ[n] : SSet.{v}) ⟶ F.obj (op U) :=
    uncurry (ζ0 ≫ pullback.fst ((pre (boundary m).ι).app (F.obj (op U)))
      (functionSpaceDiagramPoint ηU))
  have hAgree : ((boundary m).ι ▷ (∂Δ[n] : SSet.{v})) ≫ botMap =
      ((∂Δ[m] : SSet.{v}) ◁ (boundary n).ι) ≫ topMap := by
    dsimp only [botMap, topMap]
    rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc]
    have hTerm : ζ0 ≫ pullback.snd ((pre (boundary m).ι).app (F.obj (op U)))
        (functionSpaceDiagramPoint ηU) = stdSimplex.isTerminalObj₀.from (∂Δ[n] : SSet.{v}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm, uncurry_const_functionSpaceDiagramPoint]
    symm
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
  let ζ' : (((boundary m).unionProd (boundary n) : (Δ[m] ⊗ Δ[n]).Subcomplex) : SSet.{v}) ⟶
      F.obj (op U) :=
    hPush.isPushout.desc botMap topMap hAgree
  have : ((Δ[m] : SSet.{v}) ⊗ (Δ[n] : SSet.{v})).Finite := inferInstance
  have : ((Δ[m] : SSet.{v}) ⊗ (Δ[n] : SSet.{v})).HasDimensionLT (m + n + 1) := inferInstance
  obtain ⟨V, p, t, ht, ψ, hψ⟩ :=
    hF.extend_mono_finite ((boundary m).unionProd (boundary n)).ι (m := m + n) (by omega) U x ζ'
  let ηV : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op V) := η ≫ F.map (EtaleQc.toBase V).op
  have hηV : ηU ≫ F.map p.op = ηV := by
    dsimp only [ηU, ηV]; rw [Category.assoc, ← F.map_comp, ← op_comp, toBase_comp]
  have hCond : curry ψ ≫ (pre (boundary m).ι).app (F.obj (op V)) =
      stdSimplex.isTerminalObj₀.from Δ[n] ≫ functionSpaceDiagramPoint ηV := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_const_functionSpaceDiagramPoint]
    calc ((boundary m).ι ▷ (Δ[n] : SSet.{v})) ≫ ψ
        = (hPush.inr ≫ hPush.ι) ≫ ψ := congrArg (· ≫ ψ) hPush.inr_ι.symm
      _ = hPush.inr ≫ (((boundary m).unionProd (boundary n)).ι ≫ ψ) := Category.assoc _ _ _
      _ = hPush.inr ≫ (ζ' ≫ F.map p.op) := congrArg (hPush.inr ≫ ·) hψ
      _ = (hPush.inr ≫ ζ') ≫ F.map p.op := (Category.assoc _ _ _).symm
      _ = topMap ≫ F.map p.op :=
          congrArg (· ≫ _) (hPush.isPushout.inr_desc botMap topMap hAgree)
      _ = CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) (Δ[n] : SSet.{v}) ≫ ηV := by
          dsimp only [topMap]; rw [Category.assoc, hηV]
  let ηα : (Δ[n] : SSet.{v}) ⟶ (nisnevichFiberSheaf F η).obj (op V) :=
    pullback.lift (curry ψ) (stdSimplex.isTerminalObj₀.from Δ[n]) hCond
  refine ⟨V, p, t, ht, ηα, ?_⟩
  apply pullback.hom_ext
  · dsimp only [ηα, nisnevichFiberSheaf]
    rw [Category.assoc, pullback.lift_fst]
    apply uncurry_injective
    have hL : uncurry ((boundary n).ι ≫ curry ψ) = botMap ≫ F.map p.op :=
      calc uncurry ((boundary n).ι ≫ curry ψ)
          = ((Δ[m] : SSet.{v}) ◁ (boundary n).ι) ≫ ψ := by
              rw [uncurry_natural_left, uncurry_curry]
        _ = (hPush.inl ≫ hPush.ι) ≫ ψ := congrArg (· ≫ ψ) hPush.inl_ι.symm
        _ = hPush.inl ≫ (((boundary m).unionProd (boundary n)).ι ≫ ψ) := Category.assoc _ _ _
        _ = hPush.inl ≫ (ζ' ≫ F.map p.op) := congrArg (hPush.inl ≫ ·) hψ
        _ = (hPush.inl ≫ ζ') ≫ F.map p.op := (Category.assoc _ _ _).symm
        _ = botMap ≫ F.map p.op :=
              congrArg (· ≫ _) (hPush.isPushout.inl_desc botMap topMap hAgree)
    rw [hL]
    dsimp only [botMap]
    have hR : (ζ0 ≫ relFiberMap (boundary m).ι ηU (F.map p.op) ≫
          eqToHom (congrArg (relFiber (boundary m).ι) hηV)) ≫ pullback.fst _ _ =
        (ζ0 ≫ pullback.fst _ _) ≫ (ihom Δ[m]).map (F.map p.op) := by
      exact (Category.assoc _ _ _).trans
        ((congrArg (ζ0 ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (eqToHom_relFiber_fst (boundary m).ι hηV)).trans
              (relFiberMap_fst (boundary m).ι ηU (F.map p.op))))).trans
          (Category.assoc _ _ _).symm)
    rw [hR, uncurry_natural_right]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Glue two vertices `a, b : Δ[0] ⟶ S` into a boundary map `∂Δ[1] ⟶ S` sending vertex `0` to `a`
and vertex `1` to `b`. -/
def pairBoundary {S : SSet.{v}} (a b : (Δ[0] : SSet.{v}) ⟶ S) : (∂Δ[1] : SSet.{v}) ⟶ S where
  app n := TypeCat.ofHom fun x ↦
    if (stdSimplex.objEquiv x.1).toOrderHom (0 : Fin (n.unop.len + 1)) = 0 then
      (a.app n) (stdSimplex.const 0 0 n)
    else
      (b.app n) (stdSimplex.const 0 0 n)
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext; intro x
    have hconst : ∀ i j : Fin (n.unop.len + 1),
        (stdSimplex.objEquiv x.1).toOrderHom i = (stdSimplex.objEquiv x.1).toOrderHom j := by
      intro i j
      let y : (Δ[1] : SSet.{v}).obj n := x.1
      have hx : y ∈ (boundary 1).obj n := x.2
      rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      rw [stdSimplex.mem_face_iff] at hk
      have hi : (stdSimplex.objEquiv y).toOrderHom i ≠ k := Finset.notMem_singleton.mp (Finset.mem_compl.mp (hk i))
      have hj : (stdSimplex.objEquiv y).toOrderHom j ≠ k := Finset.notMem_singleton.mp (Finset.mem_compl.mp (hk j))
      have h1 : ((stdSimplex.objEquiv y).toOrderHom i).val < 2 := ((stdSimplex.objEquiv y).toOrderHom i).isLt
      have h2 : ((stdSimplex.objEquiv y).toOrderHom j).val < 2 := ((stdSimplex.objEquiv y).toOrderHom j).isLt
      change (stdSimplex.objEquiv y).toOrderHom i = (stdSimplex.objEquiv y).toOrderHom j
      fin_cases k
      · have hi' : ((stdSimplex.objEquiv y).toOrderHom i).val ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hj' : ((stdSimplex.objEquiv y).toOrderHom j).val ≠ 0 := fun h ↦ hj (Fin.ext h)
        exact Fin.ext (by omega)
      · have hi' : ((stdSimplex.objEquiv y).toOrderHom i).val ≠ 1 := fun h ↦ hi (Fin.ext h)
        have hj' : ((stdSimplex.objEquiv y).toOrderHom j).val ≠ 1 := fun h ↦ hj (Fin.ext h)
        exact Fin.ext (by omega)
    have h0 : (stdSimplex.objEquiv ((Δ[1] : SSet.{v}).map f x.1)).toOrderHom
        (0 : Fin (m.unop.len + 1)) =
        (stdSimplex.objEquiv x.1).toOrderHom (0 : Fin (n.unop.len + 1)) :=
      hconst (f.unop.toOrderHom 0) 0
    change (if (stdSimplex.objEquiv ((Δ[1] : SSet.{v}).map f x.1)).toOrderHom 0 = 0 then _ else _) =
      (S.map f) (if (stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then _ else _)
    rw [h0]
    split_ifs
    · exact ConcreteCategory.congr_hom (a.naturality f) (stdSimplex.const 0 0 n)
    · exact ConcreteCategory.congr_hom (b.naturality f) (stdSimplex.const 0 0 n)

theorem pairBoundary_naturality {S T : SSet.{v}} (a b : (Δ[0] : SSet.{v}) ⟶ S) (f : S ⟶ T) :
    pairBoundary a b ≫ f = pairBoundary (a ≫ f) (b ≫ f) := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  change f.app n (if (stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then _ else _) =
    (if (stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then _ else _)
  split_ifs <;> rfl

/-- If `relFiber (boundary 1).ι (pairBoundary a b)` is nonempty, then `a` and `b` lie in the same
path component of `S`. -/
theorem sameComponent_of_relFiber_pairBoundary_nonempty {S : SSet.{v}} [S.KanComplex]
    {a b : (Δ[0] : SSet.{v}) ⟶ S}
    (hne : Nonempty ((relFiber (boundary 1).ι (pairBoundary a b)) _⦋0⦌)) :
    SSet.π₀.mk (SSet.yonedaEquiv a) = SSet.π₀.mk (SSet.yonedaEquiv b) := by
  obtain ⟨v0⟩ := hne
  obtain ⟨e, he⟩ := relFiberVertexEquiv (boundary 1).ι (pairBoundary a b) (SSet.yonedaEquiv.symm v0)
  have hEdge : Nonempty (S.Edge (SSet.yonedaEquiv a) (SSet.yonedaEquiv b)) := by
    refine ⟨⟨SSet.yonedaEquiv e, ?_, ?_⟩⟩
    · -- `src = d₁ e = a`
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ e = a := by
        let i1 : (Δ[0] : SSet.{v}) ⟶ (∂Δ[1] : SSet.{v}) :=
          SSet.Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
            rintro n _ ⟨y, rfl⟩
            rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            refine ⟨1, ?_⟩
            rw [stdSimplex.mem_face_iff]
            intro j
            exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne (1 : Fin 2) _)))
        have hi1 : i1 ≫ (boundary 1).ι = stdSimplex.δ (1 : Fin 2) := SSet.Subcomplex.lift_ι _ _
        rw [← hi1, Category.assoc, he]
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro y
        have hy : y = stdSimplex.const 0 0 n := by
          apply stdSimplex.ext; intro j; exact Fin.eq_zero _
        subst hy
        change (if (stdSimplex.objEquiv ((stdSimplex.δ.{v} (1 : Fin 2)).app n
            (stdSimplex.const.{v} 0 0 n))).toOrderHom 0 = 0 then
              (a.app n) (stdSimplex.const.{v} 0 0 n)
            else (b.app n) (stdSimplex.const.{v} 0 0 n)) = (a.app n) (stdSimplex.const.{v} 0 0 n)
        have hz : (stdSimplex.objEquiv ((stdSimplex.δ.{v} (1 : Fin 2)).app n
            (stdSimplex.const.{v} 0 0 n))).toOrderHom (0 : Fin (n.unop.len + 1)) = 0 := rfl
        exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
      change S.δ (1 : Fin 2) (SSet.yonedaEquiv e) = SSet.yonedaEquiv a
      rw [← yonedaEquiv_delta_comp (1 : Fin 2) e, h1]
    · -- `tgt = d₀ e = b`
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ e = b := by
        let i0 : (Δ[0] : SSet.{v}) ⟶ (∂Δ[1] : SSet.{v}) :=
          SSet.Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
            rintro n _ ⟨y, rfl⟩
            rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            refine ⟨0, ?_⟩
            rw [stdSimplex.mem_face_iff]
            intro j
            exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne (0 : Fin 2) _)))
        have hi0 : i0 ≫ (boundary 1).ι = stdSimplex.δ (0 : Fin 2) := SSet.Subcomplex.lift_ι _ _
        rw [← hi0, Category.assoc, he]
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro y
        have hy : y = stdSimplex.const 0 0 n := by
          apply stdSimplex.ext; intro j; exact Fin.eq_zero _
        subst hy
        change (if (stdSimplex.objEquiv ((stdSimplex.δ.{v} (0 : Fin 2)).app n
            (stdSimplex.const.{v} 0 0 n))).toOrderHom 0 = 0 then
              (a.app n) (stdSimplex.const.{v} 0 0 n)
            else (b.app n) (stdSimplex.const.{v} 0 0 n)) = (b.app n) (stdSimplex.const.{v} 0 0 n)
        have hnz : (stdSimplex.objEquiv ((stdSimplex.δ.{v} (0 : Fin 2)).app n
            (stdSimplex.const.{v} 0 0 n))).toOrderHom (0 : Fin (n.unop.len + 1)) ≠ 0 := by
          intro h
          exact Fin.succAbove_ne (0 : Fin 2) 0 h
        exact ite_eq_right_iff.mpr fun h ↦ (hnz h).elim
      change S.δ (0 : Fin 2) (SSet.yonedaEquiv e) = SSet.yonedaEquiv b
      rw [← yonedaEquiv_delta_comp (0 : Fin 2) e, h0]
  exact (piZero_mk_eq_iff_nonempty_edge _ _).2 hEdge

/-! ### Section 4: The Nisnevich Vanishing Theorem -/

/-- If `W : U.scheme.Opens` is empty (`W = ⊥`), then `EtaleQc.openSub U W ≅ EtaleQc.bot X`. -/
def openSubBotIso {X : Scheme.{u}} [IsNoetherian X] (U : EtaleQc X) {W : U.scheme.Opens}
    (hW : (W : Set U.scheme) = ∅) :
    EtaleQc.openSub U W ≅ EtaleQc.bot X := by
  haveI : IsEmpty W.toScheme := ⟨fun w ↦ by
    have : W.ι w ∈ (W : Set U.scheme) := (Scheme.Opens.opensRange_ι W).le ⟨w, rfl⟩
    rw [hW] at this; exact this⟩
  have hIso : IsIso (initial.to W.toScheme) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    ext w
    exact (IsEmpty.false w).elim
  let e : ⊥_ Scheme.{u} ≅ W.toScheme := @asIso _ _ _ _ (initial.to W.toScheme) hIso
  exact
    { hom := EtaleQc.homMk e.inv ((cancel_epi e.hom).mp (initial.hom_ext _ _))
      inv := EtaleQc.homMk e.hom (initial.hom_ext _ _)
      hom_inv_id := EtaleQc.hom_ext e.inv_hom_id
      inv_hom_id := EtaleQc.hom_ext e.hom_inv_id }

/-- `EtaleQc.openSub (EtaleQc.base X) ⊤ ≅ EtaleQc.base X`. -/
def openSubTopIso {X : Scheme.{u}} [IsNoetherian X] {W : X.Opens} (hW : (W : Set X) = Set.univ) :
    EtaleQc.openSub (EtaleQc.base X) W ≅ EtaleQc.base X := by
  have hTop : W.ι.opensRange = ⊤ := by
    rw [Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.ext hW
  have hIso : IsIso W.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top W.ι hTop
  let e : W.toScheme ≅ X := @asIso _ _ _ _ W.ι hIso
  exact
    { hom := EtaleQc.homMk e.hom (Category.comp_id W.ι)
      inv := EtaleQc.homMk e.inv (by
        change e.inv ≫ e.hom ≫ 𝟙 X = 𝟙 X
        rw [Category.comp_id, e.inv_hom_id])
      hom_inv_id := EtaleQc.hom_ext e.hom_inv_id
      inv_hom_id := EtaleQc.hom_ext e.inv_hom_id }

/-- Helper: empty boundary map `∂Δ[0] ⟶ S`. -/
private def emptyBoundary (S : SSet.{v}) : (∂Δ[0] : SSet.{v}) ⟶ S where
  app n := TypeCat.ofHom fun x ↦ by
    exfalso
    let y : (Δ[0] : SSet.{v}).obj n := x.1
    have hx : y ∈ (boundary 0).obj n := x.2
    rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    rw [stdSimplex.mem_face_iff] at hj
    have h0 : (stdSimplex.objEquiv y).toOrderHom (0 : Fin (n.unop.len + 1)) ≠ j :=
      Finset.notMem_singleton.mp (Finset.mem_compl.mp (hj 0))
    have h1 : ((stdSimplex.objEquiv y).toOrderHom 0).val < 1 := ((stdSimplex.objEquiv y).toOrderHom 0).isLt
    have h2 : j.val < 1 := j.isLt
    exact h0 (Fin.ext (by omega))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro x
    exfalso
    let y : (Δ[0] : SSet.{v}).obj _ := x.1
    have hx : y ∈ (boundary 0).obj _ := x.2
    rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    rw [stdSimplex.mem_face_iff] at hj
    have h0 : (stdSimplex.objEquiv y).toOrderHom 0 ≠ j :=
      Finset.notMem_singleton.mp (Finset.mem_compl.mp (hj 0))
    have h1 : ((stdSimplex.objEquiv y).toOrderHom 0).val < 1 := ((stdSimplex.objEquiv y).toOrderHom 0).isLt
    have h2 : j.val < 1 := j.isLt
    exact h0 (Fin.ext (by omega))

/-- Helper: `π₀` equality after restricting to an empty open subscheme `E \ E`. -/
private theorem sameComponent_on_empty_open {X : Scheme.{u}} [IsNoetherian X]
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} (hF : IsNisnevichKanSheaf F) (E : EtaleQc X)
    (a b : (Δ[0] : SSet.{v}) ⟶ F.obj (op E)) :
    let EL : EtaleQc X := EtaleQc.openSub E (complOpen (isClosed_univ (X := E.scheme)))
    let iEL : EL ⟶ E := EtaleQc.openSubι E (complOpen (isClosed_univ (X := E.scheme)))
    have := hF.kan EL
    SSet.π₀.mk (SSet.yonedaEquiv (a ≫ F.map iEL.op)) =
      SSet.π₀.mk (SSet.yonedaEquiv (b ≫ F.map iEL.op)) := by
  intro EL iEL _
  have hUn : (complOpen (isClosed_univ (X := E.scheme)) : Set E.scheme) = ∅ := Set.compl_univ
  let eBot : EL ≅ EtaleQc.bot X := openSubBotIso E hUn
  have := hF.kan EL
  have := hF.kan (EtaleQc.bot X)
  have hWC : IsWeaklyContractible (F.obj (op EL)) :=
    isWeaklyContractible_of_iso (F.mapIso eBot.symm.op) hF.empty_contractible
  obtain ⟨e, he⟩ := exists_extension_boundary_of_isWeaklyContractible hWC 1
    (pairBoundary (a ≫ F.map iEL.op) (b ≫ F.map iEL.op))
  exact sameComponent_of_relFiber_pairBoundary_nonempty
    ⟨SSet.yonedaEquiv ((relFiberVertexEquiv _ _).symm ⟨e, he⟩)⟩

/-- Helper: removing an open neighborhood of the generic point `η` of a coheight-`c` irreducible
component `C₀` strictly decreases the number of coheight-`c` irreducible components. -/
private theorem badComps_ncard_le_pred {X : Scheme.{u}} [IsNoetherian X]
    {c m : ℕ} {K K_new : Set X} (hK : IsClosed K) (hK_ht : ∀ x ∈ K, (c : ℕ∞) ≤ Order.coheight x)
    {C₀ : Set K} (hC₀ : C₀ ∈ irreducibleComponents K) {η : X} (hηK : η ∈ K)
    (hηGen : closure ({(⟨η, hηK⟩ : K)} : Set K) = C₀) (hη_ht : Order.coheight η = c)
    {U_new : X.Opens} (hK_new_eq : K_new = (U_new : Set X)ᶜ)
    (hK_le : Kᶜ ⊆ (U_new : Set X)) (hη_U_new : η ∈ U_new)
    (hcard : (Set.ofPred fun C : Set K ↦ C ∈ irreducibleComponents K ∧
      ∃ z : K, closure ({z} : Set K) = C ∧ Order.coheight z.1 = c).ncard ≤ m + 1) :
    (Set.ofPred fun C : Set K_new ↦ C ∈ irreducibleComponents K_new ∧
      ∃ z : K_new, closure ({z} : Set K_new) = C ∧ Order.coheight z.1 = c).ncard ≤ m := by
  have hK_new : IsClosed K_new := hK_new_eq ▸ U_new.isOpen.isClosed_compl
  have hK_new_sub : K_new ⊆ K := fun z hz ↦ by
    rw [hK_new_eq] at hz
    by_contra hnotK
    exact hz (hK_le hnotK)
  have hηC : (⟨η, hηK⟩ : K) ∈ C₀ := hηGen ▸ subset_closure rfl
  let badK : Set (Set K) := Set.ofPred fun C ↦ C ∈ irreducibleComponents K ∧
    ∃ z : K, closure ({z} : Set K) = C ∧ Order.coheight z.1 = c
  let badNew : Set (Set K_new) := Set.ofPred fun C ↦ C ∈ irreducibleComponents K_new ∧
    ∃ z : K_new, closure ({z} : Set K_new) = C ∧ Order.coheight z.1 = c
  have hFin : badK.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset (fun _ h ↦ h.1)
  let incl : K_new → K := fun z ↦ ⟨z.1, hK_new_sub z.2⟩
  let φ : Set K_new → Set K := fun C ↦ incl '' C
  have hMaps : Set.MapsTo φ badNew (badK \ {C₀}) := by
    rintro C ⟨hCC, ⟨z, hzNew⟩, hzGen, hz_ht⟩
    let D := irreducibleComponent (⟨z, hK_new_sub hzNew⟩ : K)
    have hDK : D ∈ irreducibleComponents K := irreducibleComponent_mem_irreducibleComponents _
    have hzD : (⟨z, hK_new_sub hzNew⟩ : K) ∈ D := mem_irreducibleComponent
    have hDCl : IsClosed (Subtype.val '' D : Set X) :=
      hK.isClosedEmbedding_subtypeVal.isClosedMap D (isClosed_of_mem_irreducibleComponents _ hDK)
    have hDIrred : IsIrreducible (Subtype.val '' D : Set X) :=
      hDK.1.image Subtype.val continuous_subtype_val.continuousOn
    let gD : X := hDIrred.genericPoint
    have hDSpec : IsGenericPoint gD (Subtype.val '' D) := hDIrred.isGenericPoint_genericPoint hDCl
    obtain ⟨y, hyD, hyg⟩ := hDSpec.mem
    have hz_cl_y : z ∈ closure ({y.1} : Set X) := by
      have : z ∈ closure ({gD} : Set X) := hDSpec.def ▸ ⟨⟨z, hK_new_sub hzNew⟩, hzD, rfl⟩
      rwa [← hyg] at this
    have hzy : y.1 = z := by
      by_contra hne
      have h1 := coheight_add_one_le_of_mem_closure_ne hz_cl_y (Ne.symm hne)
      have h2 := hK_ht y.1 y.2
      have h3 : ((c + 1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) := by
        rw [← hz_ht]; exact (add_le_add h2 le_rfl).trans h1
      exact absurd (ENat.natCast_le_natCast.mp h3) (by omega)
    have hD_cl : closure ({(⟨z, hK_new_sub hzNew⟩ : K)} : Set K) = D := by
      apply Set.Subset.antisymm
      · exact (isClosed_of_mem_irreducibleComponents _ hDK).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hzD)
      · intro w hw
        have hwCl : w.1 ∈ closure ({gD} : Set X) := hDSpec.def ▸ ⟨w, hw, rfl⟩
        rw [← hyg, hzy] at hwCl
        have hsp : z ⤳ w.1 := specializes_iff_mem_closure.mpr hwCl
        exact specializes_iff_mem_closure.mp
          ((Topology.IsInducing.subtypeVal.specializes_iff).1 hsp)
    have hD_eq : φ C = D := by
      rw [← hD_cl]
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hwC, rfl⟩
        have hw' : w ∈ closure ({(⟨z, hzNew⟩ : K_new)} : Set K_new) := hzGen.symm ▸ hwC
        have hsp : (⟨z, hzNew⟩ : K_new) ⤳ w := specializes_iff_mem_closure.mpr hw'
        exact specializes_iff_mem_closure.mp (hsp.map (continuous_subtype_val.subtype_mk _))
      · intro w hw
        have hsp : (⟨z, hK_new_sub hzNew⟩ : K) ⤳ w := specializes_iff_mem_closure.mpr hw
        have hspX : z ⤳ w.1 := hsp.map continuous_subtype_val
        have hwNew : w.1 ∈ K_new :=
          hK_new.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hzNew)
            (specializes_iff_mem_closure.mp hspX)
        refine ⟨⟨w.1, hwNew⟩, ?_, Subtype.ext rfl⟩
        rw [← hzGen]
        exact specializes_iff_mem_closure.mp
          ((Topology.IsInducing.subtypeVal.specializes_iff).1 hspX)
    refine ⟨⟨hD_eq ▸ hDK, ⟨z, hK_new_sub hzNew⟩, hD_eq.symm ▸ hD_cl, hz_ht⟩, ?_⟩
    intro hEqC₀
    have hη_mem : (⟨η, hηK⟩ : K) ∈ φ C := hEqC₀.symm ▸ hηC
    obtain ⟨w, _, hwEq⟩ := hη_mem
    have hwVal : w.1 = η := congrArg (Subtype.val : K → X) hwEq
    have hη_in : η ∈ K_new := hwVal ▸ w.2
    rw [hK_new_eq] at hη_in
    exact hη_in hη_U_new
  have hInj : Set.InjOn φ badNew := fun C₁ _ C₂ _ hEq ↦ by
    have hincl : Function.Injective incl := fun a b h ↦ Subtype.ext (congrArg (Subtype.val : K → X) h)
    exact Set.image_injective.mpr hincl hEq
  have hFinDiff : (badK \ {C₀}).Finite := hFin.subset Set.sdiff_subset
  have hLe := Set.ncard_le_ncard_of_injOn φ hMaps hInj hFinDiff
  have hDiffCard : (badK \ {C₀}).ncard ≤ m := by
    have hC₀_mem : C₀ ∈ badK := ⟨hC₀, ⟨η, hηK⟩, hηGen, hη_ht⟩
    have h1 := Set.ncard_insert_of_notMem (a := C₀) (s := badK \ {C₀}) (fun h ↦ h.2 rfl) hFinDiff
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hC₀_mem] at h1
    change badK.ncard ≤ m + 1 at hcard
    omega
  exact hLe.trans hDiffCard

/-- Helper: transporting a path-space section from `EtaleQc E.scheme` back to `E` gives `π₀`
equality on `E \ L`. -/
private theorem sameComponent_of_restrictBase_fiber_nonempty {X : Scheme.{u}} [IsNoetherian X]
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}} (hF : IsNisnevichKanSheaf F) (E : EtaleQc X)
    (a b : (Δ[0] : SSet.{v}) ⟶ F.obj (op E))
    (eBaseE : (EtaleQc.restrictBase E).obj (EtaleQc.base E.scheme) ≅ E)
    (heBaseE : eBaseE.hom.hom.left = 𝟙 E.scheme)
    {L : Set E.scheme} (hL : IsClosed L)
    (hne : Nonempty (((nisnevichFiberSheaf ((EtaleQc.restrictBase E).op ⋙ F)
      (pairBoundary (a ≫ F.map eBaseE.hom.op) (b ≫ F.map eBaseE.hom.op))).obj
      (op (EtaleQc.openSub (EtaleQc.base E.scheme) (complOpen hL)))) _⦋0⦌)) :
    let EL : EtaleQc X := EtaleQc.openSub E (complOpen hL)
    let iEL : EL ⟶ E := EtaleQc.openSubι E (complOpen hL)
    have := hF.kan EL
    SSet.π₀.mk (SSet.yonedaEquiv (a ≫ F.map iEL.op)) =
      SSet.π₀.mk (SSet.yonedaEquiv (b ≫ F.map iEL.op)) := by
  intro EL iEL _
  let F_E : (EtaleQc E.scheme)ᵒᵖ ⥤ SSet.{v} := (EtaleQc.restrictBase E).op ⋙ F
  let EL_E : EtaleQc E.scheme := EtaleQc.openSub (EtaleQc.base E.scheme) (complOpen hL)
  let eEL : (EtaleQc.restrictBase E).obj EL_E ≅ EL :=
    { hom := EtaleQc.homMk (𝟙 (complOpen hL).toScheme) (by
        change 𝟙 _ ≫ (complOpen hL).ι ≫ E.hom = ((complOpen hL).ι ≫ 𝟙 _) ≫ E.hom
        simp)
      inv := EtaleQc.homMk (𝟙 (complOpen hL).toScheme) (by
        change 𝟙 _ ≫ ((complOpen hL).ι ≫ 𝟙 _) ≫ E.hom = (complOpen hL).ι ≫ E.hom
        simp)
      hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
      inv_hom_id := EtaleQc.hom_ext (Category.id_comp _) }
  have hCompEL : eEL.inv ≫ (EtaleQc.restrictBase E).map (EtaleQc.toBase EL_E) ≫ eBaseE.hom = iEL := by
    apply EtaleQc.hom_ext
    change 𝟙 _ ≫ ((complOpen hL).ι ≫ 𝟙 _) ≫ eBaseE.hom.hom.left = (complOpen hL).ι
    rw [heBaseE]
    simp
  have hMapEq : F.map eBaseE.hom.op ≫ F.map ((EtaleQc.restrictBase E).map (EtaleQc.toBase EL_E)).op ≫
        F.map eEL.inv.op = F.map iEL.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, Category.assoc, hCompEL]
  have := hF.kan EL
  let ζ₁ : (∂Δ[1] : SSet.{v}) ⟶ F_E.obj (op EL_E) :=
    pairBoundary (a ≫ F.map eBaseE.hom.op) (b ≫ F.map eBaseE.hom.op) ≫
      F_E.map (EtaleQc.toBase EL_E).op
  have hpb_eq : ζ₁ ≫ F.map eEL.inv.op =
      pairBoundary (a ≫ F.map iEL.op) (b ≫ F.map iEL.op) := by
    calc ζ₁ ≫ F.map eEL.inv.op
        = pairBoundary (a ≫ F.map eBaseE.hom.op) (b ≫ F.map eBaseE.hom.op) ≫
            (F.map ((EtaleQc.restrictBase E).map (EtaleQc.toBase EL_E)).op ≫ F.map eEL.inv.op) :=
          Category.assoc _ _ _
      _ = pairBoundary
            (a ≫ F.map eBaseE.hom.op ≫
              F.map ((EtaleQc.restrictBase E).map (EtaleQc.toBase EL_E)).op ≫ F.map eEL.inv.op)
            (b ≫ F.map eBaseE.hom.op ≫
              F.map ((EtaleQc.restrictBase E).map (EtaleQc.toBase EL_E)).op ≫ F.map eEL.inv.op) := by
          rw [pairBoundary_naturality, Category.assoc, Category.assoc]
      _ = pairBoundary (a ≫ F.map iEL.op) (b ≫ F.map iEL.op) := by rw [hMapEq]
  obtain ⟨vG⟩ := hne
  let w : (relFiber (boundary 1).ι (pairBoundary (a ≫ F.map iEL.op) (b ≫ F.map iEL.op))) _⦋0⦌ :=
    (relFiberMap (boundary 1).ι ζ₁ (F.map eEL.inv.op) ≫
      eqToHom (congrArg (relFiber (boundary 1).ι) hpb_eq)).app (op ⦋0⦌) vG
  exact sameComponent_of_relFiber_pairBoundary_nonempty ⟨w⟩

/-- **Main inductive vanishing theorem (DAG XI Theorem 2.19 / HTT Remark 7.2.4.22).**
For every `c : ℕ`, every Noetherian scheme `X`, every `k : ℕ` with `c ≤ k + 1`, and every locally
`k`-connective Nisnevich Kan sheaf `F` on `EtaleQc X`, there exists a closed subset `K ⊆ X` whose
points all have `Order.coheight x ≥ c` such that `F(X \ K)` is nonempty. -/
theorem exists_section_away_from_coheight (c : ℕ) :
    ∀ {X : Scheme.{u}} [IsNoetherian X] {k : ℕ} (_ : c ≤ k + 1)
      {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}},
      IsNisnevichKanSheaf F → IsLocallyNisnevichConnective F k →
      ∃ (K : Set X) (hK : IsClosed K),
        (∀ x ∈ K, (c : ℕ∞) ≤ Order.coheight x) ∧
        Nonempty ((F.obj (op (EtaleQc.openSub (EtaleQc.base X) (complOpen hK)))) _⦋0⦌) := by
  induction c with
  | zero =>
    intro X _ k _ F hF _
    have hUn : (complOpen (isClosed_univ (X := X)) : Set X) = ∅ := Set.compl_univ
    let e := openSubBotIso (EtaleQc.base X) hUn
    have := hF.kan (EtaleQc.bot X)
    obtain ⟨v⟩ := nonempty_obj0_of_isWeaklyContractible hF.empty_contractible
    exact ⟨Set.univ, isClosed_univ, fun _ _ ↦ zero_le, ⟨(F.map e.hom.op).app (op ⦋0⦌) v⟩⟩
  | succ c ih =>
    intro X _ k hck F hF hConn
    -- Obtain `K` with `∀ x ∈ K, c ≤ coheight x` and a section on `X \ K`.
    obtain ⟨K₀, hK₀, hK₀_ht, hK₀_ne⟩ := ih (Nat.le_of_succ_le hck) hF hConn
    -- Define the finite set of irreducible components of `K` whose generic point has coheight `c`.
    let badComps (K : Set X) : Set (Set K) :=
      Set.ofPred fun C ↦ C ∈ irreducibleComponents K ∧
        ∃ η : K, closure ({η} : Set K) = C ∧ Order.coheight η.1 = c
    -- Induct on an upper bound `m` on `(badComps K).ncard`.
    suffices hElim : ∀ (m : ℕ) (K : Set X) (hK : IsClosed K),
        (∀ x ∈ K, (c : ℕ∞) ≤ Order.coheight x) →
        Nonempty ((F.obj (op (EtaleQc.openSub (EtaleQc.base X) (complOpen hK)))) _⦋0⦌) →
        (badComps K).ncard ≤ m →
        ∃ (K' : Set X) (hK' : IsClosed K'),
          (∀ x ∈ K', ((c + 1 : ℕ) : ℕ∞) ≤ Order.coheight x) ∧
          Nonempty ((F.obj (op (EtaleQc.openSub (EtaleQc.base X) (complOpen hK')))) _⦋0⦌) by
      exact hElim (badComps K₀).ncard K₀ hK₀ hK₀_ht hK₀_ne le_rfl
    intro m
    induction m with
    | zero =>
      intro K hK hK_ht hK_ne hcard
      refine ⟨K, hK, fun x hx ↦ ?_, hK_ne⟩
      have hFin : (badComps K).Finite :=
        NoetherianSpace.finite_irreducibleComponents.subset (fun _ h ↦ h.1)
      have hEmpty : badComps K = ∅ := (Set.ncard_eq_zero hFin).mp (Nat.le_zero.mp hcard)
      -- Every `x ∈ K` lies in some irreducible component `C = closure {η}` of `K`.
      let C := irreducibleComponent (⟨x, hx⟩ : K)
      have hCK : C ∈ irreducibleComponents K := irreducibleComponent_mem_irreducibleComponents _
      have hxC : (⟨x, hx⟩ : K) ∈ C := mem_irreducibleComponent
      have hCl : IsClosed (Subtype.val '' C : Set X) :=
        hK.isClosedEmbedding_subtypeVal.isClosedMap C (isClosed_of_mem_irreducibleComponents _ hCK)
      have hIrred : IsIrreducible (Subtype.val '' C : Set X) :=
        hCK.1.image Subtype.val continuous_subtype_val.continuousOn
      let g : X := hIrred.genericPoint
      have hSpec : IsGenericPoint g (Subtype.val '' C) := hIrred.isGenericPoint_genericPoint hCl
      obtain ⟨η, hηC, hηg⟩ := hSpec.mem
      have hηGen : closure ({η} : Set K) = C := by
        apply Set.Subset.antisymm
        · exact (isClosed_of_mem_irreducibleComponents _ hCK).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr hηC)
        · intro z hz
          have hzCl : z.1 ∈ closure ({g} : Set X) := hSpec.def ▸ ⟨z, hz, rfl⟩
          rw [← hηg] at hzCl
          have hsp : η.1 ⤳ z.1 := specializes_iff_mem_closure.mpr hzCl
          exact specializes_iff_mem_closure.mp
            ((Topology.IsInducing.subtypeVal.specializes_iff).1 hsp)
      have hη_ge : (c : ℕ∞) ≤ Order.coheight η.1 := hK_ht η.1 η.2
      have hη_ne : Order.coheight η.1 ≠ (c : ℕ∞) := fun heq ↦ by
        have hmem : C ∈ badComps K := ⟨hCK, η, hηGen, heq⟩
        rw [hEmpty] at hmem
        exact hmem
      have hη_succ : ((c + 1 : ℕ) : ℕ∞) ≤ Order.coheight η.1 := by
        have hlt : (c : ℕ∞) < Order.coheight η.1 := lt_of_le_of_ne hη_ge hη_ne.symm
        exact Order.add_one_le_of_lt hlt
      have hx_cl : x ∈ closure ({η.1} : Set X) := by
        have hx' : (⟨x, hx⟩ : K) ∈ closure ({η} : Set K) := hηGen.symm ▸ hxC
        exact specializes_iff_mem_closure.mp
          ((specializes_iff_mem_closure.mpr hx').map continuous_subtype_val)
      exact hη_succ.trans (coheight_le_of_mem_closure hx_cl)
    | succ m ihm =>
      intro K hK hK_ht hK_ne hcard
      by_cases hEmpty : badComps K = ∅
      · exact ihm K hK hK_ht hK_ne (by rw [hEmpty, Set.ncard_empty]; exact Nat.zero_le m)
      have hNonempty : (badComps K).Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨C₀, hC₀_bad⟩ := hNonempty
      obtain ⟨hC₀, ⟨η, hηK⟩, hηGen, hη_ht⟩ := hC₀_bad
      -- Use local `k`-connectivity at `m = 0` (`0 ≤ k` since `c + 1 ≤ k + 1`) to get an étale
      -- neighborhood `pV : V ⟶ EtaleQc.base X` lifting `Spec(κ(η))` with a vertex `gV : Δ[0] ⟶ F(V)`.
      obtain ⟨V, pV, tV, htV, gV, _⟩ :=
        hConn (EtaleQc.base X) η 0 (Nat.zero_le k) (emptyBoundary _)
      -- Apply `exists_local_nisnevichSquare_at_component` to get a local Nisnevich distinguished
      -- square `(j₀ : U₀ \ K ↪ U₀, p'' : V'' ⟶ U₀)` around `η`.
      have hηC : (⟨η, hηK⟩ : K) ∈ C₀ := hηGen ▸ subset_closure rfl
      let pV_sch : V.scheme ⟶ X := pV.hom.left
      have : Etale pV_sch := inferInstanceAs (Etale pV.hom.left)
      obtain ⟨U₀, hηU₀, hKU₀, V'', p'', hp''_fac, x', hx'_eq, hDist₀⟩ :=
        exists_local_nisnevichSquare_at_component pV_sch hK hC₀ hηK hηC hηGen tV htV
      -- Put `V''` and `E = pullback j₀ p''` into `EtaleQc X`.
      let j₀ := (complOpen (hK.preimage U₀.ι.continuous)).ι
      have : NoetherianSpace V''.toScheme := V''.ι.isOpenEmbedding.isInducing.noetherianSpace
      have : CompactSpace V''.toScheme := inferInstance
      have : Etale (V''.ι ≫ V.hom) := inferInstance
      have : Etale p'' := hDist₀.etale
      let V''_qc : EtaleQc X := EtaleQc.mk (V''.ι ≫ V.hom)
      let U₀_qc : EtaleQc X := EtaleQc.openSub (EtaleQc.base X) U₀
      let W₀_qc : EtaleQc X := EtaleQc.openSub U₀_qc (complOpen (hK.preimage U₀.ι.continuous))
      let j₀_qc : W₀_qc ⟶ U₀_qc := EtaleQc.openSubι U₀_qc (complOpen (hK.preimage U₀.ι.continuous))
      have hpV_eq : pV_sch = V.hom :=
        (Category.comp_id pV_sch).symm.trans (EtaleQc.hom_w pV)
      let p''_qc : V''_qc ⟶ U₀_qc := EtaleQc.homMk p'' (by
        change p'' ≫ U₀.ι ≫ 𝟙 X = V''.ι ≫ V.hom
        rw [Category.comp_id, hp''_fac, hpV_eq])
      let E_qc : EtaleQc X := EtaleQc.pb j₀_qc p''_qc
      -- Pull back our two vertices `f` (from `X \ K`) and `gV` (from `V`) to `E_qc`.
      let W_open : X.Opens := complOpen hK
      let W_qc : EtaleQc X := EtaleQc.openSub (EtaleQc.base X) W_open
      obtain ⟨f₀⟩ := hK_ne
      let f_map : (Δ[0] : SSet.{v}) ⟶ F.obj (op W_qc) := SSet.yonedaEquiv.symm f₀
      have hW₀_to_W_range : Set.range (j₀ ≫ U₀.ι) ⊆ Set.range W_open.ι := by
        rintro _ ⟨w, rfl⟩
        have hw : j₀ w ∈ complOpen (hK.preimage U₀.ι.continuous) :=
          (Scheme.Opens.opensRange_ι _).le ⟨w, rfl⟩
        exact (Scheme.Opens.opensRange_ι W_open).ge hw
      let W₀_to_W_sch : (complOpen (hK.preimage U₀.ι.continuous)).toScheme ⟶ W_open.toScheme :=
        IsOpenImmersion.lift W_open.ι (j₀ ≫ U₀.ι) hW₀_to_W_range
      let W₀_to_W : W₀_qc ⟶ W_qc :=
        EtaleQc.homMk W₀_to_W_sch (by
          change W₀_to_W_sch ≫ W_open.ι ≫ 𝟙 X = j₀ ≫ U₀.ι ≫ 𝟙 X
          rw [Category.comp_id, Category.comp_id, IsOpenImmersion.lift_fac])
      let V''_to_V : V''_qc ⟶ V := EtaleQc.homMk V''.ι rfl
      let aE : (Δ[0] : SSet.{v}) ⟶ F.obj (op E_qc) :=
        f_map ≫ F.map (EtaleQc.pbFst j₀_qc p''_qc ≫ W₀_to_W).op
      let bE : (Δ[0] : SSet.{v}) ⟶ F.obj (op E_qc) :=
        gV ≫ F.map (EtaleQc.pbSnd j₀_qc p''_qc ≫ V''_to_V).op
      -- Find a closed subset `L ⊆ E_qc.scheme` with `∀ y ∈ L, c ≤ coheight y` such that `aE` and
      -- `bE` lie in the same path component on `E \ L`!
      have hFindL : ∃ (L : Set E_qc.scheme) (hL : IsClosed L),
          (∀ y ∈ L, (c : ℕ∞) ≤ Order.coheight y) ∧
          let EL : EtaleQc X := EtaleQc.openSub E_qc (complOpen hL)
          let iEL : EL ⟶ E_qc := EtaleQc.openSubι E_qc (complOpen hL)
          have := hF.kan EL
          SSet.π₀.mk (SSet.yonedaEquiv (aE ≫ F.map iEL.op)) =
            SSet.π₀.mk (SSet.yonedaEquiv (bE ≫ F.map iEL.op)) := by
        cases c with
        | zero =>
          exact ⟨Set.univ, isClosed_univ, fun _ _ ↦ zero_le,
            sameComponent_on_empty_open hF E_qc aE bE⟩
        | succ c' =>
          -- Here `c' + 1 + 1 ≤ k + 1`, so `k ≥ 1`, `c' + 1 ≤ (k - 1) + 1`, and we apply `ih` to
          -- the path-space sheaf `G = nisnevichFiberSheaf (F|_{E_qc}) (pairBoundary aE' bE')`!
          let F_E : (EtaleQc E_qc.scheme)ᵒᵖ ⥤ SSet.{v} := (EtaleQc.restrictBase E_qc).op ⋙ F
          have hFE_sheaf : IsNisnevichKanSheaf F_E := hF.restrictBase E_qc
          have hFE_conn : IsLocallyNisnevichConnective F_E ((k - 1) + 1) := by
            have hk_eq : (k - 1) + 1 = k := by omega
            rw [hk_eq]
            exact hConn.restrictBase E_qc
          let eBaseE : (EtaleQc.restrictBase E_qc).obj (EtaleQc.base E_qc.scheme) ≅ E_qc :=
            { hom := EtaleQc.homMk (𝟙 E_qc.scheme) (Category.id_comp _)
              inv := EtaleQc.homMk (𝟙 E_qc.scheme) (Category.id_comp _)
              hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
              inv_hom_id := EtaleQc.hom_ext (Category.id_comp _) }
          let G := nisnevichFiberSheaf F_E
            (pairBoundary (aE ≫ F.map eBaseE.hom.op) (bE ≫ F.map eBaseE.hom.op))
          have hG_sheaf : IsNisnevichKanSheaf G := nisnevichFiberSheaf_isNisnevichKanSheaf hFE_sheaf _
          have hG_conn : IsLocallyNisnevichConnective G (k - 1) :=
            hFE_conn.nisnevichFiberSheaf_sub _
          obtain ⟨L, hL, hL_ht, hG_ne⟩ := ih (by omega) hG_sheaf hG_conn
          exact ⟨L, hL, hL_ht,
            sameComponent_of_restrictBase_fiber_nonempty hF E_qc aE bE eBaseE rfl hL hG_ne⟩
      -- Shrink the distinguished square to avoid `L`, getting `(j_new : X \ K ↪ U_new, p₁ : V₁ ⟶ U_new)`!
      obtain ⟨L, hL, hL_ht, hSame_EL⟩ := hFindL
      obtain ⟨U_new, hK_le, hη_U_new, V₁, _, p₁, hp₁_fac, hDist_new, e_pb, he_snd, he_fst⟩ :=
        shrink_nisnevichSquare_avoiding_closed hK hηK hη_ht p'' x' hx'_eq hDist₀ hL hL_ht
      let U_new_qc : EtaleQc X := EtaleQc.openSub (EtaleQc.base X) U_new
      have : NoetherianSpace V₁.toScheme := V₁.ι.isOpenEmbedding.isInducing.noetherianSpace
      have : CompactSpace V₁.toScheme := inferInstance
      have : Etale (V₁.ι ≫ V''.ι ≫ V.hom) := inferInstance
      let V₁_qc : EtaleQc X := EtaleQc.mk (V₁.ι ≫ V''.ι ≫ V.hom)
      let j_new : (complOpen hK).toScheme ⟶ U_new.toScheme :=
        IsOpenImmersion.lift U_new.ι (complOpen hK).ι
          (by
            have h1 : Set.range (complOpen hK).ι = (complOpen hK : Set X) :=
              congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι (complOpen hK))
            have h2 : Set.range U_new.ι = (U_new : Set X) :=
              congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι U_new)
            rw [h1, h2]; exact hK_le)
      have hj_new_fac : j_new ≫ U_new.ι = (complOpen hK).ι :=
        IsOpenImmersion.lift_fac U_new.ι (complOpen hK).ι _
      let j_new_qc : W_qc ⟶ U_new_qc := EtaleQc.homMk j_new (by
        change j_new ≫ U_new.ι ≫ 𝟙 X = (complOpen hK).ι ≫ 𝟙 X
        rw [Category.comp_id, Category.comp_id, hj_new_fac])
      let p₁_qc : V₁_qc ⟶ U_new_qc := EtaleQc.homMk p₁ (by
        change p₁ ≫ U_new.ι ≫ 𝟙 X = V₁.ι ≫ V''.ι ≫ V.hom
        rw [Category.comp_id, hp₁_fac, hp''_fac, hpV_eq])
      -- Apply homotopy Cartesianness of `F` on `(j_new_qc, p₁_qc)`!
      have hHC_new := hF.distinguished j_new_qc p₁_qc hDist_new
      let EL : EtaleQc X := EtaleQc.openSub E_qc (complOpen hL)
      let e_qc : EtaleQc.pb j_new_qc p₁_qc ⟶ EL := EtaleQc.homMk e_pb (by
        change e_pb ≫ (complOpen hL).ι ≫ pullback.fst j₀ p'' ≫ j₀ ≫ U₀.ι ≫ 𝟙 X =
          pullback.fst j_new p₁ ≫ (complOpen hK).ι ≫ 𝟙 X
        simp only [Category.comp_id]
        exact he_fst)
      let V₁_to_V : V₁_qc ⟶ V := EtaleQc.homMk (V₁.ι ≫ V''.ι) rfl
      have hFst_comm : e_qc ≫ EtaleQc.openSubι E_qc (complOpen hL) ≫
            EtaleQc.pbFst j₀_qc p''_qc ≫ W₀_to_W = EtaleQc.pbFst j_new_qc p₁_qc := by
        apply EtaleQc.hom_ext
        apply (cancel_mono W_open.ι).mp
        change e_pb ≫ (complOpen hL).ι ≫ pullback.fst j₀ p'' ≫ W₀_to_W_sch ≫ W_open.ι =
          pullback.fst j_new p₁ ≫ W_open.ι
        rw [IsOpenImmersion.lift_fac]
        exact he_fst
      have hSnd_comm : e_qc ≫ EtaleQc.openSubι E_qc (complOpen hL) ≫
            EtaleQc.pbSnd j₀_qc p''_qc ≫ V''_to_V = EtaleQc.pbSnd j_new_qc p₁_qc ≫ V₁_to_V := by
        apply EtaleQc.hom_ext
        change e_pb ≫ (complOpen hL).ι ≫ pullback.snd j₀ p'' ≫ V''.ι =
          pullback.snd j_new p₁ ≫ V₁.ι ≫ V''.ι
        calc e_pb ≫ (complOpen hL).ι ≫ pullback.snd j₀ p'' ≫ V''.ι
            = (e_pb ≫ (complOpen hL).ι ≫ pullback.snd j₀ p'') ≫ V''.ι :=
              (congrArg (e_pb ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
          _ = (pullback.snd j_new p₁ ≫ V₁.ι) ≫ V''.ι := congrArg (· ≫ V''.ι) he_snd
          _ = pullback.snd j_new p₁ ≫ V₁.ι ≫ V''.ι := Category.assoc _ _ _
      have := hF.kan U_new_qc; have := hF.kan W_qc; have := hF.kan V₁_qc
      have := hF.kan (EtaleQc.pb j_new_qc p₁_qc); have := hF.kan EL
      have hSame_pb : SSet.π₀.mk (SSet.yonedaEquiv (f_map ≫ F.map (EtaleQc.pbFst j_new_qc p₁_qc).op)) =
          SSet.π₀.mk (SSet.yonedaEquiv
            ((gV ≫ F.map V₁_to_V.op) ≫ F.map (EtaleQc.pbSnd j_new_qc p₁_qc).op)) := by
        have hMap := congrArg (SSet.mapπ₀ (F.map e_qc.op)) hSame_EL
        have hL_eq : (aE ≫ F.map (EtaleQc.openSubι E_qc (complOpen hL)).op) ≫ F.map e_qc.op =
            f_map ≫ F.map (EtaleQc.pbFst j_new_qc p₁_qc).op := by
          dsimp only [aE]
          rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp,
            Category.assoc, hFst_comm]
        have hR_eq : (bE ≫ F.map (EtaleQc.openSubι E_qc (complOpen hL)).op) ≫ F.map e_qc.op =
            (gV ≫ F.map V₁_to_V.op) ≫ F.map (EtaleQc.pbSnd j_new_qc p₁_qc).op := by
          dsimp only [bE]
          rw [Category.assoc, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
            ← F.map_comp, ← op_comp, ← op_comp, ← op_comp, Category.assoc, hSnd_comm]
        have h1 : SSet.mapπ₀ (F.map e_qc.op)
            (SSet.π₀.mk (SSet.yonedaEquiv (aE ≫ F.map (EtaleQc.openSubι E_qc (complOpen hL)).op))) =
            SSet.π₀.mk (SSet.yonedaEquiv (f_map ≫ F.map (EtaleQc.pbFst j_new_qc p₁_qc).op)) := by
          rw [← hL_eq]; rfl
        have h2 : SSet.mapπ₀ (F.map e_qc.op)
            (SSet.π₀.mk (SSet.yonedaEquiv (bE ≫ F.map (EtaleQc.openSubι E_qc (complOpen hL)).op))) =
            SSet.π₀.mk (SSet.yonedaEquiv
              ((gV ≫ F.map V₁_to_V.op) ≫ F.map (EtaleQc.pbSnd j_new_qc p₁_qc).op)) := by
          rw [← hR_eq]; rfl
        exact h1.symm.trans (hMap.trans h2)
      obtain ⟨f_new, _⟩ := exists_vertex_sameComponent_of_isHomotopyCartesian
        hHC_new f_map (gV ≫ F.map V₁_to_V.op) hSame_pb
      -- Now `K_new := (U_new : Set X)ᶜ` is closed, `K_new ⊆ K`, `η ∉ K_new`, and `badComps K_new`
      -- has strictly smaller cardinality!
      let K_new : Set X := (U_new : Set X)ᶜ
      have hK_new : IsClosed K_new := U_new.isOpen.isClosed_compl
      have hK_new_sub : K_new ⊆ K := fun z hz ↦ by
        by_contra hnotK
        exact hz (hK_le hnotK)
      have hK_new_ht : ∀ z ∈ K_new, (c : ℕ∞) ≤ Order.coheight z :=
        fun z hz ↦ hK_ht z (hK_new_sub hz)
      have hK_new_ne :
          Nonempty ((F.obj (op (EtaleQc.openSub (EtaleQc.base X) (complOpen hK_new)))) _⦋0⦌) := by
        have hU_eq : (complOpen (X := X) hK_new : X.Opens) = U_new := by
          apply TopologicalSpace.Opens.ext; exact compl_compl (U_new : Set X)
        exact hU_eq.symm ▸ ⟨SSet.yonedaEquiv f_new⟩
      have hCard_le : (badComps K_new).ncard ≤ m :=
        badComps_ncard_le_pred hK hK_ht hC₀ hηK hηGen hη_ht rfl hK_le hη_U_new hcard
      exact ihm K_new hK_new hK_new_ht hK_new_ne hCard_le

/-- **Nisnevich Vanishing Theorem — Global Sections (HTT Remark 7.2.4.22 / DAG XI Theorem 2.19).**
Let `X` be a Noetherian scheme of Krull dimension at most `d`, and let `F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}`
be a Nisnevich Kan sheaf that is locally `d`-connective. Then `F(X)` is nonempty. -/
theorem nonempty_globalSections_of_locallyNisnevichConnective {X : Scheme.{u}} [IsNoetherian X]
    {d : ℕ} (hX : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}}
    (hF : IsNisnevichKanSheaf F) (hConn : IsLocallyNisnevichConnective F d) :
    Nonempty ((F.obj (op (EtaleQc.base X))) _⦋0⦌) := by
  obtain ⟨K, hK, hK_ht, hne⟩ := exists_section_away_from_coheight (d + 1) le_rfl hF hConn
  have hK_emp : K = ∅ := eq_empty_of_forall_coheight_ge_succ hX hK_ht
  have hComp : (complOpen hK : Set X) = Set.univ := by
    change Kᶜ = Set.univ; rw [hK_emp, Set.compl_empty]
  let e := openSubTopIso hComp
  exact hne.map ((F.map e.inv.op).app (op ⦋0⦌))

/-- An étale morphism of schemes does not increase topological Krull dimension. -/
theorem topologicalKrullDim_le_of_etale {Y X : Scheme.{u}} (f : Y ⟶ X) [Etale f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  have := locallyQuasiFinite_of_etale f
  have hMono := strictMono_of_locallyQuasiFinite f
  refine iSup_le fun p ↦ ?_
  have hMap : StrictMono (fun C : IrreducibleCloseds Y ↦
      (⟨closure ({f C.isIrreducible'.genericPoint} : Set X),
        isIrreducible_singleton.closure, isClosed_closure⟩ : IrreducibleCloseds X)) := by
    intro C₁ C₂ hlt
    let x₁ := C₁.isIrreducible'.genericPoint
    let x₂ := C₂.isIrreducible'.genericPoint
    have hSpec₁ := C₁.isIrreducible'.isGenericPoint_genericPoint C₁.isClosed'
    have hSpec₂ := C₂.isIrreducible'.isGenericPoint_genericPoint C₂.isClosed'
    have hx₁_le : x₁ ≤ x₂ := by
      apply Scheme.le_iff_specializes.mpr
      apply specializes_iff_mem_closure.mpr
      rw [hSpec₂.def]
      exact hlt.le hSpec₁.mem
    have hx₁_lt : x₁ < x₂ := lt_of_le_not_ge hx₁_le fun hge ↦ hlt.not_ge (by
      intro z hz
      have hzCl : z ∈ closure ({x₂} : Set Y) := hSpec₂.def ▸ hz
      have hsp : x₂ ⤳ z := specializes_iff_mem_closure.mpr hzCl
      have hsp' : x₁ ⤳ z := (Scheme.le_iff_specializes.mp hge).trans hsp
      have hzMem : z ∈ closure ({x₁} : Set Y) := specializes_iff_mem_closure.mp hsp'
      rw [hSpec₁.def] at hzMem
      exact hzMem)
    have hg_lt : f x₁ < f x₂ := hMono hx₁_lt
    have hg_le : closure ({f x₁} : Set X) ⊆ closure ({f x₂} : Set X) :=
      isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp
          (Scheme.le_iff_specializes.mp hg_lt.le)))
    refine lt_of_le_not_ge hg_le fun hge ↦ hg_lt.not_ge ?_
    exact Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr (hge (subset_closure rfl)))
  let q := p.map _ hMap
  have hq : ((q.length : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    le_iSup (fun s : LTSeries (IrreducibleCloseds X) ↦ (s.length : WithBot ℕ∞)) q
  simpa [q] using hq

/-- **Nisnevich Vanishing Theorem — Sections over every `U ∈ EtaleQc X`.**
Let `X` be a Noetherian scheme of Krull dimension at most `d`, and let `F` be a locally
`d`-connective Nisnevich Kan sheaf on `EtaleQc X`. Then `F(U)` is nonempty for every
`U ∈ EtaleQc X`. -/
theorem nonempty_sections_of_locallyNisnevichConnective {X : Scheme.{u}} [IsNoetherian X]
    {d : ℕ} (hX : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}}
    (hF : IsNisnevichKanSheaf F) (hConn : IsLocallyNisnevichConnective F d)
    (U : EtaleQc X) :
    Nonempty ((F.obj (op U)) _⦋0⦌) := by
  have hU_dim : topologicalKrullDim U.scheme ≤ ((d : ℕ∞) : WithBot ℕ∞) :=
    (topologicalKrullDim_le_of_etale U.hom).trans hX
  have hne := nonempty_globalSections_of_locallyNisnevichConnective hU_dim
    (hF.restrictBase U) (hConn.restrictBase U)
  let e : (EtaleQc.restrictBase U).obj (EtaleQc.base U.scheme) ≅ U :=
    { hom := EtaleQc.homMk (𝟙 U.scheme) (Category.id_comp _)
      inv := EtaleQc.homMk (𝟙 U.scheme) (Category.id_comp _)
      hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
      inv_hom_id := EtaleQc.hom_ext (Category.id_comp _) }
  exact hne.map ((F.map e.inv.op).app (op ⦋0⦌))

/-- **Higher-connectivity Nisnevich Vanishing Theorem (analogue of HTT Cor. 7.2.4.16/17).**
If `X` is Noetherian of Krull dimension `≤ d` and `F` is a locally `(k + d)`-connective Nisnevich
Kan sheaf on `EtaleQc X`, then `F(U)` is `k`-connective (`IsKanConnective (F.obj (op U)) k`) for
every `U ∈ EtaleQc X`. -/
theorem isKanConnective_sections_of_locallyNisnevichConnective {X : Scheme.{u}} [IsNoetherian X]
    {d : ℕ} (hX : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    {F : (EtaleQc X)ᵒᵖ ⥤ SSet.{v}}
    (hF : IsNisnevichKanSheaf F) {k : ℕ} (hConn : IsLocallyNisnevichConnective F (k + d))
    (U : EtaleQc X) :
    IsKanConnective (F.obj (op U)) (k : ℤ) := by
  intro m hm ζ
  have hm' : m ≤ k := by exact_mod_cast hm
  let F_U := (EtaleQc.restrictBase U).op ⋙ F
  let e : (EtaleQc.restrictBase U).obj (EtaleQc.base U.scheme) ≅ U :=
    { hom := EtaleQc.homMk (𝟙 U.scheme) (Category.id_comp _)
      inv := EtaleQc.homMk (𝟙 U.scheme) (Category.id_comp _)
      hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
      inv_hom_id := EtaleQc.hom_ext (Category.id_comp _) }
  let ζ' : (∂Δ[m] : SSet.{v}) ⟶ F_U.obj (op (EtaleQc.base U.scheme)) := ζ ≫ F.map e.hom.op
  have hFU_sheaf := hF.restrictBase U
  have hFU_conn : IsLocallyNisnevichConnective F_U (d + m) :=
    (hConn.restrictBase U).mono (by omega)
  let G := nisnevichFiberSheaf F_U ζ'
  have hG_sheaf := nisnevichFiberSheaf_isNisnevichKanSheaf hFU_sheaf ζ'
  have hG_conn : IsLocallyNisnevichConnective G d := hFU_conn.nisnevichFiberSheaf_sub ζ'
  have hU_dim : topologicalKrullDim U.scheme ≤ ((d : ℕ∞) : WithBot ℕ∞) :=
    (topologicalKrullDim_le_of_etale U.hom).trans hX
  obtain ⟨vG⟩ := nonempty_globalSections_of_locallyNisnevichConnective hU_dim hG_sheaf hG_conn
  obtain ⟨ψ', hψ'⟩ := relFiberVertexEquiv (boundary m).ι _ (SSet.yonedaEquiv.symm vG)
  refine ⟨ψ' ≫ F.map e.inv.op, ?_⟩
  rw [← Category.assoc, hψ']
  dsimp only [ζ', F_U]
  have hid : (EtaleQc.toBase (EtaleQc.base U.scheme)) = 𝟙 (EtaleQc.base U.scheme) :=
    EtaleQc.hom_ext rfl
  rw [hid, op_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, ← F.map_comp,
    ← op_comp, e.inv_hom_id, op_id, F.map_id, Category.comp_id]

end

end HigherToposTheory.NisnevichHomotopyDimension
