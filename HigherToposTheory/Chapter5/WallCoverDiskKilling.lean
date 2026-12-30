module

public import HigherToposTheory.Chapter5.CompactKanNormalizedCover
public import HigherToposTheory.Chapter5.ConnectedWallConverseAssembly
public import HigherToposTheory.Chapter5.WallCoverAttachmentComparison
public import HigherToposTheory.Chapter5.WallRelativeCoverCone

import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter5.AttachmentKillsRelativeHomology
import HigherToposTheory.Chapter5.SimplicialCoverRealization
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RingTheory.Finiteness.Basic
import all HigherToposTheory.Chapter5.AttachmentKillsRelativeHomology
import all HigherToposTheory.Chapter5.RealizationHomology
import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.WallCoverAttachmentComparison
import all HigherToposTheory.Chapter5.WallCoverRelativeHomology
import all HigherToposTheory.Chapter5.WallFiniteProjectedDisks
import all HigherToposTheory.Chapter5.WallProjectedDisks

/-!
# Killing relative cover homology by projected Wall disks

This module bridges `WallFiniteProjectedDisks`, `WallCoverAttachmentComparison`,
`WallCoverRelativeTriple`, `CompactKanNormalizedCover`, and `WallRelativeCoverCone`
for [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
(April 2017, printed pp. 422–423):

1. `coverNormalizedRelativeIntegralHomologyIso_smul_single`: under the integral comparison
   `coverNormalizedRelativeIntegralHomologyIso`, left multiplication by `MonoidAlgebra.single g 1`
   on `H_n(coverNormalizedRelative P α)` coincides with the deck transformation
   `simplicialCover.mulLeft` on the covered pair.
2. `exists_lift_simplicialCover_of_simplyConnected` and `eq_comp_mulLeft_of_comp_projection_eq`:
   any map from `TopCat.toSSet.obj Y` with `SimplyConnectedSpace Y` lifts to `simplicialCover β`
   with prescribed basepoint deck label, and any two lifts from a preconnected simplicial set
   differ by a single deck transformation `simplicialCover.mulLeft`.
3. `isZero_attachmentCoverCone_of_spanningLifts` and
   `dominatedWallStepAttachmentProvider_of_isCompactObject`: **unconditionally discharges
   `DominatedWallStepAttachmentProvider`** for every compact connected Kan complex `X` and
   every degree `m ≥ 1`.
4. `isZero_attachmentCoverCone_of_basisLifts`: when all relative cover homology outside
   degree `m + 1` vanishes and degree `m + 1` admits a finite `ℤ[G]`-basis, attaching projected
   disks representing that basis makes the normalized relative cover cone acyclic in **every**
   degree `k : ℕ`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite SSet
open HigherToposTheory.ConnectedWallConverseAssembly
open HigherToposTheory.ConnectedWallInduction
open HigherToposTheory.RelativeDiskAttachment
open HigherToposTheory.WallBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.WallCoverDiskKilling

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev integralCoefficients : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-! ### Part 1: Deck action under `coverNormalizedRelativeIntegralHomologyIso` -/

/-- The left deck transformation `g • ·` as an automorphism of `coveredAttachmentPair P α`. -/
def mulLeftPair {G : Type u} [Group G] (P : SSetPair.{u}) (α : P.right ⟶ BG G) (g : G) :
    coveredAttachmentPair P α ⟶ coveredAttachmentPair P α :=
  SSetPair.homMk (simplicialCover.mulLeft (P.hom ≫ α) g) (simplicialCover.mulLeft α g)
    (simplicialCover.mulLeft_map P.hom α g).symm

/-- Scalar multiplication by `MonoidAlgebra.single g 1` on a `MonoidAlgebra ℤ G`-module,
viewed as a morphism in `AddCommGrpCat`. -/
private def smulSingleAddHom {G : Type u} [Group G] (M : ModuleCat.{u} (MonoidAlgebra ℤ G))
    (g : G) :
    (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}).obj M ⟶
      (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}).obj M :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ MonoidAlgebra.single g (1 : ℤ) • x
      map_zero' := smul_zero _
      map_add' := smul_add _ }

/-- On `coverNormalizedChainComplex α`, left multiplication by `MonoidAlgebra.single g 1`
coincides with `SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt`. -/
private theorem smulSingle_coverNormalizedChainComplex {G : Type u} [Group G]
    {S : SSet.{u}} (α : S ⟶ BG G) (g : G) (n : ℕ)
    (x : (coverNormalizedChainComplex α).X n) :
    MonoidAlgebra.single g (1 : ℤ) • x =
      (SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u}).f n x := by
  change (MonoidAlgebra.of ℤ G g) • x = _
  exact moduleOfGroupAction_of_smul
    (((simplicialCover α).normalizedChainComplex coeffInt.{u}).X n)
    (fun h ↦ (SSet.normalizedChainComplexMap (simplicialCover.mulLeft α h) coeffInt.{u}).f n)
    (by
      have h : SSet.normalizedChainComplexMap (simplicialCover.mulLeft α 1) coeffInt.{u} = 𝟙 _ := by
        simp [simplicialCover.mulLeft_one, SSet.normalizedChainComplexMap]
      exact HomologicalComplex.congr_hom h n)
    (fun a b ↦ by
      have h : SSet.normalizedChainComplexMap (simplicialCover.mulLeft α (a * b)) coeffInt.{u} =
          SSet.normalizedChainComplexMap (simplicialCover.mulLeft α b) coeffInt.{u} ≫
          SSet.normalizedChainComplexMap (simplicialCover.mulLeft α a) coeffInt.{u} := by
        rw [simplicialCover.mulLeft_mul]
        exact (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_comp _ _
      exact HomologicalComplex.congr_hom h n)
    g x

/-- On any `ChainComplex (ModuleCat (MonoidAlgebra ℤ G))`, left multiplication by
`MonoidAlgebra.single g 1` is a chain map in `AddCommGrpCat`. -/
private def smulSingleChainMap {G : Type u} [Group G]
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (g : G) :
    (forgetCoverComplex G).obj C ⟶ (forgetCoverComplex G).obj C where
  f n := smulSingleAddHom (C.X n) g
  comm' i j _ := by
    apply ConcreteCategory.hom_ext
    intro (x : C.X i)
    change (C.d i j).hom (MonoidAlgebra.single g (1 : ℤ) • x) =
      MonoidAlgebra.single g (1 : ℤ) • ((C.d i j).hom x)
    exact map_smul (C.d i j).hom _ x

private theorem smulSingleChainMap_homology {G : Type u} [Group G]
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (g : G) (n : ℕ) :
    smulSingleAddHom (C.homology n) g ≫
        ((C.sc n).mapHomologyIso (forgetCoverModule G)).inv =
      ((C.sc n).mapHomologyIso (forgetCoverModule G)).inv ≫
        homologyMap (smulSingleChainMap C g) n := by
  let U := forgetCoverModule G
  let S := C.sc n
  have hpi : Epi (U.map S.homologyπ) :=
    (AddCommGrpCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance)
  apply (cancel_epi (U.map S.homologyπ)).1
  have hL : U.map S.homologyπ ≫ smulSingleAddHom (C.homology n) g =
      smulSingleAddHom S.cycles g ≫ U.map S.homologyπ := by
    apply ConcreteCategory.hom_ext
    intro (x : S.cycles)
    change MonoidAlgebra.single g (1 : ℤ) • (S.homologyπ.hom x) =
      S.homologyπ.hom (MonoidAlgebra.single g (1 : ℤ) • x)
    exact (map_smul S.homologyπ.hom _ x).symm
  have hnat_pi : U.map S.homologyπ ≫ (S.mapHomologyIso U).inv =
      (S.mapCyclesIso U).inv ≫ (S.map U).homologyπ := by
    let H := S.homologyData.left
    have hπ := U.congr_map (H.homologyπ_comp_homologyIso_hom)
    simp only [U.map_comp] at hπ
    simp only [H.mapHomologyIso_eq, H.mapCyclesIso_eq, Iso.trans_inv, Functor.mapIso_inv,
      Iso.symm_inv, Category.assoc]
    rw [← Category.assoc (U.map S.homologyπ), hπ, Category.assoc]
    exact congrArg (U.map H.cyclesIso.hom ≫ ·) (H.map U).π_comp_homologyIso_inv
  have hcy : (S.mapCyclesIso U).hom ≫ U.map S.iCycles = (S.map U).iCycles :=
    ShortComplex.mapCyclesIso_hom_iCycles S U
  have hcyc_comm : smulSingleAddHom S.cycles g ≫ (S.mapCyclesIso U).inv =
      (S.mapCyclesIso U).inv ≫
        ShortComplex.cyclesMap ((shortComplexFunctor _ _ n).map (smulSingleChainMap C g)) := by
    apply (cancel_mono (S.map U).iCycles).1
    have hci : ShortComplex.cyclesMap ((shortComplexFunctor _ _ n).map (smulSingleChainMap C g)) ≫
        (S.map U).iCycles = (S.map U).iCycles ≫ smulSingleAddHom (C.X n) g :=
      ShortComplex.cyclesMap_i
        ((shortComplexFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) n).map (smulSingleChainMap C g))
    have h1 : (S.mapCyclesIso U).inv ≫ (S.map U).iCycles = U.map S.iCycles := by
      rw [← hcy, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hci, reassoc_of% h1, h1]
    apply ConcreteCategory.hom_ext
    intro (x : S.cycles)
    change S.iCycles.hom (MonoidAlgebra.single g (1 : ℤ) • x) =
      MonoidAlgebra.single g (1 : ℤ) • (S.iCycles.hom x)
    exact map_smul S.iCycles.hom _ x
  calc
    U.map S.homologyπ ≫ smulSingleAddHom (C.homology n) g ≫ (S.mapHomologyIso U).inv =
        smulSingleAddHom S.cycles g ≫ U.map S.homologyπ ≫ (S.mapHomologyIso U).inv := by
      rw [← Category.assoc, hL, Category.assoc]
    _ = smulSingleAddHom S.cycles g ≫ (S.mapCyclesIso U).inv ≫ (S.map U).homologyπ := by
      rw [hnat_pi]
    _ = (S.mapCyclesIso U).inv ≫
        ShortComplex.cyclesMap ((shortComplexFunctor _ _ n).map (smulSingleChainMap C g)) ≫
          (S.map U).homologyπ := by
      rw [← Category.assoc, hcyc_comm, Category.assoc]
    _ = (S.mapCyclesIso U).inv ≫ (S.map U).homologyπ ≫
        homologyMap (smulSingleChainMap C g) n := by
      congr 1
      exact (ShortComplex.homologyπ_naturality _).symm
    _ = U.map S.homologyπ ≫ (S.mapHomologyIso U).inv ≫
        homologyMap (smulSingleChainMap C g) n := by
      rw [← Category.assoc, ← hnat_pi, Category.assoc]

/-- Under `coverNormalizedRelativeIntegralHomologyIso`, left scalar multiplication by
`MonoidAlgebra.single g 1` agrees with the deck transformation `mulLeftPair P α g` on
integral relative homology of the covered pair. -/
theorem coverNormalizedRelativeIntegralHomologyIso_smul_single
    {G : Type u} [Group G] (P : SSetPair.{u}) (α : P.right ⟶ BG G) (n : ℕ) (g : G)
    (y : (coverNormalizedRelative P α).homology n) :
    (coverNormalizedRelativeIntegralHomologyIso P α n).hom (MonoidAlgebra.single g (1 : ℤ) • y) =
      SSetPair.homologyMap (mulLeftPair P α g) (AddCommGrpCat.of (ULift.{u} ℤ)) n
        ((coverNormalizedRelativeIntegralHomologyIso P α n).hom y) := by
  let U := forgetCoverModule G
  let F := forgetCoverComplex G
  let C := coverNormalizedRelative P α
  let A := coveredAttachmentPair P α
  have hchain : smulSingleChainMap C g ≫ (coverNormalizedRelativeUnderlyingIso P α).hom =
      (coverNormalizedRelativeUnderlyingIso P α).hom ≫
        SSetPair.normalizedRelativeMap coeffInt.{u} (mulLeftPair P α g) := by
    let i := coverNormalizedChainComplexMap P.hom α
    have hi : F.map (cokernel.π i) = cokernel.π (F.map i) ≫ (PreservesCokernel.iso F i).inv :=
      (Iso.eq_comp_inv (PreservesCokernel.iso F i)).2 (PreservesCokernel.π_iso_hom F i)
    have : Epi (F.map (coverNormalizedRelativeπ P α)) := by
      change Epi (F.map (cokernel.π i))
      rw [hi]
      infer_instance
    apply (cancel_epi (F.map (coverNormalizedRelativeπ P α))).1
    have hpi_smul : F.map (coverNormalizedRelativeπ P α) ≫ smulSingleChainMap C g =
        smulSingleChainMap (coverNormalizedChainComplex α) g ≫
          F.map (coverNormalizedRelativeπ P α) := by
      ext k (x : (coverNormalizedChainComplex α).X k)
      change MonoidAlgebra.single g (1 : ℤ) • (((coverNormalizedRelativeπ P α).f k).hom x) =
        ((coverNormalizedRelativeπ P α).f k).hom (MonoidAlgebra.single g (1 : ℤ) • x)
      exact (map_smul ((coverNormalizedRelativeπ P α).f k).hom _ x).symm
    have hbase : smulSingleChainMap (coverNormalizedChainComplex α) g ≫
        (coverNormalizedUnderlyingIso α).hom =
        (coverNormalizedUnderlyingIso α).hom ≫
          SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u} := by
      ext k (x : (coverNormalizedChainComplex α).X k)
      exact smulSingle_coverNormalizedChainComplex α g k x
    calc
      F.map (coverNormalizedRelativeπ P α) ≫ smulSingleChainMap C g ≫
          (coverNormalizedRelativeUnderlyingIso P α).hom =
        smulSingleChainMap (coverNormalizedChainComplex α) g ≫
          F.map (coverNormalizedRelativeπ P α) ≫
            (coverNormalizedRelativeUnderlyingIso P α).hom := by
        rw [← Category.assoc, hpi_smul, Category.assoc]
      _ = smulSingleChainMap (coverNormalizedChainComplex α) g ≫
          (coverNormalizedUnderlyingIso α).hom ≫ A.normalizedRelativeπ coeffInt.{u} := by
        rw [coverNormalizedRelativeUnderlyingIso_π]
      _ = (coverNormalizedUnderlyingIso α).hom ≫
          SSet.normalizedChainComplexMap (simplicialCover.mulLeft α g) coeffInt.{u} ≫
            A.normalizedRelativeπ coeffInt.{u} :=
        (reassoc_of% hbase) (A.normalizedRelativeπ coeffInt.{u})
      _ = (coverNormalizedUnderlyingIso α).hom ≫
          (A.normalizedRelativeπ coeffInt.{u} ≫
            SSetPair.normalizedRelativeMap coeffInt.{u} (mulLeftPair P α g)) := by
        have h := SSetPair.normalizedRelativeπ_map coeffInt.{u} (mulLeftPair P α g)
        exact congrArg ((coverNormalizedUnderlyingIso α).hom ≫ ·) h.symm
      _ = _ := ((reassoc_of% (coverNormalizedRelativeUnderlyingIso_π P α))
        (SSetPair.normalizedRelativeMap coeffInt.{u} (mulLeftPair P α g))).symm
  have hhom : smulSingleAddHom (C.homology n) g ≫
      (coverNormalizedRelativeIntegralHomologyIso P α n).hom =
      (coverNormalizedRelativeIntegralHomologyIso P α n).hom ≫
        SSetPair.homologyMap (mulLeftPair P α g) integralCoefficients.{u} n := by
    have hquot := congrArg (fun k ↦ homologyMap k n) hchain
    simp only [HomologicalComplex.homologyMap_comp] at hquot
    have hnorm := congrArg (fun k ↦ homologyMap k n)
      (SSetPair.toNormalizedRelative_naturality coeffInt.{u} (mulLeftPair P α g))
    simp only [HomologicalComplex.homologyMap_comp] at hnorm
    apply (cancel_mono (homologyMap (A.toNormalizedRelative coeffInt.{u}) n)).1
    simp only [coverNormalizedRelativeIntegralHomologyIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map, asIso_inv, Category.assoc]
    change smulSingleAddHom (C.homology n) g ≫ ((C.sc n).mapHomologyIso U).inv ≫
        homologyMap (coverNormalizedRelativeUnderlyingIso P α).hom n ≫
        inv (homologyMap (A.toNormalizedRelative coeffInt.{u}) n) ≫
        homologyMap (A.toNormalizedRelative coeffInt.{u}) n =
      ((C.sc n).mapHomologyIso U).inv ≫
        homologyMap (coverNormalizedRelativeUnderlyingIso P α).hom n ≫
        inv (homologyMap (A.toNormalizedRelative coeffInt.{u}) n) ≫
        homologyMap (SSetPair.chainComplexMap (mulLeftPair P α g) coeffInt.{u}) n ≫
        homologyMap (A.toNormalizedRelative coeffInt.{u}) n
    rw [IsIso.inv_hom_id, Category.comp_id, reassoc_of% (smulSingleChainMap_homology C g n),
      hquot, ← hnorm, IsIso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom hhom y

/-! ### Part 2: Simplicial cover uniqueness and simply-connected realized cover lifting -/

/-- The `0`-th vertex of an `n`-simplex `σ`. -/
private abbrev vertex0 {S : SSet.{u}} {n : ℕ} (σ : S _⦋n⦌) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ

private theorem cover_snd_eq_vertex0 {G : Type u} [Group G] {A B : SSet.{u}} {β : B ⟶ BG G}
    (h : A ⟶ simplicialCover β) {n : ℕ} (σ : A _⦋n⦌) :
    (h.app (op ⦋n⦌) σ).2 = (h.app (op ⦋0⦌) (vertex0 σ)).2 := by
  have hnat := congrArg (fun f : A _⦋n⦌ ⟶ (simplicialCover β) _⦋0⦌ ↦ (f σ).2)
    (h.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
  change (h.app (op ⦋0⦌) (vertex0 σ)).2 =
    (h.app (op ⦋n⦌) σ).2 * (simplexOriginEdge β (h.app (op ⦋n⦌) σ).1 0)⁻¹ at hnat
  rw [simplexOriginEdge_zero, inv_one, mul_one] at hnat
  exact hnat.symm

/-- Two lifts `h₁, h₂ : A ⟶ simplicialCover β` of the same base map from a preconnected
simplicial set `A` with vertex `a₀` differ by the single deck transformation determined at `a₀`. -/
theorem eq_comp_mulLeft_of_comp_projection_eq {G : Type u} [Group G]
    {A B : SSet.{u}} [A.IsPreconnected] {β : B ⟶ BG G}
    (h₁ h₂ : A ⟶ simplicialCover β)
    (hproj : h₁ ≫ simplicialCover.projection β = h₂ ≫ simplicialCover.projection β)
    (a₀ : A _⦋0⦌) :
    let g : G := (h₂.app (op ⦋0⦌) a₀).2 * ((h₁.app (op ⦋0⦌) a₀).2)⁻¹
    h₁ ≫ simplicialCover.mulLeft β g = h₂ := by
  intro g
  let r : A _⦋0⦌ → G := fun v ↦ (h₂.app (op ⦋0⦌) v).2 * ((h₁.app (op ⦋0⦌) v).2)⁻¹
  have hedge : ∀ (e : A _⦋1⦌), r (A.δ 1 e) = r (A.δ 0 e) := by
    intro e
    have h1_fst : (h₁.app (op ⦋1⦌) e).1 = (h₂.app (op ⦋1⦌) e).1 :=
      congrArg (fun φ : A ⟶ B ↦ φ.app (op ⦋1⦌) e) hproj
    have hδ1 (h : A ⟶ simplicialCover β) : (h.app (op ⦋0⦌) (A.δ 1 e)).2 = (h.app (op ⦋1⦌) e).2 := by
      have hnat := congrArg (fun f : A _⦋1⦌ ⟶ (simplicialCover β) _⦋0⦌ ↦ (f e).2)
        (h.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      change (h.app (op ⦋0⦌) (A.δ 1 e)).2 =
        (h.app (op ⦋1⦌) e).2 * (simplexOriginEdge β (h.app (op ⦋1⦌) e).1 0)⁻¹ at hnat
      rw [simplexOriginEdge_zero, inv_one, mul_one] at hnat
      exact hnat
    have hδ0 (h : A ⟶ simplicialCover β) : (h.app (op ⦋0⦌) (A.δ 0 e)).2 =
        (h.app (op ⦋1⦌) e).2 * (simplexOriginEdge β (h.app (op ⦋1⦌) e).1 1)⁻¹ := by
      have hnat := congrArg (fun f : A _⦋1⦌ ⟶ (simplicialCover β) _⦋0⦌ ↦ (f e).2)
        (h.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      exact hnat
    dsimp only [r]
    rw [hδ1 h₁, hδ1 h₂, hδ0 h₁, hδ0 h₂, h1_fst, mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel_left]
  have hr_eq : ∀ {x y : A _⦋0⦌}, Relation.EqvGen (SSet.π₀Rel (X := A)) x y → r x = r y := by
    intro x y heqv
    induction heqv with
    | rel a b hab =>
      obtain ⟨e, ha, hb⟩ := hab
      rw [← ha, ← hb]
      exact hedge e
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hr_const : ∀ v : A _⦋0⦌, r v = g := fun v ↦
    hr_eq ((SSet.π₀.mk_eq_mk_iff v a₀).1 (Subsingleton.elim _ _))
  ext ⟨n⟩ σ
  apply Prod.ext
  · exact congrArg (fun φ : A ⟶ B ↦ φ.app (op n) σ) hproj
  · change g * (h₁.app (op n) σ).2 = (h₂.app (op n) σ).2
    rw [cover_snd_eq_vertex0 h₁ σ, cover_snd_eq_vertex0 h₂ σ, ← hr_const (vertex0 σ)]
    exact inv_mul_cancel_right _ _

/-- Two lifts `h₁, h₂ : A ⟶ simplicialCover β` from a preconnected simplicial set that agree
at one vertex are equal. -/
theorem eq_of_comp_projection_eq_of_snd_eq {G : Type u} [Group G]
    {A B : SSet.{u}} [A.IsPreconnected] {β : B ⟶ BG G}
    (h₁ h₂ : A ⟶ simplicialCover β)
    (hproj : h₁ ≫ simplicialCover.projection β = h₂ ≫ simplicialCover.projection β)
    (a₀ : A _⦋0⦌) (ha₀ : (h₁.app (op ⦋0⦌) a₀).2 = (h₂.app (op ⦋0⦌) a₀).2) :
    h₁ = h₂ := by
  have h := eq_comp_mulLeft_of_comp_projection_eq h₁ h₂ hproj a₀
  dsimp only at h
  rw [ha₀, mul_inv_cancel, simplicialCover.mulLeft_one, Category.comp_id] at h
  exact h

private lemma bgFundamentalGroupoid_homMk_eq_simplexOriginEdge {G : Type u} [Group G]
    {S : SSet.{u}} (f : S ⟶ BG G) (e : S _⦋1⦌) :
    (bgFundamentalGroupoidEquivSingleObj G).functor.map
        ((SSet.mapFundamentalGroupoid f).map
          (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk e rfl rfl))) =
      simplexOriginEdge f e 1 := by
  rw [SSet.mapFundamentalGroupoid_map_homMk, bgFundamentalGroupoidEquivSingleObj_functor_map_homMk]
  let c : ComposableArrows (SingleObj G) 1 := f.app (op ⦋1⦌) e
  have hb : ∀ x : (BG G) _⦋0⦌, x = nerveEquiv.symm (SingleObj.star G) := fun _ ↦ Subsingleton.elim _ _
  have hEdge : ((SSet.Edge.mk e rfl rfl).map f).edge = c := rfl
  let edge' : (BG G).Edge (nerveEquiv.symm (SingleObj.star G)) (nerveEquiv.symm (SingleObj.star G)) :=
    SSet.Edge.mk c (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hEdgeEq : ∀ {x y : (BG G) _⦋0⦌} (u : (BG G).Edge x y),
      u.edge = c → nerve.homEquiv u = c.map' 0 1 (Nat.zero_le _) le_rfl := by
    intro x y u hu
    have hx := hb x
    have hy := hb y
    subst hx; subst hy
    have hmk : u = nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G)
        (c.map' 0 1 (Nat.zero_le _) le_rfl) := by
      apply SSet.Edge.ext
      rw [hu]
      exact ComposableArrows.ext₁ (C := SingleObj G)
        (F := c) (G := (nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G)
          (c.map' 0 1 (Nat.zero_le _) le_rfl)).edge) rfl rfl (by simp)
    rw [hmk]
    exact nerve.homEquiv_edgeMk _
  exact hEdgeEq ((SSet.Edge.mk e rfl rfl).map f) hEdge

/-- For any topological space `Y` with `SimplyConnectedSpace Y`, any simplicial map
`q : TopCat.toSSet.obj Y ⟶ B` into the base of `simplicialCover β` lifts to a simplicial map
`Φ : TopCat.toSSet.obj Y ⟶ simplicialCover β` with prescribed deck label `g₀` at a vertex `s₀`. -/
theorem exists_lift_simplicialCover_of_simplyConnected {G : Type u} [Group G]
    (Y : TopCat.{u}) [SimplyConnectedSpace Y]
    {B : SSet.{u}} (β : B ⟶ BG G) (q : TopCat.toSSet.obj Y ⟶ B)
    (s₀ : (TopCat.toSSet.obj Y) _⦋0⦌) (g₀ : G) :
    ∃ Φ : TopCat.toSSet.obj Y ⟶ simplicialCover β,
      Φ ≫ simplicialCover.projection β = q ∧
      (Φ.app (op ⦋0⦌) s₀).2 = g₀ := by
  let S := TopCat.toSSet.obj Y
  let : S.KanComplex := singularSet_kanComplex Y
  let eFG : S.FundamentalGroupoid ≌ FundamentalGroupoid Y :=
    (Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid S)).symm.trans
      (Cat.equivOfIso (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid Y))
  have hUnique : ∀ x y : S.FundamentalGroupoid, Nonempty (Unique (x ⟶ y)) := by
    intro x y
    have hY : Nonempty (Unique (eFG.functor.obj x ⟶ eFG.functor.obj y)) := by
      have hsc := (simply_connected_iff_unique_homotopic Y).1 inferInstance
      exact ⟨(hsc.2 (eFG.functor.obj x).as (eFG.functor.obj y).as).some⟩
    let φ := eFG.fullyFaithfulFunctor.homEquiv (X := x) (Y := y)
    let u := hY.some
    exact ⟨{ default := φ.symm u.default, uniq := fun f ↦ φ.injective (by
      rw [Equiv.apply_symm_apply]; exact u.uniq _) }⟩
  let F : S.FundamentalGroupoid ⥤ SingleObj G :=
    SSet.mapFundamentalGroupoid (q ≫ β) ⋙ (bgFundamentalGroupoidEquivSingleObj G).functor
  let u : ∀ x : S _⦋0⦌, SSet.FundamentalGroupoid.mk s₀ ⟶ SSet.FundamentalGroupoid.mk x :=
    fun x ↦ (hUnique (SSet.FundamentalGroupoid.mk s₀) (SSet.FundamentalGroupoid.mk x)).some.default
  have hu_comp : ∀ {x y : S _⦋0⦌} (γ : SSet.FundamentalGroupoid.mk x ⟶ SSet.FundamentalGroupoid.mk y),
      u x ≫ γ = u y := fun γ ↦
    ((hUnique _ _).some.uniq _).trans ((hUnique _ _).some.uniq _).symm
  have hu_s₀ : u s₀ = 𝟙 _ :=
    ((hUnique _ _).some.uniq _).trans ((hUnique _ _).some.uniq _).symm
  let v : S _⦋0⦌ → G := fun x ↦ g₀ * (F.map (u x) : G)⁻¹
  have hv_edge : ∀ (e : S _⦋1⦌),
      v (S.δ 0 e) = v (S.δ 1 e) * (simplexOriginEdge β (q.app (op ⦋1⦌) e) 1)⁻¹ := by
    intro e
    have hcomp := congrArg F.map (hu_comp (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk e rfl rfl)))
    rw [F.map_comp] at hcomp
    have hEdge : (F.map (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk e rfl rfl)) : G) =
        simplexOriginEdge β (q.app (op ⦋1⦌) e) 1 :=
      bgFundamentalGroupoid_homMk_eq_simplexOriginEdge (q ≫ β) e
    -- In `SingleObj G`, `(a ≫ b : G) = b * a` (or `a * b`); check via `SingleObj.comp_as`
    have hmul : (F.map (u (S.δ 0 e)) : G) =
        simplexOriginEdge β (q.app (op ⦋1⦌) e) 1 * (F.map (u (S.δ 1 e)) : G) := by
      rw [← hEdge]
      exact hcomp.symm
    dsimp only [v]
    rw [hmul, mul_inv_rev, mul_assoc]
  let Φ : S ⟶ simplicialCover β :=
    { app := fun n ↦ TypeCat.ofHom fun σ ↦ (q.app n σ, v (vertex0 σ))
      naturality := fun ⟨n⟩ ⟨m⟩ θ ↦ by
        ext σ
        apply Prod.ext
        · exact congrArg (fun f : S _⦋n.len⦌ ⟶ B _⦋m.len⦌ ↦ f σ) (q.naturality θ)
        · let e : S _⦋1⦌ := simplicialCover.simplexEdge0 σ (θ.unop.toOrderHom 0)
          have h0 : vertex0 (S.map θ σ) = S.δ 0 e := by
            rw [simplicialCover.simplexEdge0_δ0]
            unfold vertex0 simplicialCover.simplexVertex
            rw [← types_comp_apply (S.map θ) (S.map _), ← Functor.map_comp,
              ← Quiver.Hom.op_unop θ, ← op_comp]
            refine congrArg (fun f : S _⦋n.len⦌ ⟶ S _⦋0⦌ ↦ f σ)
              (congrArg (fun φ : ⦋0⦌ ⟶ n ↦ S.map φ.op) ?_)
            apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
          have h1 : vertex0 σ = S.δ 1 e := by
            rw [simplicialCover.simplexEdge0_δ1]; rfl
          have horig : simplexOriginEdge β (q.app (op ⦋1⦌) e) 1 =
              simplexOriginEdge β (q.app (op n) σ) (θ.unop.toOrderHom 0) := by
            change simplexOriginEdge (q ≫ β) e 1 = simplexOriginEdge (q ≫ β) σ (θ.unop.toOrderHom 0)
            exact simplicialCover.simplexOriginEdge_simplexEdge0 (q ≫ β) σ (θ.unop.toOrderHom 0)
          change v (vertex0 (S.map θ σ)) =
            v (vertex0 σ) * (simplexOriginEdge β (q.app (op n) σ) (θ.unop.toOrderHom 0))⁻¹
          rw [h0, h1, ← horig]
          exact hv_edge e }
  refine ⟨Φ, rfl, ?_⟩
  change v (vertex0 s₀) = g₀
  have hv0 : vertex0 s₀ = s₀ := by
    have hconst : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
    change S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s₀ = s₀
    rw [hconst]
    exact congrArg (fun f : S _⦋0⦌ ⟶ S _⦋0⦌ ↦ f s₀) (S.map_id (op ⦋0⦌))
  rw [hv0]
  dsimp only [v]
  rw [hu_s₀, F.map_id]
  change g₀ * (1 : G)⁻¹ = g₀
  simp

/-! ### Part 3: Disk-class comparison across the normalized cover triple -/

private theorem mono_realizedPairArrow_hom (P : SSetPair.{u}) :
    Mono (realizedPairArrow P).hom :=
  (TopCat.mono_iff_injective _).2 (isClosedEmbedding_realization P.hom).injective

private def realizePairMap_def {P Q : SSetPair.{u}} (g : P ⟶ Q) :
    realizedPairArrow P ⟶ realizedPairArrow Q :=
  Arrow.homMk (toTop.map g.left) (toTop.map g.right) (by
    change toTop.map g.left ≫ toTop.map Q.hom = toTop.map P.hom ≫ toTop.map g.right
    rw [← Functor.map_comp, ← Functor.map_comp, MorphismProperty.Arrow.w])

/-- Project a lifted disk in `liftedMappingCylinderPair f α` down to the cylinder pair
`mappingCylinderPair f` (retaining the cylinder codomain required by
`WallRetargetedStageTransition`). -/
def projectLiftedCylinderDisk {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (α : X ⟶ BG G) {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f α)) d) :
    RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d :=
  q ≫ realizePairMap_def (liftedCylinderProjection f α)

/-- The canonical pair morphism `mappingCylinderPair f ⟶ singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom`
induced by the singular-realization adjunction unit `sSetTopAdj.unit`. -/
private def cylinderUnitPair {A X : SSet.{u}} (f : A ⟶ X) :
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    mappingCylinderPair f ⟶ singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom :=
  let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  SSetPair.homMk (sSetTopAdj.unit.app A) (sSetTopAdj.unit.app (mappingCylinder f))
    (sSetTopAdj.unit.naturality (cylLeft f)).symm

private theorem cylinderUnitPair_classifying {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) :
    (cylinderUnitPair f).right ≫
        (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β) =
      cylProj f ≫ (sSetTopAdj.unit.app X ≫ β) := by
  have hnat : sSetTopAdj.unit.app (mappingCylinder f) ≫ TopCat.toSSet.map (toTop.map (cylProj f)) =
      cylProj f ≫ sSetTopAdj.unit.app X :=
    (sSetTopAdj.unit.naturality (cylProj f)).symm
  change sSetTopAdj.unit.app (mappingCylinder f) ≫
      TopCat.toSSet.map (toTop.map (cylProj f)) ≫ β = _
  rw [← Category.assoc, hnat, Category.assoc]

/-- The pair comparison `realizationSingularPair.obj (liftedMappingCylinderPair f α) ⟶
coveredAttachmentPair (singularPairOfMono f₀) β'` constructed from the simply-connected cover
lift `Φ`, compatible with `sSetTopAdj.unit` on the nose. -/
private theorem exists_cylinderRealizedCoverLiftPair
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    (hCoverA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ sSetTopAdj.unit.app X ≫ β))))
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover (sSetTopAdj.unit.app X ≫ β)))) :
    let α := sSetTopAdj.unit.app X ≫ β
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
    ∃ Φpair : realizationSingularPair.obj (simplicialCover.liftedMappingCylinderPair f α) ⟶
        coveredAttachmentPair P_sing β',
      (Φpair.right ≫ simplicialCover.projection β' =
        TopCat.toSSet.map (toTop.map (simplicialCover.projection (cylProj f ≫ α)))) ∧
      (realizationSingularPairUnit.app (simplicialCover.liftedMappingCylinderPair f α) ≫ Φpair =
        SSetPair.homMk
          (simplicialCover.mapOver (cylinderUnitPair f).left (by
            have h := cylinderUnitPair_classifying f β
            have hnat : sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map (cylLeft f)) =
                cylLeft f ≫ sSetTopAdj.unit.app (mappingCylinder f) :=
              (sSetTopAdj.unit.naturality (cylLeft f)).symm
            change sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map (cylLeft f)) ≫ β' =
              f ≫ α
            rw [← Category.assoc, hnat, Category.assoc]
            change cylLeft f ≫ (cylinderUnitPair f).right ≫ β' = f ≫ α
            rw [h, ← Category.assoc, cylLeft_comp_proj]))
          (simplicialCover.mapOver (cylinderUnitPair f).right (cylinderUnitPair_classifying f β))
          (by
            apply NatTrans.ext
            funext n
            apply ConcreteCategory.hom_ext
            rintro ⟨σ, g⟩
            apply Prod.ext
            · exact congrArg (fun φ : A ⟶ TopCat.toSSet.obj (toTop.obj (mappingCylinder f)) ↦
                φ.app n σ) (sSetTopAdj.unit.naturality (cylLeft f)).symm
            · rfl)) := by
  intro α _ β' P_sing
  let : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))) := hCoverA
  let : SimplyConnectedSpace (toTop.obj (simplicialCover α)) := hCoverX
  have hCylSC_map : SimplyConnectedSpace (toTop.obj (mappingCylinder (simplicialCover.map f α))) :=
    RealizedMappingCylinder.simplyConnectedSpace_cylinder (simplicialCover.map f α)
  let eCyl := simplicialCover.mappingCylinderIso f α
  have : SimplyConnectedSpace (toTop.obj (simplicialCover (cylProj f ≫ α))) :=
    (TopCat.homeoOfIso (toTop.mapIso eCyl)).toHomotopyEquiv.simplyConnectedSpace (hY := hCylSC_map)
  have : (simplicialCover (cylProj f ≫ α)).IsConnected :=
    isConnected_of_pathConnectedSpace_realization _
  have : ((𝟭 SSet).obj (simplicialCover (cylProj f ≫ α))).IsPreconnected :=
    inferInstanceAs (simplicialCover (cylProj f ≫ α)).IsPreconnected
  have : (simplicialCover (f ≫ α)).IsConnected :=
    isConnected_of_pathConnectedSpace_realization _
  obtain ⟨v₀⟩ : Nonempty ((simplicialCover (f ≫ α)) _⦋0⦌) := by
    let e := realizationComponentEquiv (simplicialCover (f ≫ α))
    obtain ⟨v, _⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk (Classical.arbitrary _)))
    exact ⟨v⟩
  let z₀ : (simplicialCover (cylProj f ≫ α)) _⦋0⦌ :=
    (simplicialCover.mapOver (cylLeft f) (by simp)).app (op ⦋0⦌) v₀
  let s₀ : (TopCat.toSSet.obj (toTop.obj (simplicialCover (cylProj f ≫ α)))) _⦋0⦌ :=
    (sSetTopAdj.unit.app (simplicialCover (cylProj f ≫ α))).app (op ⦋0⦌) z₀
  let qR : TopCat.toSSet.obj (toTop.obj (simplicialCover (cylProj f ≫ α))) ⟶
      TopCat.toSSet.obj (toTop.obj (mappingCylinder f)) :=
    TopCat.toSSet.map (toTop.map (simplicialCover.projection (cylProj f ≫ α)))
  obtain ⟨ΦR, hΦR_proj, hΦR_s₀⟩ :=
    exists_lift_simplicialCover_of_simplyConnected (toTop.obj (simplicialCover (cylProj f ≫ α)))
      β' qR s₀ z₀.2
  let iCov := TopCat.toSSet.map (toTop.map (simplicialCover.mapOver (cylLeft f) (by simp : cylLeft f ≫ (cylProj f ≫ α) = f ≫ α)))
  let ΦL : TopCat.toSSet.obj (toTop.obj (simplicialCover (f ≫ α))) ⟶
      simplicialCover (P_sing.hom ≫ β') :=
    { app := fun n ↦ TypeCat.ofHom fun σ ↦
        ((TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α)))).app n σ,
          (ΦR.app n (iCov.app n σ)).2)
      naturality := fun n m θ ↦ by
        ext σ
        apply Prod.ext
        · exact congrArg (fun φ ↦ φ σ)
            ((TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α)))).naturality θ)
        · have hnat := congrArg (fun φ ↦ (φ (iCov.app n σ)).2) (ΦR.naturality θ)
          have hiNat : iCov.app m ((TopCat.toSSet.obj (toTop.obj (simplicialCover (f ≫ α)))).map θ σ) =
              (TopCat.toSSet.obj (toTop.obj (simplicialCover (cylProj f ≫ α)))).map θ (iCov.app n σ) :=
            (congrArg (fun φ ↦ φ σ) (iCov.naturality θ)).symm
          have hfst : (ΦR.app n (iCov.app n σ)).1 =
              P_sing.hom.app n
                ((TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α)))).app n σ) := by
            have hp := congrArg (fun φ ↦ φ.app n (iCov.app n σ)) hΦR_proj
            change (ΦR.app n (iCov.app n σ)).1 = qR.app n (iCov.app n σ) at hp
            rw [hp]
            have hcomp : iCov ≫ qR =
                TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α))) ≫ P_sing.hom := by
              change TopCat.toSSet.map (toTop.map _) ≫ TopCat.toSSet.map (toTop.map _) =
                TopCat.toSSet.map (toTop.map _) ≫ TopCat.toSSet.map (toTop.map (cylLeft f))
              rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
                simplicialCover.mapOver_projection]
            exact congrArg (fun φ ↦ φ.app n σ) hcomp
          change (ΦR.app m (iCov.app m ((TopCat.toSSet.obj _).map θ σ))).2 =
            (ΦR.app n (iCov.app n σ)).2 *
              (simplexOriginEdge (P_sing.hom ≫ β')
                ((TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α)))).app n σ)
                (θ.unop.toOrderHom 0))⁻¹
          rw [hiNat]
          refine hnat.trans ?_
          change (ΦR.app n (iCov.app n σ)).2 *
              (simplexOriginEdge β' (ΦR.app n (iCov.app n σ)).1 (θ.unop.toOrderHom 0))⁻¹ = _
          congr 2
          change simplexOriginEdge β' (ΦR.app n (iCov.app n σ)).1 _ =
            simplexOriginEdge β' (P_sing.hom.app n _) _
          rw [hfst] }
  have hΦ_sq : ΦL ≫ (coveredAttachmentPair P_sing β').hom = iCov ≫ ΦR := by
    ext n σ
    apply Prod.ext
    · change P_sing.hom.app n ((TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α)))).app n σ) =
        (ΦR.app n (iCov.app n σ)).1
      have hp := congrArg (fun φ ↦ φ.app n (iCov.app n σ)) hΦR_proj
      change (ΦR.app n (iCov.app n σ)).1 = qR.app n (iCov.app n σ) at hp
      rw [hp]
      have hcomp : iCov ≫ qR =
          TopCat.toSSet.map (toTop.map (simplicialCover.projection (f ≫ α))) ≫ P_sing.hom := by
        change TopCat.toSSet.map (toTop.map _) ≫ TopCat.toSSet.map (toTop.map _) =
          TopCat.toSSet.map (toTop.map _) ≫ TopCat.toSSet.map (toTop.map (cylLeft f))
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
          simplicialCover.mapOver_projection]
      exact (congrArg (fun φ ↦ φ.app n σ) hcomp).symm
    · rfl
  let Φpair : realizationSingularPair.obj (simplicialCover.liftedMappingCylinderPair f α) ⟶
      coveredAttachmentPair P_sing β' :=
    SSetPair.homMk ΦL ΦR hΦ_sq
  refine ⟨Φpair, hΦR_proj, ?_⟩
  have hR_eq : sSetTopAdj.unit.app (simplicialCover (cylProj f ≫ α)) ≫ ΦR =
      simplicialCover.mapOver (cylinderUnitPair f).right (cylinderUnitPair_classifying f β) := by
    refine eq_of_comp_projection_eq_of_snd_eq _ _ ?_ z₀ ?_
    · rw [Category.assoc, hΦR_proj, simplicialCover.mapOver_projection]
      exact (sSetTopAdj.unit.naturality (simplicialCover.projection (cylProj f ≫ α))).symm
    · change (ΦR.app (op ⦋0⦌) s₀).2 = z₀.2
      exact hΦR_s₀
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (coveredAttachmentPair P_sing β').hom).1
    have hL1 : (realizationSingularPairUnit.app (simplicialCover.liftedMappingCylinderPair f α) ≫ Φpair).left ≫
        (coveredAttachmentPair P_sing β').hom =
        (simplicialCover.liftedMappingCylinderPair f α).hom ≫
          (realizationSingularPairUnit.app (simplicialCover.liftedMappingCylinderPair f α) ≫ Φpair).right :=
      MorphismProperty.Arrow.w _
    have hL2 : (SSetPair.homMk
        (simplicialCover.mapOver (cylinderUnitPair f).left (by
          have h := cylinderUnitPair_classifying f β
          have hnat : sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map (cylLeft f)) =
              cylLeft f ≫ sSetTopAdj.unit.app (mappingCylinder f) :=
            (sSetTopAdj.unit.naturality (cylLeft f)).symm
          change sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map (cylLeft f)) ≫ β' =
            f ≫ α
          rw [← Category.assoc, hnat, Category.assoc]
          change cylLeft f ≫ (cylinderUnitPair f).right ≫ β' = f ≫ α
          rw [h, ← Category.assoc, cylLeft_comp_proj]))
        (simplicialCover.mapOver (cylinderUnitPair f).right (cylinderUnitPair_classifying f β))
        (by
          apply NatTrans.ext
          funext n
          apply ConcreteCategory.hom_ext
          rintro ⟨σ, g⟩
          apply Prod.ext
          · exact congrArg (fun φ : A ⟶ TopCat.toSSet.obj (toTop.obj (mappingCylinder f)) ↦
              φ.app n σ) (sSetTopAdj.unit.naturality (cylLeft f)).symm
          · rfl) :
        simplicialCover.liftedMappingCylinderPair f α ⟶ coveredAttachmentPair P_sing β').left ≫
        (coveredAttachmentPair P_sing β').hom =
        (simplicialCover.liftedMappingCylinderPair f α).hom ≫
          simplicialCover.mapOver (cylinderUnitPair f).right (cylinderUnitPair_classifying f β) :=
      MorphismProperty.Arrow.w _
    rw [hL1, hL2]
    exact congrArg ((simplicialCover.liftedMappingCylinderPair f α).hom ≫ ·) hR_eq
  · exact hR_eq

private def mapCovered {G : Type u} [Group G] {P Q : SSetPair.{u}}
    (u : P ⟶ Q) (δ : Q.right ⟶ BG G) :
    coveredAttachmentPair P (u.right ≫ δ) ⟶ coveredAttachmentPair Q δ :=
  SSetPair.homMk
    (X := coveredAttachmentPair P (u.right ≫ δ))
    (Y := coveredAttachmentPair Q δ)
    (simplicialCover.mapOver u.left (by
      change u.left ≫ Q.hom ≫ δ = P.hom ≫ u.right ≫ δ
      rw [← Category.assoc, MorphismProperty.Arrow.w, Category.assoc]))
    (simplicialCover.map u.right δ)
    (by
      ext k ⟨σ, x⟩
      apply Prod.ext
      · exact congrArg (fun φ ↦ φ.app k σ) (MorphismProperty.Arrow.w u)
      · rfl)

private def coverCastPair {G : Type u} [Group G] (P : SSetPair.{u})
    {α₁ α₂ : P.right ⟶ BG G} (h : α₁ = α₂) :
    coveredAttachmentPair P α₁ ⟶ coveredAttachmentPair P α₂ :=
  SSetPair.homMk
    (X := coveredAttachmentPair P α₁)
    (Y := coveredAttachmentPair P α₂)
    (simplicialCover.mapOver (𝟙 P.left) (by rw [Category.id_comp]; exact congrArg (P.hom ≫ ·) h.symm))
    (simplicialCover.mapOver (𝟙 P.right) (by rw [Category.id_comp]; exact h.symm))
    (by ext k ⟨σ, x⟩; rfl)

private theorem integralHomologyIso_eqToIso_hom {G : Type u} [Group G]
    (P : SSetPair.{u}) {α₁ α₂ : P.right ⟶ BG G} (h : α₁ = α₂) (n : ℕ)
    (z : (coverNormalizedRelative P α₁).homology n) :
    (coverNormalizedRelativeIntegralHomologyIso P α₂ n).hom
        (homologyMap (eqToIso (congrArg (coverNormalizedRelative P) h)).hom n z) =
      SSetPair.homologyMap (coverCastPair P h) integralCoefficients.{u} n
        ((coverNormalizedRelativeIntegralHomologyIso P α₁ n).hom z) := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, HomologicalComplex.homologyMap_id, ModuleCat.id_apply]
  have hid : coverCastPair P (rfl : α₁ = α₁) = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext k ⟨σ, x⟩ <;> rfl
  rw [hid, SSetPair.homologyMap_id, AddCommGrpCat.id_apply]

private theorem cokernel_π_eqToIso_hom {G : Type u} [Group G]
    (P : SSetPair.{u}) {α₁ α₂ : P.right ⟶ BG G} (h : α₁ = α₂) :
    cokernel.π (coverNormalizedChainComplexMap P.hom α₁) ≫
        (eqToIso (congrArg (coverNormalizedRelative P) h)).hom =
      (eqToIso (congrArg coverNormalizedChainComplex h)).hom ≫
        cokernel.π (coverNormalizedChainComplexMap P.hom α₂) := by
  subst h
  simp

private def cylinderUnitCmpIso {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G) (k : ℕ) :
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
    (liftedCylinderRelativeChains f (sSetTopAdj.unit.app X ≫ β)).homology k ≅
      (coverNormalizedRelative P_sing β').homology k := by
  intro _ β' P_sing
  haveI : P_sing.left.KanComplex := singularSet_kanComplex (toTop.obj A)
  haveI : P_sing.right.KanComplex := singularSet_kanComplex (toTop.obj (mappingCylinder f))
  let qUnit : coverNormalizedRelative (mappingCylinderPair f)
        ((cylinderUnitPair f).right ≫ β') ⟶ coverNormalizedRelative P_sing β' :=
    normalizedCoverRelativeMap (cylinderUnitPair f) β'
  haveI : QuasiIso qUnit :=
    quasiIso_normalizedCoverRelativeMap (cylinderUnitPair f) β'
      (simplicialGeometricWeakEquivalences_unit A)
      (simplicialGeometricWeakEquivalences_unit (mappingCylinder f))
  haveI : IsIso (homologyMap qUnit k) := (quasiIsoAt_iff_isIso_homologyMap qUnit k).1 inferInstance
  let eCast : coverNormalizedRelative (mappingCylinderPair f)
        ((cylinderUnitPair f).right ≫ β') ≅
      liftedCylinderRelativeChains f (sSetTopAdj.unit.app X ≫ β) :=
    eqToIso (congrArg (coverNormalizedRelative (mappingCylinderPair f))
      (cylinderUnitPair_classifying f β))
  exact ((homologyFunctor _ _ k).mapIso eCast).symm ≪≫ asIso (homologyMap qUnit k)

def realizedPairCokernelIso {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) (k : ℕ) :
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    (cokernel (coverNormalizedChainComplexMap (i ≫ j) γ)).homology k ≅
      (liftedCylinderRelativeChains f (sSetTopAdj.unit.app X ≫ β)).homology k := by
  intro β' i j γ
  haveI : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  haveI : Mono (toTop.map (mappingCylinderPair f).hom) :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
  haveI : P_sing.left.KanComplex := singularSet_kanComplex (toTop.obj A)
  haveI : P_sing.right.KanComplex := singularSet_kanComplex (toTop.obj (mappingCylinder f))
  haveI : (singularPairOfMono (toTop.map (mappingCylinderPair f).hom)).left.KanComplex :=
    singularSet_kanComplex (toTop.obj A)
  haveI : (singularPairOfMono (toTop.map (mappingCylinderPair f).hom)).right.KanComplex :=
    singularSet_kanComplex (toTop.obj (mappingCylinder f))
  let qFull : coverNormalizedRelative (SSetPair.of (i ≫ j)) γ ⟶ coverNormalizedRelative P_sing β' :=
    normalizedCoverRelativeMap (fullToOld disks) β'
  haveI : QuasiIso qFull :=
    quasiIso_normalizedCoverRelativeMap (fullToOld disks) β'
      (by
        change simplicialGeometricWeakEquivalences (𝟙 (TopCat.toSSet.obj (toTop.obj A)))
        exact simplicialGeometricWeakEquivalences.of_isIso _)
      (RealizedMappingCylinder.projection_isWeakHomotopyEquivalence _)
  haveI : IsIso (homologyMap qFull k) := (quasiIsoAt_iff_isIso_homologyMap qFull k).1 inferInstance
  exact asIso (homologyMap qFull k) ≪≫ (cylinderUnitCmpIso f β k).symm

private theorem map_projection {G : Type u} [Group G] {A B : SSet.{u}}
    (u : A ⟶ B) (δ : B ⟶ BG G) :
    simplicialCover.map u δ ≫ simplicialCover.projection δ =
      simplicialCover.projection (u ≫ δ) ≫ u :=
  rfl

private theorem realizedPairCokernelIso_hom_comp_cylinderUnitCmpIso
    {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) (k : ℕ) :
    haveI : Mono (toTop.map (mappingCylinderPair f).hom) :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    (realizedPairCokernelIso f β disks k).hom ≫ (cylinderUnitCmpIso f β k).hom =
      homologyMap (normalizedCoverRelativeMap (fullToOld disks) β') k := by
  intro β'
  dsimp only [realizedPairCokernelIso]
  exact (Category.assoc _ _ _).trans (by
    rw [Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, asIso_hom])

def innerToRealizedIso {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) (k : ℕ) :
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    (cokernel (coverNormalizedChainComplexMap i (j ≫ γ))).homology k ≅
      (realizedCoverRelative disks β').homology k := by
  intro β' i j γ
  let P_sub := singularSubsetPair (Set.range (oldIn disks))
  haveI : P_sub.left.KanComplex := singularSet_kanComplex _
  haveI : P_sub.right.KanComplex := singularSet_kanComplex _
  have hcls : j ≫ γ = (oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β' := by
    change cylLeft (TopCat.toSSet.map (extend disks)) ≫
      cylProj (TopCat.toSSet.map (extend disks)) ≫ β' =
      𝟙 _ ≫ TopCat.toSSet.map (extend disks) ≫ β'
    rw [Category.id_comp, ← Category.assoc, cylLeft_comp_proj]
  let eCast : cokernel (coverNormalizedChainComplexMap i (j ≫ γ)) ≅
      coverNormalizedRelative (singularPairOfMono (oldIn disks))
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
    eqToIso (congrArg (fun δ ↦ cokernel (coverNormalizedChainComplexMap i δ)) hcls)
  let qOld : coverNormalizedRelative (singularPairOfMono (oldIn disks))
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') ⟶
      realizedCoverRelative disks β' :=
    normalizedCoverRelativeMap (oldImagePairComparison disks) (realizedClassifyingMap disks β')
  haveI : QuasiIso qOld :=
    quasiIso_normalizedCoverRelativeMap (oldImagePairComparison disks)
      (realizedClassifyingMap disks β')
      (by
        change simplicialGeometricWeakEquivalences (TopCat.toSSet.map (oldInRangeIso disks).hom)
        exact simplicialGeometricWeakEquivalences.of_isIso _)
      (by
        change simplicialGeometricWeakEquivalences (𝟙 (TopCat.toSSet.obj (attachment disks)))
        exact simplicialGeometricWeakEquivalences.of_isIso _)
  haveI : IsIso (homologyMap qOld k) := (quasiIsoAt_iff_isIso_homologyMap qOld k).1 inferInstance
  exact (homologyFunctor _ _ k).mapIso eCast ≪≫ asIso (homologyMap qOld k)

private def oldInvPair {A X : SSet.{u}} {f : A ⟶ X} {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    singularSubsetPair (Set.range (oldIn disks)) ⟶ singularPairOfMono (oldIn disks) :=
  SSetPair.homMk
    (X := singularSubsetPair (Set.range (oldIn disks)))
    (Y := singularPairOfMono (oldIn disks))
    (TopCat.toSSet.map (oldInRangeIso disks).inv) (𝟙 _) (by
      change TopCat.toSSet.map (oldInRangeIso disks).inv ≫ TopCat.toSSet.map (oldIn disks) =
        TopCat.toSSet.map (rangeIn disks) ≫ 𝟙 _
      rw [← Functor.map_comp, Category.comp_id]
      have h : (oldInRangeIso disks).inv ≫ oldIn disks = rangeIn disks := by
        rw [Iso.inv_comp_eq]
        exact (oldInRangeIso_hom_rangeIn disks).symm
      rw [h])

private theorem innerToRealizedIso_inv_eq {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) (k : ℕ) :
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    have hcls : j ≫ γ = (oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β' := by
      change cylLeft (TopCat.toSSet.map (extend disks)) ≫
        cylProj (TopCat.toSSet.map (extend disks)) ≫ β' =
        𝟙 _ ≫ TopCat.toSSet.map (extend disks) ≫ β'
      rw [Category.id_comp, ← Category.assoc, cylLeft_comp_proj]
    let eInnerCast : cokernel (coverNormalizedChainComplexMap i (j ≫ γ)) ≅
        coverNormalizedRelative (singularPairOfMono (oldIn disks))
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
      eqToIso (congrArg (fun δ ↦ cokernel (coverNormalizedChainComplexMap i δ)) hcls)
    let qOldInv : realizedCoverRelative disks β' ⟶
        coverNormalizedRelative (singularPairOfMono (oldIn disks))
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
      normalizedCoverRelativeMap (oldInvPair disks)
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')
    (innerToRealizedIso f β disks k).inv = homologyMap (qOldInv ≫ eInnerCast.inv) k := by
  intro β' i j γ hcls eInnerCast qOldInv
  let qOld : coverNormalizedRelative (singularPairOfMono (oldIn disks))
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') ⟶
      realizedCoverRelative disks β' :=
    normalizedCoverRelativeMap (oldImagePairComparison disks) (realizedClassifyingMap disks β')
  have hInvOld : qOldInv ≫ qOld = 𝟙 _ := by
    apply (cancel_epi (cokernel.π (coverNormalizedChainComplexMap
      (singularSubsetPair (Set.range (oldIn disks))).hom (realizedClassifyingMap disks β')))).1
    rw [Category.comp_id, ← Category.assoc]
    have h1 : cokernel.π _ ≫ qOldInv =
        coverNormalizedChainComplexMap (oldInvPair disks).right
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') ≫
          cokernel.π _ := cokernel.π_desc _ _ _
    have h2 : cokernel.π _ ≫ qOld =
        coverNormalizedChainComplexMap (oldImagePairComparison disks).right
          (realizedClassifyingMap disks β') ≫ cokernel.π _ := cokernel.π_desc _ _ _
    rw [h1, Category.assoc, h2, ← Category.assoc, ← coverNormalizedChainComplexMap_comp]
    have hid : coverNormalizedChainComplexMap
        ((oldInvPair disks).right ≫ (oldImagePairComparison disks).right)
        (realizedClassifyingMap disks β') =
        𝟙 (coverNormalizedChainComplex (realizedClassifyingMap disks β')) := by
      ext m x
      have h := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_id
        (simplicialCover (realizedClassifyingMap disks β'))
      rw [← simplicialCover.map_id (realizedClassifyingMap disks β')] at h
      have hmap : simplicialCover.map ((oldInvPair disks).right ≫ (oldImagePairComparison disks).right)
          (realizedClassifyingMap disks β') =
          simplicialCover.map (𝟙 _) (realizedClassifyingMap disks β') := by
        congr 1
      change ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map
        (simplicialCover.map ((oldInvPair disks).right ≫ (oldImagePairComparison disks).right)
          (realizedClassifyingMap disks β'))).f m x = x
      rw [hmap]
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h m) x
    rw [hid, Category.id_comp]
  apply (cancel_mono (innerToRealizedIso f β disks k).hom).1
  rw [Iso.inv_hom_id]
  symm
  dsimp only [innerToRealizedIso]
  rw [Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map, asIso_hom,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    Category.assoc, eInnerCast.inv_hom_id_assoc, hInvOld, HomologicalComplex.homologyMap_id]

/-- View the inverse of `liftedCylinderRelativeHomologyIso` as landing directly in the
`MonoidAlgebra ℤ G`-module `(liftedCylinderRelativeChains f α).homology d`. -/
abbrev liftedDiskClassMod {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (α : X ⟶ BG G) {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f α)) d) :
    (liftedCylinderRelativeChains f α).homology d :=
  (liftedCylinderRelativeHomologyIso f α d).inv (liftedDiskClass f α q)

private def compSimpToSing {A X : SSet.{u}} {f : A ⟶ X} {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    simplicialAttachmentPair disks ⟶
      singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom :=
  let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  let : Mono (toTop.map (mappingCylinderPair f).hom) :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  singularComparison disks ≫ oldInvPair disks ≫ innerToFull disks ≫ fullToOld disks

private theorem compSimpToSing_classifying {G : Type u} [Group G] {A X : SSet.{u}}
    (f : A ⟶ X) (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    (compSimpToSing disks).right ≫ β' = classifyingMapOfTarget disks β' := by
  intro β'
  change ((singularComparison disks).right ≫ 𝟙 _ ≫
    cylLeft (TopCat.toSSet.map (extend disks)) ≫ cylProj (TopCat.toSSet.map (extend disks))) ≫ β' = _
  rw [Category.id_comp, cylLeft_comp_proj]
  rfl

private theorem coverNormalizedChainComplexMap_id
    {G : Type u} [Group G] {S : SSet.{u}} (δ : S ⟶ BG G) :
    coverNormalizedChainComplexMap (𝟙 S) δ = 𝟙 (coverNormalizedChainComplex δ) := by
  ext k x
  have h := (SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map_id (simplicialCover δ)
  rw [← simplicialCover.map_id δ] at h
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h k) x

private theorem coverNormalizedChainComplexMap_comp3_eqToIso
    {G : Type u} [Group G] {Q₀ R' S' T' : SSet.{u}}
    (s : Q₀ ⟶ R') (j' : R' ⟶ S') (k' : S' ⟶ T') (u : Q₀ ⟶ T')
    (hu : s ≫ j' ≫ k' = u) (β'' : T' ⟶ BG G)
    {δ : R' ⟶ BG G} (hδ : δ = j' ≫ k' ≫ β'')
    (hcomp : s ≫ δ = u ≫ β'') :
    coverNormalizedChainComplexMap s δ ≫
      (eqToIso (congrArg coverNormalizedChainComplex hδ)).hom ≫
      coverNormalizedChainComplexMap j' (k' ≫ β'') ≫
      coverNormalizedChainComplexMap k' β'' =
    (eqToIso (congrArg coverNormalizedChainComplex hcomp)).hom ≫
      coverNormalizedChainComplexMap u β'' := by
  subst hu; subst hδ
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  let F := SSet.normalizedChainComplexFunctorObj coeffInt.{u}
  have h : F.map (simplicialCover.map (s ≫ j' ≫ k') β'') =
      F.map (simplicialCover.map s (j' ≫ k' ≫ β'')) ≫
      F.map (simplicialCover.map j' (k' ≫ β'')) ≫
      F.map (simplicialCover.map k' β'') := by
    rw [simplicialCover.map_comp, simplicialCover.map_comp, Functor.map_comp, Functor.map_comp]
    rfl
  ext d x
  exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h d) x).symm

set_option maxHeartbeats 600000 in
private theorem realizedCoverCellCycle_hπ_sub
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let : Mono (toTop.map (mappingCylinderPair f).hom) :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
    let P_sub := singularSubsetPair (Set.range (oldIn disks))
    let P_old := singularPairOfMono (oldIn disks)
    have hcls : j ≫ γ = (oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β' := by
      change cylLeft (TopCat.toSSet.map (extend disks)) ≫
        cylProj (TopCat.toSSet.map (extend disks)) ≫ β' =
        𝟙 _ ≫ TopCat.toSSet.map (extend disks) ≫ β'
      rw [Category.id_comp, ← Category.assoc, cylLeft_comp_proj]
    have hcls0 : realizedClassifyingMap disks β' = j ≫ γ :=
      (Category.id_comp _).symm.trans hcls.symm
    let eInnerCast : cokernel (coverNormalizedChainComplexMap i (j ≫ γ)) ≅
        coverNormalizedRelative P_old
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
      eqToIso (congrArg (fun δ ↦ cokernel (coverNormalizedChainComplexMap i δ)) hcls)
    let qOldInv : realizedCoverRelative disks β' ⟶
        coverNormalizedRelative P_old
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
      normalizedCoverRelativeMap (oldInvPair disks)
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')
    let qFull : coverNormalizedRelative (SSetPair.of (i ≫ j)) γ ⟶ coverNormalizedRelative P_sing β' :=
      normalizedCoverRelativeMap (fullToOld disks) β'
    cokernel.π (coverNormalizedChainComplexMap P_sub.hom
        (realizedClassifyingMap disks β')) ≫
        qOldInv ≫ eInnerCast.inv ≫ (coverNormalizedTriple i j γ).f ≫ qFull =
      (eqToIso (congrArg coverNormalizedChainComplex hcls0)).hom ≫
        coverNormalizedChainComplexMap j γ ≫
          coverNormalizedChainComplexMap (fullToOld disks).right β' ≫
            cokernel.π (coverNormalizedChainComplexMap P_sing.hom β') := by
  intro _ _ β' i j γ P_sing P_sub P_old hcls hcls0 eInnerCast qOldInv qFull
  have hδ_old : realizedClassifyingMap disks β' =
      (oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β' :=
    (Category.id_comp _).symm
  have hπ_inner : cokernel.π (coverNormalizedChainComplexMap P_old.hom
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')) ≫
        eInnerCast.inv ≫ (coverNormalizedTriple i j γ).f ≫ qFull =
      (eqToIso (congrArg coverNormalizedChainComplex hcls.symm)).hom ≫
        coverNormalizedChainComplexMap j γ ≫
          coverNormalizedChainComplexMap (fullToOld disks).right β' ≫
            cokernel.π (coverNormalizedChainComplexMap P_sing.hom β') := by
    have h1 : cokernel.π (coverNormalizedChainComplexMap P_old.hom
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')) ≫
          eInnerCast.inv =
        (eqToIso (congrArg coverNormalizedChainComplex hcls.symm)).hom ≫
          cokernel.π (coverNormalizedChainComplexMap i (j ≫ γ)) :=
      cokernel_π_eqToIso_hom P_old hcls.symm
    rw [← Category.assoc, h1, Category.assoc]
    refine congrArg ((eqToIso (congrArg coverNormalizedChainComplex hcls.symm)).hom ≫ ·) ?_
    rw [cokernelπ_coverNormalizedTriple_f_assoc]
    exact congrArg (coverNormalizedChainComplexMap j γ ≫ ·) (cokernel.π_desc _ _ _)
  have hB : cokernel.π (coverNormalizedChainComplexMap P_sub.hom
        (realizedClassifyingMap disks β')) ≫ qOldInv =
      (eqToIso (congrArg coverNormalizedChainComplex hδ_old)).hom ≫
        cokernel.π (coverNormalizedChainComplexMap P_old.hom
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')) := by
    refine (cokernel.π_desc _ _ _).trans ?_
    change coverNormalizedChainComplexMap (𝟙 _) _ ≫ _ = _
    rw [coverNormalizedChainComplexMap_id]
    have h_eq : (eqToIso (congrArg coverNormalizedChainComplex hδ_old)).hom =
        𝟙 (coverNormalizedChainComplex
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')) := by
      have h : congrArg coverNormalizedChainComplex hδ_old = rfl := Subsingleton.elim _ _
      rw [h]
      rfl
    rw [h_eq]
  rw [← Category.assoc, hB, Category.assoc, hπ_inner, ← Category.assoc]
  refine congrArg (· ≫ coverNormalizedChainComplexMap j γ ≫
    coverNormalizedChainComplexMap (fullToOld disks).right β' ≫
      cokernel.π (coverNormalizedChainComplexMap P_sing.hom β')) ?_
  change eqToHom (congrArg coverNormalizedChainComplex hδ_old) ≫
    eqToHom (congrArg coverNormalizedChainComplex hcls.symm) =
    eqToHom (congrArg coverNormalizedChainComplex hcls0)
  exact eqToHom_trans _ _

set_option maxHeartbeats 600000 in
private theorem realizedCoverCellCycle_hLHS_chain
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) :
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let : Mono (toTop.map (mappingCylinderPair f).hom) :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
    let P_old := singularPairOfMono (oldIn disks)
    let P_simp := simplicialAttachmentPair disks
    have hcls : j ≫ γ = (oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β' := by
      change cylLeft (TopCat.toSSet.map (extend disks)) ≫
        cylProj (TopCat.toSSet.map (extend disks)) ≫ β' =
        𝟙 _ ≫ TopCat.toSSet.map (extend disks) ≫ β'
      rw [Category.id_comp, ← Category.assoc, cylLeft_comp_proj]
    let eInnerCast : cokernel (coverNormalizedChainComplexMap i (j ≫ γ)) ≅
        coverNormalizedRelative P_old
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
      eqToIso (congrArg (fun δ ↦ cokernel (coverNormalizedChainComplexMap i δ)) hcls)
    let qOldInv : realizedCoverRelative disks β' ⟶
        coverNormalizedRelative P_old
          ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
      normalizedCoverRelativeMap (oldInvPair disks)
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')
    let qFull : coverNormalizedRelative (SSetPair.of (i ≫ j)) γ ⟶ coverNormalizedRelative P_sing β' :=
      normalizedCoverRelativeMap (fullToOld disks) β'
    ((comparisonMap disks β' ≫ qOldInv ≫ eInnerCast.inv) ≫
        (coverNormalizedTriple i j γ).f) ≫ qFull =
      (eqToIso (congrArg (coverNormalizedRelative P_simp)
        (compSimpToSing_classifying f β disks).symm)).hom ≫
        normalizedCoverRelativeMap (compSimpToSing disks) β' := by
  intro _ _ β' i j γ P_sing P_old P_simp hcls eInnerCast qOldInv qFull
  let P_sub := singularSubsetPair (Set.range (oldIn disks))
  let clsSimp := classifyingMapOfTarget disks β'
  have hcomp_cls := compSimpToSing_classifying f β disks
  have hcls0 : realizedClassifyingMap disks β' = j ≫ γ :=
    (Category.id_comp _).symm.trans hcls.symm
  apply (cancel_epi (cokernel.π (coverNormalizedChainComplexMap P_simp.hom clsSimp))).1
  have hπ_comb : cokernel.π (coverNormalizedChainComplexMap P_simp.hom clsSimp) ≫
        ((comparisonMap disks β' ≫ qOldInv ≫ eInnerCast.inv) ≫
          (coverNormalizedTriple i j γ).f) ≫ qFull =
      coverNormalizedChainComplexMap (singularComparison disks).right
          (realizedClassifyingMap disks β') ≫
        (eqToIso (congrArg coverNormalizedChainComplex hcls0)).hom ≫
        coverNormalizedChainComplexMap j γ ≫
        coverNormalizedChainComplexMap (fullToOld disks).right β' ≫
          cokernel.π (coverNormalizedChainComplexMap P_sing.hom β') := by
    have hA : cokernel.π (coverNormalizedChainComplexMap P_simp.hom clsSimp) ≫
          comparisonMap disks β' =
        coverNormalizedChainComplexMap (singularComparison disks).right
          (realizedClassifyingMap disks β') ≫
          cokernel.π (coverNormalizedChainComplexMap P_sub.hom
            (realizedClassifyingMap disks β')) := cokernel.π_desc _ _ _
    calc
      _ = (cokernel.π (coverNormalizedChainComplexMap P_simp.hom clsSimp) ≫
            comparisonMap disks β') ≫
            qOldInv ≫ eInnerCast.inv ≫ (coverNormalizedTriple i j γ).f ≫ qFull := by
        simp only [Category.assoc]
      _ = coverNormalizedChainComplexMap (singularComparison disks).right
            (realizedClassifyingMap disks β') ≫
            cokernel.π (coverNormalizedChainComplexMap P_sub.hom
              (realizedClassifyingMap disks β')) ≫
            qOldInv ≫ eInnerCast.inv ≫ (coverNormalizedTriple i j γ).f ≫ qFull := by
        rw [hA, Category.assoc]
      _ = _ :=
        congrArg (coverNormalizedChainComplexMap (singularComparison disks).right
          (realizedClassifyingMap disks β') ≫ ·) (realizedCoverCellCycle_hπ_sub f β disks)
  have hπ_rhs : cokernel.π (coverNormalizedChainComplexMap P_simp.hom clsSimp) ≫
        (eqToIso (congrArg (coverNormalizedRelative P_simp) hcomp_cls.symm)).hom ≫
          normalizedCoverRelativeMap (compSimpToSing disks) β' =
      (eqToIso (congrArg coverNormalizedChainComplex hcomp_cls.symm)).hom ≫
        coverNormalizedChainComplexMap (compSimpToSing disks).right β' ≫
          cokernel.π (coverNormalizedChainComplexMap P_sing.hom β') := by
    rw [← Category.assoc, cokernel_π_eqToIso_hom P_simp hcomp_cls.symm, Category.assoc]
    exact congrArg _ (cokernel.π_desc _ _ _)
  have h4 := coverNormalizedChainComplexMap_comp3_eqToIso (singularComparison disks).right
    j (fullToOld disks).right (compSimpToSing disks).right (by
      change (singularComparison disks).right ≫ j ≫ (fullToOld disks).right =
        (singularComparison disks).right ≫ 𝟙 _ ≫ j ≫ (fullToOld disks).right
      exact congrArg ((singularComparison disks).right ≫ ·) (Category.id_comp _).symm)
    β' hcls0 hcomp_cls.symm
  have hAssoc4_gen : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ :
      ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆),
      (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ := by
    intros; simp only [Category.assoc]
  exact hπ_comb.trans ((hAssoc4_gen _ _ _ _ _).symm.trans
    ((congrArg (· ≫ cokernel.π (coverNormalizedChainComplexMap P_sing.hom β')) h4).trans
      ((Category.assoc _ _ _).trans hπ_rhs.symm)))

set_option maxHeartbeats 600000 in
private theorem realizedCoverCellCycle_hLHS_mod
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {J : Type u} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) n) (a : J) :
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    let P_simp := simplicialAttachmentPair disks
    let clsSimp := classifyingMapOfTarget disks β'
    (cylinderUnitCmpIso f β n).hom
      ((realizedPairCokernelIso f β disks n).hom
        (homologyMap (coverNormalizedTriple i j γ).f n
          ((innerToRealizedIso f β disks n).inv
            ((realizedCoverRelative disks β').homologyπ n
              (realizedCoverCellCycle disks β' a))))) =
      homologyMap (normalizedCoverRelativeMap (compSimpToSing disks) β') n
        (homologyMap (eqToIso (congrArg (coverNormalizedRelative P_simp)
          (compSimpToSing_classifying f β disks).symm)).hom n
          (liftedAttachmentCellClass disks clsSimp a)) := by
  intro _ β' i j γ P_simp clsSimp
  let : Mono (toTop.map (mappingCylinderPair f).hom) :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
  let P_old := singularPairOfMono (oldIn disks)
  let qFull : coverNormalizedRelative (SSetPair.of (i ≫ j)) γ ⟶ coverNormalizedRelative P_sing β' :=
    normalizedCoverRelativeMap (fullToOld disks) β'
  have hCancel := realizedPairCokernelIso_hom_comp_cylinderUnitCmpIso f β disks n
  rw [← ModuleCat.comp_apply, hCancel]
  have hCell : (realizedCoverRelative disks β').homologyπ n (realizedCoverCellCycle disks β' a) =
      homologyMap (comparisonMap disks β') n (liftedAttachmentCellClass disks clsSimp a) := by
    rw [realizedCoverCellCycle]
    have hnat := homologyπ_naturality (comparisonMap disks β') n
    exact (ConcreteCategory.congr_hom hnat (simplicialCellCycle disks β' a)).symm
  rw [hCell]
  have hcls : j ≫ γ = (oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β' := by
    change cylLeft (TopCat.toSSet.map (extend disks)) ≫
      cylProj (TopCat.toSSet.map (extend disks)) ≫ β' =
      𝟙 _ ≫ TopCat.toSSet.map (extend disks) ≫ β'
    rw [Category.id_comp, ← Category.assoc, cylLeft_comp_proj]
  let eInnerCast : cokernel (coverNormalizedChainComplexMap i (j ≫ γ)) ≅
      coverNormalizedRelative P_old
        ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
    eqToIso (congrArg (fun δ ↦ cokernel (coverNormalizedChainComplexMap i δ)) hcls)
  let qOldInv : realizedCoverRelative disks β' ⟶
      coverNormalizedRelative P_old ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β') :=
    normalizedCoverRelativeMap (oldInvPair disks)
      ((oldImagePairComparison disks).right ≫ realizedClassifyingMap disks β')
  have hInvHom : (innerToRealizedIso f β disks n).inv =
      homologyMap (qOldInv ≫ eInnerCast.inv) n :=
    innerToRealizedIso_inv_eq f β disks n
  have hComp4 : ∀ {C₁ C₂ C₃ C₄ C₅ : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      (u₁ : C₁ ⟶ C₂) (u₂ : C₂ ⟶ C₃) (u₃ : C₃ ⟶ C₄) (u₄ : C₄ ⟶ C₅)
      {C₂' : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      (v₁ : C₁ ⟶ C₂') (v₂ : C₂' ⟶ C₅),
      ((u₁ ≫ u₂) ≫ u₃) ≫ u₄ = v₁ ≫ v₂ →
      ∀ x : C₁.homology n,
        homologyMap u₄ n (homologyMap u₃ n (homologyMap u₂ n (homologyMap u₁ n x))) =
        homologyMap v₂ n (homologyMap v₁ n x) := by
    intro C₁ C₂ C₃ C₄ C₅ u₁ u₂ u₃ u₄ C₂' v₁ v₂ huv x
    simp only [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, huv]
  rw [hInvHom]
  exact hComp4 (comparisonMap disks β') (qOldInv ≫ eInnerCast.inv)
    (coverNormalizedTriple i j γ).f qFull
    (eqToIso (congrArg (coverNormalizedRelative P_simp)
      (compSimpToSing_classifying f β disks).symm)).hom
    (normalizedCoverRelativeMap (compSimpToSing disks) β')
    (realizedCoverCellCycle_hLHS_chain f β disks)
    (liftedAttachmentCellClass disks clsSimp a)

set_option maxHeartbeats 600000 in
private theorem realizedCoverCellCycle_hRHS_unit
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    {n : ℕ}
    (q : RealizedRelativeDisk
      (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f (sSetTopAdj.unit.app X ≫ β)))
      n) :
    let α := sSetTopAdj.unit.app X ≫ β
    let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
      mono_realizedPairArrow_hom (mappingCylinderPair f)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
    let R := integralCoefficients.{u}
    (coverNormalizedRelativeIntegralHomologyIso P_sing β' n).hom
        ((cylinderUnitCmpIso f β n).hom (liftedDiskClassMod f α q)) =
      SSetPair.homologyMap (SSetPair.homMk
        (simplicialCover.mapOver (cylinderUnitPair f).left (by
          have h := cylinderUnitPair_classifying f β
          have hnat : sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map (cylLeft f)) =
              cylLeft f ≫ sSetTopAdj.unit.app (mappingCylinder f) :=
            (sSetTopAdj.unit.naturality (cylLeft f)).symm
          change sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (toTop.map (cylLeft f)) ≫ β' =
            f ≫ α
          rw [← Category.assoc, hnat, Category.assoc]
          change cylLeft f ≫ (cylinderUnitPair f).right ≫ β' = f ≫ α
          rw [h, ← Category.assoc, cylLeft_comp_proj]))
        (simplicialCover.mapOver (cylinderUnitPair f).right (cylinderUnitPair_classifying f β))
        (by
          apply NatTrans.ext
          funext k
          apply ConcreteCategory.hom_ext
          rintro ⟨σ, x⟩
          apply Prod.ext
          · exact congrArg (fun φ : A ⟶ TopCat.toSSet.obj (toTop.obj (mappingCylinder f)) ↦
              φ.app k σ) (sSetTopAdj.unit.naturality (cylLeft f)).symm
          · rfl)) R n
        (((relativeSimplicialHomologyIsoSingularHomology R n).app
            (simplicialCover.liftedMappingCylinderPair f α)).inv
          (liftedDiskClass f α q)) := by
  intro α _ β' P_sing R
  let e_sing := coverNormalizedRelativeIntegralHomologyIso P_sing β' n
  let e_cyl := coverNormalizedRelativeIntegralHomologyIso (mappingCylinderPair f) (cylProj f ≫ α) n
  let qUnit : coverNormalizedRelative (mappingCylinderPair f) ((cylinderUnitPair f).right ≫ β') ⟶
      coverNormalizedRelative P_sing β' :=
    normalizedCoverRelativeMap (cylinderUnitPair f) β'
  have hnat_u := coverNormalizedRelativeIntegralHomologyIso_naturality
    (cylinderUnitPair f) β' (mapCovered (cylinderUnitPair f) β') rfl
    qUnit (cokernel.π_desc _ _ _) n
  let eCast := eqToIso (congrArg (coverNormalizedRelative (mappingCylinderPair f))
    (cylinderUnitPair_classifying f β))
  have hcast_u := ConcreteCategory.congr_hom hnat_u
    (((homologyFunctor _ _ n).mapIso eCast).inv (liftedDiskClassMod f α q))
  change e_sing.hom (homologyMap qUnit n
    (((homologyFunctor _ _ n).mapIso eCast).inv (liftedDiskClassMod f α q))) = _
  refine hcast_u.trans ?_
  have hinv_eq : (((homologyFunctor _ _ n).mapIso eCast).inv) =
      homologyMap (eqToIso (congrArg (coverNormalizedRelative (mappingCylinderPair f))
        (cylinderUnitPair_classifying f β).symm)).hom n := by
    simp [eCast]
  rw [hinv_eq]
  change SSetPair.homologyMap (mapCovered (cylinderUnitPair f) β') R n
      ((coverNormalizedRelativeIntegralHomologyIso (mappingCylinderPair f)
          ((cylinderUnitPair f).right ≫ β') n).hom
        (homologyMap (eqToIso (congrArg (coverNormalizedRelative (mappingCylinderPair f))
          (cylinderUnitPair_classifying f β).symm)).hom n
          (liftedDiskClassMod f α q))) = _
  rw [integralHomologyIso_eqToIso_hom (mappingCylinderPair f)
    (cylinderUnitPair_classifying f β).symm n]
  have hCancelLifted :
      ((SSetPair.homologyFunctor R n).mapIso
          (eqToIso (coveredCylinderPair_eq_liftedMappingCylinderPair f α))).hom
        (e_cyl.hom (liftedDiskClassMod f α q)) =
      ((relativeSimplicialHomologyIsoSingularHomology R n).app
          (simplicialCover.liftedMappingCylinderPair f α)).inv
        (liftedDiskClass f α q) := by
    let A₁ := e_cyl ≪≫ (SSetPair.homologyFunctor R n).mapIso
      (eqToIso (coveredCylinderPair_eq_liftedMappingCylinderPair f α))
    let A₂ := (relativeSimplicialHomologyIsoSingularHomology R n).app
      (simplicialCover.liftedMappingCylinderPair f α)
    change A₁.hom ((A₁ ≪≫ A₂).inv (liftedDiskClass f α q)) = A₂.inv _
    simp [Iso.trans_inv]
  rw [← hCancelLifted]
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, Functor.mapIso_hom]
  change (SSetPair.homologyMap (coverCastPair (mappingCylinderPair f)
      (cylinderUnitPair_classifying f β).symm) R n ≫
      SSetPair.homologyMap (mapCovered (cylinderUnitPair f) β') R n)
      (e_cyl.hom (liftedDiskClassMod f α q)) =
    (SSetPair.homologyMap (eqToIso (coveredCylinderPair_eq_liftedMappingCylinderPair f α)).hom R n ≫
      SSetPair.homologyMap (SSetPair.homMk _ _ _) R n)
      (e_cyl.hom (liftedDiskClassMod f α q))
  rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]
  refine congrArg (fun u ↦ SSetPair.homologyMap u R n (e_cyl.hom (liftedDiskClassMod f α q))) ?_
  have hPairEq_u : ∀ {Q₁ : SSetPair.{u}}
      (hQ : coveredAttachmentPair (mappingCylinderPair f) (cylProj f ≫ α) = Q₁)
      (m : Q₁ ⟶ coveredAttachmentPair P_sing β'),
      ((eqToIso hQ).hom ≫ m).right =
        simplicialCover.mapOver (cylinderUnitPair f).right (cylinderUnitPair_classifying f β) →
      coverCastPair (mappingCylinderPair f) (cylinderUnitPair_classifying f β).symm ≫
        mapCovered (cylinderUnitPair f) β' = (eqToIso hQ).hom ≫ m := by
    rintro _ rfl m hm
    rw [eqToIso_refl, Iso.refl_hom, Category.id_comp] at hm ⊢
    apply MorphismProperty.Arrow.Hom.ext
    · apply (cancel_mono (coveredAttachmentPair P_sing β').hom).1
      rw [MorphismProperty.Arrow.w, MorphismProperty.Arrow.w]
      congr 1
      rw [hm]
      ext k ⟨σ, x⟩; rfl
    · rw [hm]
      ext k ⟨σ, x⟩; rfl
  refine hPairEq_u (coveredCylinderPair_eq_liftedMappingCylinderPair f α) _ ?_
  have hRight : ∀ {P₁ P₂ : SSetPair.{u}} (hP : P₁ = P₂)
      (hR : P₁.right = P₂.right)
      (m : P₂ ⟶ coveredAttachmentPair P_sing β'),
      ((eqToIso hP).hom ≫ m).right = (eqToIso hR).hom ≫ m.right := by
    rintro _ _ rfl _ m
    simp
  rw [hRight (coveredCylinderPair_eq_liftedMappingCylinderPair f α) rfl]
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  rfl

set_option maxHeartbeats 600000 in
/-- **Core disk-class comparison**: for any family of lifted `(m + 1)`-disks `lift` projected to
`disks j := projectLiftedCylinderDisk f α (lift j)`, the normalized cover triple map
`(coverNormalizedTriple i j γ).f` sends the inner cell basis element corresponding to
`realizedCoverCellCycle disks β' a` (under `innerToRealizedIso` and `realizedPairCokernelIso`)
to a deck-unit multiple `MonoidAlgebra.single g_a 1 • class_a` of the prescribed lifted disk
class `(liftedCylinderRelativeHomologyIso f α (m + 1)).inv (liftedDiskClass f α (lift a))`. -/
theorem realizedCoverCellCycle_triple_eq_unit_smul_liftedClass
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    (hCoverA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ sSetTopAdj.unit.app X ≫ β))))
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover (sSetTopAdj.unit.app X ≫ β))))
    {J : Type u} {m : ℕ}
    (lift : J → RealizedRelativeDisk
      (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f (sSetTopAdj.unit.app X ≫ β)))
      (m + 1)) (a : J) :
    let α := sSetTopAdj.unit.app X ≫ β
    let disks := fun j ↦ projectLiftedCylinderDisk f α (lift j)
    let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
    let i := TopCat.toSSet.map (oldIn disks)
    let j := cylLeft (TopCat.toSSet.map (extend disks))
    let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
    ∃ g : G,
      (realizedPairCokernelIso f β disks (m + 1)).hom
          (homologyMap (coverNormalizedTriple i j γ).f (m + 1)
            ((innerToRealizedIso f β disks (m + 1)).inv
              ((realizedCoverRelative disks β').homologyπ (m + 1)
                (realizedCoverCellCycle disks β' a)))) =
        MonoidAlgebra.single g (1 : ℤ) • liftedDiskClassMod f α (lift a) := by
  intro α disks β' i j γ
  let : Mono (realizedPairArrow (mappingCylinderPair f)).hom :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  let : Mono (toTop.map (mappingCylinderPair f).hom) :=
    mono_realizedPairArrow_hom (mappingCylinderPair f)
  let P_sing := singularPairOfMono (realizedPairArrow (mappingCylinderPair f)).hom
  let P_sub := singularSubsetPair (Set.range (oldIn disks))
  let P_old := singularPairOfMono (oldIn disks)
  let P_simp := simplicialAttachmentPair disks
  let R := integralCoefficients.{u}
  let n := m + 1
  obtain ⟨Φpair, hΦ_proj, hΦ_unit⟩ := exists_cylinderRealizedCoverLiftPair f β hCoverA hCoverX
  -- Step 1: Build the deck-label-1 lift of `simplicialCell disks a` into `coveredAttachmentPair P_simp`
  -- explicitly, then push forward to `coveredAttachmentPair P_sing β'`.
  let clsSimp := classifyingMapOfTarget disks β'
  let uSimp : simplexDiskPair n ⟶ P_simp := simplicialCellPair disks a
  have hσ_eq : ∀ {k : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj k),
      (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv σ).op (topSimplex n) = σ := by
    intro k σ
    apply stdSimplex.objEquiv.injective
    ext t
    rfl
  let topR : (Δ[n] : SSet.{u}) ⟶ simplicialCover (uSimp.right ≫ clsSimp) :=
    { app := fun k ↦ TypeCat.ofHom fun σ ↦
        (σ, (simplexOriginEdge (uSimp.right ≫ clsSimp) (topSimplex n) (stdSimplex.asOrderHom σ 0))⁻¹)
      naturality := fun k l θ ↦ by
        ext σ
        refine Prod.ext rfl ?_
        have hcomp : simplexOriginEdge (uSimp.right ≫ clsSimp) σ (θ.unop.toOrderHom 0) *
            simplexOriginEdge (uSimp.right ≫ clsSimp) (topSimplex n) (stdSimplex.asOrderHom σ 0) =
            simplexOriginEdge (uSimp.right ≫ clsSimp) (topSimplex n)
              (stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0)) := by
          have h := simplexOriginEdge_map (uSimp.right ≫ clsSimp) (stdSimplex.objEquiv σ)
            (topSimplex n) (θ.unop.toOrderHom 0)
          change simplexOriginEdge (uSimp.right ≫ clsSimp)
              ((Δ[n] : SSet.{u}).map (stdSimplex.objEquiv σ).op (topSimplex n)) _ * _ = _ at h
          rwa [hσ_eq σ] at h
        change (simplexOriginEdge (uSimp.right ≫ clsSimp) (topSimplex n)
            (stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ) 0))⁻¹ =
          (simplexOriginEdge (uSimp.right ≫ clsSimp) (topSimplex n) (stdSimplex.asOrderHom σ 0))⁻¹ *
            (simplexOriginEdge (uSimp.right ≫ clsSimp) σ (θ.unop.toOrderHom 0))⁻¹
        have hidx : stdSimplex.asOrderHom ((Δ[n] : SSet.{u}).map θ σ) 0 =
            stdSimplex.asOrderHom σ (θ.unop.toOrderHom 0) := rfl
        rw [hidx, ← hcomp, mul_inv_rev] }
  have htop_proj : topR ≫ simplicialCover.projection (uSimp.right ≫ clsSimp) = 𝟙 _ := rfl
  have htopR_app : topR.app (op ⦋n⦌) (topSimplex n) = (topSimplex n, 1) := by
    refine Prod.ext rfl ?_
    change (simplexOriginEdge (uSimp.right ≫ clsSimp) (topSimplex n) 0)⁻¹ = 1
    rw [simplexOriginEdge_zero, inv_one]
  let liftDiskSimpR : (Δ[n] : SSet.{u}) ⟶ simplicialCover clsSimp :=
    topR ≫ simplicialCover.map uSimp.right clsSimp
  have hliftDiskSimpR_top :
      liftDiskSimpR.app (op ⦋n⦌) (topSimplex n) =
        ((simplicialCell disks a).app (op ⦋n⦌) (topSimplex n), 1) := by
    change (simplicialCover.map uSimp.right clsSimp).app (op ⦋n⦌) (topR.app (op ⦋n⦌) (topSimplex n)) = _
    rw [htopR_app]
    rfl
  have hliftDiskSimpR_fst : ∀ k (σ : (∂Δ[n] : SSet.{u}).obj k),
      (liftDiskSimpR.app k ((simplexDiskPair n).hom.app k σ)).1 =
        P_simp.hom.app k (uSimp.left.app k σ) := by
    intro k σ
    change uSimp.right.app k ((simplexDiskPair n).hom.app k σ) = _
    exact (congrArg (fun φ ↦ φ.app k σ) (MorphismProperty.Arrow.w uSimp)).symm
  let liftDiskSimpL : (∂Δ[n] : SSet.{u}) ⟶ simplicialCover (P_simp.hom ≫ clsSimp) :=
    { app := fun k ↦ TypeCat.ofHom fun σ ↦
        (uSimp.left.app k σ, (liftDiskSimpR.app k ((simplexDiskPair n).hom.app k σ)).2)
      naturality := fun k l θ ↦ by
        ext σ
        apply Prod.ext
        · exact congrArg (fun φ ↦ φ σ) (uSimp.left.naturality θ)
        · have hnat := congrArg (fun φ ↦ (φ ((simplexDiskPair n).hom.app k σ)).2)
            (liftDiskSimpR.naturality θ)
          have hsq : (simplexDiskPair n).hom.app l ((∂Δ[n] : SSet.{u}).map θ σ) =
              (Δ[n] : SSet.{u}).map θ ((simplexDiskPair n).hom.app k σ) :=
            (congrArg (fun φ ↦ φ σ) ((simplexDiskPair n).hom.naturality θ)).symm
          change (liftDiskSimpR.app l ((simplexDiskPair n).hom.app l ((∂Δ[n] : SSet.{u}).map θ σ))).2 =
            (liftDiskSimpR.app k ((simplexDiskPair n).hom.app k σ)).2 *
              (simplexOriginEdge (P_simp.hom ≫ clsSimp) (uSimp.left.app k σ) (θ.unop.toOrderHom 0))⁻¹
          rw [hsq]
          refine hnat.trans ?_
          change (liftDiskSimpR.app k ((simplexDiskPair n).hom.app k σ)).2 *
              (simplexOriginEdge clsSimp (liftDiskSimpR.app k ((simplexDiskPair n).hom.app k σ)).1
                (θ.unop.toOrderHom 0))⁻¹ = _
          congr 2
          change simplexOriginEdge clsSimp (liftDiskSimpR.app k _).1 _ =
            simplexOriginEdge clsSimp (P_simp.hom.app k _) _
          rw [hliftDiskSimpR_fst] }
  let liftDiskSimp : simplexDiskPair n ⟶ coveredAttachmentPair P_simp clsSimp :=
    SSetPair.homMk liftDiskSimpL liftDiskSimpR (by
      ext k σ
      apply Prod.ext
      · exact (hliftDiskSimpR_fst k σ).symm
      · rfl)
  -- Step 2: Compare the pushed-forward lifted disk in `coveredAttachmentPair P_sing β'` with `(lift a).adjoint ≫ Φpair`.
  let hcomp_cls := compSimpToSing_classifying f β disks
  let covCast : coveredAttachmentPair P_simp clsSimp ⟶
      coveredAttachmentPair P_simp ((compSimpToSing disks).right ≫ β') :=
    coverCastPair P_simp hcomp_cls.symm
  let covComp : coveredAttachmentPair P_simp clsSimp ⟶ coveredAttachmentPair P_sing β' :=
    covCast ≫ mapCovered (compSimpToSing disks) β'
  let diskLift1 : simplexDiskPair n ⟶ coveredAttachmentPair P_sing β' :=
    liftDiskSimp ≫ covComp
  let diskLift2 : simplexDiskPair n ⟶ coveredAttachmentPair P_sing β' :=
    (lift a).adjoint ≫ Φpair
  have hSameProj : diskLift1.right ≫ simplicialCover.projection β' =
      diskLift2.right ≫ simplicialCover.projection β' := by
    have h1 : diskLift1.right ≫ simplicialCover.projection β' = (singularDiskMap (disks a)).right := by
      have hcov : covCast.right ≫ simplicialCover.projection ((compSimpToSing disks).right ≫ β') =
          simplicialCover.projection clsSimp := by
        ext k ⟨σ, x⟩; rfl
      change ((topR ≫ simplicialCover.map uSimp.right clsSimp) ≫
        covCast.right ≫ simplicialCover.map (compSimpToSing disks).right β') ≫
        simplicialCover.projection β' = _
      rw [Category.assoc, Category.assoc, Category.assoc,
        map_projection (compSimpToSing disks).right β',
        ← Category.assoc covCast.right, hcov,
        ← Category.assoc (simplicialCover.map uSimp.right clsSimp),
        map_projection uSimp.right clsSimp, Category.assoc,
        ← Category.assoc topR, htop_proj, Category.id_comp]
      -- Now `uSimp.right ≫ (compSimpToSing disks).right = (singularDiskMap (disks a)).right`
      change (simplicialCell disks a ≫ (singularComparison disks).right) ≫
        (𝟙 _ ≫ cylLeft (TopCat.toSSet.map (extend disks)) ≫
          cylProj (TopCat.toSSet.map (extend disks))) = _
      rw [Category.id_comp, cylLeft_comp_proj]
      have hsc : simplicialCell disks a ≫ (singularComparison disks).right =
          (characteristicSingularPairMap disks a).right :=
        congrArg (fun p : simplexDiskPair n ⟶ singularSubsetPair (Set.range (oldIn disks)) ↦ p.right)
          (simplicialCellPair_singularComparison disks a)
      rw [hsc, characteristicSingularPairMap_right, singularDiskMap_right]
      change sSetTopAdj.homEquiv (Δ[n] : SSet.{u}) (attachment disks) (TopCat.ofHom (cell disks a)) ≫
        TopCat.toSSet.map (extend disks) = sSetTopAdj.homEquiv _ _ (disks a).right
      rw [← Adjunction.homEquiv_naturality_right]
      apply congrArg (sSetTopAdj.homEquiv (Δ[n] : SSet.{u}) _)
      apply ConcreteCategory.hom_ext
      exact extend_cell disks a
    have h2 : diskLift2.right ≫ simplicialCover.projection β' = (singularDiskMap (disks a)).right := by
      change (lift a).adjoint.right ≫ Φpair.right ≫ simplicialCover.projection β' = _
      rw [hΦ_proj, RealizedRelativeDisk.adjoint_right, singularDiskMap_right]
      exact (sSetTopAdj.homEquiv_naturality_right (lift a).right
        (toTop.map (simplicialCover.projection (cylProj f ≫ α)))).symm
    exact h1.trans h2.symm
  have : (simplexDiskPair n).right.IsPreconnected := by
    have : PathConnectedSpace (toTop.obj (Δ[n] : SSet.{u})) :=
      (SimplexCategory.toTopHomeo.{u} ⦋n⦌).symm.pathConnectedSpace
    exact isPreconnected_of_pathConnectedSpace_realization (Δ[n] : SSet.{u})
  let v0 : (simplexDiskPair n).right _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g_deck : G := (diskLift2.right.app (op ⦋0⦌) v0).2 * ((diskLift1.right.app (op ⦋0⦌) v0).2)⁻¹
  have hPairEq : diskLift1 ≫ mulLeftPair P_sing β' g_deck = diskLift2 := by
    have hR := eq_comp_mulLeft_of_comp_projection_eq diskLift1.right diskLift2.right hSameProj v0
    apply MorphismProperty.Arrow.Hom.ext
    · apply (cancel_mono (coveredAttachmentPair P_sing β').hom).1
      rw [MorphismProperty.Arrow.w, MorphismProperty.Arrow.w]
      exact congrArg ((simplexDiskPair n).hom ≫ ·) hR
    · exact hR
  -- Step 3: Push equality through `SSetPair.homologyMap _ R n` and compare with the `ℤ[G]`-module equation!
  refine ⟨g_deck⁻¹, ?_⟩
  let e_sing := coverNormalizedRelativeIntegralHomologyIso P_sing β' n
  let cmpIso := cylinderUnitCmpIso f β n
  apply (ModuleCat.mono_iff_injective cmpIso.hom).1 inferInstance
  apply (AddCommGrpCat.mono_iff_injective e_sing.hom).1 inferInstance
  -- Now evaluate `e_sing.hom (cmpIso.hom LHS)` using `realizedCoverCellCycle_hLHS_mod`
  have hLHS : e_sing.hom (cmpIso.hom
      ((realizedPairCokernelIso f β disks n).hom
        (homologyMap (coverNormalizedTriple i j γ).f n
          ((innerToRealizedIso f β disks n).inv
            ((realizedCoverRelative disks β').homologyπ n
              (realizedCoverCellCycle disks β' a)))))) =
      SSetPair.homologyMap diskLift1 R n ((diskTopHomologyIso n R).hom (ULift.up 1)) := by
    rw [realizedCoverCellCycle_hLHS_mod f β disks a]
    have hnat := coverNormalizedRelativeIntegralHomologyIso_naturality
      (compSimpToSing disks) β' (mapCovered (compSimpToSing disks) β') rfl
      (normalizedCoverRelativeMap (compSimpToSing disks) β') (cokernel.π_desc _ _ _) n
    have h1 := ConcreteCategory.congr_hom hnat
      (homologyMap (eqToIso (congrArg (coverNormalizedRelative P_simp) hcomp_cls.symm)).hom n
        (liftedAttachmentCellClass disks clsSimp a))
    refine h1.trans ?_
    change SSetPair.homologyMap (mapCovered (compSimpToSing disks) β') R n
        ((coverNormalizedRelativeIntegralHomologyIso P_simp ((compSimpToSing disks).right ≫ β') n).hom
          (homologyMap (eqToIso (congrArg (coverNormalizedRelative P_simp) hcomp_cls.symm)).hom n
            (liftedAttachmentCellClass disks clsSimp a))) = _
    rw [integralHomologyIso_eqToIso_hom P_simp hcomp_cls.symm n,
      coverNormalizedRelativeIntegralHomologyIso_liftedAttachmentCellClass
        disks clsSimp a liftDiskSimp hliftDiskSimpR_top]
    simp only [diskLift1, covComp, covCast, SSetPair.homologyMap_comp, CategoryTheory.comp_apply]
    rfl
  -- Now evaluate `e_sing.hom (cmpIso.hom RHS)` using `realizedCoverCellCycle_hRHS_unit`
  have hRHS : e_sing.hom (cmpIso.hom
      (MonoidAlgebra.single g_deck⁻¹ (1 : ℤ) • liftedDiskClassMod f α (lift a))) =
      SSetPair.homologyMap (diskLift2 ≫ mulLeftPair P_sing β' g_deck⁻¹) R n
        ((diskTopHomologyIso n R).hom (ULift.up 1)) := by
    rw [map_smul, coverNormalizedRelativeIntegralHomologyIso_smul_single,
      SSetPair.homologyMap_comp, CategoryTheory.comp_apply]
    congr 1
    rw [realizedCoverCellCycle_hRHS_unit f β (lift a), ← hΦ_unit, SSetPair.homologyMap_comp,
      CategoryTheory.comp_apply]
    have hUnitIso :
        SSetPair.homologyMap (realizationSingularPairUnit.app
            (simplicialCover.liftedMappingCylinderPair f (sSetTopAdj.unit.app X ≫ β))) R n
          (((relativeSimplicialHomologyIsoSingularHomology R n).app
              (simplicialCover.liftedMappingCylinderPair f α)).inv
            (liftedDiskClass f α (lift a))) =
        liftedDiskClass f α (lift a) := by
      rw [← relativeSimplicialHomologyIsoSingularHomology_hom_app]
      exact ConcreteCategory.congr_hom
        (((relativeSimplicialHomologyIsoSingularHomology R n).app _).inv_hom_id) _
    refine (congrArg (SSetPair.homologyMap Φpair R n) hUnitIso).trans ?_
    simp only [liftedDiskClass, diskLift2, SSetPair.homologyMap_comp, CategoryTheory.comp_apply]
    rfl
  -- Conclude: `diskLift2 ≫ mulLeftPair P_sing β' g_deck⁻¹ = diskLift1`!
  rw [hLHS, hRHS]
  congr 1
  rw [← hPairEq, Category.assoc]
  have hMulInv : mulLeftPair P_sing β' g_deck ≫ mulLeftPair P_sing β' g_deck⁻¹ = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · change simplicialCover.mulLeft _ g_deck ≫ simplicialCover.mulLeft _ g_deck⁻¹ = 𝟙 _
      rw [← simplicialCover.mulLeft_mul, inv_mul_cancel, simplicialCover.mulLeft_one]
    · change simplicialCover.mulLeft _ g_deck ≫ simplicialCover.mulLeft _ g_deck⁻¹ = 𝟙 _
      rw [← simplicialCover.mulLeft_mul, inv_mul_cancel, simplicialCover.mulLeft_one]
  rw [hMulInv, Category.comp_id]

/-! ### Part 4: Killing spanning families and bases; discharging `DominatedWallStepAttachmentProvider` -/

set_option maxHeartbeats 600000 in
/-- **Spanning disk attachment kills cover cone homology through degree `m + 1`**:
if the lifted `(m + 1)`-disks `lift : J → ...` realize a `ℤ[G]`-spanning family of
`H_{m+1}(liftedCylinderRelativeChains f α)` and lower relative homology vanishes for `k < m + 1`,
then the realized attachment cone vanishes for all `k ≤ m + 1`. -/
theorem isZero_attachmentCoverCone_of_spanningLifts
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (hCoverA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ sSetTopAdj.unit.app X ≫ β))))
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover (sSetTopAdj.unit.app X ≫ β))))
    {m : ℕ}
    (hLower : ∀ k < m + 1,
      IsZero ((liftedCylinderRelativeChains f (sSetTopAdj.unit.app X ≫ β)).homology k))
    {J : Type u}
    (lift : J → RealizedRelativeDisk
      (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f (sSetTopAdj.unit.app X ≫ β)))
      (m + 1))
    (hspan : Submodule.span (MonoidAlgebra ℤ G)
      (Set.range (fun j ↦ liftedDiskClassMod f (sSetTopAdj.unit.app X ≫ β) (lift j))) = ⊤) :
    let α := sSetTopAdj.unit.app X ≫ β
    let disks := fun j ↦ projectLiftedCylinderDisk f α (lift j)
    ∀ k ≤ m + 1,
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
        (TopCat.toSSet.map (extend disks))
        (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β))).homology k) := by
  intro α disks k hk
  let : (TopCat.toSSet.obj (toTop.obj (mappingCylinder f))).KanComplex := singularSet_kanComplex _
  let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
  let i := TopCat.toSSet.map (oldIn disks)
  let j := cylLeft (TopCat.toSSet.map (extend disks))
  let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
  refine (homotopyCofiber_homologyIso_coverNormalizedRelative
    (TopCat.toSSet.map (extend disks)) β' k).isZero_iff.mpr ?_
  let p := (realizedPairCokernelIso f β disks (m + 1)).hom
  let classes : J → (cokernel (coverNormalizedChainComplexMap i (j ≫ γ))).homology (m + 1) :=
    fun a ↦ (innerToRealizedIso f β disks (m + 1)).inv
      ((realizedCoverRelative disks β').homologyπ (m + 1)
        (realizedCoverCellCycle disks β' a))
  have hspan' : Submodule.span (MonoidAlgebra ℤ G)
      (Set.range (fun a ↦ p (homologyMap (coverNormalizedTriple i j γ).f (m + 1) (classes a)))) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨g, hg⟩ := realizedCoverCellCycle_triple_eq_unit_smul_liftedClass f β hCoverA hCoverX lift a
    have hmem : MonoidAlgebra.single g (1 : ℤ) • liftedDiskClassMod f α (lift a) ∈
        Submodule.span (MonoidAlgebra ℤ G)
          (Set.range (fun a ↦ p (homologyMap (coverNormalizedTriple i j γ).f (m + 1) (classes a)))) :=
      Submodule.subset_span ⟨a, hg⟩
    have hmul := Submodule.smul_mem _ (MonoidAlgebra.single g⁻¹ (1 : ℤ)) hmem
    rwa [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, one_smul] at hmul
  have hInner : ∀ l < m + 1, IsZero ((cokernel (coverNormalizedChainComplexMap i (j ≫ γ))).homology l) := by
    intro l hl
    exact (isZero_realizedCoverRelativeHomology disks β' hModel l (Nat.ne_of_lt hl)).of_iso
      (innerToRealizedIso f β disks l)
  have hFull : ∀ l < m + 1, IsZero ((cokernel (coverNormalizedChainComplexMap (i ≫ j) γ)).homology l) := by
    intro l hl
    exact (hLower l hl).of_iso (realizedPairCokernelIso f β disks l)
  exact isZero_coverNormalizedTriple_homology_of_span i j γ (m + 1) p classes hspan' hInner hFull k hk

/-- **Unconditional discharge of `DominatedWallStepAttachmentProvider`**:
for every compact connected Kan complex `X`, every fixed singular classifier
`β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G` with `[(SSet.mapFundamentalGroupoid β).IsEquivalence]`,
every vertex `x₀ : X.obj _⦋0⦌`, and every inductive degree `m ≥ 1`,
`DominatedWallStepAttachmentProvider β x₀ m` holds unconditionally. -/
theorem dominatedWallStepAttachmentProvider_of_isCompactObject
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (x₀ : X.obj _⦋0⦌)
    (β : TopCat.toSSet.obj (toTop.obj X.obj) ⟶ BG G)
    [(SSet.mapFundamentalGroupoid β).IsEquivalence]
    (m : ℕ) (hm : 1 ≤ m) :
    DominatedWallStepAttachmentProvider β x₀ m := by
  let : X.obj.KanComplex := X.property
  let : ((𝟭 SSet).obj X.obj).KanComplex := X.property
  let α := sSetTopAdj.unit.app X.obj ≫ β
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)) :=
    simplyConnectedSpace_toTop_simplicialCover_pullbackSingularClassifier β x₀
  obtain ⟨P, N, ⟨eP⟩, hPFin, hPProj, hPBound⟩ :=
    exists_projective_normalizedCover_model_of_isCompactObject X hCompact α
  intro S
  let : S.source.Finite := S.finite
  have hLowerCone : ∀ k < m + 1,
      (homotopyCofiber (coverNormalizedChainComplexMap S.map α)).ExactAt k := by
    intro k hk
    rw [exactAt_iff_isZero_homology]
    exact (isZero_homotopyCofiber_iff_mappingCylinderPair S.map α k).2
      (S.relCoverHomologyZero k (Nat.lt_succ_iff.mp hk))
  have hFinCone : Module.Finite (MonoidAlgebra ℤ G)
      ((homotopyCofiber (coverNormalizedChainComplexMap S.map α)).homology (m + 1)) :=
    coverNormalizedChainComplexMap_cone_homology_finite S.map α eP.symm N hPFin hPProj hPBound
      (m + 1) hLowerCone
  have hFinCyl : Module.Finite (MonoidAlgebra ℤ G)
      ((liftedCylinderRelativeChains S.map α).homology (m + 1)) :=
    Module.Finite.equiv (homotopyCofiber_homologyIso_coverNormalizedRelative S.map α (m + 1)).toLinearEquiv
  obtain ⟨r, classes, hClassesSpan⟩ := Module.Finite.exists_fin
    (R := MonoidAlgebra ℤ G) (M := (liftedCylinderRelativeChains S.map α).homology (m + 1))
  obtain ⟨liftFin, _, hLift⟩ :=
    projectedDiskClasses_of_dominatedStage (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) hCoverX S classes
  let J := ULift.{u} (Fin r)
  let lift : J → RealizedRelativeDisk
      (realizedPairArrow (simplicialCover.liftedMappingCylinderPair S.map α)) (m + 1) :=
    fun j ↦ liftFin j.down
  have hSpan : Submodule.span (MonoidAlgebra ℤ G)
      (Set.range (fun j ↦ liftedDiskClassMod S.map α (lift j))) = ⊤ := by
    have hRange : Set.range (fun j ↦ liftedDiskClassMod S.map α (lift j)) = Set.range classes := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.down, (hLift j.down).1.symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨ULift.up k, (hLift k).1⟩
    rw [hRange, hClassesSpan]
  have hLowerCyl : ∀ k < m + 1, IsZero ((liftedCylinderRelativeChains S.map α).homology k) := by
    intro k hk
    exact (isZero_coverNormalizedRelative_iff_mappingCylinderPair S.map α k).2
      (S.relCoverHomologyZero k (Nat.lt_succ_iff.mp hk))
  exact ⟨J, inferInstance, fun j ↦ projectLiftedCylinderDisk S.map α (lift j),
    isZero_attachmentCoverCone_of_spanningLifts S.map β S.model S.simplyConnectedCover hCoverX
      hLowerCyl lift hSpan⟩

/-- **Basis disk attachment makes the relative cover cone acyclic in EVERY degree**:
if `H_k(liftedCylinderRelativeChains f α) = 0` for all `k ≠ m + 1` and `lift : J → ...`
realizes a `ℤ[G]`-basis of `H_{m+1}(liftedCylinderRelativeChains f α)`, then attaching the
projected cylinder disks kills `H_k(homotopyCofiber ...)` for **every `k : ℕ`**. -/
theorem isZero_attachmentCoverCone_of_basisLifts
    {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X)
    (β : TopCat.toSSet.obj (toTop.obj X) ⟶ BG G)
    (hModel : FiniteCellAssembly.Model (toTop.obj A))
    (hCoverA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ sSetTopAdj.unit.app X ≫ β))))
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover (sSetTopAdj.unit.app X ≫ β))))
    {m : ℕ}
    (hOther : ∀ k, k ≠ m + 1 →
      IsZero ((liftedCylinderRelativeChains f (sSetTopAdj.unit.app X ≫ β)).homology k))
    {J : Type u}
    (basis : Module.Basis J (MonoidAlgebra ℤ G)
      ((liftedCylinderRelativeChains f (sSetTopAdj.unit.app X ≫ β)).homology (m + 1)))
    (lift : J → RealizedRelativeDisk
      (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f (sSetTopAdj.unit.app X ≫ β)))
      (m + 1))
    (hBasis : ∀ j, liftedDiskClassMod f (sSetTopAdj.unit.app X ≫ β) (lift j) = basis j) :
    let α := sSetTopAdj.unit.app X ≫ β
    let disks := fun j ↦ projectLiftedCylinderDisk f α (lift j)
    ∀ k,
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
        (TopCat.toSSet.map (extend disks))
        (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β))).homology k) := by
  intro α disks k
  let : (TopCat.toSSet.obj (toTop.obj (mappingCylinder f))).KanComplex := singularSet_kanComplex _
  let β' := TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β
  let i := TopCat.toSSet.map (oldIn disks)
  let j := cylLeft (TopCat.toSSet.map (extend disks))
  let γ := cylProj (TopCat.toSSet.map (extend disks)) ≫ β'
  refine (homotopyCofiber_homologyIso_coverNormalizedRelative
    (TopCat.toSSet.map (extend disks)) β' k).isZero_iff.mpr ?_
  let T := coverNormalizedTriple i j γ
  have hT : T.ShortExact := coverNormalizedTriple_shortExact i j γ
  have hInnerZero : ∀ l, l ≠ m + 1 → IsZero (T.X₁.homology l) := fun l hl ↦
    (isZero_realizedCoverRelativeHomology disks β' hModel l hl).of_iso
      (innerToRealizedIso f β disks l)
  have hFullZero : ∀ l, l ≠ m + 1 → IsZero (T.X₂.homology l) := fun l hl ↦
    (hOther l hl).of_iso (realizedPairCokernelIso f β disks l)
  -- Show `homologyMap T.f (m + 1)` is an isomorphism by comparing `ℤ[G]`-bases!
  obtain ⟨bReal, hbReal⟩ := exists_basis_realizedCoverRelativeHomology disks β' hModel
  let bInner : Module.Basis J (MonoidAlgebra ℤ G) (T.X₁.homology (m + 1)) :=
    bReal.map (innerToRealizedIso f β disks (m + 1)).symm.toLinearEquiv
  choose g_unit hg_unit using fun a ↦
    realizedCoverCellCycle_triple_eq_unit_smul_liftedClass f β hCoverA hCoverX lift a
  -- Scale each basis element `basis a` by the unit `MonoidAlgebra.single (g_unit a) 1`
  let uUnit (a : J) : (MonoidAlgebra ℤ G)ˣ :=
    { val := MonoidAlgebra.single (g_unit a) (1 : ℤ)
      inv := MonoidAlgebra.single (g_unit a)⁻¹ (1 : ℤ)
      val_inv := by rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def]
      inv_val := by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def] }
  let bTarget : Module.Basis J (MonoidAlgebra ℤ G)
      ((liftedCylinderRelativeChains f α).homology (m + 1)) :=
    basis.unitsSMul uUnit
  let φ := homologyMap T.f (m + 1) ≫ (realizedPairCokernelIso f β disks (m + 1)).hom
  have hφ_eq : φ.hom = (bInner.equiv bTarget (Equiv.refl J)).toLinearMap := by
    apply bInner.ext
    intro a
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
    change (realizedPairCokernelIso f β disks (m + 1)).hom
        (homologyMap T.f (m + 1) (bInner a)) = uUnit a • basis a
    dsimp only [bInner]
    rw [Module.Basis.map_apply, hbReal a]
    change (realizedPairCokernelIso f β disks (m + 1)).hom
        (homologyMap T.f (m + 1)
          ((innerToRealizedIso f β disks (m + 1)).inv
            ((realizedCoverRelative disks β').homologyπ (m + 1)
              (realizedCoverCellCycle disks β' a)))) =
      MonoidAlgebra.single (g_unit a) (1 : ℤ) • basis a
    rw [hg_unit a, hBasis a]
  have hφ_iso : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 (by
    change Function.Bijective φ.hom
    rw [hφ_eq]
    exact (bInner.equiv bTarget (Equiv.refl J)).bijective)
  have hTf_iso : IsIso (homologyMap T.f (m + 1)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (homologyMap T.f (m + 1))
      (realizedPairCokernelIso f β disks (m + 1)).hom inferInstance hφ_iso
  -- Long exact sequence of `T` kills `T.X₃.homology k` for ALL `k : ℕ`!
  change IsZero (T.X₃.homology k)
  rw [← exactAt_iff_isZero_homology]
  by_cases hk1 : k = m + 1
  · subst k
    exact hT.exactAt_X₃ (m + 1) inferInstance fun l hl ↦ by
      change l + 1 = m + 1 at hl
      exact ⟨fun _ _ _ ↦ (hInnerZero l (by omega)).eq_of_tgt _ _⟩
  · by_cases hk2 : k = m + 2
    · subst k
      exact hT.exactAt_X₃ (m + 2) ⟨fun _ _ _ ↦ (hFullZero (m + 2) (by omega)).eq_of_src _ _⟩
        fun l hl ↦ by
          change l + 1 = m + 2 at hl
          have hlm : l = m + 1 := by omega
          subst hlm
          exact inferInstance
    · refine hT.exactAt_X₃ k ⟨fun _ _ _ ↦ (hFullZero k hk1).eq_of_src _ _⟩ fun l hl ↦ ?_
      change l + 1 = k at hl
      exact ⟨fun _ _ _ ↦ (hInnerZero l (by omega)).eq_of_tgt _ _⟩

end

end HigherToposTheory.WallCoverDiskKilling
