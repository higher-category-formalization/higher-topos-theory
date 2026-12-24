module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianFibrations
import LeanFormalizations.Quasicategories.FibrationDuality
import all LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# The truncation tower coCartesian fibration (`HTT Remark 5.5.6.24`)

This module formalizes
[HTT Remark 5.5.6.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516)
(April 9, 2017, printed pp. 498–499) on top of the total truncation fibration mounted in
`HigherToposTheory.Chapter7.PostnikovTowerExtension`, cleanly scoped in namespace
`HigherToposTheory.TruncationTowerFibration`.

## Main results

Let `C` be an ∞-category (a quasicategory `C : SSet.{u}`).

1. **The truncation fibration `p : E ⟶ N(ℤ_{≥ 0}^∞)^op`** (`total`, `proj`, `pretowerTotal`,
   `pretowerProj`):
   `total C` is the full subcategory `E ⊆ C × N(ℤ_{≥ 0}^∞)^op` spanned by pairs `(x, k)` where `x`
   is `n`-truncated whenever `k = n ∈ ℕ` (with no condition at `k = ∞`).
   - `innerFibration_proj` and `isCartesianFibration_proj`: `proj C` is unconditionally an inner
     fibration and a Cartesian fibration.
   - `isCocartesianEdge_of_nat_target_iff` and `isCocartesianEdge_of_top_target_iff`: complete
     characterization of `proj C`-coCartesian edges: an edge over `a → n` (`n ∈ ℕ`) is
     `proj C`-coCartesian iff its `C`-component is a `τ≤n C`-localization morphism, and an edge
     over `∞ → ∞` is `proj C`-coCartesian iff its `C`-component is an equivalence in `C`.
   - `isCocartesianFibration_proj` and `isCocartesianFibration_pretowerProj`: whenever every
     truncation subcategory `τ≤n C ⊆ C` (`n : ℕ`) is reflective, both `proj C` and its base change
     `pretowerProj C : E ×_{N(ℤ_{≥ 0}^∞)^op} N(ℤ_{≥ 0})^op ⟶ N(ℤ_{≥ 0})^op` are coCartesian
     fibrations.
   - `isCocartesianFibration_proj_of_isInfinityTopos` and
     `isCocartesianFibration_pretowerProj_of_isInfinityTopos`: unconditional specialization to every
     ∞-topos via `IsInfinityTopos.isReflectiveSubcategory_truncated`.

2. **Canonical fiber identifications**:
   - `topFiberIso C : pullback (proj C) (SSet.const (X := Δ[0]) postnikovTopVertex) ≅ C`
   - `natFiberIso C n : pullback (proj C) (SSet.const (X := Δ[0]) (postnikovNatVertex n)) ≅ τ≤n C`

3. **Classification of the truncation tower**:
   Pulling back `proj C` along the edge `∞ → n` (resp. `m → n` for `n ≤ m`) yields a Cartesian
   interval correspondence `topToNatCorrespondence C n` (resp. `natToNatCorrespondence C hnm`)
   with strict fiber isomorphisms at both endpoints:
   - `isAssociatedRight_topToNatCorrespondence` / `isAssociatedRight_natToNatCorrespondence`: the
     Cartesian pullback functor is the full subcategory inclusion `τ≤n C ↪ C` (resp.
     `τ≤n C ↪ τ≤m C`).
   - `isAssociatedLeft_topToNatCorrespondence_iff` / `isAssociatedLeft_natToNatCorrespondence_iff`:
     a functor `L : C ⟶ τ≤n C` (resp. `L : τ≤m C ⟶ τ≤n C`) is the coCartesian pushforward along
     `∞ → n` (resp. `m → n`) if and only if `L` is left adjoint to the truncation inclusion
     `τ≤n C ↪ C` (resp. `τ≤n C ↪ τ≤m C`).
   - `isAssociatedLeft_natToNatCorrespondence_of_truncation`: restricting any `n`-truncation
     reflector `τ≤n : C ⟶ τ≤n C` to `τ≤m C` gives the coCartesian pushforward along `m → n`.

4. **Postnikov towers and Postnikov pretowers as coCartesian sections (unified with `PostnikovTowers`)**:
   - `postnikovTowersIsoCocartesianSections`: strict simplicial isomorphism
     `postnikovTowers C ≅ cocartesianSections (proj C)`, compatible with evaluation at `∞`
     (`postnikovEvalTop_comm_cocartesianSections`,
     `isCategoricalEquivalence_cocartesianSectionsEvaluation_top`).
   - Reuses `PostnikovTowers.IsPostnikovPretower`, `PostnikovTowers.postnikovPretowers`, and
     `PostnikovTowers.postnikovTowerForget`, proving `postnikovPretowersIsoCocartesianSections`
     (`PostnikovTowers.postnikovPretowers C ≅ cocartesianSections (pretowerProj C)`), compatibility
     with `PostnikovTowers.postnikovTowerForget` (`postnikovTowerForget_comm_cocartesianSections`,
     `postnikovTowerToPretower_comm_cocartesianSections`), and the coCartesian-section
     characterization of convergence
     (`hasConvergentPostnikovTowers_iff_categoricalEquivalences_cocartesianSectionsToPretower`).

Note on scope: HTT Remark 5.5.6.24 assumes a presentable ∞-category `C` (which implies
`∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)` via HTT Proposition
5.5.6.18, currently formalized for ∞-topoi) and remarks that by HTT Proposition 3.3.3.1 (still
planned) convergence of Postnikov towers is equivalent to `C` being the homotopy limit of the
sequence `⋯ → τ≤2 C → τ≤1 C → τ≤0 C`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (opEdgeMap opEdgeMap_comp sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open HigherToposTheory.PointwiseKanExtension
  (strictSectionVertexEquiv strictSectionVertexEquiv_parameter sectionSpaceParameterFamily
    sectionSpaceParameterFamily_eq)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.TruncationTowerFibration

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Section 1: Extended index poset, pretower index, total space, and projections -/

/-- The extended nonnegative integers `ℤ_{≥ 0}^∞ = WithTop (ULift ℕ)`. -/
abbrev ExtendedNat : Type u := postnikovPoset.{u}

/-- The opposite nerve `N(ℤ_{≥ 0}^∞)^op` indexing towers `X(∞) → ⋯ → X(1) → X(0)`. -/
abbrev Index : SSet.{u} := postnikovIndex.{u}

/-- The subcomplex `E ⊆ C × N(ℤ_{≥ 0}^∞)^op` spanned by pairs `(x, k)` with `x` `n`-truncated
whenever `k = n ∈ ℕ`. -/
abbrev totalSubcomplex (C : SSet.{u}) : (C ⊗ Index.{u}).Subcomplex :=
  postnikovTotalSubcomplex C

/-- The total ∞-category `E` of the truncation tower fibration. -/
abbrev total (C : SSet.{u}) : SSet.{u} := postnikovTotal C

/-- The projection `p : E ⟶ N(ℤ_{≥ 0}^∞)^op`. -/
abbrev proj (C : SSet.{u}) : total C ⟶ Index.{u} := postnikovProj C

/-- The nerve `N(ℤ_{≥ 0})` in `SSet.{u}`, reused from `HigherToposTheory.PostnikovTowers`. -/
abbrev PretowerNerve : SSet.{u} := PostnikovTowers.pretowerNerve.{u}

/-- The opposite nerve `N(ℤ_{≥ 0})^op` indexing pretowers `⋯ → X(2) → X(1) → X(0)`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev PretowerIndex : SSet.{u} := PostnikovTowers.pretowerIndex.{u}

/-- The canonical nerve inclusion `N(ℤ_{≥ 0}) ↪ N(ℤ_{≥ 0}^∞)`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerNerveInclusion : PretowerNerve.{u} ⟶ postnikovNerve.{u} :=
  PostnikovTowers.pretowerNerveIncl.{u}

/-- The canonical opposite-nerve inclusion `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerInclusion : PretowerIndex.{u} ⟶ Index.{u} :=
  PostnikovTowers.pretowerIndexIncl.{u}

/-- The vertex `n ∈ ℕ` in `N(ℤ_{≥ 0})`, reused from `HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerNerveVertex (n : ℕ) : PretowerNerve.{u} _⦋0⦌ :=
  PostnikovTowers.pretowerNerveVertex.{u} n

/-- The vertex `n ∈ ℕ` in `N(ℤ_{≥ 0})^op`, reused from `HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerVertex (n : ℕ) : PretowerIndex.{u} _⦋0⦌ :=
  PostnikovTowers.pretowerIndexVertex.{u} n

/-- Extract the natural number of a vertex of `N(ℤ_{≥ 0})^op`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerIndexNat (v : PretowerIndex.{u} _⦋0⦌) : ℕ :=
  PostnikovTowers.pretowerIndexVertexVal v

theorem pretowerIndexNat_pretowerVertex (n : ℕ) :
    pretowerIndexNat (pretowerVertex.{u} n) = n :=
  PostnikovTowers.pretowerIndexVertexVal_of n

theorem pretowerIndexNat_eq_iff {v : PretowerIndex.{u} _⦋0⦌} {n : ℕ} :
    pretowerIndexNat v = n ↔ v = pretowerVertex.{u} n :=
  PostnikovTowers.pretowerIndexVertexVal_eq_iff

/-- For `n ≤ m`, the edge `n → m` in `N(ℤ_{≥ 0})`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerNerveEdge {n m : ℕ} (hnm : n ≤ m) :
    (Δ[1] : SSet.{u}) ⟶ PretowerNerve.{u} :=
  PostnikovTowers.pretowerNerveEdge.{u} hnm

/-- For `n ≤ m`, the edge `m → n` in `N(ℤ_{≥ 0})^op`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerEdge {n m : ℕ} (hnm : n ≤ m) :
    (Δ[1] : SSet.{u}) ⟶ PretowerIndex.{u} :=
  PostnikovTowers.pretowerIndexEdge.{u} hnm

theorem pretowerInclusion_app_zero (n : ℕ) :
    pretowerInclusion.{u}.app (op ⦋0⦌) (pretowerVertex.{u} n) = postnikovNatVertex.{u} n :=
  PostnikovTowers.pretowerIndexIncl_app_vertex n

theorem pretowerEdge_comp_pretowerInclusion {n m : ℕ} (hnm : n ≤ m) :
    pretowerEdge.{u} hnm ≫ pretowerInclusion.{u} = postnikovNatToNatEdge.{u} hnm :=
  PostnikovTowers.pretowerIndexEdge_comp_incl hnm

theorem pretowerEdge_refl (n : ℕ) :
    pretowerEdge.{u} (le_refl n) = SSet.const (pretowerVertex.{u} n) :=
  PostnikovTowers.pretowerIndexEdge_refl n

/-- Every edge of `N(ℤ_{≥ 0})^op` has the form `pretowerEdge hnm` for a unique `n ≤ m`. -/
theorem eq_pretowerEdge (f : (Δ[1] : SSet.{u}) ⟶ PretowerIndex.{u}) :
    ∃ (n m : ℕ) (hnm : n ≤ m), f = pretowerEdge.{u} hnm :=
  PostnikovTowers.eq_pretowerIndexEdge f

/-- The pullback total space `E ×_{N(ℤ_{≥ 0}^∞)^op} N(ℤ_{≥ 0})^op` over the pretower index. -/
abbrev pretowerTotal (C : SSet.{u}) : SSet.{u} :=
  pullback (proj C) pretowerInclusion.{u}

/-- The induced fibration `E ×_{N(ℤ_{≥ 0}^∞)^op} N(ℤ_{≥ 0})^op ⟶ N(ℤ_{≥ 0})^op`. -/
abbrev pretowerProj (C : SSet.{u}) : pretowerTotal C ⟶ PretowerIndex.{u} :=
  pullback.snd (proj C) pretowerInclusion.{u}

/-! ### Section 2: Inner, Cartesian, and coCartesian fibration properties -/

/-- Helper: `Index.op` is a quasicategory. -/
private theorem quasicategory_op_index : (opFunctor.obj Index.{u}).Quasicategory := by
  have : ((𝟭 SSet.{u}).obj postnikovNerve.{u}).Quasicategory :=
    inferInstanceAs postnikovNerve.{u}.Quasicategory
  have : InnerFibration
      ((SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom ≫
        stdSimplex.isTerminalObj₀.from postnikovNerve.{u}) :=
    (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _)
      ((innerFibration_iff _).1 (MarkedSSet.isCartesianFibration_toPoint _).innerFibration))
  exact SSet.quasicategory_of_innerFibration
    ((SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom ≫
      stdSimplex.isTerminalObj₀.from postnikovNerve.{u})

/-- `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` is unconditionally an inner fibration. -/
theorem innerFibration_proj {C : SSet.{u}} [C.Quasicategory] :
    InnerFibration (proj C) :=
  (isCartesianFibration_postnikovProj (X := C)).innerFibration

/-- `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` is unconditionally a Cartesian fibration. -/
theorem isCartesianFibration_proj {C : SSet.{u}} [C.Quasicategory] :
    IsCartesianFibration (proj C) :=
  isCartesianFibration_postnikovProj

/-- **Characterization of coCartesian edges over finite targets (`n ∈ ℕ`)**: an edge
`e : Δ[1] ⟶ E` whose target lies over `n ∈ ℕ` is `proj C`-coCartesian if and only if its
`C`-component is a `τ≤n C`-localization morphism. -/
theorem isCocartesianEdge_of_nat_target_iff {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ total C) (n : ℕ)
    (he1 : postnikovIndexVertex ((e ≫ proj C).app (op ⦋0⦌) (iv 1)) =
      (ULift.up n : ULift.{u} ℕ)) :
    IsCocartesianEdge (proj C) e ↔
      IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) C)
        (e ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}) :=
  isCocartesianEdge_postnikovProj_of_nat_target_iff e n he1

/-- **HTT Remark 5.5.6.24 (coCartesian fibration)**: whenever every truncation subcategory
`τ≤n C ⊆ C` (`n : ℕ`) is reflective, `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` is a coCartesian fibration. -/
theorem isCocartesianFibration_proj {C : SSet.{u}} [C.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)) :
    IsCocartesianFibration (proj C) :=
  isCocartesianFibration_postnikovProj hTrunc

/-- **HTT Remark 5.5.6.24 for ∞-topoi**: for every ∞-topos `C`, `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` is
unconditionally a coCartesian fibration. -/
theorem isCocartesianFibration_proj_of_isInfinityTopos {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsInfinityTopos.{u, u + 1} C) :
    IsCocartesianFibration (proj C) :=
  isCocartesianFibration_proj fun n ↦
    hC.isReflectiveSubcategory_truncated (n := (n : ℤ)) (by omega)

/-- `pretowerProj C` is unconditionally a Cartesian fibration. -/
theorem isCartesianFibration_pretowerProj {C : SSet.{u}} [C.Quasicategory] :
    IsCartesianFibration (pretowerProj C) :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (proj C) pretowerInclusion.{u})
    isCartesianFibration_proj

/-- `pretowerProj C` is a coCartesian fibration whenever every `τ≤n C ⊆ C` (`n : ℕ`) is
reflective. -/
theorem isCocartesianFibration_pretowerProj {C : SSet.{u}} [C.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)) :
    IsCocartesianFibration (pretowerProj C) :=
  isCartesianFibration_of_isPullback
    ((IsPullback.of_hasPullback (proj C) pretowerInclusion.{u}).map SSet.opEquivalence.{u}.functor)
    (isCocartesianFibration_proj hTrunc)

/-- Unconditional specialization of `isCocartesianFibration_pretowerProj` to every ∞-topos. -/
theorem isCocartesianFibration_pretowerProj_of_isInfinityTopos {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsInfinityTopos.{u, u + 1} C) :
    IsCocartesianFibration (pretowerProj C) :=
  isCocartesianFibration_pretowerProj fun n ↦
    hC.isReflectiveSubcategory_truncated (n := (n : ℤ)) (by omega)

/-! ### Section 3: Canonical fiber identifications (`p⁻¹(∞) ≅ C`, `p⁻¹(n) ≅ τ≤n C`) -/

private theorem topFiber_range_le {C K : SSet.{u}} (f : K ⟶ C) :
    Subcomplex.range (lift f (SSet.const postnikovTopVertex.{u})) ≤ totalSubcomplex C := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  change match postnikovIndexVertex ((lift f (SSet.const postnikovTopVertex.{u})).app (op ⦋0⦌) v).2 with
    | none => True
    | some n => IsTruncatedObject (n.down : ℤ)
        ((lift f (SSet.const postnikovTopVertex.{u})).app (op ⦋0⦌) v).1
  have hsnd : ((lift f (SSet.const postnikovTopVertex.{u})).app (op ⦋0⦌) v).2 =
      postnikovTopVertex.{u} := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CartesianMonoidalCategory.lift_snd f (SSet.const postnikovTopVertex.{u})) (op ⦋0⦌)) v
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h.trans (by simp [SSet.const_app])
  rw [hsnd, postnikovIndexVertex_top]
  trivial

/-- Canonical embedding `C ↪ E` as the fiber over `∞ = ⊤`. -/
def topFiberInclusion (C : SSet.{u}) : C ⟶ total C :=
  Subcomplex.lift (lift (𝟙 C) (SSet.const postnikovTopVertex.{u})) (topFiber_range_le (𝟙 C))

@[simp]
theorem topFiberInclusion_ι_fst (C : SSet.{u}) :
    topFiberInclusion C ≫ (totalSubcomplex C).ι ≫ fst C Index.{u} = 𝟙 C := by
  rw [topFiberInclusion, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]

@[simp]
theorem topFiberInclusion_proj (C : SSet.{u}) :
    topFiberInclusion C ≫ proj C = SSet.const postnikovTopVertex.{u} := by
  rw [topFiberInclusion, proj, postnikovProj, ← Category.assoc, Subcomplex.lift_ι,
    CartesianMonoidalCategory.lift_snd]

/-- **Canonical fiber over `∞`**: strict isomorphism `p⁻¹(∞) ≅ C`. -/
def topFiberIso (C : SSet.{u}) :
    pullback (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) ≅ C where
  hom := pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) ≫
    (totalSubcomplex C).ι ≫ fst C Index.{u}
  inv := pullback.lift (topFiberInclusion C) (stdSimplex.isTerminalObj₀.from C) (by
    rw [topFiberInclusion_proj, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Category.assoc, topFiberInclusion, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
        symm
        change pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) ≫
          proj C = SSet.const postnikovTopVertex.{u}
        rw [pullback.condition, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [pullback.lift_fst_assoc, topFiberInclusion_ι_fst]

@[simp]
theorem topFiberIso_hom (C : SSet.{u}) :
    (topFiberIso C).hom =
      pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) ≫
        (totalSubcomplex C).ι ≫ fst C Index.{u} := by
  unfold topFiberIso
  rfl

@[simp]
theorem topFiberIso_inv_fst (C : SSet.{u}) :
    (topFiberIso C).inv ≫
        pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) =
      topFiberInclusion C :=
  pullback.lift_fst _ _ _

private theorem natFiber_range_le {C K : SSet.{u}} (n : ℕ)
    (f : K ⟶ (truncatedObjects (n : ℤ) C : SSet.{u})) :
    Subcomplex.range (lift (f ≫ (truncatedObjects (n : ℤ) C).ι)
        (SSet.const (postnikovNatVertex.{u} n))) ≤ totalSubcomplex C := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  change match postnikovIndexVertex
      ((lift (f ≫ (truncatedObjects (n : ℤ) C).ι)
        (SSet.const (postnikovNatVertex.{u} n))).app (op ⦋0⦌) v).2 with
    | none => True
    | some k => IsTruncatedObject (k.down : ℤ)
        ((lift (f ≫ (truncatedObjects (n : ℤ) C).ι)
          (SSet.const (postnikovNatVertex.{u} n))).app (op ⦋0⦌) v).1
  have hfst : ((lift (f ≫ (truncatedObjects (n : ℤ) C).ι)
      (SSet.const (postnikovNatVertex.{u} n))).app (op ⦋0⦌) v).1 =
      (f.app (op ⦋0⦌) v).val := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CartesianMonoidalCategory.lift_fst (f ≫ (truncatedObjects (n : ℤ) C).ι)
        (SSet.const (postnikovNatVertex.{u} n))) (op ⦋0⦌)) v
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have hsnd : ((lift (f ≫ (truncatedObjects (n : ℤ) C).ι)
      (SSet.const (postnikovNatVertex.{u} n))).app (op ⦋0⦌) v).2 =
      postnikovNatVertex.{u} n := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CartesianMonoidalCategory.lift_snd (f ≫ (truncatedObjects (n : ℤ) C).ι)
        (SSet.const (postnikovNatVertex.{u} n))) (op ⦋0⦌)) v
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h.trans (by simp [SSet.const_app])
  rw [hfst, hsnd, postnikovIndexVertex_nat]
  exact (mem_fullSubcategory_obj_zero (truncatedObjectProperty (n : ℤ) C) _).1
    (f.app (op ⦋0⦌) v).property

/-- Canonical embedding `τ≤n C ↪ E` as the fiber over `n ∈ ℕ`. -/
def natFiberInclusion (C : SSet.{u}) (n : ℕ) :
    (truncatedObjects (n : ℤ) C : SSet.{u}) ⟶ total C :=
  Subcomplex.lift
    (lift (truncatedObjects (n : ℤ) C).ι (SSet.const (postnikovNatVertex.{u} n)))
    (by
      have h := natFiber_range_le n (𝟙 (truncatedObjects (n : ℤ) C : SSet.{u}))
      rwa [Category.id_comp] at h)

@[simp]
theorem natFiberInclusion_ι_fst (C : SSet.{u}) (n : ℕ) :
    natFiberInclusion C n ≫ (totalSubcomplex C).ι ≫ fst C Index.{u} =
      (truncatedObjects (n : ℤ) C).ι := by
  rw [natFiberInclusion, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]

@[simp]
theorem natFiberInclusion_proj (C : SSet.{u}) (n : ℕ) :
    natFiberInclusion C n ≫ proj C = SSet.const (postnikovNatVertex.{u} n) := by
  rw [natFiberInclusion, proj, postnikovProj, ← Category.assoc, Subcomplex.lift_ι,
    CartesianMonoidalCategory.lift_snd]

private theorem natFiber_fst_range_le (C : SSet.{u}) (n : ℕ) :
    Subcomplex.range
        (pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫
          (totalSubcomplex C).ι ≫ fst C Index.{u}) ≤
      truncatedObjects (n : ℤ) C := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hmem := ((pullback.fst (proj C)
    (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n))).app (op ⦋0⦌) v).property
  rw [mem_fullSubcategory_obj_zero (postnikovTotalProp C)] at hmem
  have hproj : (pullback.fst (proj C)
      (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫ proj C).app (op ⦋0⦌) v =
      postnikovNatVertex.{u} n := by
    rw [pullback.condition, SSet.comp_const]
    simp [SSet.const_app]
  change (match postnikovIndexVertex
      ((pullback.fst (proj C)
        (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫ proj C).app (op ⦋0⦌) v) with
    | none => True
    | some k => IsTruncatedObject (k.down : ℤ)
        ((pullback.fst (proj C)
          (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫
            (totalSubcomplex C).ι ≫ fst C Index.{u}).app (op ⦋0⦌) v)) at hmem
  rw [hproj, postnikovIndexVertex_nat] at hmem
  exact hmem

/-- **Canonical fiber over `n ∈ ℕ`**: strict isomorphism `p⁻¹(n) ≅ τ≤n C`. -/
def natFiberIso (C : SSet.{u}) (n : ℕ) :
    pullback (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≅
      (truncatedObjects (n : ℤ) C : SSet.{u}) where
  hom := Subcomplex.lift
    (pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫
      (totalSubcomplex C).ι ≫ fst C Index.{u})
    (natFiber_fst_range_le C n)
  inv := pullback.lift (natFiberInclusion C n) (stdSimplex.isTerminalObj₀.from _) (by
    rw [natFiberInclusion_proj, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Category.assoc, natFiberInclusion, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Subcomplex.lift_ι, Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
        symm
        change pullback.fst (proj C)
            (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫ proj C =
          SSet.const (postnikovNatVertex.{u} n)
        rw [pullback.condition, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono (truncatedObjects (n : ℤ) C).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp, pullback.lift_fst_assoc,
      natFiberInclusion_ι_fst]

@[simp]
theorem natFiberIso_hom_ι (C : SSet.{u}) (n : ℕ) :
    (natFiberIso C n).hom ≫ (truncatedObjects (n : ℤ) C).ι =
      pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) ≫
        (totalSubcomplex C).ι ≫ fst C Index.{u} := by
  unfold natFiberIso
  dsimp only
  exact Subcomplex.lift_ι _ _

@[simp]
theorem natFiberIso_inv_fst (C : SSet.{u}) (n : ℕ) :
    (natFiberIso C n).inv ≫
        pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n)) =
      natFiberInclusion C n :=
  pullback.lift_fst _ _ _

/-- **Characterization of coCartesian edges over the top vertex `∞ = ⊤`**: an edge
`e : Δ[1] ⟶ E` whose target lies over `∞` automatically lies over the degenerate edge at `∞`, and
is `proj C`-coCartesian if and only if its `C`-component is an equivalence in `C`. -/
theorem isCocartesianEdge_of_top_target_iff {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ total C)
    (he1 : postnikovIndexVertex ((e ≫ proj C).app (op ⦋0⦌) (iv 1)) = ⊤) :
    IsCocartesianEdge (proj C) e ↔
      IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (e ≫ (totalSubcomplex C).ι ≫ fst C Index.{u})))) := by
  have heBase : e ≫ proj C = SSet.const postnikovTopVertex.{u} := by
    obtain ⟨b, a, hba, heq⟩ := eq_postnikovIndexEdge (e ≫ proj C)
    have hb : b = ⊤ := by
      have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Index.{u} ↦
        postnikovIndexVertex (f.app (op ⦋0⦌) (iv 1))) heq
      rw [he1, postnikovIndexEdge_one, postnikovIndexVertex_of] at h
      exact h.symm
    subst hb
    have ha : a = ⊤ := le_antisymm le_top hba
    subst ha
    exact heq.trans (postnikovIndexEdge_refl ⊤)
  let eC : (Δ[1] : SSet.{u}) ⟶ C := e ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}
  have heFactor : e = eC ≫ topFiberInclusion C := by
    apply (cancel_mono (totalSubcomplex C).ι).1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, topFiberInclusion_ι_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc]
      change e ≫ proj C = eC ≫ topFiberInclusion C ≫ proj C
      rw [heBase, topFiberInclusion_proj, SSet.comp_const]
  have : InnerFibration (proj C) := innerFibration_proj
  have : InnerFibration (opFunctor.map (proj C)) :=
    (innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
        ((innerFibration_iff _).1 inferInstance))
  have : (opFunctor.obj Index.{u}).Quasicategory := quasicategory_op_index
  have : (total C).op.Quasicategory :=
    SSet.quasicategory_of_innerFibration (opFunctor.map (proj C))
  let fOp : (total C).op.Edge _ _ := Edge.mk' (SSet.yonedaEquiv (opEdgeMap e))
  have hMapInv : Nonempty (fOp.map (opFunctor.map (proj C))).InvStruct := by
    refine ⟨(Edge.InvStruct.invStructId (SSet.opObjEquiv.symm postnikovTopVertex.{u})).ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.mk'_edge, Equiv.symm_apply_apply,
      ← opEdgeMap_comp, heBase]
    have hEdgeId : SSet.yonedaEquiv.symm
        (Edge.id (SSet.opObjEquiv.symm postnikovTopVertex.{u})).edge =
        SSet.const (SSet.opObjEquiv.symm postnikovTopVertex.{u}) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rw [hEdgeId]
    apply SSet.yonedaEquiv.injective
    rfl
  have hStep1 : IsCocartesianEdge (proj C) e ↔ Nonempty fOp.InvStruct := by
    have h2415 := LeanFormalizations.Quasicategories.invStruct_iff_isCartesianEdge_and_invStruct_map
      (opFunctor.map (proj C)) fOp
    rw [isCocartesianEdge_iff_shared,
      LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
    have hfOp : SSet.yonedaEquiv.symm fOp.edge = opEdgeMap e := by
      rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    rw [hfOp] at h2415
    exact ⟨fun h ↦ h2415.2 ⟨h, hMapInv⟩, fun h ↦ (h2415.1 h).1⟩
  have hStep2 : Nonempty fOp.InvStruct ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
    have hOpEdge : fOp.edge = SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
      rw [Edge.mk'_edge]
      exact LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap e
    constructor
    · intro h
      have h1 : Nonempty (Edge.mk' (SSet.opObjEquiv.symm (SSet.yonedaEquiv e))).InvStruct := by
        obtain ⟨inv⟩ := h
        exact ⟨inv.ofEq hOpEdge⟩
      obtain ⟨inv⟩ := LeanFormalizations.Quasicategories.nonempty_invStruct_op _ h1
      exact ⟨(inv.map (SSet.opFunctorCompOpFunctorIso.hom.app (total C))).ofEq rfl⟩
    · intro h
      obtain ⟨inv⟩ := LeanFormalizations.Quasicategories.nonempty_invStruct_op _ h
      exact ⟨inv.ofEq hOpEdge.symm⟩
  have hStep3 : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv eC)).InvStruct := by
    constructor
    · rintro ⟨inv⟩
      refine ⟨(inv.map ((totalSubcomplex C).ι ≫ fst C Index.{u})).ofEq ?_⟩
      change ((totalSubcomplex C).ι ≫ fst C Index.{u}).app (op ⦋1⦌) (SSet.yonedaEquiv e) =
        SSet.yonedaEquiv eC
      exact (SSet.yonedaEquiv_comp e ((totalSubcomplex C).ι ≫ fst C Index.{u})).symm
    · rintro ⟨inv⟩
      refine ⟨(inv.map (topFiberInclusion C)).ofEq ?_⟩
      change (topFiberInclusion C).app (op ⦋1⦌) (SSet.yonedaEquiv eC) = SSet.yonedaEquiv e
      rw [← SSet.yonedaEquiv_comp, ← heFactor]
  rw [isIso_homMk_iff_nonempty_invStruct]
  exact hStep1.trans (hStep2.trans hStep3)

/-! ### Section 4: CoCartesian pushforwards classify the truncation tower -/

/-- The canonical full subcategory inclusion `τ≤n C ↪ τ≤m C` for `n ≤ m`. -/
def truncatedInclusion {n m : ℕ} (hnm : n ≤ m) (C : SSet.{u}) [C.Quasicategory] :
    (truncatedObjects (n : ℤ) C : SSet.{u}) ⟶ (truncatedObjects (m : ℤ) C : SSet.{u}) :=
  Subcomplex.homOfLE (fun _ _ hx v ↦ IsTruncatedObject.mono (Int.ofNat_le.2 hnm) (hx v))

@[simp]
theorem truncatedInclusion_ι {n m : ℕ} (hnm : n ≤ m) (C : SSet.{u}) [C.Quasicategory] :
    truncatedInclusion hnm C ≫ (truncatedObjects (m : ℤ) C).ι =
      (truncatedObjects (n : ℤ) C).ι := by
  unfold truncatedInclusion
  exact Subcomplex.homOfLE_ι _

/-- Helper: pullback pasting isomorphism between the fiber at `i : Fin 2` of the base change
`pullback (proj C) e ⟶ Δ[1]` and the fiber of `proj C` over `e(i)`. -/
private def edgePullbackFiberIso {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Index.{u}) (i : Fin 2)
    {v : Index.{u} _⦋0⦌}
    (hv : (SSet.const (X := (Δ[0] : SSet.{u})) (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      SSet.const (X := (Δ[0] : SSet.{u})) v) :
    correspondenceFiber (pullback.snd (proj C) e) i ≅
      pullback (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) v) where
  hom := pullback.lift
    (pullback.fst _ _ ≫ pullback.fst (proj C) e)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc]
      exact congrArg (pullback.snd _ _ ≫ ·) hv)
  inv := pullback.lift
    (pullback.lift
      (pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) v))
      (pullback.snd (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
        SSet.const (X := (Δ[0] : SSet.{u})) (iv i))
      (by
        rw [pullback.condition, Category.assoc, hv]))
    (pullback.snd (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) v))
    (pullback.lift_snd _ _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

private theorem edgePullbackFiberIso_inv_fst_fst {C : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ Index.{u}) (i : Fin 2) {v : Index.{u} _⦋0⦌}
    (hv : (SSet.const (X := (Δ[0] : SSet.{u})) (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      SSet.const (X := (Δ[0] : SSet.{u})) v) :
    (edgePullbackFiberIso (C := C) e i hv).inv ≫
        pullback.fst (pullback.snd (proj C) e) (SSet.const (X := (Δ[0] : SSet.{u})) (iv i)) ≫
          pullback.fst (proj C) e =
      pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) v) := by
  unfold edgePullbackFiberIso
  dsimp only
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

private theorem edgePullbackFiberIso_inv_fst_snd {C : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ Index.{u}) (i : Fin 2) {v : Index.{u} _⦋0⦌}
    (hv : (SSet.const (X := (Δ[0] : SSet.{u})) (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      SSet.const (X := (Δ[0] : SSet.{u})) v) :
    (edgePullbackFiberIso (C := C) e i hv).inv ≫
        pullback.fst (pullback.snd (proj C) e) (SSet.const (X := (Δ[0] : SSet.{u})) (iv i)) ≫
          pullback.snd (proj C) e =
      pullback.snd (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) v) ≫
        SSet.const (X := (Δ[0] : SSet.{u})) (iv i) := by
  unfold edgePullbackFiberIso
  dsimp only
  rw [pullback.lift_fst_assoc, pullback.lift_snd]

private theorem edgePullback_const_zero {b a : ExtendedNat.{u}} (hba : b ≤ a) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        postnikovIndexEdge hba =
      SSet.const (X := (Δ[0] : SSet.{u})) (postnikovIndexVertexOf a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  exact postnikovIndexEdge_zero hba

private theorem edgePullback_const_one {b a : ExtendedNat.{u}} (hba : b ≤ a) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        postnikovIndexEdge hba =
      SSet.const (X := (Δ[0] : SSet.{u})) (postnikovIndexVertexOf b) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  exact postnikovIndexEdge_one hba

private theorem edgePullback_const_top_zero (n : ℕ) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        postnikovTopToNatEdge.{u} n =
      SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u} :=
  edgePullback_const_zero le_top

private theorem edgePullback_const_top_one (n : ℕ) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        postnikovTopToNatEdge.{u} n =
      SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n) :=
  edgePullback_const_one le_top

private theorem edgePullback_const_nat_zero {n m : ℕ} (hnm : n ≤ m) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        postnikovNatToNatEdge.{u} hnm =
      SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} m) :=
  edgePullback_const_zero (WithTop.coe_le_coe.2 (ULift.up_le.2 hnm))

private theorem edgePullback_const_nat_one {n m : ℕ} (hnm : n ≤ m) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        postnikovNatToNatEdge.{u} hnm =
      SSet.const (X := (Δ[0] : SSet.{u})) (postnikovNatVertex.{u} n) :=
  edgePullback_const_one (WithTop.coe_le_coe.2 (ULift.up_le.2 hnm))

private def topToNatSourceIso (C : SSet.{u}) (n : ℕ) :
    C ≅ correspondenceFiber (pullback.snd (proj C) (postnikovTopToNatEdge.{u} n)) 0 :=
  (topFiberIso C).symm ≪≫
    (edgePullbackFiberIso (C := C) (postnikovTopToNatEdge.{u} n) 0
      (edgePullback_const_top_zero n)).symm

private def topToNatTargetIso (C : SSet.{u}) (n : ℕ) :
    (truncatedObjects (n : ℤ) C : SSet.{u}) ≅
      correspondenceFiber (pullback.snd (proj C) (postnikovTopToNatEdge.{u} n)) 1 :=
  (natFiberIso C n).symm ≪≫
    (edgePullbackFiberIso (C := C) (postnikovTopToNatEdge.{u} n) 1
      (edgePullback_const_top_one n)).symm

private theorem topToNatSourceIso_hom_fst_fst (C : SSet.{u}) (n : ℕ) :
    (topToNatSourceIso C n).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovTopToNatEdge.{u} n))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0)) ≫
          pullback.fst (proj C) (postnikovTopToNatEdge.{u} n) =
      topFiberInclusion C := by
  unfold topToNatSourceIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_fst, topFiberIso_inv_fst]

private theorem topToNatSourceIso_hom_fst_snd (C : SSet.{u}) (n : ℕ) :
    (topToNatSourceIso C n).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovTopToNatEdge.{u} n))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0)) ≫
          pullback.snd (proj C) (postnikovTopToNatEdge.{u} n) =
      SSet.const (iv 0) := by
  unfold topToNatSourceIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_snd, ← Category.assoc, SSet.comp_const]

private theorem topToNatTargetIso_hom_fst_fst (C : SSet.{u}) (n : ℕ) :
    (topToNatTargetIso C n).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovTopToNatEdge.{u} n))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1)) ≫
          pullback.fst (proj C) (postnikovTopToNatEdge.{u} n) =
      natFiberInclusion C n := by
  unfold topToNatTargetIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_fst, natFiberIso_inv_fst]

private theorem topToNatTargetIso_hom_fst_snd (C : SSet.{u}) (n : ℕ) :
    (topToNatTargetIso C n).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovTopToNatEdge.{u} n))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1)) ≫
          pullback.snd (proj C) (postnikovTopToNatEdge.{u} n) =
      SSet.const (iv 1) := by
  unfold topToNatTargetIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_snd, ← Category.assoc, SSet.comp_const]

/-- The interval correspondence obtained by pulling back `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` along the
edge `∞ → n`, with canonical endpoint isomorphisms `C ≅ p⁻¹(∞)` and `τ≤n C ≅ p⁻¹(n)`. -/
def topToNatCorrespondence (C : SSet.{u}) (n : ℕ) :
    IntervalCorrespondence C (truncatedObjects (n : ℤ) C : SSet.{u}) where
  total := pullback (proj C) (postnikovTopToNatEdge.{u} n)
  projection := pullback.snd (proj C) (postnikovTopToNatEdge.{u} n)
  source := (topToNatSourceIso C n).hom
  target := (topToNatTargetIso C n).hom
  sourceEquivalence :=
    let : IsIso (topToNatSourceIso C n).hom := Iso.isIso_hom _
    categoricalEquivalences.of_isIso _
  targetEquivalence :=
    let : IsIso (topToNatTargetIso C n).hom := Iso.isIso_hom _
    categoricalEquivalences.of_isIso _

instance isIso_topToNatCorrespondence_source (C : SSet.{u}) (n : ℕ) :
    IsIso (topToNatCorrespondence C n).source := by
  unfold topToNatCorrespondence
  exact Iso.isIso_hom (topToNatSourceIso C n)

instance isIso_topToNatCorrespondence_target (C : SSet.{u}) (n : ℕ) :
    IsIso (topToNatCorrespondence C n).target := by
  unfold topToNatCorrespondence
  exact Iso.isIso_hom (topToNatTargetIso C n)

/-- The pullback of `proj C` along `∞ → n` is unconditionally a Cartesian fibration. -/
theorem isCartesianFibration_topToNatCorrespondence {C : SSet.{u}} [C.Quasicategory] (n : ℕ) :
    IsCartesianFibration (topToNatCorrespondence C n).projection :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (proj C) (postnikovTopToNatEdge.{u} n))
    isCartesianFibration_proj

private theorem topToNat_cylinder_range_le (C : SSet.{u}) (n : ℕ) :
    Subcomplex.range
        (lift (fst (truncatedObjects (n : ℤ) C : SSet.{u}) (Δ[1] : SSet.{u}) ≫
            (truncatedObjects (n : ℤ) C).ι)
          (snd (truncatedObjects (n : ℤ) C : SSet.{u}) (Δ[1] : SSet.{u}) ≫
            postnikovTopToNatEdge.{u} n)) ≤
      totalSubcomplex C := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨x, t⟩
  change match postnikovIndexVertex
      ((postnikovTopToNatEdge.{u} n).app (op ⦋0⦌) t) with
    | none => True
    | some k => IsTruncatedObject (k.down : ℤ) x.val
  have ht : t = iv (stdSimplex.obj₀Equiv t) := (Equiv.symm_apply_apply _ _).symm
  rw [ht, postnikovTopToNatEdge, postnikovIndexEdge_app_zero]
  split_ifs
  · trivial
  · exact (mem_fullSubcategory_obj_zero (truncatedObjectProperty (n : ℤ) C) _).1 x.property

/-- The Cartesian pullback functor of `proj C` along `∞ → n` is the full subcategory inclusion
`τ≤n C ↪ C`. -/
theorem isAssociatedRight_topToNatCorrespondence {C : SSet.{u}} [C.Quasicategory] (n : ℕ) :
    (topToNatCorrespondence C n).IsAssociatedRight (truncatedObjects (n : ℤ) C).ι := by
  let D := (truncatedObjects (n : ℤ) C : SSet.{u})
  let cylE : D ⊗ (Δ[1] : SSet.{u}) ⟶ total C :=
    Subcomplex.lift
      (lift (fst D (Δ[1] : SSet.{u}) ≫ (truncatedObjects (n : ℤ) C).ι)
        (snd D (Δ[1] : SSet.{u}) ≫ postnikovTopToNatEdge.{u} n))
      (topToNat_cylinder_range_le C n)
  let cyl : D ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (proj C) (postnikovTopToNatEdge.{u} n) :=
    pullback.lift cylE (snd D (Δ[1] : SSet.{u})) (by
      rw [proj, postnikovProj, ← Category.assoc, Subcomplex.lift_ι,
        CartesianMonoidalCategory.lift_snd])
  unfold topToNatCorrespondence
  refine ⟨⟨cyl, pullback.lift_snd _ _ _, ?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change IntervalCorrespondence.intervalFace D 0 ≫ cylE =
        (truncatedObjects (n : ℤ) C).ι ≫
          ((topToNatSourceIso C n).hom ≫ pullback.fst _ _) ≫
            pullback.fst (proj C) (postnikovTopToNatEdge.{u} n)
      rw [Category.assoc ((topToNatSourceIso C n).hom), topToNatSourceIso_hom_fst_fst]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, topFiberInclusion, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_fst_assoc,
          Category.id_comp, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc,
          Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
        have hconst : (SSet.const (iv 0) : D ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from D ≫ SSet.const (iv 0) :=
          (SSet.comp_const _ _).symm
        rw [hconst, Category.assoc, edgePullback_const_top_zero n, SSet.comp_const]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace,
        CartesianMonoidalCategory.lift_snd]
      change _ = (truncatedObjects (n : ℤ) C).ι ≫
        ((topToNatSourceIso C n).hom ≫ pullback.fst _ _) ≫
          pullback.snd (proj C) (postnikovTopToNatEdge.{u} n)
      rw [Category.assoc ((topToNatSourceIso C n).hom), topToNatSourceIso_hom_fst_snd,
        SSet.comp_const]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change IntervalCorrespondence.intervalFace D 1 ≫ cylE =
        ((topToNatTargetIso C n).hom ≫ pullback.fst _ _) ≫
          pullback.fst (proj C) (postnikovTopToNatEdge.{u} n)
      rw [Category.assoc ((topToNatTargetIso C n).hom), topToNatTargetIso_hom_fst_fst]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, natFiberInclusion, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_fst_assoc,
          Category.id_comp, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc,
          CartesianMonoidalCategory.lift_snd]
        have hconst : (SSet.const (iv 1) : D ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from D ≫ SSet.const (iv 1) :=
          (SSet.comp_const _ _).symm
        rw [hconst, Category.assoc, edgePullback_const_top_one n, SSet.comp_const]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace,
        CartesianMonoidalCategory.lift_snd]
      change _ = ((topToNatTargetIso C n).hom ≫ pullback.fst _ _) ≫
        pullback.snd (proj C) (postnikovTopToNatEdge.{u} n)
      rw [Category.assoc ((topToNatTargetIso C n).hom), topToNatTargetIso_hom_fst_snd]
  · intro y
    refine isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback (proj C) (postnikovTopToNatEdge.{u} n)) _ ?_
    rw [Category.assoc, pullback.lift_fst]
    refine isCartesianEdge_postnikovProj_of_const_fst _ y.val ?_
    rw [Category.assoc, ← Category.assoc cylE, Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_fst, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    rfl

/-- Helper: a functor `f` is left-associated to a Cartesian correspondence `M` with right-associated
functor `g` (and `IsIso M.source`) if and only if `f` is left adjoint to `g`. -/
private theorem isAssociatedLeft_iff_isQuasicategoryLeftAdjoint
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : IntervalCorrespondence C D) [IsIso M.source]
    (hCart : IsCartesianFibration M.projection) {g : D ⟶ C} (hRight : M.IsAssociatedRight g)
    (f : C ⟶ D) :
    M.IsAssociatedLeft f ↔ IsQuasicategoryLeftAdjoint f g := by
  constructor
  · intro hLeft
    let : InnerFibration M.projection := hCart.innerFibration
    have hCocart : IsCocartesianFibration M.projection :=
      M.isCocartesianFibration_of_associatedLeft hLeft
    exact ⟨{ toIntervalCorrespondence := M
             sourceQuasicategory := inferInstance
             targetQuasicategory := inferInstance
             cartesian := hCart
             cocartesian := hCocart }, hLeft, hRight⟩
  · rintro ⟨A, hAf, hAg⟩
    obtain ⟨W, rA, rM, hW, _, hEqA, hEqM, hOverA, hOverM, hA0, hM0, hA1, hM1⟩ :=
      CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence
        A.toIntervalCorrespondence M g A.cartesian hCart hAg hRight
    exact (isAssociatedLeft_iff_of_equivalence W M rM f hOverM hM0 hM1 hEqM hW hCart).1
      ((isAssociatedLeft_iff_of_equivalence W A.toIntervalCorrespondence rA f
        hOverA hA0 hA1 hEqA hW A.cartesian).2 hAf)

/-- **HTT Remark 5.5.6.24 (coCartesian pushforward along `∞ → n`)**: a functor
`L : C ⟶ τ≤n C` is the coCartesian pushforward of `proj C` along `∞ → n` if and only if `L` is
left adjoint to the inclusion `τ≤n C ↪ C` (i.e., `L` is the `n`-truncation functor `τ≤n`). -/
theorem isAssociatedLeft_topToNatCorrespondence_iff {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (L : C ⟶ (truncatedObjects (n : ℤ) C : SSet.{u})) :
    (topToNatCorrespondence C n).IsAssociatedLeft L ↔
      IsQuasicategoryLeftAdjoint L (truncatedObjects (n : ℤ) C).ι := by
  let : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact isAssociatedLeft_iff_isQuasicategoryLeftAdjoint
    (topToNatCorrespondence C n)
    (isCartesianFibration_topToNatCorrespondence n)
    (isAssociatedRight_topToNatCorrespondence n) L

/-- The pullback of `proj C` along `∞ → n` is a coCartesian fibration as soon as `τ≤n C ⊆ C` is
reflective. -/
theorem isCocartesianFibration_topToNatCorrespondence {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (hTrunc : IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)) :
    IsCocartesianFibration (topToNatCorrespondence C n).projection := by
  obtain ⟨L, hL⟩ := hTrunc
  let : InnerFibration (topToNatCorrespondence C n).projection :=
    (isCartesianFibration_topToNatCorrespondence n).innerFibration
  exact (topToNatCorrespondence C n).isCocartesianFibration_of_associatedLeft
    ((isAssociatedLeft_topToNatCorrespondence_iff n L).2 hL)

private def natToNatSourceIso (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    (truncatedObjects (m : ℤ) C : SSet.{u}) ≅
      correspondenceFiber (pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm)) 0 :=
  (natFiberIso C m).symm ≪≫
    (edgePullbackFiberIso (C := C) (postnikovNatToNatEdge.{u} hnm) 0
      (edgePullback_const_nat_zero hnm)).symm

private def natToNatTargetIso (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    (truncatedObjects (n : ℤ) C : SSet.{u}) ≅
      correspondenceFiber (pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm)) 1 :=
  (natFiberIso C n).symm ≪≫
    (edgePullbackFiberIso (C := C) (postnikovNatToNatEdge.{u} hnm) 1
      (edgePullback_const_nat_one hnm)).symm

private theorem natToNatSourceIso_hom_fst_fst (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    (natToNatSourceIso C hnm).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0)) ≫
          pullback.fst (proj C) (postnikovNatToNatEdge.{u} hnm) =
      natFiberInclusion C m := by
  unfold natToNatSourceIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_fst, natFiberIso_inv_fst]

private theorem natToNatSourceIso_hom_fst_snd (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    (natToNatSourceIso C hnm).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 0)) ≫
          pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm) =
      SSet.const (iv 0) := by
  unfold natToNatSourceIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_snd, ← Category.assoc, SSet.comp_const]

private theorem natToNatTargetIso_hom_fst_fst (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    (natToNatTargetIso C hnm).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1)) ≫
          pullback.fst (proj C) (postnikovNatToNatEdge.{u} hnm) =
      natFiberInclusion C n := by
  unfold natToNatTargetIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_fst, natFiberIso_inv_fst]

private theorem natToNatTargetIso_hom_fst_snd (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    (natToNatTargetIso C hnm).hom ≫
        pullback.fst (pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm))
          (SSet.const (X := (Δ[0] : SSet.{u})) (iv 1)) ≫
          pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm) =
      SSet.const (iv 1) := by
  unfold natToNatTargetIso
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    edgePullbackFiberIso_inv_fst_snd, ← Category.assoc, SSet.comp_const]

/-- The interval correspondence obtained by pulling back `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` along the
edge `m → n` (`n ≤ m`), with canonical endpoint isomorphisms `τ≤m C ≅ p⁻¹(m)` and
`τ≤n C ≅ p⁻¹(n)`. -/
def natToNatCorrespondence (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    IntervalCorrespondence (truncatedObjects (m : ℤ) C : SSet.{u})
      (truncatedObjects (n : ℤ) C : SSet.{u}) where
  total := pullback (proj C) (postnikovNatToNatEdge.{u} hnm)
  projection := pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm)
  source := (natToNatSourceIso C hnm).hom
  target := (natToNatTargetIso C hnm).hom
  sourceEquivalence :=
    let : IsIso (natToNatSourceIso C hnm).hom := Iso.isIso_hom _
    categoricalEquivalences.of_isIso _
  targetEquivalence :=
    let : IsIso (natToNatTargetIso C hnm).hom := Iso.isIso_hom _
    categoricalEquivalences.of_isIso _

instance isIso_natToNatCorrespondence_source (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    IsIso (natToNatCorrespondence C hnm).source := by
  unfold natToNatCorrespondence
  exact Iso.isIso_hom (natToNatSourceIso C hnm)

instance isIso_natToNatCorrespondence_target (C : SSet.{u}) {n m : ℕ} (hnm : n ≤ m) :
    IsIso (natToNatCorrespondence C hnm).target := by
  unfold natToNatCorrespondence
  exact Iso.isIso_hom (natToNatTargetIso C hnm)

/-- The pullback of `proj C` along `m → n` (`n ≤ m`) is unconditionally a Cartesian fibration. -/
theorem isCartesianFibration_natToNatCorrespondence {C : SSet.{u}} [C.Quasicategory]
    {n m : ℕ} (hnm : n ≤ m) :
    IsCartesianFibration (natToNatCorrespondence C hnm).projection :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (proj C) (postnikovNatToNatEdge.{u} hnm))
    isCartesianFibration_proj

private theorem natToNat_cylinder_range_le (C : SSet.{u}) [C.Quasicategory] {n m : ℕ} (hnm : n ≤ m) :
    Subcomplex.range
        (lift (fst (truncatedObjects (n : ℤ) C : SSet.{u}) (Δ[1] : SSet.{u}) ≫
            (truncatedObjects (n : ℤ) C).ι)
          (snd (truncatedObjects (n : ℤ) C : SSet.{u}) (Δ[1] : SSet.{u}) ≫
            postnikovNatToNatEdge.{u} hnm)) ≤
      totalSubcomplex C := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨x, t⟩
  change match postnikovIndexVertex
      ((postnikovNatToNatEdge.{u} hnm).app (op ⦋0⦌) t) with
    | none => True
    | some k => IsTruncatedObject (k.down : ℤ) x.val
  have ht : t = iv (stdSimplex.obj₀Equiv t) := (Equiv.symm_apply_apply _ _).symm
  rw [ht, postnikovNatToNatEdge, postnikovIndexEdge_app_zero]
  have hx : IsTruncatedObject (n : ℤ) x.val :=
    (mem_fullSubcategory_obj_zero (truncatedObjectProperty (n : ℤ) C) _).1 x.property
  split_ifs
  · exact IsTruncatedObject.mono (Int.ofNat_le.2 hnm) hx
  · exact hx

/-- The Cartesian pullback functor of `proj C` along `m → n` (`n ≤ m`) is the full subcategory
inclusion `τ≤n C ↪ τ≤m C`. -/
theorem isAssociatedRight_natToNatCorrespondence {C : SSet.{u}} [C.Quasicategory]
    {n m : ℕ} (hnm : n ≤ m) :
    (natToNatCorrespondence C hnm).IsAssociatedRight (truncatedInclusion hnm C) := by
  let D := (truncatedObjects (n : ℤ) C : SSet.{u})
  let cylE : D ⊗ (Δ[1] : SSet.{u}) ⟶ total C :=
    Subcomplex.lift
      (lift (fst D (Δ[1] : SSet.{u}) ≫ (truncatedObjects (n : ℤ) C).ι)
        (snd D (Δ[1] : SSet.{u}) ≫ postnikovNatToNatEdge.{u} hnm))
      (natToNat_cylinder_range_le C hnm)
  let cyl : D ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (proj C) (postnikovNatToNatEdge.{u} hnm) :=
    pullback.lift cylE (snd D (Δ[1] : SSet.{u})) (by
      rw [proj, postnikovProj, ← Category.assoc, Subcomplex.lift_ι,
        CartesianMonoidalCategory.lift_snd])
  unfold natToNatCorrespondence
  refine ⟨⟨cyl, pullback.lift_snd _ _ _, ?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change IntervalCorrespondence.intervalFace D 0 ≫ cylE =
        truncatedInclusion hnm C ≫
          ((natToNatSourceIso C hnm).hom ≫ pullback.fst _ _) ≫
            pullback.fst (proj C) (postnikovNatToNatEdge.{u} hnm)
      rw [Category.assoc ((natToNatSourceIso C hnm).hom), natToNatSourceIso_hom_fst_fst]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, natFiberInclusion, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_fst_assoc,
          Category.id_comp, Category.assoc, CartesianMonoidalCategory.lift_fst,
          truncatedInclusion_ι]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc,
          Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
        have hconst : (SSet.const (iv 0) : D ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from D ≫ SSet.const (iv 0) :=
          (SSet.comp_const _ _).symm
        rw [hconst, Category.assoc, edgePullback_const_nat_zero hnm, SSet.comp_const]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace,
        CartesianMonoidalCategory.lift_snd]
      change _ = truncatedInclusion hnm C ≫
        ((natToNatSourceIso C hnm).hom ≫ pullback.fst _ _) ≫
          pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm)
      rw [Category.assoc ((natToNatSourceIso C hnm).hom), natToNatSourceIso_hom_fst_snd,
        SSet.comp_const]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change IntervalCorrespondence.intervalFace D 1 ≫ cylE =
        ((natToNatTargetIso C hnm).hom ≫ pullback.fst _ _) ≫
          pullback.fst (proj C) (postnikovNatToNatEdge.{u} hnm)
      rw [Category.assoc ((natToNatTargetIso C hnm).hom), natToNatTargetIso_hom_fst_fst]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, natFiberInclusion, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_fst_assoc,
          Category.id_comp, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc,
          CartesianMonoidalCategory.lift_snd]
        have hconst : (SSet.const (iv 1) : D ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from D ≫ SSet.const (iv 1) :=
          (SSet.comp_const _ _).symm
        rw [hconst, Category.assoc, edgePullback_const_nat_one hnm, SSet.comp_const]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace,
        CartesianMonoidalCategory.lift_snd]
      change _ = ((natToNatTargetIso C hnm).hom ≫ pullback.fst _ _) ≫
        pullback.snd (proj C) (postnikovNatToNatEdge.{u} hnm)
      rw [Category.assoc ((natToNatTargetIso C hnm).hom), natToNatTargetIso_hom_fst_snd]
  · intro y
    refine isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback (proj C) (postnikovNatToNatEdge.{u} hnm)) _ ?_
    rw [Category.assoc, pullback.lift_fst]
    refine isCartesianEdge_postnikovProj_of_const_fst _ y.val ?_
    rw [Category.assoc, ← Category.assoc cylE, Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_fst, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    rfl

/-- **HTT Remark 5.5.6.24 (coCartesian pushforward along `m → n`)**: for `n ≤ m`, a functor
`L : τ≤m C ⟶ τ≤n C` is the coCartesian pushforward of `proj C` along `m → n` if and only if `L` is
left adjoint to the inclusion `τ≤n C ↪ τ≤m C`. -/
theorem isAssociatedLeft_natToNatCorrespondence_iff {C : SSet.{u}} [C.Quasicategory]
    {n m : ℕ} (hnm : n ≤ m)
    (L : (truncatedObjects (m : ℤ) C : SSet.{u}) ⟶ (truncatedObjects (n : ℤ) C : SSet.{u})) :
    (natToNatCorrespondence C hnm).IsAssociatedLeft L ↔
      IsQuasicategoryLeftAdjoint L (truncatedInclusion hnm C) := by
  let : (truncatedObjects (m : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact isAssociatedLeft_iff_isQuasicategoryLeftAdjoint
    (natToNatCorrespondence C hnm)
    (isCartesianFibration_natToNatCorrespondence hnm)
    (isAssociatedRight_natToNatCorrespondence hnm) L

/-- Restricting an `n`-truncation reflector `τ≤n : C ⟶ τ≤n C` to `τ≤m C` (`n ≤ m`) yields a left
adjoint to `τ≤n C ↪ τ≤m C`, hence the coCartesian pushforward along `m → n`. -/
theorem isAssociatedLeft_natToNatCorrespondence_of_truncation {C : SSet.{u}} [C.Quasicategory]
    {n m : ℕ} (hnm : n ≤ m) {L : C ⟶ (truncatedObjects (n : ℤ) C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects (n : ℤ) C).ι) :
    (natToNatCorrespondence C hnm).IsAssociatedLeft ((truncatedObjects (m : ℤ) C).ι ≫ L) := by
  let : (truncatedObjects (m : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects (n : ℤ) C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  rw [isAssociatedLeft_natToNatCorrespondence_iff]
  let W : ObjectProperty (truncatedObjects (n : ℤ) C : SSet.{u}).HomotopyCategory := ⊤
  let eW : (fullSubcategory (truncatedObjects (n : ℤ) C : SSet.{u}) W : SSet.{u}) ≅
      (truncatedObjects (n : ℤ) C : SSet.{u}) :=
    { hom := (fullSubcategory _ W).ι
      inv := Subcomplex.lift (𝟙 _) (range_le_fullSubcategory_of_vertices _ _ fun _ ↦ trivial)
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory _ W).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
      inv_hom_id := Subcomplex.lift_ι _ _ }
  have hAdj' : IsQuasicategoryLeftAdjoint
      (((truncatedObjects (m : ℤ) C).ι ≫ L) ≫ eW.inv)
      (eW.hom ≫ truncatedInclusion hnm C) :=
    hL.restrict_fullSubcategories
      (V := truncatedObjectProperty (m : ℤ) C) (W := W)
      (by rw [Category.assoc, eW.inv_hom_id, Category.comp_id])
      (by rw [Category.assoc, truncatedInclusion_ι])
  obtain ⟨A, hAL, hAR⟩ := hAdj'
  let : IsIso eW.inv := Iso.isIso_inv eW
  let M : IntervalCorrespondence (truncatedObjects (m : ℤ) C : SSet.{u})
      (truncatedObjects (n : ℤ) C : SSet.{u}) :=
    { total := A.total
      projection := A.projection
      source := A.source
      target := eW.inv ≫ A.target
      sourceEquivalence := A.sourceEquivalence
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso eW.inv) A.targetEquivalence }
  refine ⟨{ toIntervalCorrespondence := M
            sourceQuasicategory := inferInstance
            targetQuasicategory := inferInstance
            cartesian := A.cartesian
            cocartesian := A.cocartesian }, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hAL
    refine ⟨⟨F.hom, F.over, F.atSource, ?_⟩, hF⟩
    rw [F.atTarget]
    change (((truncatedObjects (m : ℤ) C).ι ≫ L) ≫ eW.inv) ≫ A.target ≫ pullback.fst _ _ =
      ((truncatedObjects (m : ℤ) C).ι ≫ L) ≫ (eW.inv ≫ A.target) ≫ pullback.fst _ _
    simp only [Category.assoc]
  · obtain ⟨G, hG⟩ := hAR
    have hface (i : Fin 2) :
        IntervalCorrespondence.intervalFace (truncatedObjects (n : ℤ) C : SSet.{u}) i ≫
            (eW.inv ▷ (Δ[1] : SSet.{u})) =
          eW.inv ≫ IntervalCorrespondence.intervalFace _ i := by
      simp only [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_whiskerRight,
        CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
    refine ⟨⟨(eW.inv ▷ (Δ[1] : SSet.{u})) ≫ G.hom, ?_, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, G.over, CartesianMonoidalCategory.whiskerRight_snd]
    · rw [← Category.assoc, hface, Category.assoc, G.atSource, ← Category.assoc, ← Category.assoc,
        eW.inv_hom_id_assoc]
      exact Category.assoc _ _ _
    · rw [← Category.assoc, hface, Category.assoc, G.atTarget]
      change eW.inv ≫ A.target ≫ pullback.fst _ _ = (eW.inv ≫ A.target) ≫ pullback.fst _ _
      rw [Category.assoc]
    · intro y
      have hy : IntervalCorrespondence.intervalEdge y ≫ (eW.inv ▷ (Δ[1] : SSet.{u})) =
          IntervalCorrespondence.intervalEdge (eW.inv.app (op ⦋0⦌) y) := by
        simp only [IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
      rw [← Category.assoc, hy]
      exact hG (eW.inv.app (op ⦋0⦌) y)

/-- The pullback of `proj C` along `m → n` (`n ≤ m`) is a coCartesian fibration as soon as
`τ≤n C ⊆ C` is reflective. -/
theorem isCocartesianFibration_natToNatCorrespondence {C : SSet.{u}} [C.Quasicategory]
    {n m : ℕ} (hnm : n ≤ m)
    (hTrunc : IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)) :
    IsCocartesianFibration (natToNatCorrespondence C hnm).projection := by
  obtain ⟨L, hL⟩ := hTrunc
  let : InnerFibration (natToNatCorrespondence C hnm).projection :=
    (isCartesianFibration_natToNatCorrespondence hnm).innerFibration
  exact (natToNatCorrespondence C hnm).isCocartesianFibration_of_associatedLeft
    (isAssociatedLeft_natToNatCorrespondence_of_truncation hnm hL)

/-! ### Section 5: CoCartesian sections identify Postnikov towers and Postnikov pretowers -/

/-- A section `s : N(ℤ_{≥ 0}^∞)^op ⟶ E` of `proj C` is a coCartesian section if and only if its
underlying tower `s ≫ ι ≫ fst : N(ℤ_{≥ 0}^∞)^op ⟶ C` is a Postnikov tower. -/
theorem isCocartesianSection_proj_iff_isPostnikovTower {C : SSet.{u}} [C.Quasicategory]
    (s : Index.{u} ⟶ total C) (hs : s ≫ proj C = 𝟙 Index.{u}) :
    (∀ e : (Δ[1] : SSet.{u}) ⟶ Index.{u}, IsCocartesianEdge (proj C) (e ≫ s)) ↔
      IsPostnikovTower (s ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}) := by
  let F : Index.{u} ⟶ C := s ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}
  constructor
  · intro hSec n
    have hCocart := hSec (postnikovTopToNatEdge.{u} n)
    have hTarget : postnikovIndexVertex
        (((postnikovTopToNatEdge.{u} n ≫ s) ≫ proj C).app (op ⦋0⦌) (iv 1)) =
        (ULift.up n : ULift.{u} ℕ) := by
      rw [Category.assoc, hs, Category.comp_id]
      exact postnikovIndexEdge_app_zero le_top 1
    have hLoc := (isCocartesianEdge_of_nat_target_iff (postnikovTopToNatEdge.{u} n ≫ s) n hTarget).1
      hCocart
    simpa only [Category.assoc, F] using hLoc
  · intro hPost e
    obtain ⟨b, a, hba, rfl⟩ := eq_postnikovIndexEdge e
    cases b with
    | none =>
      have ha : a = ⊤ := le_antisymm le_top hba
      subst ha
      have hRefl : postnikovIndexEdge hba = SSet.const postnikovTopVertex.{u} :=
        postnikovIndexEdge_refl ⊤
      rw [hRefl, SSet.const_comp]
      exact isCocartesianEdge_postnikovProj_const _
    | some n =>
      have hTarget : postnikovIndexVertex
          (((postnikovIndexEdge hba ≫ s) ≫ proj C).app (op ⦋0⦌) (iv 1)) =
          (ULift.up n.down : ULift.{u} ℕ) := by
        rw [Category.assoc, hs, Category.comp_id]
        exact postnikovIndexEdge_app_zero hba 1
      refine (isCocartesianEdge_of_nat_target_iff (postnikovIndexEdge hba ≫ s) n.down hTarget).2 ?_
      rw [Category.assoc]
      cases a with
      | none => exact hPost n.down
      | some m =>
        have hnm : n.down ≤ m.down := ULift.up_le.1 (WithTop.coe_le_coe.1 hba)
        exact hPost.isLocalizationMorphism_natToNat hnm

private def postnikovTowersToCocartesianSections {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (g : K ⟶ (postnikovTowers C : SSet.{u})) :
    K ⟶ (cocartesianSections (proj C) : SSet.{u}) := by
  let f : Index.{u} ⊗ K ⟶ C := uncurry (g ≫ (postnikovTowers C).ι)
  have hFiber (v : K _⦋0⦌) :
      IsPostnikovTower (lift (𝟙 Index.{u}) (SSet.const v) ≫ f) := by
    have hmem := (g.app (op ⦋0⦌) v).property
    rw [mem_fullSubcategory_obj_zero (postnikovTowerProperty C)] at hmem
    change IsPostnikovTower (towerVertexDiagram ((g ≫ (postnikovTowers C).ι).app (op ⦋0⦌) v)) at hmem
    have hdiag : lift (𝟙 Index.{u}) (SSet.const v) ≫ f =
        towerVertexDiagram ((g ≫ (postnikovTowers C).ι).app (op ⦋0⦌) v) := by
      unfold towerVertexDiagram f
      have hv : SSet.yonedaEquiv.symm ((g ≫ (postnikovTowers C).ι).app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ g ≫ (postnikovTowers C).ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, uncurry_natural_left (SSet.yonedaEquiv.symm v) (g ≫ (postnikovTowers C).ι),
        ← Category.assoc]
      refine congrArg (· ≫ uncurry (g ≫ (postnikovTowers C).ι)) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rwa [hdiag]
  have hRange : Subcomplex.range (lift f (fst Index.{u} K)) ≤ totalSubcomplex C := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, v⟩
    change match postnikovIndexVertex k with
      | none => True
      | some n => IsTruncatedObject (n.down : ℤ) (f.app (op ⦋0⦌) (k, v))
    have hfst : f.app (op ⦋0⦌) (k, v) =
        (lift (𝟙 Index.{u}) (SSet.const v) ≫ f).app (op ⦋0⦌) k := by
      change f.app (op ⦋0⦌) (k, v) = f.app (op ⦋0⦌) (k, (SSet.const v).app (op ⦋0⦌) k)
      congr 1
      exact Prod.ext rfl (by simp [SSet.const_app])
    rw [hfst]
    cases hk : postnikovIndexVertex k with
    | none => trivial
    | some n =>
      have hkEq : k = postnikovNatVertex.{u} n.down := postnikovIndexVertex_eq_iff.1 hk
      rw [hkEq]
      exact (hFiber v).isTruncatedObject n.down
  let F : Index.{u} ⊗ K ⟶ total C := Subcomplex.lift (lift f (fst Index.{u} K)) hRange
  have hF_proj : F ≫ proj C = fst Index.{u} K ≫ 𝟙 Index.{u} := by
    rw [proj, postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd,
      Category.comp_id]
  let hSec : K ⟶ sectionSpace (proj C) (𝟙 Index.{u}) :=
    (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K).symm ⟨F, hF_proj⟩
  have hSecRange : Subcomplex.range hSec ≤ cocartesianSections (proj C) := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change ∀ e : (Δ[1] : SSet.{u}) ⟶ Index.{u},
      IsCocartesianEdge (proj C)
        (e ≫ (strictSectionVertexEquiv (proj C) (𝟙 Index.{u}) (hSec.app (op ⦋0⦌) v)).val)
    rw [isCocartesianSection_proj_iff_isPostnikovTower _
      (strictSectionVertexEquiv (proj C) (𝟙 Index.{u}) (hSec.app (op ⦋0⦌) v)).property]
    have hSecEq : (strictSectionVertexEquiv (proj C) (𝟙 Index.{u}) (hSec.app (op ⦋0⦌) v)).val ≫
        (totalSubcomplex C).ι ≫ fst C Index.{u} =
        lift (𝟙 Index.{u}) (SSet.const v) ≫ f := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      dsimp only [hSec]
      rw [Equiv.apply_symm_apply]
      have hB : lift (SSet.const v) (𝟙 Index.{u}) ≫ (β_ K Index.{u}).hom =
          lift (𝟙 Index.{u}) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (lift (SSet.const v) (𝟙 Index.{u})), hB, Category.assoc,
        ← Category.assoc F, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]
    rw [hSecEq]
    exact hFiber v
  exact Subcomplex.lift hSec hSecRange

private def postnikovTowersFromCocartesianSections {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (h : K ⟶ (cocartesianSections (proj C) : SSet.{u})) :
    K ⟶ (postnikovTowers C : SSet.{u}) := by
  let F : Index.{u} ⊗ K ⟶ total C :=
    (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K (h ≫ (cocartesianSections (proj C)).ι)).val
  let gRaw : K ⟶ towerCategory C :=
    curry (F ≫ (totalSubcomplex C).ι ≫ fst C Index.{u})
  have hRange : Subcomplex.range gRaw ≤ postnikovTowers C := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsPostnikovTower (towerVertexDiagram (gRaw.app (op ⦋0⦌) v))
    have hSecCocart := (mem_cocartesianSections_vertex (proj C) _).1 (h.app (op ⦋0⦌) v).property
    have hPost := (isCocartesianSection_proj_iff_isPostnikovTower _
      (strictSectionVertexEquiv (proj C) (𝟙 Index.{u})
        ((h ≫ (cocartesianSections (proj C)).ι).app (op ⦋0⦌) v)).property).1 hSecCocart
    have hEq : towerVertexDiagram (gRaw.app (op ⦋0⦌) v) =
        (strictSectionVertexEquiv (proj C) (𝟙 Index.{u})
          ((h ≫ (cocartesianSections (proj C)).ι).app (op ⦋0⦌) v)).val ≫
            (totalSubcomplex C).ι ≫ fst C Index.{u} := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      have hB : lift (SSet.const v) (𝟙 Index.{u}) ≫ (β_ K Index.{u}).hom =
          lift (𝟙 Index.{u}) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (lift (SSet.const v) (𝟙 Index.{u})), hB]
      unfold towerVertexDiagram gRaw
      have hv : SSet.yonedaEquiv.symm
          ((curry (F ≫ (totalSubcomplex C).ι ≫ fst C Index.{u})).app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ curry (F ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      refine congrArg (· ≫ F ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rwa [hEq]
  exact Subcomplex.lift gRaw hRange

private def postnikovTowersCocartesianSectionsHomEquiv {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) :
    (K ⟶ (postnikovTowers C : SSet.{u})) ≃
      (K ⟶ (cocartesianSections (proj C) : SSet.{u})) where
  toFun := postnikovTowersToCocartesianSections K
  invFun := postnikovTowersFromCocartesianSections K
  left_inv g := by
    apply (cancel_mono (postnikovTowers C).ι).1
    unfold postnikovTowersFromCocartesianSections postnikovTowersToCocartesianSections
    rw [Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_curry]
    dsimp only
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply, ← Category.assoc, Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_fst]
  right_inv h := by
    apply (cancel_mono (cocartesianSections (proj C)).ι).1
    unfold postnikovTowersToCocartesianSections postnikovTowersFromCocartesianSections
    rw [Subcomplex.lift_ι]
    apply (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply (cancel_mono (totalSubcomplex C).ι).1
    rw [Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Subcomplex.lift_ι, uncurry_curry, Category.assoc]
    · rw [CartesianMonoidalCategory.lift_snd]
      change fst Index.{u} K =
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K
          (h ≫ (cocartesianSections (proj C)).ι)).val ≫ proj C
      rw [(sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K _).property, Category.comp_id]

private theorem postnikovTowersToCocartesianSections_ι {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (g : K ⟶ (postnikovTowers C : SSet.{u})) :
    (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K
      (postnikovTowersToCocartesianSections K g ≫ (cocartesianSections (proj C)).ι)).val ≫
        (totalSubcomplex C).ι =
      lift (uncurry (g ≫ (postnikovTowers C).ι)) (fst Index.{u} K) := by
  unfold postnikovTowersToCocartesianSections
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply, Subcomplex.lift_ι]

private theorem postnikovTowersCocartesianSectionsHomEquiv_natural {C : SSet.{u}}
    [C.Quasicategory] {L K : SSet.{u}} (a : L ⟶ K) (g : K ⟶ (postnikovTowers C : SSet.{u})) :
    postnikovTowersCocartesianSectionsHomEquiv L (a ≫ g) =
      a ≫ postnikovTowersCocartesianSectionsHomEquiv K g := by
  apply (cancel_mono (cocartesianSections (proj C)).ι).1
  apply (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) L).injective
  apply Subtype.ext
  apply (cancel_mono (totalSubcomplex C).ι).1
  change (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) L
      (postnikovTowersToCocartesianSections L (a ≫ g) ≫ (cocartesianSections (proj C)).ι)).val ≫
        (totalSubcomplex C).ι =
    (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) L
      ((a ≫ postnikovTowersToCocartesianSections K g) ≫ (cocartesianSections (proj C)).ι)).val ≫
        (totalSubcomplex C).ι
  rw [postnikovTowersToCocartesianSections_ι,
    Category.assoc a (postnikovTowersToCocartesianSections K g),
    sectionSpaceHomEquiv_comp_parameter (proj C) (𝟙 Index.{u})
      (postnikovTowersToCocartesianSections K g ≫ (cocartesianSections (proj C)).ι) a,
    Category.assoc (Index.{u} ◁ a), postnikovTowersToCocartesianSections_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst, Category.assoc (Index.{u} ◁ a),
      CartesianMonoidalCategory.lift_fst, Category.assoc a g, uncurry_natural_left]
  · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_fst]

/-- **HTT Remark 5.5.6.24 (Postnikov towers as coCartesian sections)**: for every quasicategory `C`,
there is a strict simplicial isomorphism identifying the ∞-category of Postnikov towers
`postnikovTowers C` with the ∞-category `cocartesianSections (proj C)` of coCartesian sections of
`proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op`. -/
def postnikovTowersIsoCocartesianSections (C : SSet.{u}) [C.Quasicategory] :
    (postnikovTowers C : SSet.{u}) ≅ (cocartesianSections (proj C) : SSet.{u}) where
  hom := postnikovTowersCocartesianSectionsHomEquiv _ (𝟙 _)
  inv := (postnikovTowersCocartesianSectionsHomEquiv _).symm (𝟙 _)
  hom_inv_id := by
    apply (postnikovTowersCocartesianSectionsHomEquiv _).injective
    rw [postnikovTowersCocartesianSectionsHomEquiv_natural, Equiv.apply_symm_apply,
      Category.comp_id]
  inv_hom_id := by
    have h := postnikovTowersCocartesianSectionsHomEquiv_natural
      ((postnikovTowersCocartesianSectionsHomEquiv (C := C) _).symm (𝟙 _)) (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

/-- Under `postnikovTowersIsoCocartesianSections C` and `topFiberIso C`, evaluation at `∞` on
Postnikov towers coincides with coCartesian section evaluation at `∞`. -/
theorem postnikovEvalTop_comm_cocartesianSections (C : SSet.{u}) [C.Quasicategory] :
    (postnikovTowersIsoCocartesianSections C).hom ≫
        cocartesianSectionsEvaluation (proj C) postnikovTopVertex.{u} ≫
          (topFiberIso C).hom =
      postnikovEvalTop C := by
  rw [topFiberIso_hom, cocartesianSectionsEvaluation, postnikovEvalTop, comp_towerEvalTop]
  have hEval : ((postnikovTowersIsoCocartesianSections C).hom ≫ (cocartesianSections (proj C)).ι) ≫
      strictFiberSectionEvaluation (proj C) postnikovTopVertex.{u} ≫
        pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) =
      lift (SSet.const postnikovTopVertex.{u}) (𝟙 (postnikovTowers C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (postnikovTowers C : SSet.{u})
          ((postnikovTowersIsoCocartesianSections C).hom ≫
            (cocartesianSections (proj C)).ι)).val :=
    comp_strictFiberSectionEvaluation_fst (proj C) postnikovTopVertex.{u} _
  have hLHS :
      (postnikovTowersIsoCocartesianSections C).hom ≫
        ((cocartesianSections (proj C)).ι ≫
          strictFiberSectionEvaluation (proj C) postnikovTopVertex.{u}) ≫
            pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u}) ≫
              (totalSubcomplex C).ι ≫ fst C Index.{u} =
      (((postnikovTowersIsoCocartesianSections C).hom ≫ (cocartesianSections (proj C)).ι) ≫
        strictFiberSectionEvaluation (proj C) postnikovTopVertex.{u} ≫
          pullback.fst (proj C) (SSet.const (X := (Δ[0] : SSet.{u})) postnikovTopVertex.{u})) ≫
            (totalSubcomplex C).ι ≫ fst C Index.{u} := by
    simp only [Category.assoc]
  rw [hLHS, hEval, Category.assoc, ← Category.assoc _ (totalSubcomplex C).ι]
  have hι : (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (postnikovTowers C : SSet.{u})
      ((postnikovTowersIsoCocartesianSections C).hom ≫ (cocartesianSections (proj C)).ι)).val ≫
        (totalSubcomplex C).ι =
      lift (uncurry (𝟙 (postnikovTowers C : SSet.{u}) ≫ (postnikovTowers C).ι))
        (fst Index.{u} (postnikovTowers C : SSet.{u})) :=
    postnikovTowersToCocartesianSections_ι _ (𝟙 _)
  rw [hι, CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- When every `τ≤n C` (`n : ℕ`) is reflective, evaluation of coCartesian sections at `∞` is a
categorical equivalence onto the `∞`-fiber `p⁻¹(∞) ≅ C`. -/
theorem isCategoricalEquivalence_cocartesianSectionsEvaluation_top {C : SSet.{u}}
    [C.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)) :
    SSet.categoricalEquivalences
      (cocartesianSectionsEvaluation (proj C) postnikovTopVertex.{u}) := by
  have hEval := isCategoricalEquivalence_postnikovEvalTop hTrunc
  have h1 : SSet.categoricalEquivalences
      ((postnikovTowersIsoCocartesianSections C).hom ≫
        cocartesianSectionsEvaluation (proj C) postnikovTopVertex.{u} ≫
          (topFiberIso C).hom) := by
    rw [postnikovEvalTop_comm_cocartesianSections C]
    exact hEval
  have h2 : SSet.categoricalEquivalences
      (cocartesianSectionsEvaluation (proj C) postnikovTopVertex.{u} ≫ (topFiberIso C).hom) :=
    SSet.categoricalEquivalences.of_precomp _ _ (SSet.categoricalEquivalences.of_isIso _) h1
  exact SSet.categoricalEquivalences.of_postcomp _ _ (SSet.categoricalEquivalences.of_isIso _) h2

/-! ### Section 6: Postnikov pretowers and coCartesian sections over `N(ℤ_{≥ 0})^op` -/

/-- The ∞-category `Fun(N(ℤ_{≥ 0})^op, C)` of pretowers in `C`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerCategory (C : SSet.{u}) : SSet.{u} :=
  PostnikovTowers.pretowerCategory C

/-- Convert a vertex of `pretowerCategory C` to the corresponding diagram `N(ℤ_{≥ 0})^op ⟶ C`,
reused from `HigherToposTheory.PostnikovTowers`. -/
abbrev pretowerVertexDiagram {C : SSet.{u}} (v : (pretowerCategory C) _⦋0⦌) :
    PretowerIndex.{u} ⟶ C :=
  PostnikovTowers.pretowerVertexDiagram v

/-- **HTT Definition 5.5.6.23**: a pretower `Y : N(ℤ_{≥ 0})^op ⟶ C` is a *Postnikov pretower* if
for every `n : ℕ`, the edge `Y(n + 1 → n) : Y(n + 1) → Y(n)` exhibits `Y(n)` as an
`n`-truncation (i.e. `τ≤n C`-localization) of `Y(n + 1)`, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev IsPostnikovPretower {C : SSet.{u}} (Y : PretowerIndex.{u} ⟶ C) : Prop :=
  PostnikovTowers.IsPostnikovPretower Y

/-- The object property on `h(Fun(N(ℤ_{≥ 0})^op, C))` selecting Postnikov pretowers, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev postnikovPretowerProperty (C : SSet.{u}) :
    ObjectProperty (pretowerCategory C).HomotopyCategory :=
  PostnikovTowers.postnikovPretowerProperty C

/-- **HTT Definition 5.5.6.23 / Remark 5.5.6.24**: the full subcategory
`Post(C) ⊆ Fun(N(ℤ_{≥ 0})^op, C)` spanned by the Postnikov pretowers, reused from
`HigherToposTheory.PostnikovTowers`. -/
abbrev postnikovPretowers (C : SSet.{u}) : (pretowerCategory C).Subcomplex :=
  PostnikovTowers.postnikovPretowers C

/-- Every Postnikov pretower has `n`-truncated value at every `n : ℕ`. -/
theorem IsPostnikovPretower.isTruncatedObject {C : SSet.{u}} {Y : PretowerIndex.{u} ⟶ C}
    (hY : IsPostnikovPretower Y) (n : ℕ) :
    IsTruncatedObject (n : ℤ) (Y.app (op ⦋0⦌) (pretowerVertex.{u} n)) :=
  PostnikovTowers.IsPostnikovPretower.isTruncatedObject hY n

/-- Any simplex `c : Δ[m] ⟶ N(ℤ_{≥ 0}^∞)^op` whose initial vertex `c(0)` lies in `ℕ` (i.e. not `⊤`)
factors through `pretowerInclusion : N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`. -/
private theorem exists_factor_pretowerInclusion {m : ℕ}
    (c : (Δ[m] : SSet.{u}) ⟶ Index.{u}) (n₀ : ℕ)
    (hc0 : postnikovIndexVertex (c.app (op ⦋0⦌) (iv 0)) = (ULift.up n₀ : ULift.{u} ℕ)) :
    ∃ c' : (Δ[m] : SSet.{u}) ⟶ PretowerIndex.{u}, c' ≫ pretowerInclusion.{u} = c := by
  let σ : postnikovNerve.{u} _⦋m⦌ := SSet.opObjEquiv (SSet.yonedaEquiv c)
  have hObj (j : Fin (m + 1)) : σ.obj j = postnikovIndexVertex (c.app (op ⦋0⦌) (iv j.rev)) := by
    have hnat := ConcreteCategory.congr_hom
      (c.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
    have hmap : (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) = iv j.rev := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hmap] at hnat
    have h1 := congrArg postnikovIndexVertex hnat
    have hrev : (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev)) =
        SimplexCategory.const ⦋0⦌ ⦋m⦌ j := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      fin_cases k
      exact Fin.rev_rev j
    have h2 : σ.obj j = postnikovIndexVertex
        (Index.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev).op
          (c.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)))) := by
      change σ.obj j = σ.obj ((SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev)).toOrderHom 0)
      rw [hrev]
      rfl
    exact h2.trans h1.symm
  have hFin (j : Fin (m + 1)) : ∃ k : ULift.{u} ℕ, σ.obj j = (k : ExtendedNat.{u}) := by
    have hle : σ.obj j ≤ ((ULift.up n₀ : ULift.{u} ℕ) : ExtendedNat.{u}) := by
      rw [hObj j, ← hc0]
      exact postnikovIndex_simplex_antitone c (Fin.zero_le j.rev)
    cases hσj : σ.obj j with
    | none =>
      rw [hσj] at hle
      exact absurd (show (⊤ : ExtendedNat.{u}) ≤ ((ULift.up n₀ : ULift.{u} ℕ) : ExtendedNat.{u}) from hle) (by simp)
    | some k => exact ⟨k, rfl⟩
  choose fObj hfObj using hFin
  have hMono : Monotone fObj := fun i j hij ↦ by
    have hle : σ.obj i ≤ σ.obj j := leOfHom (σ.map (homOfLE hij))
    rw [hfObj i, hfObj j] at hle
    exact WithTop.coe_le_coe.1 hle
  let σ' : PretowerNerve.{u} _⦋m⦌ := hMono.functor
  let c' : (Δ[m] : SSet.{u}) ⟶ PretowerIndex.{u} :=
    SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm σ')
  refine ⟨c', ?_⟩
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply nerve.ext_of_isThin
  funext j
  exact (hfObj j).symm

/-- An edge `e` of `pretowerTotal C` is `pretowerProj C`-coCartesian if and only if its image in
`total C` is `proj C`-coCartesian. -/
theorem isCocartesianEdge_pretowerProj_iff {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ pretowerTotal C) :
    IsCocartesianEdge (pretowerProj C) e ↔
      IsCocartesianEdge (proj C) (e ≫ pullback.fst (proj C) pretowerInclusion.{u}) := by
  constructor
  · intro hPre
    rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at hPre ⊢
    intro k d c sq hinit
    let n₀ : ℕ := pretowerIndexNat ((e ≫ pretowerProj C).app (op ⦋0⦌) (iv 0))
    have hc0 : postnikovIndexVertex (c.app (op ⦋0⦌) (iv 0)) = (ULift.up n₀ : ULift.{u} ℕ) := by
      have h1 : ((LeanFormalizations.Quasicategories.firstOuterHornInitialEdge k ≫
          (horn (0 + k + 2) 0).ι) ≫ c).app (op ⦋0⦌) (iv 0) =
          (e ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫ proj C).app (op ⦋0⦌) (iv 0) := by
        rw [Category.assoc, ← sq.w, ← Category.assoc _ d, hinit, Category.assoc]
      rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι] at h1
      have hv0 : (stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + k + 3)) 1
          (Fin.zero_le _))).app (op ⦋0⦌) (iv 0) = iv 0 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hv0] at h1
      rw [h1, pullback.condition, ← Category.assoc]
      have hV : (e ≫ pretowerProj C).app (op ⦋0⦌) (iv 0) = pretowerVertex.{u} n₀ :=
        pretowerIndexNat_eq_iff.1 rfl
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hV, pretowerInclusion_app_zero,
        postnikovIndexVertex_nat]
    obtain ⟨c', hc'⟩ := exists_factor_pretowerInclusion c n₀ hc0
    let d' : (Λ[0 + k + 2, 0] : SSet.{u}) ⟶ pretowerTotal C :=
      pullback.lift d ((horn (0 + k + 2) 0).ι ≫ c') (by rw [sq.w, Category.assoc, hc'])
    have sq' : CommSq d' (horn (0 + k + 2) 0).ι (pretowerProj C) c' :=
      ⟨pullback.lift_snd _ _ _⟩
    have hinit' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge k ≫ d' = e := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hinit]
      · apply (cancel_mono pretowerInclusion.{u}).1
        rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc,
          Category.assoc (horn (0 + k + 2) 0).ι c' pretowerInclusion.{u}, hc', ← sq.w,
          ← Category.assoc _ d, hinit, Category.assoc, pullback.condition, Category.assoc]
    obtain ⟨⟨l'⟩⟩ := hPre k sq' hinit'
    refine ⟨⟨{ l := l'.l ≫ pullback.fst (proj C) pretowerInclusion.{u}
               fac_left := by rw [← Category.assoc, l'.fac_left, pullback.lift_fst]
               fac_right := by rw [Category.assoc, pullback.condition, ← Category.assoc,
                 l'.fac_right, hc'] }⟩⟩
  · intro hProj
    exact HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback (proj C) pretowerInclusion.{u}) e hProj

/-- Every transition edge `m → n` (`n ≤ m`) of a Postnikov pretower is a `τ≤n C`-localization
morphism, reused from `HigherToposTheory.PostnikovTowers`. -/
theorem IsPostnikovPretower.isLocalizationMorphism_natToNat {C : SSet.{u}} [C.Quasicategory]
    {Y : PretowerIndex.{u} ⟶ C} (hY : IsPostnikovPretower Y) {n m : ℕ} (hnm : n ≤ m) :
    IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) C)
      (pretowerEdge.{u} hnm ≫ Y) :=
  PostnikovTowers.IsPostnikovPretower.isLocalizationMorphism_le hY hnm

/-- A section `s : N(ℤ_{≥ 0})^op ⟶ pretowerTotal C` of `pretowerProj C` is a coCartesian section if
and only if its underlying pretower `N(ℤ_{≥ 0})^op ⟶ C` is a Postnikov pretower. -/
theorem isCocartesianSection_pretowerProj_iff_isPostnikovPretower {C : SSet.{u}} [C.Quasicategory]
    (s : PretowerIndex.{u} ⟶ pretowerTotal C) (hs : s ≫ pretowerProj C = 𝟙 PretowerIndex.{u}) :
    (∀ e : (Δ[1] : SSet.{u}) ⟶ PretowerIndex.{u}, IsCocartesianEdge (pretowerProj C) (e ≫ s)) ↔
      IsPostnikovPretower (s ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫
        (totalSubcomplex C).ι ≫ fst C Index.{u}) := by
  let Y : PretowerIndex.{u} ⟶ C :=
    s ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫ (totalSubcomplex C).ι ≫ fst C Index.{u}
  have hsProj : s ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫ proj C =
      pretowerInclusion.{u} := by
    rw [pullback.condition, ← Category.assoc, hs, Category.id_comp]
  constructor
  · intro hSec n
    have hCoc := (isCocartesianEdge_pretowerProj_iff (pretowerEdge.{u} (Nat.le_succ n) ≫ s)).1
      (hSec (pretowerEdge.{u} (Nat.le_succ n)))
    have hLoc := (isCocartesianEdge_of_nat_target_iff _ n (by
      rw [Category.assoc, Category.assoc, hsProj, pretowerEdge_comp_pretowerInclusion]
      exact postnikovIndexEdge_app_zero _ 1)).1 hCoc
    simpa only [Category.assoc, Y, PostnikovTowers.pretowerSuccEdge] using hLoc
  · intro hPre e
    obtain ⟨n, m, hnm, rfl⟩ := eq_pretowerEdge e
    rw [isCocartesianEdge_pretowerProj_iff]
    refine (isCocartesianEdge_of_nat_target_iff _ n (by
      rw [Category.assoc, Category.assoc, hsProj, pretowerEdge_comp_pretowerInclusion]
      exact postnikovIndexEdge_app_zero _ 1)).2 ?_
    simpa only [Category.assoc, Y] using hPre.isLocalizationMorphism_natToNat hnm

private def postnikovPretowersToCocartesianSections {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (g : K ⟶ (postnikovPretowers C : SSet.{u})) :
    K ⟶ (cocartesianSections (pretowerProj C) : SSet.{u}) := by
  let f : PretowerIndex.{u} ⊗ K ⟶ C := uncurry (g ≫ (postnikovPretowers C).ι)
  have hFiber (v : K _⦋0⦌) :
      IsPostnikovPretower (lift (𝟙 PretowerIndex.{u}) (SSet.const v) ≫ f) := by
    have hmem := (g.app (op ⦋0⦌) v).property
    rw [mem_fullSubcategory_obj_zero (postnikovPretowerProperty C)] at hmem
    change IsPostnikovPretower
      (pretowerVertexDiagram ((g ≫ (postnikovPretowers C).ι).app (op ⦋0⦌) v)) at hmem
    have hdiag : lift (𝟙 PretowerIndex.{u}) (SSet.const v) ≫ f =
        pretowerVertexDiagram ((g ≫ (postnikovPretowers C).ι).app (op ⦋0⦌) v) := by
      dsimp only [pretowerVertexDiagram]
      unfold PostnikovTowers.pretowerVertexDiagram f
      have hv : SSet.yonedaEquiv.symm ((g ≫ (postnikovPretowers C).ι).app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ g ≫ (postnikovPretowers C).ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, uncurry_natural_left (SSet.yonedaEquiv.symm v) (g ≫ (postnikovPretowers C).ι),
        ← Category.assoc]
      refine congrArg (· ≫ uncurry (g ≫ (postnikovPretowers C).ι)) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rwa [hdiag]
  have hRange : Subcomplex.range (lift f (fst PretowerIndex.{u} K ≫ pretowerInclusion.{u})) ≤
      totalSubcomplex C := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, v⟩
    let n := pretowerIndexNat k
    have hk : k = pretowerVertex.{u} n := pretowerIndexNat_eq_iff.1 rfl
    change match postnikovIndexVertex (pretowerInclusion.{u}.app (op ⦋0⦌) k) with
      | none => True
      | some j => IsTruncatedObject (j.down : ℤ) (f.app (op ⦋0⦌) (k, v))
    rw [hk, pretowerInclusion_app_zero, postnikovIndexVertex_nat]
    have hfst : f.app (op ⦋0⦌) (pretowerVertex.{u} n, v) =
        (lift (𝟙 PretowerIndex.{u}) (SSet.const v) ≫ f).app (op ⦋0⦌) (pretowerVertex.{u} n) := by
      change f.app (op ⦋0⦌) (pretowerVertex.{u} n, v) =
        f.app (op ⦋0⦌) (pretowerVertex.{u} n, (SSet.const v).app (op ⦋0⦌) (pretowerVertex.{u} n))
      congr 1
      exact Prod.ext rfl (by simp [SSet.const_app])
    rw [hfst]
    exact (hFiber v).isTruncatedObject n
  let FE : PretowerIndex.{u} ⊗ K ⟶ total C :=
    Subcomplex.lift (lift f (fst PretowerIndex.{u} K ≫ pretowerInclusion.{u})) hRange
  let F : PretowerIndex.{u} ⊗ K ⟶ pretowerTotal C :=
    pullback.lift FE (fst PretowerIndex.{u} K) (by
      rw [proj, postnikovProj, ← Category.assoc, Subcomplex.lift_ι,
        CartesianMonoidalCategory.lift_snd])
  have hF_proj : F ≫ pretowerProj C = fst PretowerIndex.{u} K ≫ 𝟙 PretowerIndex.{u} := by
    rw [pretowerProj, pullback.lift_snd, Category.comp_id]
  let hSec : K ⟶ sectionSpace (pretowerProj C) (𝟙 PretowerIndex.{u}) :=
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K).symm ⟨F, hF_proj⟩
  have hSecRange : Subcomplex.range hSec ≤ cocartesianSections (pretowerProj C) := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change ∀ e : (Δ[1] : SSet.{u}) ⟶ PretowerIndex.{u},
      IsCocartesianEdge (pretowerProj C)
        (e ≫ (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
          (hSec.app (op ⦋0⦌) v)).val)
    rw [isCocartesianSection_pretowerProj_iff_isPostnikovPretower _
      (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
        (hSec.app (op ⦋0⦌) v)).property]
    have hSecEq :
        (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
          (hSec.app (op ⦋0⦌) v)).val ≫
            pullback.fst (proj C) pretowerInclusion.{u} ≫
              (totalSubcomplex C).ι ≫ fst C Index.{u} =
        lift (𝟙 PretowerIndex.{u}) (SSet.const v) ≫ f := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      dsimp only [hSec]
      rw [Equiv.apply_symm_apply]
      have hB : lift (SSet.const v) (𝟙 PretowerIndex.{u}) ≫ (β_ K PretowerIndex.{u}).hom =
          lift (𝟙 PretowerIndex.{u}) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (lift (SSet.const v) (𝟙 PretowerIndex.{u})), hB, Category.assoc,
        pullback.lift_fst_assoc, ← Category.assoc FE, Subcomplex.lift_ι,
        CartesianMonoidalCategory.lift_fst]
    rw [hSecEq]
    exact hFiber v
  exact Subcomplex.lift hSec hSecRange

private def postnikovPretowersFromCocartesianSections {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (h : K ⟶ (cocartesianSections (pretowerProj C) : SSet.{u})) :
    K ⟶ (postnikovPretowers C : SSet.{u}) := by
  let F : PretowerIndex.{u} ⊗ K ⟶ pretowerTotal C :=
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K
      (h ≫ (cocartesianSections (pretowerProj C)).ι)).val
  let gRaw : K ⟶ pretowerCategory C :=
    curry (F ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫ (totalSubcomplex C).ι ≫
      fst C Index.{u})
  have hRange : Subcomplex.range gRaw ≤ postnikovPretowers C := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsPostnikovPretower (pretowerVertexDiagram (gRaw.app (op ⦋0⦌) v))
    have hSecCocart := (mem_cocartesianSections_vertex (pretowerProj C) _).1
      (h.app (op ⦋0⦌) v).property
    have hPre := (isCocartesianSection_pretowerProj_iff_isPostnikovPretower _
      (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
        ((h ≫ (cocartesianSections (pretowerProj C)).ι).app (op ⦋0⦌) v)).property).1 hSecCocart
    have hEq : pretowerVertexDiagram (gRaw.app (op ⦋0⦌) v) =
        (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
          ((h ≫ (cocartesianSections (pretowerProj C)).ι).app (op ⦋0⦌) v)).val ≫
            pullback.fst (proj C) pretowerInclusion.{u} ≫
              (totalSubcomplex C).ι ≫ fst C Index.{u} := by
      rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
      have hB : lift (SSet.const v) (𝟙 PretowerIndex.{u}) ≫ (β_ K PretowerIndex.{u}).hom =
          lift (𝟙 PretowerIndex.{u}) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (lift (SSet.const v) (𝟙 PretowerIndex.{u})), hB]
      dsimp only [pretowerVertexDiagram]
      unfold PostnikovTowers.pretowerVertexDiagram gRaw
      have hv : SSet.yonedaEquiv.symm
          ((curry (F ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫
            (totalSubcomplex C).ι ≫ fst C Index.{u})).app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫
            curry (F ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫
              (totalSubcomplex C).ι ≫ fst C Index.{u}) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      refine congrArg (· ≫ F ≫ pullback.fst (proj C) pretowerInclusion.{u} ≫
        (totalSubcomplex C).ι ≫ fst C Index.{u}) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rwa [hEq]
  exact Subcomplex.lift gRaw hRange

private def postnikovPretowersCocartesianSectionsHomEquiv {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) :
    (K ⟶ (postnikovPretowers C : SSet.{u})) ≃
      (K ⟶ (cocartesianSections (pretowerProj C) : SSet.{u})) where
  toFun := postnikovPretowersToCocartesianSections K
  invFun := postnikovPretowersFromCocartesianSections K
  left_inv g := by
    apply (cancel_mono (postnikovPretowers C).ι).1
    unfold postnikovPretowersFromCocartesianSections postnikovPretowersToCocartesianSections
    rw [Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_curry]
    dsimp only
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply, pullback.lift_fst_assoc, ← Category.assoc,
      Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]
  right_inv h := by
    apply (cancel_mono (cocartesianSections (pretowerProj C)).ι).1
    unfold postnikovPretowersToCocartesianSections postnikovPretowersFromCocartesianSections
    rw [Subcomplex.lift_ι]
    apply (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply (cancel_mono (totalSubcomplex C).ι).1
      rw [Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst, Subcomplex.lift_ι, uncurry_curry, Category.assoc,
          Category.assoc]
      · rw [CartesianMonoidalCategory.lift_snd]
        change fst PretowerIndex.{u} K ≫ pretowerInclusion.{u} =
          (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K
            (h ≫ (cocartesianSections (pretowerProj C)).ι)).val ≫
              pullback.fst (proj C) pretowerInclusion.{u} ≫ proj C
        rw [pullback.condition, ← Category.assoc,
          (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K _).property,
          Category.comp_id]
    · rw [pullback.lift_snd]
      change fst PretowerIndex.{u} K =
        (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K
          (h ≫ (cocartesianSections (pretowerProj C)).ι)).val ≫ pretowerProj C
      rw [(sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K _).property,
        Category.comp_id]

private theorem postnikovPretowersToCocartesianSections_fst_ι {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (g : K ⟶ (postnikovPretowers C : SSet.{u})) :
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K
      (postnikovPretowersToCocartesianSections K g ≫
        (cocartesianSections (pretowerProj C)).ι)).val ≫
        pullback.fst (proj C) pretowerInclusion.{u} ≫ (totalSubcomplex C).ι =
      lift (uncurry (g ≫ (postnikovPretowers C).ι))
        (fst PretowerIndex.{u} K ≫ pretowerInclusion.{u}) := by
  unfold postnikovPretowersToCocartesianSections
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
  dsimp only
  rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]

private theorem postnikovPretowersToCocartesianSections_snd {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) (g : K ⟶ (postnikovPretowers C : SSet.{u})) :
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K
      (postnikovPretowersToCocartesianSections K g ≫
        (cocartesianSections (pretowerProj C)).ι)).val ≫
        pullback.snd (proj C) pretowerInclusion.{u} =
      fst PretowerIndex.{u} K := by
  unfold postnikovPretowersToCocartesianSections
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
  exact pullback.lift_snd _ _ _

private theorem postnikovPretowersCocartesianSectionsHomEquiv_natural {C : SSet.{u}}
    [C.Quasicategory] {L K : SSet.{u}} (a : L ⟶ K) (g : K ⟶ (postnikovPretowers C : SSet.{u})) :
    postnikovPretowersCocartesianSectionsHomEquiv L (a ≫ g) =
      a ≫ postnikovPretowersCocartesianSectionsHomEquiv K g := by
  apply (cancel_mono (cocartesianSections (pretowerProj C)).ι).1
  apply (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) L).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) L
      (postnikovPretowersToCocartesianSections L (a ≫ g) ≫
        (cocartesianSections (pretowerProj C)).ι)).val =
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) L
      ((a ≫ postnikovPretowersToCocartesianSections K g) ≫
        (cocartesianSections (pretowerProj C)).ι)).val
  rw [Category.assoc a,
    sectionSpaceHomEquiv_comp_parameter (pretowerProj C) (𝟙 PretowerIndex.{u})
      (postnikovPretowersToCocartesianSections K g ≫ (cocartesianSections (pretowerProj C)).ι) a]
  apply pullback.hom_ext
  · apply (cancel_mono (totalSubcomplex C).ι).1
    rw [Category.assoc, postnikovPretowersToCocartesianSections_fst_ι, Category.assoc,
      Category.assoc, Category.assoc, postnikovPretowersToCocartesianSections_fst_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
        uncurry_natural_left]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [postnikovPretowersToCocartesianSections_snd, Category.assoc,
      postnikovPretowersToCocartesianSections_snd, CartesianMonoidalCategory.whiskerLeft_fst]

/-- **HTT Remark 5.5.6.24 (Postnikov pretowers as coCartesian sections)**: for every quasicategory
`C`, there is a strict simplicial isomorphism identifying the ∞-category of Postnikov pretowers
`postnikovPretowers C` with `cocartesianSections (pretowerProj C)`. -/
def postnikovPretowersIsoCocartesianSections (C : SSet.{u}) [C.Quasicategory] :
    (postnikovPretowers C : SSet.{u}) ≅ (cocartesianSections (pretowerProj C) : SSet.{u}) where
  hom := postnikovPretowersCocartesianSectionsHomEquiv _ (𝟙 _)
  inv := (postnikovPretowersCocartesianSectionsHomEquiv _).symm (𝟙 _)
  hom_inv_id := by
    apply (postnikovPretowersCocartesianSectionsHomEquiv _).injective
    rw [postnikovPretowersCocartesianSectionsHomEquiv_natural, Equiv.apply_symm_apply,
      Category.comp_id]
  inv_hom_id := by
    have h := postnikovPretowersCocartesianSectionsHomEquiv_natural
      ((postnikovPretowersCocartesianSectionsHomEquiv (C := C) _).symm (𝟙 _)) (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

/-- The forgetful functor `φ : Post⁺(C) ⟶ Post(C)` restricting a Postnikov tower along
`N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`, reused from `HigherToposTheory.PostnikovTowers`. -/
abbrev postnikovTowerToPretower (C : SSet.{u}) [C.Quasicategory] :
    (postnikovTowers C : SSet.{u}) ⟶ (postnikovPretowers C : SSet.{u}) :=
  PostnikovTowers.postnikovTowerForget C

/-- Pullback restriction of coCartesian sections from `proj C` to `pretowerProj C`. -/
def cocartesianSectionsToPretower (C : SSet.{u}) [C.Quasicategory] :
    (cocartesianSections (proj C) : SSet.{u}) ⟶
      (cocartesianSections (pretowerProj C) : SSet.{u}) := by
  let K := (cocartesianSections (proj C) : SSet.{u})
  let F : Index.{u} ⊗ K ⟶ total C :=
    (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K (cocartesianSections (proj C)).ι).val
  let FP : PretowerIndex.{u} ⊗ K ⟶ pretowerTotal C :=
    pullback.lift ((pretowerInclusion.{u} ▷ K) ≫ F) (fst PretowerIndex.{u} K) (by
      rw [Category.assoc,
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) K _).property, Category.comp_id,
        CartesianMonoidalCategory.whiskerRight_fst])
  let hSec : K ⟶ sectionSpace (pretowerProj C) (𝟙 PretowerIndex.{u}) :=
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u}) K).symm
      ⟨FP, by rw [pretowerProj, pullback.lift_snd, Category.comp_id]⟩
  refine Subcomplex.lift hSec ?_
  apply range_le_fullSubcategory_of_vertices
  intro v
  change ∀ e : (Δ[1] : SSet.{u}) ⟶ PretowerIndex.{u},
    IsCocartesianEdge (pretowerProj C)
      (e ≫ (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
        (hSec.app (op ⦋0⦌) v)).val)
  intro e
  rw [isCocartesianEdge_pretowerProj_iff]
  have hvCoc := (mem_cocartesianSections_vertex (proj C) v.val).1 v.property
    (e ≫ pretowerInclusion.{u})
  have hEq : (e ≫ (strictSectionVertexEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
      (hSec.app (op ⦋0⦌) v)).val) ≫ pullback.fst (proj C) pretowerInclusion.{u} =
      (e ≫ pretowerInclusion.{u}) ≫
        (strictSectionVertexEquiv (proj C) (𝟙 Index.{u})
          ((cocartesianSections (proj C)).ι.app (op ⦋0⦌) v)).val := by
    rw [strictSectionVertexEquiv_parameter, strictSectionVertexEquiv_parameter,
      sectionSpaceParameterFamily_eq, sectionSpaceParameterFamily_eq]
    dsimp only [hSec]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) ?_
    dsimp only [K]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.braiding_hom_fst_assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp, Category.comp_id]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.braiding_hom_snd, CartesianMonoidalCategory.lift_fst,
        SSet.comp_const]
  rwa [hEq]

private theorem cocartesianSectionsToPretower_fst {C : SSet.{u}} [C.Quasicategory] :
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
      (cocartesianSections (proj C) : SSet.{u})
      (cocartesianSectionsToPretower C ≫ (cocartesianSections (pretowerProj C)).ι)).val ≫
        pullback.fst (proj C) pretowerInclusion.{u} =
      (pretowerInclusion.{u} ▷ (cocartesianSections (proj C) : SSet.{u})) ≫
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (cocartesianSections (proj C) : SSet.{u})
          (cocartesianSections (proj C)).ι).val := by
  unfold cocartesianSectionsToPretower
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
  exact pullback.lift_fst _ _ _

private theorem cocartesianSectionsToPretower_snd {C : SSet.{u}} [C.Quasicategory] :
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
      (cocartesianSections (proj C) : SSet.{u})
      (cocartesianSectionsToPretower C ≫ (cocartesianSections (pretowerProj C)).ι)).val ≫
        pullback.snd (proj C) pretowerInclusion.{u} =
      fst PretowerIndex.{u} (cocartesianSections (proj C) : SSet.{u}) := by
  unfold cocartesianSectionsToPretower
  rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
  exact pullback.lift_snd _ _ _

/-- Under the two strict isomorphisms, `PostnikovTowers.postnikovTowerForget C : Post⁺(C) ⟶ Post(C)`
coincides with restriction of coCartesian sections along `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`. -/
theorem postnikovTowerForget_comm_cocartesianSections (C : SSet.{u}) [C.Quasicategory] :
    (postnikovTowersIsoCocartesianSections C).hom ≫ cocartesianSectionsToPretower C =
      PostnikovTowers.postnikovTowerForget C ≫
        (postnikovPretowersIsoCocartesianSections C).hom := by
  apply (cancel_mono (cocartesianSections (pretowerProj C)).ι).1
  apply (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
    (postnikovTowers C : SSet.{u})).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
      (postnikovTowers C : SSet.{u})
      (postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _) ≫
        cocartesianSectionsToPretower C ≫ (cocartesianSections (pretowerProj C)).ι)).val =
    (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{u})
      (postnikovTowers C : SSet.{u})
      (PostnikovTowers.postnikovTowerForget C ≫
        postnikovPretowersToCocartesianSections (postnikovPretowers C : SSet.{u}) (𝟙 _) ≫
          (cocartesianSections (pretowerProj C)).ι)).val
  rw [sectionSpaceHomEquiv_comp_parameter (pretowerProj C) (𝟙 PretowerIndex.{u})
      (cocartesianSectionsToPretower C ≫ (cocartesianSections (pretowerProj C)).ι)
      (postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)),
    sectionSpaceHomEquiv_comp_parameter (pretowerProj C) (𝟙 PretowerIndex.{u})
      (postnikovPretowersToCocartesianSections (postnikovPretowers C : SSet.{u}) (𝟙 _) ≫
        (cocartesianSections (pretowerProj C)).ι)
      (PostnikovTowers.postnikovTowerForget C)]
  apply pullback.hom_ext
  · apply (cancel_mono (totalSubcomplex C).ι).1
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc _ (pullback.fst (proj C) pretowerInclusion.{u}) (totalSubcomplex C).ι,
      cocartesianSectionsToPretower_fst, postnikovPretowersToCocartesianSections_fst_ι]
    have hNat :
        (Index.{u} ◁ postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)) ≫
          (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (cocartesianSections (proj C) : SSet.{u})
            (cocartesianSections (proj C)).ι).val =
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (postnikovTowers C : SSet.{u})
          (postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _) ≫
            (cocartesianSections (proj C)).ι)).val :=
      (sectionSpaceHomEquiv_comp_parameter (proj C) (𝟙 Index.{u})
        (cocartesianSections (proj C)).ι
        (postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _))).symm
    have hWhisker :
        (PretowerIndex.{u} ◁
            postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)) ≫
          (pretowerInclusion.{u} ▷ (cocartesianSections (proj C) : SSet.{u})) =
        (pretowerInclusion.{u} ▷ (postnikovTowers C : SSet.{u})) ≫
          (Index.{u} ◁
            postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hLhs :
        (PretowerIndex.{u} ◁
            postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)) ≫
          ((pretowerInclusion.{u} ▷ (cocartesianSections (proj C) : SSet.{u})) ≫
            (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (cocartesianSections (proj C) : SSet.{u})
              (cocartesianSections (proj C)).ι).val) ≫ (totalSubcomplex C).ι =
        (pretowerInclusion.{u} ▷ (postnikovTowers C : SSet.{u})) ≫
          lift (uncurry (𝟙 (postnikovTowers C : SSet.{u}) ≫ (postnikovTowers C).ι))
            (fst Index.{u} (postnikovTowers C : SSet.{u})) := by
      calc
        _ = ((PretowerIndex.{u} ◁
              postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)) ≫
            (pretowerInclusion.{u} ▷ (cocartesianSections (proj C) : SSet.{u}))) ≫
            (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (cocartesianSections (proj C) : SSet.{u})
              (cocartesianSections (proj C)).ι).val ≫ (totalSubcomplex C).ι := by
          simp only [Category.assoc]
        _ = (pretowerInclusion.{u} ▷ (postnikovTowers C : SSet.{u})) ≫
            ((Index.{u} ◁
                postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _)) ≫
              (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (cocartesianSections (proj C) : SSet.{u})
                (cocartesianSections (proj C)).ι).val) ≫ (totalSubcomplex C).ι := by
          rw [hWhisker]; simp only [Category.assoc]
        _ = (pretowerInclusion.{u} ▷ (postnikovTowers C : SSet.{u})) ≫
            (sectionSpaceHomEquiv (proj C) (𝟙 Index.{u}) (postnikovTowers C : SSet.{u})
              (postnikovTowersToCocartesianSections (postnikovTowers C : SSet.{u}) (𝟙 _) ≫
                (cocartesianSections (proj C)).ι)).val ≫ (totalSubcomplex C).ι := by
          rw [hNat]
        _ = _ := by rw [postnikovTowersToCocartesianSections_ι]
    rw [hLhs]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp, Category.id_comp,
        ← uncurry_natural_left, PostnikovTowers.postnikovTowerForget_ι]
      change (pretowerInclusion.{u} ▷ (postnikovTowers C : SSet.{u})) ≫
          (Index.{u} ◁ (postnikovTowers C).ι ≫ (ihom.ev Index.{u}).app C) =
        (PretowerIndex.{u} ◁
          ((postnikovTowers C).ι ≫ (MonoidalClosed.pre pretowerInclusion.{u}).app C)) ≫
            (ihom.ev PretowerIndex.{u}).app C
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, id_tensor_pre_app_comp_ev,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (ihom.ev Index.{u}).app C) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [Category.assoc, cocartesianSectionsToPretower_snd, Category.assoc,
      postnikovPretowersToCocartesianSections_snd, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_fst]

/-- Compatibility alias of `postnikovTowerForget_comm_cocartesianSections`. -/
theorem postnikovTowerToPretower_comm_cocartesianSections (C : SSet.{u}) [C.Quasicategory] :
    (postnikovTowersIsoCocartesianSections C).hom ≫ cocartesianSectionsToPretower C =
      postnikovTowerToPretower C ≫ (postnikovPretowersIsoCocartesianSections C).hom :=
  postnikovTowerForget_comm_cocartesianSections C

/-- Factorization of `PostnikovTowers.postnikovTowerForget C` through
`cocartesianSectionsToPretower C` via the two strict section isomorphisms. -/
theorem postnikovTowerForget_eq_iso_comp_cocartesianSectionsToPretower
    (C : SSet.{u}) [C.Quasicategory] :
    PostnikovTowers.postnikovTowerForget C =
      (postnikovTowersIsoCocartesianSections C).hom ≫
        cocartesianSectionsToPretower C ≫
          (postnikovPretowersIsoCocartesianSections C).inv := by
  rw [← Category.assoc, postnikovTowerForget_comm_cocartesianSections, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **HTT Remark 5.5.6.24 (convergence via coCartesian sections)**: Postnikov towers in a
quasicategory `C` are convergent (`PostnikovTowers.HasConvergentPostnikovTowers C`) if and only if
restriction of coCartesian sections `cocartesianSectionsToPretower C` along
`N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` is a categorical equivalence. -/
theorem hasConvergentPostnikovTowers_iff_categoricalEquivalences_cocartesianSectionsToPretower
    (C : SSet.{u}) [C.Quasicategory] :
    PostnikovTowers.HasConvergentPostnikovTowers C ↔
      SSet.categoricalEquivalences (cocartesianSectionsToPretower C) := by
  unfold PostnikovTowers.HasConvergentPostnikovTowers
  have hsq := postnikovTowerForget_comm_cocartesianSections C
  constructor
  · intro h
    have hcomp : SSet.categoricalEquivalences
        ((postnikovTowersIsoCocartesianSections C).hom ≫
          cocartesianSectionsToPretower C) := by
      rw [hsq]
      exact SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _)
    exact SSet.categoricalEquivalences.of_precomp _ _
      (SSet.categoricalEquivalences.of_isIso _) hcomp
  · intro h
    have hcomp : SSet.categoricalEquivalences
        (PostnikovTowers.postnikovTowerForget C ≫
          (postnikovPretowersIsoCocartesianSections C).hom) := by
      rw [← hsq]
      exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) h
    exact SSet.categoricalEquivalences.of_postcomp _ _
      (SSet.categoricalEquivalences.of_isIso _) hcomp

end

end HigherToposTheory.TruncationTowerFibration
