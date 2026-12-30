module

public import HigherToposTheory.Chapter1.GeometricKanLifting
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialGroupFibrations
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import HigherToposTheory.Chapter4.CategoryOfSimplices
public import HigherToposTheory.Chapter4.LastVertexMap
public import HigherToposTheory.Chapter5.AbelianCechMooreComplex
public import HigherToposTheory.Chapter5.ConnectiveDerivedProjectiveStalks
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter3.RelativeNerveCofibrations
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter4.StrictKanHomotopyColimits
import HigherToposTheory.Chapter7.SieveDescentSections
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Connective derived representable localization and Čech/bar criteria (toward HTT 5.5.8.21)

Partial progress (Unit 1) toward the derived / `∞`-categorical assertion of
[HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530)
(April 9, 2017, printed pp. 512–513 / PDF pp. 530–531), formalizing the representable
localization, Čech component-image, and strict simplicial bar criteria on
[Hub #4077](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077).

## Main results

1. **Normalized quasi-isomorphisms of simplicial abelian groups are geometric weak equivalences**
   (`geometric_of_quasiIso`, zero degreewise-epi hypothesis):
   for any `f : X ⟶ Y` in `SimplicialObject AddCommGrpCat.{v}` whose normalized Moore map is a
   quasi-isomorphism, the underlying map of simplicial sets is a simplicial geometric weak
   equivalence. Following `@u9lyfish`'s path-object argument, we factor `g = N(f)` through
   `N(X) ⊕ pathComplex (N(Y))`, where both `fst` and `[g, pathProj]` are degreewise-surjective
   quasi-isomorphisms; denormalizing via `Abelian.DoldKan.Γ` produces degreewise-surjective
   simplicial group homomorphisms whose acyclic normalized kernels yield boundary lifting against
   every `∂Δ[n] ↪ Δ[n]`, and cancelling along `inl` and the Dold–Kan unit yields
   `geometric_of_quasiIso`.
2. **Čech component-image criterion and projectivity equivalence**
   (`cechComponentsEquiv`, `cechComponents_map`, `geometric_cech_iff`,
   `geometric_stalk_cech_iff`, `projective_iff_degreeHom_inverts_quasiIso`,
   `projective_iff_stalkMapping_inverts_quasiIso`):
   for an arbitrary abelian category `A` (no enough-projectives, enough-injectives, or arbitrary
   coproducts hypothesis), any `P : A`, and any arrow `e : M ⟶ N`, `π₀ (degreeHom P (Č(e)))`
   identifies with the image `Set.range (fun f : P ⟶ M => f ≫ e)`, the augmentation induces the
   image inclusion on `π₀`, and it is a geometric weak equivalence iff `Hom_A(P, e)` is
   surjective. Combining this with `AbelianCechMooreComplex.quasiIso_cechAugmentation_iff` and
   `geometric_of_quasiIso` proves that `P` is classically projective iff `degreeHom P` (equivalently
   the enriched stalk functor `mapping (const P)`) sends all normalized quasi-isomorphisms to
   geometric weak equivalences.
3. **Strict simplicial bar criterion (without projectivity)**
   (`barFunctor`, `isCofibrant_barFunctor`, `barToDegreeHom`,
   `simplicialGeometricWeakEquivalences_barToDegreeHom`, `unitToBar`,
   `unitToBar_comp_barToDegreeHom`, `evaluateBar`, `evaluateBar_weak`, `strict_criterion`):
   for any small abelian category `A : Type u` and arbitrary object `P : A` (no `[Projective P]`
   assumption), the simplicial bar functor `barFunctor P : SimplicialObject A ⥤ SSet.{u}` given
   by the nerve of the category of elements of the cosimplicial frame `⦋n⦌ ↦ tensor Δ[n] (const P)`
   is projectively cofibrant, maps to `degreeHomFunctor P` by an objectwise geometric weak
   equivalence `barToDegreeHom P` (the last-vertex map), and for every objectwise-Kan functor
   `Z : SimplicialObject A ⥤ SSet.{u}` that sends normalized quasi-isomorphisms to simplicial
   geometric weak equivalences, evaluation along `unitToBar P : representableDiscrete (const P) ⟶
   barFunctor P` induces a geometric weak equivalence
   `evaluateBar P Z : Map(barFunctor P, Z) ⟶ Z(const P)`.

## Scope and open premises

This module does **not** prove the full derived assertion of HTT Example 5.5.8.21: the abstract
`∞`-categorical localization comparison `N(sA)[W⁻¹] ≃ N_hc(E)[(N_hc W)⁻¹]` and preservation of all
coherent geometric realizations for `HigherToposTheory.IsProjectiveObject` remain open on
Hub #4077 (ledger row `5.5.8.21` stays `planned`).

## Attribution

Adapted from contributor proof routes and verified sketches on Hub #4077:
- Path-object proof of `geometric_of_quasiIso`, Čech component-image criterion
  (`cechComponents_map`, `geometric_cech_iff`), projectivity equivalence, and strict simplicial
  bar criterion (`evaluateBar_weak`, `strict_criterion`) adapted from `@u9lyfish`,
  [Hub #4077#issuecomment-8131960924](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8131960924).
- Finite-copower enrichment, stalk mapping isomorphism, and projective preservation of normalized
  quasi-isomorphisms reused from `ConnectiveDerivedProjectiveStalks` (Book #2356) and adapted from
  `@Yonoha`,
  [Hub #4077#issuecomment-8030575961](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8030575961),
  [Hub #4077#issuecomment-8044289576](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8044289576),
  and
  [Hub #4077#issuecomment-8163707747](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8163707747).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex
open HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory.ConnectiveDerivedProjectiveStalks
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.ConnectiveDerivedRepresentableLocalization

noncomputable section

local instance : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{v}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{v}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### 1. Path-object factorization and `geometric_of_quasiIso` -/

section AbelianGroupDoldKan

/-- The underlying simplicial set of a simplicial abelian group. -/
abbrev forgetSimplicialAb (X : SimplicialObject AddCommGrpCat.{v}) : SSet.{v} :=
  ((SimplicialObject.whiskering AddCommGrpCat.{v} (Type v)).obj (forget AddCommGrpCat.{v})).obj X

/-- The underlying simplicial map of a morphism of simplicial abelian groups. -/
abbrev forgetSimplicialAbMap {X Y : SimplicialObject AddCommGrpCat.{v}} (f : X ⟶ Y) :
    forgetSimplicialAb X ⟶ forgetSimplicialAb Y :=
  ((SimplicialObject.whiskering AddCommGrpCat.{v} (Type v)).obj (forget AddCommGrpCat.{v})).map f

/-- Explicit formula for the homology map of a morphism of short complexes of abelian groups
under `ShortComplex.abHomologyIso`. -/
private theorem abHomologyIso_map_apply {S₁ S₂ : ShortComplex AddCommGrpCat.{v}} (φ : S₁ ⟶ S₂)
    (x : AddMonoidHom.ker S₁.g.hom) :
    (S₁.abHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.abHomologyIso.hom)
      (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨φ.τ₂ x.1, by
        change S₂.g (φ.τ₂ x.1) = 0
        have hcomm := ConcreteCategory.congr_hom φ.comm₂₃ x.1
        change S₂.g (φ.τ₂ x.1) = φ.τ₃ (S₁.g x.1) at hcomm
        rw [hcomm, x.2, map_zero]⟩ := by
  let fKer : AddMonoidHom.ker S₁.g.hom →+ AddMonoidHom.ker S₂.g.hom :=
    AddMonoidHom.mk' (fun a => ⟨φ.τ₂ a.1, by
      change S₂.g (φ.τ₂ a.1) = 0
      have hcomm := ConcreteCategory.congr_hom φ.comm₂₃ a.1
      change S₂.g (φ.τ₂ a.1) = φ.τ₃ (S₁.g a.1) at hcomm
      rw [hcomm, a.2, map_zero]⟩) (fun a b => Subtype.ext (map_add φ.τ₂.hom a.1 b.1))
  have h1 : S₁.abLeftHomologyData.π ≫ S₁.abHomologyIso.inv ≫
      ShortComplex.homologyMap φ ≫ S₂.abHomologyIso.hom =
      AddCommGrpCat.ofHom fKer ≫ S₂.abLeftHomologyData.π := by
    have hπ₁ : S₁.abLeftHomologyData.π ≫ S₁.abHomologyIso.inv =
        S₁.abCyclesIso.inv ≫ S₁.homologyπ :=
      S₁.abLeftHomologyData.π_comp_homologyIso_inv
    rw [reassoc_of% hπ₁]
    have hnat : S₁.homologyπ ≫ ShortComplex.homologyMap φ =
        ShortComplex.cyclesMap φ ≫ S₂.homologyπ :=
      ShortComplex.homologyπ_naturality φ
    rw [reassoc_of% hnat]
    have hπ₂ : S₂.homologyπ ≫ S₂.abHomologyIso.hom =
        S₂.abCyclesIso.hom ≫ S₂.abLeftHomologyData.π :=
      S₂.abLeftHomologyData.homologyπ_comp_homologyIso_hom
    rw [hπ₂]
    have hker : (S₁.abCyclesIso.inv ≫ ShortComplex.cyclesMap φ) ≫ S₂.abCyclesIso.hom =
        AddCommGrpCat.ofHom fKer := by
      rw [← cancel_mono S₂.abLeftHomologyData.i]
      ext ⟨a, ha⟩
      change S₂.abLeftHomologyData.i (S₂.abCyclesIso.hom
        (ShortComplex.cyclesMap φ (S₁.abCyclesIso.inv ⟨a, ha⟩))) = φ.τ₂ a
      have hDi : S₂.abCyclesIso.hom ≫ S₂.abLeftHomologyData.i = S₂.iCycles :=
        S₂.abLeftHomologyData.cyclesIso_hom_comp_i
      have hcomp := ConcreteCategory.congr_hom hDi
        (ShortComplex.cyclesMap φ (S₁.abCyclesIso.inv ⟨a, ha⟩))
      change S₂.abLeftHomologyData.i (S₂.abCyclesIso.hom _) = S₂.iCycles _ at hcomp
      rw [hcomp]
      have hcyc := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ)
        (S₁.abCyclesIso.inv ⟨a, ha⟩)
      change S₂.iCycles (ShortComplex.cyclesMap φ _) = φ.τ₂ (S₁.iCycles _) at hcyc
      rw [hcyc, ShortComplex.abCyclesIso_inv_apply_iCycles]
    rw [← Category.assoc, ← Category.assoc, hker]
  exact ConcreteCategory.congr_hom h1 x

section PathComplex

/-- Degree-`n` term of the acyclic path complex `Path(D)`:
`D_1` in degree `0`, and `D_n × D_{n+1}` in degree `n ≥ 1`. -/
abbrev pathComplexX (D : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) : AddCommGrpCat.{v} :=
  match n with
  | 0 => D.X 1
  | n + 1 => AddCommGrpCat.of (D.X (n + 1) × D.X (n + 2))

/-- Differential of `Path(D)`: `(x, y) ↦ x` from degree `1` to `0`, and `(x, y) ↦ (0, x)` in
higher degrees. -/
def pathComplexD (D : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) :
    pathComplexX D (n + 1) ⟶ pathComplexX D n :=
  match n with
  | 0 => AddCommGrpCat.ofHom (AddMonoidHom.fst (D.X 1) (D.X 2))
  | n + 1 => AddCommGrpCat.ofHom
      { toFun := fun p : D.X (n + 2) × D.X (n + 3) => ((0 : D.X (n + 1)), p.1)
        map_zero' := rfl
        map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl }

/-- The acyclic path complex `Path(D)` of a nonnegative chain complex of abelian groups. -/
def pathComplex (D : ChainComplex AddCommGrpCat.{v} ℕ) : ChainComplex AddCommGrpCat.{v} ℕ :=
  ChainComplex.of (pathComplexX D) (pathComplexD D) (by
    intro n
    rcases n with _ | n
    · ext ⟨x, y⟩; rfl
    · ext ⟨x, y⟩ <;> rfl)

/-- Degree-`n` component of the canonical chain map `pathProj D : pathComplex D ⟶ D`. -/
def pathProjF (D : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) : pathComplexX D n ⟶ D.X n :=
  match n with
  | 0 => D.d 1 0
  | n + 1 => AddCommGrpCat.ofHom
      { toFun := fun p : D.X (n + 1) × D.X (n + 2) => p.1 + D.d (n + 2) (n + 1) p.2
        map_zero' := by change (0 : D.X (n + 1)) + D.d (n + 2) (n + 1) 0 = 0; simp
        map_add' := fun p q => by
          change (p.1 + q.1) + D.d (n + 2) (n + 1) (p.2 + q.2) =
            (p.1 + D.d (n + 2) (n + 1) p.2) + (q.1 + D.d (n + 2) (n + 1) q.2)
          rw [map_add]; abel }

/-- The canonical chain map `pathProj D : pathComplex D ⟶ D`, equal to `d_1` in degree `0` and
`(a, b) ↦ a + d_{n+2}(b)` in degree `n + 1` (hence split surjective in all positive degrees). -/
def pathProj (D : ChainComplex AddCommGrpCat.{v} ℕ) : pathComplex D ⟶ D :=
  ChainComplex.ofHom (X := pathComplex D) (Y := D) (pathProjF D) (by
    intro n
    dsimp only [pathComplex]
    rw [ChainComplex.of_d]
    rcases n with _ | n
    · ext ⟨x, y⟩
      change D.d 1 0 (x + D.d 2 1 y) = D.d 1 0 x
      have h0 : D.d 1 0 (D.d 2 1 y) = 0 :=
        ConcreteCategory.congr_hom (D.d_comp_d 2 1 0) y
      rw [map_add, h0, add_zero]
    · ext ⟨x, y⟩
      change D.d (n + 2) (n + 1) (x + D.d (n + 3) (n + 2) y) =
        (0 : D.X (n + 1)) + D.d (n + 2) (n + 1) x
      have h0 : D.d (n + 2) (n + 1) (D.d (n + 3) (n + 2) y) = 0 :=
        ConcreteCategory.congr_hom (D.d_comp_d (n + 3) (n + 2) (n + 1)) y
      rw [zero_add, map_add, h0, add_zero])

theorem pathProj_f_zero (D : ChainComplex AddCommGrpCat.{v} ℕ) (x : D.X 1) :
    (pathProj D).f 0 x = D.d 1 0 x := rfl

theorem pathProj_f_succ (D : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ)
    (p : D.X (n + 1) × D.X (n + 2)) :
    (pathProj D).f (n + 1) p = p.1 + D.d (n + 2) (n + 1) p.2 := rfl

/-- Contracting homotopy component `s_n : Path(D)_n ⟶ Path(D)_{n+1}` exhibiting `Path(D) ≃ 0`. -/
def pathContractH (D : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) :
    pathComplexX D n ⟶ pathComplexX D (n + 1) :=
  match n with
  | 0 => AddCommGrpCat.ofHom (AddMonoidHom.inl (D.X 1) (D.X 2))
  | n + 1 => AddCommGrpCat.ofHom
      { toFun := fun p : D.X (n + 1) × D.X (n + 2) => (p.2, (0 : D.X (n + 3)))
        map_zero' := rfl
        map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm }

/-- Degree-`n` differential of `prodComplex C P`. -/
def prodComplexD (C P : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) :
    AddCommGrpCat.of (C.X (n + 1) × P.X (n + 1)) ⟶ AddCommGrpCat.of (C.X n × P.X n) :=
  AddCommGrpCat.ofHom
    { toFun := fun x : C.X (n + 1) × P.X (n + 1) => (C.d (n + 1) n x.1, P.d (n + 1) n x.2)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _) }

/-- Direct sum chain complex `C ⊕ P` of two nonnegative chain complexes of abelian groups. -/
def prodComplex (C P : ChainComplex AddCommGrpCat.{v} ℕ) : ChainComplex AddCommGrpCat.{v} ℕ :=
  ChainComplex.of (fun n => AddCommGrpCat.of (C.X n × P.X n)) (prodComplexD C P) (by
    intro n
    ext p
    · exact ConcreteCategory.congr_hom (C.d_comp_d (n + 2) (n + 1) n) p.1
    · exact ConcreteCategory.congr_hom (P.d_comp_d (n + 2) (n + 1) n) p.2)

/-- First inclusion `C ⟶ C ⊕ P`. -/
def prodComplexInl (C P : ChainComplex AddCommGrpCat.{v} ℕ) : C ⟶ prodComplex C P :=
  ChainComplex.ofHom (X := C) (Y := prodComplex C P)
    (fun n => AddCommGrpCat.ofHom (X := C.X n) (Y := (prodComplex C P).X n)
      (AddMonoidHom.inl (C.X n) (P.X n)))
    (fun n => by
      dsimp only [prodComplex]
      rw [ChainComplex.of_d]
      ext x
      · rfl
      · exact map_zero (P.d (n + 1) n).hom)

/-- First projection `C ⊕ P ⟶ C`. -/
def prodComplexFst (C P : ChainComplex AddCommGrpCat.{v} ℕ) : prodComplex C P ⟶ C :=
  ChainComplex.ofHom (X := prodComplex C P) (Y := C)
    (fun n => AddCommGrpCat.ofHom (X := (prodComplex C P).X n) (Y := C.X n)
      (AddMonoidHom.fst (C.X n) (P.X n)))
    (fun n => by
      dsimp only [prodComplex]
      rw [ChainComplex.of_d]
      ext p
      rfl)

theorem prodComplexInl_comp_fst (C P : ChainComplex AddCommGrpCat.{v} ℕ) :
    prodComplexInl C P ≫ prodComplexFst C P = 𝟙 C := by
  ext n x
  rfl

/-- Sum map `[g, h] : C ⊕ P ⟶ D` induced by chain maps `g : C ⟶ D` and `h : P ⟶ D`. -/
def prodComplexDesc {C P D : ChainComplex AddCommGrpCat.{v} ℕ} (g : C ⟶ D) (h : P ⟶ D) :
    prodComplex C P ⟶ D :=
  ChainComplex.ofHom (X := prodComplex C P) (Y := D)
    (fun n => AddCommGrpCat.ofHom (X := (prodComplex C P).X n) (Y := D.X n)
      { toFun := fun x : C.X n × P.X n => g.f n x.1 + h.f n x.2
        map_zero' := by change g.f n 0 + h.f n 0 = 0; simp
        map_add' := fun x y => by
          change g.f n (x.1 + y.1) + h.f n (x.2 + y.2) =
            (g.f n x.1 + h.f n x.2) + (g.f n y.1 + h.f n y.2)
          rw [map_add, map_add]; abel })
    (fun n => by
      dsimp only [prodComplex]
      rw [ChainComplex.of_d]
      ext p
      have hg := ConcreteCategory.congr_hom (g.comm (n + 1) n) p.1
      have hh := ConcreteCategory.congr_hom (h.comm (n + 1) n) p.2
      change D.d (n + 1) n (g.f (n + 1) p.1 + h.f (n + 1) p.2) =
        g.f n (C.d (n + 1) n p.1) + h.f n (P.d (n + 1) n p.2)
      rw [map_add]
      exact congrArg₂ (· + ·) hg hh)

theorem prodComplexInl_comp_desc {C P D : ChainComplex AddCommGrpCat.{v} ℕ}
    (g : C ⟶ D) (h : P ⟶ D) :
    prodComplexInl C P ≫ prodComplexDesc g h = g := by
  ext n x
  change g.f n x + h.f n 0 = g.f n x
  simp

theorem pathComplex_d (D : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) :
    (pathComplex D).d (n + 1) n = pathComplexD D n :=
  ChainComplex.of_d (pathComplexX D) (pathComplexD D) n

theorem prodComplex_d (C P : ChainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) :
    (prodComplex C P).d (n + 1) n = prodComplexD C P n :=
  ChainComplex.of_d (fun k => AddCommGrpCat.of (C.X k × P.X k)) (prodComplexD C P) n

/-- Degree-`i` component of the contracting homotopy on the `Path(D)` summand of `C ⊕ Path(D)`
(with a negative sign to match `Homotopy.comm : f = dNext + prevD + g`). -/
def prodPathHomotopyStep (C D : ChainComplex AddCommGrpCat.{v} ℕ) (i : ℕ) :
    (prodComplex C (pathComplex D)).X i ⟶ (prodComplex C (pathComplex D)).X (i + 1) :=
  AddCommGrpCat.ofHom (X := AddCommGrpCat.of (C.X i × pathComplexX D i))
    (Y := AddCommGrpCat.of (C.X (i + 1) × pathComplexX D (i + 1)))
    { toFun := fun x : C.X i × pathComplexX D i => ((0 : C.X (i + 1)), -(pathContractH D i x.2))
      map_zero' := Prod.ext rfl (by
        change -(pathContractH D i 0) = 0
        rw [map_zero, neg_zero])
      map_add' := fun a b => Prod.ext (add_zero 0).symm (by
        change -(pathContractH D i (a.2 + b.2)) = -(pathContractH D i a.2) + -(pathContractH D i b.2)
        rw [map_add, neg_add]) }

set_option backward.isDefEq.respectTransparency false in
/-- Chain homotopy equivalence `C ≃ₕ C ⊕ Path(D)` given by `prodComplexInl` and `prodComplexFst`. -/
def prodPathHomotopyEquiv (C D : ChainComplex AddCommGrpCat.{v} ℕ) :
    HomotopyEquiv C (prodComplex C (pathComplex D)) where
  hom := prodComplexInl C (pathComplex D)
  inv := prodComplexFst C (pathComplex D)
  homotopyHomInvId := Homotopy.ofEq (prodComplexInl_comp_fst C (pathComplex D))
  homotopyInvHomId :=
    { hom := fun i j =>
        if h : i + 1 = j then
          prodPathHomotopyStep C D i ≫ eqToHom (by subst h; rfl)
        else 0
      zero := fun i j hij => by
        have hne : ¬ (i + 1 = j) := fun heq => hij heq
        simp [hne]
      comm := fun i => by
        rcases i with _ | i
        · have hd0 : dNext 0 (fun i j =>
              if h : i + 1 = j then
                prodPathHomotopyStep C D i ≫ eqToHom (by subst h; rfl)
              else 0) = 0 := by
            rw [dNext_eq_zero]
            intro hj
            change (ComplexShape.down ℕ).next 0 + 1 = 0 at hj
            omega
          have hp0 : prevD 0 (fun i j =>
              if h : i + 1 = j then
                prodPathHomotopyStep C D i ≫ eqToHom (by subst h; rfl)
              else 0) =
              prodPathHomotopyStep C D 0 ≫ (prodComplex C (pathComplex D)).d 1 0 := by
            rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
            simp
          rw [hd0, hp0, zero_add, prodComplex_d]
          ext p
          apply Prod.ext
          · change p.1 = C.d 1 0 0 + p.1; simp
          · change (0 : D.X 1) = (pathComplex D).d 1 0 (-(pathContractH D 0 p.2)) + p.2
            rw [pathComplex_d]
            change (0 : D.X 1) = -p.2 + p.2; simp
        · have hd1 : dNext (i + 1) (fun i j =>
              if h : i + 1 = j then
                prodPathHomotopyStep C D i ≫ eqToHom (by subst h; rfl)
              else 0) =
              (prodComplex C (pathComplex D)).d (i + 1) i ≫ prodPathHomotopyStep C D i := by
            rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i by simp)]
            simp
          have hp1 : prevD (i + 1) (fun i j =>
              if h : i + 1 = j then
                prodPathHomotopyStep C D i ≫ eqToHom (by subst h; rfl)
              else 0) =
              prodPathHomotopyStep C D (i + 1) ≫
                (prodComplex C (pathComplex D)).d (i + 2) (i + 1) := by
            rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 2) (i + 1) by simp)]
            simp
          rw [hd1, hp1, prodComplex_d, prodComplex_d]
          rcases i with _ | i
          · ext p
            apply Prod.ext
            · change p.1 = (0 + C.d 2 1 0) + p.1; simp
            · change (0 : D.X 1 × D.X 2) =
                ((prodPathHomotopyStep C D 0 (prodComplexD C (pathComplex D) 0 p)).2 +
                  (prodComplexD C (pathComplex D) 1 (prodPathHomotopyStep C D 1 p)).2) + p.2
              apply Prod.ext
              · change (0 : D.X 1) = (-p.2.1 + 0) + p.2.1; simp
              · change (0 : D.X 2) = (-0 + -p.2.2) + p.2.2; simp
          · ext p
            apply Prod.ext
            · change p.1 = (0 + C.d (i + 3) (i + 2) 0) + p.1; simp
            · change (0 : D.X (i + 2) × D.X (i + 3)) =
                ((prodPathHomotopyStep C D (i + 1)
                    (prodComplexD C (pathComplex D) (i + 1) p)).2 +
                  (prodComplexD C (pathComplex D) (i + 2)
                    (prodPathHomotopyStep C D (i + 2) p)).2) + p.2
              simp only [prodComplexD, prodPathHomotopyStep, pathComplex_d,
                AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              apply Prod.ext
              · change (0 : D.X (i + 2)) = (-p.2.1 + 0) + p.2.1; simp
              · change (0 : D.X (i + 3)) = (-0 + -p.2.2) + p.2.2; simp }

private lemma quasiIso_of_homotopyEquiv_ab {K L : ChainComplex AddCommGrpCat.{v} ℕ}
    (e : HomotopyEquiv K L) : QuasiIso e.hom := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨HomologicalComplex.homologyMap e.inv i, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp,
      e.homotopyHomInvId.homologyMap_eq i, HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp,
      e.homotopyInvHomId.homologyMap_eq i, HomologicalComplex.homologyMap_id]

theorem quasiIso_prodPathInl (C D : ChainComplex AddCommGrpCat.{v} ℕ) :
    QuasiIso (prodComplexInl C (pathComplex D)) :=
  quasiIso_of_homotopyEquiv_ab (prodPathHomotopyEquiv C D)

theorem quasiIso_prodPathFst (C D : ChainComplex AddCommGrpCat.{v} ℕ) :
    QuasiIso (prodComplexFst C (pathComplex D)) :=
  quasiIso_of_homotopyEquiv_ab (prodPathHomotopyEquiv C D).symm

/-- For any `QuasiIso g : C ⟶ D` of nonnegative chain complexes of abelian groups, the map
`[g, pathProj D] : C ⊕ Path(D) ⟶ D` is surjective in every degree (including degree `0`, by
surjectivity on `H_0` and lifting boundaries). -/
theorem surjective_prodComplexDesc_pathProj {C D : ChainComplex AddCommGrpCat.{v} ℕ}
    (g : C ⟶ D) [QuasiIso g] (n : ℕ) :
    Function.Surjective ((prodComplexDesc g (pathProj D)).f n) := by
  rcases n with _ | n
  · intro d
    let S_C := C.sc' 1 0 0
    let S_D := D.sc' 1 0 0
    let φ : S_C ⟶ S_D := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{v}
      (ComplexShape.down ℕ) 1 0 0).map g
    have hD0 : S_D.g = 0 := D.shape 0 0 (by simp)
    have : ShortComplex.QuasiIso φ :=
      (quasiIsoAt_iff' g 1 0 0 (by simp) (by simp)).1 (inferInstance : QuasiIsoAt g 0)
    have hsurj : Function.Surjective
        (S_C.abHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S_D.abHomologyIso.hom) :=
      (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
    let dKer : AddMonoidHom.ker S_D.g.hom := ⟨d, by rw [hD0]; rfl⟩
    obtain ⟨q, hq⟩ := hsurj (QuotientAddGroup.mk dKer)
    obtain ⟨cKer, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [abHomologyIso_map_apply φ cKer] at hq
    let gcKer : AddMonoidHom.ker S_D.g.hom := ⟨φ.τ₂ cKer.1, by rw [hD0]; rfl⟩
    have hdiff : dKer - gcKer ∈ S_D.abToCycles.range := by
      have hq' := QuotientAddGroup.eq.1 hq
      change -gcKer + dKer ∈ S_D.abToCycles.range at hq'
      rwa [neg_add_eq_sub] at hq'
    obtain ⟨y, hy⟩ := hdiff
    have hy' : D.d 1 0 y = d - g.f 0 cKer.1 := congrArg Subtype.val hy
    refine ⟨(cKer.1, y), ?_⟩
    change g.f 0 cKer.1 + D.d 1 0 y = d
    rw [hy', add_sub_cancel]
  · intro d
    refine ⟨(0, (d, 0)), ?_⟩
    change g.f (n + 1) 0 + (d + D.d (n + 2) (n + 1) 0) = d
    simp

end PathComplex

section DiagramChase

/-- Elementary diagram chase for a degreewise-surjective quasi-isomorphism `p : C ⟶ D` of
nonnegative chain complexes of abelian groups: every `n`-cycle of `C` lying in `ker(p_n)` is the
boundary of an `(n+1)`-chain of `C` lying in `ker(p_{n+1})`. -/
theorem exists_kernel_boundary_of_surjective_quasiIso
    {C D : ChainComplex AddCommGrpCat.{v} ℕ} (p : C ⟶ D) [QuasiIso p]
    (hsurj : ∀ n, Function.Surjective (p.f n)) (n : ℕ) (z : C.X n)
    (hpz : p.f n z = 0)
    (hdz : ∀ (k : ℕ), k + 1 = n → C.d n k z = 0) :
    ∃ w : C.X (n + 1), p.f (n + 1) w = 0 ∧ C.d (n + 1) n w = z := by
  let prevIdx : ℕ := n - 1
  let S_C := C.sc' (n + 1) n prevIdx
  let S_D := D.sc' (n + 1) n prevIdx
  let φ : S_C ⟶ S_D := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{v}
    (ComplexShape.down ℕ) (n + 1) n prevIdx).map p
  have hdz_sc : S_C.g z = 0 := by
    change C.d n prevIdx z = 0
    rcases n with _ | m
    · rw [C.shape 0 0 (by simp)]; rfl
    · exact hdz m rfl
  have : ShortComplex.QuasiIso φ := by
    have : QuasiIsoAt p n := inferInstance
    rcases n with _ | m
    · exact (quasiIsoAt_iff' p 1 0 0 (by simp) (by simp)).1 this
    · exact (quasiIsoAt_iff' p (m + 2) (m + 1) m (by simp) (by simp)).1 this
  have hinj : Function.Injective
      (S_C.abHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S_D.abHomologyIso.hom) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  let zKer : AddMonoidHom.ker S_C.g.hom := ⟨z, hdz_sc⟩
  have hz0 : QuotientAddGroup.mk (s := S_C.abToCycles.range) zKer = 0 := by
    apply hinj
    rw [map_zero, abHomologyIso_map_apply φ zKer]
    have hmk : (⟨φ.τ₂ zKer.1, by
      change S_D.g (φ.τ₂ zKer.1) = 0
      have hcomm := ConcreteCategory.congr_hom φ.comm₂₃ zKer.1
      change S_D.g (φ.τ₂ zKer.1) = φ.τ₃ (S_C.g zKer.1) at hcomm
      rw [hcomm, zKer.2, map_zero]⟩ : AddMonoidHom.ker S_D.g.hom) = 0 := Subtype.ext hpz
    rw [hmk, QuotientAddGroup.mk_zero]
  obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff _).1 hz0
  let u' : C.X (n + 1) := u
  have hdu : C.d (n + 1) n u' = z := congrArg Subtype.val hu
  -- Step 2: p_{n+1}(u') is a cycle in degree n + 1 of D; lift its homology class along H_{n+1}(p).
  let S_C1 := C.sc' (n + 2) (n + 1) n
  let S_D1 := D.sc' (n + 2) (n + 1) n
  let φ1 : S_C1 ⟶ S_D1 := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{v}
    (ComplexShape.down ℕ) (n + 2) (n + 1) n).map p
  have : ShortComplex.QuasiIso φ1 :=
    (quasiIsoAt_iff' p (n + 2) (n + 1) n (by simp) (by simp)).1 (inferInstance : QuasiIsoAt p (n + 1))
  have hsurj1 : Function.Surjective
      (S_C1.abHomologyIso.inv ≫ ShortComplex.homologyMap φ1 ≫ S_D1.abHomologyIso.hom) :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  have hpu_cyc : S_D1.g (p.f (n + 1) u') = 0 := by
    change D.d (n + 1) n (p.f (n + 1) u') = 0
    have hcomm := ConcreteCategory.congr_hom (p.comm (n + 1) n) u'
    change D.d (n + 1) n (p.f (n + 1) u') = p.f n (C.d (n + 1) n u') at hcomm
    rw [hcomm, hdu, hpz]
  let puKer : AddMonoidHom.ker S_D1.g.hom := ⟨p.f (n + 1) u', hpu_cyc⟩
  obtain ⟨q1, hq1⟩ := hsurj1 (QuotientAddGroup.mk puKer)
  obtain ⟨vKer, rfl⟩ := QuotientAddGroup.mk_surjective q1
  rw [abHomologyIso_map_apply φ1 vKer] at hq1
  let v' : C.X (n + 1) := vKer.1
  let pvKer : AddMonoidHom.ker S_D1.g.hom := ⟨φ1.τ₂ vKer.1, by
    change D.d (n + 1) n (p.f (n + 1) v') = 0
    have hcomm := ConcreteCategory.congr_hom (p.comm (n + 1) n) v'
    change D.d (n + 1) n (p.f (n + 1) v') = p.f n (C.d (n + 1) n v') at hcomm
    rw [hcomm]
    have hv : C.d (n + 1) n v' = 0 := vKer.2
    rw [hv, map_zero]⟩
  have hdiff1 : puKer - pvKer ∈ S_D1.abToCycles.range := by
    have hq1' := QuotientAddGroup.eq.1 hq1
    change -pvKer + puKer ∈ S_D1.abToCycles.range at hq1'
    rwa [neg_add_eq_sub] at hq1'
  obtain ⟨y, hy⟩ := hdiff1
  have hy' : D.d (n + 2) (n + 1) y = p.f (n + 1) u' - p.f (n + 1) v' :=
    congrArg Subtype.val hy
  obtain ⟨x, hx⟩ := hsurj (n + 2) y
  refine ⟨u' - v' - C.d (n + 2) (n + 1) x, ?_, ?_⟩
  · have hcomm2 := ConcreteCategory.congr_hom (p.comm (n + 2) (n + 1)) x
    change D.d (n + 2) (n + 1) (p.f (n + 2) x) = p.f (n + 1) (C.d (n + 2) (n + 1) x) at hcomm2
    rw [map_sub, map_sub, ← hcomm2, hx, hy', sub_self]
  · have hd2 : C.d (n + 1) n (C.d (n + 2) (n + 1) x) = 0 :=
      ConcreteCategory.congr_hom (C.d_comp_d (n + 2) (n + 1) n) x
    have hv : C.d (n + 1) n v' = 0 := vKer.2
    rw [map_sub, map_sub, hdu, hv, hd2, sub_zero, sub_zero]

end DiagramChase

section BoundaryLifting

private lemma moore_incl_d {X : SimplicialObject AddCommGrpCat.{v}} (n : ℕ) :
    ((normalizedMooreComplex AddCommGrpCat.{v}).obj X).d (n + 1) n ≫ (objX X n).arrow =
      (objX X (n + 1)).arrow ≫ X.δ 0 := by
  rw [normalizedMooreComplex_objD]
  rcases n with _ | n
  · have : IsIso (objX X 0).arrow :=
      show IsIso (⊤ : Subobject (X _⦋0⦌)).arrow from inferInstance
    change ((objX X 1).arrow ≫ X.δ 0 ≫ inv (objX X 0).arrow) ≫ (objX X 0).arrow = _
    simp
  · simp only [objD]
    exact Subobject.factorThru_arrow _ _ _

private lemma moore_incl_δ_succ {X : SimplicialObject AddCommGrpCat.{v}} (n : ℕ)
    (i : Fin (n + 1)) :
    (objX X (n + 1)).arrow ≫ X.δ i.succ = 0 := by
  apply (kernelSubobject_factors_iff _ _).1
  exact Subobject.finset_inf_arrow_factors Finset.univ
    (fun k : Fin (n + 1) => kernelSubobject (X.δ k.succ)) i (by simp)

private lemma moore_map_f_incl {X Y : SimplicialObject AddCommGrpCat.{v}} (p : X ⟶ Y) (n : ℕ) :
    ((normalizedMooreComplex AddCommGrpCat.{v}).map p).f n ≫ (objX Y n).arrow =
      (objX X n).arrow ≫ p.app (op ⦋n⦌) := by
  simp only [normalizedMooreComplex_map, NormalizedMooreComplex.map_f]
  exact Subobject.factorThru_arrow _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a face-vanishing kernel simplex of a degreewise-surjective normalized quasi-isomorphism
of simplicial abelian groups to a simplex with all positive faces zero and `0`-th face equal to
the given simplex. -/
private theorem exists_moore_filler {X Y : SimplicialObject AddCommGrpCat.{v}} (p : X ⟶ Y)
    [QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map p)]
    (hsurj : ∀ d, Function.Surjective (p.app d)) (n : ℕ) (z : X _⦋n⦌)
    (hpz : p.app (op ⦋n⦌) z = 0)
    (hδz : ∀ (k : ℕ) (hk : k + 1 = n) (i : Fin (k + 2)), X.δ i (hk ▸ z) = 0) :
    ∃ w : X _⦋n + 1⦌, p.app (op ⦋n + 1⦌) w = 0 ∧
      (∀ i : Fin (n + 1), X.δ i.succ w = 0) ∧ X.δ 0 w = z := by
  have hEpiP : Epi p := by
    have : ∀ d, Epi (p.app d) := fun d => (AddCommGrpCat.epi_iff_surjective (p.app d)).2 (hsurj d)
    exact NatTrans.epi_of_epi_app p
  have hEpiN : Epi ((normalizedMooreComplex AddCommGrpCat.{v}).map p) :=
    (Abelian.DoldKan.equivalence (A := AddCommGrpCat.{v})).functor.map_epi p
  have hsurjN : ∀ m, Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{v}).map p).f m) := by
    intro m
    have : Epi (((normalizedMooreComplex AddCommGrpCat.{v}).map p).f m) :=
      (HomologicalComplex.eval AddCommGrpCat.{v} (ComplexShape.down ℕ) m).map_epi
        ((normalizedMooreComplex AddCommGrpCat.{v}).map p)
    exact (AddCommGrpCat.epi_iff_surjective _).1 this
  have hz_mem : ∃ zN : ((normalizedMooreComplex AddCommGrpCat.{v}).obj X).X n,
      (objX X n).arrow zN = z := by
    rcases n with _ | k
    · have : IsIso (objX X 0).arrow :=
        show IsIso (⊤ : Subobject (X _⦋0⦌)).arrow from inferInstance
      exact ⟨(inv (objX X 0).arrow) z, by
        rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]
        rfl⟩
    · let zHom : AddCommGrpCat.of (ULift.{v} ℤ) ⟶ X _⦋k + 1⦌ :=
        AddCommGrpCat.ofHom
          { toFun := fun t => t.down • z
            map_zero' := by simp
            map_add' := fun a b => by simp [add_zsmul] }
      have hfac : (objX X (k + 1)).Factors zHom := by
        rw [objX_add_one, Subobject.finset_inf_factors]
        intro i _
        apply kernelSubobject_factors
        ext ⟨t⟩
        change X.δ i.succ (t • z) = 0
        rw [map_zsmul, hδz k rfl i.succ, smul_zero]
      let l := (objX X (k + 1)).factorThru zHom hfac
      refine ⟨l (ULift.up 1), ?_⟩
      have hl := ConcreteCategory.congr_hom ((objX X (k + 1)).factorThru_arrow zHom hfac)
        (ULift.up 1)
      change (objX X (k + 1)).arrow (l (ULift.up 1)) = (1 : ℤ) • z at hl
      simpa using hl
  obtain ⟨zN, hzN⟩ := hz_mem
  have hpzN : ((normalizedMooreComplex AddCommGrpCat.{v}).map p).f n zN = 0 := by
    have hmono : Mono (objX Y n).arrow := inferInstance
    apply (AddCommGrpCat.mono_iff_injective (objX Y n).arrow).1 hmono
    have h := ConcreteCategory.congr_hom (moore_map_f_incl p n) zN
    change (objX Y n).arrow (((normalizedMooreComplex AddCommGrpCat.{v}).map p).f n zN) =
      p.app (op ⦋n⦌) ((objX X n).arrow zN) at h
    rw [h, hzN, hpz, map_zero]
  have hdzN : ∀ (k : ℕ) (hk : k + 1 = n),
      ((normalizedMooreComplex AddCommGrpCat.{v}).obj X).d n k zN = 0 := by
    rintro k rfl
    have hmono : Mono (objX X k).arrow := inferInstance
    apply (AddCommGrpCat.mono_iff_injective (objX X k).arrow).1 hmono
    have h := ConcreteCategory.congr_hom (moore_incl_d (X := X) k) zN
    change (objX X k).arrow (((normalizedMooreComplex AddCommGrpCat.{v}).obj X).d (k + 1) k zN) =
      X.δ 0 ((objX X (k + 1)).arrow zN) at h
    rw [h, hzN, hδz k rfl 0, map_zero]
  obtain ⟨wN, hpwN, hdwN⟩ := exists_kernel_boundary_of_surjective_quasiIso
    ((normalizedMooreComplex AddCommGrpCat.{v}).map p) hsurjN n zN hpzN hdzN
  refine ⟨(objX X (n + 1)).arrow wN, ?_, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (moore_map_f_incl p (n + 1)) wN
    change (objX Y (n + 1)).arrow (((normalizedMooreComplex AddCommGrpCat.{v}).map p).f (n + 1) wN) =
      p.app (op ⦋n + 1⦌) ((objX X (n + 1)).arrow wN) at h
    rw [← h, hpwN, map_zero]
  · intro i
    have h := ConcreteCategory.congr_hom (moore_incl_δ_succ (X := X) n i) wN
    change X.δ i.succ ((objX X (n + 1)).arrow wN) = 0 at h
    exact h
  · have h := ConcreteCategory.congr_hom (moore_incl_d (X := X) n) wN
    change (objX X n).arrow (((normalizedMooreComplex AddCommGrpCat.{v}).obj X).d (n + 1) n wN) =
      X.δ 0 ((objX X (n + 1)).arrow wN) at h
    rw [← h, hdwN, hzN]

/-- A degreewise-surjective normalized quasi-isomorphism of simplicial abelian groups has the right
lifting property against every monomorphism of simplicial sets (hence is a trivial Kan fibration
and a geometric weak equivalence). -/
theorem rlp_monomorphisms_of_surjective_quasiIso
    {X₀ Y₀ : SimplicialObject AddCommGrpCat.{v}} (p : X₀ ⟶ Y₀)
    [QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map p)]
    (hsurj : ∀ d, Function.Surjective (p.app d)) :
    (monomorphisms SSet.{v}).rlp (forgetSimplicialAbMap p) := by
  let fp := forgetSimplicialAbMap p
  let : ∀ d, AddGroup ((forgetSimplicialAb X₀).obj d) := fun d => inferInstanceAs (AddGroup (X₀.obj d))
  let : ∀ d, AddGroup ((forgetSimplicialAb Y₀).obj d) := fun d => inferInstanceAs (AddGroup (Y₀.obj d))
  have hX : ∀ {m n} (f : m ⟶ n) (a b : (forgetSimplicialAb X₀).obj m),
      (forgetSimplicialAb X₀).map f (a + b) =
        (forgetSimplicialAb X₀).map f a + (forgetSimplicialAb X₀).map f b :=
    fun f a b => map_add (X₀.map f).hom a b
  have hfib : Fibration fp :=
    SSet.fibration_of_surjective_of_map_add hX fp (fun n a b => map_add (p.app n).hom a b) hsurj
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.I] at hi
  rcases hi with ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  rcases n with _ | m
  · obtain ⟨w, hw⟩ := hsurj (op ⦋0⦌) (SSet.yonedaEquiv b)
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm w, fac_left := boundary.hom_ext₀, fac_right := ?_ }⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  · have hle : (horn.{v} (m + 1) 0 : (Δ[m + 1] : SSet.{v}).Subcomplex) ≤ boundary (m + 1) := by
      rw [horn_eq_iSup, boundary_eq_iSup]
      refine iSup_le fun j =>
        le_iSup (fun i : Fin (m + 2) => stdSimplex.face ({i}ᶜ : Finset (Fin (m + 2)))) j.1
    let incl : (Λ[m + 1, 0] : SSet.{v}) ⟶ (∂Δ[m + 1] : SSet.{v}) := Subcomplex.homOfLE hle
    have hincl_ι : incl ≫ (boundary (m + 1)).ι = (horn (m + 1) 0).ι := rfl
    have hsq : CommSq (incl ≫ t) (horn (m + 1) 0).ι fp b := ⟨by
      rw [Category.assoc, sq.w, ← Category.assoc, hincl_ι]⟩
    have hJ : SSet.modelCategoryQuillen.J (horn (m + 1) 0).ι := by
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
      exact ⟨m, ⟨0⟩⟩
    have : HasLiftingProperty (horn (m + 1) 0).ι fp :=
      (SSet.modelCategoryQuillen.fibration_iff fp).1 hfib _ hJ
    obtain ⟨⟨lift0⟩⟩ := HasLiftingProperty.sq_hasLift hsq
    let u : X₀ _⦋m + 1⦌ := SSet.yonedaEquiv lift0.l
    have hpu : p.app (op ⦋m + 1⦌) u = SSet.yonedaEquiv b := by
      have := congrArg SSet.yonedaEquiv lift0.fac_right
      rw [SSet.yonedaEquiv_comp] at this
      exact this
    have hu_face : ∀ i : Fin (m + 1), X₀.δ i.succ u = SSet.yonedaEquiv (boundary.ι i.succ ≫ t) := by
      intro i
      have hfac := congrArg (fun f => SSet.yonedaEquiv (horn.ι (0 : Fin (m + 2)) i.succ (Fin.succ_ne_zero i) ≫ f))
        lift0.fac_left
      rw [← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp] at hfac
      have hcomp : horn.ι (0 : Fin (m + 2)) i.succ (Fin.succ_ne_zero i) ≫ incl =
          boundary.ι i.succ := by
        apply (cancel_mono (boundary (m + 1)).ι).1
        rw [Category.assoc, hincl_ι, horn.ι_ι, boundary.ι_ι]
      rw [← Category.assoc, hcomp] at hfac
      exact hfac
    let t0 : X₀ _⦋m⦌ := SSet.yonedaEquiv (boundary.ι 0 ≫ t)
    let z : X₀ _⦋m⦌ := t0 - X₀.δ 0 u
    have hpz : p.app (op ⦋m⦌) z = 0 := by
      change p.app (op ⦋m⦌) (t0 - X₀.δ 0 u) = 0
      rw [map_sub]
      have h1 : p.app (op ⦋m⦌) t0 = Y₀.δ 0 (SSet.yonedaEquiv b) := by
        change (fp.app (op ⦋m⦌)) (SSet.yonedaEquiv (boundary.ι 0 ≫ t)) =
          (forgetSimplicialAb Y₀).δ 0 (SSet.yonedaEquiv b)
        rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, ← Category.assoc, boundary.ι_ι,
          stdSimplex.yonedaEquiv_δ_comp]
      have h2 : p.app (op ⦋m⦌) (X₀.δ 0 u) = Y₀.δ 0 (SSet.yonedaEquiv b) := by
        rw [← hpu]
        exact ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (0 : Fin (m + 2))).op) u
      rw [h1, h2, sub_self]
    have hδz : ∀ (k : ℕ) (hk : k + 1 = m) (i : Fin (k + 2)), X₀.δ i (hk ▸ z) = 0 := by
      rintro k rfl i
      change X₀.δ i (t0 - X₀.δ 0 u) = 0
      rw [map_sub]
      have h1 : X₀.δ i t0 = X₀.δ 0 (SSet.yonedaEquiv (boundary.ι i.succ ≫ t)) := by
        change (forgetSimplicialAb X₀).δ i (SSet.yonedaEquiv (boundary.ι 0 ≫ t)) =
          (forgetSimplicialAb X₀).δ 0 (SSet.yonedaEquiv (boundary.ι i.succ ≫ t))
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
        congr 1
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply (cancel_mono (boundary (k + 2)).ι).1
        rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
        change stdSimplex.map (SimplexCategory.δ i) ≫ stdSimplex.map (SimplexCategory.δ 0) =
          stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ i.succ)
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1
        exact (SimplexCategory.δ_comp_δ (Fin.zero_le i)).symm
      have h2 : X₀.δ i (X₀.δ 0 u) = X₀.δ 0 (X₀.δ i.succ u) :=
        ConcreteCategory.congr_hom (X₀.δ_comp_δ (Fin.zero_le i)).symm u
      rw [h1, h2, hu_face i, sub_self]
    obtain ⟨w, hpw, hw_succ, hw0⟩ := exists_moore_filler p hsurj m z hpz hδz
    let l : Δ[m + 1] ⟶ forgetSimplicialAb X₀ :=
      SSet.yonedaEquiv.symm ((u + w : X₀ _⦋m + 1⦌) : (forgetSimplicialAb X₀) _⦋m + 1⦌)
    have hl : (SSet.yonedaEquiv l : X₀ _⦋m + 1⦌) = u + w := by
      dsimp only [l]
      exact SSet.yonedaEquiv.apply_symm_apply _
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply boundary.hom_ext
      intro j
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp]
      change X₀.δ j (SSet.yonedaEquiv l) = SSet.yonedaEquiv (boundary.ι j ≫ t)
      rw [hl, map_add]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rw [hw0]
        change X₀.δ 0 u + (t0 - X₀.δ 0 u) = t0
        abel
      · rw [hw_succ i, add_zero, hu_face i]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change p.app (op ⦋m + 1⦌) (SSet.yonedaEquiv l) = SSet.yonedaEquiv b
      rw [hl, map_add, hpu, hpw, add_zero]

/-- Any degreewise-surjective normalized quasi-isomorphism of simplicial abelian groups is a
simplicial geometric weak equivalence. -/
theorem geometric_of_surjective_quasiIso
    {X Y : SimplicialObject AddCommGrpCat.{v}} (p : X ⟶ Y)
    [QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map p)]
    (hsurj : ∀ d, Function.Surjective (p.app d)) :
    simplicialGeometricWeakEquivalences (forgetSimplicialAbMap p) := by
  let : ∀ d, AddGroup ((forgetSimplicialAb X).obj d) := fun d => inferInstanceAs (AddGroup (X.obj d))
  let : ∀ d, AddGroup ((forgetSimplicialAb Y).obj d) := fun d => inferInstanceAs (AddGroup (Y.obj d))
  have hX : ∀ {m n} (f : m ⟶ n) (a b : (forgetSimplicialAb X).obj m),
      (forgetSimplicialAb X).map f (a + b) =
        (forgetSimplicialAb X).map f a + (forgetSimplicialAb X).map f b :=
    fun f a b => map_add (X.map f).hom a b
  have : Fibration (forgetSimplicialAbMap p) :=
    SSet.fibration_of_surjective_of_map_add hX (forgetSimplicialAbMap p)
      (fun n a b => map_add (p.app n).hom a b) hsurj
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
    (rlp_monomorphisms_of_surjective_quasiIso p hsurj)

set_option backward.isDefEq.respectTransparency false in
/-- Denormalizing any degreewise-surjective quasi-isomorphism of nonnegative chain complexes of
abelian groups yields a simplicial geometric weak equivalence. -/
theorem geometric_of_gamma_surjective_quasiIso
    {C D : ChainComplex AddCommGrpCat.{v} ℕ} (q : C ⟶ D) [QuasiIso q]
    (hsurj : ∀ n, Function.Surjective (q.f n)) :
    simplicialGeometricWeakEquivalences
      (forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q)) := by
  have hEpiQ : Epi q :=
    HomologicalComplex.epi_of_epi_f q fun n =>
      (AddCommGrpCat.epi_iff_surjective (q.f n)).2 (hsurj n)
  have hEpiG : Epi ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q) :=
    (Abelian.DoldKan.equivalence (A := AddCommGrpCat.{v})).inverse.map_epi q
  have hsurjG : ∀ d, Function.Surjective
      (((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q).app d) := fun d => by
    have : Epi (((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q).app d) :=
      ((evaluation SimplexCategoryᵒᵖ AddCommGrpCat.{v}).obj d).map_epi
        ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q)
    exact (AddCommGrpCat.epi_iff_surjective _).1 this
  have hQNG : QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map
      ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q)) := by
    let e := (Abelian.DoldKan.equivalence (A := AddCommGrpCat.{v})).counitIso
    have hnat : (normalizedMooreComplex AddCommGrpCat.{v}).map
        ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q) ≫ e.hom.app D =
        e.hom.app C ≫ q := e.hom.naturality q
    exact (quasiIso_iff_comp_right
      ((normalizedMooreComplex AddCommGrpCat.{v}).map
        ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map q))
      (e.hom.app D)).1 (by rw [hnat]; infer_instance)
  exact geometric_of_surjective_quasiIso _ hsurjG

set_option backward.isDefEq.respectTransparency false in
/-- **Normalized quasi-isomorphisms of simplicial abelian groups are geometric weak equivalences**
(with no degreewise-epimorphism hypothesis). Adapted from `@u9lyfish`'s path-object argument on
Hub `#4077#issuecomment-8131960924`. -/
theorem geometric_of_quasiIso {X Y : SimplicialObject AddCommGrpCat.{v}} (f : X ⟶ Y)
    [QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map f)] :
    simplicialGeometricWeakEquivalences (forgetSimplicialAbMap f) := by
  let NX := (normalizedMooreComplex AddCommGrpCat.{v}).obj X
  let NY := (normalizedMooreComplex AddCommGrpCat.{v}).obj Y
  let g : NX ⟶ NY := (normalizedMooreComplex AddCommGrpCat.{v}).map f
  let inl := prodComplexInl NX (pathComplex NY)
  let fst := prodComplexFst NX (pathComplex NY)
  let desc := prodComplexDesc g (pathProj NY)
  have hQinl : QuasiIso inl := quasiIso_prodPathInl NX NY
  have hQfst : QuasiIso fst := quasiIso_prodPathFst NX NY
  have hQdesc : QuasiIso desc := by
    have hfac : inl ≫ desc = g := prodComplexInl_comp_desc g (pathProj NY)
    exact (quasiIso_iff_comp_left inl desc).1 (by rw [hfac]; infer_instance)
  have hWfst : simplicialGeometricWeakEquivalences
      (forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map fst)) :=
    geometric_of_gamma_surjective_quasiIso fst (fun n c => ⟨(c, 0), rfl⟩)
  have hWdesc : simplicialGeometricWeakEquivalences
      (forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map desc)) :=
    geometric_of_gamma_surjective_quasiIso desc (surjective_prodComplexDesc_pathProj g)
  have hWinl : simplicialGeometricWeakEquivalences
      (forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map inl)) := by
    apply simplicialGeometricWeakEquivalences.of_postcomp _
      (forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map fst)) hWfst
    have hcomp : forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map inl) ≫
        forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map fst) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        prodComplexInl_comp_fst, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rw [hcomp]
    exact simplicialGeometricWeakEquivalences.id_mem _
  have hWg : simplicialGeometricWeakEquivalences
      (forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map g)) := by
    have hcomp : forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map g) =
        forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map inl) ≫
          forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map desc) := by
      rw [← Functor.map_comp, ← Functor.map_comp, prodComplexInl_comp_desc]
    rw [hcomp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hWinl hWdesc
  let u := (Abelian.DoldKan.equivalence (A := AddCommGrpCat.{v})).unitIso
  have hnat : forgetSimplicialAbMap f ≫ forgetSimplicialAbMap (u.hom.app Y) =
      forgetSimplicialAbMap (u.hom.app X) ≫
        forgetSimplicialAbMap ((Abelian.DoldKan.Γ (A := AddCommGrpCat.{v})).map g) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg forgetSimplicialAbMap (u.hom.naturality f)
  have huX : simplicialGeometricWeakEquivalences (forgetSimplicialAbMap (u.hom.app X)) :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have huY : simplicialGeometricWeakEquivalences (forgetSimplicialAbMap (u.hom.app Y)) :=
    simplicialGeometricWeakEquivalences.of_isIso _
  apply simplicialGeometricWeakEquivalences.of_postcomp _ _ huY
  rw [hnat]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ huX hWg

end BoundaryLifting

end AbelianGroupDoldKan

/-! ### 2. Čech component-image criterion and projectivity equivalence -/

section DiscreteAndCech

/-- The discrete (constant) simplicial set on a type `S`. -/
abbrev discreteSSet (S : Type v) : SSet.{v} :=
  (Functor.const SimplexCategoryᵒᵖ).obj S

/-- The map of discrete simplicial sets induced by a function `φ : S → T`. -/
def discreteSSetMap {S T : Type v} (φ : S → T) : discreteSSet S ⟶ discreteSSet T where
  app _ := ↾φ

theorem simplicialGeometricWeakEquivalences_discreteSSetMap_iff {S T : Type v} (φ : S → T) :
    simplicialGeometricWeakEquivalences (discreteSSetMap φ) ↔ Function.Bijective φ := by
  constructor
  · intro h
    have hbij : Function.Bijective (mapπ₀ (discreteSSetMap φ)) :=
      (isIso_iff_bijective (π₀Functor.map (discreteSSetMap φ))).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
    have hcomp : (π₀DiscreteKanEquiv T ∘ mapπ₀ (discreteSSetMap φ)) ∘
        (π₀DiscreteKanEquiv S).symm = φ := by
      funext s
      rfl
    rw [← hcomp]
    exact ((π₀DiscreteKanEquiv T).bijective.comp hbij).comp (π₀DiscreteKanEquiv S).symm.bijective
  · intro h
    let e : S ≃ T := Equiv.ofBijective φ h
    let iso : discreteSSet S ≅ discreteSSet T :=
      { hom := discreteSSetMap φ
        inv := discreteSSetMap e.symm
        hom_inv_id := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
          exact e.symm_apply_apply s
        inv_hom_id := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
          exact e.apply_symm_apply t }
    have : IsIso (discreteSSetMap φ) := ⟨iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-- The Čech nerve of a function `u : α → β` in `Type v`: its `n`-simplices are `(n+1)`-tuples in
`α` with equal images under `u`. -/
abbrev cechPairNerve {α β : Type v} (u : α → β) : SSet.{v} where
  obj d := { x : Fin (d.unop.len + 1) → α // ∀ i j, u (x i) = u (x j) }
  map {d e} θ := ↾fun x => ⟨fun i => x.1 (θ.unop.toOrderHom i), fun i j => x.2 _ _⟩
  map_id d := by
    apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp θ η := by
    apply ConcreteCategory.hom_ext; intro x; rfl

/-- Projection from `cechPairNerve u` to the discrete simplicial set on `Set.range u`. -/
def cechPairRangeProj {α β : Type v} (u : α → β) :
    cechPairNerve u ⟶ discreteSSet (Set.range u) where
  app _ := ↾fun x => ⟨u (x.1 0), x.1 0, rfl⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro x
    exact Subtype.ext (x.2 _ 0)

/-- Augmentation from `cechPairNerve u` to the discrete simplicial set on `β`. -/
def cechPairAug {α β : Type v} (u : α → β) :
    cechPairNerve u ⟶ discreteSSet β where
  app _ := ↾fun x => u (x.1 0)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro x
    exact x.2 _ 0

theorem cechPairAug_eq_comp {α β : Type v} (u : α → β) :
    cechPairAug u = cechPairRangeProj u ≫ discreteSSetMap Subtype.val := rfl

/-- The projection `cechPairRangeProj u : cechPairNerve u ⟶ discreteSSet (Set.range u)` is a
trivial Kan fibration (every fiber over a point in the image is a nonempty indiscrete simplex). -/
theorem rlp_monomorphisms_cechPairRangeProj {α β : Type v} (u : α → β) :
    (monomorphisms SSet.{v}).rlp (cechPairRangeProj u) := by
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.I] at hi
  rcases hi with ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  rcases n with _ | m
  · obtain ⟨x₀, hx₀⟩ := (SSet.yonedaEquiv b).2
    let l : Δ[0] ⟶ cechPairNerve u := SSet.yonedaEquiv.symm ⟨fun _ => x₀, fun _ _ => rfl⟩
    refine ⟨⟨{ l := l, fac_left := boundary.hom_ext₀, fac_right := ?_ }⟩⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change (cechPairRangeProj u).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)) =
      SSet.yonedaEquiv b
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hx₀
  · have hvert : ∀ j : Fin (m + 2), ∃ (k : Fin (m + 2)) (r : Fin (m + 1)), k.succAbove r = j := by
      intro j
      rcases eq_or_ne j 0 with rfl | hj0
      · exact ⟨Fin.last (m + 1), 0, by simp⟩
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj0
        exact ⟨0, r, hr⟩
    let vMap (j : Fin (m + 2)) : (Δ[0] : SSet.{v}) ⟶ (∂Δ[m + 1] : SSet.{v}) :=
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (hvert j).choose_spec.choose) ≫
        boundary.ι (hvert j).choose
    have hvMap_ι (j : Fin (m + 2)) :
        vMap j ≫ (boundary (m + 1)).ι =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j) := by
      dsimp only [vMap]
      rw [Category.assoc, boundary.ι_ι]
      change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ _) ≫
        stdSimplex.map (SimplexCategory.δ _) = _
      rw [← stdSimplex.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
      exact (hvert j).choose_spec.choose_spec
    let x : Fin (m + 2) → α := fun j => (SSet.yonedaEquiv (vMap j ≫ t)).1 0
    have hux : ∀ j : Fin (m + 2), u (x j) = (SSet.yonedaEquiv b).1 := by
      intro j
      have h : (SSet.yonedaEquiv (vMap j ≫ t ≫ cechPairRangeProj u)).1 =
          (SSet.yonedaEquiv (vMap j ≫ (boundary (m + 1)).ι ≫ b)).1 := by
        rw [sq.w]
      rw [← Category.assoc, SSet.yonedaEquiv_comp] at h
      rw [← Category.assoc, hvMap_ι] at h
      have hconst : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j) ≫ b) =
          SSet.yonedaEquiv b := by
        rw [← SSet.yonedaEquiv_naturality]
        rfl
      rw [hconst] at h
      exact h
    have hx_face : ∀ (k : Fin (m + 2)) (r : Fin (m + 1)),
        x (k.succAbove r) = (SSet.yonedaEquiv (boundary.ι k ≫ t)).1 r := by
      intro k r
      let j := k.succAbove r
      have h1 : vMap j ≫ (boundary (m + 1)).ι =
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ r) ≫ boundary.ι k) ≫
            (boundary (m + 1)).ι := by
        rw [hvMap_ι, Category.assoc, boundary.ι_ι]
        change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ r) ≫
            stdSimplex.map (SimplexCategory.δ k)
        rw [← stdSimplex.map_comp]
        congr 1
      have h2 : vMap j = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ r) ≫ boundary.ι k :=
        (cancel_mono (boundary (m + 1)).ι).1 h1
      change (SSet.yonedaEquiv (vMap j ≫ t)).1 0 = _
      rw [h2, Category.assoc, ← SSet.yonedaEquiv_naturality]
      rfl
    let l : Δ[m + 1] ⟶ cechPairNerve u :=
      SSet.yonedaEquiv.symm ⟨x, fun i j => (hux i).trans (hux j).symm⟩
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply boundary.hom_ext
      intro k
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp]
      change (cechPairNerve u).δ k (SSet.yonedaEquiv l) = SSet.yonedaEquiv (boundary.ι k ≫ t)
      have hl : SSet.yonedaEquiv l = ⟨x, fun i j => (hux i).trans (hux j).symm⟩ :=
        Equiv.apply_symm_apply SSet.yonedaEquiv _
      rw [hl]
      apply Subtype.ext
      funext r
      exact hx_face k r
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change (cechPairRangeProj u).app (op ⦋m + 1⦌) (SSet.yonedaEquiv l) = SSet.yonedaEquiv b
      have hl : SSet.yonedaEquiv l = ⟨x, fun i j => (hux i).trans (hux j).symm⟩ :=
        Equiv.apply_symm_apply SSet.yonedaEquiv _
      rw [hl]
      exact Subtype.ext (hux 0)

theorem simplicialGeometricWeakEquivalences_cechPairRangeProj {α β : Type v} (u : α → β) :
    simplicialGeometricWeakEquivalences (cechPairRangeProj u) := by
  have hrlp := rlp_monomorphisms_cechPairRangeProj u
  have : Fibration (cechPairRangeProj u) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hrlp)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hrlp

theorem simplicialGeometricWeakEquivalences_cechPairAug_iff {α β : Type v} (u : α → β) :
    simplicialGeometricWeakEquivalences (cechPairAug u) ↔ Function.Surjective u := by
  rw [cechPairAug_eq_comp]
  have hproj := simplicialGeometricWeakEquivalences_cechPairRangeProj u
  constructor
  · intro h
    have hsub : simplicialGeometricWeakEquivalences (discreteSSetMap (Subtype.val : Set.range u → β)) :=
      simplicialGeometricWeakEquivalences.of_precomp _ _ hproj h
    have hbij := (simplicialGeometricWeakEquivalences_discreteSSetMap_iff Subtype.val).1 hsub
    intro y
    obtain ⟨⟨y', hy'⟩, hy⟩ := hbij.2 y
    exact hy.symm ▸ hy'
  · intro hsurj
    have hbij : Function.Bijective (Subtype.val : Set.range u → β) :=
      ⟨Subtype.val_injective, fun y => let ⟨x, hx⟩ := hsurj y; ⟨⟨y, x, hx⟩, rfl⟩⟩
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hproj
      ((simplicialGeometricWeakEquivalences_discreteSSetMap_iff Subtype.val).2 hbij)

section AbelianCechComparison

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Natural isomorphism identifying `degreeHom P (const N)` with the discrete simplicial set on
`P ⟶ N`. -/
def degreeHomConstIso (P N : A) :
    degreeHom P ((Functor.const SimplexCategoryᵒᵖ).obj N) ≅ discreteSSet (P ⟶ N) where
  hom :=
    { app := fun _ => ↾id
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext; intro f
        exact Category.comp_id f }
  inv :=
    { app := fun _ => ↾id
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext; intro f
        exact (Category.comp_id f).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Canonical isomorphism identifying `degreeHom P ((Arrow.mk e).cechNerve)` with the set-theoretic
Čech nerve of `fun f : P ⟶ M => f ≫ e`. -/
def degreeHomCechIso (P : A) {M N : A} (e : M ⟶ N) :
    degreeHom P (Arrow.mk e).cechNerve ≅ cechPairNerve (fun f : P ⟶ M => f ≫ e) where
  hom :=
    { app := fun d => ↾fun g =>
        ⟨fun i => g ≫ AbelianCechMooreComplex.proj (Arrow.mk e) i, fun i j => by
          change (g ≫ AbelianCechMooreComplex.proj (Arrow.mk e) i) ≫ e =
            (g ≫ AbelianCechMooreComplex.proj (Arrow.mk e) j) ≫ e
          rw [Category.assoc, Category.assoc]
          exact congrArg (g ≫ ·)
            ((AbelianCechMooreComplex.proj_hom (Arrow.mk e) i).trans
              (AbelianCechMooreComplex.proj_hom (Arrow.mk e) j).symm)⟩
      naturality := fun d d' θ => by
        apply ConcreteCategory.hom_ext; intro g
        apply Subtype.ext; funext i
        change (g ≫ (Arrow.mk e).cechNerve.map θ) ≫
            AbelianCechMooreComplex.proj (Arrow.mk e) i =
          g ≫ AbelianCechMooreComplex.proj (Arrow.mk e) (θ.unop.toOrderHom i)
        rw [Category.assoc, AbelianCechMooreComplex.cechNerve_map_proj] }
  inv :=
    { app := fun d => ↾fun x =>
        WidePullback.lift (x.1 0 ≫ e) x.1 (fun i => x.2 i 0)
      naturality := fun d d' θ => by
        apply ConcreteCategory.hom_ext; intro x
        apply AbelianCechMooreComplex.hom_ext
        intro i
        change WidePullback.lift (x.1 (θ.unop.toOrderHom 0) ≫ e)
            (fun j => x.1 (θ.unop.toOrderHom j)) _ ≫
            AbelianCechMooreComplex.proj (Arrow.mk e) i =
          (WidePullback.lift (x.1 0 ≫ e) x.1 _ ≫ (Arrow.mk e).cechNerve.map θ) ≫
            AbelianCechMooreComplex.proj (Arrow.mk e) i
        rw [Category.assoc, AbelianCechMooreComplex.cechNerve_map_proj]
        simp [AbelianCechMooreComplex.proj] }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro g
    apply AbelianCechMooreComplex.hom_ext; intro i
    change WidePullback.lift _ _ _ ≫ AbelianCechMooreComplex.proj (Arrow.mk e) i =
      g ≫ AbelianCechMooreComplex.proj (Arrow.mk e) i
    simp [AbelianCechMooreComplex.proj]
    rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i
    change (WidePullback.lift (x.1 0 ≫ e) x.1 (fun j => x.2 j 0)) ≫
      AbelianCechMooreComplex.proj (Arrow.mk e) i = x.1 i
    simp [AbelianCechMooreComplex.proj]

set_option backward.isDefEq.respectTransparency false in
theorem degreeHomCechIso_aug (P : A) {M N : A} (e : M ⟶ N) :
    degreeHomMap P (Arrow.mk e).augmentedCechNerve.hom ≫ (degreeHomConstIso P N).hom =
      (degreeHomCechIso P e).hom ≫ cechPairAug (fun f : P ⟶ M => f ≫ e) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro g
  change g ≫ AbelianCechMooreComplex.base (Arrow.mk e) d.unop.len =
    (g ≫ AbelianCechMooreComplex.proj (Arrow.mk e) 0) ≫ e
  rw [Category.assoc]
  exact congrArg (g ≫ ·) (AbelianCechMooreComplex.proj_hom (Arrow.mk e) 0).symm

/-- The connected components `π₀ (degreeHom P (Č(e)))` canonically identify with the image
`Set.range (fun f : P ⟶ M => f ≫ e)`. -/
def cechComponentsEquiv (P : A) {M N : A} (e : M ⟶ N) :
    π₀ (degreeHom P (Arrow.mk e).cechNerve) ≃ Set.range (fun f : P ⟶ M => f ≫ e) :=
  let hbij : Function.Bijective
      (mapπ₀ ((degreeHomCechIso P e).hom ≫ cechPairRangeProj (fun f : P ⟶ M => f ≫ e))) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences_cechPairRangeProj _)))
  (Equiv.ofBijective _ hbij).trans (π₀DiscreteKanEquiv _)

/-- **Čech component-image criterion (`cechComponents_map`).** On `π₀`, the augmentation of
`degreeHom P (Č(e))` is literally the inclusion of `Set.range (fun f : P ⟶ M => f ≫ e)` into
`P ⟶ N`. -/
theorem cechComponents_map (P : A) {M N : A} (e : M ⟶ N)
    (c : π₀ (degreeHom P (Arrow.mk e).cechNerve)) :
    π₀DiscreteKanEquiv (P ⟶ N)
        (mapπ₀ (degreeHomMap P (Arrow.mk e).augmentedCechNerve.hom ≫
          (degreeHomConstIso P N).hom) c) =
      (cechComponentsEquiv P e c).1 := by
  induction c using π₀.rec with
  | mk g =>
    rw [degreeHomCechIso_aug, cechPairAug_eq_comp]
    rfl

/-- **Geometric Čech criterion (`geometric_cech_iff`).** For any arrow `e : M ⟶ N` in an abelian
category `A` and any `P : A`, the augmentation `degreeHom P (Č(e)) ⟶ degreeHom P (const N)` is a
geometric weak equivalence iff `Hom_A(P, e)` is surjective. -/
theorem geometric_cech_iff (P : A) {M N : A} (e : M ⟶ N) :
    simplicialGeometricWeakEquivalences
        (degreeHomMap P (Arrow.mk e).augmentedCechNerve.hom) ↔
      Function.Surjective (fun f : P ⟶ M => f ≫ e) := by
  have h1 : simplicialGeometricWeakEquivalences
        (degreeHomMap P (Arrow.mk e).augmentedCechNerve.hom) ↔
      simplicialGeometricWeakEquivalences
        (degreeHomMap P (Arrow.mk e).augmentedCechNerve.hom ≫ (degreeHomConstIso P N).hom) := by
    have hi : simplicialGeometricWeakEquivalences (degreeHomConstIso P N).hom :=
      simplicialGeometricWeakEquivalences.of_isIso _
    exact ⟨fun h => simplicialGeometricWeakEquivalences.comp_mem _ _ h hi,
      fun h => simplicialGeometricWeakEquivalences.of_postcomp _ _ hi h⟩
  rw [h1, degreeHomCechIso_aug]
  have hi : simplicialGeometricWeakEquivalences (degreeHomCechIso P e).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have h2 : simplicialGeometricWeakEquivalences
        ((degreeHomCechIso P e).hom ≫ cechPairAug (fun f : P ⟶ M => f ≫ e)) ↔
      simplicialGeometricWeakEquivalences (cechPairAug (fun f : P ⟶ M => f ≫ e)) :=
    ⟨fun h => simplicialGeometricWeakEquivalences.of_precomp _ _ hi h,
      fun h => simplicialGeometricWeakEquivalences.comp_mem _ _ hi h⟩
  exact h2.trans (simplicialGeometricWeakEquivalences_cechPairAug_iff _)

set_option backward.isDefEq.respectTransparency false in
/-- Enriched-stalk version of `geometric_cech_iff`: the augmentation on the finite-copower stalk
mapping space `mapping (const P) (Č(e)) ⟶ mapping (const P) (const N)` is a geometric weak
equivalence iff `Hom_A(P, e)` is surjective. -/
theorem geometric_stalk_cech_iff (P : A) {M N : A} (e : M ⟶ N) :
    simplicialGeometricWeakEquivalences
        (mappingPost.{u, v, w} (X := (Functor.const SimplexCategoryᵒᵖ).obj P)
          (Arrow.mk e).augmentedCechNerve.hom) ↔
      Function.Surjective (fun f : P ⟶ M => f ≫ e) := by
  have hnat : (stalkMappingIso.{u, v, w} P (Arrow.mk e).cechNerve).hom ≫
      degreeHomMap P (Arrow.mk e).augmentedCechNerve.hom =
      mappingPost.{u, v, w} (X := (Functor.const SimplexCategoryᵒᵖ).obj P)
        (Arrow.mk e).augmentedCechNerve.hom ≫
        (stalkMappingIso.{u, v, w} P ((Functor.const SimplexCategoryᵒᵖ).obj N)).hom :=
    stalkMappingIso_hom_naturality.{u, v, w} P (Arrow.mk e).augmentedCechNerve.hom
  have hi1 : simplicialGeometricWeakEquivalences
      (stalkMappingIso.{u, v, w} P (Arrow.mk e).cechNerve).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have hi2 : simplicialGeometricWeakEquivalences
      (stalkMappingIso.{u, v, w} P ((Functor.const SimplexCategoryᵒᵖ).obj N)).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  rw [← geometric_cech_iff P e]
  constructor
  · intro h
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ hi1
    rw [hnat]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h hi2
  · intro h
    apply simplicialGeometricWeakEquivalences.of_postcomp _ _ hi2
    rw [← hnat]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi1 h

/-- The normalized Moore complex of a constant simplicial object `const N` is zero in all positive
degrees. -/
theorem isZero_moore_const_succ (N : A) (n : ℕ) :
    IsZero (((normalizedMooreComplex A).obj ((Functor.const SimplexCategoryᵒᵖ).obj N)).X (n + 1)) := by
  let cN : SimplicialObject A := (Functor.const SimplexCategoryᵒᵖ).obj N
  have h1 : (objX cN (n + 1)).arrow = 0 := by
    have hδ : (objX cN (n + 1)).arrow ≫ cN.δ (0 : Fin (n + 1)).succ = 0 := by
      apply (kernelSubobject_factors_iff _ _).1
      exact Subobject.finset_inf_arrow_factors Finset.univ
        (fun k : Fin (n + 1) => kernelSubobject (cN.δ k.succ)) 0 (by simp)
    simpa [SimplicialObject.δ, cN] using hδ
  have hZ : IsZero (objX cN (n + 1) : A) := by
    rw [IsZero.iff_id_eq_zero]
    have hmono : Mono (objX cN (n + 1)).arrow := inferInstance
    apply (cancel_mono (objX cN (n + 1)).arrow).1
    rw [Category.id_comp, zero_comp]
    exact h1
  exact hZ

/-- Degree-zero inclusion of the normalized Moore complex is an isomorphism. -/
theorem isIso_objX_zero_arrow (X : SimplicialObject A) : IsIso (objX X 0).arrow :=
  show IsIso (⊤ : Subobject (X _⦋0⦌)).arrow from inferInstance

/-- Canonical isomorphism identifying `N(const N)` with `N[0] = (ChainComplex.single₀ A).obj N`. -/
def normalizedMooreComplexConstIso (N : A) :
    (normalizedMooreComplex A).obj ((Functor.const SimplexCategoryᵒᵖ).obj N) ≅
      (ChainComplex.single₀ A).obj N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      match n with
      | 0 =>
        @asIso A _ _ _ (objX ((Functor.const SimplexCategoryᵒᵖ).obj N) 0).arrow
          (isIso_objX_zero_arrow ((Functor.const SimplexCategoryᵒᵖ).obj N)) ≪≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).symm
      | n + 1 =>
        (isZero_moore_const_succ N n).iso
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N (n + 1) (by simp)))
    (fun i j (hij : j + 1 = i) => by
      subst hij
      exact (isZero_moore_const_succ N j).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The Čech augmentation `Č(e) ⟶ const N` induces a normalized quasi-isomorphism iff `e` is an
epimorphism. -/
theorem quasiIso_normalizedMooreComplex_cechAugmentation_iff {M N : A} (e : M ⟶ N) :
    QuasiIso ((normalizedMooreComplex A).map (Arrow.mk e).augmentedCechNerve.hom) ↔ Epi e := by
  have heq : (normalizedMooreComplex A).map (Arrow.mk e).augmentedCechNerve.hom ≫
      (normalizedMooreComplexConstIso N).hom =
      AbelianCechMooreComplex.cechAugmentation (Arrow.mk e) := by
    apply (ChainComplex.toSingle₀Equiv _ _).injective
    apply Subtype.ext
    change ((normalizedMooreComplex A).map (Arrow.mk e).augmentedCechNerve.hom).f 0 ≫
        (normalizedMooreComplexConstIso N).hom.f 0 =
      (AbelianCechMooreComplex.cechAugmentation (Arrow.mk e)).f 0
    rw [AbelianCechMooreComplex.normalizedAugmentation_f_zero]
    dsimp only [normalizedMooreComplexConstIso, HomologicalComplex.Hom.isoOfComponents,
      Iso.trans_hom, asIso_hom]
    simp only [normalizedMooreComplex_map, NormalizedMooreComplex.map_f]
    erw [Subobject.factorThru_arrow_assoc]
    simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    exact congrArg ((objX (Arrow.mk e).cechNerve 0).arrow ≫ ·) (Category.comp_id _)
  have : QuasiIso (normalizedMooreComplexConstIso N).hom := inferInstance
  rw [← quasiIso_iff_comp_right
      ((normalizedMooreComplex A).map (Arrow.mk e).augmentedCechNerve.hom)
      (normalizedMooreComplexConstIso N).hom, heq]
  exact AbelianCechMooreComplex.quasiIso_cechAugmentation_iff (Arrow.mk e)

/-- **Projective representable localization test (`projective_iff_degreeHom_inverts_quasiIso`).**
In an arbitrary abelian category `A`, an object `P` is classically projective iff the degreewise
covariant Hom functor `degreeHom P : SimplicialObject A ⥤ SSet.{v}` sends every normalized
quasi-isomorphism to a simplicial geometric weak equivalence. -/
theorem projective_iff_degreeHom_inverts_quasiIso (P : A) :
    Projective P ↔
      ∀ ⦃X Y : SimplicialObject A⦄ (f : X ⟶ Y),
        QuasiIso ((normalizedMooreComplex A).map f) →
        simplicialGeometricWeakEquivalences (degreeHomMap P f) := by
  constructor
  · intro hP X Y f hf
    let fAb := ((SimplicialObject.whiskering A AddCommGrpCat.{v}).obj
      (preadditiveCoyoneda.obj (op P))).map f
    have : QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map fAb) :=
      quasiIso_normalizedMooreComplex_preadditiveCoyoneda_map P f
    exact geometric_of_quasiIso fAb
  · intro h
    refine ⟨fun {M N} f e he => ?_⟩
    have hq : QuasiIso ((normalizedMooreComplex A).map (Arrow.mk e).augmentedCechNerve.hom) :=
      (quasiIso_normalizedMooreComplex_cechAugmentation_iff e).2 he
    have hw := h (Arrow.mk e).augmentedCechNerve.hom hq
    exact (geometric_cech_iff P e).1 hw f

/-- **Enriched-stalk localization test (`projective_iff_stalkMapping_inverts_quasiIso`).**
Equivalently, `P` is classically projective iff the enriched mapping functor
`mapping (const P) : SimplicialObject A ⥤ SSet.{v}` out of the constant stalk `const P` sends
every normalized quasi-isomorphism to a simplicial geometric weak equivalence. -/
theorem projective_iff_stalkMapping_inverts_quasiIso (P : A) :
    Projective P ↔
      ∀ ⦃X Y : SimplicialObject A⦄ (f : X ⟶ Y),
        QuasiIso ((normalizedMooreComplex A).map f) →
        simplicialGeometricWeakEquivalences
          (mappingPost.{u, v, w} (X := (Functor.const SimplexCategoryᵒᵖ).obj P) f) := by
  rw [projective_iff_degreeHom_inverts_quasiIso P]
  refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun f =>
    imp_congr_right fun _ => ?_
  have hnat := stalkMappingIso_hom_naturality.{u, v, w} P f
  have hiX : simplicialGeometricWeakEquivalences (stalkMappingIso.{u, v, w} P X).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  have hiY : simplicialGeometricWeakEquivalences (stalkMappingIso.{u, v, w} P Y).hom :=
    simplicialGeometricWeakEquivalences.of_isIso _
  constructor
  · intro h
    apply simplicialGeometricWeakEquivalences.of_postcomp _ _ hiY
    rw [← hnat]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hiX h
  · intro h
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ hiX
    rw [hnat]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h hiY

end AbelianCechComparison

end DiscreteAndCech

end

end HigherToposTheory.ConnectiveDerivedRepresentableLocalization

/-! ### 3. Strict simplicial bar criterion (without projectivity) -/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex
open HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory MonoidalClosed
open HigherToposTheory.ConnectiveDerivedProjectiveStalks
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.ConnectiveDerivedRepresentableLocalization

noncomputable section

section StrictBarCriterion

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A universe-`u` small copy of `SimplexCategory`. -/
abbrev SmallSimplex : Type u := AsSmall.{u} SimplexCategory

/-- The terminal object `⦋0⦌` inside `SmallSimplex.{u}`. -/
abbrev smallSimplexZero : SmallSimplex.{u} := AsSmall.up.obj ⦋0⦌

theorem smallSimplexZero_hom_unique (i : SmallSimplex.{u})
    (f : i ⟶ smallSimplexZero.{u}) :
    f = AsSmall.up.map (SimplexCategory.const (AsSmall.down.obj i) ⦋0⦌ 0) := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- `smallSimplexZero` is terminal in `SmallSimplex.{u}`. -/
def isTerminalSmallSimplexZero : IsTerminal smallSimplexZero.{u} :=
  IsTerminal.ofUniqueHom
    (fun i => AsSmall.up.map (SimplexCategory.const (AsSmall.down.obj i) ⦋0⦌ 0))
    smallSimplexZero_hom_unique

/-- The projectively cofibrant universal weight diagram
`i ↦ N(SmallSimplex / i)` given by the relative-nerve left adjoint on `𝟙 N(SmallSimplex)`. -/
abbrev frameWeight : SmallSimplex.{u} ⥤ SSet.{u} :=
  RelativeNerve.leftAdjointFunctor.obj (Over.mk (𝟙 (nerve SmallSimplex.{u})))

abbrev barIdSimplex {j : SmallSimplex.{u}} {d : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows SmallSimplex.{u} d.unop.len)
    (f : σ.obj (Fin.last d.unop.len) ⟶ j) :
    RelativeNerve.LeftAdjointSimplex (Over.mk (𝟙 (nerve SmallSimplex.{u}))) j d :=
  ⟨σ, σ, rfl, f⟩

section GenericBarOfFrame

variable {C : Type u} [SmallCategory C]

private theorem costructured_hom_heq {F : SmallSimplex.{u} ⥤ C} {X : C}
    {a a' b b' : CostructuredArrow F X} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f.left ≍ g.left) : f ≍ g := by
  subst ha hb
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (eq_of_heq h))

def costructuredChain (F : SmallSimplex.{u} ⥤ C) {n : ℕ} {X : C}
    (σ : ComposableArrows SmallSimplex.{u} n)
    (f : F.obj (σ.obj (Fin.last n)) ⟶ X) :
    ComposableArrows (CostructuredArrow F X) n where
  obj i := CostructuredArrow.mk (F.map (σ.map (homOfLE (Fin.le_last i))) ≫ f)
  map {i j} g := CostructuredArrow.homMk (σ.map g) (by
    change F.map (σ.map g) ≫ (F.map (σ.map (homOfLE (Fin.le_last j))) ≫ f) =
      F.map (σ.map (homOfLE (Fin.le_last i))) ≫ f
    rw [← Category.assoc, ← F.map_comp, ← σ.map_comp]
    rfl)
  map_id i := by
    apply CostructuredArrow.hom_ext
    exact σ.map_id i
  map_comp g h := by
    apply CostructuredArrow.hom_ext
    exact σ.map_comp g h

private theorem costructuredChain_eta (F : SmallSimplex.{u} ⥤ C) {n : ℕ} {X : C}
    (τ : ComposableArrows (CostructuredArrow F X) n) :
    costructuredChain F (τ ⋙ CostructuredArrow.proj F X) (τ.obj (Fin.last n)).hom = τ := by
  have hobj (i : Fin (n + 1)) :
      (costructuredChain F (τ ⋙ CostructuredArrow.proj F X) (τ.obj (Fin.last n)).hom).obj i =
        τ.obj i := by
    change CostructuredArrow.mk
      (F.map (τ.map (homOfLE (Fin.le_last i))).left ≫ (τ.obj (Fin.last n)).hom) = τ.obj i
    rw [CostructuredArrow.w]
    cases τ.obj i with
    | mk l r hom =>
      cases r
      rfl
  exact Functor.hext hobj fun i j g => costructured_hom_heq (hobj i) (hobj j) HEq.rfl

private theorem costructuredChain_restrict (F : SmallSimplex.{u} ⥤ C) {X : C}
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e)
    (σ : (nerve SmallSimplex.{u}).obj d)
    (f : F.obj (σ.obj (Fin.last d.unop.len)) ⟶ X) :
    costructuredChain F ((nerve SmallSimplex.{u}).map a σ)
      (F.map (RelativeNerve.LeftAdjointSimplex.lastMap a σ) ≫ f) =
      (nerve (CostructuredArrow F X)).map a (costructuredChain F σ f) := by
  let τ : ComposableArrows (CostructuredArrow F X) e.unop.len :=
    (nerve (CostructuredArrow F X)).map a (costructuredChain F σ f)
  have hlast : (τ.obj (Fin.last e.unop.len)).hom =
      F.map (RelativeNerve.LeftAdjointSimplex.lastMap a σ) ≫ f := by
    rw [RelativeNerve.LeftAdjointSimplex.lastMap_eq]
    rfl
  change costructuredChain F (τ ⋙ CostructuredArrow.proj F X)
      (F.map (RelativeNerve.LeftAdjointSimplex.lastMap a σ) ≫ f) = τ
  exact (congrArg (costructuredChain F (τ ⋙ CostructuredArrow.proj F X)) hlast.symm).trans
    (costructuredChain_eta F τ)

private theorem costructuredChain_map (F : SmallSimplex.{u} ⥤ C) {n : ℕ} {X Y : C}
    (σ : ComposableArrows SmallSimplex.{u} n)
    (f : F.obj (σ.obj (Fin.last n)) ⟶ X) (g : X ⟶ Y) :
    (nerveMap (CostructuredArrow.map g)).app (op ⦋n⦌) (costructuredChain F σ f) =
      costructuredChain F σ (f ≫ g) := by
  have hobj (i : Fin (n + 1)) :
      ((nerveMap (CostructuredArrow.map g)).app (op ⦋n⦌) (costructuredChain F σ f)).obj i =
        (costructuredChain F σ (f ≫ g)).obj i := by
    change CostructuredArrow.mk ((F.map (σ.map (homOfLE (Fin.le_last i))) ≫ f) ≫ g) =
      CostructuredArrow.mk (F.map (σ.map (homOfLE (Fin.le_last i))) ≫ f ≫ g)
    rw [Category.assoc]
  exact Functor.hext hobj fun i j α => costructured_hom_heq (hobj i) (hobj j) HEq.rfl

private theorem nerveMap_id_eq {D : Type u} [SmallCategory D] :
    nerveMap (𝟭 D) = 𝟙 (nerve D) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

private theorem nerveMap_comp_eq {D₁ D₂ D₃ : Type u} [SmallCategory D₁] [SmallCategory D₂]
    [SmallCategory D₃] (G₁ : D₁ ⥤ D₂) (G₂ : D₂ ⥤ D₃) :
    nerveMap (G₁ ⋙ G₂) = nerveMap G₁ ≫ nerveMap G₂ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

/-- The simplicial bar presheaf `X ↦ N(F ↓ X)` associated to a cosimplicial frame
`F : SmallSimplex.{u} ⥤ C`. -/
def barOfFrame (F : SmallSimplex.{u} ⥤ C) : C ⥤ SSet.{u} where
  obj X := nerve (CostructuredArrow F X)
  map f := nerveMap (CostructuredArrow.map f)
  map_id X := by
    have hobj (x : CostructuredArrow F X) :
        (CostructuredArrow.map (S := F) (𝟙 X)).obj x = x := by
      cases x with
      | mk l r hom =>
        cases r
        exact congrArg CostructuredArrow.mk (Category.comp_id hom)
    have h : CostructuredArrow.map (S := F) (𝟙 X) = 𝟭 _ :=
      Functor.hext hobj fun x y g => costructured_hom_heq (hobj x) (hobj y) HEq.rfl
    change nerveMap (CostructuredArrow.map (S := F) (𝟙 X)) = 𝟙 _
    rw [h, nerveMap_id_eq]
  map_comp f g := by
    have hobj (x : CostructuredArrow F _) :
        (CostructuredArrow.map (S := F) (f ≫ g)).obj x =
          (CostructuredArrow.map (S := F) f ⋙ CostructuredArrow.map (S := F) g).obj x := by
      change CostructuredArrow.mk (x.hom ≫ f ≫ g) = CostructuredArrow.mk ((x.hom ≫ f) ≫ g)
      rw [Category.assoc]
    have h : CostructuredArrow.map (S := F) (f ≫ g) =
        CostructuredArrow.map (S := F) f ⋙ CostructuredArrow.map (S := F) g :=
      Functor.hext hobj fun x y α => costructured_hom_heq (hobj x) (hobj y) HEq.rfl
    change nerveMap (CostructuredArrow.map (S := F) (f ≫ g)) =
      nerveMap (CostructuredArrow.map (S := F) f) ≫ nerveMap (CostructuredArrow.map (S := F) g)
    rw [h, nerveMap_comp_eq]

/-- Precomposition functor `CostructuredArrow G X ⥤ CostructuredArrow F X` induced by a natural
transformation `κ : F ⟶ G`. -/
def costructuredPre {F G : SmallSimplex.{u} ⥤ C} (κ : F ⟶ G) (X : C) :
    CostructuredArrow G X ⥤ CostructuredArrow F X where
  obj y := CostructuredArrow.mk (κ.app y.left ≫ y.hom)
  map {y₁ y₂} g := CostructuredArrow.homMk g.left (by
    change F.map g.left ≫ κ.app y₂.left ≫ y₂.hom = κ.app y₁.left ≫ y₁.hom
    rw [← Category.assoc, κ.naturality, Category.assoc, CostructuredArrow.w])

/-- Contravariant map `barOfFrame G ⟶ barOfFrame F` induced by a morphism of frames `κ : F ⟶ G`. -/
def barOfFrameMap {F G : SmallSimplex.{u} ⥤ C} (κ : F ⟶ G) :
    barOfFrame G ⟶ barOfFrame F where
  app X := nerveMap (costructuredPre κ X)
  naturality X Y f := by
    change nerveMap (CostructuredArrow.map f) ≫ nerveMap (costructuredPre κ Y) =
      nerveMap (costructuredPre κ X) ≫ nerveMap (CostructuredArrow.map f)
    rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
    congr 1
    have hobj (y : CostructuredArrow G X) :
        (CostructuredArrow.map f ⋙ costructuredPre κ Y).obj y =
          (costructuredPre κ X ⋙ CostructuredArrow.map f).obj y := by
      change CostructuredArrow.mk (κ.app y.left ≫ y.hom ≫ f) =
        CostructuredArrow.mk ((κ.app y.left ≫ y.hom) ≫ f)
      rw [Category.assoc]
    exact Functor.hext hobj fun y₁ y₂ g => costructured_hom_heq (hobj y₁) (hobj y₂) HEq.rfl

private theorem costructuredPre_chain {F G : SmallSimplex.{u} ⥤ C} (κ : F ⟶ G) {n : ℕ} {X : C}
    (σ : ComposableArrows SmallSimplex.{u} n)
    (f : G.obj (σ.obj (Fin.last n)) ⟶ X) :
    (nerveMap (costructuredPre κ X)).app (op ⦋n⦌) (costructuredChain G σ f) =
      costructuredChain F σ (κ.app (σ.obj (Fin.last n)) ≫ f) := by
  have hobj (i : Fin (n + 1)) :
      ((nerveMap (costructuredPre κ X)).app (op ⦋n⦌) (costructuredChain G σ f)).obj i =
        (costructuredChain F σ (κ.app (σ.obj (Fin.last n)) ≫ f)).obj i := by
    change CostructuredArrow.mk
      (κ.app (σ.obj i) ≫ G.map (σ.map (homOfLE (Fin.le_last i))) ≫ f) =
      CostructuredArrow.mk
        (F.map (σ.map (homOfLE (Fin.le_last i))) ≫ κ.app (σ.obj (Fin.last n)) ≫ f)
    rw [← Category.assoc, ← κ.naturality, Category.assoc]
  exact Functor.hext hobj fun i j α => costructured_hom_heq (hobj i) (hobj j) HEq.rfl

private theorem costructured_last_restrict_hom (F : SmallSimplex.{u} ⥤ C) {X : C}
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e)
    (τ : ComposableArrows (CostructuredArrow F X) d.unop.len) :
    (((nerve (CostructuredArrow F X)).map a τ).obj (Fin.last e.unop.len)).hom =
      F.map (RelativeNerve.LeftAdjointSimplex.lastMap a (τ ⋙ CostructuredArrow.proj F X)) ≫
        (τ.obj (Fin.last d.unop.len)).hom := by
  rw [RelativeNerve.LeftAdjointSimplex.lastMap_eq]
  exact (CostructuredArrow.w (τ.map (homOfLE (Fin.le_last _)))).symm

/-- Adjunction bijection `(presheafTensor (barOfFrame F) K ⟶ Z) ≃ (presheafTensor frameWeight K ⟶ F ⋙ Z)`. -/
def barOfFrameTensorEquiv (F : SmallSimplex.{u} ⥤ C) (Z : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (presheafTensor (barOfFrame F) K ⟶ Z) ≃ (presheafTensor frameWeight.{u} K ⟶ F ⋙ Z) where
  toFun α :=
    { app j :=
        { app d := TypeCat.ofHom fun p =>
            (α.app (F.obj j)).app d (costructuredChain F p.1.base (F.map p.1.hom), p.2)
          naturality d e a := by
            apply ConcreteCategory.hom_ext
            rintro ⟨⟨x, σ, hs, g⟩, k⟩
            have hnat := congrArg (fun φ => φ (costructuredChain F σ (F.map g), k))
              ((α.app (F.obj j)).naturality a)
            change (α.app (F.obj j)).app e
              (costructuredChain F ((nerve SmallSimplex.{u}).map a σ)
                (F.map (RelativeNerve.LeftAdjointSimplex.lastMap a σ ≫ g)), K.map a k) = _
            rw [F.map_comp, costructuredChain_restrict]
            exact hnat }
      naturality j₁ j₂ g := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨x, σ, hs, f⟩, k⟩
        have hnat := congrArg (fun φ => φ (costructuredChain F σ (F.map f), k))
          (NatTrans.congr_app (α.naturality (F.map g)) d)
        change (α.app (F.obj j₂)).app d
          (costructuredChain F σ (F.map (f ≫ g)), k) = _
        rw [F.map_comp, ← costructuredChain_map]
        exact hnat }
  invFun β :=
    { app X :=
        { app d := TypeCat.ofHom fun p =>
            (Z.map (p.1.obj (Fin.last d.unop.len)).hom).app d
              ((β.app (p.1.obj (Fin.last d.unop.len)).left).app d
                (barIdSimplex (p.1 ⋙ CostructuredArrow.proj F X) (𝟙 _), p.2))
          naturality d e a := by
            apply ConcreteCategory.hom_ext
            rintro ⟨τ, k⟩
            let σ : ComposableArrows SmallSimplex.{u} d.unop.len :=
              τ ⋙ CostructuredArrow.proj F X
            let j₀ := (τ.obj (Fin.last d.unop.len)).left
            let f₀ : F.obj j₀ ⟶ X := (τ.obj (Fin.last d.unop.len)).hom
            let j₁ := (((nerve (CostructuredArrow F X)).map a τ).obj (Fin.last e.unop.len)).left
            let m : j₁ ⟶ j₀ := RelativeNerve.LeftAdjointSimplex.lastMap a σ
            have hf₁ : (((nerve (CostructuredArrow F X)).map a τ).obj (Fin.last e.unop.len)).hom =
                F.map m ≫ f₀ := costructured_last_restrict_hom F a τ
            have hnatβ := congrArg (fun φ => φ (barIdSimplex σ (𝟙 j₀), k))
              ((β.app j₀).naturality a)
            have hnatm := congrArg
              (fun φ => φ (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁), K.map a k))
              (NatTrans.congr_app (β.naturality m) e)
            have hstep : ((frameWeight.{u}.map m).app e
                (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁))) =
                (barIdSimplex σ (𝟙 j₀)).restrict a :=
              congrArg (barIdSimplex ((nerve SmallSimplex.{u}).map a σ))
                ((Category.id_comp m).trans (Category.comp_id m).symm)
            have hnatZ := congrArg
              (fun φ => φ ((β.app j₀).app d (barIdSimplex σ (𝟙 j₀), k)))
              ((Z.map f₀).naturality a)
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnatβ hnatm hnatZ
            change (Z.map (((nerve (CostructuredArrow F X)).map a τ).obj
                (Fin.last e.unop.len)).hom).app e
              ((β.app j₁).app e (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁),
                K.map a k)) = _
            rw [hf₁, Z.map_comp]
            change (Z.map f₀).app e (((F ⋙ Z).map m).app e _) = _
            rw [← hnatm]
            change (Z.map f₀).app e ((β.app j₀).app e
              (((frameWeight.{u}.map m).app e
                (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁))), K.map a k)) = _
            rw [hstep]
            change (Z.map f₀).app e ((β.app j₀).app e
              (((presheafTensor frameWeight.{u} K).obj j₀).map a (barIdSimplex σ (𝟙 j₀), k))) = _
            rw [hnatβ]
            exact hnatZ }
      naturality X Y g := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨τ, k⟩
        change (Z.map ((τ.obj (Fin.last d.unop.len)).hom ≫ g)).app d _ = _
        rw [Z.map_comp]
        rfl }
  left_inv α := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext d
    rcases d with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨τ, k⟩
    let σ := τ ⋙ CostructuredArrow.proj F X
    let j := (τ.obj (Fin.last n)).left
    let f := (τ.obj (Fin.last n)).hom
    have hnat := congrArg (fun φ => φ (costructuredChain F σ (F.map (𝟙 j)), k))
      (NatTrans.congr_app (α.naturality f) (op ⦋n⦌))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    change (Z.map f).app (op ⦋n⦌)
      ((α.app (F.obj j)).app (op ⦋n⦌) (costructuredChain F σ (F.map (𝟙 j)), k)) = _
    rw [← hnat]
    change (α.app X).app (op ⦋n⦌)
      (((nerveMap (CostructuredArrow.map f)).app (op ⦋n⦌) (costructuredChain F σ (F.map (𝟙 j)))), k) = _
    rw [costructuredChain_map]
    have hf : F.map (𝟙 j) ≫ f = f := by rw [F.map_id, Category.id_comp]
    rw [hf, costructuredChain_eta]
  right_inv β := by
    apply NatTrans.ext
    funext j
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, σ, hs, f⟩, k⟩
    subst hs
    let j₀ := x.obj (Fin.last d.unop.len)
    have hnat := congrArg (fun φ => φ (barIdSimplex x (𝟙 j₀), k))
      (NatTrans.congr_app (β.naturality f) d)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    have hnat' : (Z.map (F.map f)).app d ((β.app j₀).app d (barIdSimplex x (𝟙 j₀), k)) =
        (β.app j).app d (barIdSimplex x (𝟙 j₀ ≫ f), k) := hnat.symm
    change (Z.map (F.map (x.map (𝟙 _)) ≫ F.map f)).app d
      ((β.app j₀).app d (barIdSimplex x (𝟙 j₀), k)) = _
    rw [x.map_id, F.map_id, Category.id_comp]
    exact hnat'.trans (congrArg (fun g => (β.app j).app d (barIdSimplex x g, k))
      (Category.id_comp f))

/-- Mapping space isomorphism `Map(barOfFrame F, Z) ≅ Map(frameWeight, F ⋙ Z)`. -/
def barOfFrameMappingIso (F : SmallSimplex.{u} ⥤ C) (Z : C ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace (barOfFrame F) Z ≅
      simplicialPresheafMappingSpace frameWeight.{u} (F ⋙ Z) :=
  NatIso.ofComponents
    (fun n => (barOfFrameTensorEquiv F Z (stdSimplex.obj n.unop)).toIso)
    (fun {m n} a => by
      apply ConcreteCategory.hom_ext
      intro α
      apply NatTrans.ext
      funext j
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨s, k⟩
      rfl)

/-- Naturality of `barOfFrameMappingIso` with respect to a morphism of frames `κ : F ⟶ G`. -/
theorem barOfFrameMappingIso_changeOfFrame {F G : SmallSimplex.{u} ⥤ C} (κ : F ⟶ G)
    (Z : C ⥤ SSet.{u}) :
    simplicialPresheafMappingPrecomp Z (barOfFrameMap κ) ≫ (barOfFrameMappingIso G Z).hom =
      (barOfFrameMappingIso F Z).hom ≫
        simplicialPresheafMappingPostcomp frameWeight.{u} (Functor.whiskerRight κ Z) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro α
  apply NatTrans.ext
  funext j
  apply NatTrans.ext
  funext d
  rcases d with ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x, σ, hs, g⟩, k⟩
  subst hs
  have hnat := congrArg (fun φ => φ (costructuredChain F x (F.map g), k))
    (NatTrans.congr_app (α.naturality (κ.app j)) (op ⦋m⦌))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
  change (α.app (G.obj j)).app (op ⦋m⦌)
    (((nerveMap (costructuredPre κ (G.obj j))).app (op ⦋m⦌) (costructuredChain G x (G.map g))), k) =
    (Z.map (κ.app j)).app (op ⦋m⦌) ((α.app (F.obj j)).app (op ⦋m⦌) (costructuredChain F x (F.map g), k))
  rw [← hnat, costructuredPre_chain]
  change (α.app (G.obj j)).app (op ⦋m⦌) (costructuredChain F x (κ.app (x.obj (Fin.last m)) ≫ G.map g), k) =
    (α.app (G.obj j)).app (op ⦋m⦌)
      ((nerveMap (CostructuredArrow.map (κ.app j))).app (op ⦋m⦌) (costructuredChain F x (F.map g)), k)
  rw [costructuredChain_map, ← κ.naturality]

/-- Direct adjunction bijection `(barOfFrame F ⟶ Z) ≃ (frameWeight ⟶ F ⋙ Z)`. -/
def barOfFrameHomEquiv (F : SmallSimplex.{u} ⥤ C) (Z : C ⥤ SSet.{u}) :
    (barOfFrame F ⟶ Z) ≃ (frameWeight.{u} ⟶ F ⋙ Z) where
  toFun α :=
    { app j :=
        { app d := TypeCat.ofHom fun s =>
            (α.app (F.obj j)).app d (costructuredChain F s.base (F.map s.hom))
          naturality d e a := by
            apply ConcreteCategory.hom_ext
            rintro ⟨x, σ, hs, g⟩
            have hnat := congrArg (fun φ => φ (costructuredChain F σ (F.map g)))
              ((α.app (F.obj j)).naturality a)
            change (α.app (F.obj j)).app e
              (costructuredChain F ((nerve SmallSimplex.{u}).map a σ)
                (F.map (RelativeNerve.LeftAdjointSimplex.lastMap a σ ≫ g))) = _
            rw [F.map_comp, costructuredChain_restrict]
            exact hnat }
      naturality j₁ j₂ g := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, σ, hs, f⟩
        have hnat := congrArg (fun φ => φ (costructuredChain F σ (F.map f)))
          (NatTrans.congr_app (α.naturality (F.map g)) d)
        change (α.app (F.obj j₂)).app d (costructuredChain F σ (F.map (f ≫ g))) = _
        rw [F.map_comp, ← costructuredChain_map]
        exact hnat }
  invFun β :=
    { app X :=
        { app d := TypeCat.ofHom fun τ =>
            (Z.map (τ.obj (Fin.last d.unop.len)).hom).app d
              ((β.app (τ.obj (Fin.last d.unop.len)).left).app d
                (barIdSimplex (τ ⋙ CostructuredArrow.proj F X) (𝟙 _)))
          naturality d e a := by
            apply ConcreteCategory.hom_ext
            intro τ
            let σ : ComposableArrows SmallSimplex.{u} d.unop.len :=
              τ ⋙ CostructuredArrow.proj F X
            let j₀ := (τ.obj (Fin.last d.unop.len)).left
            let f₀ : F.obj j₀ ⟶ X := (τ.obj (Fin.last d.unop.len)).hom
            let j₁ := (((nerve (CostructuredArrow F X)).map a τ).obj (Fin.last e.unop.len)).left
            let m : j₁ ⟶ j₀ := RelativeNerve.LeftAdjointSimplex.lastMap a σ
            have hf₁ : (((nerve (CostructuredArrow F X)).map a τ).obj (Fin.last e.unop.len)).hom =
                F.map m ≫ f₀ := costructured_last_restrict_hom F a τ
            have hnatβ := congrArg (fun φ => φ (barIdSimplex σ (𝟙 j₀))) ((β.app j₀).naturality a)
            have hnatm := congrArg
              (fun φ => φ (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁)))
              (NatTrans.congr_app (β.naturality m) e)
            have hstep : (frameWeight.{u}.map m).app e
                (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁)) =
                (barIdSimplex σ (𝟙 j₀)).restrict a :=
              congrArg (barIdSimplex ((nerve SmallSimplex.{u}).map a σ))
                ((Category.id_comp m).trans (Category.comp_id m).symm)
            have hnatZ := congrArg
              (fun φ => φ ((β.app j₀).app d (barIdSimplex σ (𝟙 j₀))))
              ((Z.map f₀).naturality a)
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnatβ hnatm hnatZ
            change (Z.map (((nerve (CostructuredArrow F X)).map a τ).obj
                (Fin.last e.unop.len)).hom).app e
              ((β.app j₁).app e (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁))) = _
            rw [hf₁, Z.map_comp]
            change (Z.map f₀).app e (((F ⋙ Z).map m).app e _) = _
            rw [← hnatm]
            change (Z.map f₀).app e ((β.app j₀).app e
              ((frameWeight.{u}.map m).app e
                (barIdSimplex ((nerve SmallSimplex.{u}).map a σ) (𝟙 j₁)))) = _
            rw [hstep]
            change (Z.map f₀).app e ((β.app j₀).app e
              ((frameWeight.{u}.obj j₀).map a (barIdSimplex σ (𝟙 j₀)))) = _
            rw [hnatβ]
            exact hnatZ }
      naturality X Y g := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro τ
        change (Z.map ((τ.obj (Fin.last d.unop.len)).hom ≫ g)).app d _ = _
        rw [Z.map_comp]
        rfl }
  left_inv α := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext d
    rcases d with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro τ
    let σ := τ ⋙ CostructuredArrow.proj F X
    let j := (τ.obj (Fin.last n)).left
    let f := (τ.obj (Fin.last n)).hom
    have hnat := congrArg (fun φ => φ (costructuredChain F σ (F.map (𝟙 j))))
      (NatTrans.congr_app (α.naturality f) (op ⦋n⦌))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    change (Z.map f).app (op ⦋n⦌)
      ((α.app (F.obj j)).app (op ⦋n⦌) (costructuredChain F σ (F.map (𝟙 j)))) = _
    rw [← hnat]
    change (α.app X).app (op ⦋n⦌)
      ((nerveMap (CostructuredArrow.map f)).app (op ⦋n⦌) (costructuredChain F σ (F.map (𝟙 j)))) = _
    rw [costructuredChain_map]
    have hf : F.map (𝟙 j) ≫ f = f := by rw [F.map_id, Category.id_comp]
    rw [hf, costructuredChain_eta]
  right_inv β := by
    apply NatTrans.ext
    funext j
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, σ, hs, f⟩
    subst hs
    let j₀ := x.obj (Fin.last d.unop.len)
    have hnat := congrArg (fun φ => φ (barIdSimplex x (𝟙 j₀)))
      (NatTrans.congr_app (β.naturality f) d)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    have hnat' : (Z.map (F.map f)).app d ((β.app j₀).app d (barIdSimplex x (𝟙 j₀))) =
        (β.app j).app d (barIdSimplex x (𝟙 j₀ ≫ f)) := hnat.symm
    change (Z.map (F.map (x.map (𝟙 _)) ≫ F.map f)).app d
      ((β.app j₀).app d (barIdSimplex x (𝟙 j₀))) = _
    rw [x.map_id, F.map_id, Category.id_comp]
    exact hnat'.trans (congrArg (fun g => (β.app j).app d (barIdSimplex x g))
      (Category.id_comp f))

/-- Every frame bar presheaf `barOfFrame F` is projectively cofibrant in
`projectiveKanQuillenModelCategory C`. -/
theorem isCofibrant_barOfFrame (F : SmallSimplex.{u} ⥤ C) :
    letI := projectiveKanQuillenModelCategory C
    IsCofibrant (barOfFrame F) := by
  let := projectiveKanQuillenModelCategory C
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro Z₁ Z₂ q hq
  refine ⟨fun {f g} sq => ?_⟩
  let := projectiveKanQuillenModelCategory SmallSimplex.{u}
  have hWq : trivialFibrations (SmallSimplex.{u} ⥤ SSet.{u}) (Functor.whiskerLeft F q) := by
    rw [mem_trivialFibrations_iff] at hq ⊢
    rcases hq with ⟨hqf, hqw⟩
    rw [fibration_iff, projectiveKanQuillenModelCategory_fibrations] at hqf ⊢
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hqw ⊢
    exact ⟨fun j => hqf (F.obj j), fun j => hqw (F.obj j)⟩
  have hWcof : IsCofibrant frameWeight.{u} :=
    RelativeNerve.isCofibrant_leftAdjointFunctor_obj _
  have hllp : HasLiftingProperty (initial.to frameWeight.{u}) (Functor.whiskerLeft F q) :=
    (trivialFibrations_llp (C := SmallSimplex.{u} ⥤ SSet.{u}) ▸
      mem_cofibrations (initial.to frameWeight.{u})) _ hWq
  have sq' : CommSq (initial.to (F ⋙ Z₁)) (initial.to frameWeight.{u})
      (Functor.whiskerLeft F q) (barOfFrameHomEquiv F Z₂ g) :=
    ⟨initial.hom_ext _ _⟩
  let l' : frameWeight.{u} ⟶ F ⋙ Z₁ := sq'.lift
  refine ⟨⟨(barOfFrameHomEquiv F Z₁).symm l', initial.hom_ext _ _, ?_⟩⟩
  apply (barOfFrameHomEquiv F Z₂).injective
  have hcomp : barOfFrameHomEquiv F Z₂ ((barOfFrameHomEquiv F Z₁).symm l' ≫ q) =
      barOfFrameHomEquiv F Z₁ ((barOfFrameHomEquiv F Z₁).symm l') ≫ Functor.whiskerLeft F q := by
    apply NatTrans.ext
    funext j
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    dsimp [barOfFrameHomEquiv]
  rw [hcomp, Equiv.apply_symm_apply]
  exact sq'.fac_right

private theorem isFibrant_of_kanComplex_small (F : SmallSimplex.{u} ⥤ SSet.{u})
    (hF : ∀ i, (F.obj i).KanComplex) :
    letI := projectiveKanQuillenModelCategory SmallSimplex.{u}
    IsFibrant F := by
  let := projectiveKanQuillenModelCategory SmallSimplex.{u}
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
  intro i
  have : (F.obj i).KanComplex := hF i
  have h : IsTerminal ((⊤_ (SmallSimplex.{u} ⥤ SSet.{u})).obj i) :=
    terminalIsTerminal.isTerminalObj ((evaluation SmallSimplex.{u} SSet.{u}).obj i)
  have e : (terminal.from F).app i = terminal.from (F.obj i) ≫ h.from (⊤_ SSet.{u}) :=
    h.hom_ext _ _
  rw [e]
  have : IsIso (h.from (⊤_ SSet.{u})) := isIso_of_isTerminal terminalIsTerminal h _
  exact (fibrations SSet.{u}).comp_mem _ _ (mem_fibrations _) ((fibrations SSet.{u}).of_isIso _)

private def frameMappingHomEquiv (P F : SmallSimplex.{u} ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ simplicialPresheafMappingSpace P F) ≃ (presheafTensor P K ⟶ F) where
  toFun a :=
    { app V :=
        { app n := TypeCat.ofHom fun x =>
            ((a.app n x.2).app V).app n (x.1, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))
          naturality m n f := by
            apply ConcreteCategory.hom_ext
            intro x
            have ha := congrArg (fun φ => φ x.2) (a.naturality f)
            simp only [ConcreteCategory.comp_apply] at ha
            have hn := congrArg (fun φ => φ (x.1, SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))))
              (((a.app m x.2).app V).naturality f)
            simp only [ConcreteCategory.comp_apply] at hn
            have hsid : (stdSimplex.map f.unop).app n (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))) =
                (stdSimplex.obj m.unop).map f (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))) := by
              rw [← SSet.yonedaEquiv_comp, Category.id_comp]
              have hf := (SSet.yonedaEquiv_naturality f.unop (𝟙 (stdSimplex.obj m.unop))).symm
              simpa only [Category.comp_id, Quiver.Hom.op_unop] using hf
            change ((a.app n (K.map f x.2)).app V).app n
              ((P.obj V).map f x.1, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))) = _
            rw [ha]
            change ((a.app m x.2).app V).app n
              ((P.obj V).map f x.1,
                (stdSimplex.map f.unop).app n (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))) = _
            rw [hsid]
            exact hn }
      naturality V W f := by
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro x
        exact congrArg (fun φ => φ (x.1, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))))
          (NatTrans.congr_app ((a.app n x.2).naturality f) n) }
  invFun a :=
    { app n := TypeCat.ofHom fun x => presheafTensorMapRight P (SSet.yonedaEquiv.symm x) ≫ a
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply NatTrans.ext
        funext V
        change P.obj V ◁ SSet.yonedaEquiv.symm (K.map f x) ≫ _ =
          P.obj V ◁ stdSimplex.map f.unop ≫ P.obj V ◁ SSet.yonedaEquiv.symm x ≫ _
        have hy : stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x =
            SSet.yonedaEquiv.symm (K.map f x) := by
          simpa only [Quiver.Hom.op_unop] using SSet.yonedaEquiv_symm_naturality_left f.unop x
        rw [← hy, whiskerLeft_comp, Category.assoc] }
  left_inv a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    let f : m.unop ⟶ n.unop := stdSimplex.objEquiv z.2
    have hId : (stdSimplex.map f).app m (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))) = z.2 := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_map]
      exact Equiv.symm_apply_apply _ _
    have hx : (SSet.yonedaEquiv.symm x).app m z.2 = K.map f.op x :=
      SSet.yonedaEquiv_symm_app x z.2
    have ha := congrArg (fun φ => φ x) (a.naturality f.op)
    simp only [ConcreteCategory.comp_apply] at ha
    change ((a.app m ((SSet.yonedaEquiv.symm x).app m z.2)).app V).app m
      (z.1, SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))) = _
    rw [hx, ha]
    change ((a.app n x).app V).app m
      (z.1, (stdSimplex.map f).app m (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop)))) = _
    rw [hId]
    rfl
  right_inv a := by
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    change (a.app V).app n
      (z.1, (SSet.yonedaEquiv.symm z.2).app n (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))) = _
    rw [SSet.yonedaEquiv_symm_app_id]
    rfl

/-- Postcomposition invariance of `simplicialPresheafMappingSpace frameWeight`: any objectwise
geometric weak equivalence between objectwise Kan diagrams on `SmallSimplex.{u}` induces a
geometric weak equivalence on mapping spaces out of `frameWeight`. -/
theorem simplicialGeometricWeakEquivalences_mappingPostcomp_frameWeight
    {F G : SmallSimplex.{u} ⥤ SSet.{u}}
    (hF : ∀ i, (F.obj i).KanComplex) (hG : ∀ i, (G.obj i).KanComplex)
    (η : F ⟶ G) (hη : ∀ i, simplicialGeometricWeakEquivalences (η.app i)) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp frameWeight.{u} η) := by
  let := projectiveKanQuillenModelCategory SmallSimplex.{u}
  have htriv : ∀ {H₁ H₂ : SmallSimplex.{u} ⥤ SSet.{u}} (p : H₁ ⟶ H₂),
      Fibration p → WeakEquivalence p →
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp frameWeight.{u} p) := by
    intro H₁ H₂ p hpf hpw
    have hrlp : (monomorphisms SSet.{u}).rlp (simplicialPresheafMappingPostcomp frameWeight.{u} p) := by
      intro K L i hi
      let : Mono i := hi
      have hmonoTensor : Mono ((Over.mk (𝟙 (nerve SmallSimplex.{u}))).left ◁ i) := by
        have (d : SimplexCategoryᵒᵖ) :
            Mono (((Over.mk (𝟙 (nerve SmallSimplex.{u}))).left ◁ i).app d) := by
          rw [mono_iff_injective]
          rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ h
          have h1 : x₁ = x₂ := congrArg Prod.fst h
          have h2 : i.app d k₁ = i.app d k₂ := congrArg Prod.snd h
          have hinj : Function.Injective (i.app d) := (mono_iff_injective _).1 inferInstance
          exact Prod.ext h1 (hinj h2)
        exact NatTrans.mono_of_mono_app _
      have hcofOver : covariantCofibrations (nerve SmallSimplex.{u})
          (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u}))) i) :=
        (covariantCofibrations_iff _).2 hmonoTensor
      have hcofLeft : Cofibration (RelativeNerve.leftAdjointFunctor.map
          (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u}))) i)) := by
        rw [cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]
        exact RelativeNerve.projectiveCofibrations_leftAdjoint_map _ hcofOver
      have hsqIso : Arrow.mk (RelativeNerve.leftAdjointFunctor.map
            (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u}))) i)) ≅
          Arrow.mk (presheafTensorMapRight frameWeight.{u} i) :=
        Arrow.isoMk
          (RelativeNerve.leftAdjointTensorIso (Over.mk (𝟙 (nerve SmallSimplex.{u}))) K)
          (RelativeNerve.leftAdjointTensorIso (Over.mk (𝟙 (nerve SmallSimplex.{u}))) L)
          (RelativeNerve.leftAdjointTensorIso_hom_naturality_right
            (Over.mk (𝟙 (nerve SmallSimplex.{u}))) i)
      have hcofRight : Cofibration (presheafTensorMapRight frameWeight.{u} i) := by
        rw [cofibration_iff]
        exact ((cofibrations _).arrow_mk_iso_iff hsqIso).1 ((cofibration_iff _).1 hcofLeft)
      have hllp : HasLiftingProperty (presheafTensorMapRight frameWeight.{u} i) p :=
        hasLiftingProperty_of_wfs _ _ ((cofibration_iff _).1 hcofRight)
          ((mem_trivialFibrations_iff _).2 ⟨hpf, hpw⟩)
      refine ⟨fun {a b} sq => ?_⟩
      let eK := frameMappingHomEquiv frameWeight.{u} H₁ K
      let eL := frameMappingHomEquiv frameWeight.{u} H₂ L
      have hparam : ∀ {H : SmallSimplex.{u} ⥤ SSet.{u}}
          (m : L ⟶ simplicialPresheafMappingSpace frameWeight.{u} H),
          frameMappingHomEquiv frameWeight.{u} H K (i ≫ m) =
            presheafTensorMapRight frameWeight.{u} i ≫ frameMappingHomEquiv frameWeight.{u} H L m :=
        fun _ => rfl
      have hpost_eq : ∀ {M : SSet.{u}} (m : M ⟶ simplicialPresheafMappingSpace frameWeight.{u} H₁),
          frameMappingHomEquiv frameWeight.{u} H₂ M
              (m ≫ simplicialPresheafMappingPostcomp frameWeight.{u} p) =
            frameMappingHomEquiv frameWeight.{u} H₁ M m ≫ p :=
        fun _ => rfl
      have sq' : CommSq (eK a) (presheafTensorMapRight frameWeight.{u} i) p (eL b) := ⟨by
        rw [← hpost_eq, sq.w, hparam]⟩
      let l := (frameMappingHomEquiv frameWeight.{u} H₁ L).symm sq'.lift
      refine ⟨⟨l, ?_, ?_⟩⟩
      · apply eK.injective
        rw [hparam, Equiv.apply_symm_apply]
        exact sq'.fac_left
      · apply (frameMappingHomEquiv frameWeight.{u} H₂ L).injective
        rw [hpost_eq, Equiv.apply_symm_apply]
        exact sq'.fac_right
    rw [← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at hrlp
    exact hrlp.2
  have hIsFibF : IsFibrant F := isFibrant_of_kanComplex_small F hF
  have hIsFibG : IsFibrant G := isFibrant_of_kanComplex_small G hG
  have hWη : WeakEquivalence η := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact hη
  obtain ⟨h⟩ := (inferInstance : Nonempty (FibrantBrownFactorization η))
  have hr := htriv h.r inferInstance inferInstance
  have hp := htriv h.p inferInstance inferInstance
  have hpost_comp : ∀ {H₁ H₂ H₃ : SmallSimplex.{u} ⥤ SSet.{u}} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃),
      simplicialPresheafMappingPostcomp frameWeight.{u} (f ≫ g) =
        simplicialPresheafMappingPostcomp frameWeight.{u} f ≫
          simplicialPresheafMappingPostcomp frameWeight.{u} g := by
    intro H₁ H₂ H₃ f g
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro α
    exact (Category.assoc α f g).symm
  have hpost_id : ∀ (H : SmallSimplex.{u} ⥤ SSet.{u}),
      simplicialPresheafMappingPostcomp frameWeight.{u} (𝟙 H) = 𝟙 _ := by
    intro H
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro α
    exact Category.comp_id α
  have hi : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPostcomp frameWeight.{u} h.i) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ hr (by
      rw [← hpost_comp, h.i_r, hpost_id]
      exact simplicialGeometricWeakEquivalences.id_mem _)
  rw [← h.fac, hpost_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi hp

private theorem pre_trivialFibration_of_anodyne {A B Y : SSet.{u}} (i : A ⟶ B)
    (hi : Cofibration i) (hw : WeakEquivalence i) [IsFibrant Y] :
    trivialFibrations SSet.{u} ((MonoidalClosed.pre i).app Y) := by
  let (K : SSet.{u}) : (ihom K).IsRightAdjoint := (ihom.adjunction K).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
    i (terminal.from Y) terminalIsTerminal
  rw [← cofibrations_rlp]
  intro U V j hj
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
  have hP := (kanQuillen_cartesian_pushoutProduct P hi ((cofibration_iff j).2 hj)).2 (Or.inl hw)
  exact (show (fibrations SSet.{u}) (terminal.from Y) from mem_fibrations _)
    |> fun h => (trivialCofibrations_rlp (C := SSet.{u}) ▸ h) _ hP

private def constantIntoCotensor (A Y : SSet.{u}) : Y ⟶ (ihom A).obj Y :=
  curry (CartesianMonoidalCategory.snd A Y)

private theorem constantIntoCotensor_pre {A B Y : SSet.{u}} (i : A ⟶ B) :
    constantIntoCotensor B Y ≫ (MonoidalClosed.pre i).app Y = constantIntoCotensor A Y := by
  apply uncurry_injective
  rw [uncurry_pre_app, constantIntoCotensor, uncurry_curry, constantIntoCotensor, uncurry_curry]
  simp

private theorem isIso_constantIntoCotensor_point (Y : SSet.{u}) :
    IsIso (constantIntoCotensor (Δ[0] : SSet.{u}) Y) := by
  let A := (Δ[0] : SSet.{u})
  let e : tensorLeft A ≅ 𝟭 SSet.{u} := NatIso.ofComponents
    (fun Z => by
      have : IsIso (CartesianMonoidalCategory.snd A Z) :=
        (BinaryFan.isLimit_iff_isIso_snd SSet.stdSimplex.isTerminalObj₀ _).1
          ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct A Z⟩
      exact asIso (CartesianMonoidalCategory.snd A Z))
    (by intro X Z f; simp)
  let mate := conjugateIsoEquiv (Adjunction.id (C := SSet.{u})) (ihom.adjunction A) e
  change IsIso (curry (CartesianMonoidalCategory.snd A Y))
  have hm : mate.hom.app Y = curry (CartesianMonoidalCategory.snd A Y) := by
    change (conjugateEquiv (Adjunction.id (C := SSet.{u})) (ihom.adjunction A) e.hom).app Y = _
    rw [conjugateEquiv_apply_app, curry_eq]
    simp [e]
  rw [← hm]
  infer_instance

private def nervePointSmallSimplexZero : (Δ[0] : SSet.{u}) ⟶ nerve SmallSimplex.{u} where
  app d := TypeCat.ofHom fun _ => (Functor.const _).obj smallSimplexZero.{u}
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl

private theorem simplicialGeometricWeakEquivalences_constantIntoCotensor_nerveSmallSimplex
    (Y : SSet.{u}) (hY : Y.KanComplex) :
    simplicialGeometricWeakEquivalences (constantIntoCotensor (nerve SmallSimplex.{u}) Y) := by
  have : Y.KanComplex := hY
  have hN : IsWeaklyContractible (nerve SmallSimplex.{u}) :=
    isWeaklyContractible_nerve_of_isTerminal isTerminalSmallSimplexZero
  have hi : Cofibration nervePointSmallSimplexZero.{u} :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 (SSet.stdSimplex.isTerminalObj₀.mono_from _)
  have hw : WeakEquivalence nervePointSmallSimplexZero.{u} :=
    (weakEquivalence_iff _).2
      (simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
        (isWeaklyContractible_stdSimplex ⦋0⦌) hN)
  have hpre : WeakEquivalence ((MonoidalClosed.pre nervePointSmallSimplexZero.{u}).app Y) :=
    ((mem_trivialFibrations_iff _).1 (pre_trivialFibration_of_anodyne _ hi hw)).2
  have := isIso_constantIntoCotensor_point Y
  exact (weakEquivalence_iff _).1
    (weakEquivalence_of_postcomp_of_fac (constantIntoCotensor_pre nervePointSmallSimplexZero.{u}))

private def constDiagramCocone (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (α : presheafTensor frameWeight.{u} (stdSimplex.obj n.unop) ⟶
      (Functor.const SmallSimplex.{u}).obj Y) :
    Cocone (RelativeNerve.leftAdjointFunctor.obj
      (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
        (stdSimplex.obj n.unop))) where
  pt := Y
  ι :=
    { app := fun j =>
        (RelativeNerve.leftAdjointTensorIso (Over.mk (𝟙 (nerve SmallSimplex.{u})))
          (stdSimplex.obj n.unop)).hom.app j ≫ α.app j
      naturality := fun j₁ j₂ f => by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro s
        exact congrArg
          (fun φ => φ (((RelativeNerve.leftAdjointTensorIso (Over.mk (𝟙 (nerve SmallSimplex.{u})))
            (stdSimplex.obj n.unop)).hom.app j₁).app d s))
          (NatTrans.congr_app (α.naturality f) d) }

/-- Mapping space out of `frameWeight` into a constant diagram `(Functor.const _).obj Y` is
naturally isomorphic to the internal hom `(ihom (nerve SmallSimplex.{u})).obj Y`. -/
private def constDiagramMappingIso (Y : SSet.{u}) :
    simplicialPresheafMappingSpace frameWeight.{u} ((Functor.const SmallSimplex.{u}).obj Y) ≅
      (ihom (nerve SmallSimplex.{u})).obj Y :=
  NatIso.ofComponents
    (fun n =>
      { hom := TypeCat.ofHom fun α =>
          SSet.yonedaEquiv (curry
            ((RelativeNerve.leftAdjointIsColimit
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj n.unop))).desc (constDiagramCocone Y n α)))
        inv := TypeCat.ofHom fun x =>
          { app := fun j =>
              (RelativeNerve.leftAdjointValueToInput (Over.mk (𝟙 (nerve SmallSimplex.{u}))) j ▷
                stdSimplex.obj n.unop) ≫ uncurry (SSet.yonedaEquiv.symm x)
            naturality := fun j₁ j₂ f => by
              have hval : frameWeight.{u}.map f ≫
                  RelativeNerve.leftAdjointValueToInput (Over.mk (𝟙 (nerve SmallSimplex.{u}))) j₂ =
                  RelativeNerve.leftAdjointValueToInput (Over.mk (𝟙 (nerve SmallSimplex.{u}))) j₁ :=
                (RelativeNerve.leftAdjointCocone (Over.mk (𝟙 (nerve SmallSimplex.{u})))).w f
              change (frameWeight.{u}.map f ▷ stdSimplex.obj n.unop) ≫
                  (RelativeNerve.leftAdjointValueToInput _ j₂ ▷ stdSimplex.obj n.unop ≫
                    uncurry (SSet.yonedaEquiv.symm x)) =
                (RelativeNerve.leftAdjointValueToInput _ j₁ ▷ stdSimplex.obj n.unop ≫
                  uncurry (SSet.yonedaEquiv.symm x)) ≫ 𝟙 Y
              rw [Category.comp_id, ← Category.assoc, ← comp_whiskerRight, hval] }
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro α
          apply NatTrans.ext
          funext j
          apply NatTrans.ext
          funext d
          apply ConcreteCategory.hom_ext
          rintro ⟨⟨x, σ, hs, f⟩, k⟩
          subst hs
          change (((RelativeNerve.leftAdjointValueToInput _ j ▷ stdSimplex.obj n.unop) ≫
            uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry
              ((RelativeNerve.leftAdjointIsColimit
                (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                  (stdSimplex.obj n.unop))).desc (constDiagramCocone Y n α)))))).app d)
            (barIdSimplex x f, k) = (α.app j).app d (barIdSimplex x f, k)
          rw [Equiv.symm_apply_apply, uncurry_curry]
          let j₀ := x.obj (Fin.last d.unop.len)
          let s₀ : RelativeNerve.LeftAdjointSimplex
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj n.unop)) j₀ d := ⟨(x, k), x, rfl, 𝟙 j₀⟩
          have hfac := congrArg (fun φ => φ s₀)
            (NatTrans.congr_app ((RelativeNerve.leftAdjointIsColimit
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj n.unop))).fac (constDiagramCocone Y n α) j₀) d)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hfac
          have hnat := congrArg (fun φ => φ (barIdSimplex x (𝟙 j₀), k))
            (NatTrans.congr_app (α.naturality f) d)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
          have hnat' : (α.app j).app d (barIdSimplex x (𝟙 j₀ ≫ f), k) =
              (α.app j₀).app d (barIdSimplex x (𝟙 j₀), k) := hnat
          rw [Category.id_comp] at hnat'
          change ((RelativeNerve.leftAdjointIsColimit _).desc (constDiagramCocone Y n α)).app d
            (x, k) = (α.app j).app d (barIdSimplex x f, k)
          exact hfac.trans hnat'.symm
        inv_hom_id := by
          apply ConcreteCategory.hom_ext
          intro x
          apply SSet.yonedaEquiv.symm.injective
          change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) = SSet.yonedaEquiv.symm x
          rw [Equiv.symm_apply_apply]
          apply uncurry_injective
          rw [uncurry_curry]
          apply (RelativeNerve.leftAdjointIsColimit
            (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
              (stdSimplex.obj n.unop))).hom_ext
          intro j
          rw [(RelativeNerve.leftAdjointIsColimit _).fac]
          apply NatTrans.ext
          funext d
          apply ConcreteCategory.hom_ext
          rintro ⟨⟨σ, τ⟩, b, hb, f⟩
          dsimp [constDiagramCocone, RelativeNerve.leftAdjointTensorIso,
            RelativeNerve.leftAdjointValueToInput]
          rfl })
    (fun {m n} a => by
      apply ConcreteCategory.hom_ext
      intro α
      let α' : presheafTensor frameWeight.{u} (stdSimplex.obj m.unop) ⟶
          (Functor.const SmallSimplex.{u}).obj Y := α
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) =
        SSet.yonedaEquiv.symm (((ihom (nerve SmallSimplex.{u})).obj Y).map a
          (SSet.yonedaEquiv (curry
            ((RelativeNerve.leftAdjointIsColimit
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj m.unop))).desc (constDiagramCocone Y m α')))))
      rw [Equiv.symm_apply_apply]
      have hnat : SSet.yonedaEquiv.symm (((ihom (nerve SmallSimplex.{u})).obj Y).map a
          (SSet.yonedaEquiv (curry
            ((RelativeNerve.leftAdjointIsColimit
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj m.unop))).desc (constDiagramCocone Y m α'))))) =
          stdSimplex.map a.unop ≫ curry
            ((RelativeNerve.leftAdjointIsColimit
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj m.unop))).desc (constDiagramCocone Y m α')) := by
        have h := SSet.yonedaEquiv_naturality a.unop
          (curry (show nerve SmallSimplex.{u} ⊗ stdSimplex.obj m.unop ⟶ Y from
            (RelativeNerve.leftAdjointIsColimit
              (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.obj m.unop))).desc (constDiagramCocone Y m α')))
        rw [Quiver.Hom.op_unop] at h
        exact (congrArg SSet.yonedaEquiv.symm h).trans (Equiv.symm_apply_apply _ _)
      rw [hnat]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
      apply (RelativeNerve.leftAdjointIsColimit
        (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
          (stdSimplex.obj n.unop))).hom_ext
      intro j
      rw [(RelativeNerve.leftAdjointIsColimit _).fac]
      have hfac := (RelativeNerve.leftAdjointIsColimit
        (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
          (stdSimplex.obj m.unop))).fac (constDiagramCocone Y m α') j
      have hnat2 := RelativeNerve.leftAdjointTensorIso_hom_naturality_right
        (Over.mk (𝟙 (nerve SmallSimplex.{u}))) (stdSimplex.map a.unop)
      have hnat3 := NatTrans.congr_app hnat2 j
      simp only [NatTrans.comp_app] at hnat3
      have hcoc : (RelativeNerve.leftAdjointCocone
            (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
              (stdSimplex.obj n.unop))).ι.app j ≫
          (nerve SmallSimplex.{u} ◁ stdSimplex.map a.unop) =
          (RelativeNerve.leftAdjointFunctor.map
            (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u})))
              (stdSimplex.map a.unop))).app j ≫
          (RelativeNerve.leftAdjointCocone
            (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u})))
              (stdSimplex.obj m.unop))).ι.app j := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨σ, τ⟩, b, hb, f⟩
        rfl
      change (RelativeNerve.leftAdjointTensorIso _ (stdSimplex.obj n.unop)).hom.app j ≫
          ((presheafTensorMapRight frameWeight.{u} (stdSimplex.map a.unop)).app j ≫ α'.app j) =
        (RelativeNerve.leftAdjointCocone _).ι.app j ≫ (nerve SmallSimplex.{u} ◁ stdSimplex.map a.unop) ≫
          (RelativeNerve.leftAdjointIsColimit _).desc (constDiagramCocone Y m α')
      calc (RelativeNerve.leftAdjointTensorIso _ (stdSimplex.obj n.unop)).hom.app j ≫
            ((presheafTensorMapRight frameWeight.{u} (stdSimplex.map a.unop)).app j ≫ α'.app j)
        _ = ((RelativeNerve.leftAdjointTensorIso _ (stdSimplex.obj n.unop)).hom.app j ≫
              (presheafTensorMapRight frameWeight.{u} (stdSimplex.map a.unop)).app j) ≫ α'.app j :=
          (Category.assoc _ _ _).symm
        _ = ((RelativeNerve.leftAdjointFunctor.map
              (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.map a.unop))).app j ≫
            (RelativeNerve.leftAdjointTensorIso _ (stdSimplex.obj m.unop)).hom.app j) ≫ α'.app j := by
          rw [← hnat3]
        _ = (RelativeNerve.leftAdjointFunctor.map
              (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.map a.unop))).app j ≫ (constDiagramCocone Y m α').ι.app j :=
          Category.assoc _ _ _
        _ = (RelativeNerve.leftAdjointFunctor.map
              (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.map a.unop))).app j ≫
            ((RelativeNerve.leftAdjointCocone _).ι.app j ≫
              (RelativeNerve.leftAdjointIsColimit _).desc (constDiagramCocone Y m α')) := by
          rw [hfac]
        _ = ((RelativeNerve.leftAdjointFunctor.map
              (RelativeNerve.overTensorMapRight (Over.mk (𝟙 (nerve SmallSimplex.{u})))
                (stdSimplex.map a.unop))).app j ≫
            (RelativeNerve.leftAdjointCocone _).ι.app j) ≫
            (RelativeNerve.leftAdjointIsColimit _).desc (constDiagramCocone Y m α') :=
          (Category.assoc _ _ _).symm
        _ = ((RelativeNerve.leftAdjointCocone _).ι.app j ≫
              (nerve SmallSimplex.{u} ◁ stdSimplex.map a.unop)) ≫
            (RelativeNerve.leftAdjointIsColimit _).desc (constDiagramCocone Y m α') := by
          rw [← hcoc]
        _ = (RelativeNerve.leftAdjointCocone _).ι.app j ≫
            (nerve SmallSimplex.{u} ◁ stdSimplex.map a.unop) ≫
            (RelativeNerve.leftAdjointIsColimit _).desc (constDiagramCocone Y m α') :=
          Category.assoc _ _ _ )

/-- The discrete corepresentable simplicial functor `X ↦ discreteSSet (p ⟶ X)` on `C`. -/
def representableDiscrete (p : C) : C ⥤ SSet.{u} where
  obj X := discreteSSet (p ⟶ X)
  map f := discreteSSetMap (· ≫ f)
  map_id X := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro g
    exact Category.comp_id g
  map_comp f g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro h
    exact (Category.assoc h f g).symm

/-- Every discrete corepresentable functor `representableDiscrete p` is projectively cofibrant. -/
theorem isCofibrant_representableDiscrete (p : C) :
    letI := projectiveKanQuillenModelCategory C
    IsCofibrant (representableDiscrete p) := by
  let := projectiveKanQuillenModelCategory C
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro Z₁ Z₂ q hq
  refine ⟨fun {f g} sq => ?_⟩
  rw [mem_trivialFibrations_iff] at hq
  rcases hq with ⟨hqf, hqw⟩
  rw [fibration_iff, projectiveKanQuillenModelCategory_fibrations] at hqf
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hqw
  have htrivp : trivialFibrations SSet.{u} (q.app p) :=
    (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 (hqf p), (weakEquivalence_iff _).2 (hqw p)⟩
  rw [← cofibrations_rlp] at htrivp
  have hcof0 : Cofibration ((SSet.boundary 0).ι : (∂Δ[0] : SSet.{u}) ⟶ Δ[0]) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have h0 : HasLiftingProperty ((SSet.boundary 0).ι : (∂Δ[0] : SSet.{u}) ⟶ Δ[0]) (q.app p) :=
    htrivp _ ((cofibration_iff _).1 hcof0)
  have hEmpty0 : ∀ (d : SimplexCategoryᵒᵖ), IsEmpty ((∂Δ[0] : SSet.{u}).obj d) := fun d =>
    ⟨fun x => x.2 fun i => ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩⟩
  let fromEmpty : (∂Δ[0] : SSet.{u}) ⟶ Z₁.obj p :=
    { app := fun d => TypeCat.ofHom fun x => (hEmpty0 d).elim x
      naturality := fun d _ _ => by
        apply ConcreteCategory.hom_ext
        intro x
        exact (hEmpty0 d).elim x }
  let z₂ : (Z₂.obj p).obj (op ⦋0⦌) := (g.app p).app (op ⦋0⦌) (𝟙 p)
  have sq0 : CommSq fromEmpty
      ((SSet.boundary 0).ι : (∂Δ[0] : SSet.{u}) ⟶ Δ[0]) (q.app p)
      (SSet.yonedaEquiv.symm z₂) := by
    refine ⟨?_⟩
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact (hEmpty0 d).elim x
  let z₁ : (Z₁.obj p).obj (op ⦋0⦌) := SSet.yonedaEquiv sq0.lift
  have hz₁ : (q.app p).app (op ⦋0⦌) z₁ = z₂ := by
    have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Z₂.obj p => SSet.yonedaEquiv φ) sq0.fac_right
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  let l : representableDiscrete p ⟶ Z₁ :=
    { app := fun X =>
        { app := fun d => TypeCat.ofHom fun h =>
            (Z₁.map h).app d ((Z₁.obj p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z₁)
          naturality := fun d e a => by
            apply ConcreteCategory.hom_ext
            intro h
            have hnat := congrArg
              (fun φ => φ ((Z₁.obj p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z₁))
              ((Z₁.map h).naturality a)
            have hconst : (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ a =
                (SimplexCategory.const e.unop ⦋0⦌ 0).op := by
              apply Quiver.Hom.unop_inj
              apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext k
              exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
            change (Z₁.map h).app e ((Z₁.obj p).map (SimplexCategory.const e.unop ⦋0⦌ 0).op z₁) =
              (Z₁.obj X).map a ((Z₁.map h).app d
                ((Z₁.obj p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z₁))
            rw [← hconst, (Z₁.obj p).map_comp]
            exact hnat }
      naturality := fun X Y k => by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro h
        change (Z₁.map (h ≫ k)).app d _ = _
        rw [Z₁.map_comp]
        rfl }
  refine ⟨⟨l, initial.hom_ext _ _, ?_⟩⟩
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro h
  have hqnat := congrArg
    (fun φ => φ ((Z₁.obj p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z₁))
    (NatTrans.congr_app (q.naturality h) d)
  have hqapp := congrArg (fun φ => φ z₁)
    ((q.app p).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
  have hgnat := congrArg (fun φ => φ (𝟙 p)) (NatTrans.congr_app (g.naturality h) d)
  have hgapp := congrArg (fun φ => φ (𝟙 p))
    ((g.app p).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hqnat hqapp hgnat hgapp
  change (q.app X).app d ((Z₁.map h).app d _) = (g.app X).app d h
  rw [hqnat, hqapp, hz₁]
  change (Z₂.map h).app d ((Z₂.obj p).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
    ((g.app p).app (op ⦋0⦌) (𝟙 p))) = _
  rw [← hgapp]
  change (Z₂.map h).app d ((g.app p).app d (𝟙 p)) = _
  have hgnat' : (Z₂.map h).app d ((g.app p).app d (𝟙 p)) = (g.app X).app d (𝟙 p ≫ h) := hgnat.symm
  rw [hgnat', Category.id_comp]

/-- Yoneda isomorphism `Map(representableDiscrete p, Z) ≅ Z.obj p`. -/
def representableMappingIso (p : C) (Z : C ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace (representableDiscrete p) Z ≅ Z.obj p :=
  NatIso.ofComponents
    (fun n =>
      { hom := TypeCat.ofHom fun α =>
          (α.app p).app n (𝟙 p, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))
        inv := TypeCat.ofHom fun x =>
          { app := fun X =>
              { app := fun d => TypeCat.ofHom fun q =>
                  (Z.map q.1).app d ((Z.obj p).map (stdSimplex.objEquiv q.2).op x)
                naturality := fun d e a => by
                  apply ConcreteCategory.hom_ext
                  rintro ⟨h, σ⟩
                  have hnat := congrArg (fun φ => φ ((Z.obj p).map (stdSimplex.objEquiv σ).op x))
                    ((Z.map h).naturality a)
                  have heq : (stdSimplex.objEquiv ((stdSimplex.obj n.unop).map a σ)).op =
                      (stdSimplex.objEquiv σ).op ≫ a := by
                    apply Quiver.Hom.unop_inj
                    rfl
                  change (Z.map h).app e
                    ((Z.obj p).map (stdSimplex.objEquiv ((stdSimplex.obj n.unop).map a σ)).op x) =
                    (Z.obj X).map a ((Z.map h).app d ((Z.obj p).map (stdSimplex.objEquiv σ).op x))
                  rw [heq, Functor.map_comp]
                  exact hnat }
            naturality := fun X Y k => by
              apply NatTrans.ext
              funext d
              apply ConcreteCategory.hom_ext
              rintro ⟨h, σ⟩
              change (Z.map (h ≫ k)).app d _ = _
              rw [Z.map_comp]
              rfl }
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro α
          apply NatTrans.ext
          funext X
          apply NatTrans.ext
          funext d
          apply ConcreteCategory.hom_ext
          rintro ⟨h, σ⟩
          let φ : d.unop ⟶ n.unop := stdSimplex.objEquiv σ
          have hαX := congrArg (fun ψ => ψ (𝟙 p, σ)) (NatTrans.congr_app (α.naturality h) d)
          have hαp := congrArg (fun ψ => ψ (𝟙 p, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))))
            ((α.app p).naturality φ.op)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hαX hαp
          have hσ : (stdSimplex.obj n.unop).map φ.op
              (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))) = σ := by
            have h1 := SSet.yonedaEquiv_naturality φ (𝟙 (stdSimplex.{u}.obj n.unop))
            rw [Category.comp_id, SSet.yonedaEquiv_map] at h1
            exact h1.trans (Equiv.symm_apply_apply stdSimplex.objEquiv.{u} σ)
          change (Z.map h).app d ((Z.obj p).map φ.op
            ((α.app p).app n (𝟙 p, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))))) =
            (α.app X).app d (h, σ)
          rw [← hαp]
          change (Z.map h).app d ((α.app p).app d
            (𝟙 p, (stdSimplex.obj n.unop).map φ.op
              (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))))) = _
          rw [hσ, ← hαX]
          change (α.app X).app d (𝟙 p ≫ h, σ) = _
          rw [Category.id_comp]
        inv_hom_id := by
          apply ConcreteCategory.hom_ext
          intro x
          have hid : stdSimplex.objEquiv.{u} (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))) =
              𝟙 n.unop :=
            stdSimplex.objEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; rfl)
          change (Z.map (𝟙 p)).app n ((Z.obj p).map (stdSimplex.objEquiv.{u} _).op x) = x
          rw [Z.map_id, hid, op_id, (Z.obj p).map_id]
          rfl })
    (fun {m n} a => by
      apply ConcreteCategory.hom_ext
      intro α
      have hnat := congrArg (fun ψ => ψ (𝟙 p, SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))))
        ((α.app p).naturality a)
      have hσ : (stdSimplex.map a.unop).app n (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))) =
          (stdSimplex.obj m.unop).map a (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))) := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]
        have hf := (SSet.yonedaEquiv_naturality a.unop (𝟙 (stdSimplex.obj m.unop))).symm
        simpa only [Category.comp_id, Quiver.Hom.op_unop] using hf
      change (α.app p).app n
        (𝟙 p, (stdSimplex.map a.unop).app n (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))) =
        (Z.obj p).map a ((α.app p).app m (𝟙 p, SSet.yonedaEquiv (𝟙 (stdSimplex.obj m.unop))))
      rw [hσ]
      exact hnat)

/-- Inclusion of `representableDiscrete p` into the constant-frame bar presheaf
`barOfFrame ((Functor.const SmallSimplex.{u}).obj p)` at `smallSimplexZero`. -/
def sectionAtZero (p : C) :
    representableDiscrete p ⟶ barOfFrame ((Functor.const SmallSimplex.{u}).obj p) where
  app X :=
    { app := fun d => TypeCat.ofHom fun f =>
        costructuredChain ((Functor.const SmallSimplex.{u}).obj p)
          ((Functor.const _).obj smallSimplexZero.{u}) f
      naturality := fun d e a => by
        apply ConcreteCategory.hom_ext
        intro f
        have h := costructuredChain_restrict ((Functor.const SmallSimplex.{u}).obj p) a
          ((Functor.const _).obj smallSimplexZero.{u}) f
        change costructuredChain ((Functor.const SmallSimplex.{u}).obj p)
            ((Functor.const _).obj smallSimplexZero.{u}) f =
          (nerve (CostructuredArrow ((Functor.const SmallSimplex.{u}).obj p) X)).map a
            (costructuredChain ((Functor.const SmallSimplex.{u}).obj p)
              ((Functor.const _).obj smallSimplexZero.{u}) f)
        rw [← h]
        congr 1
        exact (Category.id_comp f).symm }
  naturality X Y g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro f
    exact (costructuredChain_map ((Functor.const SmallSimplex.{u}).obj p)
      ((Functor.const _).obj smallSimplexZero.{u}) f g).symm

/-- Constant-section map `Z.obj p ⟶ Map(barOfFrame (const p), Z)`, left-inverse to
evaluation along `sectionAtZero p`. -/
private def constMapToConstBar (p : C) (Z : C ⥤ SSet.{u}) :
    Z.obj p ⟶ simplicialPresheafMappingSpace
      (barOfFrame ((Functor.const SmallSimplex.{u}).obj p)) Z where
  app n := TypeCat.ofHom fun x =>
    { app := fun X =>
        { app := fun d => TypeCat.ofHom fun q =>
            (Z.map (q.1.obj (Fin.last d.unop.len)).hom).app d
              ((Z.obj p).map (stdSimplex.objEquiv q.2).op x)
          naturality := fun d e a => by
            apply ConcreteCategory.hom_ext
            rintro ⟨τ, σ⟩
            let j₀ := (τ.obj (Fin.last d.unop.len)).hom
            have hf₁ : (((nerve (CostructuredArrow ((Functor.const SmallSimplex.{u}).obj p) X)).map a τ).obj
                (Fin.last e.unop.len)).hom = j₀ := by
              have h := costructured_last_restrict_hom ((Functor.const SmallSimplex.{u}).obj p) a τ
              simpa [Category.id_comp] using h
            have hnat := congrArg (fun φ => φ ((Z.obj p).map (stdSimplex.objEquiv σ).op x))
              ((Z.map j₀).naturality a)
            have heq : (stdSimplex.objEquiv ((stdSimplex.obj n.unop).map a σ)).op =
                (stdSimplex.objEquiv σ).op ≫ a := by
              apply Quiver.Hom.unop_inj
              rfl
            change (Z.map (((nerve _).map a τ).obj (Fin.last e.unop.len)).hom).app e
              ((Z.obj p).map (stdSimplex.objEquiv ((stdSimplex.obj n.unop).map a σ)).op x) =
              (Z.obj X).map a ((Z.map j₀).app d ((Z.obj p).map (stdSimplex.objEquiv σ).op x))
            rw [hf₁, heq, Functor.map_comp]
            exact hnat }
      naturality := fun X Y g => by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨τ, σ⟩
        change (Z.map ((τ.obj (Fin.last d.unop.len)).hom ≫ g)).app d _ = _
        rw [Z.map_comp]
        rfl }
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro x
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨τ, σ⟩
    have heq : a ≫ (stdSimplex.objEquiv σ).op =
        (stdSimplex.objEquiv ((stdSimplex.map a.unop).app d σ)).op := by
      apply Quiver.Hom.unop_inj
      rfl
    change (Z.map (τ.obj (Fin.last d.unop.len)).hom).app d
      ((Z.obj p).map (stdSimplex.objEquiv σ).op ((Z.obj p).map a x)) =
      (Z.map (τ.obj (Fin.last d.unop.len)).hom).app d
        ((Z.obj p).map (stdSimplex.objEquiv ((stdSimplex.map a.unop).app d σ)).op x)
    rw [← heq, Functor.map_comp]
    rfl

private theorem constMapToConstBar_comp_eval (p : C) (Z : C ⥤ SSet.{u}) :
    constMapToConstBar p Z ≫
      (simplicialPresheafMappingPrecomp Z (sectionAtZero p) ≫
        (representableMappingIso p Z).hom) = 𝟙 (Z.obj p) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  have hid : stdSimplex.objEquiv.{u} (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop))) = 𝟙 n.unop :=
    stdSimplex.objEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; rfl)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
    ConcreteCategory.id_apply, constMapToConstBar, simplicialPresheafMappingPrecomp,
    sectionAtZero, representableMappingIso, NatIso.ofComponents_hom_app]
  change (Z.map (𝟙 p ≫ 𝟙 p)).app n
    ((Z.obj p).map (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))).op x) =
    x
  rw [Category.id_comp, Z.map_id, hid, op_id, (Z.obj p).map_id]
  rfl

private def constCompMappingIso (p : C) (Z : C ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace frameWeight.{u}
        (((Functor.const SmallSimplex.{u}).obj p) ⋙ Z) ≅
      simplicialPresheafMappingSpace frameWeight.{u}
        ((Functor.const SmallSimplex.{u}).obj (Z.obj p)) where
  hom := simplicialPresheafMappingPostcomp frameWeight.{u}
    (Functor.constComp SmallSimplex.{u} p Z).hom
  inv := simplicialPresheafMappingPostcomp frameWeight.{u}
    (Functor.constComp SmallSimplex.{u} p Z).inv
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext j; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    rfl
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext j; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    rfl

private theorem constMapToConstBar_comp_iso (p : C) (Z : C ⥤ SSet.{u}) :
    constMapToConstBar p Z ≫
      (barOfFrameMappingIso ((Functor.const SmallSimplex.{u}).obj p) Z).hom ≫
      (constCompMappingIso p Z).hom ≫
      (constDiagramMappingIso (Z.obj p)).hom =
      constantIntoCotensor (nerve SmallSimplex.{u}) (Z.obj p) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  have h1 : SSet.yonedaEquiv.symm ((constantIntoCotensor (nerve SmallSimplex.{u})
      (Z.obj p)).app n x) =
      SSet.yonedaEquiv.symm x ≫ constantIntoCotensor (nerve SmallSimplex.{u}) (Z.obj p) := by
    rw [SSet.yonedaEquiv_symm_comp]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, constDiagramMappingIso,
    NatIso.ofComponents_hom_app]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) = _
  rw [Equiv.symm_apply_apply, h1]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, constantIntoCotensor, uncurry_curry]
  apply (RelativeNerve.leftAdjointIsColimit
    (RelativeNerve.overTensor (Over.mk (𝟙 (nerve SmallSimplex.{u}))) (stdSimplex.obj n.unop))).hom_ext
  intro j
  rw [(RelativeNerve.leftAdjointIsColimit _).fac]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨σ, τ⟩, b, hb, f⟩
  dsimp [constDiagramCocone, constMapToConstBar, barOfFrameMappingIso, constCompMappingIso,
    barOfFrameTensorEquiv, simplicialPresheafMappingPostcomp, RelativeNerve.leftAdjointTensorIso,
    RelativeNerve.leftAdjointValueToInput, Functor.constComp]
  change (Z.map (𝟙 p ≫ 𝟙 p)).app d ((Z.obj p).map (stdSimplex.objEquiv τ).op x) =
    (SSet.yonedaEquiv.symm x).app d τ
  rw [Category.id_comp, Z.map_id]
  exact (SSet.yonedaEquiv_symm_app x τ).symm

/-- For any object `p : C` and functor `Z : C ⥤ SSet.{u}` with `(Z.obj p).KanComplex`,
evaluating `Map(barOfFrame (const p), Z)` along `sectionAtZero p` is a simplicial geometric weak
equivalence. -/
theorem simplicialGeometricWeakEquivalences_sectionAtZero_eval (p : C) (Z : C ⥤ SSet.{u})
    (hZp : (Z.obj p).KanComplex) :
    simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp Z (sectionAtZero p) ≫
        (representableMappingIso p Z).hom) := by
  have hc : simplicialGeometricWeakEquivalences (constMapToConstBar p Z) := by
    have hconst := simplicialGeometricWeakEquivalences_constantIntoCotensor_nerveSmallSimplex
      (Z.obj p) hZp
    rw [← constMapToConstBar_comp_iso p Z] at hconst
    have hiso : simplicialGeometricWeakEquivalences
        ((barOfFrameMappingIso ((Functor.const SmallSimplex.{u}).obj p) Z).hom ≫
          (constCompMappingIso p Z).hom ≫
          (constDiagramMappingIso (Z.obj p)).hom) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso _)
          (simplicialGeometricWeakEquivalences.of_isIso _))
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hiso hconst
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ hc (by
    rw [constMapToConstBar_comp_eval]
    exact simplicialGeometricWeakEquivalences.id_mem _)

end GenericBarOfFrame

section AbelianBarCriterion

variable {A : Type u} [SmallCategory A] [Abelian A]

/-- The cosimplicial stalk frame `⦋n⦌ ↦ tensor Δ[n] (const P)` indexed by `SmallSimplex.{u}`. -/
abbrev stalkFrame (P : A) : SmallSimplex.{u} ⥤ SimplicialObject A where
  obj i := tensor (SSet.stdSimplex.{0}.obj (AsSmall.down.obj i))
    ((Functor.const SimplexCategoryᵒᵖ).obj P)
  map α := tensorMap (SSet.stdSimplex.{0}.map (AsSmall.down.map α))
    (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj P))
  map_id i := by
    have hid : SSet.stdSimplex.{0}.map (AsSmall.down.map (𝟙 i)) =
        𝟙 (SSet.stdSimplex.{0}.obj (AsSmall.down.obj i)) := by
      rw [AsSmall.down.map_id]
      exact SSet.stdSimplex.{0}.map_id _
    change tensorMap (SSet.stdSimplex.{0}.map (AsSmall.down.map (𝟙 i)))
      (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj P)) = 𝟙 _
    rw [hid]
    exact tensorMap_id _ _
  map_comp α β := by
    have hcomp : SSet.stdSimplex.{0}.map (AsSmall.down.map (α ≫ β)) =
        SSet.stdSimplex.{0}.map (AsSmall.down.map α) ≫
          SSet.stdSimplex.{0}.map (AsSmall.down.map β) := by
      rw [AsSmall.down.map_comp]
      exact SSet.stdSimplex.{0}.map_comp _ _
    change tensorMap (SSet.stdSimplex.{0}.map (AsSmall.down.map (α ≫ β)))
      (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj P)) = _
    rw [hcomp, ← tensorMap_comp, Category.id_comp]

/-- The collapse natural transformation `stalkFrame P ⟶ const (const P)`, whose every component
is a normalized quasi-isomorphism by `quasiIso_normalizedMooreComplex_collapse`. -/
def collapseNatTrans (P : A) :
    stalkFrame P ⟶
      (Functor.const SmallSimplex.{u}).obj ((Functor.const SimplexCategoryᵒᵖ).obj P) where
  app i := collapse (SSet.stdSimplex.{0}.obj (AsSmall.down.obj i))
    ((Functor.const SimplexCategoryᵒᵖ).obj P)
  naturality i j α := by
    change parameter (SSet.stdSimplex.{0}.map (AsSmall.down.map α))
      (collapse (SSet.stdSimplex.{0}.obj (AsSmall.down.obj j))
        ((Functor.const SimplexCategoryᵒᵖ).obj P)) =
      collapse (SSet.stdSimplex.{0}.obj (AsSmall.down.obj i))
        ((Functor.const SimplexCategoryᵒᵖ).obj P) ≫ 𝟙 _
    rw [Category.comp_id, parameter_collapse]

/-- Every component of `collapseNatTrans P` is a normalized quasi-isomorphism. -/
theorem quasiIso_collapseNatTrans_app (P : A) (i : SmallSimplex.{u}) :
    QuasiIso ((normalizedMooreComplex A).map ((collapseNatTrans P).app i)) :=
  quasiIso_normalizedMooreComplex_collapse.{u, u, 0} (AsSmall.down.obj i)
    ((Functor.const SimplexCategoryᵒᵖ).obj P)

/-- The simplicial bar functor `barFunctor P : SimplicialObject A ⥤ SSet.{u}` resolving
`degreeHomFunctor P`, defined for an arbitrary object `P : A` (no `[Projective P]` required). -/
abbrev barFunctor (P : A) : SimplicialObject A ⥤ SSet.{u} :=
  barOfFrame (stalkFrame P)

/-- `barFunctor P` is projectively cofibrant in `projectiveKanQuillenModelCategory (SimplicialObject A)`. -/
theorem isCofibrant_barFunctor (P : A) :
    letI := projectiveKanQuillenModelCategory (SimplicialObject A)
    IsCofibrant (barFunctor P) :=
  isCofibrant_barOfFrame (stalkFrame P)

/-- The bundled degreewise-Hom functor `X ↦ degreeHom P X` from `SimplicialObject A` to `SSet.{u}`. -/
abbrev degreeHomFunctor (P : A) : SimplicialObject A ⥤ SSet.{u} where
  obj X := degreeHom P X
  map f := degreeHomMap P f
  map_id X := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro g
    exact Category.comp_id g
  map_comp f g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro h
    exact (Category.assoc h (f.app d) (g.app d)).symm

abbrev costructuredStalkTo (P : A) (X : SimplicialObject A) :
    CostructuredArrow (stalkFrame P) X ⥤ CategoryOfSimplices (degreeHom P X) where
  obj y :=
    CategoryOfSimplices.mk (n := (AsSmall.down.obj y.left).len)
      ((SSet.yonedaEquiv (X := degreeHom P X) (n := ⦋(AsSmall.down.obj y.left).len⦌)).symm
        (constantStalkEval.{u, u, 0} P X (AsSmall.down.obj y.left) y.hom))
  map {y₁ y₂} g :=
    CategoryOfSimplices.homMk (stdSimplex.map (AsSmall.down.map g.left)) (by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change constantStalkEval.{u, u, 0} P X (AsSmall.down.obj y₂.left) y₂.hom ≫
        X.map (AsSmall.down.map g.left).op =
        constantStalkEval.{u, u, 0} P X (AsSmall.down.obj y₁.left) y₁.hom
      rw [← constantStalkEval_parameter.{u, u, 0} P X (AsSmall.down.map g.left) y₂.hom]
      exact congrArg (constantStalkEval.{u, u, 0} P X (AsSmall.down.obj y₁.left))
        (CostructuredArrow.w g))
  map_id y := by
    apply CategoryOfSimplices.hom_ext
    change stdSimplex.map (AsSmall.down.map (𝟙 y.left)) = 𝟙 _
    rw [AsSmall.down.map_id]
    exact stdSimplex.map_id _
  map_comp g₁ g₂ := by
    apply CategoryOfSimplices.hom_ext
    change stdSimplex.map (AsSmall.down.map (g₁.left ≫ g₂.left)) = _
    rw [AsSmall.down.map_comp]
    exact stdSimplex.map_comp _ _

abbrev costructuredStalkFrom (P : A) (X : SimplicialObject A) :
    CategoryOfSimplices (degreeHom P X) ⥤ CostructuredArrow (stalkFrame P) X where
  obj x :=
    CostructuredArrow.mk (Y := AsSmall.up.obj ⦋x.dim⦌)
      (constantStalkFromDegree.{u, u, 0} P X ⦋x.dim⦌ (SSet.yonedaEquiv x.simplex))
  map {x₁ x₂} g :=
    CostructuredArrow.homMk (AsSmall.up.map (stdSimplex.fullyFaithful.preimage g.hom.left)) (by
      apply (constantStalkEquiv.{u, u, 0} P X ⦋x₁.dim⦌).injective
      change constantStalkEval.{u, u, 0} P X ⦋x₁.dim⦌
        (tensorMap (SSet.stdSimplex.{0}.map (stdSimplex.fullyFaithful.preimage g.hom.left))
          (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj P)) ≫
          constantStalkFromDegree.{u, u, 0} P X ⦋x₂.dim⦌ (SSet.yonedaEquiv x₂.simplex)) =
        constantStalkEval.{u, u, 0} P X ⦋x₁.dim⦌
          (constantStalkFromDegree.{u, u, 0} P X ⦋x₁.dim⦌ (SSet.yonedaEquiv x₁.simplex))
      rw [constantStalkEval_parameter.{u, u, 0}, constantStalkEval_from.{u, u, 0},
        constantStalkEval_from.{u, u, 0}]
      have h := SSet.yonedaEquiv_naturality (stdSimplex.fullyFaithful.preimage g.hom.left)
        x₂.simplex
      rw [stdSimplex.fullyFaithful.map_preimage, CategoryOfSimplices.w g] at h
      exact h)
  map_id x := by
    apply CostructuredArrow.hom_ext
    change AsSmall.up.map (stdSimplex.fullyFaithful.preimage (𝟙 _)) = 𝟙 _
    rw [Functor.FullyFaithful.preimage_id]
    exact AsSmall.up.map_id _
  map_comp g₁ g₂ := by
    apply CostructuredArrow.hom_ext
    change AsSmall.up.map (stdSimplex.fullyFaithful.preimage (_ ≫ _)) = _
    rw [Functor.FullyFaithful.preimage_comp]
    exact AsSmall.up.map_comp _ _

private theorem costructuredStalkTo_comp_from (P : A) (X : SimplicialObject A) :
    costructuredStalkTo P X ⋙ costructuredStalkFrom P X = 𝟭 _ := by
  have hobj (y : CostructuredArrow (stalkFrame P) X) :
      (costructuredStalkTo P X ⋙ costructuredStalkFrom P X).obj y = y := by
    cases y with
    | mk l r hom =>
      cases r
      cases l with
      | up l =>
        cases l with
        | mk len =>
          change CostructuredArrow.mk (Y := AsSmall.up.obj ⦋len⦌)
            (constantStalkFromDegree.{u, u, 0} P X ⦋len⦌
              (SSet.yonedaEquiv ((SSet.yonedaEquiv (X := degreeHom P X)).symm
                (constantStalkEval.{u, u, 0} P X ⦋len⦌ hom)))) =
            CostructuredArrow.mk hom
          rw [Equiv.apply_symm_apply, constantStalkFrom_eval.{u, u, 0}]
  exact Functor.hext hobj fun y₁ y₂ g => costructured_hom_heq (hobj y₁) (hobj y₂) (by
    cases y₁ with
    | mk l₁ r₁ hom₁ =>
      cases y₂ with
      | mk l₂ r₂ hom₂ =>
        cases r₁; cases r₂
        cases l₁ with | up l₁ => cases l₁ with | mk len₁ =>
        cases l₂ with | up l₂ => cases l₂ with | mk len₂ =>
        rcases g with ⟨gl, gr, gw⟩
        change AsSmall.up.map (stdSimplex.fullyFaithful.{u}.preimage
          (stdSimplex.map (AsSmall.down.map gl))) ≍ gl
        rw [Functor.FullyFaithful.preimage_map]
        exact heq_of_eq (by apply ULift.ext; rfl))

private theorem costructuredStalkFrom_comp_to (P : A) (X : SimplicialObject A) :
    costructuredStalkFrom P X ⋙ costructuredStalkTo P X = 𝟭 _ := by
  have hobj (x : CategoryOfSimplices (degreeHom P X)) :
      (costructuredStalkFrom P X ⋙ costructuredStalkTo P X).obj x = x := by
    cases x with
    | mk d σ =>
      change CategoryOfSimplices.mk
        ((SSet.yonedaEquiv (X := degreeHom P X)).symm
          (constantStalkEval.{u, u, 0} P X ⦋d⦌
            (constantStalkFromDegree.{u, u, 0} P X ⦋d⦌ (SSet.yonedaEquiv σ)))) = ⟨d, σ⟩
      rw [constantStalkEval_from.{u, u, 0}, Equiv.symm_apply_apply]
  exact Functor.hext hobj fun x₁ x₂ g =>
    CategoryOfSimplices.hom_heq_of_hom_left_heq (hobj x₁) (hobj x₂) (by
      change stdSimplex.map (stdSimplex.fullyFaithful.preimage g.hom.left) ≍ g.hom.left
      rw [stdSimplex.fullyFaithful.map_preimage])

/-- Natural isomorphism `(barFunctor P).obj X ≅ nerve (CategoryOfSimplices (degreeHom P X))`. -/
def barIsoCategoryOfSimplices (P : A) (X : SimplicialObject A) :
    (barFunctor P).obj X ≅ nerve (CategoryOfSimplices (degreeHom P X)) where
  hom := nerveMap (costructuredStalkTo P X)
  inv := nerveMap (costructuredStalkFrom P X)
  hom_inv_id := by
    change nerveMap (costructuredStalkTo P X) ≫ nerveMap (costructuredStalkFrom P X) =
      𝟙 (nerve (CostructuredArrow (stalkFrame P) X))
    rw [← nerveMap_comp_eq, costructuredStalkTo_comp_from, nerveMap_id_eq]
  inv_hom_id := by
    rw [← nerveMap_comp_eq, costructuredStalkFrom_comp_to, nerveMap_id_eq]

/-- The canonical comparison map `barToDegreeHom P : barFunctor P ⟶ degreeHomFunctor P`,
given at `X` by `barIsoCategoryOfSimplices P X` followed by the last-vertex map. -/
def barToDegreeHom (P : A) : barFunctor P ⟶ degreeHomFunctor P where
  app X := (barIsoCategoryOfSimplices P X).hom ≫ categoryOfSimplicesLastVertex (degreeHom P X)
  naturality X Y f := by
    have h1 : (barFunctor P).map f ≫ (barIsoCategoryOfSimplices P Y).hom =
        (barIsoCategoryOfSimplices P X).hom ≫
          nerveMap (CategoryOfSimplices.map (degreeHomMap P f)) := by
      change nerveMap (CostructuredArrow.map f) ≫ nerveMap (costructuredStalkTo P Y) =
        nerveMap (costructuredStalkTo P X) ≫
          nerveMap (CategoryOfSimplices.map (degreeHomMap P f))
      rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
      congr 1
      have hobj (y : CostructuredArrow (stalkFrame P) X) :
          (CostructuredArrow.map f ⋙ costructuredStalkTo P Y).obj y =
            (costructuredStalkTo P X ⋙ CategoryOfSimplices.map (degreeHomMap P f)).obj y := by
        change CategoryOfSimplices.mk
          ((SSet.yonedaEquiv (X := degreeHom P Y)).symm
            (constantStalkEval.{u, u, 0} P Y (AsSmall.down.obj y.left) (y.hom ≫ f))) =
          CategoryOfSimplices.mk
            ((SSet.yonedaEquiv (X := degreeHom P X)).symm
              (constantStalkEval.{u, u, 0} P X (AsSmall.down.obj y.left) y.hom) ≫
              degreeHomMap P f)
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact constantStalkEval_post.{u, u, 0} P (AsSmall.down.obj y.left) y.hom f
      exact Functor.hext hobj fun y₁ y₂ g =>
        CategoryOfSimplices.hom_heq_of_hom_left_heq (hobj y₁) (hobj y₂) HEq.rfl
    change (barFunctor P).map f ≫ (barIsoCategoryOfSimplices P Y).hom ≫
        categoryOfSimplicesLastVertex (degreeHom P Y) =
      ((barIsoCategoryOfSimplices P X).hom ≫ categoryOfSimplicesLastVertex (degreeHom P X)) ≫
        degreeHomMap P f
    rw [← Category.assoc, h1, Category.assoc]
    exact congrArg ((barIsoCategoryOfSimplices P X).hom ≫ ·)
      (categoryOfSimplicesLastVertexNatTrans.naturality (degreeHomMap P f))

/-- `barToDegreeHom P` is an objectwise simplicial geometric weak equivalence for every `P : A`. -/
theorem simplicialGeometricWeakEquivalences_barToDegreeHom (P : A) (X : SimplicialObject A) :
    simplicialGeometricWeakEquivalences ((barToDegreeHom P).app X) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex (degreeHom P X))

/-- The canonical unit map `representableDiscrete (const P) ⟶ barFunctor P`. -/
def unitToBar (P : A) :
    representableDiscrete ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ barFunctor P :=
  sectionAtZero ((Functor.const SimplexCategoryᵒᵖ).obj P) ≫ barOfFrameMap (collapseNatTrans P)

/-- Under `barToDegreeHom P`, the unit map `unitToBar P` sends every global morphism
`a : const P ⟶ X` in degree `d` to its degree-`d` component `a.app d : P ⟶ X_d`. -/
theorem unitToBar_comp_barToDegreeHom (P : A) (X : SimplicialObject A) (d : SimplexCategoryᵒᵖ)
    (a : (Functor.const SimplexCategoryᵒᵖ).obj P ⟶ X) :
    ((unitToBar P ≫ barToDegreeHom P).app X).app d a = a.app d := by
  rcases d with ⟨⟨n⟩⟩
  let c : ComposableArrows (CategoryOfSimplices (degreeHom P X)) n :=
    ((barIsoCategoryOfSimplices P X).hom.app (op ⦋n⦌) (((unitToBar P).app X).app (op ⦋n⦌) a))
  have hlast_obj : c.right.simplex =
      (SSet.yonedaEquiv (X := degreeHom P X)).symm (a.app (op ⦋0⦌)) := by
    change (SSet.yonedaEquiv (X := degreeHom P X)).symm
      (constantStalkEval.{u, u, 0} P X ⦋0⦌
        (collapse (SSet.stdSimplex.{0}.obj ⦋0⦌) ((Functor.const SimplexCategoryᵒᵖ).obj P) ≫
          (𝟙 _ ≫ a))) = _
    rw [Category.id_comp]
    congr 1
    unfold constantStalkEval
    simp only [NatTrans.comp_app, collapse, Sigma.ι_comp_desc_assoc]
    exact Category.id_comp _
  have hmap : SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c) =
      SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hnat := a.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
  change (categoryOfSimplicesLastVertex (degreeHom P X)).app (op ⦋n⦌) c =
    (a.app (op ⦋n⦌) : (degreeHom P X).obj (op ⦋n⦌))
  rw [categoryOfSimplicesLastVertex_app]
  unfold CategoryOfSimplices.lastVertexSimplex
  rw [hmap, hlast_obj]
  have h := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
    ((SSet.yonedaEquiv (X := degreeHom P X)).symm (a.app (op ⦋0⦌)))
  rw [Equiv.apply_symm_apply] at h
  rw [← h]
  change a.app (op ⦋0⦌) ≫ X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op = a.app (op ⦋n⦌)
  simpa using hnat.symm

/-- Evaluation map `Map(barFunctor P, Z) ⟶ Z(const P)` induced by `unitToBar P`. -/
def evaluateBar (P : A) (Z : SimplicialObject A ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace (barFunctor P) Z ⟶
      Z.obj ((Functor.const SimplexCategoryᵒᵖ).obj P) :=
  simplicialPresheafMappingPrecomp Z (unitToBar P) ≫
    (representableMappingIso ((Functor.const SimplexCategoryᵒᵖ).obj P) Z).hom

/-- **Strict simplicial bar evaluation theorem (`evaluateBar_weak`, no projectivity needed).**
For any small abelian category `A`, any object `P : A` (not assumed projective), and any
objectwise-Kan functor `Z : SimplicialObject A ⥤ SSet.{u}` that sends normalized
quasi-isomorphisms to simplicial geometric weak equivalences, evaluation along `unitToBar P` is a
simplicial geometric weak equivalence `Map(barFunctor P, Z) ⟶ Z(const P)`. -/
theorem evaluateBar_weak (P : A) (Z : SimplicialObject A ⥤ SSet.{u})
    (hKan : ∀ X, (Z.obj X).KanComplex)
    (hW : ∀ ⦃X Y : SimplicialObject A⦄ (f : X ⟶ Y),
      QuasiIso ((normalizedMooreComplex A).map f) →
      simplicialGeometricWeakEquivalences (Z.map f)) :
    simplicialGeometricWeakEquivalences (evaluateBar P Z) := by
  have hfac : evaluateBar P Z =
      simplicialPresheafMappingPrecomp Z (barOfFrameMap (collapseNatTrans P)) ≫
        (simplicialPresheafMappingPrecomp Z
            (sectionAtZero ((Functor.const SimplexCategoryᵒᵖ).obj P)) ≫
          (representableMappingIso ((Functor.const SimplexCategoryᵒᵖ).obj P) Z).hom) := by
    unfold evaluateBar unitToBar
    rw [simplicialPresheafMappingPrecomp_comp, Category.assoc]
  rw [hfac]
  have hstep2 : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp Z
          (sectionAtZero ((Functor.const SimplexCategoryᵒᵖ).obj P)) ≫
        (representableMappingIso ((Functor.const SimplexCategoryᵒᵖ).obj P) Z).hom) :=
    simplicialGeometricWeakEquivalences_sectionAtZero_eval _ Z (hKan _)
  have hstep1 : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp Z (barOfFrameMap (collapseNatTrans P))) := by
    have hnat := barOfFrameMappingIso_changeOfFrame (collapseNatTrans P) Z
    have hpost : simplicialGeometricWeakEquivalences
        (simplicialPresheafMappingPostcomp frameWeight.{u}
          (Functor.whiskerRight (collapseNatTrans P) Z)) :=
      simplicialGeometricWeakEquivalences_mappingPostcomp_frameWeight
        (fun i => hKan _) (fun i => hKan _)
        (Functor.whiskerRight (collapseNatTrans P) Z)
        (fun i => hW _ (quasiIso_collapseNatTrans_app P i))
    have h1 : simplicialGeometricWeakEquivalences
        ((barOfFrameMappingIso (stalkFrame P) Z).hom ≫
          simplicialPresheafMappingPostcomp frameWeight.{u}
            (Functor.whiskerRight (collapseNatTrans P) Z)) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hpost
    rw [← hnat] at h1
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) h1
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hstep1 hstep2

/-- **Bundled strict simplicial bar criterion (`strict_criterion`, no projectivity needed).**
For any small abelian category `A` and arbitrary object `P : A`:
1. `barFunctor P` is projectively cofibrant in `projectiveKanQuillenModelCategory (SimplicialObject A)`.
2. `barToDegreeHom P : barFunctor P ⟶ degreeHomFunctor P` is an objectwise geometric weak equivalence.
3. For every objectwise-Kan `W`-inverting `Z : SimplicialObject A ⥤ SSet.{u}`,
   `evaluateBar P Z : Map(barFunctor P, Z) ⟶ Z(const P)` is a simplicial geometric weak equivalence. -/
theorem strict_criterion (P : A) :
    letI := projectiveKanQuillenModelCategory (SimplicialObject A)
    IsCofibrant (barFunctor P) ∧
      (∀ X : SimplicialObject A,
        simplicialGeometricWeakEquivalences ((barToDegreeHom P).app X)) ∧
      (∀ (Z : SimplicialObject A ⥤ SSet.{u}),
        (∀ X, (Z.obj X).KanComplex) →
        (∀ ⦃X Y : SimplicialObject A⦄ (f : X ⟶ Y),
          QuasiIso ((normalizedMooreComplex A).map f) →
          simplicialGeometricWeakEquivalences (Z.map f)) →
        simplicialGeometricWeakEquivalences (evaluateBar P Z)) :=
  ⟨isCofibrant_barFunctor P,
   simplicialGeometricWeakEquivalences_barToDegreeHom P,
   fun Z hKan hW => evaluateBar_weak P Z hKan hW⟩

end AbelianBarCriterion

end StrictBarCriterion

end

end HigherToposTheory.ConnectiveDerivedRepresentableLocalization
