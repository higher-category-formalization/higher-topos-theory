module

public import HigherToposTheory.Chapter1.OrdinaryPresentability
public import HigherToposTheory.Chapter5.LeftAdjointSpaces
public import HigherToposTheory.Chapter5.TruncationEssentialImage
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter4.CategoryOfSimplices
import HigherToposTheory.Chapter4.CofinalNerve
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter1.OrdinaryPresentability
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.KappaContinuity
import LeanFormalizations.Quasicategories.FilteredPosets
import LeanFormalizations.Quasicategories.NerveJoin
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Order.ULift

/-!
# Uniqueness of truncation functors and presentability of `τ≤k C` and `Disc(C)`

[HTT Remarks 5.5.6.20 and 5.5.6.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516),
April 9, 2017, printed p. 498.

## Remark 5.5.6.20

A `k`-truncation functor of an ∞-category `C` is a left adjoint
`R : C ⟶ τ≤k C` of the inclusion of the full subcategory of `k`-truncated
objects (`IsTruncationFunctor`). The source says that `τ≤k` is well defined up
to equivalence, and in fact up to a contractible ambiguity. Both clauses are
proved here for every quasicategory that has one truncation functor.

* `TruncationFunctorSpace k C h` is the fibre over the inclusion of the right
  endpoint projection of the simplicial set of paired adjunctions used for
  [HTT Proposition 5.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=378).
  A vertex is a truncation functor together with a universal unit.
  Its vertices carry exactly the truncation functors
  (`TruncationFunctorSpace.exists_functor_eq_iff`).
* Its map to the point is a trivial Kan fibration, so it is a contractible Kan
  complex (`trivialKanFibrations_truncationFunctorSpace`,
  `kanComplex_truncationFunctorSpace`, `isWeaklyContractible_truncationFunctorSpace`).
* Any two truncation functors are equivalent in `Fun(C, τ≤k C)`
  (`IsTruncationFunctor.areHomotopic`). So are the two truncation endofunctors
  of `C` (`IsTruncationFunctor.areHomotopic_comp_ι`).
* In an ∞-topos and for `k ≥ -2`, a truncation functor exists
  (`IsInfinityTopos.hasTruncationFunctor`), so the space is nonempty as well.

## Remark 5.5.6.21 (partial)

The source deduces from Proposition 5.5.6.18 that `τ≤k C` is presentable when
`C` is, and that `Disc(C)` is a presentable ordinary category in the sense of
Definition A.1.1.2. On `main`, Proposition 5.5.6.18 is mounted only for
∞-topoi without accessibility of the localization. Here:

* `τ≤k C` admits small colimits whenever `C` does and a truncation functor
  exists (`admitsSmallColimits_truncatedObjects`); in particular for every
  ∞-topos and `k ≥ -2` (`IsInfinityTopos.admitsSmallColimits_truncatedObjects`).
* `τ≤k C` is locally small whenever `C` is
  (`isLocallySmallQuasicategory_truncatedObjects`).
* Hence `τ≤k C` is presentable when `C` admits small colimits and a
  `k`-truncation functor (`HasTruncationFunctor k C`) and `τ≤k C` is
  `κ`-accessible for some small regular `κ`
  (`isPresentableQuasicategory_truncatedObjects_of_isKappaAccessible`).
* For the second sentence of Remark 5.5.6.21, every ordinary category `D` whose
  nerve is a presentable quasicategory is ordinary presentable in the sense of
  Definition A.1.1.2 (`isOrdinaryPresentable_of_isPresentableQuasicategory_nerve`).
  In particular, `Disc(C)` admits small ordinary colimits whenever `C` admits
  small colimits and a `0`-truncation functor (`hasColimitsOfSize_discreteObjectsCategory`,
  and unconditionally for every ∞-topos), is locally small whenever `C` is
  (`locallySmall_discreteObjectsCategory`), and is an ordinary presentable
  (locally presentable) category unconditionally whenever `τ≤0 C` is a
  presentable quasicategory
  (`isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory`,
  `isLocallyPresentable_discreteObjectsCategory_of_isPresentableQuasicategory`).

Both the existence of a `k`-truncation functor for general presentable `C` and
the accessibility of `τ≤k C` from Proposition 5.5.6.18 remain open.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.TruncationFunctorPresentability

noncomputable section

/-! ### Remark 5.5.6.20 -/

section Uniqueness

variable {C : SSet.{v}} {k : ℤ}

/-- A `k`-truncation functor of `C`: a left adjoint of the inclusion `τ≤k C ⊆ C`. -/
abbrev IsTruncationFunctor (k : ℤ) (C : SSet.{v}) (R : C ⟶ (truncatedObjects k C : SSet.{v})) :
    Prop :=
  IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι

/-- `C` has a `k`-truncation functor. -/
abbrev HasTruncationFunctor (k : ℤ) (C : SSet.{v}) : Prop :=
  ∃ R : C ⟶ (truncatedObjects k C : SSet.{v}), IsTruncationFunctor k C R

/-- A truncation functor exists exactly when `τ≤k C` is a reflective subcategory. -/
theorem hasTruncationFunctor_iff_isReflectiveSubcategory :
    HasTruncationFunctor k C ↔ IsReflectiveSubcategory (truncatedObjectProperty k C) :=
  Iff.rfl

/-- HTT Remark 5.5.6.20, notation `τ≤k^C`. A chosen `k`-truncation functor of `C`. -/
@[expose] def truncationFunctor (h : HasTruncationFunctor k C) :
    C ⟶ (truncatedObjects k C : SSet.{v}) :=
  h.choose

/-- The chosen truncation functor is a truncation functor. -/
theorem isTruncationFunctor_truncationFunctor (h : HasTruncationFunctor k C) :
    IsTruncationFunctor k C (truncationFunctor h) :=
  h.choose_spec

variable [C.Quasicategory]

/-- HTT Remark 5.5.6.20. The space of `k`-truncation functors of `C` with unit data: the fibre
over the inclusion `τ≤k C ⊆ C` of the right endpoint projection of the paired adjunctions. -/
abbrev TruncationFunctorSpace (k : ℤ) (C : SSet.{v}) [C.Quasicategory]
    (h : HasTruncationFunctor k C) : SSet.{v} :=
  LeftAdjointSpace (truncatedObjects k C).ι h

/-- The truncation functor at a vertex of the space of truncation functors. -/
abbrev TruncationFunctorSpace.functor {h : HasTruncationFunctor k C}
    (x : (TruncationFunctorSpace k C h) _⦋0⦌) : C ⟶ (truncatedObjects k C : SSet.{v}) :=
  LeftAdjointSpace.functor x

/-- Every vertex of the space of truncation functors carries a truncation functor. -/
theorem TruncationFunctorSpace.isTruncationFunctor_functor {h : HasTruncationFunctor k C}
    (x : (TruncationFunctorSpace k C h) _⦋0⦌) :
    IsTruncationFunctor k C (TruncationFunctorSpace.functor x) :=
  LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor x

/-- The truncation functors are exactly the functors at the vertices of the space of
truncation functors. -/
theorem TruncationFunctorSpace.exists_functor_eq_iff (h : HasTruncationFunctor k C)
    (R : C ⟶ (truncatedObjects k C : SSet.{v})) :
    (∃ x : (TruncationFunctorSpace k C h) _⦋0⦌, TruncationFunctorSpace.functor x = R) ↔
      IsTruncationFunctor k C R :=
  LeftAdjointSpace.exists_functor_eq_iff h R

/-- The space of truncation functors has a vertex exactly when a truncation functor exists. -/
theorem TruncationFunctorSpace.nonempty (h : HasTruncationFunctor k C) :
    Nonempty ((TruncationFunctorSpace k C h) _⦋0⦌) :=
  let ⟨R, hR⟩ := h
  let ⟨x, _⟩ := (exists_functor_eq_iff h R).2 hR
  ⟨x⟩

/-- **HTT Remark 5.5.6.20, contractible ambiguity.** The map from the space of truncation
functors to the point is a trivial Kan fibration. -/
theorem trivialKanFibrations_truncationFunctorSpace (h : HasTruncationFunctor k C) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (TruncationFunctorSpace k C h)) :=
  trivialKanFibrations_leftAdjointSpace h

/-- The space of truncation functors is a Kan complex. -/
theorem kanComplex_truncationFunctorSpace (h : HasTruncationFunctor k C) :
    (TruncationFunctorSpace k C h).KanComplex :=
  kanComplex_leftAdjointSpace h

/-- The space of truncation functors is weakly contractible. -/
theorem isWeaklyContractible_truncationFunctorSpace (h : HasTruncationFunctor k C) :
    IsWeaklyContractible (TruncationFunctorSpace k C h) :=
  isWeaklyContractible_leftAdjointSpace h

/-- **HTT Remark 5.5.6.20, uniqueness up to equivalence.** Any two `k`-truncation functors are
equivalent as objects of `Fun(C, τ≤k C)`. -/
theorem IsTruncationFunctor.areHomotopic {R R' : C ⟶ (truncatedObjects k C : SSet.{v})}
    (hR : IsTruncationFunctor k C R) (hR' : IsTruncationFunctor k C R') : AreHomotopic R R' :=
  IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint hR hR'

/-- The associated truncation endofunctors `C ⟶ C` of two truncation functors are equivalent
as objects of `Fun(C, C)`. -/
theorem IsTruncationFunctor.areHomotopic_comp_ι {R R' : C ⟶ (truncatedObjects k C : SSet.{v})}
    (hR : IsTruncationFunctor k C R) (hR' : IsTruncationFunctor k C R') :
    AreHomotopic (R ≫ (truncatedObjects k C).ι) (R' ≫ (truncatedObjects k C).ι) :=
  (hR.areHomotopic hR').comp_right _

/-- Every truncation functor is equivalent to the chosen one. -/
theorem IsTruncationFunctor.areHomotopic_truncationFunctor
    {R : C ⟶ (truncatedObjects k C : SSet.{v})} (hR : IsTruncationFunctor k C R) :
    AreHomotopic R (truncationFunctor ⟨R, hR⟩) :=
  hR.areHomotopic (isTruncationFunctor_truncationFunctor _)

/-- The essential image of the chosen truncation endofunctor consists of the `k`-truncated
objects (HTT Remark 5.5.6.19), whichever truncation functor was chosen. -/
theorem essentialImageProperty_truncationFunctor (h : HasTruncationFunctor k C) :
    essentialImageProperty (truncationFunctor h ≫ (truncatedObjects k C).ι) =
      truncatedObjectProperty k C :=
  essentialImageProperty_truncation (isTruncationFunctor_truncationFunctor h)

end Uniqueness

section Topos

variable {X : SSet.{u + 1}} [X.Quasicategory] {k : ℤ}

/-- In an ∞-topos, a `k`-truncation functor exists for every `k ≥ -2` (HTT Proposition 5.5.6.18
for ∞-topoi). -/
theorem _root_.HigherToposTheory.IsInfinityTopos.hasTruncationFunctor
    (hX : IsInfinityTopos.{u, u + 1} X) (hk : -2 ≤ k) : HasTruncationFunctor k X :=
  hX.isReflectiveSubcategory_truncated hk

/-- **HTT Remark 5.5.6.20 for ∞-topoi.** For `k ≥ -2`, the space of `k`-truncation functors of
an ∞-topos is a nonempty, weakly contractible Kan complex. -/
theorem _root_.HigherToposTheory.IsInfinityTopos.truncationFunctorSpace_contractible
    (hX : IsInfinityTopos.{u, u + 1} X) (hk : -2 ≤ k) :
    Nonempty ((TruncationFunctorSpace k X (hX.hasTruncationFunctor hk)) _⦋0⦌) ∧
      (TruncationFunctorSpace k X (hX.hasTruncationFunctor hk)).KanComplex ∧
        IsWeaklyContractible (TruncationFunctorSpace k X (hX.hasTruncationFunctor hk)) :=
  ⟨TruncationFunctorSpace.nonempty _, kanComplex_truncationFunctorSpace _,
    isWeaklyContractible_truncationFunctorSpace _⟩

end Topos

/-! ### Remark 5.5.6.21: Presentability of `τ≤k C` (partial) -/

section Presentability

variable {C : SSet.{v}} [C.Quasicategory] {k : ℤ}

/-- If `C` admits small colimits and has a `k`-truncation functor, then `τ≤k C` admits small
colimits. -/
theorem admitsSmallColimits_truncatedObjects (h : HasTruncationFunctor k C)
    (hC : PresheafAmbient.AdmitsSmallColimits.{u, v} C) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (truncatedObjects k C : SSet.{v}) :=
  let ⟨_, hR⟩ := h
  hR.admitsSmallColimits (isFullyFaithful_fullSubcategory_ι _) hC

omit [C.Quasicategory] in
/-- If `C` is locally small then so is `τ≤k C`: the full subcategory has the same mapping
spaces. -/
theorem isLocallySmallQuasicategory_truncatedObjects
    (hC : IsLocallySmallQuasicategory.{u, v} C) :
    IsLocallySmallQuasicategory.{u, v} (truncatedObjects k C : SSet.{v}) := by
  intro x y
  let i := (truncatedObjects k C).ι
  have hIso := isIso_rightMappingSpaceMap_fullSubcategory_ι (truncatedObjectProperty k C) x y
  obtain ⟨K, hKs, hKk, f, hf⟩ := hC (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)
  refine ⟨K, hKs, hKk, f ≫ (rightMappingSpaceIso _ _).hom ≫
    inv (LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y) ≫
      (rightMappingSpaceIso x y).inv, ?_⟩
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ hf ?_
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- **HTT Remark 5.5.6.21, conditional on accessibility.** Let `C` be presentable and have a
`k`-truncation functor. If `τ≤k C` is `κ`-accessible for some small regular cardinal `κ`, then
`τ≤k C` is presentable. -/
theorem isPresentableQuasicategory_truncatedObjects_of_isKappaAccessible
    (hC : IsPresentableQuasicategory.{u, v} C) (h : HasTruncationFunctor k C)
    (hacc : ∃ κ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{v, u, u} (truncatedObjects k C : SSet.{v}) κ) :
    IsPresentableQuasicategory.{u, v} (truncatedObjects k C : SSet.{v}) :=
  ⟨⟨isLocallySmallQuasicategory_truncatedObjects hC.1.1, hacc⟩,
    admitsSmallColimits_truncatedObjects h hC.2⟩

end Presentability

section ToposPresentability

variable {X : SSet.{u + 1}} [X.Quasicategory] {k : ℤ}

/-- In an ∞-topos, `τ≤k X` admits small colimits for every `k ≥ -2`. -/
theorem _root_.HigherToposTheory.IsInfinityTopos.admitsSmallColimits_truncatedObjects
    (hX : IsInfinityTopos.{u, u + 1} X) (hk : -2 ≤ k) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (truncatedObjects k X : SSet.{u + 1}) :=
  TruncationFunctorPresentability.admitsSmallColimits_truncatedObjects (hX.hasTruncationFunctor hk)
    hX.admitsSmallColimits

end ToposPresentability

/-! ### Remark 5.5.6.21: Presentability of ordinary categories and `Disc(C)` -/

section OrdinaryHelpers

private abbrev pointCat : Type w := ULift.{w} (Fin 1)

private theorem sset_naturality_δ {X Y : SSet.{w}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2))
    (x : X _⦋n + 1⦌) : f.app (op ⦋n⦌) (X.δ i x) = Y.δ i (f.app (op ⦋n + 1⦌) x) :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) x

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{w}} {m n : SimplexCategory}
    (d : m ⟶ n) (a : (Δ[n.len] : SSet.{w}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map d ≫ a) = X.map d.op (SSet.yonedaEquiv a) :=
  (SSet.yonedaEquiv_naturality (X := X) d a).symm

private theorem yonedaEquiv_stdSimplex_δ_comp {X : SSet.{w}} {n : ℕ}
    (i : Fin (n + 2)) (a : (Δ[n + 1] : SSet.{w}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ a) = X.δ i (SSet.yonedaEquiv a) :=
  yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ i) a

private theorem yonedaEquiv_const_zero {D : Type w} [SmallCategory D] (x : D) :
    SSet.yonedaEquiv (SSet.const (Y := nerve D) (nerveEquiv.symm x) : (Δ[0] : SSet.{w}) ⟶ nerve D) =
      nerveEquiv.symm x :=
  SSet.yonedaEquiv_const (X := nerve D) (nerveEquiv.symm x)

private theorem yonedaEquiv_symm_comp_app {X Y : SSet.{w}} {n : ℕ} (x : X _⦋n⦌) (f : X ⟶ Y) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ f) = f.app (op ⦋n⦌) x := by
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem yonedaEquiv_apply_symm_nerve {D : Type w} [SmallCategory D] {n : ℕ}
    (σ : ComposableArrows D n) :
    SSet.yonedaEquiv ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n⦌)).symm σ) = σ :=
  Equiv.apply_symm_apply _ σ

private theorem yonedaEquiv_const_one {D : Type w} [SmallCategory D] (x : D) :
    SSet.yonedaEquiv (SSet.const (Y := nerve D) (nerveEquiv.symm x) : (Δ[1] : SSet.{w}) ⟶ nerve D) =
      (nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm x) := by
  have h : (SSet.const (Y := nerve D) (nerveEquiv.symm x) : (Δ[1] : SSet.{w}) ⟶ nerve D) =
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        (SSet.const (Y := nerve D) (nerveEquiv.symm x) : (Δ[0] : SSet.{w}) ⟶ nerve D) :=
    (SSet.comp_const _ _).symm
  rw [h, yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero]

private theorem composableArrows_congr_map {D : Type w} [SmallCategory D] {n : ℕ}
    {a b : ComposableArrows D n} (h : a = b) {i j : Fin (n + 1)} (hij : i ≤ j) :
    a.map (homOfLE hij) =
      eqToHom (by rw [h]) ≫ b.map (homOfLE hij) ≫ eqToHom (by rw [h]) := by
  subst h; simp

private theorem eqToHom_sandwich {D : Type w} [SmallCategory D]
    {a b c d e f : D} (h1 : a = b) (h2 : b = c) (m : c ⟶ d) (h3 : d = e) (h4 : e = f) :
    eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 =
      eqToHom (h1.trans h2) ≫ m ≫ eqToHom (h3.trans h4) := by
  subst h1 h2 h3 h4; simp

private theorem joinStdIso_zero_zero_inl :
    simplicialJoinInl (Δ[0] : SSet.{w}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl 0 0]
  apply congrArg stdSimplex.map
  ext i; fin_cases i; rfl

private theorem joinStdIso_zero_zero_inr :
    simplicialJoinInr (Δ[0] : SSet.{w}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr 0 0]
  apply congrArg stdSimplex.map
  ext i; fin_cases i; rfl

/-- Two simplicial maps into the nerve of an ordinary category agree if they agree on `0`- and
`1`-simplices. -/
private theorem nerve_hom_ext {X : SSet.{w}} {D : Type w} [SmallCategory D]
    {f g : X ⟶ nerve D}
    (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x)
    (h1 : ∀ e : X _⦋1⦌, f.app (op ⦋1⦌) e = g.app (op ⦋1⦌) e) : f = g := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  ext x
  have hobj (i : Fin (m.len + 1)) :
      (f.app (op m) x).obj i = (g.app (op m) x).obj i := by
    have hc := congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0)
      (h0 (X.map (SimplexCategory.const ⦋0⦌ m i).op x))
    have hf := congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0)
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ m i).op) x)
    have hg := congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0)
      (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ m i).op) x)
    change ((nerve D).map (SimplexCategory.const ⦋0⦌ m i).op (f.app (op m) x)).obj 0 =
      ((nerve D).map (SimplexCategory.const ⦋0⦌ m i).op (g.app (op m) x)).obj 0
    exact hf.symm.trans (hc.trans hg)
  refine ComposableArrows.ext hobj (fun i hi ↦ ?_)
  have hi' : i < m.len := hi
  let α : ⦋1⦌ ⟶ m := SimplexCategory.mkHom
    ⟨fun t ↦ if t = 0 then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩, fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · change i ≤ i + 1; omega
      · exact (Nat.not_succ_le_zero 0 hab).elim
      · exact le_rfl⟩
  have hf := ConcreteCategory.congr_hom (f.naturality α.op) x
  have hg := ConcreteCategory.congr_hom (g.naturality α.op) x
  have hα : (nerve D).map α.op (f.app (op m) x) = (nerve D).map α.op (g.app (op m) x) :=
    hf.symm.trans ((h1 (X.map α.op x)).trans hg)
  have hm := composableArrows_congr_map hα (by decide : (0 : Fin 2) ≤ 1)
  exact hm

/-- Extracting the morphism `x ⟶ y` from a 0-simplex of `rightMappingSpace` in `nerve D`. -/
private def nerveRightMappingHom {D : Type w} [SmallCategory D] {x y : D}
    (v : (rightMappingSpace (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) _⦋0⦌) :
    x ⟶ y :=
  let a := rightMappingSpaceStdSimplexEquiv (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y) 0
    (SSet.yonedaEquiv.symm v)
  let σ : ComposableArrows D 1 := SSet.yonedaEquiv a.val
  have h0 : σ.obj 0 = x := by
    have h := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0)
      a.property.1
    rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero] at h
    exact h
  have h1 : σ.obj 1 = y := by
    have h := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0)
      a.property.2
    rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero] at h
    exact h
  eqToHom h0.symm ≫ σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h1

/-- Any 1-simplex in `rightMappingSpace` in `nerve D` connects vertices representing the same
morphism in `D`. -/
private theorem nerveRightMappingHom_eq_of_edge {D : Type w} [SmallCategory D] {x y : D}
    {v₀ v₁ : (rightMappingSpace (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) _⦋0⦌}
    (e : Edge v₀ v₁) : nerveRightMappingHom v₀ = nerveRightMappingHom v₁ := by
  let a := rightMappingSpaceStdSimplexEquiv (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y) 1
    (SSet.yonedaEquiv.symm e.edge)
  let τ : ComposableArrows D 2 := SSet.yonedaEquiv a.val
  have hface (i : Fin 2)
      (z : (rightMappingSpace (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) _⦋0⦌)
      (hw : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm z) :
      (rightMappingSpaceStdSimplexEquiv (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y) 0
        (SSet.yonedaEquiv.symm z)).val =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌)) ≫
        a.val := by
    rw [← hw]
    exact rightMappingSpaceStdSimplexEquiv_naturality _ _ (SimplexCategory.δ i) _
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have hconst := congrArg (fun φ : (Δ[1] : SSet.{w}) ⟶ nerve D ↦ SSet.yonedaEquiv φ) a.property.1
  rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_one] at hconst
  have h0 : τ.obj 0 = x := congrArg (fun c : ComposableArrows D 1 ↦ c.obj 0) hconst
  have h1 : τ.obj 1 = x := congrArg (fun c : ComposableArrows D 1 ↦ c.obj 1) hconst
  have h01 : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = eqToHom (h0.trans h1.symm) := by
    have hm := composableArrows_congr_map hconst (by decide : (0 : Fin 2) ≤ 1)
    change τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
      eqToHom h0 ≫ 𝟙 x ≫ eqToHom h1.symm at hm
    simpa using hm
  have h2 : τ.obj 2 = y := by
    have h := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0)
      a.property.2
    rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero] at h
    exact h
  have hv₀ : nerveRightMappingHom v₀ =
      eqToHom h0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom h2 := by
    unfold nerveRightMappingHom
    dsimp only
    have h := congrArg (fun φ : (Δ[1] : SSet.{w}) ⟶ nerve D ↦ SSet.yonedaEquiv φ) (hface 1 v₀ hsrc)
    rw [yonedaEquiv_stdSimplex_map_comp] at h
    have hm := composableArrows_congr_map h (by decide : (0 : Fin 2) ≤ 1)
    change _ = eqToHom _ ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom _ at hm
    rw [hm]; exact eqToHom_sandwich _ _ _ _ _
  have hv₁ : nerveRightMappingHom v₁ =
      eqToHom h1.symm ≫ τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom h2 := by
    unfold nerveRightMappingHom
    dsimp only
    have h := congrArg (fun φ : (Δ[1] : SSet.{w}) ⟶ nerve D ↦ SSet.yonedaEquiv φ) (hface 0 v₁ htgt)
    rw [yonedaEquiv_stdSimplex_map_comp] at h
    have hm := composableArrows_congr_map h (by decide : (0 : Fin 2) ≤ 1)
    change _ = eqToHom _ ≫ τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom _ at hm
    rw [hm]; exact eqToHom_sandwich _ _ _ _ _
  rw [hv₀, hv₁]
  have hcomp : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
      τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
      τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
    rw [← τ.map_comp]; rfl
  rw [← hcomp, h01]
  simp

/-- Every morphism `x ⟶ y` in `D` comes from a 0-simplex of `rightMappingSpace` in `nerve D`. -/
private theorem nerveRightMappingHom_surjective {D : Type w} [SmallCategory D] (x y : D) :
    Function.Surjective (nerveRightMappingHom (D := D) (x := x) (y := y)) := by
  intro f
  let a : (Δ[1] : SSet.{w}) ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  have hl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ a =
      SSet.const (nerveEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero]
    apply ComposableArrows.ext₀
    change (SSet.yonedaEquiv a).obj 0 = x
    dsimp only [a]; rw [yonedaEquiv_apply_symm_nerve]; rfl
  have hr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ a =
      SSet.const (nerveEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero]
    apply ComposableArrows.ext₀
    change (SSet.yonedaEquiv a).obj 1 = y
    dsimp only [a]; rw [yonedaEquiv_apply_symm_nerve]; rfl
  let v := SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv (C := nerve D)
    (nerveEquiv.symm x) (nerveEquiv.symm y) 0).symm ⟨a, hl, hr⟩)
  refine ⟨v, ?_⟩
  unfold nerveRightMappingHom
  dsimp only
  have hv : (rightMappingSpaceStdSimplexEquiv (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y) 0
      (SSet.yonedaEquiv.symm v)).val = a := by
    dsimp only [v]; rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have ha : SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv (C := nerve D) (nerveEquiv.symm x)
      (nerveEquiv.symm y) 0 (SSet.yonedaEquiv.symm v)).val = ComposableArrows.mk₁ f := by
    rw [hv]; exact yonedaEquiv_apply_symm_nerve (ComposableArrows.mk₁ f)
  have hm := composableArrows_congr_map ha (by decide : (0 : Fin 2) ≤ 1)
  rw [hm]
  exact (eqToHom_sandwich _ _ _ _ _).trans (by change eqToHom rfl ≫ f ≫ eqToHom rfl = f; simp)

/-! #### Undercategory `X / nerve D` helpers for compactness -/

/-- A 0-simplex of `simplicialUndercategory (SSet.const (nerveEquiv.symm X))` determines a
morphism `X ⟶ y` in `D`, where `y` is its projection vertex. -/
private def underVertexHom {D : Type w} [SmallCategory D] {X : D}
    (v : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌) :
    X ⟶ nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) :=
  let u := simplicialUndercategoryVertexEquiv
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) v
  let σ : ComposableArrows D 1 := SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ u.val)
  have h0 : σ.obj 0 = X := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫ u.val =
        SSet.const (nerveEquiv.symm X) := by
      rw [← joinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
      exact u.property
    have h2 := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0) h1
    rw [yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_const_zero] at h2
    exact h2
  have h1 : σ.obj 1 = nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) := by
    have hr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫ u.val =
        simplicialJoinInr Δ[0] Δ[0] ≫ u.val := by
      rw [← joinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
    have hu : u.val = (simplicialUndercategoryHomEquiv
        (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) Δ[0]
        (SSet.yonedaEquiv.symm v)).val :=
      simplicialUndercategoryVertexEquiv_apply_val _ v
    have hp := simplicialUndercategoryProjection_homEquiv
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) (SSet.yonedaEquiv.symm v)
    have h2 := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0)
      (hr.trans (by rw [hu, ← hp]))
    rw [yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_symm_comp_app] at h2
    exact h2
  eqToHom h0.symm ≫ σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h1

/-- Construct a 0-simplex of `simplicialUndercategory (SSet.const (nerveEquiv.symm X))` from a
morphism `u : X ⟶ y` in `D`. -/
private def underVertexOfHom {D : Type w} [SmallCategory D] {X y : D} (u : X ⟶ y) :
    (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ u), by
      rw [← Category.assoc, joinStdIso_zero_zero_inl]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_const_zero, yonedaEquiv_apply_symm_nerve]
      apply ComposableArrows.ext₀
      change (ComposableArrows.mk₁ u).obj 0 = X
      rfl⟩

private theorem underVertexOfHom_proj {D : Type w} [SmallCategory D] {X y : D} (u : X ⟶ y) :
    (simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌)
        (underVertexOfHom u) = nerveEquiv.symm y := by
  have hp := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)
    (SSet.yonedaEquiv.symm (underVertexOfHom u)))
  rw [yonedaEquiv_symm_comp_app] at hp
  rw [hp]
  dsimp only [underVertexOfHom]
  rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    ← Category.assoc, joinStdIso_zero_zero_inr, yonedaEquiv_stdSimplex_δ_comp,
    yonedaEquiv_apply_symm_nerve]
  apply ComposableArrows.ext₀
  change (ComposableArrows.mk₁ u).obj 1 = y
  rfl

private theorem underVertexHom_underVertexOfHom {D : Type w} [SmallCategory D] {X y : D}
    (u : X ⟶ y) :
    underVertexHom (underVertexOfHom u) =
      u ≫ eqToHom (congrArg nerveEquiv (underVertexOfHom_proj u)).symm := by
  unfold underVertexHom
  dsimp only
  have h1 : SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv
        (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)
        (underVertexOfHom u)).val) =
      ComposableArrows.mk₁ u := by
    dsimp only [underVertexOfHom]
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, yonedaEquiv_apply_symm_nerve]
  have hm := composableArrows_congr_map h1 (by decide : (0 : Fin 2) ≤ 1)
  rw [hm]
  exact (eqToHom_sandwich _ _ _ _ _).trans
    (by change eqToHom rfl ≫ u ≫ eqToHom _ = u ≫ eqToHom _; simp)

/-- A 1-simplex in `simplicialUndercategory (SSet.const (nerveEquiv.symm X))` witnesses the
commutativity `underVertexHom v₀ ≫ f = underVertexHom v₁`. -/
private theorem underVertexHom_edge {D : Type w} [SmallCategory D] {X : D}
    {v₀ v₁ : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌}
    (e : Edge v₀ v₁) :
    let p := simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)
    let f : ComposableArrows D 1 := p.app (op ⦋1⦌) e.edge
    have h0 : f.obj 0 = nerveEquiv (p.app (op ⦋0⦌) v₀) :=
      congrArg nerveEquiv ((sset_naturality_δ p 1 e.edge).symm.trans (congrArg _ e.src_eq))
    have h1 : f.obj 1 = nerveEquiv (p.app (op ⦋0⦌) v₁) :=
      congrArg nerveEquiv ((sset_naturality_δ p 0 e.edge).symm.trans (congrArg _ e.tgt_eq))
    underVertexHom v₀ ≫ eqToHom h0.symm ≫ f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
      eqToHom h1 = underVertexHom v₁ := by
  intro p f h0 h1
  let E := simplicialUndercategoryHomEquiv
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) Δ[1]
    (SSet.yonedaEquiv.symm e.edge)
  let τ : ComposableArrows D 2 := SSet.yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫ E.val)
  have hface_v (i : Fin 2)
      (z : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
        (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌)
      (hz : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm z) :
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i)) ≫
        (simplicialJoinStdIso 0 1).inv ≫ E.val =
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv
          (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) z).val := by
    have hnat := simplicialJoinStdIso_naturality.{w} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat
    have hcomm : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
        (SimplexCategory.δ i)) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ i) := by
      apply (cancel_epi (simplicialJoinStdIso 0 0).hom).mp
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc]
      rfl
    rw [← Category.assoc, hcomm, Category.assoc]
    congr 1
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← hz,
      simplicialUndercategoryHomEquiv_naturality]
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v₀ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact e.src_eq
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v₁ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact e.tgt_eq
  have hδ₂ : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv ≫ E.val) =
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv _ v₀).val) := by
    have hd : stdSimplex.δ (2 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) := by
      apply congrArg stdSimplex.map; ext i; fin_cases i <;> rfl
    rw [hd, hface_v 1 v₀ hsrc]
  have hδ₁ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv ≫ E.val) =
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv _ v₁).val) := by
    have hd : stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) := by
      apply congrArg stdSimplex.map; ext i; fin_cases i <;> rfl
    rw [hd, hface_v 0 v₁ htgt]
  have hδ₀ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv ≫ E.val) =
      f := by
    have hd : stdSimplex.δ (0 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
      apply congrArg stdSimplex.map; ext i; fin_cases i <;> rfl
    rw [hd, ← simplicialJoinStdIso_inr 0 1, Category.assoc, Iso.hom_inv_id_assoc]
    have hp := simplicialUndercategoryProjection_homEquiv
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) (SSet.yonedaEquiv.symm e.edge)
    rw [← hp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hτ0 : τ.obj 0 = X := by
    have h := congrArg (fun c : ComposableArrows D 1 ↦ c.obj 0) hδ₂
    rw [yonedaEquiv_stdSimplex_δ_comp] at h
    have h' : (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv _ v₀).val)).obj 0 = X := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv _ v₀).val = SSet.const (nerveEquiv.symm X) := by
        rw [← joinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
        exact (simplicialUndercategoryVertexEquiv _ v₀).property
      have h2 := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0) h1
      rw [yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_const_zero] at h2
      exact h2
    exact h.trans h'
  have hτ1 : τ.obj 1 = nerveEquiv (p.app (op ⦋0⦌) v₀) := by
    have h := congrArg (fun c : ComposableArrows D 1 ↦ c.obj 0) hδ₀
    rw [yonedaEquiv_stdSimplex_δ_comp] at h
    exact h.trans h0
  have hτ2 : τ.obj 2 = nerveEquiv (p.app (op ⦋0⦌) v₁) := by
    have h := congrArg (fun c : ComposableArrows D 1 ↦ c.obj 1) hδ₀
    rw [yonedaEquiv_stdSimplex_δ_comp] at h
    exact h.trans h1
  have hm01 : underVertexHom v₀ =
      eqToHom hτ0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom hτ1 := by
    unfold underVertexHom
    dsimp only
    rw [yonedaEquiv_stdSimplex_δ_comp] at hδ₂
    have hm := composableArrows_congr_map hδ₂.symm (by decide : (0 : Fin 2) ≤ 1)
    change _ = eqToHom _ ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom _ at hm
    rw [hm]; exact eqToHom_sandwich _ _ _ _ _
  have hm02 : underVertexHom v₁ =
      eqToHom hτ0.symm ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom hτ2 := by
    unfold underVertexHom
    dsimp only
    rw [yonedaEquiv_stdSimplex_δ_comp] at hδ₁
    have hm := composableArrows_congr_map hδ₁.symm (by decide : (0 : Fin 2) ≤ 1)
    change _ = eqToHom _ ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom _ at hm
    rw [hm]; exact eqToHom_sandwich _ _ _ _ _
  have hm12 : eqToHom h0.symm ≫ f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h1 =
      eqToHom hτ1.symm ≫ τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom hτ2 := by
    rw [yonedaEquiv_stdSimplex_δ_comp] at hδ₀
    have hm := composableArrows_congr_map hδ₀.symm (by decide : (0 : Fin 2) ≤ 1)
    change f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      eqToHom _ ≫ τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom _ at hm
    rw [hm]; exact eqToHom_sandwich _ _ _ _ _
  rw [hm01, hm12, hm02]
  have hcomp : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
      τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
      τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
    rw [← τ.map_comp]; rfl
  simp [← hcomp]

/-- Given a vertex `v` of `simplicialUndercategory (SSet.const x)` with `y₀ := proj v` and a
morphism `f : y₀ ⟶ y₁` in `D`, lift `f` to a 1-simplex in `simplicialUndercategory (SSet.const x)`
from `v` to `underVertexOfHom (underVertexHom v ≫ f)`. -/
private def underLiftEdge {D : Type w} [SmallCategory D] {X y₁ : D}
    (v : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌)
    (f : nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) ⟶ y₁) :
    (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋1⦌ :=
  let u := underVertexHom v
  let τ : ComposableArrows D 2 := ComposableArrows.mk₂ u f
  SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) Δ[1]).symm
    ⟨(simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm τ, by
      rw [← Category.assoc, simplicialJoinStdIso_inl 0 1]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_const_zero, yonedaEquiv_apply_symm_nerve]
      apply ComposableArrows.ext₀
      change τ.obj 0 = X
      rfl⟩)

private theorem underLiftEdge_src {D : Type w} [SmallCategory D] {X y₁ : D}
    (v : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌)
    (f : nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) ⟶ y₁) :
    (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)).δ 1 (underLiftEdge v f) = v := by
  apply (simplicialUndercategoryVertexEquiv _).injective
  apply Subtype.ext
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).mp
  apply SSet.yonedaEquiv.injective
  have hL : (simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv _
        ((simplicialUndercategory _).δ 1 (underLiftEdge v f))).val =
      stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (underVertexHom v) f) := by
    have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategory _).δ 1 (underLiftEdge v f)) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (underLiftEdge v f) := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_stdSimplex_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, h1, simplicialUndercategoryHomEquiv_naturality]
    dsimp only [underLiftEdge]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hnat := simplicialJoinStdIso_naturality.{w} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat
    have hd : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
        (SimplexCategory.δ (1 : Fin 2))) = stdSimplex.δ (2 : Fin 3) := by
      apply congrArg stdSimplex.map; ext i; fin_cases i <;> rfl
    have hcomm : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (2 : Fin 3) := by
      rw [← hd]
      change (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
          (simplicialJoinStdIso 0 1).hom = _
      rw [hnat, Iso.inv_hom_id_assoc]
    let τ : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ (underVertexHom v) f
    change (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm τ =
      stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm τ
    have h2 := congrArg (· ≫ SSet.yonedaEquiv.symm τ) hcomm
    simpa only [Category.assoc] using h2
  rw [hL, yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_apply_symm_nerve]
  let σ : ComposableArrows D 1 :=
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv _ v).val)
  have hσ0 : σ.obj 0 = X := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv _ v).val = SSet.const (nerveEquiv.symm X) := by
      rw [← joinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
      exact (simplicialUndercategoryVertexEquiv _ v).property
    have h2 := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0) h1
    rw [yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_const_zero] at h2
    exact h2
  have hσ1 : σ.obj 1 = nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) := by
    have hr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv _ v).val =
        simplicialJoinInr Δ[0] Δ[0] ≫ (simplicialUndercategoryVertexEquiv _ v).val := by
      rw [← joinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
    have hu := simplicialUndercategoryVertexEquiv_apply_val
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) v
    have hp := simplicialUndercategoryProjection_homEquiv
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D) (SSet.yonedaEquiv.symm v)
    have h2 := congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ nerve D ↦ (SSet.yonedaEquiv φ).obj 0)
      (hr.trans (by rw [hu, ← hp]))
    rw [yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_symm_comp_app] at h2
    exact h2
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i
    · exact hσ0.symm
    · exact hσ1.symm
  · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change underVertexHom v =
      eqToHom hσ0.symm ≫ σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hσ1
    rfl

private theorem underLiftEdge_tgt {D : Type w} [SmallCategory D] {X y₁ : D}
    (v : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌)
    (f : nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) ⟶ y₁) :
    (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)).δ 0 (underLiftEdge v f) =
      underVertexOfHom (underVertexHom v ≫ f) := by
  apply (simplicialUndercategoryVertexEquiv _).injective
  apply Subtype.ext
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).mp
  apply SSet.yonedaEquiv.injective
  have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategory _).δ 0 (underLiftEdge v f)) =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (underLiftEdge v f) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [simplicialUndercategoryVertexEquiv_apply_val, h1, simplicialUndercategoryHomEquiv_naturality]
  dsimp only [underLiftEdge, underVertexOfHom]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Iso.inv_hom_id_assoc]
  have hnat := simplicialJoinStdIso_naturality.{w} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
  rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat
  have hd : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
      (SimplexCategory.δ (0 : Fin 2))) = stdSimplex.δ (1 : Fin 3) := by
    apply congrArg stdSimplex.map; ext i; fin_cases i <;> rfl
  have hcomm : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (1 : Fin 3) := by
    rw [← hd]
    change (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).hom = _
    rw [hnat, Iso.inv_hom_id_assoc]
  let τ : (nerve D) _⦋2⦌ := ComposableArrows.mk₂ (underVertexHom v) f
  have hL : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm τ =
      stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm τ := by
    have h2 := congrArg (· ≫ SSet.yonedaEquiv.symm τ) hcomm
    simpa only [Category.assoc] using h2
  rw [hL, yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_apply_symm_nerve, yonedaEquiv_apply_symm_nerve]
  refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  change underVertexHom v ≫ f = eqToHom rfl ≫ (underVertexHom v ≫ f) ≫ eqToHom rfl
  simp

private theorem underLiftEdge_proj {D : Type w} [SmallCategory D] {X y₁ : D}
    (v : (simplicialUndercategory (SSet.const (nerveEquiv.symm X) :
      (Δ[0] : SSet.{w}) ⟶ nerve D)) _⦋0⦌)
    (f : nerveEquiv ((simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋0⦌) v) ⟶ y₁) :
    (simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)).app (op ⦋1⦌)
        (underLiftEdge v f) = ComposableArrows.mk₁ f := by
  have hp := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)
    (SSet.yonedaEquiv.symm (underLiftEdge v f)))
  rw [yonedaEquiv_symm_comp_app] at hp
  rw [hp]
  dsimp only [underLiftEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
    simplicialJoinStdIso_inr 0 1]
  have hd : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) = stdSimplex.δ (0 : Fin 3) := by
    apply congrArg stdSimplex.map; ext i; fin_cases i <;> rfl
  rw [hd, yonedaEquiv_stdSimplex_δ_comp, yonedaEquiv_apply_symm_nerve]
  refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  change f = eqToHom rfl ≫ f ≫ eqToHom rfl
  simp

/-- Isomorphism between `simplicialRightCone (nerve I)` and `nerve (I ⋆ pointCat)`. -/
private def rightConeNerveIso (I : Type w) [SmallCategory I] :
    simplicialJoin (nerve I) (Δ[0] : SSet.{w}) ≅ nerve (I ⋆ pointCat.{w}) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (nerve I)).prod (SSet.stdSimplex.isoNerve.{w} 0)) ≪≫
    (LeanFormalizations.Quasicategories.nerveJoinIso I pointCat.{w}).symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeNerveIso_inv_comp_nerveCoconeDiagram {I D : Type w}
    [SmallCategory I] [SmallCategory D] {F : I ⥤ D} (c : Cocone F) :
    (rightConeNerveIso I).inv ≫ nerveCoconeDiagram c =
      nerveMap (coconeJoinExtension ((Functor.const pointCat.{w}).obj c)) := by
  change ((LeanFormalizations.Quasicategories.nerveJoinIso I pointCat.{w}).hom ≫
    simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{w} 0).inv)) ≫
      nerveCoconeDiagram c = _
  rw [Category.assoc, nerveCoconeDiagram_on_join, Iso.hom_inv_id_assoc]

/-- The unique morphism to the cone apex in `I ⋆ pointCat`. -/
private def joinToTop {I : Type w} [SmallCategory I] (z : I ⋆ pointCat.{w}) :
    z ⟶ Join.right (ULift.up 0) :=
  match z with
  | .left i => Join.edge i (ULift.up 0)
  | .right p => eqToHom (congrArg Join.right (congrArg ULift.up (Fin.eq_zero p.down)))

private theorem joinToTop_comp {I : Type w} [SmallCategory I] {z₁ z₂ : I ⋆ pointCat.{w}}
    (α : z₁ ⟶ z₂) : α ≫ joinToTop z₂ = joinToTop z₁ := by
  cases z₁ with
  | left i => exact Subsingleton.elim _ _
  | right p =>
    cases z₂ with
    | left j => exact PEmpty.elim α
    | right q =>
      have hp : p = ULift.up 0 := by cases p with | up p => exact congrArg ULift.up (Fin.eq_zero p)
      have hq : q = ULift.up 0 := by cases q with | up q => exact congrArg ULift.up (Fin.eq_zero q)
      subst hp hq
      have hsub : Subsingleton (Join.right (ULift.up (0 : Fin 1)) ⟶
          (Join.right (ULift.up (0 : Fin 1)) : I ⋆ pointCat.{w})) :=
        ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
      exact Subsingleton.elim _ _

/-- Elementary set-theoretic criterion: if `g ∘ f` is bijective and `f` is surjective, then `g`
is bijective. -/
private theorem bijective_of_comp_bijective_of_surjective {α β γ : Type*} {f : α → β} {g : β → γ}
    (hgf : Function.Bijective (g ∘ f)) (hf : Function.Surjective f) : Function.Bijective g := by
  refine ⟨fun b₁ b₂ hb ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := hf b₁
    obtain ⟨a₂, rfl⟩ := hf b₂
    exact congrArg f (hgf.injective hb)
  · obtain ⟨a, ha⟩ := hgf.surjective c
    exact ⟨f a, ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- For an ordinary cocone `c : Cocone G` and `X : D`, the connected components of the pullback
of `simplicialUndercategory (SSet.const x) ⟶ nerve D` along `nerveCoconeDiagram c` are in
bijection with `X ⟶ c.pt`, sending `(u : X ⟶ F_cone z, z)` to `u ≫ F_cone.map (joinToTop z)`. -/
private theorem pi0_underPullbackCone_bijective {I D : Type w} [SmallCategory I] [SmallCategory D]
    {G : I ⥤ D} (c : Cocone G) (X : D) :
    let p_under := simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{w}) ⟶ nerve D)
    let E_cone := pullback p_under (nerveCoconeDiagram c)
    let F_cone : I ⋆ pointCat.{w} ⥤ D :=
      coconeJoinExtension ((Functor.const pointCat.{w}).obj c)
    ∃ Ψ : π₀ E_cone → (X ⟶ c.pt),
      Function.Bijective Ψ ∧
      ∀ (w : E_cone _⦋0⦌),
        ∃ (heq : nerveEquiv (p_under.app (op ⦋0⦌)
            ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w)) =
          F_cone.obj (nerveEquiv ((rightConeNerveIso I).hom.app (op ⦋0⦌)
            ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w)))),
        Ψ (π₀.mk w) =
          underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w) ≫
            eqToHom heq ≫ F_cone.map (joinToTop (nerveEquiv ((rightConeNerveIso I).hom.app (op ⦋0⦌)
              ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w)))) := by
  intro p_under E_cone F_cone
  have hF_cone : (rightConeNerveIso I).inv ≫ nerveCoconeDiagram c = nerveMap F_cone :=
    rightConeNerveIso_inv_comp_nerveCoconeDiagram c
  have hF_cone' : nerveCoconeDiagram c = (rightConeNerveIso I).hom ≫ nerveMap F_cone := by
    rw [← hF_cone, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let coneObj (w : E_cone _⦋0⦌) : I ⋆ pointCat.{w} :=
    nerveEquiv ((rightConeNerveIso I).hom.app (op ⦋0⦌)
      ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w))
  have hconeObj_eq (w : E_cone _⦋0⦌) :
      nerveEquiv (p_under.app (op ⦋0⦌) ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w)) =
        F_cone.obj (coneObj w) := by
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := p_under) (g := nerveCoconeDiagram c)) (op ⦋0⦌)) w
    change p_under.app (op ⦋0⦌) ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w) =
      (nerveCoconeDiagram c).app (op ⦋0⦌) ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w) at hc
    exact congrArg nerveEquiv (hc.trans (congrArg (fun φ : simplicialJoin (nerve I) (Δ[0] : SSet.{w}) ⟶ nerve D ↦
      φ.app (op ⦋0⦌) ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w)) hF_cone'))
  let ψ_cone_v (w : E_cone _⦋0⦌) : X ⟶ c.pt :=
    underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w) ≫
      eqToHom (hconeObj_eq w) ≫ F_cone.map (joinToTop (coneObj w))
  have hψ_cone_edge {w₀ w₁ : E_cone _⦋0⦌} (e : Edge w₀ w₁) : ψ_cone_v w₀ = ψ_cone_v w₁ := by
    let e₁ : Edge ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₀)
        ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₁) :=
      Edge.mk ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋1⦌) e.edge)
        (by rw [← sset_naturality_δ, e.src_eq]) (by rw [← sset_naturality_δ, e.tgt_eq])
    let e₂ : ComposableArrows (I ⋆ pointCat.{w}) 1 :=
      (pullback.snd p_under (nerveCoconeDiagram c) ≫ (rightConeNerveIso I).hom).app (op ⦋1⦌) e.edge
    have he₂_src : e₂.obj 0 = coneObj w₀ :=
      congrArg nerveEquiv
        ((sset_naturality_δ (pullback.snd p_under (nerveCoconeDiagram c) ≫
          (rightConeNerveIso I).hom) 1 e.edge).symm.trans (congrArg _ e.src_eq))
    have he₂_tgt : e₂.obj 1 = coneObj w₁ :=
      congrArg nerveEquiv
        ((sset_naturality_δ (pullback.snd p_under (nerveCoconeDiagram c) ≫
          (rightConeNerveIso I).hom) 0 e.edge).symm.trans (congrArg _ e.tgt_eq))
    let α : coneObj w₀ ⟶ coneObj w₁ :=
      eqToHom he₂_src.symm ≫ e₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom he₂_tgt
    have hpb : p_under.app (op ⦋1⦌) e₁.edge = (nerveMap F_cone).app (op ⦋1⦌) e₂ := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := p_under) (g := nerveCoconeDiagram c)) (op ⦋1⦌)) e.edge
      change p_under.app (op ⦋1⦌) ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋1⦌) e.edge) =
        (nerveCoconeDiagram c).app (op ⦋1⦌)
          ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋1⦌) e.edge) at hc
      exact hc.trans (congrArg (fun φ : simplicialJoin (nerve I) (Δ[0] : SSet.{w}) ⟶ nerve D ↦
        φ.app (op ⦋1⦌) ((pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋1⦌) e.edge)) hF_cone')
    have hedge := underVertexHom_edge e₁
    have hp0 : (p_under.app (op ⦋1⦌) e₁.edge).obj 0 = F_cone.obj (coneObj w₀) :=
      (congrArg (fun a : ComposableArrows D 1 ↦ a.obj 0) hpb).trans (congrArg F_cone.obj he₂_src)
    have hp1 : (p_under.app (op ⦋1⦌) e₁.edge).obj 1 = F_cone.obj (coneObj w₁) :=
      (congrArg (fun a : ComposableArrows D 1 ↦ a.obj 1) hpb).trans (congrArg F_cone.obj he₂_tgt)
    have hmap : eqToHom hp0.symm ≫
        (p_under.app (op ⦋1⦌) e₁.edge).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
        eqToHom hp1 = F_cone.map α := by
      have hm := composableArrows_congr_map hpb (by decide : (0 : Fin 2) ≤ 1)
      dsimp only [α]
      rw [F_cone.map_comp, F_cone.map_comp, hm]
      exact (eqToHom_sandwich _ _ _ _ _).trans (by
        change eqToHom _ ≫ F_cone.map _ ≫ eqToHom _ = _
        simp [eqToHom_map])
    have hstep : underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₀) ≫
        eqToHom (hconeObj_eq w₀) ≫ F_cone.map α =
        underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₁) ≫
          eqToHom (hconeObj_eq w₁) := by
      rw [← hmap]
      simpa [Category.assoc] using congrArg (· ≫ eqToHom (hconeObj_eq w₁)) hedge
    dsimp only [ψ_cone_v]
    calc underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₀) ≫
          eqToHom (hconeObj_eq w₀) ≫ F_cone.map (joinToTop (coneObj w₀))
        = underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₀) ≫
          eqToHom (hconeObj_eq w₀) ≫ F_cone.map (α ≫ joinToTop (coneObj w₁)) := by
            rw [joinToTop_comp α]
      _ = (underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₀) ≫
            eqToHom (hconeObj_eq w₀) ≫ F_cone.map α) ≫ F_cone.map (joinToTop (coneObj w₁)) := by
            rw [F_cone.map_comp]; simp [Category.assoc]
      _ = (underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₁) ≫
            eqToHom (hconeObj_eq w₁)) ≫ F_cone.map (joinToTop (coneObj w₁)) := by rw [hstep]
      _ = underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w₁) ≫
          eqToHom (hconeObj_eq w₁) ≫ F_cone.map (joinToTop (coneObj w₁)) := Category.assoc _ _ _
  let Ψ_cone : π₀ E_cone → (X ⟶ c.pt) := π₀.lift ψ_cone_v (fun _ _ e ↦ hψ_cone_edge e)
  let topVertex : (simplicialRightCone (nerve I)) _⦋0⦌ :=
    (rightConeNerveIso I).inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (ULift.up 0)))
  have htop_val : (nerveCoconeDiagram c).app (op ⦋0⦌) topVertex = nerveEquiv.symm c.pt := by
    change ((rightConeNerveIso I).inv ≫ nerveCoconeDiagram c).app (op ⦋0⦌) _ = _
    rw [hF_cone]
    rfl
  let coneVertexOfHom (u : X ⟶ c.pt) : E_cone _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (underVertexOfHom u))
      (SSet.yonedaEquiv.symm topVertex)
      (by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_symm_comp_app, yonedaEquiv_symm_comp_app, underVertexOfHom_proj, htop_val]))
  refine ⟨Ψ_cone, Function.bijective_iff_has_inverse.2 ⟨fun u ↦ π₀.mk (coneVertexOfHom u), ?_, ?_⟩,
    fun w ↦ ⟨hconeObj_eq w, rfl⟩⟩
  · intro c₀
    induction c₀ with
    | mk w =>
      let w₁ := (pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌) w
      let f_top : nerveEquiv (p_under.app (op ⦋0⦌) w₁) ⟶ c.pt :=
        eqToHom (hconeObj_eq w) ≫ F_cone.map (joinToTop (coneObj w))
      let e₁ := underLiftEdge w₁ f_top
      let arr : (nerve (I ⋆ pointCat.{w})) _⦋1⦌ := ComposableArrows.mk₁ (joinToTop (coneObj w))
      let e₂ : (simplicialRightCone (nerve I)) _⦋1⦌ :=
        (rightConeNerveIso I).inv.app (op ⦋1⦌) arr
      have hcompat : SSet.yonedaEquiv.symm e₁ ≫ p_under =
          SSet.yonedaEquiv.symm e₂ ≫ nerveCoconeDiagram c := by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_symm_comp_app, yonedaEquiv_symm_comp_app, underLiftEdge_proj]
        change ComposableArrows.mk₁ f_top =
          ((rightConeNerveIso I).inv ≫ nerveCoconeDiagram c).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (joinToTop (coneObj w)))
        rw [hF_cone]
        refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
        · fin_cases i
          · exact hconeObj_eq w
          · rfl
        · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
          subst hi0
          change f_top = eqToHom (hconeObj_eq w) ≫ F_cone.map (joinToTop (coneObj w)) ≫ eqToHom rfl
          simp [f_top]
      let eCone : E_cone _⦋1⦌ := SSet.yonedaEquiv (pullback.lift _ _ hcompat)
      have hfst_e : (pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋1⦌) eCone = e₁ := by
        dsimp only [eCone]
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
        exact Equiv.apply_symm_apply _ e₁
      have hsnd_e : (pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋1⦌) eCone = e₂ := by
        dsimp only [eCone]
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
        exact Equiv.apply_symm_apply _ e₂
      have he_src : E_cone.δ 1 eCone = w := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_symm_comp_app, yonedaEquiv_symm_comp_app, sset_naturality_δ, hfst_e,
            underLiftEdge_src]
        · apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_symm_comp_app, yonedaEquiv_symm_comp_app, sset_naturality_δ, hsnd_e]
          dsimp only [e₂]
          rw [← sset_naturality_δ (rightConeNerveIso I).inv 1 arr]
          have hsrc2 : (nerve (I ⋆ pointCat.{w})).δ 1 arr = nerveEquiv.symm (coneObj w) :=
            ComposableArrows.ext₀ rfl
          rw [hsrc2]
          dsimp only [coneObj]
          erw [Equiv.symm_apply_apply nerveEquiv]
          change ((rightConeNerveIso I).hom ≫ (rightConeNerveIso I).inv).app (op ⦋0⦌) _ = _
          rw [Iso.hom_inv_id]
          rfl
      have he_tgt : E_cone.δ 0 eCone = coneVertexOfHom (ψ_cone_v w) := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_symm_comp_app, yonedaEquiv_symm_comp_app, sset_naturality_δ, hfst_e,
            underLiftEdge_tgt]
          dsimp only [coneVertexOfHom]
          rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
          exact (Equiv.apply_symm_apply _ _).symm
        · apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_symm_comp_app, yonedaEquiv_symm_comp_app, sset_naturality_δ, hsnd_e]
          dsimp only [e₂, coneVertexOfHom]
          rw [← SSet.yonedaEquiv_comp, pullback.lift_snd,
            ← sset_naturality_δ (rightConeNerveIso I).inv 0 arr]
          have htgt2 : (nerve (I ⋆ pointCat.{w})).δ 0 arr =
              nerveEquiv.symm (Join.right (ULift.up 0)) :=
            ComposableArrows.ext₀ rfl
          rw [htgt2]
          exact (Equiv.apply_symm_apply _ topVertex).symm
      exact (π₀.sound (Edge.mk eCone he_src he_tgt)).symm
  · intro u
    change ψ_cone_v (coneVertexOfHom u) = u
    dsimp only [ψ_cone_v]
    have hfst : (pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌)
        (coneVertexOfHom u) = underVertexOfHom u := by
      dsimp only [coneVertexOfHom]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      exact Equiv.apply_symm_apply _ _
    have hsnd : coneObj (coneVertexOfHom u) = Join.right (ULift.up 0) := by
      dsimp only [coneObj, coneVertexOfHom]
      have h1 : (pullback.snd p_under (nerveCoconeDiagram c)).app (op ⦋0⦌)
          (coneVertexOfHom u) = topVertex := by
        dsimp only [coneVertexOfHom]
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
        exact Equiv.apply_symm_apply _ topVertex
      rw [h1]
      dsimp only [topVertex]
      change nerveEquiv (((rightConeNerveIso I).inv ≫ (rightConeNerveIso I).hom).app (op ⦋0⦌) _) = _
      rw [Iso.inv_hom_id]
      exact Equiv.apply_symm_apply _ _
    generalize hconeObj_eq (coneVertexOfHom u) = heq
    generalize hv : (pullback.fst p_under (nerveCoconeDiagram c)).app (op ⦋0⦌)
        (coneVertexOfHom u) = v at hfst heq ⊢
    generalize hz : coneObj (coneVertexOfHom u) = z at hsnd heq ⊢
    subst hfst; subst hsnd
    rw [underVertexHom_underVertexOfHom]
    change (u ≫ eqToHom _) ≫ eqToHom heq ≫ F_cone.map (𝟙 _) = u
    rw [F_cone.map_id]
    simp [Category.assoc]

end OrdinaryHelpers

section OrdinaryBridge

/-- Lifting a `u`-small category into `Type (max u v)` gives a degreewise `u`-small nerve. -/
private theorem functorToTypes_small_nerve_asSmall {J : Type u} [Category.{u} J] :
    FunctorToTypes.Small.{u} (nerve (AsSmall.{max u v} J)) := by
  intro d
  let e : J ≌ AsSmall.{max u v} J := AsSmall.equiv
  let eqv : ComposableArrows J d.unop.len ≃ ComposableArrows (AsSmall.{max u v} J) d.unop.len :=
    { toFun := fun f ↦ f ⋙ e.functor
      invFun := fun g ↦ g ⋙ e.inverse
      left_inv := fun f ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        change f.map _ = eqToHom rfl ≫ f.map _ ≫ eqToHom rfl; simp)
      right_inv := fun g ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        change g.map _ = eqToHom rfl ≫ g.map _ ≫ eqToHom rfl; simp) }
  exact small_of_injective eqv.symm.injective

/-- If the nerve of an ordinary category `D` admits `u`-small ∞-categorical colimits, then `D`
admits all `u`-small ordinary colimits. -/
theorem hasColimitsOfSize_of_admitsSmallColimits_nerve
    (D : Type (max u v)) [SmallCategory D]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, max u v} (nerve D)) :
    HasColimitsOfSize.{u, u} D := by
  refine ⟨fun J _ ↦ ⟨fun F ↦ ?_⟩⟩
  let J' := AsSmall.{max u v} J
  let e : J ≌ J' := AsSmall.equiv
  let F' : J' ⥤ D := e.inverse ⋙ F
  have : FunctorToTypes.Small.{u} (nerve J') := functorToTypes_small_nerve_asSmall.{u, v}
  obtain ⟨q, hq, hcolim⟩ := hD (nerveMap F')
  let c : Cocone F' :=
    nerveEquiv ((nerveCoconeIso F').inv.app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv (nerveMap F')).symm ⟨q, hq⟩))
  have hcq : nerveCoconeDiagram c = q := by
    rw [nerveCoconeDiagram_eq_vertexEquiv]
    dsimp only [c]
    erw [Equiv.symm_apply_apply nerveEquiv]
    change (simplicialUndercategoryVertexEquiv (nerveMap F')
      (((nerveCoconeIso F').inv ≫ (nerveCoconeIso F').hom).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv (nerveMap F')).symm ⟨q, hq⟩))).val = q
    rw [Iso.inv_hom_id]
    exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv (nerveMap F')).apply_symm_apply _)
  obtain ⟨hc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff c).1 (hcq ▸ hcolim)
  have : HasColimit (e.functor ⋙ F') := ⟨⟨c.whisker e.functor, IsColimit.whiskerEquivalence hc e⟩⟩
  exact hasColimit_of_iso ((Functor.associator e.functor e.inverse F).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm F ≪≫ Functor.leftUnitor F).symm

/-- If `C` admits `u`-small colimits and a `0`-truncation functor, then `Disc(C)` admits all
`u`-small ordinary colimits. -/
theorem hasColimitsOfSize_discreteObjectsCategory {C : SSet.{max u v}} [C.Quasicategory]
    (h0 : HasTruncationFunctor 0 C) (hC : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C) :
    HasColimitsOfSize.{u, u} (discreteObjectsCategory C) := by
  have hτ : PresheafAmbient.AdmitsSmallColimits.{u, max u v}
      (truncatedObjects 0 C : SSet.{max u v}) :=
    admitsSmallColimits_truncatedObjects h0 hC
  have : ((𝟭 SSet.{max u v}).obj (truncatedObjects 0 C : SSet.{max u v})).Quasicategory :=
    inferInstanceAs ((truncatedObjects 0 C : SSet.{max u v}).Quasicategory)
  have : ((hoFunctor ⋙ nerveFunctor).obj (truncatedObjects 0 C : SSet.{max u v})).Quasicategory :=
    inferInstanceAs ((nerve (discreteObjectsCategory C)).Quasicategory)
  have hEq : SSet.categoricalEquivalences
      ((nerveAdjunction.unit.app (truncatedObjects 0 C : SSet.{max u v})) :
        (truncatedObjects 0 C : SSet.{max u v}) ⟶ nerve (discreteObjectsCategory C)) :=
    (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit C).categoricalEquivalences
  have hN : PresheafAmbient.AdmitsSmallColimits.{u, max u v} (nerve (discreteObjectsCategory C)) :=
    admitsSmallColimits_of_categoricalEquivalences hEq hτ
  exact hasColimitsOfSize_of_admitsSmallColimits_nerve (discreteObjectsCategory C) hN

/-- Every ∞-topos has a category of discrete objects admitting all small ordinary colimits. -/
theorem _root_.HigherToposTheory.IsInfinityTopos.hasColimitsOfSize_discreteObjectsCategory
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    HasColimitsOfSize.{u, u} (discreteObjectsCategory X) :=
  TruncationFunctorPresentability.hasColimitsOfSize_discreteObjectsCategory.{u, u + 1}
    (hX.hasTruncationFunctor (by omega)) hX.admitsSmallColimits

/-- If the nerve of an ordinary category `D` is locally `u`-small as a quasicategory, then `D`
is locally `u`-small as an ordinary category. -/
theorem locallySmall_of_isLocallySmallQuasicategory_nerve
    (D : Type (max u v)) [SmallCategory D]
    (hD : IsLocallySmallQuasicategory.{u, max u v} (nerve D)) :
    LocallySmall.{u} D := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨K, hKs, _, g, hg⟩ := hD (nerveEquiv.symm x) (nerveEquiv.symm y)
  have hbij : Function.Bijective (mapπ₀ g) :=
    (isIso_iff_bijective (π₀Functor.map g)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components g hg)
  have hsmallK : Small.{u} (π₀ K) :=
    small_of_surjective (α := K _⦋0⦌) (f := π₀.mk)
      (fun c ↦ by induction c with | mk a => exact ⟨a, rfl⟩)
  have hsmallM : Small.{u} (π₀ (rightMappingSpace (C := nerve D)
      (nerveEquiv.symm x) (nerveEquiv.symm y))) :=
    small_of_surjective hbij.surjective
  let φ : π₀ (rightMappingSpace (C := nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) →
      (x ⟶ y) :=
    π₀.lift nerveRightMappingHom (fun _ _ e ↦ nerveRightMappingHom_eq_of_edge e)
  have hφ : Function.Surjective φ := fun f ↦ by
    obtain ⟨v, hv⟩ := nerveRightMappingHom_surjective x y f
    exact ⟨π₀.mk v, hv⟩
  exact small_of_surjective hφ

/-- If `C` is locally `u`-small, then `Disc(C)` is a locally `u`-small ordinary category. -/
theorem locallySmall_discreteObjectsCategory {C : SSet.{max u v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, max u v} C) :
    LocallySmall.{u} (discreteObjectsCategory C) := by
  have hτ : IsLocallySmallQuasicategory.{u, max u v} (truncatedObjects 0 C : SSet.{max u v}) :=
    isLocallySmallQuasicategory_truncatedObjects hC
  have : ((𝟭 SSet.{max u v}).obj (truncatedObjects 0 C : SSet.{max u v})).Quasicategory :=
    inferInstanceAs ((truncatedObjects 0 C : SSet.{max u v}).Quasicategory)
  have : ((hoFunctor ⋙ nerveFunctor).obj (truncatedObjects 0 C : SSet.{max u v})).Quasicategory :=
    inferInstanceAs ((nerve (discreteObjectsCategory C)).Quasicategory)
  have hEq : SSet.categoricalEquivalences
      ((nerveAdjunction.unit.app (truncatedObjects 0 C : SSet.{max u v})) :
        (truncatedObjects 0 C : SSet.{max u v}) ⟶ nerve (discreteObjectsCategory C)) :=
    (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit C).categoricalEquivalences
  have hN : IsLocallySmallQuasicategory.{u, max u v} (nerve (discreteObjectsCategory C)) :=
    hτ.of_categoricalEquivalences hEq
  exact locallySmall_of_isLocallySmallQuasicategory_nerve (discreteObjectsCategory C) hN

/-- Equivalence between a `u`-small poset `J` and its universe lift `ULift.{max u v} J`
equipped with `Preorder.smallCategory`. -/
private def posetLiftEquiv (J : Type u) [PartialOrder J] : J ≌ ULift.{max u v} J where
  functor := { obj := ULift.up, map := fun {a b} h ↦ homOfLE (show ULift.up a ≤ ULift.up b from leOfHom h) }
  inverse := { obj := ULift.down, map := fun {a b} h ↦ homOfLE (show a.down ≤ b.down from leOfHom (X := ULift.{max u v} J) h) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- If the base inclusion `E_base ⟶ E_cone` of the pullback of `X / nerve D` along the colimit
cocone of `G : J ⥤ D` induces a bijection on `π₀`, then `colimit.post G (uliftCoyoneda X)` is
bijective. -/
private theorem bijective_colimit_post_of_bijective_mapπ₀
    {D : Type (max u v)} [SmallCategory D] {J : Type u} [PartialOrder J]
    (G : J ⥤ D) [HasColimit G] (X : D)
    (hBij : Function.Bijective (mapπ₀ (pullback.fst
      (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{max u v}) ⟶ nerve D))
        (nerveCoconeDiagram ((colimit.cocone G).whisker (posetLiftEquiv.{u, v} J).inverse)))
      (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))))) :
    Function.Bijective (colimit.post G (uliftCoyoneda.{u}.obj (op X))) := by
  let eI := posetLiftEquiv.{u, v} J
  let G' : ULift.{max u v} J ⥤ D := eI.inverse ⋙ G
  let c' : Cocone G' := (colimit.cocone G).whisker eI.inverse
  let p_under := simplicialUndercategoryProjection
    (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{max u v}) ⟶ nerve D)
  let E_cone := pullback p_under (nerveCoconeDiagram c')
  let E_base := pullback (pullback.snd p_under (nerveCoconeDiagram c'))
    (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))
  let ι_pb : E_base ⟶ E_cone :=
    pullback.fst (pullback.snd p_under (nerveCoconeDiagram c'))
      (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))
  let π_I : E_base ⟶ nerve (ULift.{max u v} J) :=
    pullback.snd (pullback.snd p_under (nerveCoconeDiagram c'))
      (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))
  obtain ⟨Ψ_cone, hΨ_cone_bij, hΨ_cone_eq⟩ := pi0_underPullbackCone_bijective c' X
  let baseIdx (w : E_base _⦋0⦌) : ULift.{max u v} J :=
    nerveEquiv (π_I.app (op ⦋0⦌) w)
  have hbase_eq (w : E_base _⦋0⦌) :
      nerveEquiv (p_under.app (op ⦋0⦌)
        ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w))) =
        G.obj (baseIdx w).down := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := p_under) (g := nerveCoconeDiagram c')) (op ⦋0⦌))
      (ι_pb.app (op ⦋0⦌) w)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := pullback.snd p_under (nerveCoconeDiagram c'))
        (g := simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))) (op ⦋0⦌)) w
    change p_under.app (op ⦋0⦌) ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
      (ι_pb.app (op ⦋0⦌) w)) = (nerveCoconeDiagram c').app (op ⦋0⦌)
        ((pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w)) at h1
    change (pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w) =
      (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J))).app (op ⦋0⦌)
        (π_I.app (op ⦋0⦌) w) at h2
    have h3 : (nerveCoconeDiagram c').app (op ⦋0⦌)
        ((pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w)) =
        (nerveMap G').app (op ⦋0⦌) (π_I.app (op ⦋0⦌) w) :=
      (congrArg ((nerveCoconeDiagram c').app (op ⦋0⦌)) h2).trans
        (congrArg (fun φ : nerve (ULift.{max u v} J) ⟶ nerve D ↦ φ.app (op ⦋0⦌)
          (π_I.app (op ⦋0⦌) w)) (nerveCoconeDiagram_inl c'))
    exact congrArg nerveEquiv (h1.trans h3)
  let ψ_base_v (w : E_base _⦋0⦌) : colimit (G ⋙ uliftCoyoneda.{u}.obj (op X)) :=
    colimit.ι (G ⋙ uliftCoyoneda.{u}.obj (op X)) (baseIdx w).down
      (ULift.up (underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
        (ι_pb.app (op ⦋0⦌) w)) ≫ eqToHom (hbase_eq w)))
  have hψ_base_edge {w₀ w₁ : E_base _⦋0⦌} (e : Edge w₀ w₁) : ψ_base_v w₀ = ψ_base_v w₁ := by
    let e₁ : Edge ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w₀))
        ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w₁)) :=
      Edge.mk ((ι_pb ≫ pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋1⦌) e.edge)
        (by rw [← sset_naturality_δ, e.src_eq]; rfl)
        (by rw [← sset_naturality_δ, e.tgt_eq]; rfl)
    let eI_arr : ComposableArrows (ULift.{max u v} J) 1 :=
      (pullback.snd (pullback.snd p_under (nerveCoconeDiagram c'))
        (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))).app (op ⦋1⦌) e.edge
    have heI_src : eI_arr.obj 0 = baseIdx w₀ :=
      congrArg nerveEquiv
        ((sset_naturality_δ (pullback.snd (pullback.snd p_under (nerveCoconeDiagram c'))
          (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))) 1 e.edge).symm.trans
          (congrArg _ e.src_eq))
    have heI_tgt : eI_arr.obj 1 = baseIdx w₁ :=
      congrArg nerveEquiv
        ((sset_naturality_δ (pullback.snd (pullback.snd p_under (nerveCoconeDiagram c'))
          (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))) 0 e.edge).symm.trans
          (congrArg _ e.tgt_eq))
    let mI : baseIdx w₀ ⟶ baseIdx w₁ :=
      eqToHom heI_src.symm ≫ eI_arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom heI_tgt
    have hpb : p_under.app (op ⦋1⦌) e₁.edge = (nerveMap G').app (op ⦋1⦌) eI_arr := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := p_under) (g := nerveCoconeDiagram c')) (op ⦋1⦌))
        (ι_pb.app (op ⦋1⦌) e.edge)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := pullback.snd p_under (nerveCoconeDiagram c'))
          (g := simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))) (op ⦋1⦌)) e.edge
      change p_under.app (op ⦋1⦌) e₁.edge = (nerveCoconeDiagram c').app (op ⦋1⦌)
        ((pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋1⦌) (ι_pb.app (op ⦋1⦌) e.edge)) at h1
      change (pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋1⦌) (ι_pb.app (op ⦋1⦌) e.edge) =
        (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J))).app (op ⦋1⦌) eI_arr at h2
      have h3 : (nerveCoconeDiagram c').app (op ⦋1⦌)
          ((pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋1⦌) (ι_pb.app (op ⦋1⦌) e.edge)) =
          (nerveMap G').app (op ⦋1⦌) eI_arr :=
        (congrArg ((nerveCoconeDiagram c').app (op ⦋1⦌)) h2).trans
          (congrArg (fun φ : nerve (ULift.{max u v} J) ⟶ nerve D ↦ φ.app (op ⦋1⦌) eI_arr)
            (nerveCoconeDiagram_inl c'))
      exact h1.trans h3
    have hedge := underVertexHom_edge e₁
    have hw : colimit.ι (G ⋙ uliftCoyoneda.{u}.obj (op X)) (baseIdx w₁).down
        (ULift.up ((underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
          (ι_pb.app (op ⦋0⦌) w₀)) ≫ eqToHom (hbase_eq w₀)) ≫ G'.map mI)) =
        ψ_base_v w₀ :=
      congrArg (fun f ↦ f (ULift.up (underVertexHom
          ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
            (ι_pb.app (op ⦋0⦌) w₀)) ≫ eqToHom (hbase_eq w₀))))
        (colimit.w (G ⋙ uliftCoyoneda.{u}.obj (op X)) (eI.inverse.map mI))
    rw [← hw]
    dsimp only [ψ_base_v]
    congr 1
    apply ULift.ext
    change (underVertexHom _ ≫ eqToHom (hbase_eq w₀)) ≫ G'.map mI =
      underVertexHom _ ≫ eqToHom (hbase_eq w₁)
    have hp0 : (p_under.app (op ⦋1⦌) e₁.edge).obj 0 = G'.obj (baseIdx w₀) :=
      (congrArg (fun a : ComposableArrows D 1 ↦ a.obj 0) hpb).trans (congrArg G'.obj heI_src)
    have hp1 : (p_under.app (op ⦋1⦌) e₁.edge).obj 1 = G'.obj (baseIdx w₁) :=
      (congrArg (fun a : ComposableArrows D 1 ↦ a.obj 1) hpb).trans (congrArg G'.obj heI_tgt)
    have hmap : eqToHom hp0.symm ≫
        (p_under.app (op ⦋1⦌) e₁.edge).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
        eqToHom hp1 = G'.map mI := by
      have hm := composableArrows_congr_map hpb (by decide : (0 : Fin 2) ≤ 1)
      dsimp only [mI]
      rw [G'.map_comp, G'.map_comp, hm]
      exact (eqToHom_sandwich _ _ _ _ _).trans (by
        change eqToHom _ ≫ G'.map _ ≫ eqToHom _ = _
        simp [eqToHom_map])
    rw [← hmap]
    simpa [Category.assoc] using congrArg (· ≫ eqToHom (hbase_eq w₁)) hedge
  let Ψ_base : π₀ E_base → colimit (G ⋙ uliftCoyoneda.{u}.obj (op X)) :=
    π₀.lift ψ_base_v (fun _ _ e ↦ hψ_base_edge e)
  have hΨ_base_surj : Function.Surjective Ψ_base := by
    intro y
    obtain ⟨j, ⟨u⟩, rfl⟩ :=
      Types.jointly_surjective_of_isColimit (colimit.isColimit (G ⋙ uliftCoyoneda.{u}.obj (op X))) y
    let i : ULift.{max u v} J := ULift.up j
    let w_cone : E_cone _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm (underVertexOfHom (u : X ⟶ G'.obj i)))
        (SSet.yonedaEquiv.symm (nerveEquiv.symm i) ≫
          simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))
        (by
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_symm_comp_app, underVertexOfHom_proj, Category.assoc]
          have hinl : (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)) ≫
              nerveCoconeDiagram c') = nerveMap G' := nerveCoconeDiagram_inl c'
          rw [hinl, yonedaEquiv_symm_comp_app]
          exact nerveEquiv.injective rfl))
    let w_base : E_base _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm w_cone)
        (SSet.yonedaEquiv.symm (nerveEquiv.symm i))
        (by
          dsimp only [w_cone]
          rw [Equiv.symm_apply_apply, pullback.lift_snd]))
    refine ⟨π₀.mk w_base, ?_⟩
    change ψ_base_v w_base = _
    dsimp only [ψ_base_v]
    have hbi : baseIdx w_base = i := by
      dsimp only [baseIdx, π_I, w_base]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      exact (congrArg nerveEquiv (yonedaEquiv_apply_symm_nerve (nerveEquiv.symm i))).trans
        (Equiv.apply_symm_apply nerveEquiv i)
    have hfst : (pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
        (ι_pb.app (op ⦋0⦌) w_base) = underVertexOfHom (u : X ⟶ G'.obj i) := by
      have h1 : ι_pb.app (op ⦋0⦌) w_base = w_cone := by
        dsimp only [ι_pb, w_base]
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
        exact Equiv.apply_symm_apply _ w_cone
      rw [h1]
      dsimp only [w_cone]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      exact Equiv.apply_symm_apply _ _
    have hj : (baseIdx w_base).down = j := congrArg ULift.down hbi
    generalize hbase_eq w_base = hbe
    generalize hv : (pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
        (ι_pb.app (op ⦋0⦌) w_base) = v at hfst hbe ⊢
    generalize hj' : (baseIdx w_base).down = j' at hj hbe ⊢
    subst hfst; subst hj
    rw [underVertexHom_underVertexOfHom]
    congr 1
    apply ULift.ext
    change (u ≫ eqToHom _) ≫ eqToHom hbe = u
    simp [Category.assoc]
  have hcomm :
      (colimit.post G (uliftCoyoneda.{u}.obj (op X))) ∘ Ψ_base =
        Equiv.ulift.symm ∘ Ψ_cone ∘ mapπ₀ ι_pb := by
    funext c₀
    induction c₀ with
    | mk w =>
      obtain ⟨heq, hΨ⟩ := hΨ_cone_eq (ι_pb.app (op ⦋0⦌) w)
      change colimit.post G (uliftCoyoneda.{u}.obj (op X)) (ψ_base_v w) =
        ULift.up (Ψ_cone (π₀.mk (ι_pb.app (op ⦋0⦌) w)))
      rw [hΨ]
      have hpost : colimit.post G (uliftCoyoneda.{u}.obj (op X)) (ψ_base_v w) =
          ULift.up ((underVertexHom ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
            (ι_pb.app (op ⦋0⦌) w)) ≫ eqToHom (hbase_eq w)) ≫ colimit.ι G (baseIdx w).down) :=
        congrArg (fun f ↦ f (ULift.up (underVertexHom
            ((pullback.fst p_under (nerveCoconeDiagram c')).app (op ⦋0⦌)
              (ι_pb.app (op ⦋0⦌) w)) ≫ eqToHom (hbase_eq w))))
          (colimit.ι_post G (uliftCoyoneda.{u}.obj (op X)) (baseIdx w).down)
      rw [hpost]
      apply ULift.ext
      have hcone_inl : nerveEquiv ((rightConeNerveIso (ULift.{max u v} J)).hom.app (op ⦋0⦌)
          ((pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w))) =
          Join.left (baseIdx w) := by
        dsimp only [baseIdx]
        have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := pullback.snd p_under (nerveCoconeDiagram c'))
            (g := simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))) (op ⦋0⦌)) w
        change (pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w) =
          (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J))).app (op ⦋0⦌) _ at h2
        rw [h2]
        have hinl : simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)) ≫
            (rightConeNerveIso (ULift.{max u v} J)).hom =
            nerveMap (Join.inclLeft (ULift.{max u v} J) pointCat.{max u v}) := by
          dsimp only [rightConeNerveIso]
          rw [Iso.trans_hom, ← Category.assoc]
          have h := simplicialJoinInl_naturality (𝟙 (nerve (ULift.{max u v} J)))
            (SSet.stdSimplex.isoNerve.{max u v} 0).hom
          rw [Category.id_comp] at h
          change (simplicialJoinInl (nerve (ULift.{max u v} J)) Δ[0] ≫
            simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{max u v} J)) ×ₘ
              (SSet.stdSimplex.isoNerve 0).hom)) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{max u v} J)
                pointCat.{max u v}).inv = _
          rw [h]
          exact LeanFormalizations.Quasicategories.nerveJoinIso_inl (ULift.{max u v} J)
            pointCat.{max u v}
        exact congrArg nerveEquiv (congrArg (fun φ : nerve (ULift.{max u v} J) ⟶
          nerve (ULift.{max u v} J ⋆ pointCat.{max u v}) ↦ φ.app (op ⦋0⦌)
            (π_I.app (op ⦋0⦌) w)) hinl)
      let F_cone : ULift.{max u v} J ⋆ pointCat.{max u v} ⥤ D :=
        coconeJoinExtension ((Functor.const pointCat.{max u v}).obj c')
      change (underVertexHom _ ≫ eqToHom (hbase_eq w)) ≫ colimit.ι G (baseIdx w).down =
        underVertexHom _ ≫ eqToHom heq ≫ F_cone.map (joinToTop _)
      generalize hz : nerveEquiv ((rightConeNerveIso (ULift.{max u v} J)).hom.app (op ⦋0⦌)
        ((pullback.snd p_under (nerveCoconeDiagram c')).app (op ⦋0⦌) (ι_pb.app (op ⦋0⦌) w))) =
        z at hcone_inl heq ⊢
      subst hcone_inl
      change (underVertexHom _ ≫ eqToHom (hbase_eq w)) ≫ colimit.ι G (baseIdx w).down =
        underVertexHom _ ≫ eqToHom heq ≫ c'.ι.app (baseIdx w)
      exact Category.assoc _ _ _
  exact bijective_of_comp_bijective_of_surjective
    (hcomm ▸ Equiv.ulift.symm.bijective.comp (hΨ_cone_bij.comp hBij)) hΨ_base_surj

private theorem bijective_colimit_post_of_bijective_mapπ₀_vertex
    {D : Type (max u v)} [SmallCategory D] {J : Type u} [PartialOrder J]
    (G : J ⥤ D) [HasColimit G] (x : (nerve D) _⦋0⦌)
    (hBij : Function.Bijective (mapπ₀ (pullback.fst
      (pullback.snd (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ nerve D))
        (nerveCoconeDiagram ((colimit.cocone G).whisker (posetLiftEquiv.{u, v} J).inverse)))
      (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J)))))) :
    Function.Bijective (colimit.post G (uliftCoyoneda.{u}.obj (op (nerveEquiv x)))) := by
  have hx : x = (nerveEquiv.symm (nerveEquiv x) : (nerve D) _⦋0⦌) :=
    (Equiv.symm_apply_apply nerveEquiv x).symm
  exact bijective_colimit_post_of_bijective_mapπ₀ G (nerveEquiv x) (hx ▸ hBij)

/-- A `κ`-compact object in `nerve D` is `κ`-poset-compact in `D` (HTT Definition A.1.1.1). -/
private theorem isPosetCompact_of_isKappaCompactObject_nerve
    {D : Type (max u v)} [SmallCategory D] {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {x : (nerve D) _⦋0⦌} (hX : IsKappaCompactObject.{max u v, u, u} (C := nerve D) κ x) :
    IsPosetCompact (nerveEquiv x) κ := by
  intro J _ _ G _
  have hI : IsKappaFiltered (nerve (ULift.{max u v} J)) κ :=
    (isKappaFiltered_nerve_iff (A := ULift.{max u v} J) (Fact.out : κ.IsRegular)).2 fun S hS ↦ by
      let S' : Set J := {j | ULift.up j ∈ S}
      have hS' : HasCardinalLT S' κ :=
        hS.of_injective (fun j ↦ ⟨ULift.up j.1, j.2⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.down) h))
      exact ⟨ULift.up (IsCardinalFiltered.max (Subtype.val : S' → J) hS'), fun a ha ↦
        show a.down ≤ IsCardinalFiltered.max (Subtype.val : S' → J) hS' from
          leOfHom (IsCardinalFiltered.toMax (Subtype.val : S' → J) hS' ⟨a.down, ha⟩)⟩
  have : FunctorToTypes.Small.{u} (nerve (ULift.{max u v} J)) := by
    intro d
    let eqv : ComposableArrows J d.unop.len ≃ ComposableArrows (ULift.{max u v} J) d.unop.len :=
      { toFun := fun f ↦ f ⋙ (posetLiftEquiv.{u, v} J).functor
        invFun := fun g ↦ g ⋙ (posetLiftEquiv.{u, v} J).inverse
        left_inv := fun f ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun g ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    exact small_of_injective eqv.symm.injective
  let c' : Cocone ((posetLiftEquiv.{u, v} J).inverse ⋙ G) :=
    (colimit.cocone G).whisker (posetLiftEquiv.{u, v} J).inverse
  have hc' : IsColimit c' :=
    IsColimit.whiskerEquivalence (colimit.isColimit G) (posetLiftEquiv.{u, v} J).symm
  let c_diag : simplicialRightCone (nerve (ULift.{max u v} J)) ⟶ nerve D :=
    nerveCoconeDiagram c'
  have hcolim : IsColimitDiagram c_diag :=
    (isColimitDiagram_nerveCoconeDiagram_iff c').2 ⟨hc'⟩
  have hgeom := (isColimitDiagram_compactTestCone_iff x c_diag).1 (hX.2 hI c_diag hcolim)
  have hBij : Function.Bijective (mapπ₀ (pullback.fst
      (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ nerve D))
        c_diag)
      (simplicialRightConeDiagram.app (nerve (ULift.{max u v} J))))) :=
    (isIso_iff_bijective (π₀Functor.map _)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ hgeom)
  exact bijective_colimit_post_of_bijective_mapπ₀_vertex G x hBij

private theorem isOrdinaryPresentable_of_colimitGenerators
    (D : Type (max u v)) [SmallCategory D] [HasColimitsOfSize.{u, u} D] [LocallySmall.{u} D]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (P : ObjectProperty D) [ObjectProperty.Small.{u} P]
    (hGen : ∀ X : D, ∃ (J : Type u) (_ : SmallCategory J), P.colimitsOfShape J X)
    (hPres : ∀ X : D, P X → IsCardinalPresentable X κ) :
    IsOrdinaryPresentable.{u} D :=
  (isOrdinaryPresentable_iff_isLocallyPresentable.{u} D).2
    ⟨κ, inferInstance, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator D κ).2
      ⟨P, inferInstance, ObjectProperty.IsStrongGenerator.mk_of_exists_colimitsOfShape hGen, hPres⟩⟩

set_option maxHeartbeats 400000 in
/-- **HTT Remark 5.5.6.21 (ordinary-category bridge).** If the nerve of an ordinary category `D`
is a presentable quasicategory, then `D` is a presentable (locally presentable) ordinary category
in the sense of HTT Definition A.1.1.2. -/
theorem isOrdinaryPresentable_of_isPresentableQuasicategory_nerve
    (D : Type (max u v)) [SmallCategory D]
    (hD : IsPresentableQuasicategory.{u, max u v} (nerve D)) :
    IsOrdinaryPresentable.{u} D := by
  have : HasColimitsOfSize.{u, u} D :=
    hasColimitsOfSize_of_admitsSmallColimits_nerve D hD.2
  have : LocallySmall.{u} D :=
    locallySmall_of_isLocallySmallQuasicategory_nerve D hD.1.1
  obtain ⟨κ, hHasColim, B, hBquasi, hBsmall, f, hf, hCompact, hGen⟩ := hD.1.2
  have : Fact κ.IsRegular := ⟨hHasColim.isRegular⟩
  let P : ObjectProperty D := fun X ↦ ∃ b : B _⦋0⦌, nerveEquiv (f.app (op ⦋0⦌) b) = X
  have : ObjectProperty.Small.{u} P := by
    have : Small.{u} (B _⦋0⦌) := hBsmall (op ⦋0⦌)
    exact small_of_surjective (α := B _⦋0⦌) (β := Subtype P)
      (f := fun b ↦ ⟨nerveEquiv (f.app (op ⦋0⦌) b), ⟨b, rfl⟩⟩)
      (fun ⟨X, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩)
  have hP_gen : ∀ X : D, ∃ (J : Type u) (_ : SmallCategory J), P.colimitsOfShape J X := by
    intro X
    obtain ⟨K, hKsmall, _, d, c, hc_diag, hc_colim, ⟨eX⟩⟩ := hGen (nerveEquiv.symm X)
    let i := categoryOfSimplicesLastVertex K
    have hi : IsCofinal i := isCofinal_categoryOfSimplicesLastVertex K
    let c' : simplicialRightCone (nerve (CategoryOfSimplices K)) ⟶ nerve D :=
      simplicialRightConeFunctor.map i ≫ c
    have hc'_colim : IsColimitDiagram c' := (hi.isColimitDiagram_reindex_iff c).2 hc_colim
    let G' : CategoryOfSimplices K ⥤ D :=
      (nerveFunctor.fullyfaithful.preimage (X := Cat.of (CategoryOfSimplices K)) (Y := Cat.of D)
        (i ≫ d ≫ f)).toFunctor
    have hG' : nerveMap G' = i ≫ d ≫ f :=
      nerveFunctor.fullyfaithful.map_preimage (X := Cat.of (CategoryOfSimplices K)) (Y := Cat.of D)
        (i ≫ d ≫ f)
    have hc'_inl : simplicialRightConeDiagram.app (nerve (CategoryOfSimplices K)) ≫ c' =
        nerveMap G' := by
      dsimp only [c']
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality i, Category.assoc, hc_diag, hG']
      rfl
    let coc : Cocone G' :=
      nerveEquiv ((nerveCoconeIso G').inv.app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv (nerveMap G')).symm ⟨c', hc'_inl⟩))
    have hcoc_eq : nerveCoconeDiagram coc = c' := by
      rw [nerveCoconeDiagram_eq_vertexEquiv]
      dsimp only [coc]
      erw [Equiv.symm_apply_apply nerveEquiv]
      change (simplicialUndercategoryVertexEquiv (nerveMap G')
        (((nerveCoconeIso G').inv ≫ (nerveCoconeIso G').hom).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv (nerveMap G')).symm ⟨c', hc'_inl⟩))).val = c'
      rw [Iso.inv_hom_id]
      exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv (nerveMap G')).apply_symm_apply _)
    obtain ⟨hcoc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff coc).1 (hcoc_eq ▸ hc'_colim)
    have hpt : nerveEquiv.symm coc.pt = c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have hinr := congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr coc)
      rw [yonedaEquiv_apply_symm_nerve, hcoc_eq] at hinr
      dsimp only [c'] at hinr
      have h1 : SSet.yonedaEquiv (simplicialJoinInr (nerve (CategoryOfSimplices K)) (Δ[0] : SSet.{max u v}) ≫
          simplicialRightConeFunctor.map i ≫ c) =
          c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
        rw [SSet.yonedaEquiv_comp]
        change c.app (op ⦋0⦌) ((simplicialRightConeFunctor.map i).app (op ⦋0⦌)
          (simplicialRightConeVertex (nerve (CategoryOfSimplices K)))) = _
        exact congrArg (c.app (op ⦋0⦌)) (simplicialRightConeVertex_map i)
      exact hinr.symm.trans h1
    let isoX : coc.pt ≅ X := by
      let isoHo : SSet.HomotopyCategory.mk (X := nerve D) (nerveEquiv.symm coc.pt) ≅
          SSet.HomotopyCategory.mk (X := nerve D) (nerveEquiv.symm X) :=
        eqToIso (congrArg (SSet.HomotopyCategory.mk (X := nerve D)) hpt) ≪≫ eX
      let ε := (nerveAdjunction.counit.app (Cat.of D)).toFunctor
      have hε (a : D) : ε.obj (SSet.HomotopyCategory.mk (nerveEquiv.symm a)) = a := by
        have h := congrArg (fun F : (nerve D) ⟶ nerve D ↦ nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm a)))
          (nerveAdjunction.right_triangle_components (Cat.of D))
        have hu := nerveAdjunction_unit_vertex (C := nerve D) (nerveEquiv.symm a)
        change ε.obj (nerveEquiv ((nerveAdjunction.unit.app (nerve D)).app (op ⦋0⦌)
          (nerveEquiv.symm a))) = a at h
        erw [hu] at h
        exact h
      exact eqToIso (hε coc.pt).symm ≪≫ ε.mapIso isoHo ≪≫ eqToIso (hε X)
    have : Small.{u} (CategoryOfSimplices K) := by
      let eqv : CategoryOfSimplices K ≃ Σ n : ℕ, K _⦋n⦌ :=
        { toFun := fun x ↦ ⟨x.1, SSet.yonedaEquiv x.2⟩
          invFun := fun y ↦ ⟨y.1, SSet.yonedaEquiv.symm y.2⟩
          left_inv := fun ⟨n, σ⟩ ↦ by simp
          right_inv := fun ⟨n, s⟩ ↦ by simp }
      have : ∀ n : ℕ, Small.{u} (K _⦋n⦌) := fun n ↦ hKsmall (op ⦋n⦌)
      exact small_of_injective eqv.injective
    have : LocallySmall.{u} (CategoryOfSimplices K) := by
      refine ⟨fun x y ↦ ?_⟩
      let inj : (x ⟶ y) → (⦋x.1⦌ ⟶ ⦋y.1⦌) := fun f ↦ stdSimplex.fullyFaithful.preimage f.hom.left
      refine small_of_injective (f := inj) fun f₁ f₂ h ↦ ?_
      apply InducedCategory.hom_ext
      apply Over.OverMorphism.ext
      have h' := congrArg stdSimplex.map h
      dsimp only [inj] at h'
      rwa [stdSimplex.fullyFaithful.map_preimage, stdSimplex.fullyFaithful.map_preimage] at h'
    let J := ShrinkHoms.{u} (Shrink.{u} (CategoryOfSimplices K))
    let eJ : CategoryOfSimplices K ≌ J :=
      (Shrink.equivalence.{u} (CategoryOfSimplices K)).trans
        (ShrinkHoms.equivalence.{u} (Shrink.{u} (CategoryOfSimplices K)))
    refine ⟨J, inferInstance, ⟨{
      diag := eJ.inverse ⋙ G'
      ι := ((coc.whisker eJ.inverse).extend isoX.hom).ι
      isColimit := (IsColimit.whiskerEquivalence hcoc eJ.symm).ofIsoColimit
        (Cocone.ext isoX (fun _ ↦ rfl)) }, fun j ↦ ?_⟩⟩
    let s := eJ.inverse.obj j
    refine ⟨(i ≫ d).app (op ⦋0⦌) (nerveEquiv.symm s), ?_⟩
    have hobj := congrArg (fun φ : nerve (CategoryOfSimplices K) ⟶ nerve D ↦
      nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm s))) hG'
    exact hobj.symm
  have hP_pres : ∀ X : D, P X → IsCardinalPresentable X κ := by
    rintro X ⟨b, rfl⟩
    exact (isPosetCompact_iff_isCardinalPresentable _ κ).1
      (isPosetCompact_of_isKappaCompactObject_nerve (hCompact b))
  exact isOrdinaryPresentable_of_colimitGenerators D κ P hP_gen hP_pres

/-- **HTT Remark 5.5.6.21 (second sentence).** If `τ≤0 C` is a presentable quasicategory, then
the ordinary category `Disc(C)` of discrete objects of `C` is a presentable ordinary category
in the sense of HTT Definition A.1.1.2. -/
theorem isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory
    {C : SSet.{max u v}} [C.Quasicategory]
    (h0 : IsPresentableQuasicategory.{u, max u v} (truncatedObjects 0 C : SSet.{max u v})) :
    IsOrdinaryPresentable.{u} (discreteObjectsCategory C) := by
  have : ((𝟭 SSet.{max u v}).obj (truncatedObjects 0 C : SSet.{max u v})).Quasicategory :=
    inferInstanceAs ((truncatedObjects 0 C : SSet.{max u v}).Quasicategory)
  have : ((hoFunctor ⋙ nerveFunctor).obj (truncatedObjects 0 C : SSet.{max u v})).Quasicategory :=
    inferInstanceAs ((nerve (discreteObjectsCategory C)).Quasicategory)
  have hEq : SSet.categoricalEquivalences
      ((nerveAdjunction.unit.app (truncatedObjects 0 C : SSet.{max u v})) :
        (truncatedObjects 0 C : SSet.{max u v}) ⟶ nerve (discreteObjectsCategory C)) :=
    (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit C).categoricalEquivalences
  have hN : IsPresentableQuasicategory.{u, max u v} (nerve (discreteObjectsCategory C)) :=
    h0.of_categoricalEquivalences hEq
  exact isOrdinaryPresentable_of_isPresentableQuasicategory_nerve (discreteObjectsCategory C) hN

/-- **HTT Remark 5.5.6.21 (second sentence, Mathlib form).** If `τ≤0 C` is a presentable
quasicategory, then `Disc(C)` is locally presentable. -/
theorem isLocallyPresentable_discreteObjectsCategory_of_isPresentableQuasicategory
    {C : SSet.{max u v}} [C.Quasicategory]
    (h0 : IsPresentableQuasicategory.{u, max u v} (truncatedObjects 0 C : SSet.{max u v})) :
    IsLocallyPresentable.{u} (discreteObjectsCategory C) :=
  (isOrdinaryPresentable_iff_isLocallyPresentable.{u} (discreteObjectsCategory C)).1
    (isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory h0)

/-- **HTT Remark 5.5.6.21 (combined form, conditional on accessibility of `τ≤0 C`).** If `C` is
presentable, admits a `0`-truncation functor, and `τ≤0 C` is `κ`-accessible for some small regular
`κ`, then `Disc(C)` is an ordinary presentable category (HTT Definition A.1.1.2). -/
theorem isOrdinaryPresentable_discreteObjectsCategory_of_isKappaAccessible
    {C : SSet.{max u v}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max u v} C) (h0 : HasTruncationFunctor 0 C)
    (hacc : ∃ κ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{max u v, u, u} (truncatedObjects 0 C : SSet.{max u v}) κ) :
    IsOrdinaryPresentable.{u} (discreteObjectsCategory C) :=
  isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory
    (isPresentableQuasicategory_truncatedObjects_of_isKappaAccessible hC h0 hacc)

end OrdinaryBridge

end

end HigherToposTheory.TruncationFunctorPresentability
