module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter7.ClosedComplementLocality
public import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.EdgeHomotopies
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import HigherToposTheory.Chapter2.LeftFibrationTransportSquare
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter2.RelativeUndercategories
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.SliceSectionRestriction
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.PullbackStableArrowClasses
import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter7.StrictInitialTruncation
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Closed complement subtopoi: support invariance and universal property

Formalization of **HTT Lemma 7.3.2.5, Definition 7.3.2.6, and Lemma 7.3.2.11**
(April 9, 2017, [PDF pp. 778–780](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=778),
printed pp. 760–762):

- **Definition 7.3.2.6**: For a quasicategory `C` and an object `U : C _⦋0⦌`, `closedSubtopos C U`
  (`C/U`) is the full subcategory spanned by objects trivial on `U` (in the sense of HTT
  Lemma 7.3.2.4, `ClosedComplementLocality.awayLocality_tfae`). The partially ordered set
  `SubterminalClass C` (`Sub(1_C)`) of homotopy equivalence classes of `(-1)`-truncated objects
  carries the descended map `closedSubtoposOfSubterminal C : SubterminalClass C → C.Subcomplex`
  (`X/U` for `U ∈ Sub(1_X)`), and `IsClosedImmersion` defines a closed immersion of ∞-topoi.
- **Lemma 7.3.2.5**: Any morphism `g : U → V` induces `closedSubtopos C V ≤ closedSubtopos C U`;
  if `g` is an effective epimorphism in a quasicategory with pullbacks and universal simplicial
  colimits (in particular, any ∞-topos), then `closedSubtopos C U = closedSubtopos C V` (so in
  particular `C/X = C/[τ_{-1} X]` depends only on the support of `X`).
- **Lemma 7.3.2.11**: For quasicategories `X` and `Y` where `X` has universal empty colimits,
  `Y` admits finite limits, and `U : Y _⦋0⦌` has a geometric inclusion `Y/U ↪ Y` (as holds for
  every ∞-topos by HTT Proposition 7.3.2.3), postcomposition with `closedSubtopos Y U ↪ Y`
  identifies `Fun_*(X, Y/U)` (`geometricMorphisms X (closedSubtopos Y U)`) isomorphically with
  the full subcategory of `Fun_*(X, Y)` consisting of the geometric morphisms `π_* : X ⟶ Y` whose
  left adjoint `π^*` sends `U` to an initial object of `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible rightMappingSpace
  simplicialJoin simplicialJoinInl simplicialJoinInr
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u w

namespace HigherToposTheory
namespace ClosedComplementSubtopos

noncomputable section

open ClosedComplementLocality

private abbrev pt {C : SSet.{u}} (x : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C :=
  SSet.const x

private abbrev edgeMap {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  SSet.yonedaEquiv.symm e.edge

private theorem edgeMap_src {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ edgeMap e = pt x :=
  (stdSimplex.δ_comp_yonedaEquiv_symm e.edge (1 : Fin 2)).trans
    ((congrArg SSet.yonedaEquiv.symm e.src_eq).trans (SSet.yonedaEquiv_symm_zero _))

private theorem edgeMap_tgt {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ edgeMap e = pt y :=
  (stdSimplex.δ_comp_yonedaEquiv_symm e.edge (0 : Fin 2)).trans
    ((congrArg SSet.yonedaEquiv.symm e.tgt_eq).trans (SSet.yonedaEquiv_symm_zero _))

/-! ### Section 1: Objects trivial on `U`, closed subtopoi, and closed immersions (HTT 7.3.2.6) -/

/-- The property of an object `X` of `C` being trivial on `U` (HTT Lemma 7.3.2.4, condition (2)):
for every `V` admitting an edge `V → U`, the mapping space `Map_C(V, X)` is weakly contractible. -/
@[expose] def isTrivialOn (C : SSet.{u}) (U : C _⦋0⦌) : ObjectProperty C.HomotopyCategory :=
  fun x ↦ ∀ V : C _⦋0⦌, Nonempty (C.Edge V U) →
    IsWeaklyContractible (leftMappingSpace V (HomotopyCategory.objEquiv x))

/-- Unfolding `isTrivialOn C U` at a vertex `X : C _⦋0⦌`. -/
theorem isTrivialOn_iff {C : SSet.{u}} (U X : C _⦋0⦌) :
    isTrivialOn C U (HomotopyCategory.objEquiv.symm X) ↔
      ∀ V : C _⦋0⦌, Nonempty (C.Edge V U) → IsWeaklyContractible (leftMappingSpace V X) := by
  simp only [isTrivialOn, Equiv.apply_symm_apply]

/-- Equivalence of `isTrivialOn C U` with `awayClass`-locality (HTT Lemma 7.3.2.4, `(1) ⇔ (2)`). -/
theorem isTrivialOn_iff_isLocal_awayClass {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    {i : C _⦋0⦌} (hi : IsInitial C i) (U X : C _⦋0⦌) :
    isTrivialOn C U (HomotopyCategory.objEquiv.symm X) ↔
      LocalEquivalences.IsLocal (awayClass.{u, w} i U) X :=
  (isTrivialOn_iff U X).trans ((awayLocality_tfae hC hi U X).out 2 1)

/-- Equivalence of `isTrivialOn C U` with the product-cone condition (HTT Lemma 7.3.2.4, `(2) ⇔ (3)`). -/
theorem isTrivialOn_iff_exists_originalProductCone {C : SSet.{u}} [C.Quasicategory]
    (U X : C _⦋0⦌) :
    isTrivialOn C U (HomotopyCategory.objEquiv.symm X) ↔
      ∃ g : C.Edge U X, IsLimitDiagram (originalProductCone g) := by
  rw [isTrivialOn_iff]
  constructor
  · intro h
    have hnon : Nonempty ((leftMappingSpace U X) _⦋0⦌) := (h U ⟨SSet.Edge.id U⟩).nonempty
    obtain ⟨v⟩ := hnon
    let i := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    let f := leftMappingSpaceHomEquiv (Δ[0] : SSet.{u}) U X (SSet.yonedaEquiv.symm v)
    let g : (Δ[1] : SSet.{u}) ⟶ C := i.inv ≫ f.val
    have hInlEq : stdSimplex.δ (1 : Fin 2) =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom := by
      have h1 : stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (by ext j; fin_cases j; rfl)
      exact h1.trans (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
    have hInrEq : stdSimplex.δ (0 : Fin 2) =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom := by
      have h0 : stdSimplex.δ (0 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (by ext j; fin_cases j; rfl)
      exact h0.trans (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
    have hs : stdSimplex.δ (1 : Fin 2) ≫ g = pt U := by
      calc stdSimplex.δ (1 : Fin 2) ≫ g
          = (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom) ≫
              i.inv ≫ f.val := by rw [hInlEq]
        _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
              (i.hom ≫ i.inv) ≫ f.val := by simp only [Category.assoc]
        _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ f.val := by
              rw [i.hom_inv_id, Category.id_comp]
        _ = pt U := f.property.1
    have ht : stdSimplex.δ (0 : Fin 2) ≫ g = pt X := by
      calc stdSimplex.δ (0 : Fin 2) ≫ g
          = (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom) ≫
              i.inv ≫ f.val := by rw [hInrEq]
        _ = LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
              (i.hom ≫ i.inv) ≫ f.val := by simp only [Category.assoc]
        _ = LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ f.val := by
              rw [i.hom_inv_id, Category.id_comp]
        _ = pt X := f.property.2
    let e : C.Edge U X := SSet.Edge.mk (SSet.yonedaEquiv g)
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
        congrArg SSet.yonedaEquiv hs)
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
        congrArg SSet.yonedaEquiv ht)
    exact ⟨e, (isLimitDiagram_originalProductCone_iff e).2 h⟩
  · rintro ⟨g, hg⟩
    exact (isLimitDiagram_originalProductCone_iff g).1 hg

private theorem isWeaklyContractible_iff_of_homotopyIso {A B : SSet.{u}}
    (f : A ⟶ B) (hf : IsIso (toKanHomotopyCategory.map f)) :
    IsWeaklyContractible A ↔ IsWeaklyContractible B := by
  have h1 : IsWeaklyContractible A ↔ IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A)) :=
    isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map A
  have h2 : IsWeaklyContractible B ↔ IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)) :=
    isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map B
  rw [h1, h2]
  have hcomp : toKanHomotopyCategory.map f ≫
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B) =
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A) := by
    rw [← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← hcomp]
  exact isIso_comp_left_iff _ _

private theorem isWeaklyContractible_rightMappingSpace_iff_of_iso_right
    {C : SSet.{u}} [C.Quasicategory] (V : C _⦋0⦌) {X Y : C _⦋0⦌}
    (e : HomotopyCategory.mk X ≅ HomotopyCategory.mk Y) :
    IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace V X) ↔
      IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace V Y) := by
  obtain ⟨f₀, hf₀⟩ := exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨g₀, hg₀⟩ := exists_edge_of_homotopyCategory_hom e.inv
  let f : C.Edge X Y := f₀
  let g : C.Edge Y X := g₀
  have hf : HomotopyCategory.homMk f = e.hom := hf₀
  have hg : HomotopyCategory.homMk g = e.inv := hg₀
  have hfg_eq : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk (SSet.Edge.id X) := by
    rw [hf, hg, e.hom_inv_id, ← SSet.HomotopyCategory.homMk_id]
  have hgf_eq : HomotopyCategory.homMk g ≫ HomotopyCategory.homMk f =
      HomotopyCategory.homMk (SSet.Edge.id Y) := by
    rw [hg, hf, e.inv_hom_id, ← SSet.HomotopyCategory.homMk_id]
  obtain ⟨tfg⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hfg_eq
  obtain ⟨tgf⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hgf_eq
  have hIso : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose V f)) :=
    ⟨⟨toKanHomotopyCategory.map (rightMappingSpacePostcompose V g),
      (rightMappingSpacePostcompose_comp_in_homotopyCategory V tfg).trans
        (rightMappingSpacePostcompose_id_in_homotopyCategory V X),
      (rightMappingSpacePostcompose_comp_in_homotopyCategory V tgf).trans
        (rightMappingSpacePostcompose_id_in_homotopyCategory V Y)⟩⟩
  exact isWeaklyContractible_iff_of_homotopyIso (rightMappingSpacePostcompose V f) hIso

/-- Being trivial on `U` is invariant under isomorphism in the homotopy category `hC`. -/
theorem isClosedUnderIsomorphisms_isTrivialOn {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌) :
    (isTrivialOn C U).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx V hV := by
    let X : C _⦋0⦌ := HomotopyCategory.objEquiv x
    let Y : C _⦋0⦌ := HomotopyCategory.objEquiv y
    have hxy : HomotopyCategory.mk X ≅ HomotopyCategory.mk Y :=
      eqToIso (HomotopyCategory.objEquiv.symm_apply_apply x) ≪≫ e ≪≫
        eqToIso (HomotopyCategory.objEquiv.symm_apply_apply y).symm
    exact (isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace V Y).2
      ((isWeaklyContractible_rightMappingSpace_iff_of_iso_right V hxy).1
        ((isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace V X).1 (hx V hV)))

/-- **HTT Definition 7.3.2.6 (closed complement subtopos `C/U`)**: the full subcategory of `C`
spanned by the objects that are trivial on `U`. -/
@[expose] def closedSubtopos (C : SSet.{u}) (U : C _⦋0⦌) : C.Subcomplex :=
  fullSubcategory C (isTrivialOn C U)

/-- Bridge to `HigherToposTheory.closedComplement` (HTT Proposition 7.3.2.7): both define the
exact same full subcomplex of `C`. -/
theorem closedSubtopos_eq_closedComplement (C : SSet.{u}) (U : C _⦋0⦌) :
    closedSubtopos C U = closedComplement U := by
  rfl

instance closedSubtopos_quasicategory {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌) :
    (closedSubtopos C U : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory (isTrivialOn C U)

/-- Membership of a vertex in `closedSubtopos C U`. -/
theorem mem_closedSubtopos_obj_zero_iff {C : SSet.{u}} (U X : C _⦋0⦌) :
    X ∈ (closedSubtopos C U).obj (op ⦋0⦌) ↔
      ∀ V : C _⦋0⦌, Nonempty (C.Edge V U) → IsWeaklyContractible (leftMappingSpace V X) := by
  exact (mem_fullSubcategory_obj_zero (isTrivialOn C U) X).trans (isTrivialOn_iff U X)

/-- The inclusion `closedSubtopos C U ↪ C` is fully faithful. -/
theorem closedSubtopos_inclusion_isFullyFaithful {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (closedSubtopos C U).ι :=
  isFullyFaithful_fullSubcategory_ι (isTrivialOn C U)

/-- The functor `X ⟶ Y` associated to a vertex of the internal hom `(ihom X).obj Y`. -/
@[expose] def functorOfVertex {X Y : SSet.{u}} (f : ((ihom X).obj Y) _⦋0⦌) : X ⟶ Y :=
  lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫
    ((ihom.adjunction X).homEquiv (Δ[0] : SSet.{u}) Y).symm (SSet.yonedaEquiv.symm f)

/-- A functor `π_* : X ⟶ Y` is a geometric morphism if it admits a left exact left adjoint
`π^* : Y ⟶ X` (HTT Definition 6.3.1.1). -/
@[expose] def IsGeometricMorphism {X Y : SSet.{u}} (π_lower : X ⟶ Y) : Prop :=
  ∃ π_upper : Y ⟶ X, IsQuasicategoryLeftAdjoint π_upper π_lower ∧ IsLeftExact π_upper

/-- The full subcategory `Fun_*(X, Y) ⊆ Fun(X, Y)` spanned by geometric morphisms `X ⟶ Y`. -/
@[expose] def geometricMorphisms (X Y : SSet.{u}) :
    ((ihom X).obj Y).Subcomplex :=
  fullSubcategory ((ihom X).obj Y)
    (fun f ↦ IsGeometricMorphism (functorOfVertex (HomotopyCategory.objEquiv f)))

/-- **HTT Definition 7.3.2.6 (closed immersion)**: a geometric morphism `π_* : Y ⟶ X` is called a
closed immersion when there is a `(-1)`-truncated vertex `U : X _⦋0⦌` (representing a class in
`Sub(1_X)`, see `isClosedImmersion_iff_exists_subterminalClass`) such that `π_*` induces a
categorical equivalence from `Y` to `closedSubtopos X U` (`X/U`). Note that strict factorization
`e ≫ (closedSubtopos X U).ι = π_lower` loses no generality relative to homotopic factorization,
because `closedSubtopos X U` is an isomorphism-closed full subcomplex
(`isClosedUnderIsomorphisms_isTrivialOn`). -/
@[expose] def IsClosedImmersion {Y X : SSet.{u}}
    (π_lower : Y ⟶ X) : Prop :=
  IsGeometricMorphism π_lower ∧
    ∃ (U : X _⦋0⦌), IsTruncatedObject (-1) U ∧
      ∃ (e : Y ⟶ (closedSubtopos X U : SSet.{u})),
        SimplicialMap.IsCategoricalEquivalence e ∧ e ≫ (closedSubtopos X U).ι = π_lower

/-- The canonical inclusion `closedSubtopos X U ↪ X` is a closed immersion whenever `U` is
`(-1)`-truncated and the inclusion is a geometric morphism. -/
theorem isClosedImmersion_closedSubtopos_ι {X : SSet.{u}}
    {U : X _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    (hGeom : IsGeometricMorphism (closedSubtopos X U).ι) :
    IsClosedImmersion (closedSubtopos X U).ι :=
  ⟨hGeom, U, hU, 𝟙 _, SimplicialMap.IsCategoricalEquivalence.id _, Category.id_comp _⟩

/-! ### Section 2: Limit/colimit stability of contractible mapping spaces and HTT Lemma 7.3.2.5 -/

private theorem nonempty_edge_trans {C : SSet.{u}} [C.Quasicategory]
    {a b c : C _⦋0⦌} (f : C.Edge a b) (g : C.Edge b c) :
    Nonempty (C.Edge a c) :=
  ⟨SSet.Truncated.Edge.comp f g⟩

/-- Any edge `g : U → V` includes `awayGenerators i U` into `awayGenerators i V`. -/
theorem awayGenerators_subset_of_edge {C : SSet.{u}} [C.Quasicategory]
    {i U V : C _⦋0⦌} (g : C.Edge U V) :
    awayGenerators i U ⊆ awayGenerators i V := by
  intro f hf
  rcases hf with ⟨W, ⟨e⟩, hs, ht⟩
  exact ⟨W, nonempty_edge_trans e g, hs, ht⟩

/-- Any edge `g : U → V` includes `awayClass i U` into `awayClass i V`. -/
theorem awayClass_subset_of_edge {C : SSet.{u}} [C.Quasicategory]
    {i U V : C _⦋0⦌} (g : C.Edge U V) :
    awayClass.{u, w} i U ⊆ awayClass.{u, w} i V := by
  intro f hf T hT hG
  exact hf T hT ((awayGenerators_subset_of_edge g).trans hG)

/-- **HTT Lemma 7.3.2.5 (first assertion, objectwise)**: if `g : U → V` is a morphism in `C`,
then every object trivial on `V` is trivial on `U`. -/
theorem isTrivialOn_of_edge {C : SSet.{u}} [C.Quasicategory]
    {U V : C _⦋0⦌} (g : C.Edge U V) {x : C.HomotopyCategory}
    (hx : isTrivialOn C V x) : isTrivialOn C U x :=
  fun W ⟨e⟩ ↦ hx W (nonempty_edge_trans e g)

/-- **HTT Lemma 7.3.2.5 (first assertion, full subcategories)**: if `g : U → V` is a morphism in `C`,
then `closedSubtopos C V ≤ closedSubtopos C U` (`C/V ⊆ C/U`). -/
theorem closedSubtopos_le_of_edge {C : SSet.{u}} [C.Quasicategory]
    {U V : C _⦋0⦌} (g : C.Edge U V) :
    closedSubtopos C V ≤ closedSubtopos C U :=
  fun _ _ hx i ↦ isTrivialOn_of_edge g (hx i)

/-- **HTT Lemma 7.3.2.5 / Definition 7.3.2.6 (equivalence-class invariance)**: `closedSubtopos C U`
depends only on the equivalence class of `U` in the homotopy category `hC` (in particular, on its
class in `Sub(1_C)` when `U` is `(-1)`-truncated). -/
theorem closedSubtopos_eq_of_iso {C : SSet.{u}} [C.Quasicategory]
    {U V : C _⦋0⦌} (e : HomotopyCategory.mk U ≅ HomotopyCategory.mk V) :
    closedSubtopos C U = closedSubtopos C V := by
  obtain ⟨f₀, _⟩ := exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨g₀, _⟩ := exists_edge_of_homotopyCategory_hom e.inv
  let f : C.Edge U V := f₀
  let g : C.Edge V U := g₀
  exact le_antisymm (closedSubtopos_le_of_edge g) (closedSubtopos_le_of_edge f)

/-- **HTT Lemma 7.3.2.5 (first assertion, locality)**: if `g : U → V` is a morphism in `C`,
then every `awayClass i V`-local object is `awayClass i U`-local. -/
theorem isLocal_awayClass_of_edge {C : SSet.{u}} [C.Quasicategory]
    {i U V X : C _⦋0⦌} (g : C.Edge U V)
    (hX : LocalEquivalences.IsLocal (awayClass.{u, w} i V) X) :
    LocalEquivalences.IsLocal (awayClass.{u, w} i U) X :=
  (LocalEquivalences.isLocal_iff_nativePrecomposition _ _).2 fun f hf ↦
    (LocalEquivalences.isLocal_iff_nativePrecomposition _ _).1 hX f
      (awayClass_subset_of_edge.{u, w} g hf)

private theorem isWeaklyContractible_of_trivialKanFibrations_terminal {A : SSet.{u}}
    (h : trivialKanFibrations (terminal.from A)) : IsWeaklyContractible A := by
  let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u})
  change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from A)
  rw [show stdSimplex.isTerminalObj₀.from A = terminal.from A ≫ e.hom from
    stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations h)
    (simplicialGeometricWeakEquivalences.of_isIso _)

private theorem trivialKanFibrations_iff_rlp_monomorphisms {A B : SSet.{u}} (p : A ⟶ B) :
    trivialKanFibrations p ↔ (monomorphisms SSet.{u}).rlp p := by
  rw [trivialKanFibrations_iff, SSet.rlp_monomorphisms]
  constructor
  · intro h _ _ i hi
    rcases hi with ⟨n⟩
    exact h n
  · intro h n
    exact h _ ⟨n⟩

private theorem trivialKanFibrations_terminal_of_kan_isWeaklyContractible {A : SSet.{u}}
    [A.KanComplex] (h : IsWeaklyContractible A) :
    trivialKanFibrations (terminal.from A) := by
  have h0 : trivialKanFibrations (stdSimplex.isTerminalObj₀.from A) :=
    (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex A).2 h
  let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u})
  let arr : Arrow.mk (terminal.from A) ≅ Arrow.mk (stdSimplex.isTerminalObj₀.from A) :=
    Arrow.isoMk (Iso.refl A) e (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (trivialKanFibrations.arrow_mk_iso_iff arr).2 h0

private theorem isWeaklyContractible_sectionSpace_of_pullback_trivialKan {E S K : SSet.{u}}
    (p : E ⟶ S) (d : K ⟶ S) (htriv : trivialKanFibrations (pullback.snd p d)) :
    IsWeaklyContractible (sectionSpace p d) := by
  apply isWeaklyContractible_of_trivialKanFibrations_terminal
  rw [trivialKanFibrations_iff_rlp_monomorphisms]
  intro A B i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let f' := sectionSpaceHomEquiv p d A f
  let fPb : K ⊗ A ⟶ pullback p d :=
    pullback.lift f'.val (fst K A) f'.property
  have hMono : Mono (K ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h
    have hk : k₁ = k₂ := congrArg Prod.fst h
    have ha : i.app n a₁ = i.app n a₂ := congrArg Prod.snd h
    exact Prod.ext hk ((mono_iff_injective (i.app n)).1 inferInstance ha)
  have hLift : HasLiftingProperty (K ◁ i) (pullback.snd p d) :=
    (trivialKanFibrations_iff_rlp_monomorphisms _).1 htriv (K ◁ i) hMono
  have hSqPb : CommSq fPb (K ◁ i) (pullback.snd p d) (fst K B) := ⟨by
    simp only [fPb, pullback.lift_snd, CartesianMonoidalCategory.whiskerLeft_fst]⟩
  let lPb : K ⊗ B ⟶ pullback p d := hSqPb.lift
  let lSec : B ⟶ sectionSpace p d :=
    (sectionSpaceHomEquiv p d B).symm ⟨lPb ≫ pullback.fst p d, by
      rw [Category.assoc, pullback.condition, hSqPb.fac_right_assoc]⟩
  refine CommSq.HasLift.mk' ⟨lSec, ?_, terminalIsTerminal.hom_ext _ _⟩
  apply (sectionSpaceHomEquiv p d A).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  change (K ◁ i) ≫ lPb ≫ pullback.fst p d = f'.val
  rw [← Category.assoc, hSqPb.fac_left, pullback.lift_fst]

private theorem trivialKanFibrations_sectionSpaceRestriction_of_leftAnodyne
    {E S A B : SSet.{u}} {j : A ⟶ B} (hj : IsLeftAnodyne j)
    (p : E ⟶ S) (hp : IsLeftFibration p) (q : B ⟶ S) :
    trivialKanFibrations (sectionSpaceRestriction j p q) := by
  let comparison := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j p
  obtain ⟨_, _, _, hpb⟩ := isPullback_sectionSpaceRestriction j p q comparison
  have htriv : trivialKanFibrations ((op (Arrow.mk j)) ⋔ Arrow.mk p).hom :=
    trivialKanFibrations_pullbackHom hj p hp
  have hEq : comparison.π = ((op (Arrow.mk j)) ⋔ Arrow.mk p).hom := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
      simp only [pullback.lift_fst]
      rfl
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
      simp only [pullback.lift_snd]
      rfl
  exact trivialKanFibrations.of_isPullback hpb (hEq.symm ▸ htriv)

private theorem simplicialGeometricWeakEquivalences_sectionSpaceRestriction_of_rightAnodyne
    {E S A B : SSet.{u}} {j : A ⟶ B} (hj : IsRightAnodyne j)
    (p : E ⟶ S) (hp : IsRightFibration p) (q : B ⟶ S) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p q) := by
  rw [geometric_sectionSpaceRestriction_iff_op p q j]
  have hjOp : IsLeftAnodyne (SSet.opFunctor.map j) := isLeftAnodyne_op_of_isRightAnodyne hj
  have hpOp : IsLeftFibration (SSet.opFunctor.map p) := isLeftFibration_op_of_isRightFibration hp
  exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_sectionSpaceRestriction_of_leftAnodyne hjOp _ hpOp _)

private def overcategoryPointFiberIsoRightMappingSpace {C : SSet.{u}} (a x : C _⦋0⦌) :
    pullback (simplicialOvercategoryProjection (pt x)) (pt a) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace a x := by
  let e := simplicialOvercategoryIsoShared (pt x)
  have hpb : IsPullback
      (pullback.fst (simplicialOvercategoryProjection (pt x)) (pt a) ≫ e.hom)
      (pullback.snd (simplicialOvercategoryProjection (pt x)) (pt a))
      (leftJoinExtensionsProjection (pt x)) (pt a) :=
    IsPullback.of_iso (IsPullback.of_hasPullback (simplicialOvercategoryProjection (pt x)) (pt a))
      (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [e, simplicialOvercategoryIsoShared_projection]) (by simp)
  exact hpb.isoPullback

private def targetSectionsIsoRightMapping {C : SSet.{u}} (a x : C _⦋0⦌) :
    sectionSpace (simplicialOvercategoryProjection (pt x)) (pt a) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace a x :=
  pointSectionSpaceIso _ _ ≪≫ overcategoryPointFiberIsoRightMappingSpace a x

/-- If `q : K▷ ⟶ C` is a colimit diagram and `Map_C(q(k), X)` is weakly contractible for every
vertex `k` of `K`, then `Map_C(apex q, X)` is weakly contractible. -/
theorem isWeaklyContractible_leftMappingSpace_of_colimitDiagram
    {K C : SSet.{u}} [C.Quasicategory] (q : simplicialRightCone K ⟶ C)
    (hq : IsColimitDiagram q) (X : C _⦋0⦌)
    (hK : ∀ k : K _⦋0⦌,
      IsWeaklyContractible (leftMappingSpace ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) X)) :
    IsWeaklyContractible
      (leftMappingSpace (q.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) X) := by
  let p := simplicialOvercategoryProjection (pt X)
  let d := simplicialRightConeDiagram.app K ≫ q
  have hpR : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection (pt X)
  have hp_rf : rightFibrations p := (isRightFibration_iff_rightFibrations p).1 hpR
  have hpdR : IsRightFibration (pullback.snd p d) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations.pullback_snd p d hp_rf)
  have htriv_pd : trivialKanFibrations (pullback.snd p d) := by
    apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers (pullback.snd p d) hpdR
    intro t
    let k : K _⦋0⦌ := SSet.yonedaEquiv t
    have ht : pt k = t := (SSet.yonedaEquiv_symm_zero k).symm.trans (Equiv.symm_apply_apply _ t)
    rw [← ht]
    have hpb_k : IsPullback
        (pullback.fst (pullback.snd p d) (pt k) ≫ pullback.fst p d)
        (pullback.snd (pullback.snd p d) (pt k)) p (pt (d.app (op ⦋0⦌) k)) := by
      have h1 := (IsPullback.of_hasPullback (pullback.snd p d) (pt k)).paste_horiz
        (IsPullback.of_hasPullback p d)
      rwa [SSet.const_comp] at h1
    let e_k : pullback (pullback.snd p d) (pt k) ≅
        LeanFormalizations.Quasicategories.rightMappingSpace (d.app (op ⦋0⦌) k) X :=
      hpb_k.isoPullback ≪≫ overcategoryPointFiberIsoRightMappingSpace (d.app (op ⦋0⦌) k) X
    have hwk : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace (d.app (op ⦋0⦌) k) X) :=
      (isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace (d.app (op ⦋0⦌) k) X).1 (hK k)
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (d.app (op ⦋0⦌) k) X).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (d.app (op ⦋0⦌) k) X
    have htriv_R : trivialKanFibrations (terminal.from
        (LeanFormalizations.Quasicategories.rightMappingSpace (d.app (op ⦋0⦌) k) X)) :=
      trivialKanFibrations_terminal_of_kan_isWeaklyContractible hwk
    have htriv_k : trivialKanFibrations (terminal.from (pullback (pullback.snd p d) (pt k))) := by
      let arr : Arrow.mk (terminal.from (pullback (pullback.snd p d) (pt k))) ≅
          Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace (d.app (op ⦋0⦌) k) X)) :=
        Arrow.isoMk e_k (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
      exact (trivialKanFibrations.arrow_mk_iso_iff arr).2 htriv_R
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((trivialKanFibrations_iff_rlp_monomorphisms _).1 htriv_k)
  have hSec_d : IsWeaklyContractible (sectionSpace p d) :=
    isWeaklyContractible_sectionSpace_of_pullback_trivialKan p d htriv_pd
  have hRes := (isColimitDiagram_iff_representableSectionRestriction q).1 hq X
  have hSec_q : IsWeaklyContractible (sectionSpace p q) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hRes)).2 hSec_d
  let q' : simplicialJoin K Δ[0] ⟶ C := q
  let z := q'.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hApexEq : simplicialJoinInr K Δ[0] ≫ q' = pt z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact congrArg (fun u ↦ q'.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) u))
      (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
  have hApexGeo : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialJoinInr K Δ[0]) p q') :=
    simplicialGeometricWeakEquivalences_sectionSpaceRestriction_of_rightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyneExtensions_simplicialJoinInr_point K))
      p hpR q'
  have hSec_z : IsWeaklyContractible (sectionSpace p (pt z)) := by
    have h1 : IsWeaklyContractible (sectionSpace p (simplicialJoinInr K Δ[0] ≫ q')) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hApexGeo).1 hSec_q
    exact hApexEq ▸ h1
  exact (isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace z X).2
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences.of_isIso (targetSectionsIsoRightMapping z X).hom)).1 hSec_z)

private theorem isWeaklyContractible_leftMappingSpace_of_limitDiagram
    {K C : SSet.{u}} [C.Quasicategory] (q : simplicialLeftCone K ⟶ C)
    (hq : IsLimitDiagram q) (V : C _⦋0⦌)
    (hK : ∀ k : K _⦋0⦌,
      IsWeaklyContractible (leftMappingSpace V ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsWeaklyContractible
      (leftMappingSpace V (q.app (op ⦋0⦌) ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))) := by
  let p := simplicialUndercategoryProjection (pt V)
  let d := simplicialLeftConeDiagram.app K ≫ q
  have hpL : IsLeftFibration p := isLeftFibration_simplicialUndercategoryProjection (pt V)
  have hp_lf : leftFibrations p := (isLeftFibration_iff_leftFibrations p).1 hpL
  have hpdL : IsLeftFibration (pullback.snd p d) :=
    (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.pullback_snd p d hp_lf)
  have htriv_pd : trivialKanFibrations (pullback.snd p d) := by
    apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers (pullback.snd p d) hpdL
    intro t
    let k : K _⦋0⦌ := SSet.yonedaEquiv t
    have ht : pt k = t := (SSet.yonedaEquiv_symm_zero k).symm.trans (Equiv.symm_apply_apply _ t)
    rw [← ht]
    have hpb_k : IsPullback
        (pullback.fst (pullback.snd p d) (pt k) ≫ pullback.fst p d)
        (pullback.snd (pullback.snd p d) (pt k)) p (pt (d.app (op ⦋0⦌) k)) := by
      have h1 := (IsPullback.of_hasPullback (pullback.snd p d) (pt k)).paste_horiz
        (IsPullback.of_hasPullback p d)
      rwa [SSet.const_comp] at h1
    let e_k : pullback (pullback.snd p d) (pt k) ≅ leftMappingSpace V (d.app (op ⦋0⦌) k) :=
      hpb_k.isoPullback ≪≫ simplicialUndercategoryPointFiberIsoLeftMappingSpace V (d.app (op ⦋0⦌) k)
    let : (leftMappingSpace V (d.app (op ⦋0⦌) k)).KanComplex :=
      leftMappingSpace_kanComplex V (d.app (op ⦋0⦌) k)
    have htriv_L : trivialKanFibrations (terminal.from (leftMappingSpace V (d.app (op ⦋0⦌) k))) :=
      trivialKanFibrations_terminal_of_kan_isWeaklyContractible (hK k)
    have htriv_k : trivialKanFibrations (terminal.from (pullback (pullback.snd p d) (pt k))) := by
      let arr : Arrow.mk (terminal.from (pullback (pullback.snd p d) (pt k))) ≅
          Arrow.mk (terminal.from (leftMappingSpace V (d.app (op ⦋0⦌) k))) :=
        Arrow.isoMk e_k (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
      exact (trivialKanFibrations.arrow_mk_iso_iff arr).2 htriv_L
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((trivialKanFibrations_iff_rlp_monomorphisms _).1 htriv_k)
  have hSec_d : IsWeaklyContractible (sectionSpace p d) :=
    isWeaklyContractible_sectionSpace_of_pullback_trivialKan p d htriv_pd
  have hRes := (isLimitDiagram_iff_representableSectionRestriction q).1 hq V
  have hSec_q : IsWeaklyContractible (sectionSpace p q) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hRes)).2 hSec_d
  let q' : simplicialJoin Δ[0] K ⟶ C := q
  let z := q'.app (op ⦋0⦌) ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hApexEq : simplicialJoinInl Δ[0] K ≫ q' = pt z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact congrArg (fun u ↦ q'.app (op ⦋0⦌) ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌) u))
      (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
  have hApexTriv : trivialKanFibrations
      (sectionSpaceRestriction (simplicialJoinInl Δ[0] K) p q') :=
    trivialKanFibrations_sectionSpaceRestriction_of_leftAnodyne
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_simplicialJoinInl_point K))
      p hpL q'
  have hSec_z : IsWeaklyContractible (sectionSpace p (pt z)) := by
    have h1 : IsWeaklyContractible (sectionSpace p (simplicialJoinInl Δ[0] K ≫ q')) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hApexTriv)).1 hSec_q
    exact hApexEq ▸ h1
  let e_z : sectionSpace p (pt z) ≅ leftMappingSpace V z :=
    pointSectionSpaceIso _ _ ≪≫ simplicialUndercategoryPointFiberIsoLeftMappingSpace V z
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso e_z.hom)).1 hSec_z

/-- `closedSubtopos C U` is closed under all limits in `C`: if `q : K⊲ ⟶ C` is a limit diagram
whose base vertices lie in `closedSubtopos C U`, then its cone apex lies in `closedSubtopos C U`. -/
theorem closedSubtopos_closedUnderLimits {K C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q)
    (hK : ∀ k : K _⦋0⦌,
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) ∈ (closedSubtopos C U).obj (op ⦋0⦌)) :
    (q.app (op ⦋0⦌) ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))) ∈ (closedSubtopos C U).obj (op ⦋0⦌) := by
  rw [mem_closedSubtopos_obj_zero_iff]
  intro V hV
  exact isWeaklyContractible_leftMappingSpace_of_limitDiagram q hq V fun k ↦
    (mem_closedSubtopos_obj_zero_iff U _).1 (hK k) V hV

/-- The full subcategory inclusion `closedSubtopos C U ↪ C` reflects all limit diagrams. -/
theorem isLimitDiagram_of_comp_closedSubtopos_ι {K C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (q : simplicialLeftCone K ⟶ (closedSubtopos C U : SSet.{u}))
    (hq : IsLimitDiagram (q ≫ (closedSubtopos C U).ι)) :
    IsLimitDiagram q := by
  have hq_rep := (isLimitDiagram_iff_representableSectionRestriction (q ≫ (closedSubtopos C U).ι)).1 hq
  apply (isLimitDiagram_iff_representableSectionRestriction q).2
  intro y
  let F := closedSubtopos C U
  let pF := simplicialUndercategoryProjection (pt y)
  let pC := simplicialUndercategoryProjection (pt (F.ι.app (op ⦋0⦌) y))
  have hIso : ∀ {B : SSet.{u}} (b : B ⟶ (F : SSet.{u})),
      Nonempty (Arrow.mk (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q) ≅
        Arrow.mk (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pC (q ≫ F.ι))) := by
    intro _ _
    let uMap : simplicialUndercategory (pt y) ⟶ simplicialUndercategory (pt (F.ι.app (op ⦋0⦌) y)) :=
      simplicialUndercategoryChange (pt y) (𝟙 (Δ[0] : SSet.{u})) F.ι
        (by rw [Category.id_comp, SSet.const_comp])
    have huMap_proj : uMap ≫ pC = pF ≫ F.ι :=
      simplicialUndercategoryChange_projection (pt y) (𝟙 (Δ[0] : SSet.{u})) F.ι
        (by rw [Category.id_comp, SSet.const_comp])
    have huMap_hom {Y' : SSet.{u}} (z : Y' ⟶ simplicialUndercategory (pt y)) :
        (simplicialUndercategoryHomEquiv (pt (F.ι.app (op ⦋0⦌) y)) Y' (z ≫ uMap)).val =
          (simplicialUndercategoryHomEquiv (pt y) Y' z).val ≫ F.ι := by
      dsimp only [uMap]
      rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    let mapSec {B : SSet.{u}} (b : B ⟶ (F : SSet.{u})) :
        sectionSpace pF b ⟶ sectionSpace pC (b ≫ F.ι) :=
      (sectionSpaceHomEquiv pC (b ≫ F.ι) (sectionSpace pF b)).symm
        ⟨(sectionSpaceHomEquiv pF b (sectionSpace pF b) (𝟙 _)).val ≫ uMap,
         by
           rw [Category.assoc, huMap_proj]
           have h := (sectionSpaceHomEquiv pF b (sectionSpace pF b) (𝟙 _)).property
           simpa only [Category.assoc] using congrArg (· ≫ F.ι) h⟩
    have hIsoMap : ∀ {B : SSet.{u}} (b : B ⟶ (F : SSet.{u})), IsIso (mapSec b) := by
      intro B b
      apply isIso_of_yoneda_map_bijective
      intro T
      let eF := sectionSpaceHomEquiv pF b T
      let eC := sectionSpaceHomEquiv pC (b ≫ F.ι) T
      have hApp : ∀ (a : T ⟶ sectionSpace pF b),
          (eC (a ≫ mapSec b)).val = (eF a).val ≫ uMap := by
        intro a
        dsimp only [eC, eF, mapSec]
        rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc,
          ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]
      constructor
      · intro a₁ a₂ ha
        apply eF.injective; apply Subtype.ext
        apply (simplicialUndercategoryHomEquiv (pt y) (B ⊗ T)).injective; apply Subtype.ext
        apply (cancel_mono F.ι).1
        have h1 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (pt (F.ι.app (op ⦋0⦌) y)) (B ⊗ T)
          (eC k).val).val) ha
        rw [hApp a₁, hApp a₂, huMap_hom, huMap_hom] at h1
        exact h1
      · intro a
        let w := simplicialUndercategoryHomEquiv (pt (F.ι.app (op ⦋0⦌) y)) (B ⊗ T) (eC a).val
        have hRange : Subcomplex.range w.val ≤ F := by
          apply simplicialJoin_range_le_fullSubcategory (isTrivialOn C U) w.val
          · change Subcomplex.range (simplicialJoinInl Δ[0] (B ⊗ T) ≫ w.val) ≤ F
            have hw : simplicialJoinInl Δ[0] (B ⊗ T) ≫ w.val = pt y ≫ F.ι :=
              w.property.trans (SSet.const_comp y F.ι).symm
            rw [hw]
            exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
          · change Subcomplex.range (simplicialJoinInr Δ[0] (B ⊗ T) ≫ w.val) ≤ F
            have hProj := (simplicialUndercategoryProjection_homEquiv (pt (F.ι.app (op ⦋0⦌) y)) (eC a).val).symm
            change simplicialJoinInr Δ[0] (B ⊗ T) ≫ w.val = (eC a).val ≫ pC at hProj
            rw [hProj, (eC a).property, ← Category.assoc]
            exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
        let wF : simplicialJoin (Δ[0] : SSet.{u}) (B ⊗ T) ⟶ (F : SSet.{u}) := Subcomplex.lift w.val hRange
        have hwF : wF ≫ F.ι = w.val := Subcomplex.lift_ι _ _
        let uF : B ⊗ T ⟶ simplicialUndercategory (pt y) :=
          (simplicialUndercategoryHomEquiv (pt y) (B ⊗ T)).symm
            ⟨wF, (cancel_mono F.ι).1 (by
              rw [Category.assoc, hwF, w.property, SSet.const_comp])⟩
        have huF : uF ≫ pF = fst B T ≫ b := by
          apply (cancel_mono F.ι).1
          have h1 : uF ≫ pF = simplicialJoinInr Δ[0] (B ⊗ T) ≫ wF := by
            have h := simplicialUndercategoryProjection_homEquiv (pt y) uF
            have hu : (simplicialUndercategoryHomEquiv (pt y) (B ⊗ T) uF).val = wF := by
              dsimp only [uF]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
            exact h.trans (congrArg (simplicialJoinInr Δ[0] (B ⊗ T) ≫ ·) hu)
          have h2 : (eC a).val ≫ pC = simplicialJoinInr Δ[0] (B ⊗ T) ≫ w.val :=
            simplicialUndercategoryProjection_homEquiv (pt (F.ι.app (op ⦋0⦌) y)) (eC a).val
          rw [h1, Category.assoc, hwF, ← h2, (eC a).property, Category.assoc]
        refine ⟨eF.symm ⟨uF, huF⟩, eC.injective (Subtype.ext ?_)⟩
        rw [hApp, Equiv.apply_symm_apply]
        apply (simplicialUndercategoryHomEquiv (pt (F.ι.app (op ⦋0⦌) y)) (B ⊗ T)).injective
        apply Subtype.ext
        rw [huMap_hom, Equiv.apply_symm_apply]
        exact hwF
    let _ := hIsoMap q
    let _ := hIsoMap (simplicialLeftConeDiagram.app K ≫ q)
    refine ⟨Arrow.isoMk (asIso (mapSec q))
      (asIso (mapSec (simplicialLeftConeDiagram.app K ≫ q)) ≪≫
        eqToIso (congrArg (sectionSpace pC) (Category.assoc _ _ _))) ?_⟩
    apply (sectionSpaceHomEquiv pC (simplicialLeftConeDiagram.app K ≫ q ≫ F.ι)
      (sectionSpace pF q)).injective
    apply Subtype.ext
    have hAssoc : (simplicialLeftConeDiagram.app K ≫ q) ≫ F.ι =
        simplicialLeftConeDiagram.app K ≫ q ≫ F.ι := Category.assoc _ _ _
    dsimp only [asIso_hom, Iso.trans_hom, eqToIso.hom, Arrow.mk_hom]
    have hL : (sectionSpaceHomEquiv pC (simplicialLeftConeDiagram.app K ≫ q ≫ F.ι) (sectionSpace pF q)
        (mapSec q ≫ sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pC (q ≫ F.ι))).val =
        (simplicialLeftConeDiagram.app K ▷ sectionSpace pF q) ≫
          (sectionSpaceHomEquiv pF q (sectionSpace pF q) (𝟙 _)).val ≫ uMap := by
      rw [sectionSpaceHomEquiv_comp_restriction]
      dsimp only [mapSec]
      rw [Equiv.apply_symm_apply]
    have hR : (sectionSpaceHomEquiv pC (simplicialLeftConeDiagram.app K ≫ q ≫ F.ι) (sectionSpace pF q)
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q ≫
          mapSec (simplicialLeftConeDiagram.app K ≫ q) ≫ eqToHom (congrArg (sectionSpace pC) hAssoc))).val =
        (sectionSpaceHomEquiv pF (simplicialLeftConeDiagram.app K ≫ q) (sectionSpace pF q)
          (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q)).val ≫ uMap := by
      have hcast : ∀ {b₁ b₂ : K ⟶ C} (hb : b₁ = b₂) (s : sectionSpace pF q ⟶ sectionSpace pC b₁),
          (sectionSpaceHomEquiv pC b₂ (sectionSpace pF q) (s ≫ eqToHom (congrArg (sectionSpace pC) hb))).val =
            (sectionSpaceHomEquiv pC b₁ (sectionSpace pF q) s).val := by
        rintro b₁ _ rfl s; simp only [eqToHom_refl, Category.comp_id]
      have hR1 : sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q ≫
          mapSec (simplicialLeftConeDiagram.app K ≫ q) ≫ eqToHom (congrArg (sectionSpace pC) hAssoc) =
          (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q ≫
            mapSec (simplicialLeftConeDiagram.app K ≫ q)) ≫ eqToHom (congrArg (sectionSpace pC) hAssoc) :=
        (Category.assoc _ _ _).symm
      rw [hR1, hcast hAssoc]
      dsimp only [mapSec]
      rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc,
        ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]
    rw [hL, hR]
    have hr : (sectionSpaceHomEquiv pF (simplicialLeftConeDiagram.app K ≫ q) (sectionSpace pF q)
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q)).val =
        (simplicialLeftConeDiagram.app K ▷ sectionSpace pF q) ≫
          (sectionSpaceHomEquiv pF q (sectionSpace pF q) (𝟙 _)).val := by
      rw [← Category.id_comp (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q),
        sectionSpaceHomEquiv_comp_restriction]
    rw [hr, Category.assoc]
  obtain ⟨e⟩ := hIso q
  have hq' := hq_rep (F.ι.app (op ⦋0⦌) y)
  have hpF_lf := (isLeftFibration_iff_leftFibrations pF).1 (isLeftFibration_simplicialUndercategoryProjection (pt y))
  have hpC_lf := (isLeftFibration_iff_leftFibrations pC).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let : (sectionSpace pF q).KanComplex := kanComplex_sectionSpace_left hpF_lf q
  let : (sectionSpace pF (simplicialLeftConeDiagram.app K ≫ q)).KanComplex :=
    kanComplex_sectionSpace_left hpF_lf _
  let : (sectionSpace pC (q ≫ F.ι)).KanComplex := kanComplex_sectionSpace_left hpC_lf _
  let : (sectionSpace pC (simplicialLeftConeDiagram.app K ≫ q ≫ F.ι)).KanComplex :=
    kanComplex_sectionSpace_left hpC_lf _
  have hgeo : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pF q) := by
    have h1 := simplicialGeometricWeakEquivalences_of_homotopyInverse hq'
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).2 h1
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hgeo)

private theorem isFinal_iff_forall_isWeaklyContractible_rightMappingSpace
    {D : SSet.{u}} [D.Quasicategory] (x : D _⦋0⦌) :
    IsFinal D x ↔ ∀ z : D _⦋0⦌,
      IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace z x) := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  refine forall_congr' fun z ↦ ?_
  let e : Arrow.mk (terminal.from (rightMappingSpace z x)) ≅
      Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace z x)) :=
    Arrow.isoMk (rightMappingSpaceIso z x) (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  rw [trivialKanFibrations.arrow_mk_iso_iff e]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  exact ⟨isWeaklyContractible_of_trivialKanFibrations_terminal,
    trivialKanFibrations_terminal_of_kan_isWeaklyContractible⟩

private theorem isFinal_iff_of_homotopyIso {D : SSet.{u}} [D.Quasicategory]
    {x y : D _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsFinal D x ↔ IsFinal D y := by
  rw [isFinal_iff_forall_isWeaklyContractible_rightMappingSpace,
    isFinal_iff_forall_isWeaklyContractible_rightMappingSpace]
  exact forall_congr' fun z ↦ isWeaklyContractible_rightMappingSpace_iff_of_iso_right z e

private def edge_of_rightMappingSpace_vertex {D : SSet.{u}} {a b : D _⦋0⦌}
    (v : (LeanFormalizations.Quasicategories.rightMappingSpace a b) _⦋0⦌) :
    D.Edge a b := by
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) a b
    (SSet.yonedaEquiv.symm v)
  let i := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let g : (Δ[1] : SSet.{u}) ⟶ D := i.inv ≫ f.val
  have hInlEq : stdSimplex.δ (1 : Fin 2) =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom :=
    (congrArg stdSimplex.map (by ext j; fin_cases j; rfl)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
  have hInrEq : stdSimplex.δ (0 : Fin 2) =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom :=
    (congrArg stdSimplex.map (by ext j; fin_cases j; rfl)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
  have hs : stdSimplex.δ (1 : Fin 2) ≫ g = pt a := by
    calc stdSimplex.δ (1 : Fin 2) ≫ g
        = (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom) ≫
            i.inv ≫ f.val := by rw [hInlEq]
      _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
            (i.hom ≫ i.inv) ≫ f.val := by simp only [Category.assoc]
      _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ f.val := by
            rw [i.hom_inv_id, Category.id_comp]
      _ = pt a := f.property.1
  have ht : stdSimplex.δ (0 : Fin 2) ≫ g = pt b := by
    calc stdSimplex.δ (0 : Fin 2) ≫ g
        = (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ i.hom) ≫
            i.inv ≫ f.val := by rw [hInrEq]
      _ = LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
            (i.hom ≫ i.inv) ≫ f.val := by simp only [Category.assoc]
      _ = LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ f.val := by
            rw [i.hom_inv_id, Category.id_comp]
      _ = pt b := f.property.2
  exact SSet.Edge.mk (SSet.yonedaEquiv g)
    (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs)
    (by simpa only [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv ht)

private def rightMappingSpace_vertex_of_edge {D : SSet.{u}} {a b : D _⦋0⦌}
    (e : D.Edge a b) :
    (LeanFormalizations.Quasicategories.rightMappingSpace a b) _⦋0⦌ :=
  SSet.yonedaEquiv
    ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) a b).symm
      ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ edgeMap e,
       by
         have hL : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
             (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom =
             stdSimplex.δ (1 : Fin 2) :=
           (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
             (congrArg stdSimplex.map (by ext j; fin_cases j; rfl))
         rw [← Category.assoc, hL]
         exact edgeMap_src e,
       by
         have hR : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
             (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom =
             stdSimplex.δ (0 : Fin 2) :=
           (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
             (congrArg stdSimplex.map (by ext j; fin_cases j; rfl))
         rw [← Category.assoc, hR]
         exact edgeMap_tgt e⟩)

private def boundaryOneDesc {Z : SSet.{u}} (v₀ v₁ : (Δ[0] : SSet.{u}) ⟶ Z) :
    { f : (∂Δ[1] : SSet.{u}) ⟶ Z //
        boundary.ι (1 : Fin 2) ≫ f = v₀ ∧ boundary.ι (0 : Fin 2) ≫ f = v₁ } := by
  let h : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (stdSimplex.face {1}ᶜ) (stdSimplex.face {0}ᶜ) (boundary 1) := by
    constructor
    · rw [boundary_eq_iSup]
      apply le_antisymm
      · exact sup_le (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 1)
          (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 0)
      · exact iSup_le (Fin.forall_fin_two.2 ⟨le_sup_right, le_sup_left⟩)
    · rw [stdSimplex.face_inter_face]
      have h : ({(1 : Fin 2)}ᶜ ⊓ {(0 : Fin 2)}ᶜ : Finset (Fin 2)) = ∅ := by decide
      rw [h, stdSimplex.face_empty]
  let f₀ := (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫ v₀
  let f₁ := (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫ v₁
  let f := h.isPushout.desc f₀ f₁ (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨f, ?_, ?_⟩
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv, ← Category.assoc,
      boundary.faceSingletonComplIso_inv_ι]
    exact h.isPushout.inl_desc _ _ _
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv, ← Category.assoc,
      boundary.faceSingletonComplIso_inv_ι]
    exact h.isPushout.inr_desc _ _ _

private theorem homMk_eq_of_isWeaklyContractible_rightMappingSpace
    {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    (hwk : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace a b))
    (e₁ e₂ : D.Edge a b) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ := by
  let R := LeanFormalizations.Quasicategories.rightMappingSpace a b
  have htriv : trivialKanFibrations (terminal.from R) := by
    let : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
    exact trivialKanFibrations_terminal_of_kan_isWeaklyContractible hwk
  have hrlp : (monomorphisms SSet.{u}).rlp (terminal.from R) :=
    (trivialKanFibrations_iff_rlp_monomorphisms _).1 htriv
  let v₁ : R _⦋0⦌ := rightMappingSpace_vertex_of_edge e₁
  let v₂ : R _⦋0⦌ := rightMappingSpace_vertex_of_edge e₂
  obtain ⟨bdMap, hbd₁, hbd₀⟩ := boundaryOneDesc (pt v₁) (pt v₂)
  have hMono : Mono (boundary (1 : ℕ) : (Δ[1] : SSet.{u}).Subcomplex).ι := inferInstance
  have hLift : HasLiftingProperty (boundary (1 : ℕ) : (Δ[1] : SSet.{u}).Subcomplex).ι
      (terminal.from R) :=
    hrlp _ hMono
  have hSq : CommSq bdMap (boundary (1 : ℕ) : (Δ[1] : SSet.{u}).Subcomplex).ι
      (terminal.from R) (terminal.from Δ[1]) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let σ : (Δ[1] : SSet.{u}) ⟶ R := hSq.lift
  have hσ₀ : stdSimplex.δ (0 : Fin 2) ≫ σ = pt v₂ := by
    rw [← boundary.ι_ι, Category.assoc, hSq.fac_left, hbd₀]
  have hσ₁ : stdSimplex.δ (1 : Fin 2) ≫ σ = pt v₁ := by
    rw [← boundary.ι_ι, Category.assoc, hSq.fac_left, hbd₁]
  let i10 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
  let i00 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u}) a b σ
  let τ : (Δ[2] : SSet.{u}) ⟶ D := i10.inv ≫ f.val
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.const a := by
    have h : stdSimplex.δ (2 : Fin 3) =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ i10.hom :=
      (congrArg stdSimplex.map (by ext j; fin_cases j <;> rfl)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 1 0).symm
    calc stdSimplex.δ (2 : Fin 3) ≫ τ
        = (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
            i10.hom) ≫ i10.inv ≫ f.val := by rw [h]
      _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫
            (i10.hom ≫ i10.inv) ≫ f.val := by simp only [Category.assoc]
      _ = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ f.val := by
            rw [i10.hom_inv_id, Category.id_comp]
      _ = SSet.const a := f.property.1
  have hδ (i : Fin 2) : stdSimplex.δ i.castSucc ≫ τ =
      i00.inv ≫ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) a b
        (stdSimplex.δ i ≫ σ)).val := by
    have hi : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
        SimplexCategory.δ i.castSucc := by
      fin_cases i <;> decide
    have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id, hi] at hnat
    let m : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶
        LeanFormalizations.Quasicategories.simplicialJoin Δ[1] Δ[0] :=
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have hJoin : m ≫ i10.hom = i00.hom ≫ stdSimplex.δ i.castSucc := hnat
    have hσi : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) a b
        (stdSimplex.δ i ≫ σ)).val = m ≫ f.val :=
      LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality a b (stdSimplex.δ i) σ
    apply (cancel_epi i00.hom).1
    dsimp only [τ]
    rw [← Category.assoc, ← hJoin, Category.assoc, Iso.hom_inv_id_assoc, ← hσi,
      Iso.hom_inv_id_assoc]
  have hpt_eq (e : D.Edge a b) :
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) a b
        (pt (rightMappingSpace_vertex_of_edge e))).val = i00.hom ≫ edgeMap e := by
    have hpt : pt (rightMappingSpace_vertex_of_edge e) =
        SSet.yonedaEquiv.symm (rightMappingSpace_vertex_of_edge e) :=
      (SSet.yonedaEquiv_symm_zero _).symm
    rw [hpt]
    dsimp only [rightMappingSpace_vertex_of_edge]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = edgeMap e₂ := by
    have h0 := hδ (0 : Fin 2)
    rw [hσ₀, hpt_eq e₂, Iso.inv_hom_id_assoc] at h0
    exact h0
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = edgeMap e₁ := by
    have h1 := hδ (1 : Fin 2)
    rw [hσ₁, hpt_eq e₁, Iso.inv_hom_id_assoc] at h1
    exact h1
  have hComp : SSet.Edge.CompStruct (SSet.Edge.id a) e₂ e₁ :=
    { simplex := SSet.yonedaEquiv τ
      d₂ := by
        change D.δ (2 : Fin 3) (SSet.yonedaEquiv τ) = (SSet.Edge.id a).edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hδ₂]
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext j; fin_cases j <;> rfl
        change D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a = D.map (SimplexCategory.σ (0 : Fin 1)).op a
        rw [hσ]
      d₀ := by
        change D.δ (0 : Fin 3) (SSet.yonedaEquiv τ) = e₂.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hδ₀, Equiv.apply_symm_apply]
      d₁ := by
        change D.δ (1 : Fin 3) (SSet.yonedaEquiv τ) = e₁.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, hδ₁, Equiv.apply_symm_apply] }
  have h := SSet.HomotopyCategory.homMk_comp_homMk hComp
  simpa only [SSet.HomotopyCategory.homMk_id, Category.id_comp] using h.symm

private theorem nonempty_iso_of_isFinal {D : SSet.{u}} [D.Quasicategory] {x y : D _⦋0⦌}
    (hx : IsFinal D x) (hy : IsFinal D y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  have hxy : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌) :=
    ((isFinal_iff_forall_isWeaklyContractible_rightMappingSpace y).1 hy x).nonempty
  have hyx : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace y x) _⦋0⦌) :=
    ((isFinal_iff_forall_isWeaklyContractible_rightMappingSpace x).1 hx y).nonempty
  let f : D.Edge x y := edge_of_rightMappingSpace_vertex hxy.some
  let g : D.Edge y x := edge_of_rightMappingSpace_vertex hyx.some
  refine ⟨⟨HomotopyCategory.homMk f, HomotopyCategory.homMk g, ?_, ?_⟩⟩
  · have hfg := SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.compStruct f.toTruncated g.toTruncated))
    exact hfg.trans ((homMk_eq_of_isWeaklyContractible_rightMappingSpace
      ((isFinal_iff_forall_isWeaklyContractible_rightMappingSpace x).1 hx x)
      (SSet.Edge.ofTruncated _) (SSet.Edge.id x)).trans
      (SSet.HomotopyCategory.homMk_id x))
  · have hgf := SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.compStruct g.toTruncated f.toTruncated))
    exact hgf.trans ((homMk_eq_of_isWeaklyContractible_rightMappingSpace
      ((isFinal_iff_forall_isWeaklyContractible_rightMappingSpace y).1 hy y)
      (SSet.Edge.ofTruncated _) (SSet.Edge.id y)).trans
      (SSet.HomotopyCategory.homMk_id y))

/-! ### Section 2b: The poset `Sub(1_C)` of `(-1)`-truncated objects and support invariance -/

private theorem isWeaklyContractible_of_isHomotopyTruncated_neg_one_of_nonempty
    {K : SSet.{u}} [K.KanComplex] (hK : IsHomotopyTruncated (-1) K)
    (hne : Nonempty (K _⦋0⦌)) : IsWeaklyContractible K := by
  have h2 : IsHomotopyTruncated (-2) K := by
    rw [isHomotopyTruncated_iff_exists_simplex_extension] at hK ⊢
    intro m _ f
    cases m with
    | zero =>
      obtain ⟨v⟩ := hne
      refine ⟨SSet.const v, ?_⟩
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨sv, hs⟩
      exfalso
      obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range sv).1 hs
      exact hi ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero i).symm⟩
    | succ m =>
      exact hK (m + 1) (by omega) f
  simpa only [IsHomotopyTruncated, le_refl, ↓reduceIte] using h2

private theorem homMk_eq_of_isTruncatedObject_neg_one {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (hb : IsTruncatedObject (-1) b) (e₁ e₂ : C.Edge a b) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ := by
  have htr : IsHomotopyTruncated (-1) (LeanFormalizations.Quasicategories.rightMappingSpace a b) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso a b).hom) (-1)).1 (hb a)
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have hwk : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace a b) :=
    isWeaklyContractible_of_isHomotopyTruncated_neg_one_of_nonempty htr
      ⟨rightMappingSpace_vertex_of_edge e₁⟩
  exact homMk_eq_of_isWeaklyContractible_rightMappingSpace hwk e₁ e₂

/-- Two `(-1)`-truncated objects admitting morphisms in both directions are isomorphic in the
homotopy category. -/
theorem nonempty_iso_of_isTruncatedObject_neg_one {C : SSet.{u}} [C.Quasicategory]
    {U V : C _⦋0⦌} (hU : IsTruncatedObject (-1) U) (hV : IsTruncatedObject (-1) V)
    (hUV : Nonempty (C.Edge U V)) (hVU : Nonempty (C.Edge V U)) :
    Nonempty (HomotopyCategory.mk U ≅ HomotopyCategory.mk V) := by
  obtain ⟨f⟩ := hUV
  obtain ⟨g⟩ := hVU
  refine ⟨⟨HomotopyCategory.homMk f, HomotopyCategory.homMk g, ?_, ?_⟩⟩
  · have hfg := SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.compStruct f.toTruncated g.toTruncated))
    exact hfg.trans ((homMk_eq_of_isTruncatedObject_neg_one hU (SSet.Edge.ofTruncated _)
      (SSet.Edge.id U)).trans (SSet.HomotopyCategory.homMk_id U))
  · have hgf := SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.compStruct g.toTruncated f.toTruncated))
    exact hgf.trans ((homMk_eq_of_isTruncatedObject_neg_one hV (SSet.Edge.ofTruncated _)
      (SSet.Edge.id V)).trans (SSet.HomotopyCategory.homMk_id V))

/-- The subtype of `(-1)`-truncated objects of `C`. -/
abbrev SubterminalObject (C : SSet.{u}) : Type u :=
  { U : C _⦋0⦌ // IsTruncatedObject (-1) U }

/-- Equivalence in `C.HomotopyCategory` on `(-1)`-truncated objects of `C`. -/
@[expose] def subterminalSetoid (C : SSet.{u}) : Setoid (SubterminalObject C) where
  r u v := Nonempty (HomotopyCategory.mk u.val ≅ HomotopyCategory.mk v.val)
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩ }

/-- **HTT §7.3.2 (`Sub(1_C)`)**: the poset of homotopy-equivalence classes of
`(-1)`-truncated vertices of `C` (introduced between Lemma 7.3.2.5 and Definition 7.3.2.6). -/
@[expose] def SubterminalClass (C : SSet.{u}) : Type u :=
  Quotient (subterminalSetoid C)

/-- The equivalence class in `SubterminalClass C` (`Sub(1_C)`) of a `(-1)`-truncated object. -/
@[expose] def subterminalClassMk {C : SSet.{u}} (u : SubterminalObject C) : SubterminalClass C :=
  Quotient.mk (subterminalSetoid C) u

/-- Two `(-1)`-truncated objects represent the same element of `Sub(1_C)` if and only if they are
isomorphic in `hC`. -/
theorem subterminalClassMk_eq_iff {C : SSet.{u}} (u v : SubterminalObject C) :
    subterminalClassMk u = subterminalClassMk v ↔
      Nonempty (HomotopyCategory.mk u.val ≅ HomotopyCategory.mk v.val) :=
  Quotient.eq (r := subterminalSetoid C)

private theorem nonempty_edge_of_iso {C : SSet.{u}} [C.Quasicategory] {U V : C _⦋0⦌}
    (e : HomotopyCategory.mk U ≅ HomotopyCategory.mk V) : Nonempty (C.Edge U V) := by
  obtain ⟨f₀, _⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let f : C.Edge U V := f₀
  exact ⟨f⟩

def subterminalClassLe {C : SSet.{u}} [C.Quasicategory] :
    SubterminalClass C → SubterminalClass C → Prop :=
  Quotient.lift₂ (fun u v : SubterminalObject C ↦ Nonempty (C.Edge u.val v.val))
    (by
      rintro u₁ v₁ u₂ v₂ ⟨eu⟩ ⟨ev⟩
      apply propext
      constructor
      · rintro ⟨f⟩
        obtain ⟨gu⟩ := nonempty_edge_of_iso eu.symm
        obtain ⟨gv⟩ := nonempty_edge_of_iso ev
        obtain ⟨h⟩ := nonempty_edge_trans gu f
        exact nonempty_edge_trans h gv
      · rintro ⟨f⟩
        obtain ⟨gu⟩ := nonempty_edge_of_iso eu
        obtain ⟨gv⟩ := nonempty_edge_of_iso ev.symm
        obtain ⟨h⟩ := nonempty_edge_trans gu f
        exact nonempty_edge_trans h gv)

theorem subterminalClassLe_mk_iff {C : SSet.{u}} [C.Quasicategory]
    (u v : SubterminalObject C) :
    subterminalClassLe (subterminalClassMk u) (subterminalClassMk v) ↔ Nonempty (C.Edge u.val v.val) :=
  Iff.rfl

/-- The partial order on `SubterminalClass C` (`Sub(1_C)`): `[U] ≤ [V]` iff there exists a
morphism `U → V` in `C`. -/
instance subterminalClassPartialOrder {C : SSet.{u}} [C.Quasicategory] :
    PartialOrder (SubterminalClass C) where
  le := subterminalClassLe
  le_refl x := Quotient.inductionOn x fun u ↦ (subterminalClassLe_mk_iff u u).2 ⟨SSet.Edge.id u.val⟩
  le_trans x y z := Quotient.inductionOn₃ x y z fun u v w h1 h2 ↦ by
    obtain ⟨f⟩ := (subterminalClassLe_mk_iff u v).1 h1
    obtain ⟨g⟩ := (subterminalClassLe_mk_iff v w).1 h2
    exact (subterminalClassLe_mk_iff u w).2 ⟨SSet.Truncated.Edge.comp f g⟩
  le_antisymm x y := Quotient.inductionOn₂ x y fun u v huv hvu ↦
    Quotient.sound (nonempty_iso_of_isTruncatedObject_neg_one u.property v.property
      ((subterminalClassLe_mk_iff u v).1 huv) ((subterminalClassLe_mk_iff v u).1 hvu))

/-- Unfolding the partial order on `SubterminalClass C` (`Sub(1_C)`). -/
theorem subterminalClassMk_le_iff {C : SSet.{u}} [C.Quasicategory]
    (u v : SubterminalObject C) :
    subterminalClassMk u ≤ subterminalClassMk v ↔ Nonempty (C.Edge u.val v.val) :=
  subterminalClassLe_mk_iff u v

/-- Bridge to `HigherToposTheory.SubterminalClasses` (HTT Proposition 7.3.2.7 and Corollary
7.3.2.8): the quotient-by-isomorphism presentation `SubterminalClass C` is canonically
order-isomorphic to the antisymmetrization presentation `SubterminalClasses C`. -/
def subterminalClassOrderIso (C : SSet.{u}) [C.Quasicategory] :
    SubterminalClass C ≃o SubterminalClasses C := by
  let toVert (u : SubterminalObject C) : SubterminalVertices C := ⟨u.val, u.property⟩
  let toFun : SubterminalClass C → SubterminalClasses C :=
    Quotient.lift (fun u : SubterminalObject C ↦ subterminalClass (toVert u))
      (fun u v h ↦ (subterminalClass_eq_iff (toVert u) (toVert v)).2 h)
  have hLe : ∀ x y : SubterminalClass C, toFun x ≤ toFun y ↔ x ≤ y := by
    intro x y
    refine Quotient.inductionOn₂ x y fun u v ↦ ?_
    change subterminalClass (toVert u) ≤ subterminalClass (toVert v) ↔
      subterminalClassMk u ≤ subterminalClassMk v
    rw [subterminalClass_le_iff, subterminalClassMk_le_iff,
      nonempty_homotopyHom_iff_nonempty_edge]
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff toFun hLe) fun y ↦ ?_
  induction y using Antisymmetrization.ind with
  | _ v => exact ⟨subterminalClassMk ⟨v.val, v.property⟩, rfl⟩

@[simp]
theorem subterminalClassOrderIso_mk {C : SSet.{u}} [C.Quasicategory]
    (u : SubterminalObject C) :
    subterminalClassOrderIso C (subterminalClassMk u) =
      subterminalClass (C := C) ⟨u.val, u.property⟩ := by
  rfl

/-- **HTT Definition 7.3.2.6 (`C/U` for `U ∈ Sub(1_C)`)**: the closed subtopos of `C`
complementary to a class `U ∈ Sub(1_C)`, well-defined independently of the choice of
`(-1)`-truncated representative by `closedSubtopos_eq_of_iso`. -/
@[expose] def closedSubtoposOfSubterminal (C : SSet.{u}) [C.Quasicategory] :
    SubterminalClass C → C.Subcomplex :=
  Quotient.lift (fun u : SubterminalObject C ↦ closedSubtopos C u.val)
    (fun _ _ ⟨e⟩ ↦ closedSubtopos_eq_of_iso e)

@[simp]
theorem closedSubtoposOfSubterminal_mk {C : SSet.{u}} [C.Quasicategory]
    (u : SubterminalObject C) :
    closedSubtoposOfSubterminal C (subterminalClassMk u) = closedSubtopos C u.val :=
  rfl

/-- Passing from `U ∈ Sub(1_C)` to the closed subtopos `C/U` is order-reversing
(HTT Lemma 7.3.2.5 on `Sub(1_C)`). -/
theorem closedSubtoposOfSubterminal_antitone {C : SSet.{u}} [C.Quasicategory] :
    Antitone (closedSubtoposOfSubterminal C) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun u v h ↦ ?_) hxy
  obtain ⟨g⟩ := (subterminalClassMk_le_iff u v).1 h
  exact closedSubtopos_le_of_edge g

/-- `IsClosedImmersion` stated directly in terms of `U ∈ Sub(1_X)` (`SubterminalClass X`),
matching HTT Definition 7.3.2.6 verbatim. -/
theorem isClosedImmersion_iff_exists_subterminalClass {Y X : SSet.{u}} [X.Quasicategory]
    (π_lower : Y ⟶ X) :
    IsClosedImmersion π_lower ↔
      IsGeometricMorphism π_lower ∧
        ∃ U : SubterminalClass X,
          ∃ e : Y ⟶ (closedSubtoposOfSubterminal X U : SSet.{u}),
            SimplicialMap.IsCategoricalEquivalence e ∧
              e ≫ (closedSubtoposOfSubterminal X U).ι = π_lower := by
  constructor
  · rintro ⟨hGeom, U, hU, e, he, hEq⟩
    exact ⟨hGeom, subterminalClassMk ⟨U, hU⟩, e, he, hEq⟩
  · rintro ⟨hGeom, U, e, he, hEq⟩
    refine Quotient.inductionOn U (fun u e he hEq ↦ ⟨hGeom, u.val, u.property, e, he, hEq⟩) e he hEq

/-- The inclusion `closedSubtopos C U ↪ C` preserves every limit diagram whose underlying diagram
admits a limit in `C`. -/
theorem isLimitDiagram_comp_closedSubtopos_ι {K C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (q : simplicialLeftCone K ⟶ (closedSubtopos C U : SSet.{u}))
    (hq : IsLimitDiagram q)
    (hLim : ∃ c, IsInfinityLimit (simplicialLeftConeDiagram.app K ≫ q ≫ (closedSubtopos C U).ι) c) :
    IsLimitDiagram (q ≫ (closedSubtopos C U).ι) := by
  let F := closedSubtopos C U
  let d : K ⟶ (F : SSet.{u}) := simplicialLeftConeDiagram.app K ≫ q
  obtain ⟨c, hc⟩ := hLim
  let q' := (simplicialOvercategoryVertexEquiv (d ≫ F.ι) c).val
  have hq'Lim : IsLimitDiagram q' := (isInfinityLimit_iff_isLimitDiagram _ c).1 hc
  have hq'Base : simplicialLeftConeDiagram.app K ≫ q' = d ≫ F.ι :=
    (simplicialOvercategoryVertexEquiv _ c).property
  have hq'Range : Subcomplex.range q' ≤ F := by
    apply simplicialJoin_range_le_fullSubcategory (isTrivialOn C U) q'
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst hv
      exact (mem_fullSubcategory_obj_zero (isTrivialOn C U) _).1
        (closedSubtopos_closedUnderLimits U q' hq'Lim fun k ↦ by
          have hk := ConcreteCategory.congr_hom (NatTrans.congr_app hq'Base (op ⦋0⦌)) k
          change (simplicialLeftConeDiagram.app K ≫ q').app (op ⦋0⦌) k =
            F.ι.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) at hk
          rw [hk]
          exact (d.app (op ⦋0⦌) k).property)
    · change Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q') ≤ F
      rw [hq'Base]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
  let q'F : simplicialLeftCone K ⟶ (F : SSet.{u}) := Subcomplex.lift q' hq'Range
  have hq'F_ι : q'F ≫ F.ι = q' := Subcomplex.lift_ι _ _
  have hq'FLim : IsLimitDiagram q'F := isLimitDiagram_of_comp_closedSubtopos_ι U q'F (hq'F_ι.symm ▸ hq'Lim)
  have hBaseEq : simplicialLeftConeDiagram.app K ≫ q'F = d :=
    (cancel_mono F.ι).1 (by rw [Category.assoc, hq'F_ι, hq'Base])
  let cF := (simplicialOvercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let c'F := (simplicialOvercategoryVertexEquiv d).symm ⟨q'F, hBaseEq⟩
  have hcF : IsFinal (simplicialOvercategory d) cF :=
    (isInfinityLimit_iff_isLimitDiagram d cF).2 (by simpa only [cF, Equiv.apply_symm_apply] using hq)
  have hc'F : IsFinal (simplicialOvercategory d) c'F :=
    (isInfinityLimit_iff_isLimitDiagram d c'F).2 (by simpa only [c'F, Equiv.apply_symm_apply] using hq'FLim)
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : (simplicialOvercategory (d ≫ F.ι)).Quasicategory :=
    quasicategory_simplicialOvercategory (d ≫ F.ι)
  obtain ⟨e⟩ := nonempty_iso_of_isFinal hc'F hcF
  let P := simplicialOvercategoryPostcomp d F.ι
  let eC : HomotopyCategory.mk (P.app (op ⦋0⦌) c'F) ≅ HomotopyCategory.mk (P.app (op ⦋0⦌) cF) :=
    (SSet.mapHomotopyCategory P).mapIso e
  have hP_c'F : (simplicialOvercategoryVertexEquiv (d ≫ F.ι) (P.app (op ⦋0⦌) c'F)).val = q' := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_postcomp]
    have h1 : (simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm c'F)).val = q'F := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val d c'F]
      dsimp only [c'F]
      exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    exact (congrArg (· ≫ F.ι) h1).trans hq'F_ι
  have hP_cF : (simplicialOvercategoryVertexEquiv (d ≫ F.ι) (P.app (op ⦋0⦌) cF)).val = q ≫ F.ι := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_postcomp]
    have h1 : (simplicialOvercategoryHomEquiv d Δ[0] (SSet.yonedaEquiv.symm cF)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val d cF]
      dsimp only [cF]
      exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    exact congrArg (· ≫ F.ι) h1
  have hFin_c'C : IsFinal (simplicialOvercategory (d ≫ F.ι)) (P.app (op ⦋0⦌) c'F) :=
    (isInfinityLimit_iff_isLimitDiagram (d ≫ F.ι) _).2 (hP_c'F.symm ▸ hq'Lim)
  have hFin_cC : IsFinal (simplicialOvercategory (d ≫ F.ι)) (P.app (op ⦋0⦌) cF) :=
    (isFinal_iff_of_homotopyIso eC).1 hFin_c'C
  exact hP_cF ▸ (isInfinityLimit_iff_isLimitDiagram (d ≫ F.ι) _).1 hFin_cC

/-- `closedSubtopos C U` admits every limit whose underlying diagram admits a limit in `C`. -/
theorem exists_isInfinityLimit_closedSubtopos {K C : SSet.{u}} [C.Quasicategory]
    (U : C _⦋0⦌) (d : K ⟶ (closedSubtopos C U : SSet.{u}))
    (hLim : ∃ c, IsInfinityLimit (d ≫ (closedSubtopos C U).ι) c) :
    ∃ c, IsInfinityLimit d c := by
  let F := closedSubtopos C U
  obtain ⟨c, hc⟩ := hLim
  let q' := (simplicialOvercategoryVertexEquiv (d ≫ F.ι) c).val
  have hq'Lim : IsLimitDiagram q' := (isInfinityLimit_iff_isLimitDiagram _ c).1 hc
  have hq'Base : simplicialLeftConeDiagram.app K ≫ q' = d ≫ F.ι :=
    (simplicialOvercategoryVertexEquiv _ c).property
  have hq'Range : Subcomplex.range q' ≤ F := by
    apply simplicialJoin_range_le_fullSubcategory (isTrivialOn C U) q'
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst hv
      exact (mem_fullSubcategory_obj_zero (isTrivialOn C U) _).1
        (closedSubtopos_closedUnderLimits U q' hq'Lim fun k ↦ by
          have hk := ConcreteCategory.congr_hom (NatTrans.congr_app hq'Base (op ⦋0⦌)) k
          change (simplicialLeftConeDiagram.app K ≫ q').app (op ⦋0⦌) k =
            F.ι.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) at hk
          rw [hk]
          exact (d.app (op ⦋0⦌) k).property)
    · change Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q') ≤ F
      rw [hq'Base]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
  let q'F : simplicialLeftCone K ⟶ (F : SSet.{u}) := Subcomplex.lift q' hq'Range
  have hq'F_ι : q'F ≫ F.ι = q' := Subcomplex.lift_ι _ _
  have hq'FBase : simplicialLeftConeDiagram.app K ≫ q'F = d :=
    (cancel_mono F.ι).1 (by rw [Category.assoc, hq'F_ι, hq'Base])
  have hq'FLim : IsLimitDiagram q'F :=
    isLimitDiagram_of_comp_closedSubtopos_ι U q'F (hq'F_ι.symm ▸ hq'Lim)
  let cF := (simplicialOvercategoryVertexEquiv d).symm ⟨q'F, hq'FBase⟩
  refine ⟨cF, (isInfinityLimit_iff_isLimitDiagram d cF).2 ?_⟩
  simpa only [cF, Equiv.apply_symm_apply] using hq'FLim

/-- The inclusion `closedSubtopos C U ↪ C` is left exact whenever `C` admits finite limits. -/
theorem isLeftExact_closedSubtopos_ι {C : SSet.{u}} [C.Quasicategory] (U : C _⦋0⦌)
    (hFinLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ C), ∃ c, IsInfinityLimit d c) :
    IsLeftExact (closedSubtopos C U).ι := by
  have hAdmits : AdmitsFiniteColimits (closedSubtopos C U : SSet.{u}).op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦
      exists_isInfinityLimit_closedSubtopos U d (hFinLim K (d ≫ (closedSubtopos C U).ι))
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hAdmits (closedSubtopos C U).ι).2
    fun K _ q hq ↦ isLimitDiagram_comp_closedSubtopos_ι U q hq (hFinLim K _)

private theorem simplexCategoryNerve_op_vertex_edge_to_zero
    (n : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    Nonempty ((simplexCategoryNerve.{u}).op.Edge n
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)))) := by
  let k : SimplexCategory := AsSmall.down.obj ((SSet.opObjEquiv n).obj 0)
  let f : AsSmall.up.obj ⦋0⦌ ⟶ (SSet.opObjEquiv n).obj 0 :=
    AsSmall.up.map (SimplexCategory.const ⦋0⦌ k 0)
  let e : (simplexCategoryNerve.{u}).Edge (nerveVertex (AsSmall.up.obj ⦋0⦌)) (SSet.opObjEquiv n) :=
    SSet.Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  exact ⟨SSet.Edge.mk (opEdge e).edge
    ((opEdge e).src_eq.trans (Equiv.symm_apply_apply _ n)) (opEdge e).tgt_eq⟩

/-- **HTT Lemma 7.3.2.5 (second assertion, objectwise)**: if `g : U → V` is an effective
epimorphism in a quasicategory `C` with universal simplicial colimits (in particular, any
∞-topos), then an object of `C` is trivial on `U` if and only if it is trivial on `V`. -/
theorem isTrivialOn_iff_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    {U V : C _⦋0⦌} {g : C.Edge U V} (hg : IsEffectiveEpimorphism g)
    (x : C.HomotopyCategory) :
    isTrivialOn C U x ↔ isTrivialOn C V x := by
  refine ⟨fun hx Z ⟨h⟩ ↦ ?_, isTrivialOn_of_edge g⟩
  obtain ⟨W, hCech, hRes⟩ := (isEffectiveEpimorphism_iff g).1 hg
  let K := (simplexCategoryNerve.{u}).op
  let q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := augmentedSimplicialObjectConeEquiv C W
  have hq : IsColimitDiagram q := hRes
  have hp : IsCartesianFibration (arrowEndpoint C 1) := hUniv.1
  have hApexQ : simplicialJoinInr K Δ[0] ≫ q = pt V := by
    rw [augmentedSimplicialObjectConeEquiv_inr]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have h1 := IsCechNerveOf.augmentation hCech
    change W.app (op ⦋0⦌) augmentedEmptyVertex = V
    exact h1
  let hPt : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ edgeMap h)
  have hPtTarget : hPt ≫ arrowEndpoint C 1 = pt V := by
    dsimp only [hPt]
    rw [curry_arrowEndpoint]
    have h1 : leftCylinderEndpoint (1 : Fin 2) (Δ[0] : SSet.{u}) ≫ fst (Δ[1] : SSet.{u}) Δ[0] =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      apply SSet.stdSimplex.objEquiv.injective
      ext j; fin_cases j; rfl
    rw [← Category.assoc, h1, edgeMap_tgt]
  have hPtSource : hPt ≫ arrowEndpoint C 0 = pt Z := by
    dsimp only [hPt]
    rw [curry_arrowEndpoint]
    have h0 : leftCylinderEndpoint (0 : Fin 2) (Δ[0] : SSet.{u}) ≫ fst (Δ[1] : SSet.{u}) Δ[0] =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      apply SSet.stdSimplex.objEquiv.injective
      ext j; fin_cases j; rfl
    rw [← Category.assoc, h0, edgeMap_src]
  obtain ⟨α, hαCart, hαTarget, hαApex⟩ :=
    exists_isCartesianTransformation_of_apex hp q hPt (hPtTarget.trans hApexQ.symm)
  have hαSourceColim : IsColimitDiagram (α ≫ arrowEndpoint C 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColim).1 hUniv α hαCart
      (hαTarget.symm ▸ hq)
  have hApexZ : (α ≫ arrowEndpoint C 0).app (op ⦋0⦌)
      ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = Z := by
    have h2 : simplicialJoinInr K Δ[0] ≫ α ≫ arrowEndpoint C 0 = pt Z := by
      rw [← Category.assoc, hαApex, hPtSource]
    have h3 := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h3
    exact (congrArg (fun u ↦ (α ≫ arrowEndpoint C 0).app (op ⦋0⦌)
      ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) u))
      (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))).symm.trans h3
  have hBaseMapU : ∀ k : K _⦋0⦌,
      Nonempty (C.Edge ((simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint C 0).app (op ⦋0⦌) k) U) := by
    intro k
    let vk : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
      pt k ≫ simplicialJoinInl K Δ[0] ≫ α
    let ek : (Δ[1] : SSet.{u}) ⟶ C :=
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry vk
    have hek_src : stdSimplex.δ (1 : Fin 2) ≫ ek = vk ≫ arrowEndpoint C 0 := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint (0 : Fin 2) (Δ[0] : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.objEquiv.injective
          ext j; fin_cases j; rfl
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      dsimp only [ek]
      rw [← Category.assoc, h0, ← curry_arrowEndpoint, curry_uncurry]
    have hek_tgt : stdSimplex.δ (0 : Fin 2) ≫ ek = vk ≫ arrowEndpoint C 1 := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint (1 : Fin 2) (Δ[0] : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.objEquiv.injective
          ext j; fin_cases j; rfl
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      dsimp only [ek]
      rw [← Category.assoc, h1, ← curry_arrowEndpoint, curry_uncurry]
    let e₁ : C.Edge ((simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint C 0).app (op ⦋0⦌) k)
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) :=
      SSet.Edge.mk (SSet.yonedaEquiv ek)
        (by
          have h := congrArg SSet.yonedaEquiv hek_src
          rw [stdSimplex.yonedaEquiv_δ_comp] at h
          rw [h]
          change SSet.yonedaEquiv (pt k ≫ (simplicialJoinInl K Δ[0] ≫ α) ≫ arrowEndpoint C 0) = _
          rw [Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          rfl)
        (by
          have h := congrArg SSet.yonedaEquiv hek_tgt
          rw [stdSimplex.yonedaEquiv_δ_comp] at h
          rw [h]
          have hq' : vk ≫ arrowEndpoint C 1 = pt k ≫ simplicialJoinInl K Δ[0] ≫ q := by
            dsimp only [vk]; rw [Category.assoc, Category.assoc, hαTarget]
          rw [hq', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          rfl)
    obtain ⟨ek0⟩ := simplexCategoryNerve_op_vertex_edge_to_zero k
    have h0eq : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))) = U := by
      have hInl : simplicialRightConeDiagram.app K ≫ q = W.forget :=
        augmentedSimplicialObjectConeEquiv_inl W
      rw [hInl, ← SimplicialObjectIn.yonedaEquiv_degree W.forget 0]
      exact IsCechNerveOf.degree_zero hCech
    let e₂ : C.Edge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) U :=
      SSet.Edge.mk (ek0.map (simplicialRightConeDiagram.app K ≫ q)).edge
        (ek0.map _).src_eq ((ek0.map _).tgt_eq.trans h0eq)
    exact nonempty_edge_trans e₁ e₂
  have hZ := isWeaklyContractible_leftMappingSpace_of_colimitDiagram
    (α ≫ arrowEndpoint C 0) hαSourceColim (HomotopyCategory.objEquiv x) fun k ↦ hx _ (hBaseMapU k)
  exact hApexZ ▸ hZ

/-- **HTT Lemma 7.3.2.5 (second assertion, full subcategories)**: if `g : U → V` is an effective
epimorphism in a quasicategory `C` with universal simplicial colimits, then
`closedSubtopos C U = closedSubtopos C V` (`C/U = C/V`). -/
theorem closedSubtopos_eq_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    {U V : C _⦋0⦌} {g : C.Edge U V} (hg : IsEffectiveEpimorphism g) :
    closedSubtopos C U = closedSubtopos C V := by
  apply le_antisymm
  · exact fun _ _ hx i ↦
      (isTrivialOn_iff_of_isEffectiveEpimorphism hColim hUniv hg _).1 (hx i)
  · exact closedSubtopos_le_of_edge g

/-- **HTT §7.3.2 (support invariance, remark preceding Definition 7.3.2.6)**: for any object
`X : C _⦋0⦌` admitting an effective epimorphism `X → u` into a `(-1)`-truncated object `u`
(in particular, the `(-1)`-truncation `X → τ_{-1} X` defining the support of `X`),
`C/X = C/[u]`. -/
theorem closedSubtopos_eq_closedSubtoposOfSubterminal_of_isEffectiveEpimorphism
    {C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    {X : C _⦋0⦌} (u : SubterminalObject C) {g : C.Edge X u.val}
    (hg : IsEffectiveEpimorphism g) :
    closedSubtopos C X = closedSubtoposOfSubterminal C (subterminalClassMk u) :=
  closedSubtopos_eq_of_isEffectiveEpimorphism hColim hUniv hg

/-- **HTT Lemma 7.3.2.5 (second assertion, `awayClass`-locality)**: under the hypotheses of
HTT Lemma 7.3.2.4 and 7.3.2.5, an effective epimorphism `g : U → V` gives the same local objects
for `awayClass i U` and `awayClass i V`. -/
theorem isLocal_awayClass_iff_of_isEffectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    {i : C _⦋0⦌} (hi : IsInitial C i) {U V : C _⦋0⦌} {g : C.Edge U V}
    (hg : IsEffectiveEpimorphism g) (X : C _⦋0⦌) :
    LocalEquivalences.IsLocal (awayClass.{u, w} i U) X ↔
      LocalEquivalences.IsLocal (awayClass.{u, w} i V) X := by
  rw [← isTrivialOn_iff_isLocal_awayClass hC hi U X,
    ← isTrivialOn_iff_isLocal_awayClass hC hi V X]
  exact isTrivialOn_iff_of_isEffectiveEpimorphism hColim hUniv hg _

/-! ### Section 3: Universal property of `Fun_*(X, Y/U)` (HTT Lemma 7.3.2.11) -/

private theorem isInitial_iff_forall_isWeaklyContractible_leftMappingSpace
    {X : SSet.{u}} [X.Quasicategory] (a : X _⦋0⦌) :
    IsInitial X a ↔ ∀ x : X _⦋0⦌, IsWeaklyContractible (leftMappingSpace a x) := by
  rw [isInitial_iff_trivialKanFibrations_leftMappingSpace]
  refine forall_congr' fun x ↦ ?_
  let : (leftMappingSpace a x).KanComplex := leftMappingSpace_kanComplex a x
  exact ⟨isWeaklyContractible_of_trivialKanFibrations_terminal,
    trivialKanFibrations_terminal_of_kan_isWeaklyContractible⟩

private theorem isWeaklyContractible_rightMappingSpace_op_iff
    {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) :
    IsWeaklyContractible
        (LeanFormalizations.Quasicategories.rightMappingSpace (X := C.op)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ↔
      IsWeaklyContractible (leftMappingSpace x y) := by
  let e2 := leftMappingSpaceOpIso x y
  have h2 := isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso e2.hom)
  exact h2.symm.trans (isWeaklyContractible_op_iff (leftMappingSpace x y))

private theorem isWeaklyContractible_leftMappingSpace_adjunction_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {π_upper : Y ⟶ X} {π_lower : X ⟶ Y}
    (η : AdjunctionUnitTransformation π_upper π_lower) (hη : η.IsUnit)
    (V : Y _⦋0⦌) (x : X _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace V (π_lower.app (op ⦋0⦌) x)) ↔
      IsWeaklyContractible (leftMappingSpace (π_upper.app (op ⦋0⦌) V) x) := by
  let _ := hη V x
  have h := isWeaklyContractible_iff_of_homotopyIso (η.mappingSpaceComparison V x) inferInstance
  exact (isWeaklyContractible_rightMappingSpace_op_iff V (π_lower.app (op ⦋0⦌) x)).symm.trans
    (h.symm.trans (isWeaklyContractible_rightMappingSpace_op_iff (π_upper.app (op ⦋0⦌) V) x))

/-- **HTT Lemma 7.3.2.11 (objectwise factorization criterion)**: given an adjunction
`π^* ⊣ π_*` where `X` has universal empty colimits (in particular, any ∞-topos), the right
adjoint `π_* : X ⟶ Y` factors through `closedSubtopos Y U` if and only if `π^* U` is an initial
object of `X`. -/
theorem range_le_closedSubtopos_iff_isInitial
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hUnivEmpty : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (U : Y _⦋0⦌) {π_upper : Y ⟶ X} {π_lower : X ⟶ Y}
    (hAdj : IsQuasicategoryLeftAdjoint π_upper π_lower) :
    Subcomplex.range π_lower ≤ closedSubtopos Y U ↔
      IsInitial X (π_upper.app (op ⦋0⦌) U) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation π_upper π_lower).1 hAdj
  constructor
  · intro hRange
    rw [isInitial_iff_forall_isWeaklyContractible_leftMappingSpace]
    intro x
    have hx : π_lower.app (op ⦋0⦌) x ∈ (closedSubtopos Y U).obj (op ⦋0⦌) :=
      hRange (op ⦋0⦌) ⟨x, rfl⟩
    exact (isWeaklyContractible_leftMappingSpace_adjunction_iff η hη U x).1
      ((mem_closedSubtopos_obj_zero_iff U _).1 hx U ⟨SSet.Edge.id U⟩)
  · intro hInit
    apply range_le_fullSubcategory_of_vertices
    intro x V ⟨e⟩
    change IsWeaklyContractible (leftMappingSpace V (π_lower.app (op ⦋0⦌) x))
    rw [isWeaklyContractible_leftMappingSpace_adjunction_iff η hη V x]
    have hInitV : IsInitial X (π_upper.app (op ⦋0⦌) V) := by
      let f : (Δ[1] : SSet.{u}) ⟶ X := edgeMap (e.map π_upper)
      have hTarget : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = π_upper.app (op ⦋0⦌) U := by
        have h1 := congrArg SSet.yonedaEquiv (edgeMap_tgt (e.map π_upper))
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const] at h1
        exact h1
      have hSource : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = π_upper.app (op ⦋0⦌) V := by
        have h1 := congrArg SSet.yonedaEquiv (edgeMap_src (e.map π_upper))
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const] at h1
        exact h1
      exact hSource ▸ isInitial_of_edge_to_isInitial hUnivEmpty f (hTarget.symm ▸ hInit)
    exact (isInitial_iff_forall_isWeaklyContractible_leftMappingSpace _).1 hInitV x

private theorem isIso_rightMappingSpaceMap_op_fullSubcategory_ι
    {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet.{u}).op _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (SSet.opFunctor.map (fullSubcategory C P).ι) x y) := by
  let F := fullSubcategory C P
  let i := SSet.opFunctor.map F.ι
  let x' := i.app (op ⦋0⦌) x
  let y' := i.app (op ⦋0⦌) y
  have hMonoI : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro a b hab
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    exact congrArg SSet.opObjEquiv hab
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x y
  let e' := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x' y'
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y
  have map_val (a : T ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) :
      (e' (a ≫ m)).val = (e a).val ≫ i :=
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv i x y a
  constructor
  · intro a b h
    change a ≫ m = b ≫ m at h
    apply e.injective; apply Subtype.ext
    apply (cancel_mono i).1
    rw [← map_val a, ← map_val b, h]
  · intro a
    let q := e' a
    let eC := SSet.opFunctorCompOpFunctorIso.app C
    let qOp : (simplicialJoin T (Δ[0] : SSet.{u})).op ⟶ C :=
      SSet.opFunctor.map q.val ≫ eC.hom
    have hRange : Subcomplex.range qOp ≤ F := by
      apply range_le_fullSubcategory_of_vertices P qOp
      intro v
      apply (mem_fullSubcategory_obj_zero P _).1
      rcases simplicialJoin_vertex_mem_range T (Δ[0] : SSet.{u}) (SSet.opObjEquiv v) with ⟨t, ht⟩ | ⟨u₀, hu₀⟩
      · have h1 : q.val.app (op ⦋0⦌) (SSet.opObjEquiv v) = x' := by
          have hq := ConcreteCategory.congr_hom (NatTrans.congr_app q.property.1 (op ⦋0⦌)) t
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at hq
          have hc : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := by
            ext j; fin_cases j; rfl
          have ht' : (LeanFormalizations.Quasicategories.simplicialJoinInl T Δ[0]).app (op ⦋0⦌) t =
              SSet.opObjEquiv v := ht
          simp only [ht', hc, op_id] at hq
          change q.val.app (op ⦋0⦌) (SSet.opObjEquiv v) =
            ((SSet.opFunctor.obj C).map (𝟙 (op ⦋0⦌))) x' at hq
          rw [CategoryTheory.Functor.map_id] at hq
          exact hq
        have h2 : qOp.app (op ⦋0⦌) v = F.ι.app (op ⦋0⦌) (SSet.opObjEquiv x) := by
          dsimp only [qOp, eC, x', i]
          change SSet.opObjEquiv (q.val.app (op ⦋0⦌) (SSet.opObjEquiv v)) = _
          rw [h1]
          rfl
        rw [h2]
        exact (SSet.opObjEquiv x).property
      · have h1 : q.val.app (op ⦋0⦌) (SSet.opObjEquiv v) = y' := by
          have hq := ConcreteCategory.congr_hom (NatTrans.congr_app q.property.2 (op ⦋0⦌)) u₀
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at hq
          have hc : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := by
            ext j; fin_cases j; rfl
          have hu' : (LeanFormalizations.Quasicategories.simplicialJoinInr T Δ[0]).app (op ⦋0⦌) u₀ =
              SSet.opObjEquiv v := hu₀
          simp only [hu', hc, op_id] at hq
          change q.val.app (op ⦋0⦌) (SSet.opObjEquiv v) =
            ((SSet.opFunctor.obj C).map (𝟙 (op ⦋0⦌))) y' at hq
          rw [CategoryTheory.Functor.map_id] at hq
          exact hq
        have h2 : qOp.app (op ⦋0⦌) v = F.ι.app (op ⦋0⦌) (SSet.opObjEquiv y) := by
          dsimp only [qOp, eC, y', i]
          change SSet.opObjEquiv (q.val.app (op ⦋0⦌) (SSet.opObjEquiv v)) = _
          rw [h1]
          rfl
        rw [h2]
        exact (SSet.opObjEquiv y).property
    let qOpF : (simplicialJoin T (Δ[0] : SSet.{u})).op ⟶ (F : SSet.{u}) :=
      Subcomplex.lift qOp hRange
    have hqOpF : qOpF ≫ F.ι = qOp := Subcomplex.lift_ι _ _
    let l : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ (F : SSet.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app _).inv ≫ SSet.opFunctor.map qOpF
    have hl : l ≫ i = q.val := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro s
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hqOpF n) (SSet.opObjEquiv.symm s)
      exact SSet.opObjEquiv.injective h1
    have hx : simplicialJoinInl T Δ[0] ≫ l = SSet.const x := by
      apply (cancel_mono i).1
      rw [Category.assoc, hl, SSet.const_comp]
      exact q.property.1
    have hy : simplicialJoinInr T Δ[0] ≫ l = SSet.const y := by
      apply (cancel_mono i).1
      rw [Category.assoc, hl, SSet.const_comp]
      exact q.property.2
    refine ⟨e.symm ⟨l, hx, hy⟩, e'.injective (Subtype.ext ?_)⟩
    rw [map_val, Equiv.apply_symm_apply]
    exact hl

private theorem isQuasicategoryLeftAdjoint_lift_closedSubtopos_aux
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (U : Y _⦋0⦌) {π_upper : Y ⟶ X} (π_lower' : X ⟶ (closedSubtopos Y U : SSet.{u}))
    (hAdj : IsQuasicategoryLeftAdjoint π_upper (π_lower' ≫ (closedSubtopos Y U).ι)) :
    IsQuasicategoryLeftAdjoint ((closedSubtopos Y U).ι ≫ π_upper) π_lower' := by
  let F := closedSubtopos Y U
  obtain ⟨η, hη⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation π_upper (π_lower' ≫ F.ι)).1 hAdj
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
  let hCyl : (F : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Y := (F.ι ▷ Δ[1]) ≫ η.h
  have hCylRange : Subcomplex.range hCyl ≤ F := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨a, b⟩
    have hb : b = stdSimplex.obj₀Equiv.symm 0 ∨ b = stdSimplex.obj₀Equiv.symm 1 := by
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv b) with h0 | ⟨j, hj⟩
      · exact Or.inl ((Equiv.eq_symm_apply _).2 h0)
      · have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        exact Or.inr ((Equiv.eq_symm_apply _).2 hj)
    rcases hb with rfl | rfl
    · have h0 : hCyl.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0) = F.ι.app (op ⦋0⦌) a := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app η.h₀ (op ⦋0⦌)) (F.ι.app (op ⦋0⦌) a)
        exact h
      rw [h0]
      exact (mem_fullSubcategory_obj_zero (isTrivialOn Y U) _).1 a.property
    · have h1 : hCyl.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 1) =
          F.ι.app (op ⦋0⦌) (π_lower'.app (op ⦋0⦌) (π_upper.app (op ⦋0⦌) (F.ι.app (op ⦋0⦌) a))) := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app η.h₁ (op ⦋0⦌)) (F.ι.app (op ⦋0⦌) a)
        exact h
      rw [h1]
      exact (mem_fullSubcategory_obj_zero (isTrivialOn Y U) _).1
        (π_lower'.app (op ⦋0⦌) (π_upper.app (op ⦋0⦌) (F.ι.app (op ⦋0⦌) a))).property
  let η' : AdjunctionUnitTransformation (F.ι ≫ π_upper) π_lower' :=
    { h := Subcomplex.lift hCyl hCylRange
      h₀ := (cancel_mono F.ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]
        dsimp only [hCyl]
        rw [← Category.assoc]
        have hι0 : SSet.ι₀ ≫ (F.ι ▷ Δ[1]) = F.ι ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [hι0, Category.assoc, η.h₀]
        change F.ι ≫ 𝟙 Y = 𝟙 (F : SSet.{u}) ≫ F.ι
        rw [Category.comp_id, Category.id_comp])
      h₁ := (cancel_mono F.ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]
        dsimp only [hCyl]
        rw [← Category.assoc]
        have hι1 : SSet.ι₁ ≫ (F.ι ▷ Δ[1]) = F.ι ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [hι1, Category.assoc, η.h₁]
        change F.ι ≫ π_upper ≫ π_lower' ≫ F.ι = (F.ι ≫ π_upper ≫ π_lower') ≫ F.ι
        rw [Category.assoc, Category.assoc])
      rel := ((Subcomplex.isInitialBot (X := (F : SSet.{u}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine ⟨η', fun a x ↦ ?_⟩
  let : (F : SSet.{u}).op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hEdge : (η'.component a).map F.ι = η.component (F.ι.app (op ⦋0⦌) a) := by
    apply SSet.Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    have hL : SSet.yonedaEquiv.symm ((η'.component a).map F.ι).edge =
        SSet.yonedaEquiv.symm (η'.component a).edge ≫ F.ι :=
      (SSet.yonedaEquiv_symm_comp (η'.component a).edge F.ι).symm
    rw [hL, η'.component_yoneda, η.component_yoneda, Category.assoc]
    change IntervalCorrespondence.intervalEdge a ≫ Subcomplex.lift hCyl hCylRange ≫ F.ι = _
    rw [Subcomplex.lift_ι]
    dsimp only [hCyl]
    rw [← Category.assoc]
    congr 1
  have hOpEdge : (opEdge (η'.component a)).map (SSet.opFunctor.map F.ι) =
      opEdge (η.component (F.ι.app (op ⦋0⦌) a)) := by
    apply SSet.Edge.ext
    rw [← hEdge]
    rfl
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map F.ι)
    (SSet.opObjEquiv.symm (π_lower'.app (op ⦋0⦌) x)) (SSet.opObjEquiv.symm a)
  have hm_iso : IsIso m := isIso_rightMappingSpaceMap_op_fullSubcategory_ι (isTrivialOn Y U) _ _
  have hEq : toKanHomotopyCategory.map (η'.mappingSpaceComparison a x) ≫
      toKanHomotopyCategory.map m =
      toKanHomotopyCategory.map (η.mappingSpaceComparison (F.ι.app (op ⦋0⦌) a) x) := by
    let p1 := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map π_lower')
      (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ π_upper).app (op ⦋0⦌) a))
    let q1 : LeanFormalizations.Quasicategories.rightMappingSpace
        ((SSet.opFunctor.map π_lower').app (op ⦋0⦌) (SSet.opObjEquiv.symm x))
        ((SSet.opFunctor.map π_lower').app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((F.ι ≫ π_upper).app (op ⦋0⦌) a))) ⟶
        LeanFormalizations.Quasicategories.rightMappingSpace
          (SSet.opObjEquiv.symm (π_lower'.app (op ⦋0⦌) x)) (SSet.opObjEquiv.symm a) :=
      rightMappingSpacePostcompose
        (SSet.opObjEquiv.symm (π_lower'.app (op ⦋0⦌) x)) (opEdge (η'.component a))
    let p2 := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map F.ι)
      ((SSet.opFunctor.map π_lower').app (op ⦋0⦌) (SSet.opObjEquiv.symm x))
      ((SSet.opFunctor.map π_lower').app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((F.ι ≫ π_upper).app (op ⦋0⦌) a)))
    let q2 : LeanFormalizations.Quasicategories.rightMappingSpace
        ((SSet.opFunctor.map F.ι).app (op ⦋0⦌)
          ((SSet.opFunctor.map π_lower').app (op ⦋0⦌) (SSet.opObjEquiv.symm x)))
        ((SSet.opFunctor.map F.ι).app (op ⦋0⦌)
          ((SSet.opFunctor.map π_lower').app (op ⦋0⦌)
            (SSet.opObjEquiv.symm ((F.ι ≫ π_upper).app (op ⦋0⦌) a)))) ⟶
        LeanFormalizations.Quasicategories.rightMappingSpace
          ((SSet.opFunctor.map F.ι).app (op ⦋0⦌) (SSet.opObjEquiv.symm (π_lower'.app (op ⦋0⦌) x)))
          ((SSet.opFunctor.map F.ι).app (op ⦋0⦌) (SSet.opObjEquiv.symm a)) :=
      rightMappingSpacePostcompose
        ((SSet.opFunctor.map F.ι).app (op ⦋0⦌) (SSet.opObjEquiv.symm (π_lower'.app (op ⦋0⦌) x)))
        ((opEdge (η'.component a)).map (SSet.opFunctor.map F.ι))
    have hNat' : toKanHomotopyCategory.map q1 ≫ toKanHomotopyCategory.map m =
        toKanHomotopyCategory.map p2 ≫ toKanHomotopyCategory.map q2 :=
      (rightMappingSpacePostcompose_naturality_in_homotopyCategory
        (SSet.opFunctor.map F.ι) (SSet.opObjEquiv.symm (π_lower'.app (op ⦋0⦌) x))
        (opEdge (η'.component a))).symm
    have hMap : p1 ≫ p2 =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (π_lower' ≫ F.ι))
          (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ π_upper).app (op ⦋0⦌) a)) :=
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp
        (SSet.opFunctor.map π_lower') (SSet.opFunctor.map F.ι)
        (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm ((F.ι ≫ π_upper).app (op ⦋0⦌) a))).symm
    have hComp1 : η'.mappingSpaceComparison a x = p1 ≫ q1 := rfl
    have hComp2 : η.mappingSpaceComparison (F.ι.app (op ⦋0⦌) a) x = (p1 ≫ p2) ≫ q2 := by
      rw [hMap]
      dsimp only [q2]
      rw [hOpEdge]
      rfl
    have hStep1 : toKanHomotopyCategory.map (η'.mappingSpaceComparison a x) ≫
        toKanHomotopyCategory.map m =
        toKanHomotopyCategory.map p1 ≫
          (toKanHomotopyCategory.map p2 ≫ toKanHomotopyCategory.map q2) := by
      rw [hComp1, Functor.map_comp, Category.assoc, hNat']
    have hStep2 : toKanHomotopyCategory.map p1 ≫
        (toKanHomotopyCategory.map p2 ≫ toKanHomotopyCategory.map q2) =
        toKanHomotopyCategory.map ((p1 ≫ p2) ≫ q2) := by
      rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact hStep1.trans (hStep2.trans (congrArg toKanHomotopyCategory.map hComp2.symm))
  have hRhs : IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison (F.ι.app (op ⦋0⦌) a) x)) :=
    hη (F.ι.app (op ⦋0⦌) a) x
  have : IsIso (toKanHomotopyCategory.map (η'.mappingSpaceComparison a x) ≫
      toKanHomotopyCategory.map m) := hEq.symm ▸ hRhs
  exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map (η'.mappingSpaceComparison a x))
    (toKanHomotopyCategory.map m)

/-- Restricting an adjunction `π^* ⊣ π_*` whose right adjoint factors through `closedSubtopos Y U`
gives an adjunction `π^*|_{Y/U} ⊣ π_*'`. -/
theorem isQuasicategoryLeftAdjoint_lift_closedSubtopos
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (U : Y _⦋0⦌) {π_upper : Y ⟶ X} {π_lower : X ⟶ Y}
    (hAdj : IsQuasicategoryLeftAdjoint π_upper π_lower)
    (hRange : Subcomplex.range π_lower ≤ closedSubtopos Y U) :
    IsQuasicategoryLeftAdjoint ((closedSubtopos Y U).ι ≫ π_upper)
      (Subcomplex.lift π_lower hRange) := by
  rw [← Subcomplex.lift_ι π_lower hRange] at hAdj
  exact isQuasicategoryLeftAdjoint_lift_closedSubtopos_aux U (Subcomplex.lift π_lower hRange) hAdj

/-- Composition of left exact functors is left exact. -/
theorem isLeftExact_comp {A B C : SSet.{u}} {F : A ⟶ B} {G : B ⟶ C}
    (hF : IsLeftExact F) (hG : IsLeftExact G) : IsLeftExact (F ≫ G) :=
  (isKappaLeftExact_iff_op (F ≫ G) Cardinal.aleph0.{u}).2 (by
    rw [Functor.map_comp]
    exact ((isKappaLeftExact_iff_op F Cardinal.aleph0.{u}).1 hF).comp
      ((isKappaLeftExact_iff_op G Cardinal.aleph0.{u}).1 hG))

/-- Composition of geometric morphisms is a geometric morphism. -/
theorem isGeometricMorphism_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    IsGeometricMorphism (f ≫ g) := by
  obtain ⟨fL, hfAdj, hfLex⟩ := hf
  obtain ⟨gL, hgAdj, hgLex⟩ := hg
  exact ⟨gL ≫ fL, isQuasicategoryLeftAdjoint_comp gL fL g f hgAdj hfAdj,
    isLeftExact_comp hgLex hfLex⟩

/-- A functor `π_*' : X ⟶ Y/U` is a geometric morphism if and only if its composite
`π_*' ≫ ι : X ⟶ Y` is a geometric morphism (when `Y` admits finite limits and `Y/U ↪ Y` is a
geometric morphism, as holds for every ∞-topos by HTT Proposition 7.3.2.3). -/
theorem isGeometricMorphism_comp_closedSubtopos_ι_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (U : Y _⦋0⦌)
    (hFinLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (hLoc : IsGeometricMorphism (closedSubtopos Y U).ι)
    (π_lower' : X ⟶ (closedSubtopos Y U : SSet.{u})) :
    IsGeometricMorphism π_lower' ↔ IsGeometricMorphism (π_lower' ≫ (closedSubtopos Y U).ι) := by
  constructor
  · intro h
    exact isGeometricMorphism_comp h hLoc
  · rintro ⟨π_upper, hAdj, hLex⟩
    have hRange : Subcomplex.range (π_lower' ≫ (closedSubtopos Y U).ι) ≤ closedSubtopos Y U :=
      (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    have hLiftEq : Subcomplex.lift (π_lower' ≫ (closedSubtopos Y U).ι) hRange = π_lower' :=
      (cancel_mono (closedSubtopos Y U).ι).1 (Subcomplex.lift_ι _ _)
    refine ⟨(closedSubtopos Y U).ι ≫ π_upper, ?_,
      isLeftExact_comp (isLeftExact_closedSubtopos_ι U hFinLim) hLex⟩
    simpa only [hLiftEq] using isQuasicategoryLeftAdjoint_lift_closedSubtopos U hAdj hRange

theorem functorOfVertex_ihom_map {X Y Z : SSet.{u}} (g : Y ⟶ Z)
    (f : ((ihom X).obj Y) _⦋0⦌) :
    functorOfVertex (((ihom X).map g).app (op ⦋0⦌) f) = functorOfVertex f ≫ g := by
  dsimp only [functorOfVertex]
  have h1 : SSet.yonedaEquiv.symm (((ihom X).map g).app (op ⦋0⦌) f) =
      SSet.yonedaEquiv.symm f ≫ (ihom X).map g :=
    (SSet.yonedaEquiv_symm_comp f _).symm
  rw [h1, (ihom.adjunction X).homEquiv_naturality_right_symm, Category.assoc]

/-- The full subcategory of `Fun_*(X, Y)` consisting of the geometric morphisms `π_* : X ⟶ Y`
whose left adjoint `π^*` sends `U` to an initial object of `X`. -/
@[expose] def closedSubtoposGeometricSubcomplex (X Y : SSet.{u}) (U : Y _⦋0⦌) :
    (geometricMorphisms X Y : SSet.{u}).Subcomplex :=
  fullSubcategory (geometricMorphisms X Y : SSet.{u})
    (fun f ↦ ∀ π_upper : Y ⟶ X,
      IsQuasicategoryLeftAdjoint π_upper (functorOfVertex (HomotopyCategory.objEquiv f).val) →
      IsInitial X (π_upper.app (op ⦋0⦌) U))

/-- Unfolding vertex membership in `closedSubtoposGeometricSubcomplex X Y U`: the condition
`IsInitial X (π^* U)` is independent of the choice of left adjoint `π^*` to `π_*`. -/
theorem mem_closedSubtoposGeometricSubcomplex_obj_zero_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hUnivEmpty : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (U : Y _⦋0⦌) (f : (geometricMorphisms X Y : SSet.{u}) _⦋0⦌) :
    f ∈ (closedSubtoposGeometricSubcomplex X Y U).obj (op ⦋0⦌) ↔
      ∃ π_upper : Y ⟶ X,
        IsQuasicategoryLeftAdjoint π_upper (functorOfVertex f.val) ∧
        IsInitial X (π_upper.app (op ⦋0⦌) U) := by
  rw [closedSubtoposGeometricSubcomplex, mem_fullSubcategory_obj_zero]
  have hfGeom : IsGeometricMorphism (functorOfVertex f.val) :=
    (mem_fullSubcategory_obj_zero _ f.val).1 f.property
  constructor
  · intro h
    obtain ⟨π_upper, hAdj, _⟩ := hfGeom
    exact ⟨π_upper, hAdj, h π_upper hAdj⟩
  · rintro ⟨π_upper₀, hAdj₀, hInit₀⟩ π_upper hAdj
    have hRange : Subcomplex.range (functorOfVertex f.val) ≤ closedSubtopos Y U :=
      (range_le_closedSubtopos_iff_isInitial hUnivEmpty U hAdj₀).2 hInit₀
    exact (range_le_closedSubtopos_iff_isInitial hUnivEmpty U hAdj).1 hRange

private theorem ihom_map_fullSubcategory_range_le {X Y : SSet.{u}}
    (P : ObjectProperty Y.HomotopyCategory) {K : SSet.{u}} (σ : K ⟶ (ihom X).obj Y)
    (h : ∀ k : K _⦋0⦌, Subcomplex.range (functorOfVertex (σ.app (op ⦋0⦌) k)) ≤
      fullSubcategory Y P) :
    ∃ τ : K ⟶ (ihom X).obj (fullSubcategory Y P : SSet.{u}),
      τ ≫ (ihom X).map (fullSubcategory Y P).ι = σ := by
  let u : X ⊗ K ⟶ Y := ((ihom.adjunction X).homEquiv K Y).symm σ
  have huRange : Subcomplex.range u ≤ fullSubcategory Y P := by
    apply range_le_fullSubcategory_of_vertices P u
    rintro ⟨x, k⟩
    apply (mem_fullSubcategory_obj_zero P _).1
    have hEq : u.app (op ⦋0⦌) (x, k) =
        (functorOfVertex (σ.app (op ⦋0⦌) k)).app (op ⦋0⦌) x := by
      let ptK : (Δ[0] : SSet.{u}) ⟶ K := pt k
      have hNat : (X ◁ ptK) ≫ u =
          ((ihom.adjunction X).homEquiv Δ[0] Y).symm (ptK ≫ σ) := by
        dsimp only [u]
        exact ((ihom.adjunction X).homEquiv_naturality_left_symm ptK σ).symm
      have hComp : ptK ≫ σ = SSet.yonedaEquiv.symm (σ.app (op ⦋0⦌) k) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      have hUn : functorOfVertex (σ.app (op ⦋0⦌) k) =
          lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫
            ((ihom.adjunction X).homEquiv Δ[0] Y).symm (ptK ≫ σ) := by
        dsimp only [functorOfVertex]
        rw [hComp]
      let z0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      have h1 := congrArg (fun (f : (X ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ ⟶ Y _⦋0⦌) ↦
        ConcreteCategory.hom f ((x, z0) : (X ⊗ (Δ[0] : SSet.{u})) _⦋0⦌))
        (NatTrans.congr_app hNat (op ⦋0⦌))
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hUn (op ⦋0⦌)) x
      have h0 : (stdSimplex.isTerminalObj₀.from X).app (op ⦋0⦌) x = z0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      change u.app (op ⦋0⦌) (x, ptK.app (op ⦋0⦌) z0) =
        (((ihom.adjunction X).homEquiv Δ[0] Y).symm (ptK ≫ σ)).app (op ⦋0⦌) (x, z0) at h1
      change (functorOfVertex (σ.app (op ⦋0⦌) k)).app (op ⦋0⦌) x =
        (((ihom.adjunction X).homEquiv Δ[0] Y).symm (ptK ≫ σ)).app (op ⦋0⦌)
          (x, (stdSimplex.isTerminalObj₀.from X).app (op ⦋0⦌) x) at h2
      have hk : ptK.app (op ⦋0⦌) z0 = k := by
        have hc : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := by
          ext j; fin_cases j; rfl
        change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k = k
        rw [hc, op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hk] at h1
      rw [h0] at h2
      exact h1.trans h2.symm
    rw [hEq]
    exact h k (op ⦋0⦌) ⟨x, rfl⟩
  let uF : X ⊗ K ⟶ (fullSubcategory Y P : SSet.{u}) := Subcomplex.lift u huRange
  refine ⟨(ihom.adjunction X).homEquiv K _ uF, ?_⟩
  rw [← (ihom.adjunction X).homEquiv_naturality_right, Subcomplex.lift_ι]
  exact Equiv.apply_symm_apply _ σ

/-- Postcomposition with `closedSubtopos Y U ↪ Y` induces a simplicial map
`Fun_*(X, Y/U) ⟶ Fun_*(X, Y)` (HTT Lemma 7.3.2.11). -/
@[expose] def closedSubtoposGeometricPostcomp
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (U : Y _⦋0⦌)
    (hLoc : IsGeometricMorphism (closedSubtopos Y U).ι) :
    (geometricMorphisms X (closedSubtopos Y U) : SSet.{u}) ⟶
      (geometricMorphisms X Y : SSet.{u}) :=
  Subcomplex.lift
    ((geometricMorphisms X (closedSubtopos Y U)).ι ≫ (ihom X).map (closedSubtopos Y U).ι)
    (by
      change Subcomplex.range _ ≤ fullSubcategory _ _
      apply range_le_fullSubcategory_of_vertices
      intro f
      have hf : IsGeometricMorphism (functorOfVertex f.val) :=
        (mem_fullSubcategory_obj_zero _ f.val).1 f.property
      have hEq : functorOfVertex
          (((geometricMorphisms X (closedSubtopos Y U)).ι ≫
            (ihom X).map (closedSubtopos Y U).ι).app (op ⦋0⦌) f) =
          functorOfVertex f.val ≫ (closedSubtopos Y U).ι :=
        functorOfVertex_ihom_map (closedSubtopos Y U).ι f.val
      change IsGeometricMorphism (functorOfVertex
        (((geometricMorphisms X (closedSubtopos Y U)).ι ≫
          (ihom X).map (closedSubtopos Y U).ι).app (op ⦋0⦌) f))
      rw [hEq]
      exact isGeometricMorphism_comp hf hLoc)

@[reassoc (attr := simp)]
theorem closedSubtoposGeometricPostcomp_ι
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (U : Y _⦋0⦌)
    (hLoc : IsGeometricMorphism (closedSubtopos Y U).ι) :
    closedSubtoposGeometricPostcomp (X := X) U hLoc ≫ (geometricMorphisms X Y).ι =
      (geometricMorphisms X (closedSubtopos Y U)).ι ≫ (ihom X).map (closedSubtopos Y U).ι :=
  Subcomplex.lift_ι _ _

/-- **HTT Lemma 7.3.2.11**: postcomposition with `Y/U ↪ Y` identifies `Fun_*(X, Y/U)`
isomorphically with the full subcategory of `Fun_*(X, Y)` consisting of the geometric morphisms
`π_* : X ⟶ Y` whose left adjoint `π^*` sends `U` to an initial object of `X`. -/
def closedSubtoposGeometricPostcompIso
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (U : Y _⦋0⦌)
    (hUnivEmpty : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hFinLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (hLoc : IsGeometricMorphism (closedSubtopos Y U).ι) :
    (geometricMorphisms X (closedSubtopos Y U) : SSet.{u}) ≅
      (closedSubtoposGeometricSubcomplex X Y U : SSet.{u}) := by
  let F := closedSubtopos Y U
  let post := closedSubtoposGeometricPostcomp (X := X) U hLoc
  have hPostRange : Subcomplex.range post ≤ closedSubtoposGeometricSubcomplex X Y U := by
    change Subcomplex.range post ≤ fullSubcategory _ _
    apply range_le_fullSubcategory_of_vertices
    intro f π_upper hAdj
    have hEq : functorOfVertex (post.app (op ⦋0⦌) f).val =
        functorOfVertex f.val ≫ F.ι := by
      have h1 : (post.app (op ⦋0⦌) f).val = ((ihom X).map F.ι).app (op ⦋0⦌) f.val := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (closedSubtoposGeometricPostcomp_ι (X := X) (Y := Y) U hLoc) (op ⦋0⦌)) f
        exact h
      rw [h1]
      exact functorOfVertex_ihom_map F.ι f.val
    have hRange : Subcomplex.range (functorOfVertex (post.app (op ⦋0⦌) f).val) ≤ F := by
      rw [hEq]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    exact (range_le_closedSubtopos_iff_isInitial hUnivEmpty U hAdj).1 hRange
  let fwd : (geometricMorphisms X F : SSet.{u}) ⟶
      (closedSubtoposGeometricSubcomplex X Y U : SSet.{u}) :=
    Subcomplex.lift post hPostRange
  haveI : Mono ((ihom X).map F.ι) := (ihom X).map_mono F.ι
  have hFactor : ∃ τ : (closedSubtoposGeometricSubcomplex X Y U : SSet.{u}) ⟶
      (ihom X).obj (F : SSet.{u}),
      τ ≫ (ihom X).map F.ι =
        (closedSubtoposGeometricSubcomplex X Y U).ι ≫ (geometricMorphisms X Y).ι := by
    apply ihom_map_fullSubcategory_range_le (isTrivialOn Y U)
    intro f
    obtain ⟨π_upper, hAdj, hInit⟩ :=
      (mem_closedSubtoposGeometricSubcomplex_obj_zero_iff hUnivEmpty U f.val).1 f.property
    exact (range_le_closedSubtopos_iff_isInitial hUnivEmpty U hAdj).2 hInit
  let τ := Classical.choose hFactor
  have hτ : τ ≫ (ihom X).map F.ι =
      (closedSubtoposGeometricSubcomplex X Y U).ι ≫ (geometricMorphisms X Y).ι :=
    Classical.choose_spec hFactor
  have hτRange : Subcomplex.range τ ≤ geometricMorphisms X F := by
    change Subcomplex.range τ ≤ fullSubcategory _ _
    apply range_le_fullSubcategory_of_vertices
    intro f
    change IsGeometricMorphism (functorOfVertex (τ.app (op ⦋0⦌) f))
    apply (isGeometricMorphism_comp_closedSubtopos_ι_iff U hFinLim hLoc _).2
    have hEq : functorOfVertex (τ.app (op ⦋0⦌) f) ≫ F.ι =
        functorOfVertex f.val.val := by
      have h1 : ((ihom X).map F.ι).app (op ⦋0⦌) (τ.app (op ⦋0⦌) f) = f.val.val :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) f
      rw [← h1]
      exact (functorOfVertex_ihom_map F.ι (τ.app (op ⦋0⦌) f)).symm
    rw [hEq]
    exact (mem_fullSubcategory_obj_zero _ f.val.val).1 f.val.property
  let bwd : (closedSubtoposGeometricSubcomplex X Y U : SSet.{u}) ⟶
      (geometricMorphisms X F : SSet.{u}) :=
    Subcomplex.lift τ hτRange
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply (cancel_mono (geometricMorphisms X F).ι).1
    apply (cancel_mono ((ihom X).map F.ι)).1
    rw [Category.id_comp, Category.assoc, Category.assoc]
    change fwd ≫ (bwd ≫ (geometricMorphisms X F).ι) ≫ (ihom X).map F.ι = _
    rw [Subcomplex.lift_ι, hτ, ← Category.assoc, Subcomplex.lift_ι,
      closedSubtoposGeometricPostcomp_ι]
  · apply (cancel_mono (closedSubtoposGeometricSubcomplex X Y U).ι).1
    apply (cancel_mono (geometricMorphisms X Y).ι).1
    rw [Category.id_comp, Category.assoc, Category.assoc]
    change bwd ≫ (fwd ≫ (closedSubtoposGeometricSubcomplex X Y U).ι) ≫ (geometricMorphisms X Y).ι = _
    rw [Subcomplex.lift_ι, closedSubtoposGeometricPostcomp_ι, ← Category.assoc]
    change (bwd ≫ (geometricMorphisms X F).ι) ≫ (ihom X).map F.ι = _
    rw [Subcomplex.lift_ι, hτ]

/-- The isomorphism `closedSubtoposGeometricPostcompIso` commutes with the inclusion into
`Fun_*(X, Y)`, exhibiting `closedSubtoposGeometricPostcomp` as identifying `Fun_*(X, Y/U)` with the
full subcategory `closedSubtoposGeometricSubcomplex X Y U ⊆ Fun_*(X, Y)`. -/
@[reassoc (attr := simp)]
theorem closedSubtoposGeometricPostcompIso_hom_comp_ι
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (U : Y _⦋0⦌)
    (hUnivEmpty : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hFinLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (hLoc : IsGeometricMorphism (closedSubtopos Y U).ι) :
    (closedSubtoposGeometricPostcompIso U hUnivEmpty hFinLim hLoc).hom ≫
        (closedSubtoposGeometricSubcomplex X Y U).ι =
      closedSubtoposGeometricPostcomp (X := X) U hLoc := by
  dsimp only [closedSubtoposGeometricPostcompIso]
  exact Subcomplex.lift_ι _ _

end
end ClosedComplementSubtopos
end HigherToposTheory
