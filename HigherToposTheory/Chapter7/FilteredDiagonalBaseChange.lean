module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
public import HigherToposTheory.Chapter7.LeftAdjointableSquares

import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Diagonal geometric morphisms for filtered diagrams and base-change rectangle

This module formalizes the diagonal geometric morphisms and base-change rectangle of
[HTT Remark 7.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=770)
(April 9, 2017, printed p. 752):

1. **The diagonal functor** `δ : C ⟶ Fun(J, C)` (`diagonalFunctor`) preserves all limits and
   colimits of arbitrary shape by HTT Propositions 5.1.2.2 and 5.1.2.3
   (`isColimitDiagram_comp_diagonalFunctor`, `isLimitDiagram_comp_diagonalFunctor`), and is left
   exact whenever `C` admits finite limits (`isLeftExact_diagonalFunctor`).
2. **Functor ∞-topoi and adjunctions**: postcomposition `(ihom J).map` preserves adjunctions
   (`isQuasicategoryLeftAdjoint_ihom_map`), full faithfulness (`isFullyFaithful_ihom_map`), left
   exactness (`isLeftExact_ihom_map`), and `κ`-continuity (`isKappaContinuousOfSize_ihom_map`).
   Consequently `Fun(J, X)` is an ∞-topos for every ∞-topos `X` and small ∞-category `J`
   (`isInfinityTopos_functorSimplicialSet`), and every geometric morphism `p_* : X ⟶ Y` induces
   `p_*^J : Fun(J, X) ⟶ Fun(J, Y)` (`functorGeometricMorphism`).
3. **Adjoints `δ_! ⊣ δ ⊣ δ_*`**: when `C` admits small colimits (in particular any ∞-topos),
   `diagonalFunctor J C` admits a left adjoint `δ_!` (`exists_leftAdjoint_diagonalFunctor`) by HTT
   Proposition 4.3.3.7, and every colimit functor `colimitFunctorFromSection s` is left adjoint to
   `diagonalFunctor J C` (`colimitFunctorFromSection_isQuasicategoryLeftAdjoint`), with explicit
   homotopy-category adjunction `ordinaryColimitAdjunction` whose unit components are the colimit
   cocone natural transformations. For any ∞-topos `X` and small ∞-category `J`,
   `diagonalFunctor J X` also admits a right adjoint `δ_*`
   (`exists_rightAdjoint_diagonalFunctor`).
4. **Left exactness of filtered colimits in ∞-topoi and geometric morphisms**: every ∞-topos `X`
   has left exact small filtered colimits (`hasLeftExactFilteredColimits_of_isInfinityTopos`, via
   HTT Proposition 5.3.3.3 and left exact localization of presheaves). For filtered small `J`,
   `δ_! : Fun(J, X) ⟶ X` is left exact (`isLeftExact_leftAdjoint_diagonalFunctor_of_isFiltered`),
   yielding the composable pair of geometric morphisms
   `X —δ→ Fun(J, X) —δ_*→ X` (`diagonalGeometricMorphism`, `limitGeometricMorphism`).
5. **Base-change rectangle and left-adjointability criterion**: for any geometric morphism
   `p_* : X ⟶ Y` and small ∞-category `J`, the left square of the rectangle
   ```
   X --δ--> Fun(J, X) --δ_*--> X
   |           |               |
   p_*       p_*^J            p_*
   v           v               v
   Y --δ--> Fun(J, Y) --δ_*--> Y
   ```
   commutes strictly (`diagonalFunctor_naturality`), the right square commutes up to canonical
   homotopy isomorphism and is always left adjointable (`rightSquareIso`,
   `isLeftAdjointableSquare_rightSquare`), and the left square is left adjointable in the sense of
   HTT Definitions 7.3.1.1–7.3.1.2 **if and only if** `p_*` preserves all `J`-indexed colimit
   diagrams (`isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

namespace FilteredDiagonalBaseChange

noncomputable section

/-! ### Section 1: The diagonal functor and preservation of limits & colimits (HTT 5.1.2.2) -/

/-- The constant-diagram (diagonal) functor `δ : C ⟶ Fun(J, C)`, curried from the second
projection `J ⊗ C ⟶ C`. -/
@[expose]
def diagonalFunctor (J C : SSet.{u}) : C ⟶ (ihom J).obj C :=
  MonoidalClosed.curry (CartesianMonoidalCategory.snd J C)

/-- Evaluating the diagonal functor at any vertex `j` of `J` is the identity on `C`. -/
@[reassoc (attr := simp)]
theorem diagonalFunctor_comp_evalAtVertex (J C : SSet.{u}) (j : J _⦋0⦌) :
    diagonalFunctor J C ≫ evalAtVertex j C = 𝟙 C := by
  rw [diagonalFunctor, comp_evalAtVertex, uncurry_curry, lift_snd]

/-- The diagonal functor is strictly natural in the target simplicial set `C`:
`δ_C ≫ p^J = p ≫ δ_D`. This gives the strict commutativity of the left square in HTT
Remark 7.3.1.5. -/
@[reassoc]
theorem diagonalFunctor_naturality (J : SSet.{u}) {C D : SSet.{u}} (p : C ⟶ D) :
    diagonalFunctor J C ≫ (ihom J).map p = p ≫ diagonalFunctor J D := by
  unfold diagonalFunctor
  rw [← curry_natural_right, ← curry_natural_left]
  simp

/-- Precomposing the diagonal functor with any map of indexing shapes `f : J' ⟶ J` yields the
diagonal functor for `J'`. -/
@[reassoc]
theorem diagonalFunctor_comp_pre {J' J : SSet.{u}} (f : J' ⟶ J) (C : SSet.{u}) :
    diagonalFunctor J C ≫ (pre f).app C = diagonalFunctor J' C := by
  apply uncurry_injective
  rw [diagonalFunctor, diagonalFunctor, uncurry_pre_app, uncurry_curry, uncurry_curry,
    whiskerRight_snd]

set_option backward.isDefEq.respectTransparency false in
/-- On vertices, `diagonalFunctor J C` sends `x : C _⦋0⦌` to the constant diagram `SSet.const x`. -/
theorem diagonalFunctor_vertex (J C : SSet.{u}) (x : C _⦋0⦌) :
    functorSimplicialSetVertexEquiv J C ((diagonalFunctor J C).app (op ⦋0⦌) x) =
      SSet.const x := by
  apply (functorSimplicialSetVertexEquiv J C).symm.injective
  rw [Equiv.symm_apply_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have h1 : SSet.yonedaEquiv.symm ((diagonalFunctor J C).app (op ⦋0⦌) x) =
      SSet.const x ≫ diagonalFunctor J C := by
    rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp]
  rw [h1, diagonalFunctor, uncurry_natural_left, uncurry_curry]
  change (J ◁ SSet.const x) ≫ snd J C =
    uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv J C (SSet.const x)))
  have h2 : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv J C (SSet.const x))) =
      fst J Δ[0] ≫ SSet.const x := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      uncurry_functionSpaceDiagramPoint (SSet.const x : J ⟶ C) (Δ[0] : SSet.{u})
  rw [h2, SSet.comp_const]
  have h3 : (J ◁ SSet.const x) ≫ snd J C = snd J Δ[0] ≫ SSet.const x := by simp
  rw [h3, SSet.comp_const]

/-- Evaluation at the unique vertex of `Δ[0]` gives the canonical isomorphism
`Fun(Δ[0], C) ≅ C`, with inverse `diagonalFunctor Δ[0] C`. -/
@[expose]
def pointFunctorIso (C : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj C ≅ C where
  hom := evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) C
  inv := diagonalFunctor (Δ[0] : SSet.{u}) C
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, diagonalFunctor, uncurry_curry]
    have h1 : (Δ[0] ◁ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) C) ≫
        snd (Δ[0] : SSet.{u}) C = snd (Δ[0] : SSet.{u}) _ ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) C := by simp
    rw [h1, ← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev,
      ← Category.assoc]
    have h2 : snd (Δ[0] : SSet.{u}) ((ihom (Δ[0] : SSet.{u})).obj C) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h2, Category.id_comp]
  inv_hom_id := diagonalFunctor_comp_evalAtVertex (Δ[0] : SSet.{u}) C _

/-- The diagonal functor `δ : C ⟶ Fun(J, C)` agrees with precomposition along the terminal map
`J ⟶ Δ[0]` composed with `(pointFunctorIso C).inv`. -/
theorem diagonalFunctor_eq_pre_terminal (J C : SSet.{u}) :
    diagonalFunctor J C =
      (pointFunctorIso C).inv ≫ (pre (stdSimplex.isTerminalObj₀.from J)).app C :=
  (diagonalFunctor_comp_pre (stdSimplex.isTerminalObj₀.from J) C).symm

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.1.2.2 for the diagonal functor (colimits).** For any quasicategory `C` and
any simplicial sets `J`, `K`, the diagonal functor `δ : C ⟶ Fun(J, C)` preserves every colimit
diagram of shape `K`. -/
theorem isColimitDiagram_comp_diagonalFunctor {J K C : SSet.{u}} [C.Quasicategory]
    {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ diagonalFunctor J C) := by
  refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ diagonalFunctor J C) fun j ↦ ?_).2
    fun j ↦ ?_
  · refine ⟨c, ?_, hc⟩
    rw [Category.assoc, Category.assoc, diagonalFunctor_comp_evalAtVertex, Category.comp_id]
  · rw [Category.assoc, diagonalFunctor_comp_evalAtVertex, Category.comp_id]
    exact hc

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.1.2.2 / Corollary 5.1.2.3 for the diagonal functor (limits).** For any
quasicategory `C` and any simplicial sets `J`, `K`, the diagonal functor `δ : C ⟶ Fun(J, C)`
preserves every limit diagram of shape `K`. -/
theorem isLimitDiagram_comp_diagonalFunctor {J K C : SSet.{u}} [C.Quasicategory]
    {c : simplicialLeftCone K ⟶ C} (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ diagonalFunctor J C) := by
  refine (isLimitDiagram_functor_iff (c ≫ diagonalFunctor J C) fun j ↦ ?_).2 fun j ↦ ?_
  · refine ⟨c, ?_, hc⟩
    rw [Category.assoc, Category.assoc, diagonalFunctor_comp_evalAtVertex, Category.comp_id]
  · rw [Category.assoc, diagonalFunctor_comp_evalAtVertex, Category.comp_id]
    exact hc

/-- The diagonal functor `δ : C ⟶ Fun(J, C)` preserves all small colimits (in any smallness
universe). -/
theorem preservesSmallColimits_diagonalFunctor (J C : SSet.{v}) [C.Quasicategory] :
    PreservesSmallColimits.{u} (diagonalFunctor J C) :=
  fun {_} _ _ hc ↦ isColimitDiagram_comp_diagonalFunctor hc

/-- Whenever `C` admits finite limits, the diagonal functor `δ : C ⟶ Fun(J, C)` is left exact. -/
theorem isLeftExact_diagonalFunctor (J C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    IsLeftExact (diagonalFunctor J C) := by
  let : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory J C
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hC (diagonalFunctor J C)).2
    fun _ _ _ hc ↦ isLimitDiagram_comp_diagonalFunctor hc

/-! ### Section 2: Functor categories of adjunctions, localizations, and ∞-topoi -/

/-- The opposite of a functor simplicial set is canonically isomorphic to the functor simplicial
set of the opposites. -/
def functorOpIso (K X : SSet.{u}) :
    ((ihom K).obj X).op ≅ (ihom K.op).obj X.op := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{u} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
      (show opFunctor.{u} ⊣ opFunctor.{u} from opEquivalence.{u}.symm.toAdjunction)
  exact asIso ((expComparison opFunctor.{u} K).app X)

set_option backward.isDefEq.respectTransparency false in
/-- The opposite functor-category comparison commutes with postcomposition. -/
theorem functorOpIso_naturality (K : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    opFunctor.map ((ihom K).map p) ≫ (functorOpIso K Y).hom =
      (functorOpIso K X).hom ≫ (ihom K.op).map (opFunctor.map p) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{u} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
      (show opFunctor.{u} ⊣ opFunctor.{u} from opEquivalence.{u}.symm.toAdjunction)
  exact ((expComparison opFunctor.{u} K).naturality p)

set_option backward.isDefEq.respectTransparency false in
private theorem functorOpIso_evalAtVertex (K X : SSet.{u}) (k : K _⦋0⦌) :
    (functorOpIso K X).hom ≫ evalAtVertex (opObjEquiv.symm k) X.op =
      opFunctor.map (evalAtVertex k X) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{u} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
      (show opFunctor.{u} ⊣ opFunctor.{u} from opEquivalence.{u}.symm.toAdjunction)
  rw [comp_evalAtVertex]
  change lift (SSet.const (opObjEquiv.symm k)) (𝟙 (((ihom K).obj X).op)) ≫
    uncurry ((expComparison opFunctor.{u} K).app X) = opFunctor.map (evalAtVertex k X)
  rw [uncurry_expComparison, ← Category.assoc, ← Category.id_comp (evalAtVertex k X),
    comp_evalAtVertex, uncurry_id_eq_ev, Functor.map_comp]
  congr 1
  apply (cancel_mono (prodComparisonIso opFunctor.{u} K ((ihom K).obj X)).hom).1
  rw [Category.assoc, prodComparisonIso_hom, IsIso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      ← Functor.map_comp, lift_fst]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    rfl
  · simp only [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      ← Functor.map_comp, lift_snd]
    exact (opFunctor.map_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Under the opposite functor-category comparison, the opposite of the diagonal functor is
the diagonal on the opposite indexing shape. -/
theorem functorOpIso_diagonalFunctor (K X : SSet.{u}) :
    opFunctor.map (diagonalFunctor K X) ≫ (functorOpIso K X).hom =
      diagonalFunctor K.op X.op := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{u} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
      (show opFunctor.{u} ⊣ opFunctor.{u} from opEquivalence.{u}.symm.toAdjunction)
  apply uncurry_injective
  rw [uncurry_natural_left]
  change (K.op ◁ opFunctor.map (diagonalFunctor K X)) ≫
    uncurry ((expComparison opFunctor.{u} K).app X) = uncurry (curry (snd K.op X.op))
  rw [uncurry_curry, uncurry_expComparison]
  have h1 : (K.op ◁ opFunctor.map (diagonalFunctor K X)) ≫
      inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K ((ihom K).obj X)) =
      (prodComparisonIso opFunctor.{u} K X).inv ≫
        opFunctor.map (K ◁ diagonalFunctor K X) := by
    apply (cancel_mono (prodComparisonIso opFunctor.{u} K ((ihom K).obj X)).hom).1
    rw [Category.assoc, prodComparisonIso_hom, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc]
    apply (cancel_epi (prodComparisonIso opFunctor.{u} K X).hom).1
    rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst,
        ← Functor.map_comp, whiskerLeft_fst]
    · rw [prodComparisonIso_hom, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, whiskerLeft_snd,
        ← Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp]
      simp [whiskerLeft_snd]
  rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp]
  have h2 : (K ◁ diagonalFunctor K X) ≫ (ihom.ev K).app X = snd K X := by
    rw [← uncurry_eq, diagonalFunctor, uncurry_curry]
  rw [h2, Iso.inv_comp_eq]
  simp [prodComparisonIso_hom]

/-- Postcomposition `(ihom K).map` preserves full faithfulness between quasicategories. -/
theorem isFullyFaithful_ihom_map {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) :
    SimplicialMap.IsFullyFaithful ((ihom K).map i) := by
  let : (fullVertexImage i : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have heq : categoricalEquivalences (toFullVertexImage i) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff i).2 hi).categoricalEquivalences
  have h1 : categoricalEquivalences ((ihom K).map (toFullVertexImage i)) :=
    SSet.categoricalEquivalences.ihom_map heq K
  have hPost : (ihom K).map i = (ihom K).map (toFullVertexImage i) ≫
      (ihom K).map (fullVertexImage i).ι := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [hPost]
  let : IsIso (toFullVertexImage ((ihom K).map (fullVertexImage i).ι)) :=
    isIso_toFullVertexImage_ihom_fullSubcategory K _
  rw [← toFullVertexImage_ι ((ihom K).map (fullVertexImage i).ι)]
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (fullVertexImage i : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullVertexImage ((ihom K).map (fullVertexImage i).ι) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact SimplicialMap.IsFullyFaithful.comp
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1)).1
    (SimplicialMap.IsFullyFaithful.comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso _))).1
      (isFullyFaithful_fullSubcategory_ι _))

/-- Fiber isomorphism for the pulled-back exponential correspondence over `Δ[1]`. -/
private def expCorrespondenceFiberIso {M : SSet.{u}} (p : M ⟶ Δ[1]) (K : SSet.{u}) (i : Fin 2) :
    correspondenceFiber (pullback.snd ((ihom K).map p) (diagonalFunctor K Δ[1])) i ≅
      (ihom K).obj (correspondenceFiber p i) := by
  let q := pullback.snd ((ihom K).map p) (diagonalFunctor K Δ[1])
  let vi : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hcompat : uncurry (pullback.fst q vi ≫ pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1])) ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ vi := by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition,
      ← Category.assoc (pullback.fst q vi), pullback.condition, Category.assoc,
      uncurry_natural_left]
    change (K ◁ (pullback.snd q vi ≫ vi)) ≫ uncurry (curry (snd K Δ[1])) = _
    rw [uncurry_curry]
    have h1 : (K ◁ (pullback.snd q vi ≫ vi)) ≫ snd K Δ[1] = snd K _ ≫ pullback.snd q vi ≫ vi := by
      simp
    rw [h1, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let fwd : correspondenceFiber q i ⟶ (ihom K).obj (correspondenceFiber p i) :=
    curry (pullback.lift
      (uncurry (pullback.fst q vi ≫ pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1])))
      (stdSimplex.isTerminalObj₀.from _) hcompat)
  have hbcompat : (ihom K).map (pullback.fst p vi) ≫ (ihom K).map p =
      (stdSimplex.isTerminalObj₀.from _ ≫ vi) ≫ diagonalFunctor K Δ[1] := by
    rw [← (ihom K).map_comp, pullback.condition, (ihom K).map_comp,
      Category.assoc, ← diagonalFunctor_naturality K vi, ← Category.assoc]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, diagonalFunctor, uncurry_curry]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let bwdTotal : (ihom K).obj (correspondenceFiber p i) ⟶
      pullback ((ihom K).map p) (diagonalFunctor K Δ[1]) :=
    pullback.lift ((ihom K).map (pullback.fst p vi))
      (stdSimplex.isTerminalObj₀.from _ ≫ vi) hbcompat
  let bwd : (ihom K).obj (correspondenceFiber p i) ⟶ correspondenceFiber q i :=
    pullback.lift bwdTotal (stdSimplex.isTerminalObj₀.from _) (by
      change bwdTotal ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ vi
      exact pullback.lift_snd _ _ _)
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply uncurry_injective
        rw [Category.assoc, Category.assoc]
        have hb1 : bwd ≫ pullback.fst q vi ≫ pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1]) =
            (ihom K).map (pullback.fst p vi) := by
          dsimp only [bwd, bwdTotal]
          rw [pullback.lift_fst_assoc, pullback.lift_fst]
        rw [hb1, Category.id_comp, uncurry_natural_right, uncurry_curry, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc]
        have hb2 : bwd ≫ pullback.fst q vi ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ vi := by
          dsimp only [bwd, bwdTotal]
          rw [pullback.lift_fst_assoc, pullback.lift_snd]
        change fwd ≫ bwd ≫ pullback.fst q vi ≫ q = 𝟙 _ ≫ pullback.fst q vi ≫ q
        rw [hb2, Category.id_comp, pullback.condition, ← Category.assoc]
        congr 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply uncurry_injective
    apply pullback.hom_ext
    · rw [uncurry_natural_left]
      dsimp only [fwd]
      rw [uncurry_curry, Category.assoc, pullback.lift_fst, ← uncurry_natural_left]
      have hb1 : bwd ≫ pullback.fst q vi ≫ pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1]) =
          (ihom K).map (pullback.fst p vi) := by
        dsimp only [bwd, bwdTotal]
        rw [pullback.lift_fst_assoc, pullback.lift_fst]
      rw [hb1, ← Category.id_comp ((ihom K).map (pullback.fst p vi)),
        uncurry_natural_right, uncurry_id_eq_ev]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Projection of the inverse of `expCorrespondenceFiberIso` to the total space. -/
private theorem expCorrespondenceFiberIso_inv_fst {M : SSet.{u}} (p : M ⟶ Δ[1]) (K : SSet.{u})
    (i : Fin 2) :
    (expCorrespondenceFiberIso p K i).inv ≫
      pullback.fst (pullback.snd ((ihom K).map p) (diagonalFunctor K Δ[1]))
        (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1]) =
      (ihom K).map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i))) := by
  dsimp only [expCorrespondenceFiberIso]
  rw [pullback.lift_fst_assoc, pullback.lift_fst]
/-- Helper lifting a correspondence cylinder `A ⊗ Δ[1] ⟶ M.total` to the pulled-back exponential
correspondence over `Δ[1]`. -/
private def expCorrespondenceCylinderMap {M A : SSet.{u}} (p : M ⟶ Δ[1]) (K : SSet.{u})
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (hOver : H ≫ p = snd A Δ[1]) :
    ((ihom K).obj A) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback ((ihom K).map p) (diagonalFunctor K Δ[1]) :=
  pullback.lift
    (curry ((α_ K ((ihom K).obj A) Δ[1]).inv ≫ ((ihom.ev K).app A ▷ Δ[1]) ≫ H))
    (snd _ Δ[1])
    (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, Category.assoc, Category.assoc, hOver,
        uncurry_natural_left, diagonalFunctor, uncurry_curry]
      simp)

private theorem expCorrespondenceCylinderMap_face {M A : SSet.{u}} (p : M ⟶ Δ[1]) (K : SSet.{u})
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (hOver : H ≫ p = snd A Δ[1]) (i : Fin 2) :
    IntervalCorrespondence.intervalFace ((ihom K).obj A) i ≫
        expCorrespondenceCylinderMap p K H hOver ≫
        pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1]) =
      (ihom K).map (IntervalCorrespondence.intervalFace A i ≫ H) := by
  rw [expCorrespondenceCylinderMap, pullback.lift_fst]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom K).map _),
    uncurry_natural_right, uncurry_id_eq_ev]
  have hmid : (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj A) i) ≫
      (α_ K ((ihom K).obj A) Δ[1]).inv ≫ ((ihom.ev K).app A ▷ Δ[1]) =
      (ihom.ev K).app A ≫ IntervalCorrespondence.intervalFace A i := by
    apply CartesianMonoidalCategory.hom_ext
    · have hfst : (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj A) i) ≫
          (α_ K ((ihom K).obj A) Δ[1]).inv ≫ fst (K ⊗ ((ihom K).obj A)) Δ[1] =
          𝟙 (K ⊗ ((ihom K).obj A)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      rw [Category.assoc, Category.assoc, whiskerRight_fst, ← Category.assoc _ _ ((ihom.ev K).app A),
        ← Category.assoc _ _ ((ihom.ev K).app A)]
      change (K ◁ IntervalCorrespondence.intervalFace ((ihom K).obj A) i ≫
          (α_ K ((ihom K).obj A) Δ[1]).inv ≫ fst (K ⊗ ((ihom K).obj A)) Δ[1]) ≫
          (ihom.ev K).app A = _
      rw [hfst, Category.id_comp, Category.assoc, IntervalCorrespondence.intervalFace, lift_fst]
      exact (Category.comp_id _).symm
    · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (K ◁ _), hmid, Category.assoc]

private theorem expCorrespondenceCylinderMap_eval {M A : SSet.{u}} (p : M ⟶ Δ[1]) (K : SSet.{u})
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (hOver : H ≫ p = snd A Δ[1])
    (w : ((ihom K).obj A) _⦋0⦌) (k : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge w ≫
        expCorrespondenceCylinderMap p K H hOver ≫
        pullback.fst ((ihom K).map p) (diagonalFunctor K Δ[1]) ≫
        evalAtVertex k M =
      IntervalCorrespondence.intervalEdge ((evalAtVertex k A).app (op ⦋0⦌) w) ≫ H := by
  rw [expCorrespondenceCylinderMap, pullback.lift_fst_assoc, ← Category.assoc, comp_evalAtVertex]
  have h1 : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
      (K ◁ IntervalCorrespondence.intervalEdge w) ≫
      (α_ K ((ihom K).obj A) Δ[1]).inv ≫ ((ihom.ev K).app A ▷ Δ[1]) =
      IntervalCorrespondence.intervalEdge ((evalAtVertex k A).app (op ⦋0⦌) w) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hfst : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
          (K ◁ IntervalCorrespondence.intervalEdge w) ≫
          (α_ K ((ihom K).obj A) Δ[1]).inv ≫ fst (K ⊗ ((ihom K).obj A)) Δ[1] =
          lift (SSet.const k) (SSet.const w) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
      have h2 : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
          (K ◁ IntervalCorrespondence.intervalEdge w) ≫
          (α_ K ((ihom K).obj A) Δ[1]).inv ≫ ((ihom.ev K).app A ▷ Δ[1]) ≫ fst A Δ[1] =
          lift (SSet.const k) (SSet.const w) ≫ (ihom.ev K).app A := by
        rw [whiskerRight_fst, ← Category.assoc _ _ ((ihom.ev K).app A),
          ← Category.assoc _ _ ((ihom.ev K).app A), ← Category.assoc _ _ ((ihom.ev K).app A)]
        change (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
            (K ◁ IntervalCorrespondence.intervalEdge w) ≫
            (α_ K ((ihom K).obj A) Δ[1]).inv ≫ fst (K ⊗ ((ihom K).obj A)) Δ[1]) ≫
            (ihom.ev K).app A = _
        rw [hfst]
      change lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
          (K ◁ IntervalCorrespondence.intervalEdge w) ≫
          (α_ K ((ihom K).obj A) Δ[1]).inv ≫ ((ihom.ev K).app A ▷ Δ[1]) ≫ fst A Δ[1] =
        IntervalCorrespondence.intervalEdge ((evalAtVertex k A).app (op ⦋0⦌) w) ≫ fst A Δ[1]
      rw [h2, IntervalCorrespondence.intervalEdge, lift_fst]
      have hw : (SSet.const w : (Δ[1] : SSet.{u}) ⟶ _) ≫ evalAtVertex k A =
          SSet.const ((evalAtVertex k A).app (op ⦋0⦌) w) := SSet.const_comp w _
      rw [← hw, ← Category.id_comp (evalAtVertex k A), comp_evalAtVertex, uncurry_id_eq_ev,
        ← Category.assoc]
      congr 1
    · simp [IntervalCorrespondence.intervalEdge]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  have h1' : ((lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
        K ◁ IntervalCorrespondence.intervalEdge w) ≫ (α_ K ((ihom K).obj A) Δ[1]).inv) ≫
        (ihom.ev K).app A ▷ Δ[1] =
      IntervalCorrespondence.intervalEdge ((evalAtVertex k A).app (op ⦋0⦌) w) := by
    simpa only [Category.assoc] using h1
  rw [h1']

/-- **Postcomposition preserves adjunctions of ∞-categories.** If `f : C ⟶ D` is left adjoint to
`g : D ⟶ C`, then for every simplicial set `K`, postcomposition `(ihom K).map f` is left adjoint
to `(ihom K).map g`. -/
theorem isQuasicategoryLeftAdjoint_ihom_map {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (K : SSet.{u}) :
    IsQuasicategoryLeftAdjoint ((ihom K).map f) ((ihom K).map g) := by
  obtain ⟨M, ⟨F, hF⟩, ⟨G, hG⟩⟩ := h
  let : C.Quasicategory := M.sourceQuasicategory
  let : D.Quasicategory := M.targetQuasicategory
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : InnerFibration M.projection := M.cartesian.innerFibration
  let pK := pullback.snd ((ihom K).map M.projection) (diagonalFunctor K Δ[1])
  have hCartMap : IsCartesianFibration ((ihom K).map M.projection) :=
    isCartesianFibration_ihom_map M.cartesian K
  have hCart : IsCartesianFibration pK :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCartMap
  have hpbOp : IsPullback
      (opFunctor.map (pullback.fst ((ihom K).map M.projection) (diagonalFunctor K Δ[1])) ≫
        (functorOpIso K M.total).hom)
      (opFunctor.map pK)
      ((ihom K.op).map (opFunctor.map M.projection))
      (diagonalFunctor K.op (Δ[1] : SSet.{u}).op) := by
    let : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
    have hpb0 := (IsPullback.of_hasPullback ((ihom K).map M.projection)
      (diagonalFunctor K Δ[1])).map opFunctor
    refine hpb0.of_iso (Iso.refl _) (functorOpIso K M.total) (Iso.refl _) (functorOpIso K Δ[1])
      (by simp) (by simp [pK]) (functorOpIso_naturality K M.projection)
      (by simpa using functorOpIso_diagonalFunctor K Δ[1])
  have hCocart : IsCocartesianFibration pK :=
    isCartesianFibration_of_isPullback hpbOp (isCartesianFibration_ihom_map M.cocartesian K.op)
  let e0 := expCorrespondenceFiberIso M.projection K 0
  let e1 := expCorrespondenceFiberIso M.projection K 1
  let : (correspondenceFiber M.projection 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (correspondenceFiber M.projection 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : ((ihom K).obj (correspondenceFiber M.projection 0)).Quasicategory :=
    functorSimplicialSet_quasicategory K _
  let : ((ihom K).obj (correspondenceFiber M.projection 1)).Quasicategory :=
    functorSimplicialSet_quasicategory K _
  let MK : QuasicategoryAdjunction ((ihom K).obj C) ((ihom K).obj D) :=
    { total := pullback ((ihom K).map M.projection) (diagonalFunctor K Δ[1])
      projection := pK
      source := (ihom K).map M.source ≫ e0.inv
      target := (ihom K).map M.target ≫ e1.inv
      sourceEquivalence := categoricalEquivalences.comp_mem _ _
        (M.sourceEquivalence.ihom_map K) (categoricalEquivalences.of_isIso e0.inv)
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (M.targetEquivalence.ihom_map K) (categoricalEquivalences.of_isIso e1.inv)
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := hCart
      cocartesian := hCocart }
  have hSrcIncl : MK.toIntervalCorrespondence.sourceInclusion ≫
      pullback.fst ((ihom K).map M.projection) (diagonalFunctor K Δ[1]) =
      (ihom K).map M.toIntervalCorrespondence.sourceInclusion := by
    change ((ihom K).map M.source ≫ e0.inv ≫ pullback.fst _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, expCorrespondenceFiberIso_inv_fst M.projection K 0,
      ← (ihom K).map_comp]
  have hTgtIncl : MK.toIntervalCorrespondence.targetInclusion ≫
      pullback.fst ((ihom K).map M.projection) (diagonalFunctor K Δ[1]) =
      (ihom K).map M.toIntervalCorrespondence.targetInclusion := by
    change ((ihom K).map M.target ≫ e1.inv ≫ pullback.fst _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, expCorrespondenceFiberIso_inv_fst M.projection K 1,
      ← (ihom K).map_comp]
  have hSrcProj : MK.toIntervalCorrespondence.sourceInclusion ≫ pK =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    change (MK.source ≫ pullback.fst _ _) ≫ pK = _
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  have hTgtProj : MK.toIntervalCorrespondence.targetInclusion ≫ pK =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    change (MK.target ≫ pullback.fst _ _) ≫ pK = _
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  refine ⟨MK, ?_, ?_⟩
  · let Ftot := expCorrespondenceCylinderMap M.projection K F.hom F.over
    refine ⟨⟨Ftot, pullback.lift_snd _ _ _, ?_, ?_⟩, fun w ↦ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, expCorrespondenceCylinderMap_face, F.atSource, hSrcIncl]
      · change IntervalCorrespondence.intervalFace _ 0 ≫ Ftot ≫ pK =
          MK.toIntervalCorrespondence.sourceInclusion ≫ pK
        rw [hSrcProj]
        simp [Ftot, expCorrespondenceCylinderMap, pK, IntervalCorrespondence.intervalFace]
    · apply pullback.hom_ext
      · rw [Category.assoc, expCorrespondenceCylinderMap_face, F.atTarget, Category.assoc, hTgtIncl,
          ← (ihom K).map_comp]
      · change IntervalCorrespondence.intervalFace _ 1 ≫ Ftot ≫ pK =
          ((ihom K).map f ≫ MK.toIntervalCorrespondence.targetInclusion) ≫ pK
        rw [Category.assoc, hTgtProj, SSet.comp_const]
        simp [Ftot, expCorrespondenceCylinderMap, pK, IntervalCorrespondence.intervalFace]
    · change IsCocartesianEdge pK (IntervalCorrespondence.intervalEdge w ≫ Ftot)
      rw [isCocartesianEdge_iff_shared,
        LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
        ← isCartesianEdge_iff_shared]
      have hCartOp := isCartesianFibration_ihom_map M.cocartesian K.op
      rw [hCartOp.isCartesianEdge_iff_of_isPullback hpbOp]
      rw [isCartesianEdge_ihom_map_iff M.cocartesian K.op]
      intro kOp
      obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective kOp
      rw [Category.assoc, Category.assoc, functorOpIso_evalAtVertex,
        ← Category.assoc _ (opFunctor.map _),
        ← LeanFormalizations.Quasicategories.opEdgeMap_comp,
        ← LeanFormalizations.Quasicategories.opEdgeMap_comp]
      rw [Category.assoc, Category.assoc, expCorrespondenceCylinderMap_eval,
        isCartesianEdge_iff_shared,
        ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
        ← isCocartesianEdge_iff_shared]
      exact hF _
  · let Gtot := expCorrespondenceCylinderMap M.projection K G.hom G.over
    refine ⟨⟨Gtot, pullback.lift_snd _ _ _, ?_, ?_⟩, fun w ↦ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, expCorrespondenceCylinderMap_face, G.atSource, Category.assoc, hSrcIncl,
          ← (ihom K).map_comp]
      · change IntervalCorrespondence.intervalFace _ 0 ≫ Gtot ≫ pK =
          ((ihom K).map g ≫ MK.toIntervalCorrespondence.sourceInclusion) ≫ pK
        rw [Category.assoc, hSrcProj, SSet.comp_const]
        simp [Gtot, expCorrespondenceCylinderMap, pK, IntervalCorrespondence.intervalFace]
    · apply pullback.hom_ext
      · rw [Category.assoc, expCorrespondenceCylinderMap_face, G.atTarget, hTgtIncl]
      · change IntervalCorrespondence.intervalFace _ 1 ≫ Gtot ≫ pK =
          MK.toIntervalCorrespondence.targetInclusion ≫ pK
        rw [hTgtProj]
        simp [Gtot, expCorrespondenceCylinderMap, pK, IntervalCorrespondence.intervalFace]
    · rw [hCartMap.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _)]
      rw [isCartesianEdge_ihom_map_iff M.cartesian K]
      intro k
      rw [Category.assoc, Category.assoc, expCorrespondenceCylinderMap_eval]
      exact hG _

/-- Functor quasicategories inherit finite limits from their target. -/
theorem admitsFiniteColimits_op_ihom (K C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    AdmitsFiniteColimits ((ihom K).obj C).op := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun L _ p ↦ ?_
  have hEval (k : K _⦋0⦌) : ∃ c : simplicialLeftCone L ⟶ C,
      simplicialLeftConeDiagram.app L ≫ c = p ≫ evalAtVertex k C ∧ IsLimitDiagram c := by
    obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) L
      (p ≫ evalAtVertex k C)
    exact ⟨(simplicialOvercategoryVertexEquiv _ v).val,
      (simplicialOvercategoryVertexEquiv _ v).property,
      (isInfinityLimit_iff_isLimitDiagram _ _).1 hv⟩
  obtain ⟨c, hc, hlim⟩ := exists_pointwiseLimitDiagram p hEval
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hlim.1

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition `(ihom K).map` preserves left exactness when the source admits finite limits. -/
theorem isLeftExact_ihom_map {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {F : C ⟶ D} (hF : IsLeftExact F) :
    IsLeftExact ((ihom K).map F) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_ihom K C hC) _).2
    fun L _ q hq ↦ ?_
  have hFpres : ∀ {L' : SSet.{u}} [L'.Finite] (c : simplicialLeftCone L' ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F) :=
    fun {L'} _ c hc ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hC F).1 hF L' c hc
  have hC_eval (k : K _⦋0⦌) : ∃ c' : simplicialLeftCone L ⟶ C,
      simplicialLeftConeDiagram.app L ≫ c' =
        (simplicialLeftConeDiagram.app L ≫ q) ≫ evalAtVertex k C ∧ IsLimitDiagram c' := by
    obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) L
      ((simplicialLeftConeDiagram.app L ≫ q) ≫ evalAtVertex k C)
    exact ⟨(simplicialOvercategoryVertexEquiv _ v).val,
      (simplicialOvercategoryVertexEquiv _ v).property,
      (isInfinityLimit_iff_isLimitDiagram _ _).1 hv⟩
  have hq_eval (k : K _⦋0⦌) : IsLimitDiagram (q ≫ evalAtVertex k C) :=
    (isLimitDiagram_functor_iff q hC_eval).1 hq k
  refine (isLimitDiagram_functor_iff (q ≫ (ihom K).map F) fun k ↦ ?_).2 fun k ↦ ?_
  · refine ⟨(q ≫ evalAtVertex k C) ≫ F, ?_, hFpres _ (hq_eval k)⟩
    have hNat := ihom_map_comp_evalAtVertex k F
    rw [Category.assoc, Category.assoc, Category.assoc, hNat]
  · have hNat := ihom_map_comp_evalAtVertex k F
    rw [Category.assoc, hNat, ← Category.assoc]
    exact hFpres _ (hq_eval k)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition `(ihom K).map` preserves `κ`-continuity of size `u`. -/
theorem isKappaContinuousOfSize_ihom_map {K C D : SSet.{v}} {F : C ⟶ D} {κ : Cardinal.{u}}
    (hF : IsKappaContinuousOfSize F κ) :
    IsKappaContinuousOfSize ((ihom K).map F) κ where
  sourceQuasicategory := by
    have := hF.sourceQuasicategory
    exact functorSimplicialSet_quasicategory K C
  targetQuasicategory := by
    have := hF.targetQuasicategory
    exact functorSimplicialSet_quasicategory K D
  isRegular := hF.isRegular
  exists_colimit {L} _ hL d := by
    have := hF.sourceQuasicategory
    exact exists_colimitDiagram_functorSimplicialSet d fun k ↦
      hF.exists_colimit hL (d ≫ evalAtVertex k C)
  preserves_colimit {L} _ hL c hc := by
    have := hF.sourceQuasicategory
    have := hF.targetQuasicategory
    have hc_eval (k : K _⦋0⦌) : IsColimitDiagram (c ≫ evalAtVertex k C) :=
      (isColimitDiagram_functorSimplicialSet_iff c fun k' ↦
        hF.exists_colimit hL ((simplicialRightConeDiagram.app L ≫ c) ≫ evalAtVertex k' C)).1 hc k
    refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ (ihom K).map F) fun k ↦ ?_).2
      fun k ↦ ?_
    · refine ⟨(c ≫ evalAtVertex k C) ≫ F, ?_, hF.preserves_colimit hL _ (hc_eval k)⟩
      have hNat := ihom_map_comp_evalAtVertex k F
      rw [Category.assoc, Category.assoc, Category.assoc, hNat]
    · have hNat := ihom_map_comp_evalAtVertex k F
      rw [Category.assoc, hNat, ← Category.assoc]
      exact hF.preserves_colimit hL _ (hc_eval k)

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by an isomorphism preserves `IsKappaContinuousOfSize`. -/
private theorem isKappaContinuousOfSize_conj_iso {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {F : D ⟶ D} {κ : Cardinal.{u}} (h : IsKappaContinuousOfSize F κ)
    (e : C ≅ D) :
    IsKappaContinuousOfSize (e.hom ≫ F ≫ e.inv) κ where
  sourceQuasicategory := inferInstance
  targetQuasicategory := inferInstance
  isRegular := h.isRegular
  exists_colimit {K} _ hK d := by
    obtain ⟨c, hc, hc'⟩ := h.exists_colimit hK (d ≫ e.hom)
    refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 hc'⟩
    rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  preserves_colimit {K} _ hK c hc := by
    have hAssoc : c ≫ e.hom ≫ F ≫ e.inv = ((c ≫ e.hom) ≫ F) ≫ e.inv := by simp [Category.assoc]
    rw [hAssoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 (h.preserves_colimit hK _
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso e.hom) _).2 hc))

/-- Cartesian-closed currying isomorphism `Fun(A × B, C) ≅ Fun(A, Fun(B, C))`. -/
private def expCurryingIso (A B C : SSet.{u}) :
    (ihom (A ⊗ B)).obj C ≅ (ihom A).obj ((ihom B).obj C) := by
  let Φ (T : SSet.{u}) : (B ⊗ (A ⊗ T)) ≅ ((A ⊗ B) ⊗ T) :=
    (α_ B A T).symm ≪≫ ((β_ B A) ⊗ᵢ Iso.refl T)
  have hΦ {T U : SSet.{u}} (k : T ⟶ U) :
      (B ◁ (A ◁ k)) ≫ (Φ U).hom = (Φ T).hom ≫ ((A ⊗ B) ◁ k) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [Φ]
    · simp [Φ]
  let equiv (T : SSet.{u}) : (T ⟶ (ihom (A ⊗ B)).obj C) ≃ (T ⟶ (ihom A).obj ((ihom B).obj C)) :=
    { toFun := fun f ↦ curry (curry ((Φ T).hom ≫ uncurry f))
      invFun := fun g ↦ curry ((Φ T).inv ≫ uncurry (uncurry g))
      left_inv := fun f ↦ by
        apply uncurry_injective
        rw [uncurry_curry, uncurry_curry, uncurry_curry, Iso.inv_hom_id_assoc]
      right_inv := fun g ↦ by
        apply uncurry_injective; apply uncurry_injective
        rw [uncurry_curry, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc] }
  have hNat {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ (ihom (A ⊗ B)).obj C) :
      equiv T (k ≫ f) = k ≫ equiv U f := by
    apply uncurry_injective; apply uncurry_injective
    change uncurry (uncurry (curry (curry ((Φ T).hom ≫ uncurry (k ≫ f))))) =
      uncurry (uncurry (k ≫ curry (curry ((Φ U).hom ≫ uncurry f))))
    rw [uncurry_curry, uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
      uncurry_natural_left, uncurry_curry, ← Category.assoc, ← hΦ, Category.assoc]
  refine ⟨equiv _ (𝟙 _), (equiv _).symm (𝟙 _), ?_, ?_⟩
  · apply (equiv _).injective
    rw [hNat, (equiv _).apply_symm_apply, Category.comp_id]
  · rw [← hNat, Category.comp_id, (equiv _).apply_symm_apply]

/-- Transport of `Quasicategory` along an isomorphism of simplicial sets. -/
private theorem quasicategory_of_iso' {A B : SSet.{u}} (e : A ≅ B) [B.Quasicategory] :
    A.Quasicategory := by
  let : InnerFibration e.hom := (SSet.innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

/-- Product of two quasicategories is a quasicategory. -/
private theorem quasicategory_tensor (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory := by
  have hA : innerFibrations (terminal.from A) :=
    (SSet.innerFibration_iff _).1
      ((quasicategory_iff_of_isTerminal (terminal.from A) terminalIsTerminal).1 inferInstance)
  have hSnd : innerFibrations (snd A B) := by
    have hpb : IsPullback (fst A B) (snd A B) (terminal.from A) (terminal.from B) :=
      { w := terminal.hom_ext _ _
        isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst s.snd)
          (fun _ ↦ lift_fst _ _) (fun _ ↦ lift_snd _ _)
          (fun _ _ hm₁ hm₂ ↦ CartesianMonoidalCategory.hom_ext _ _ hm₁ hm₂)⟩ }
    exact innerFibrations.of_isPullback hpb hA
  let : InnerFibration (snd A B) := (SSet.innerFibration_iff _).2 hSnd
  exact quasicategory_of_innerFibration (snd A B)

/-- Canonical isomorphism `𝒫(Jᵒᵖ × C) ≅ Fun(ulift(J), 𝒫(C))` for `J, C : SSet.{u}`. -/
private def presheavesProdOpIso (J C : SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} (J.op ⊗ C) ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj J)).obj
        (PresheafAmbient.presheaves.{u, u + 1} C) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let eOp : (J.op ⊗ C).op ≅ J ⊗ C.op :=
    (prodComparisonIso opFunctor J.op C).symm ≪≫
      ((opEquivalence.unitIso.app J).symm ⊗ᵢ Iso.refl C.op)
  let eU : U.obj (J.op ⊗ C).op ≅ U.obj J ⊗ U.obj C.op :=
    U.mapIso eOp ≪≫ prodComparisonIso U J C.op
  let ePre : printedPresheaves (J.op ⊗ C) ≅ (ihom (U.obj J ⊗ U.obj C.op)).obj spaces.{u} :=
    { hom := (pre eU.inv).app spaces.{u}
      inv := (pre eU.hom).app spaces.{u}
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eU.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eU.inv_hom_id, pre_id]; rfl }
  exact uliftFunctorSelfIso.{u + 1} (printedPresheaves (J.op ⊗ C)) ≪≫
    ePre ≪≫
    expCurryingIso (U.obj J) (U.obj C.op) spaces.{u} ≪≫
    (ihom (U.obj J)).mapIso (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm

/-- **Functor ∞-topoi (lifted small index).** If `X` is an ∞-topos and `J₀ : SSet.{u}` is a small
quasicategory, then `Fun(ulift(J₀), X)` is an ∞-topos. -/
theorem isInfinityTopos_functorSimplicialSet_ulift {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (J₀ : SSet.{u}) [J₀.Quasicategory] :
    IsInfinityTopos.{u, u + 1} ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj J₀)).obj X) := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩ := hX
  let U := SSet.uliftFunctor.{u + 1, u}
  let : C.Quasicategory := hC
  let : J₀.op.Quasicategory := quasicategory_op
  let : (J₀.op ⊗ C).Quasicategory := quasicategory_tensor J₀.op C
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  let : P.Quasicategory := hAdj.choose.sourceQuasicategory
  let : X.Quasicategory := hAdj.choose.targetQuasicategory
  let : ((ihom (U.obj J₀)).obj P).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj J₀)).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let e : PresheafAmbient.presheaves.{u, u + 1} (J₀.op ⊗ C) ≅ (ihom (U.obj J₀)).obj P :=
    presheavesProdOpIso J₀ C
  let : (PresheafAmbient.presheaves.{u, u + 1} (J₀.op ⊗ C)).Quasicategory :=
    quasicategory_of_iso' e
  have hPfin : AdmitsFiniteColimits P.op := PresheafAmbient.admitsFiniteColimits_op_presheaves C
  refine ⟨J₀.op ⊗ C, inferInstance, e.hom ≫ (ihom (U.obj J₀)).map L,
    (ihom (U.obj J₀)).map R ≫ e.inv, ?_, ?_, ?_, κ, ?_⟩
  · exact (isQuasicategoryLeftAdjoint_ihom_map hAdj (U.obj J₀)).of_endpointIso e (Iso.refl _)
      (by simp) (by simp)
  · exact SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_ihom_map hR)
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · exact (isLeftExact_of_isIso e.hom).comp (isLeftExact_ihom_map hPfin hL)
  · have hEq : (e.hom ≫ (ihom (U.obj J₀)).map L) ≫ ((ihom (U.obj J₀)).map R ≫ e.inv) =
        e.hom ≫ (ihom (U.obj J₀)).map (L ≫ R) ≫ e.inv := by
      simp [Category.assoc]
    rw [hEq]
    exact isKappaContinuousOfSize_conj_iso (isKappaContinuousOfSize_ihom_map hκ) e

/-- **Functor ∞-topoi (general `u`-small index).** If `X` is an ∞-topos and `J : SSet.{u + 1}` is
any `u`-small quasicategory, then `Fun(J, X)` is an ∞-topos. -/
theorem isInfinityTopos_functorSimplicialSet {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J]
    [J.Quasicategory] :
    IsInfinityTopos.{u, u + 1} ((ihom J).obj X) := by
  let eJ : (SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u, u + 1} J) ≅ J :=
    IndAmbient.shrinkLiftIso.{u, u + 1} J
  let J₀ : SSet.{u} := FunctorToTypes.shrink.{u, u + 1} J
  have : J₀.Quasicategory := (quasicategory_ulift_iff J₀).1
    (quasicategory_of_iso' eJ)
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let eFun : (ihom ((SSet.uliftFunctor.{u + 1, u}).obj J₀)).obj X ≅ (ihom J).obj X :=
    { hom := (pre eJ.inv).app X
      inv := (pre eJ.hom).app X
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eJ.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eJ.inv_hom_id, pre_id]; rfl }
  exact (isInfinityTopos_functorSimplicialSet_ulift hX J₀).of_iso eFun.symm

/-- Every geometric morphism `p_* : X ⟶ Y` of ∞-topoi induces a geometric morphism
`p_*^J : Fun(J, X) ⟶ Fun(J, Y)` for every small quasicategory `J`. -/
@[expose]
def functorGeometricMorphism {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] :
    GeometricMorphism.{u, u + 1} ((ihom J).obj X) ((ihom J).obj Y) where
  sourceTopos := isInfinityTopos_functorSimplicialSet p.sourceTopos J
  targetTopos := isInfinityTopos_functorSimplicialSet p.targetTopos J
  pushforward := (ihom J).map p.pushforward
  inverseImage := (ihom J).map p.inverseImage
  adjunction := isQuasicategoryLeftAdjoint_ihom_map p.adjunction J
  leftExact := by
    let : X.Quasicategory := p.sourceTopos.quasicategory
    let : Y.Quasicategory := p.targetTopos.quasicategory
    exact isLeftExact_ihom_map p.targetTopos.admitsFiniteColimits_op p.leftExact

/-! ### Section 3: Left and right adjoints `δ_! ⊣ δ ⊣ δ_*` to the diagonal functor -/

set_option backward.isDefEq.respectTransparency false in
/-- **Left Kan extension adjunction for any target admitting small colimits.** For any morphism
`f : A₀ ⟶ B₀` of `u`-small simplicial sets and any quasicategory `C : SSet.{u + 1}` admitting
`u`-small colimits, precomposition `(pre (ulift(f))).app C : Fun(ulift(B₀), C) ⟶ Fun(ulift(A₀), C)`
admits a left adjoint (HTT Proposition 4.3.3.7). -/
theorem exists_leftAdjoint_pre_ulift {A₀ B₀ : SSet.{u}} (f : A₀ ⟶ B₀)
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C) :
    ∃ L : (ihom ((SSet.uliftFunctor.{u + 1, u}).obj A₀)).obj C ⟶
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj B₀)).obj C,
      IsQuasicategoryLeftAdjoint L ((pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app C) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let δ : U.obj A₀ ⟶ U.obj B₀ := U.map f
  let fact := MorphismProperty.factorizationData innerAnodyneExtensions.{u} innerFibrations.{u}
    (LeftExtensionCylinder.projection f)
  let Q₀ : SSet.{u} := fact.Z
  let k₀ : LeftExtensionCylinder f ⟶ Q₀ := fact.i
  let p₀ : Q₀ ⟶ Δ[1] := fact.p
  have hk₀ : innerAnodyneExtensions k₀ := fact.hi
  have hp₀ : innerFibrations p₀ := fact.hp
  have hfac₀ : k₀ ≫ p₀ = LeftExtensionCylinder.projection f := fact.fac
  let : InnerFibration p₀ := (SSet.innerFibration_iff p₀).2 hp₀
  let : Q₀.Quasicategory := SSet.quasicategory_of_innerFibration p₀
  let Q : SSet.{u + 1} := U.obj Q₀
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : FunctorToTypes.Small.{u} Q := fun d ↦ Small.mk' (Equiv.ulift.{u + 1, u} (α := Q₀.obj d))
  let p : Q ⟶ Δ[1] := U.map p₀ ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom
  let k : LeftExtensionCylinder δ ⟶ Q := (uliftLeftExtensionCylinderIso f).hom ≫ U.map k₀
  have hi : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso _)
      (innerAnodyneExtensions_ulift hk₀)
  have hk : k ≫ p = LeftExtensionCylinder.projection δ := by
    dsimp only [k, p]
    rw [Category.assoc, ← Category.assoc (U.map k₀), ← U.map_comp, hfac₀]
    exact uliftLeftExtensionCylinderIso_projection f
  let P := LeftKanExtension.zeroVertices p
  let j := (fullSubcategory Q P).ι
  let fTerm := terminal.from C
  let GTerm := terminal.from Q
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hCatFib : SSet.categoricalFibrations fTerm :=
    (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  have hHasExt : PointwiseKanExtension.HasPointwiseExtensions P fTerm GTerm := by
    intro F₀ hF₀
    apply (PointwiseKanExtension.exists_pointwiseRelativeLeftKanExtension_iff P F₀ fTerm GTerm
      hCatFib hF₀).2
    intro x
    let : FunctorToTypes.Small.{u} (PointwiseKanExtension.commaLink P x) :=
      PointwiseKanExtension.small_commaLink P x
    obtain ⟨c, hcBase, hcColim⟩ := hC (K := PointwiseKanExtension.commaLink P x)
      (pullback.snd (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x)) j ≫ F₀)
    refine ⟨c, hcBase, terminal.hom_ext _ _, ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
    exact hcColim
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) (j ≫ GTerm)
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) GTerm
  let r := sectionSpaceRestriction j fTerm GTerm
  let q := e₀.hom ≫ (pre (LeftKanExtension.sourceComparison k hk)).app C
  let X := PointwiseKanExtension.pointwiseExtensions P fTerm GTerm
  let m := X.ι ≫ r
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (LeftKanExtension.trivial_of_innerAnodyne_pre
        (LeftKanExtension.innerAnodyne_sourceComparison k hk hi))
  have hm : trivialKanFibrations m := by
    change trivialKanFibrations ((PointwiseKanExtension.pointwiseExtensions P fTerm GTerm).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι fTerm GTerm)
    rw [← PointwiseKanExtension.pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _
      (PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction P fTerm GTerm hCatFib)
      (trivialKanFibrations.of_isIso (PointwiseKanExtension.commaColimitDiagramsIso P fTerm GTerm hHasExt).hom)
  have hmq : trivialKanFibrations (m ≫ q) := trivialKanFibrations.comp_mem _ _ hm hq
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (m ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp (m ≫ q) at hmq
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let l : (ihom (U.obj A₀)).obj C ⟶ LeftKanExtension.zeroFiberLeftKanDiagrams p C :=
    Subcomplex.lift (s ≫ X.ι ≫ e.hom) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let w := (s ≫ X.ι).app (op ⦋0⦌) v
      have hw : PointwiseKanExtension.pointwiseExtensionObjects P fTerm GTerm
          (SSet.HomotopyCategory.mk w) :=
        (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) v).property
      have hev : SSet.functionSpaceVertexEquiv Q C
          (PointwiseKanExtension.strictSectionVertexEquiv fTerm GTerm w).val =
          (s ≫ X.ι ≫ e.hom).app (op ⦋0⦌) v :=
        PointwiseKanExtension.strictSectionVertex_projection fTerm GTerm w
      change LeftKanExtension.IsLeftKanFromZeroFiber p
        ((SSet.functionSpaceVertexEquiv Q C).symm ((s ≫ X.ι ≫ e.hom).app (op ⦋0⦌) v))
      rw [← hev, Equiv.symm_apply_apply]
      exact (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p _).2 hw)
  have hl : l ≫ LeftKanExtension.diagramRestriction p C k = 𝟙 _ := by
    have hr : r ≫ e₀.hom = e.hom ≫ (pre j).app C :=
      FullInclusionKanExtension.terminalSectionSpaceIso_restriction j GTerm
    have hquot : r ≫ q = (e.hom ≫ (pre k).app C) ≫
        (pre (LeftExtensionCylinder.sourceIn δ)).app C := by
      dsimp only [q]
      rw [← Category.assoc, hr, Category.assoc, Category.assoc, ← NatTrans.comp_app, ← pre_map,
        LeftKanExtension.sourceComparison_ι, pre_map, NatTrans.comp_app]
    dsimp only [LeftKanExtension.diagramRestriction, LeftKanExtension.cylinderFamily]
    rw [← Category.assoc l, ← Category.assoc l, Subcomplex.lift_ι]
    calc
      ((s ≫ X.ι ≫ e.hom) ≫ (pre k).app C) ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app C
        = s ≫ X.ι ≫ (e.hom ≫ (pre k).app C) ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app C := by
            simp [Category.assoc]
      _ = s ≫ X.ι ≫ r ≫ q := by rw [← hquot]
      _ = s ≫ (m ≫ q) := by simp [m, Category.assoc]
      _ = 𝟙 _ := hs
  exact ⟨(l ≫ LeftKanExtension.cylinderFamily p C k) ≫
      (pre (LeftExtensionCylinder.targetIn δ)).app C,
    LeftKanExtension.leftKanExtension_isLeftAdjoint hi hk l hl⟩

/-- **Existence of left adjoint `δ_!` (colimit functor) to `δ : C ⟶ Fun(J, C)`.** Whenever `C` is
a quasicategory admitting `u`-small colimits (in particular any ∞-topos) and `J` is `u`-small,
`diagonalFunctor J C` admits a left adjoint `δ_! : Fun(J, C) ⟶ C`. -/
theorem exists_leftAdjoint_diagonalFunctor (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J]
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C) :
    ∃ δL : (ihom J).obj C ⟶ C, IsQuasicategoryLeftAdjoint δL (diagonalFunctor J C) := by
  let J₀ : SSet.{u} := FunctorToTypes.shrink.{u, u + 1} J
  let eJ : (SSet.uliftFunctor.{u + 1, u}).obj J₀ ≅ J := IndAmbient.shrinkLiftIso.{u, u + 1} J
  let e0 : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u + 1}) :=
    uliftStdIso.{u, u + 1} ⦋0⦌
  obtain ⟨L, hL⟩ := exists_leftAdjoint_pre_ulift (stdSimplex.isTerminalObj₀.from J₀) hC
  let eSrc : (ihom J).obj C ≅ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj J₀)).obj C :=
    { hom := (pre eJ.hom).app C
      inv := (pre eJ.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, eJ.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, eJ.hom_inv_id, pre_id]; rfl }
  let eTgt : C ≅ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))).obj C :=
    (pointFunctorIso C).symm ≪≫
    { hom := (pre e0.hom).app C
      inv := (pre e0.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e0.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e0.hom_inv_id, pre_id]; rfl }
  refine ⟨eSrc.hom ≫ L ≫ eTgt.inv, hL.of_endpointIso eSrc eTgt (by simp) ?_⟩
  change (pointFunctorIso C).inv ≫ (pre e0.hom).app C ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from J₀))).app C =
    diagonalFunctor J C ≫ (pre eJ.hom).app C
  rw [← NatTrans.comp_app, ← pre_map, diagonalFunctor_eq_pre_terminal J C, Category.assoc,
    ← NatTrans.comp_app, ← pre_map]
  have ht : (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from J₀) ≫ e0.hom =
      eJ.hom ≫ stdSimplex.isTerminalObj₀.from J :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [ht]

/-- **Existence of right adjoint `δ_*` (limit functor) to `δ : X ⟶ Fun(J, X)` for any ∞-topos.**
By HTT Proposition 5.1.2.2, `diagonalFunctor J X` preserves all small colimits, and `Fun(J, X)` is
an ∞-topos, so the adjoint functor theorem for ∞-topoi (`IsInfinityTopos.exists_rightAdjoint`)
supplies a right adjoint `δ_* : Fun(J, X) ⟶ X`. -/
theorem exists_rightAdjoint_diagonalFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J]
    [J.Quasicategory] :
    ∃ δR : (ihom J).obj X ⟶ X, IsQuasicategoryLeftAdjoint (diagonalFunctor J X) δR := by
  let : X.Quasicategory := hX.quasicategory
  exact IsInfinityTopos.exists_rightAdjoint hX (isInfinityTopos_functorSimplicialSet hX J)
    (preservesSmallColimits_diagonalFunctor.{u} J X)

/-! ### Section 3b: Identification of `colimitFunctorFromSection` and explicit homotopy adjunction -/

set_option backward.isDefEq.respectTransparency false in
/-- The canonical natural-transformation edge `F ⟶ δ(colim q)` in `Fun(J, C)` associated to any
cocone `q : J▹ ⟶ C`, with exact endpoints `functionSpaceVertexEquiv J C (colimitConeDiagram q)`
and `(diagonalFunctor J C)(colimitConeApex q)`. -/
private def colimitConeNatTransEdge {J C : SSet.{u}} (q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ C) :
    ((ihom J).obj C).Edge
      (SSet.functionSpaceVertexEquiv J C (colimitConeDiagram q))
      ((diagonalFunctor J C).app (op ⦋0⦌) (colimitConeApex q)) where
  edge := SSet.yonedaEquiv (colimitConeNaturalTransformation q)
  src_eq := by
    have h := (colimitConeNaturalTransformation_endpoints q).1
    have h' := congrArg SSet.yonedaEquiv h
    have h0 : SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        colimitConeNaturalTransformation q) =
        ((ihom J).obj C).δ 1 (SSet.yonedaEquiv (colimitConeNaturalTransformation q)) := by
      rw [← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp]
    rw [h0, SSet.yonedaEquiv_const] at h'
    exact h'
  tgt_eq := by
    have h := (colimitConeNaturalTransformation_endpoints q).2
    have h' := congrArg SSet.yonedaEquiv h
    have h0 : SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        colimitConeNaturalTransformation q) =
        ((ihom J).obj C).δ 0 (SSet.yonedaEquiv (colimitConeNaturalTransformation q)) := by
      rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp]
    have hdiag : SSet.functionSpaceVertexEquiv J C (SSet.const (colimitConeApex q)) =
        (diagonalFunctor J C).app (op ⦋0⦌) (colimitConeApex q) := by
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← diagonalFunctor_vertex J C (colimitConeApex q), Equiv.symm_apply_apply]
    rw [h0, SSet.yonedaEquiv_const, hdiag] at h'
    exact h'

/-- Alias of `colimitFunctorFromSection s` typed directly on `(ihom J).obj C` so all homotopy
and adjunction constructions avoid mixing `functorSimplicialSet J C` with `(ihom J).obj C`. -/
private def colimitFunctorIhom {J C : SSet.{u}}
    (s : functorSimplicialSet J C ⟶ (colimitDiagrams J C : SSet.{u})) :
    ((ihom J).obj C) ⟶ C :=
  colimitFunctorFromSection s

/-- The simplicial homotopy `η : 𝟙 Fun(J, C) ⟹ colimitFunctorIhom s ≫ δ` built directly
from a section `s` of `colimitDiagramRestriction J C`. -/
private def colimitSectionUnit {J C : SSet.{u}}
    (s : functorSimplicialSet J C ⟶ (colimitDiagrams J C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction J C = 𝟙 (functorSimplicialSet J C)) :
    AdjunctionUnitTransformation (colimitFunctorIhom s) (diagonalFunctor J C) := by
  let s' : ((ihom J).obj C) ⟶ (colimitDiagrams J C : SSet.{u}) := s
  let ιC : (colimitDiagrams J C : SSet.{u}) ⟶ ((ihom (simplicialJoin J (Δ[0] : SSet.{u}))).obj C) :=
    (colimitDiagrams J C).ι
  let r : (colimitDiagrams J C : SSet.{u}) ⟶ ((ihom J).obj C) := colimitDiagramRestriction J C
  have hr : r = ιC ≫ (pre (simplicialJoinInl J (Δ[0] : SSet.{u}))).app C :=
    colimitDiagramRestriction_eq
  have hs' : s' ≫ r = 𝟙 ((ihom J).obj C) := hs
  let H : ((ihom J).obj C) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom J).obj C :=
    curry (lift (lift (fst J _) (snd J _ ≫ snd _ Δ[1]) ≫ coneEdgeShape J)
      (snd J _ ≫ fst _ Δ[1] ≫ s' ≫ ιC) ≫
      (ihom.ev (simplicialJoin J (Δ[0] : SSet.{u}))).app C)
  have h0 : SSet.ι₀ ≫ H = 𝟙 ((ihom J).obj C) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hl : (J ◁ SSet.ι₀) ≫ lift (lift (fst J _) (snd J _ ≫ snd _ Δ[1]) ≫ coneEdgeShape J)
        (snd J _ ≫ fst _ Δ[1] ≫ s' ≫ ιC) =
        (simplicialJoinInl J Δ[0] ⊗ₘ (s' ≫ ιC)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.ι₀]
        have hpt : (J ◁ lift (𝟙 ((ihom J).obj C)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
            lift (fst J _) (snd J _ ≫ snd _ Δ[1]) = fst J _ ≫ pointInProduct J 0 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.comp_const]
        rw [← Category.assoc _ _ (coneEdgeShape J), hpt, Category.assoc,
          pointInProduct_zero_coneEdgeShape]
        simp
      · simp [SSet.ι₀]
    rw [← Category.assoc, hl]
    have hpre : (simplicialJoinInl J Δ[0] ⊗ₘ (s' ≫ ιC)) ≫
        (ihom.ev (simplicialJoin J Δ[0])).app C = uncurry (s' ≫ r) := by
      rw [hr, ← Category.assoc, uncurry_pre_app, tensorHom_def, Category.assoc, ← uncurry_eq]
    rw [hpre, hs']
  have h1 : SSet.ι₁ ≫ H = colimitFunctorIhom s ≫ diagonalFunctor J C := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, diagonalFunctor, uncurry_curry]
    let apex : (simplicialJoin J (Δ[0] : SSet.{u})) _⦋0⦌ := coneApex J
    have hl : (J ◁ SSet.ι₁) ≫ lift (lift (fst J _) (snd J _ ≫ snd _ Δ[1]) ≫ coneEdgeShape J)
        (snd J _ ≫ fst _ Δ[1] ≫ s' ≫ ιC) =
        snd J _ ≫ (s' ≫ ιC) ≫
          lift (SSet.const apex) (𝟙 ((ihom (simplicialJoin J Δ[0])).obj C)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.ι₁]
        have hpt : (J ◁ lift (𝟙 ((ihom J).obj C)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
            lift (fst J _) (snd J _ ≫ snd _ Δ[1]) = fst J _ ≫ pointInProduct J 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.comp_const]
        rw [← Category.assoc _ _ (coneEdgeShape J), hpt, Category.assoc,
          pointInProduct_one_coneEdgeShape]
        have hterm : stdSimplex.isTerminalObj₀.from J =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hterm, SSet.const_comp, SSet.comp_const]
        simp [apex, coneApex, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, SSet.ι₁]
        simp
    rw [← Category.assoc, hl, Category.assoc, Category.assoc]
    have hev : lift (SSet.const apex) (𝟙 ((ihom (simplicialJoin J Δ[0])).obj C)) ≫
        (ihom.ev (simplicialJoin J Δ[0])).app C = evalAtVertex apex C := by
      rw [← Category.id_comp (evalAtVertex apex C), comp_evalAtVertex, uncurry_id_eq_ev]
    have hEqApex : (s' ≫ ιC) ≫ evalAtVertex apex C = colimitFunctorIhom s :=
      (Category.assoc s' ιC _).trans (colimitFunctor_eq_apex s).symm
    rw [hev, hEqApex]
    simp
  exact simplicialHomotopyOfCylinder H h0 h1

/-- The component of `colimitSectionUnit s hs` at a vertex `F : Fun(J, C) _⦋0⦌` has the exact same
underlying 1-simplex as `colimitConeNaturalTransformation` of the chosen colimit cone `s(F)`. -/
private theorem colimitSectionUnit_component_edge {J C : SSet.{u}}
    (s : functorSimplicialSet J C ⟶ (colimitDiagrams J C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction J C = 𝟙 (functorSimplicialSet J C))
    (F : ((ihom J).obj C) _⦋0⦌) :
    ((colimitSectionUnit s hs).component F).edge =
      SSet.yonedaEquiv (colimitConeNaturalTransformation
        (functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C
          ((s ≫ (colimitDiagrams J C).ι).app (op ⦋0⦌) F))) := by
  let s' : ((ihom J).obj C) ⟶ (colimitDiagrams J C : SSet.{u}) := s
  let ιC : (colimitDiagrams J C : SSet.{u}) ⟶ ((ihom (simplicialJoin J (Δ[0] : SSet.{u}))).obj C) :=
    (colimitDiagrams J C).ι
  apply SSet.yonedaEquiv.symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [colimitConeNaturalTransformation, uncurry_curry]
  change (J ◁ IntervalCorrespondence.intervalEdge F) ≫
    uncurry (curry (lift (lift (fst J _) (snd J _ ≫ snd _ Δ[1]) ≫ coneEdgeShape J)
      (snd J _ ≫ fst _ Δ[1] ≫ s' ≫ ιC) ≫
      (ihom.ev (simplicialJoin J (Δ[0] : SSet.{u}))).app C)) = _
  rw [uncurry_curry, ← Category.assoc]
  have h1 : (J ◁ IntervalCorrespondence.intervalEdge F) ≫
      lift (lift (fst J _) (snd J _ ≫ snd _ Δ[1]) ≫ coneEdgeShape J)
        (snd J _ ≫ fst _ Δ[1] ≫ s' ≫ ιC) =
      lift (coneEdgeShape J)
        (SSet.const ((s' ≫ ιC).app (op ⦋0⦌) F)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, IntervalCorrespondence.intervalEdge]
      have h2 : (J ◁ lift (SSet.const F) (𝟙 (Δ[1] : SSet.{u}))) ≫
          lift (fst J _) (snd J _ ≫ snd _ Δ[1]) = 𝟙 (J ⊗ Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc _ _ (coneEdgeShape J), h2, Category.id_comp]
    · simp only [Category.assoc, lift_snd, IntervalCorrespondence.intervalEdge]
      rw [← SSet.const_comp F (s' ≫ ιC)]
      simp [SSet.comp_const]
  rw [h1]
  have hv : functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C
      ((s ≫ (colimitDiagrams J C).ι).app (op ⦋0⦌) F) =
      lift (𝟙 (simplicialJoin J Δ[0])) (SSet.const ((s' ≫ ιC).app (op ⦋0⦌) F)) ≫
        (ihom.ev (simplicialJoin J Δ[0])).app C := by
    let F' : (functorSimplicialSet J C) _⦋0⦌ := F
    let v' : (functorSimplicialSet (simplicialJoin J (Δ[0] : SSet.{u})) C) _⦋0⦌ :=
      (s ≫ (colimitDiagrams J C).ι).app (op ⦋0⦌) F'
    let v : ((ihom (simplicialJoin J (Δ[0] : SSet.{u}))).obj C) _⦋0⦌ := v'
    have hEq := uncurry_functionSpaceDiagramPoint
      (functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C v') (Δ[0] : SSet.{u})
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hSymm : SSet.functionSpaceVertexEquiv (simplicialJoin J Δ[0]) C
        (functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C v') = v := by
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C) v'
    have hYon : SSet.yonedaEquiv.symm v = SSet.const v := by
      rw [← SSet.yonedaEquiv_symm_zero]
    change functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C v' =
      lift (𝟙 (simplicialJoin J Δ[0])) (SSet.const v) ≫ (ihom.ev (simplicialJoin J Δ[0])).app C
    rw [← Category.id_comp (functorSimplicialSetVertexEquiv _ C v')]
    have hl : lift (𝟙 (simplicialJoin J Δ[0])) (SSet.const v) =
        lift (𝟙 (simplicialJoin J Δ[0])) (stdSimplex.isTerminalObj₀.from _) ≫
          ((simplicialJoin J Δ[0]) ◁ SSet.const v) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [hl, Category.assoc, ← uncurry_eq, ← hYon, ← hSymm]
    have h3 := congrArg (lift (𝟙 (simplicialJoin J Δ[0])) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hEq
    simpa only [h0, Category.id_comp, ← Category.assoc, lift_fst] using h3.symm
  rw [hv, ← Category.assoc]
  congr 1

/-- Any simplicial map with a simplicial homotopy inverse induces a bijection on `π₀`. -/
private theorem bijective_mapπ₀_of_homotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (SSet.mapπ₀ f) := by
  obtain ⟨g, ⟨hfg⟩, ⟨hgf⟩⟩ := hf
  have hEq : ∀ {A B : SSet.{u}} {a b : A ⟶ B}, SSet.Homotopy a b → SSet.mapπ₀ a = SSet.mapπ₀ b := by
    intro A B a b H
    funext c
    induction c using SSet.π₀.rec with
    | mk x =>
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact SSet.π₀.sound (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)
  have hComp : ∀ {A B D : SSet.{u}} (a : A ⟶ B) (b : B ⟶ D) (c : SSet.π₀ A),
      SSet.mapπ₀ (a ≫ b) c = SSet.mapπ₀ b (SSet.mapπ₀ a c) := by
    intro A B D a b c
    induction c using SSet.π₀.rec with
    | mk x => rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]; rfl
  have hId : ∀ {A : SSet.{u}} (c : SSet.π₀ A), SSet.mapπ₀ (𝟙 A) c = c := by
    intro A c
    induction c using SSet.π₀.rec with
    | mk x => rw [SSet.mapπ₀_mk]; rfl
  refine Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ g, ?_, ?_⟩
  · intro c
    have h := congrFun (hEq hfg) c
    rwa [hComp, hId] at h
  · intro c
    have h := congrFun (hEq hgf) c
    rwa [hComp, hId] at h

/-- A map `Δ[1] ⟶ Δ[1]` fixing both endpoints is the identity. -/
private theorem stdSimplex_one_hom_eq_id (f : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2)) :
    f = 𝟙 (Δ[1] : SSet.{u}) := by
  have hMap : ∀ {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌),
      stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map k : (Δ[m] : SSet.{u}) ⟶ Δ[n])) = k := by
    intro m n k
    apply SimplexCategory.Hom.ext
    ext i
    rfl
  let g : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv f)
  have hf : f = stdSimplex.map g := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact (hMap g).symm
  rw [hf] at h0 h1 ⊢
  have hg : g = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    · have hc : stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ g) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
        rw [CategoryTheory.Functor.map_comp]; exact h0
      have hc' := congrArg (fun m ↦ ((stdSimplex.objEquiv (SSet.yonedaEquiv m)).toOrderHom 0).val) hc
      rw [hMap, hMap] at hc'
      exact hc'
    · have hc : stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ g) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
        rw [CategoryTheory.Functor.map_comp]; exact h1
      have hc' := congrArg (fun m ↦ ((stdSimplex.objEquiv (SSet.yonedaEquiv m)).toOrderHom 0).val) hc
      rw [hMap, hMap] at hc'
      exact hc'
  rw [hg, CategoryTheory.Functor.map_id]

/-- Standard simplicial identities for `δ_i ≫ σ_j : Δ[1] ⟶ Δ[1]`. -/
private theorem stdSimplex_δ_comp_σ :
    (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})) ∧
    (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ∧
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ∧
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})) ∧
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})) ∧
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ from
      by ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) from
        by ext i; fin_cases i <;> rfl,
      CategoryTheory.Functor.map_comp, show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = stdSimplex.δ (1 : Fin 2) from rfl,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) from
        by ext i; fin_cases i <;> rfl,
      CategoryTheory.Functor.map_comp, show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = stdSimplex.δ (0 : Fin 2) from rfl,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ from
      by ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ from
      by ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
  · change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ from
      by ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]

/-- Uncurrying the edge corresponding to a vertex of `cylinderMappingFiber x y` matches the
fixed-endpoint cylinder restricted to `Δ[1] ⟶ Δ[1] ⊗ Δ[0]`. -/
private theorem cylinderMappingFiberVertexEquiv_edge_yoneda {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (v : (cylinderMappingFiber x y) _⦋0⦌) :
    SSet.yonedaEquiv.symm (cylinderMappingFiberVertexEquiv x y v).edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (cylinderMappingFiberHomEquiv x y (SSet.yonedaEquiv.symm v)).val := by
  have h1 : (cylinderMappingFiberVertexEquiv x y v).edge =
      SSet.yonedaEquiv (uncurry' ((SSet.unitHomEquiv _).symm
        ((cylinderMappingFiberInclusion x y).app (op ⦋0⦌) v))) :=
    ArrowHomotopyComparison.evaluatedEdge_edge_uncurry _
  rw [h1, Equiv.symm_apply_apply, cylinderMappingFiberHomEquiv_uncurry]
  change (ρ_ (Δ[1] : SSet.{u})).inv ≫ uncurry ((SSet.unitHomEquiv _).symm
      ((cylinderMappingFiberInclusion x y).app (op ⦋0⦌) v)) =
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm v ≫ cylinderMappingFiberInclusion x y)
  have h2 : (SSet.unitHomEquiv _).symm ((cylinderMappingFiberInclusion x y).app (op ⦋0⦌) v) =
      stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        (SSet.yonedaEquiv.symm v ≫ cylinderMappingFiberInclusion x y) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    simp [SSet.unitHomEquiv, SSet.const_app]
  rw [h2, uncurry_natural_left, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Both canonical maps `Δ[1] ⟶ simplicialJoin Δ[0] Δ[0]` agree. -/
private theorem apexProbeCylinder_eq_cylinderToPrefixPointJoin :
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        apexProbeCylinder (Δ[0] : SSet.{u}) ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        cylinderToPrefixPointJoin 0 := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  have hRHS : (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        cylinderToPrefixPointJoin 0) ≫ (simplicialJoinStdIso.{u} 0 0).hom = 𝟙 Δ[1] := by
    rw [Category.assoc]
    have h0 := congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·)
      cylinderToPrefixPointJoin_zero_comp_std.{u}
    exact h0.trans (lift_fst _ _)
  rw [hRHS]
  refine stdSimplex_one_hom_eq_id _ ?_ ?_
  · have h0 : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          apexProbeCylinder (Δ[0] : SSet.{u}) =
        lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [SSet.ι₀, apexProbeCylinder, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have h0' : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          apexProbeCylinder (Δ[0] : SSet.{u}) ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← Category.assoc (lift _ _) (apexProbeCylinder _),
        ← Category.assoc (stdSimplex.δ _), h0, Category.assoc,
        ι₀_fatJoinCylinderComparison, ← Category.assoc, lift_fst, Category.id_comp]
    rw [← Category.assoc, h0', simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl)
  · have h1 : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          apexProbeCylinder (Δ[0] : SSet.{u}) =
        lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [SSet.ι₁, apexProbeCylinder, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have h1' : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          apexProbeCylinder (Δ[0] : SSet.{u}) ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← Category.assoc (lift _ _) (apexProbeCylinder _),
        ← Category.assoc (stdSimplex.δ _), h1, Category.assoc,
        ι₁_fatJoinCylinderComparison, ← Category.assoc, lift_snd, Category.id_comp]
    rw [← Category.assoc, h1', simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Identifying `thinConeProbe` via `colimitConeApexFiberIso` with `leftMappingSpaceHomEquiv`. -/
private theorem thinConeProbe_colimitConeApexFiberIso {J C : SSet.{u}}
    (q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    (v : (leftMappingSpace (colimitConeApex q) y) _⦋0⦌) :
    thinConeProbe (simplicialJoinInr J Δ[0] ≫ q) y
        (SSet.yonedaEquiv.symm v ≫ (colimitConeApexFiberIso q y).inv) =
      (leftMappingSpaceHomEquiv (Δ[0] : SSet.{u}) (colimitConeApex q) y
        (SSet.yonedaEquiv.symm v)).val := by
  rw [leftMappingSpaceHomEquiv_standard_val, thinConeProbe,
    simplicialUndercategoryHomEquiv_stdSimplex_right]
  rw [colimitConeApexFiberIso, Iso.trans_inv, Category.assoc]
  have hCast : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ C} (hp : p₁ = p₂)
      (f : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p₁ (SSet.const y)),
      (SSet.yonedaEquiv (f ≫
        (eqToIso (congrArg (fun v ↦ simplicialUndercategoryFiber v (SSet.const y)) hp)).hom ≫
        pullback.fst (simplicialUndercategoryProjection p₂) (SSet.const y))).right =
      (SSet.yonedaEquiv (f ≫
        pullback.fst (simplicialUndercategoryProjection p₁) (SSet.const y))).right := by
    rintro p _ rfl f
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  rw [Category.assoc]
  change (SSet.yonedaEquiv
      ((SSet.yonedaEquiv.symm v ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace (colimitConeApex q) y).inv) ≫
        (eqToIso (congrArg (fun v ↦ simplicialUndercategoryFiber v (SSet.const y))
          (colimitConeApex_const q))).hom ≫
        pullback.fst (simplicialUndercategoryProjection (simplicialJoinInr J Δ[0] ≫ q)) (SSet.const y))).right = _
  rw [hCast (colimitConeApex_const q)]
  have hIso : (simplicialUndercategoryPointFiberIsoLeftMappingSpace (colimitConeApex q) y).inv ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const (colimitConeApex q))) (SSet.const y) =
      pullback.fst (joinExtensionsProjection (SSet.const (colimitConeApex q))) (SSet.const y) ≫
        (simplicialUndercategoryIsoShared (SSet.const (colimitConeApex q))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, hIso, ← Category.assoc]
  rfl

/-- The Yoneda 1-simplex of a constant map `Δ[1] ⟶ X` at `v` is the identity edge `Edge.id v`. -/
private theorem yonedaEquiv_const_eq_edgeId {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) = (Edge.id v).edge := by
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v = X.map (SimplexCategory.σ (0 : Fin 1)).op v
  rw [SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: the two 2-simplices in `fatJoin Δ[1] Δ[0] ⟶ Fun(J, C)` witness that the mapping-space
composition agrees with `homMk (colimitConeNatTransEdge q) ≫ δ(e_v)` in `Fun(J, C).HomotopyCategory`. -/
private theorem colimitMappingSpaceComposition_homotopy_eq {J C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    (v : (leftMappingSpace (colimitConeApex q) y) _⦋0⦌) :
    let : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory J C
    let Fv := SSet.functionSpaceVertexEquiv J C (colimitConeDiagram q)
    let Yv := (diagonalFunctor J C).app (op ⦋0⦌) y
    have hYv : Yv = SSet.functionSpaceVertexEquiv J C (SSet.const y) := by
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← diagonalFunctor_vertex J C y, Equiv.symm_apply_apply]
    let e_v : C.Edge (colimitConeApex q) y :=
      cylinderMappingFiberVertexEquiv (colimitConeApex q) y
        ((leftMappingSpaceToCylinderFiber (colimitConeApex q) y).app (op ⦋0⦌) v)
    let e0Edge : ((ihom J).obj C).Edge Fv Yv :=
      { edge := (cylinderMappingFiberVertexEquiv Fv (SSet.functionSpaceVertexEquiv J C (SSet.const y))
          ((colimitMappingSpaceComposition q y).app (op ⦋0⦌) v)).edge
        src_eq := (cylinderMappingFiberVertexEquiv Fv (SSet.functionSpaceVertexEquiv J C (SSet.const y))
          ((colimitMappingSpaceComposition q y).app (op ⦋0⦌) v)).src_eq
        tgt_eq := (cylinderMappingFiberVertexEquiv Fv (SSet.functionSpaceVertexEquiv J C (SSet.const y))
          ((colimitMappingSpaceComposition q y).app (op ⦋0⦌) v)).tgt_eq.trans hYv.symm }
    HomotopyCategory.homMk e0Edge =
      HomotopyCategory.homMk (colimitConeNatTransEdge q) ≫
        HomotopyCategory.homMk (e_v.map (diagonalFunctor J C)) := by
  intro _ Fv Yv hYv e_v e0Edge
  obtain ⟨w, hwInl, hwInr, hw1, hw0⟩ :=
    exists_colimitMappingSpaceCompositionWitness q y (SSet.yonedaEquiv.symm v)
  let cyl := fatJoinCylinder (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w
  let σ₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
  let τA : (Δ[2] : SSet.{u}) ⟶ (ihom J).obj C :=
    lift (lift σ₁ (stdSimplex.isTerminalObj₀.from _)) σ₀ ≫ cyl
  let τB : (Δ[2] : SSet.{u}) ⟶ (ihom J).obj C :=
    lift (lift σ₀ (stdSimplex.isTerminalObj₀.from _)) σ₁ ≫ cyl
  let diagEdge : (Δ[1] : SSet.{u}) ⟶ (ihom J).obj C :=
    lift (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _)) (𝟙 Δ[1]) ≫ cyl
  let e0 : (Δ[1] : SSet.{u}) ⟶ (ihom J).obj C :=
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫
      (fatEdgeCylinder 0 (Δ[0] : SSet.{u}) ≫ w)
  let e1 : (Δ[1] : SSet.{u}) ⟶ (ihom J).obj C :=
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫
      (fatEdgeCylinder 1 (Δ[0] : SSet.{u}) ≫ w)
  obtain ⟨hδ2_σ1, hδ2_σ0, hδ0_σ1, hδ0_σ0, hδ1_σ1, hδ1_σ0⟩ := stdSimplex_δ_comp_σ.{u}
  have hτA_2 : stdSimplex.δ (2 : Fin 3) ≫ τA = colimitConeNaturalTransformation q := by
    dsimp only [τA, cyl]
    rw [← Category.assoc, ← Category.assoc]
    have h : stdSimplex.δ (2 : Fin 3) ≫ lift (lift σ₁ (stdSimplex.isTerminalObj₀.from _)) σ₀ =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · dsimp only [σ₁]; simp only [Category.assoc, lift_fst, SSet.ι₀, Category.comp_id, hδ2_σ1]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · dsimp only [σ₀]; simp only [Category.assoc, lift_snd, SSet.ι₀, SSet.comp_const]; rw [hδ2_σ0]
    rw [h, Category.assoc, Category.assoc, ι₀_fatJoinCylinder_assoc, ← Category.assoc, lift_fst,
      Category.id_comp, hwInl]
  have hτA_0 : stdSimplex.δ (0 : Fin 3) ≫ τA = e1 := by
    dsimp only [τA, e1, cyl]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, fatEdgeCylinder, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [σ₁]; simp only [Category.assoc, lift_fst, SSet.comp_const]; rw [hδ0_σ1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [σ₀]; simp only [Category.assoc, lift_snd, lift_fst, hδ0_σ0]
  have hτA_1 : stdSimplex.δ (1 : Fin 3) ≫ τA = diagEdge := by
    dsimp only [τA, diagEdge, cyl]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [σ₁]; simp [hδ1_σ1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [σ₀]; simp [hδ1_σ0]
  have hτB_2 : stdSimplex.δ (2 : Fin 3) ≫ τB = e0 := by
    dsimp only [τB, e0, cyl]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, fatEdgeCylinder, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [σ₀]; simp only [Category.assoc, lift_fst, SSet.comp_const]; rw [hδ2_σ0]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [σ₁]; simp only [Category.assoc, lift_snd, lift_fst, hδ2_σ1]
  have hτB_0 : stdSimplex.δ (0 : Fin 3) ≫ τB = SSet.const Yv := by
    dsimp only [τB, cyl]
    rw [← Category.assoc, ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 3) ≫ lift (lift σ₀ (stdSimplex.isTerminalObj₀.from _)) σ₁ =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · dsimp only [σ₀]; simp only [Category.assoc, lift_fst, SSet.ι₁, Category.comp_id, hδ0_σ0]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · dsimp only [σ₁]; simp only [Category.assoc, lift_snd, SSet.ι₁, SSet.comp_const]; rw [hδ0_σ1]
    rw [h, Category.assoc, Category.assoc, ι₁_fatJoinCylinder_assoc, ← Category.assoc, hwInr,
      SSet.comp_const, hYv]
  have hτB_1 : stdSimplex.δ (1 : Fin 3) ≫ τB = diagEdge := by
    dsimp only [τB, diagEdge, cyl]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinder (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [σ₀]; simp [hδ1_σ0]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [σ₁]; simp [hδ1_σ1]
  have he1 : e1 = SSet.yonedaEquiv.symm (e_v.map (diagonalFunctor J C)).edge := by
    dsimp only [e1]
    rw [hw1, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, diagonalFunctor, uncurry_curry]
    have h2 : (J ◁ lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])) ≫
        snd J (Δ[1] ⊗ Δ[0]) = snd J Δ[1] ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) := by
      simp
    have h3 : (J ◁ SSet.yonedaEquiv.symm e_v.edge) ≫ snd J C =
        snd J Δ[1] ≫ SSet.yonedaEquiv.symm e_v.edge := by simp
    rw [← Category.assoc, h2, Category.assoc, h3]
    congr 1
    have hCylV := leftMappingSpaceToCylinderFiber_computation (colimitConeApex q) y (SSet.yonedaEquiv.symm v)
    have hv_eq : SSet.yonedaEquiv.symm e_v.edge =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (cylinderMappingFiberHomEquiv (colimitConeApex q) y
            (SSet.yonedaEquiv.symm v ≫ leftMappingSpaceToCylinderFiber (colimitConeApex q) y)).val := by
      rw [SSet.yonedaEquiv_symm_comp]
      exact cylinderMappingFiberVertexEquiv_edge_yoneda _
    rw [hv_eq, hCylV, colimitConeApexMappingCylinder,
      ← Category.assoc (apexProbeCylinder _) (fatJoinCylinderComparison _ _),
      ← Category.assoc (lift _ _) (apexProbeCylinder _ ≫ fatJoinCylinderComparison _ _),
      apexProbeCylinder_eq_cylinderToPrefixPointJoin, thinConeProbe_colimitConeApexFiberIso,
      Category.assoc]
  have he0 : SSet.yonedaEquiv e0 = e0Edge.edge := by
    dsimp only [e0, e0Edge]
    rw [hw0, SSet.yonedaEquiv_symm_comp, ← cylinderMappingFiberVertexEquiv_edge_yoneda,
      Equiv.apply_symm_apply]
    rfl
  let diagE : ((ihom J).obj C).Edge Fv Yv :=
    { edge := SSet.yonedaEquiv diagEdge
      src_eq := by
        have h := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) hτB_1
        have hσ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        rw [← Category.assoc, hσ, Category.assoc, hτB_2,
          stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, he0] at h
        exact h.symm.trans e0Edge.src_eq
      tgt_eq := by
        have h := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) hτB_1
        have hσ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        rw [← Category.assoc, hσ, Category.assoc, hτB_0, SSet.comp_const,
          SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at h
        exact h.symm }
  have hCompA : HomotopyCategory.homMk (colimitConeNatTransEdge q) ≫
      HomotopyCategory.homMk (e_v.map (diagonalFunctor J C)) =
      HomotopyCategory.homMk diagE :=
    HomotopyCategory.homMk_comp_homMk
      { simplex := SSet.yonedaEquiv τA
        d₂ := by
          change ((ihom J).obj C).δ 2 (SSet.yonedaEquiv τA) = SSet.yonedaEquiv (colimitConeNaturalTransformation q)
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτA_2]
        d₀ := by
          change ((ihom J).obj C).δ 0 (SSet.yonedaEquiv τA) = (e_v.map (diagonalFunctor J C)).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτA_0, he1, Equiv.apply_symm_apply]
        d₁ := by
          change ((ihom J).obj C).δ 1 (SSet.yonedaEquiv τA) = SSet.yonedaEquiv diagEdge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτA_1] }
  have hCompB : HomotopyCategory.homMk e0Edge ≫ 𝟙 (HomotopyCategory.mk Yv) =
      HomotopyCategory.homMk diagE := by
    rw [← HomotopyCategory.homMk_id]
    exact HomotopyCategory.homMk_comp_homMk
      { simplex := SSet.yonedaEquiv τB
        d₂ := by
          change ((ihom J).obj C).δ 2 (SSet.yonedaEquiv τB) = e0Edge.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτB_2, he0]
        d₀ := by
          change ((ihom J).obj C).δ 0 (SSet.yonedaEquiv τB) = (Edge.id Yv).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτB_0]
          exact yonedaEquiv_const_eq_edgeId Yv
        d₁ := by
          change ((ihom J).obj C).δ 1 (SSet.yonedaEquiv τB) = SSet.yonedaEquiv diagEdge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτB_1] }
  rw [hCompA, ← hCompB, Category.comp_id]

/-- On vertices, `mapHomotopyCategory f` acts by `f.app (op ⦋0⦌)`. Proved abstractly so callers
never unfold concrete simplicial maps inside `HomotopyCategory`. -/
private theorem mapHomotopyCategory_obj_mk {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (mapHomotopyCategory f).obj (HomotopyCategory.mk x) = HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a colimit diagram `q : J▹ ⟶ C`, precomposition with `colimitConeNatTransEdge q` induces a
bijection `(colim q ⟶ y) ≃ (F ⟶ δ(y))` in the homotopy categories. -/
private theorem bijective_colimitConeNatTransEdge_comp {J C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ C) (hq : IsColimitDiagram q) (y : C _⦋0⦌) :
    let : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory J C
    Function.Bijective (fun φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk y ↦
      HomotopyCategory.homMk (colimitConeNatTransEdge q) ≫
        eqToHom (mapHomotopyCategory_obj_mk (diagonalFunctor J C) (colimitConeApex q)).symm ≫
        (mapHomotopyCategory (diagonalFunctor J C)).map φ) := by
  intro _
  let x := colimitConeApex q
  let Fv := SSet.functionSpaceVertexEquiv J C (colimitConeDiagram q)
  let Yv := (diagonalFunctor J C).app (op ⦋0⦌) y
  have hYv : Yv = SSet.functionSpaceVertexEquiv J C (SSet.const y) := by
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← diagonalFunctor_vertex J C y, Equiv.symm_apply_apply]
  have hCompBij : Function.Bijective (SSet.mapπ₀ (colimitMappingSpaceComposition q y)) :=
    bijective_mapπ₀_of_homotopyInverse
      ((isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition q).1 hq y)
  have hLeftBij : Function.Bijective (SSet.mapπ₀ (leftMappingSpaceToCylinderFiber x y)) :=
    bijective_mapπ₀_of_homotopyInverse (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)
  let eLeft : SSet.π₀ (leftMappingSpace x y) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
    (Equiv.ofBijective _ hLeftBij).trans (cylinderMappingFiberComponentsEquiv x y)
  let eRight : SSet.π₀ (diagramMappingSpaceToConstant (colimitConeDiagram q) y) ≃
      (HomotopyCategory.mk Fv ⟶ HomotopyCategory.mk Yv) :=
    (cylinderMappingFiberComponentsEquiv Fv (SSet.functionSpaceVertexEquiv J C (SSet.const y))).trans
      (Equiv.cast (congrArg (fun z ↦ HomotopyCategory.mk Fv ⟶ HomotopyCategory.mk z) hYv.symm))
  let E : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk Fv ⟶ HomotopyCategory.mk Yv) :=
    eLeft.symm.trans ((Equiv.ofBijective _ hCompBij).trans eRight)
  suffices hEq : ∀ φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y,
      E φ = HomotopyCategory.homMk (colimitConeNatTransEdge q) ≫
        eqToHom (mapHomotopyCategory_obj_mk (diagonalFunctor J C) (colimitConeApex q)).symm ≫
        (mapHomotopyCategory (diagonalFunctor J C)).map φ by
    have hE := E.bijective
    rwa [funext hEq] at hE
  intro φ
  obtain ⟨c, rfl⟩ := eLeft.surjective φ
  induction c using SSet.π₀.rec with
  | mk v =>
    have hMain := colimitMappingSpaceComposition_homotopy_eq q y v
    dsimp only at hMain
    let e_v : C.Edge x y :=
      cylinderMappingFiberVertexEquiv x y ((leftMappingSpaceToCylinderFiber x y).app (op ⦋0⦌) v)
    have hRHS : (mapHomotopyCategory (diagonalFunctor J C)).map (eLeft (SSet.π₀.mk v)) =
        HomotopyCategory.homMk (e_v.map (diagonalFunctor J C)) := by
      have hL : eLeft (SSet.π₀.mk v) = HomotopyCategory.homMk e_v := by
        dsimp only [eLeft, e_v]
        rw [Equiv.trans_apply, Equiv.ofBijective_apply, SSet.mapπ₀_mk,
          cylinderMappingFiberComponentsEquiv_mk]
      rw [hL, mapHomotopyCategory_map_homMk]
    rw [eqToHom_refl, Category.id_comp, hRHS, ← hMain]
    dsimp only [E, eRight]
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.ofBijective_apply,
      SSet.mapπ₀_mk, Equiv.trans_apply, cylinderMappingFiberComponentsEquiv_mk]
    have hCast : ∀ {z₁ z₂ : ((ihom J).obj C) _⦋0⦌} (hz : z₁ = z₂) (e : ((ihom J).obj C).Edge Fv z₂),
        Equiv.cast (congrArg (fun z ↦ HomotopyCategory.mk Fv ⟶ HomotopyCategory.mk z) hz.symm)
          (HomotopyCategory.homMk e) =
        HomotopyCategory.homMk (Edge.mk e.edge e.src_eq (e.tgt_eq.trans hz.symm)) := by
      rintro z _ rfl e; rfl
    exact hCast hYv _

/-- Explicit ordinary adjunction `mapHomotopyCategory (colimitFunctorIhom s) ⊣
mapHomotopyCategory (diagonalFunctor J C)` on homotopy categories whose unit at each vertex `F`
is literally `HomotopyCategory.homMk ((colimitSectionUnit s hs).component F)`. -/
private def ordinaryColimitAdjunction {J C : SSet.{u}} [C.Quasicategory]
    (s : functorSimplicialSet J C ⟶ (colimitDiagrams J C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction J C = 𝟙 (functorSimplicialSet J C)) :
    mapHomotopyCategory (colimitFunctorIhom s) ⊣ mapHomotopyCategory (diagonalFunctor J C) := by
  let : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory J C
  let L : ((ihom J).obj C) ⟶ C := colimitFunctorIhom s
  let δ : C ⟶ (ihom J).obj C := diagonalFunctor J C
  let ηNat : 𝟭 ((ihom J).obj C).HomotopyCategory ⟶
      mapHomotopyCategory L ⋙ mapHomotopyCategory δ :=
    SSet.Truncated.HomotopyCategory.mkNatTrans
      (fun F ↦ HomotopyCategory.homMk ((colimitSectionUnit s hs).component F))
      (by
        intro F G e
        let e' : ((ihom J).obj C).Edge F G := Edge.mk e.edge e.src_eq e.tgt_eq
        change HomotopyCategory.homMk (e'.map (𝟙 ((ihom J).obj C))) ≫
            HomotopyCategory.homMk ((colimitSectionUnit s hs).component G) =
          HomotopyCategory.homMk ((colimitSectionUnit s hs).component F) ≫
            HomotopyCategory.homMk (e'.map (L ≫ δ))
        exact (HomotopyCategory.homMk_comp_homMk
            (Edge.CompStruct.ofSimplicialObjectHomotopy
              (colimitSectionUnit s hs).toSimplicialObjectHomotopy e')).trans
          (HomotopyCategory.homMk_comp_homMk
            (Edge.CompStruct.ofSimplicialObjectHomotopy'
              (colimitSectionUnit s hs).toSimplicialObjectHomotopy e')).symm)
  have hBij (X : ((ihom J).obj C).HomotopyCategory) (Y : C.HomotopyCategory) :
      Function.Bijective (fun φ : (mapHomotopyCategory L).obj X ⟶ Y ↦
        ηNat.app X ≫ (mapHomotopyCategory δ).map φ) := by
    induction X using HomotopyCategory.rec with
    | mk F =>
      induction Y using HomotopyCategory.rec with
      | mk y =>
        let F' : (functorSimplicialSet J C) _⦋0⦌ := F
        let q := functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) C
          ((s ≫ (colimitDiagrams J C).ι).app (op ⦋0⦌) F')
        obtain ⟨hBase, hq, hApex⟩ := colimitFunctorFromSection_vertex (K := J) (C := C) hs F'
        have hBase' : colimitConeDiagram q = functorSimplicialSetVertexEquiv J C F' := hBase
        have hApex' : colimitConeApex q = L.app (op ⦋0⦌) F := hApex.symm
        have hApexObj : HomotopyCategory.mk (colimitConeApex q) =
            (mapHomotopyCategory L).obj (HomotopyCategory.mk F) :=
          (congrArg HomotopyCategory.mk hApex').trans (mapHomotopyCategory_obj_mk L F).symm
        have hFv : SSet.functionSpaceVertexEquiv J C (colimitConeDiagram q) = F := by
          rw [hBase', ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
          exact Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv J C) F'
        have hKey := bijective_colimitConeNatTransEdge_comp q hq y
        have hEdgeEq : ((colimitSectionUnit s hs).component F).edge =
            (colimitConeNatTransEdge q).edge :=
          colimitSectionUnit_component_edge s hs F
        have hδCone : HomotopyCategory.mk ((diagonalFunctor J C).app (op ⦋0⦌) (colimitConeApex q)) =
            (mapHomotopyCategory δ).obj (HomotopyCategory.mk (colimitConeApex q)) :=
          (mapHomotopyCategory_obj_mk δ (colimitConeApex q)).symm
        have hHead : ηNat.app (HomotopyCategory.mk F) =
            eqToHom (congrArg HomotopyCategory.mk hFv.symm) ≫
              HomotopyCategory.homMk (colimitConeNatTransEdge q) ≫
              eqToHom hδCone ≫
              (mapHomotopyCategory δ).map (eqToHom hApexObj) := by
          have hStep : ∀ {a₁ a₂ b₁ b₂ : ((ihom J).obj C) _⦋0⦌}
              (ha : a₁ = a₂) (hb : b₁ = b₂)
              (e₁ : ((ihom J).obj C).Edge a₁ b₁)
              (e₂ : ((ihom J).obj C).Edge a₂ b₂),
              e₁.edge = e₂.edge →
              HomotopyCategory.homMk e₁ =
                eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk e₂ ≫
                  eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
            rintro a _ b _ rfl rfl e₁ e₂ he
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            congr 1; ext; exact he
          have hMap : eqToHom hδCone ≫ (mapHomotopyCategory δ).map (eqToHom hApexObj) =
              eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (δ.app (op ⦋0⦌) z)) hApex') := by
            rw [eqToHom_map, eqToHom_trans]
            rfl
          have hCore := hStep hFv.symm (congrArg (δ.app (op ⦋0⦌)) hApex'.symm)
            ((colimitSectionUnit s hs).component F) (colimitConeNatTransEdge q) hEdgeEq
          rw [← hMap] at hCore
          exact hCore
        have hApp : ∀ φ : (mapHomotopyCategory L).obj (HomotopyCategory.mk F) ⟶ HomotopyCategory.mk y,
            ηNat.app (HomotopyCategory.mk F) ≫ (mapHomotopyCategory δ).map φ =
              eqToHom (congrArg HomotopyCategory.mk hFv.symm) ≫
                (HomotopyCategory.homMk (colimitConeNatTransEdge q) ≫
                  eqToHom hδCone ≫
                  (mapHomotopyCategory δ).map (eqToHom hApexObj ≫ φ)) := by
          intro φ
          rw [hHead, Functor.map_comp]
          simp only [Category.assoc]
        have hE1 : Function.Bijective (fun φ :
              (mapHomotopyCategory L).obj (HomotopyCategory.mk F) ⟶ HomotopyCategory.mk y ↦
              eqToHom hApexObj ≫ φ) :=
          (Equiv.ofBijective _ ⟨fun _ _ h ↦ (cancel_epi _).1 h, fun g ↦
            ⟨eqToHom hApexObj.symm ≫ g, by
              simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩⟩).bijective
        have hE2 : Function.Bijective (fun ψ :
              HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J C (colimitConeDiagram q)) ⟶
                (mapHomotopyCategory δ).obj (HomotopyCategory.mk y) ↦
              eqToHom (congrArg HomotopyCategory.mk hFv.symm) ≫ ψ) :=
          (Equiv.ofBijective _ ⟨fun _ _ h ↦ (cancel_epi _).1 h, fun g ↦
            ⟨eqToHom (congrArg HomotopyCategory.mk hFv) ≫ g, by
              simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩⟩).bijective
        have hComp := hE2.comp (hKey.comp hE1)
        exact (funext hApp) ▸ hComp
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ Equiv.ofBijective _ (hBij X Y)
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply (Equiv.ofBijective _ (hBij X' Y)).injective
        rw [Equiv.apply_symm_apply]
        dsimp only [Equiv.ofBijective_apply]
        rw [Functor.map_comp, ← Category.assoc]
        have hnat := ηNat.naturality f
        dsimp only [Functor.id_map, Functor.comp_map] at hnat
        rw [← hnat, Category.assoc]
        congr 1
        exact ((Equiv.ofBijective _ (hBij X Y)).apply_symm_apply g).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        dsimp only [Equiv.ofBijective_apply]
        rw [Functor.map_comp, Category.assoc] }

/-- The unit of `ordinaryColimitAdjunction s hs` at a vertex `F` is
`HomotopyCategory.homMk ((colimitSectionUnit s hs).component F)`. -/
private theorem ordinaryColimitAdjunction_unit_app {J C : SSet.{u}} [C.Quasicategory]
    (s : functorSimplicialSet J C ⟶ (colimitDiagrams J C : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction J C = 𝟙 (functorSimplicialSet J C))
    (F : ((ihom J).obj C) _⦋0⦌) :
    (ordinaryColimitAdjunction s hs).unit.app (HomotopyCategory.mk F) =
      HomotopyCategory.homMk ((colimitSectionUnit s hs).component F) := by
  dsimp only [ordinaryColimitAdjunction]
  rw [Adjunction.mkOfHomEquiv_unit_app]
  dsimp only [Equiv.ofBijective_apply]
  rw [(mapHomotopyCategory (diagonalFunctor J C)).map_id]
  exact Category.comp_id _

/-- Helper: evaluating the transposed natural transformation `α : δL ⟶ colimitFunctorFromSection s`
at a vertex `F` satisfies the universal triangle `η_F ≫ δ(eval_F α) = unit_s F`. -/
private theorem colimitFunctorFromSection_eval_triangle {K C : SSet.{u}} [K.Quasicategory]
    [C.Quasicategory] {δL : K ⟶ C} {δ : C ⟶ K}
    (η : AdjunctionUnitTransformation δL δ)
    {L₂ : K ⟶ C} (η₂ : AdjunctionUnitTransformation L₂ δ)
    (adjK : mapHomotopyCategory ((ihom K).map δL) ⊣ mapHomotopyCategory ((ihom K).map δ))
    (hadjK : ∀ w : ((ihom K).obj K) _⦋0⦌,
      adjK.unit.app (HomotopyCategory.mk w) = HomotopyCategory.homMk ((η.postcompose K).component w))
    (vId : ((ihom K).obj K) _⦋0⦌) (vDelta vColim : ((ihom K).obj C) _⦋0⦌)
    (hSrc : ((ihom K).map δL).app (op ⦋0⦌) vId = vDelta)
    (eUnit : ((ihom K).obj K).Edge vId (((ihom K).map δ).app (op ⦋0⦌) vColim))
    (heUnit : SSet.yonedaEquiv.symm eUnit.edge = curry η₂.h)
    (F : K _⦋0⦌)
    (hEvalId : (evalAtVertex F K).app (op ⦋0⦌) vId = F)
    (hEvalSrc : (evalAtVertex F C).app (op ⦋0⦌) vDelta = δL.app (op ⦋0⦌) F)
    (hEvalTgt : (evalAtVertex F C).app (op ⦋0⦌) vColim = L₂.app (op ⦋0⦌) F) :
    let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
    let : ((ihom K).obj K).Quasicategory := functorSimplicialSet_quasicategory K K
    let α : HomotopyCategory.mk vDelta ⟶ HomotopyCategory.mk vColim :=
      eqToHom (congrArg HomotopyCategory.mk hSrc.symm) ≫
        (adjK.homEquiv (HomotopyCategory.mk vId) (HomotopyCategory.mk vColim)).symm
          (HomotopyCategory.homMk eUnit)
    HomotopyCategory.homMk (η.component F) ≫
      eqToHom (mapHomotopyCategory_obj_mk δ (δL.app (op ⦋0⦌) F)).symm ≫
      (mapHomotopyCategory δ).map
        (eqToHom ((mapHomotopyCategory_obj_mk (evalAtVertex F C) vDelta).trans
            (congrArg HomotopyCategory.mk hEvalSrc)).symm ≫
          (mapHomotopyCategory (evalAtVertex F C)).map α ≫
          eqToHom ((mapHomotopyCategory_obj_mk (evalAtVertex F C) vColim).trans
            (congrArg HomotopyCategory.mk hEvalTgt))) ≫
      eqToHom (mapHomotopyCategory_obj_mk δ (L₂.app (op ⦋0⦌) F)) =
      HomotopyCategory.homMk (η₂.component F) := by
  intro _ _ α
  have hK := (adjK.homEquiv (HomotopyCategory.mk vId) (HomotopyCategory.mk vColim)).apply_symm_apply
    (HomotopyCategory.homMk eUnit)
  rw [Adjunction.homEquiv_unit] at hK
  have hEvK := congrArg (mapHomotopyCategory (evalAtVertex F K)).map hK
  rw [Functor.map_comp] at hEvK
  have hEdgeCast2 : ∀ {a₁ a₂ b₁ b₂ : K _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : K.Edge a₁ b₁) (e₂ : K.Edge a₂ b₂),
      e₁.edge = e₂.edge →
      HomotopyCategory.homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫
        HomotopyCategory.homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    rintro a _ b _ rfl rfl e₁ e₂ he
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    congr 1; ext; exact he
  have hTgtEq1' : (evalAtVertex F K).app (op ⦋0⦌)
      (((ihom K).map δ).app (op ⦋0⦌) (((ihom K).map δL).app (op ⦋0⦌) vId)) =
      δ.app (op ⦋0⦌) (δL.app (op ⦋0⦌) F) := by
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihom_map_comp_evalAtVertex F δ) (op ⦋0⦌))
      (((ihom K).map δL).app (op ⦋0⦌) vId)
    have h3 : (evalAtVertex F C).app (op ⦋0⦌) (((ihom K).map δL).app (op ⦋0⦌) vId) =
        δL.app (op ⦋0⦌) F := by rw [hSrc, hEvalSrc]
    exact h2.trans (congrArg (δ.app (op ⦋0⦌)) h3)
  have hObj0 : (mapHomotopyCategory (evalAtVertex F K)).obj (HomotopyCategory.mk vId) =
      HomotopyCategory.mk F := congrArg HomotopyCategory.mk hEvalId
  have hObj1' : (mapHomotopyCategory (evalAtVertex F K)).obj
        ((mapHomotopyCategory ((ihom K).map δ)).obj
          ((mapHomotopyCategory ((ihom K).map δL)).obj (HomotopyCategory.mk vId))) =
      HomotopyCategory.mk ((δL ≫ δ).app (op ⦋0⦌) F) :=
    congrArg HomotopyCategory.mk hTgtEq1'
  have hObj1 : (mapHomotopyCategory (evalAtVertex F K)).obj
        ((mapHomotopyCategory ((ihom K).map δ)).obj
          ((mapHomotopyCategory ((ihom K).map δL)).obj (HomotopyCategory.mk vId))) =
      (mapHomotopyCategory δ).obj (HomotopyCategory.mk (δL.app (op ⦋0⦌) F)) :=
    hObj1'.trans (mapHomotopyCategory_obj_mk δ (δL.app (op ⦋0⦌) F)).symm
  have hTgtEq2 : (evalAtVertex F K).app (op ⦋0⦌) (((ihom K).map δ).app (op ⦋0⦌) vColim) =
      δ.app (op ⦋0⦌) (L₂.app (op ⦋0⦌) F) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihom_map_comp_evalAtVertex F δ) (op ⦋0⦌)) vColim).trans
      (congrArg (δ.app (op ⦋0⦌)) hEvalTgt)
  have hObj2' : (mapHomotopyCategory (evalAtVertex F K)).obj
        ((mapHomotopyCategory ((ihom K).map δ)).obj (HomotopyCategory.mk vColim)) =
      HomotopyCategory.mk ((L₂ ≫ δ).app (op ⦋0⦌) F) :=
    congrArg HomotopyCategory.mk hTgtEq2
  have hObj2 : (mapHomotopyCategory (evalAtVertex F K)).obj
        ((mapHomotopyCategory ((ihom K).map δ)).obj (HomotopyCategory.mk vColim)) =
      (mapHomotopyCategory δ).obj (HomotopyCategory.mk (L₂.app (op ⦋0⦌) F)) :=
    hObj2'.trans (mapHomotopyCategory_obj_mk δ (L₂.app (op ⦋0⦌) F)).symm
  have hLHS1 : (mapHomotopyCategory (evalAtVertex F K)).map
        (adjK.unit.app (HomotopyCategory.mk vId)) =
      eqToHom hObj0 ≫ HomotopyCategory.homMk (η.component F) ≫ eqToHom hObj1'.symm := by
    refine (congrArg (mapHomotopyCategory (evalAtVertex F K)).map (hadjK vId)).trans ?_
    refine (mapHomotopyCategory_map_homMk (evalAtVertex F K) ((η.postcompose K).component vId)).trans ?_
    have hComp : (((η.postcompose K).component vId).map (evalAtVertex F K)).edge =
        (η.component F).edge := by
      refine (η.postcompose_component vId F).trans ?_
      have hc : ∀ {a b : K _⦋0⦌} (hab : a = b), (η.component a).edge = (η.component b).edge := by
        rintro a _ rfl; rfl
      exact hc hEvalId
    exact hEdgeCast2 hEvalId hTgtEq1' _ _ hComp
  let eU : HomotopyCategory.mk vId ⟶
      (mapHomotopyCategory ((ihom K).map δ)).obj (HomotopyCategory.mk vColim) :=
    HomotopyCategory.homMk eUnit
  have hRHS1 : (mapHomotopyCategory (evalAtVertex F K)).map eU =
      eqToHom hObj0 ≫ HomotopyCategory.homMk (η₂.component F) ≫ eqToHom hObj2'.symm := by
    refine (mapHomotopyCategory_map_homMk (evalAtVertex F K) eUnit).trans ?_
    have hEvEdge : (eUnit.map (evalAtVertex F K)).edge = (η₂.component F).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        AdjunctionUnitTransformation.component_yoneda, heUnit, comp_evalAtVertex, uncurry_curry]
    exact hEdgeCast2 hEvalId hTgtEq2 _ _ hEvEdge
  have hNatEv : mapHomotopyCategory ((ihom K).map δ) ⋙ mapHomotopyCategory (evalAtVertex F K) =
      mapHomotopyCategory (evalAtVertex F C) ⋙ mapHomotopyCategory δ := by
    change Cat.Hom.toFunctor (SSet.hoFunctor.map _ ≫ SSet.hoFunctor.map _) =
      Cat.Hom.toFunctor (SSet.hoFunctor.map _ ≫ SSet.hoFunctor.map _)
    rw [← SSet.hoFunctor.map_comp, ← SSet.hoFunctor.map_comp, ihom_map_comp_evalAtVertex]
  have hEvalSrcObj : (mapHomotopyCategory (evalAtVertex F C)).obj (HomotopyCategory.mk vDelta) =
      HomotopyCategory.mk (δL.app (op ⦋0⦌) F) :=
    (mapHomotopyCategory_obj_mk (evalAtVertex F C) vDelta).trans (congrArg HomotopyCategory.mk hEvalSrc)
  have hEvalTgtObj : (mapHomotopyCategory (evalAtVertex F C)).obj (HomotopyCategory.mk vColim) =
      HomotopyCategory.mk (L₂.app (op ⦋0⦌) F) :=
    (mapHomotopyCategory_obj_mk (evalAtVertex F C) vColim).trans (congrArg HomotopyCategory.mk hEvalTgt)
  have hMid : (mapHomotopyCategory (evalAtVertex F K)).map
        ((mapHomotopyCategory ((ihom K).map δ)).map
          ((adjK.homEquiv (HomotopyCategory.mk vId) (HomotopyCategory.mk vColim)).symm eU)) =
      eqToHom hObj1 ≫
        (mapHomotopyCategory δ).map
          (eqToHom hEvalSrcObj.symm ≫
            (mapHomotopyCategory (evalAtVertex F C)).map α ≫
            eqToHom hEvalTgtObj) ≫
        eqToHom hObj2.symm := by
    have hSrcObj : HomotopyCategory.mk vDelta =
        (mapHomotopyCategory ((ihom K).map δL)).obj (HomotopyCategory.mk vId) :=
      (congrArg HomotopyCategory.mk hSrc.symm).trans (mapHomotopyCategory_obj_mk ((ihom K).map δL) vId).symm
    let β := (adjK.homEquiv (HomotopyCategory.mk vId) (HomotopyCategory.mk vColim)).symm eU
    have hcongr := Functor.congr_hom hNatEv β
    dsimp only [Functor.comp_map] at hcongr
    have hα : (mapHomotopyCategory (evalAtVertex F C)).map α =
        (mapHomotopyCategory (evalAtVertex F C)).map (eqToHom hSrcObj) ≫
          (mapHomotopyCategory (evalAtVertex F C)).map β :=
      Functor.map_comp _ _ _
    have hαδ : (mapHomotopyCategory δ).map ((mapHomotopyCategory (evalAtVertex F C)).map α) =
        (mapHomotopyCategory δ).map ((mapHomotopyCategory (evalAtVertex F C)).map (eqToHom hSrcObj)) ≫
          (mapHomotopyCategory δ).map ((mapHomotopyCategory (evalAtVertex F C)).map β) := by
      rw [hα, Functor.map_comp]
    have hδ : (mapHomotopyCategory δ).map
          (eqToHom hEvalSrcObj.symm ≫
            (mapHomotopyCategory (evalAtVertex F C)).map α ≫
            eqToHom hEvalTgtObj) =
        (mapHomotopyCategory δ).map (eqToHom hEvalSrcObj.symm) ≫
          (mapHomotopyCategory δ).map ((mapHomotopyCategory (evalAtVertex F C)).map α) ≫
          (mapHomotopyCategory δ).map (eqToHom hEvalTgtObj) := by
      rw [Functor.map_comp, Functor.map_comp]
    rw [hcongr, hδ, hαδ]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hEvK0 : (mapHomotopyCategory (evalAtVertex F K)).map
          (adjK.unit.app (HomotopyCategory.mk vId)) ≫
        (mapHomotopyCategory (evalAtVertex F K)).map
          ((mapHomotopyCategory ((ihom K).map δ)).map
            ((adjK.homEquiv (HomotopyCategory.mk vId) (HomotopyCategory.mk vColim)).symm eU)) =
      (mapHomotopyCategory (evalAtVertex F K)).map eU := hEvK
  rw [hLHS1, hMid, hRHS1] at hEvK0
  have hEvK' := (cancel_epi (eqToHom hObj0)).1 (by
    simpa only [Category.assoc] using hEvK0)
  have h1 : eqToHom hObj1'.symm ≫ eqToHom hObj1 =
      eqToHom (mapHomotopyCategory_obj_mk δ (δL.app (op ⦋0⦌) F)).symm := by
    rw [eqToHom_trans]
  have h2 : eqToHom hObj2.symm =
      eqToHom (mapHomotopyCategory_obj_mk δ (L₂.app (op ⦋0⦌) F)) ≫ eqToHom hObj2'.symm := by
    rw [eqToHom_trans]
  rw [← Category.assoc (eqToHom hObj1'.symm), h1, h2] at hEvK'
  have hEvK'' : (HomotopyCategory.homMk (η.component F) ≫
        eqToHom (mapHomotopyCategory_obj_mk δ (δL.app (op ⦋0⦌) F)).symm ≫
        (mapHomotopyCategory δ).map
          (eqToHom hEvalSrcObj.symm ≫
            (mapHomotopyCategory (evalAtVertex F C)).map α ≫
            eqToHom hEvalTgtObj) ≫
        eqToHom (mapHomotopyCategory_obj_mk δ (L₂.app (op ⦋0⦌) F))) ≫
      eqToHom hObj2'.symm =
      HomotopyCategory.homMk (η₂.component F) ≫ eqToHom hObj2'.symm := by
    simpa only [Category.assoc] using hEvK'
  exact (cancel_mono (eqToHom hObj2'.symm)).1 hEvK''

/-- **Every colimit functor `colimitFunctorFromSection s` is left adjoint to the diagonal functor.**
For any `u`-small `J`, quasicategory `C : SSet.{u + 1}` admitting `u`-small colimits, and any
section `s` of `colimitDiagramRestriction J C`, `colimitFunctorFromSection s` is left adjoint to
`diagonalFunctor J C`. -/
theorem colimitFunctorFromSection_isQuasicategoryLeftAdjoint
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J]
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C)
    (s : functorSimplicialSet J C ⟶ (colimitDiagrams J C : SSet.{u + 1}))
    (hs : s ≫ colimitDiagramRestriction J C = 𝟙 (functorSimplicialSet J C)) :
    IsQuasicategoryLeftAdjoint (colimitFunctorFromSection s)
      (diagonalFunctor J C : C ⟶ functorSimplicialSet J C) := by
  let K := (ihom J).obj C
  let δ : C ⟶ K := diagonalFunctor J C
  let L : K ⟶ C := colimitFunctorIhom s
  let : K.Quasicategory := functorSimplicialSet_quasicategory J C
  obtain ⟨δL, hδL⟩ := exists_leftAdjoint_diagonalFunctor J hC
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation δL δ).1 hδL
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj K).Quasicategory := functorSimplicialSet_quasicategory K K
  obtain ⟨adjK, hadjK⟩ := η.exists_adjunction_postcompose hη K
  let vId : ((ihom K).obj K) _⦋0⦌ := (functorSimplicialSetVertexEquiv K K).symm (𝟙 K)
  let vColim : ((ihom K).obj C) _⦋0⦌ := (functorSimplicialSetVertexEquiv K C).symm L
  let vDelta : ((ihom K).obj C) _⦋0⦌ := (functorSimplicialSetVertexEquiv K C).symm δL
  have hSrc : ((ihom K).map δL).app (op ⦋0⦌) vId = vDelta := by
    have h1 := functionSpaceVertexEquiv_post (𝟙 K) δL
    rw [Category.id_comp, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h1
    exact h1
  have hTgt : ((ihom K).map δ).app (op ⦋0⦌) vColim =
      (functorSimplicialSetVertexEquiv K K).symm (L ≫ δ) := by
    have h1 := functionSpaceVertexEquiv_post L δ
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h1
    exact h1
  let eUnit0 := (functorSimplicialSetEdgeEquiv (𝟙 K) (L ≫ δ)).symm (colimitSectionUnit s hs)
  let eUnit : ((ihom K).obj K).Edge vId (((ihom K).map δ).app (op ⦋0⦌) vColim) :=
    { edge := eUnit0.edge
      src_eq := eUnit0.src_eq
      tgt_eq := eUnit0.tgt_eq.trans hTgt.symm }
  have heUnit : SSet.yonedaEquiv.symm eUnit.edge = curry (colimitSectionUnit s hs).h :=
    Equiv.apply_symm_apply _ _
  let α : HomotopyCategory.mk vDelta ⟶ HomotopyCategory.mk vColim :=
    eqToHom (congrArg HomotopyCategory.mk hSrc.symm) ≫
      (adjK.homEquiv (HomotopyCategory.mk vId) (HomotopyCategory.mk vColim)).symm
        (HomotopyCategory.homMk eUnit)
  have hαIso : IsIso α := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff α).2 fun F ↦ ?_
    let adj1 := ordinaryColimitAdjunction s hs
    have hEvalSrc : (evalAtVertex F C).app (op ⦋0⦌) vDelta = δL.app (op ⦋0⦌) F := by
      have h1 := evalAtVertex_app_functionSpaceVertexEquiv δL F
      rwa [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h1
    have hEvalTgt : (evalAtVertex F C).app (op ⦋0⦌) vColim = L.app (op ⦋0⦌) F := by
      have h1 := evalAtVertex_app_functionSpaceVertexEquiv L F
      rwa [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h1
    have hEvalId : (evalAtVertex F K).app (op ⦋0⦌) vId = F := by
      have h1 := evalAtVertex_app_functionSpaceVertexEquiv (𝟙 K) F
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h1
      exact h1
    have hEvalSrcObj : (mapHomotopyCategory (evalAtVertex F C)).obj (HomotopyCategory.mk vDelta) =
        HomotopyCategory.mk (δL.app (op ⦋0⦌) F) :=
      (mapHomotopyCategory_obj_mk (evalAtVertex F C) vDelta).trans (congrArg HomotopyCategory.mk hEvalSrc)
    have hEvalTgtObj : (mapHomotopyCategory (evalAtVertex F C)).obj (HomotopyCategory.mk vColim) =
        HomotopyCategory.mk (L.app (op ⦋0⦌) F) :=
      (mapHomotopyCategory_obj_mk (evalAtVertex F C) vColim).trans (congrArg HomotopyCategory.mk hEvalTgt)
    have hTri := colimitFunctorFromSection_eval_triangle η (colimitSectionUnit s hs) adjK hadjK
      vId vDelta vColim hSrc eUnit heUnit F hEvalId hEvalSrc hEvalTgt
    let f0 : HomotopyCategory.mk (δL.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk (L.app (op ⦋0⦌) F) :=
      eqToHom hEvalSrcObj.symm ≫
        (mapHomotopyCategory (evalAtVertex F C)).map α ≫
        eqToHom hEvalTgtObj
    let f : (mapHomotopyCategory δL).obj (HomotopyCategory.mk F) ⟶
        (mapHomotopyCategory L).obj (HomotopyCategory.mk F) :=
      eqToHom (mapHomotopyCategory_obj_mk δL F) ≫ f0 ≫
        eqToHom (mapHomotopyCategory_obj_mk L F).symm
    have hfIso : IsIso f := by
      let adjη := ordinaryAdjunction η hη
      have hUnitη : adjη.unit.app (HomotopyCategory.mk F) =
          HomotopyCategory.homMk (η.component F) := rfl
      have hUnitS : adj1.unit.app (HomotopyCategory.mk F) =
          HomotopyCategory.homMk ((colimitSectionUnit s hs).component F) :=
        ordinaryColimitAdjunction_unit_app s hs F
      have hTri' : adjη.unit.app (HomotopyCategory.mk F) ≫ (mapHomotopyCategory δ).map f =
          adj1.unit.app (HomotopyCategory.mk F) := by
        have hL1 : adjη.unit.app (HomotopyCategory.mk F) =
            HomotopyCategory.homMk (η.component F) ≫
              eqToHom (mapHomotopyCategory_obj_mk δ (δL.app (op ⦋0⦌) F)).symm ≫
              (mapHomotopyCategory δ).map (eqToHom (mapHomotopyCategory_obj_mk δL F).symm) := by
          rw [eqToHom_map, eqToHom_trans]
          exact hUnitη.trans (Category.comp_id _).symm
        have hR1 : adj1.unit.app (HomotopyCategory.mk F) =
            HomotopyCategory.homMk ((colimitSectionUnit s hs).component F) ≫
              eqToHom (mapHomotopyCategory_obj_mk δ (L.app (op ⦋0⦌) F)).symm ≫
              (mapHomotopyCategory δ).map (eqToHom (mapHomotopyCategory_obj_mk L F).symm) := by
          rw [eqToHom_map, eqToHom_trans]
          exact hUnitS.trans (Category.comp_id _).symm
        rw [hL1, hR1]
        dsimp only [f]
        simp only [Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        have hStep := congrArg (· ≫ eqToHom (mapHomotopyCategory_obj_mk δ (L.app (op ⦋0⦌) F)).symm ≫
          eqToHom (congrArg (mapHomotopyCategory δ).obj (mapHomotopyCategory_obj_mk L F).symm)) hTri
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hStep
      have hBijη (y : C.HomotopyCategory) : Function.Bijective (fun g :
            (mapHomotopyCategory δL).obj (HomotopyCategory.mk F) ⟶ y ↦
          adjη.unit.app (HomotopyCategory.mk F) ≫ (mapHomotopyCategory δ).map g) := by
        have hE : (fun g : (mapHomotopyCategory δL).obj (HomotopyCategory.mk F) ⟶ y ↦
              adjη.unit.app (HomotopyCategory.mk F) ≫ (mapHomotopyCategory δ).map g) =
            adjη.homEquiv (HomotopyCategory.mk F) y :=
          funext fun g ↦ (adjη.homEquiv_unit (HomotopyCategory.mk F) y g).symm
        rw [hE]
        exact (adjη.homEquiv (HomotopyCategory.mk F) y).bijective
      have hBijS (y : C.HomotopyCategory) : Function.Bijective (fun g :
            (mapHomotopyCategory L).obj (HomotopyCategory.mk F) ⟶ y ↦
          adj1.unit.app (HomotopyCategory.mk F) ≫ (mapHomotopyCategory δ).map g) := by
        have hE : (fun g : (mapHomotopyCategory L).obj (HomotopyCategory.mk F) ⟶ y ↦
              adj1.unit.app (HomotopyCategory.mk F) ≫ (mapHomotopyCategory δ).map g) =
            adj1.homEquiv (HomotopyCategory.mk F) y :=
          funext fun g ↦ (adj1.homEquiv_unit (HomotopyCategory.mk F) y g).symm
        rw [hE]
        exact (adj1.homEquiv (HomotopyCategory.mk F) y).bijective
      obtain ⟨g, hg⟩ := (hBijS ((mapHomotopyCategory δL).obj (HomotopyCategory.mk F))).2
        (adjη.unit.app (HomotopyCategory.mk F))
      dsimp only at hg
      refine ⟨g, (hBijη _).1 ?_, (hBijS _).1 ?_⟩
      · dsimp only
        rw [Functor.map_comp, ← Category.assoc, hTri', hg, (mapHomotopyCategory δ).map_id]
        exact (Category.comp_id _).symm
      · dsimp only
        rw [Functor.map_comp, ← Category.assoc, hg, hTri', (mapHomotopyCategory δ).map_id]
        exact (Category.comp_id _).symm
    have hEqα : (mapHomotopyCategory (evalAtVertex F C)).map α =
        eqToHom (hEvalSrcObj.trans (mapHomotopyCategory_obj_mk δL F).symm) ≫ f ≫
          eqToHom ((mapHomotopyCategory_obj_mk L F).trans hEvalTgtObj.symm) := by
      simp only [f, f0, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have hEvEq : LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation K C F =
        evalAtVertex F C := by
      rw [← Category.id_comp (evalAtVertex F C), comp_evalAtVertex, uncurry_id_eq_ev]
      rfl
    rw [hEvEq, hEqα]
    infer_instance
  have hHom : AreHomotopic δL L := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quot.sound
    have hVDelta : vDelta = SSet.functionSpaceVertexEquiv K C δL :=
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K C δL
    have hVColim : vColim = SSet.functionSpaceVertexEquiv K C L :=
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K C L
    let α' : HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K C δL) ⟶
        HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K C L) :=
      eqToHom (congrArg HomotopyCategory.mk hVDelta.symm) ≫ α ≫
        eqToHom (congrArg HomotopyCategory.mk hVColim)
    exact ⟨asIso α'⟩
  exact hδL.of_areHomotopic_left hHom

/-! ### Section 4: Left exactness of filtered colimits in ∞-topoi & geometric morphisms -/

/-- Left exactness is invariant under homotopy of functors when the source admits finite limits. -/
theorem isLeftExact_of_areHomotopic {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {F G : A ⟶ B} (h : AreHomotopic F G) (hF : IsLeftExact F) :
    IsLeftExact G := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hA] at hF ⊢
  exact fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hF K q hq)

/-- Every right adjoint between quasicategories whose source admits finite limits is left exact. -/
theorem isLeftExact_of_isQuasicategoryLeftAdjoint_right {C D : SSet.{u}}
    {L : C ⟶ D} {R : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint L R)
    (hD : AdmitsFiniteColimits D.op) : IsLeftExact R := by
  let : C.Quasicategory := adj.choose.sourceQuasicategory
  let : D.Quasicategory := adj.choose.targetQuasicategory
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hD R).2 fun _ _ q hq ↦
    adj.isLimitDiagram_comp q hq

/-- **Filtered colimits are left exact in every ∞-topos (HTT Proposition 5.3.3.3 + localization).**
Every ∞-topos `X` satisfies `HasLeftExactFilteredColimits X`: for every `u`-small filtered
simplicial set `J`, there is a left exact colimit functor `Fun(J, X) ⟶ X`. -/
theorem hasLeftExactFilteredColimits_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasLeftExactFilteredColimits.{u + 1, u} X := by
  intro J _ hJ
  let : X.Quasicategory := hX.quasicategory
  have hXcolim : AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  have hXfin : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -, -⟩ := id hX
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  let : P.Quasicategory := hAdj.choose.sourceQuasicategory
  let eP : P ≅ printedPresheaves C := uliftFunctorSelfIso.{u + 1} (printedPresheaves C)
  let : (printedPresheaves C).Quasicategory := quasicategory_of_iso' eP.symm
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom J).obj (printedPresheaves C)).Quasicategory :=
    functorSimplicialSet_quasicategory J _
  -- Step 1: `printedPresheaves C = Fun(ulift(Cᵒᵖ), 𝒮)` has left exact filtered colimits by
  -- HTT 5.3.3.3 (`hasLeftExactFilteredColimits_spaces`) and HTT 7.3.4.5
  -- (`hasLeftExactFilteredColimits_functorCategory`).
  have hP' : HasLeftExactFilteredColimits.{u + 1, u} (printedPresheaves C) :=
    hasLeftExactFilteredColimits_functorCategory ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
      spaces.{u} admitsFiniteColimits_op_spaces hasLeftExactFilteredColimits_spaces
  obtain ⟨LP⟩ := hP' J hJ
  have hP'colim : AdmitsSmallColimits.{u} (printedPresheaves C) :=
    fun {K} _ d ↦ exists_colimitDiagram_functorSpaces d
  have hColimAdj : IsQuasicategoryLeftAdjoint (colimitFunctorFromSection LP.chooseCone)
      (diagonalFunctor J (printedPresheaves C)) :=
    colimitFunctorFromSection_isQuasicategoryLeftAdjoint J hP'colim LP.chooseCone LP.restrict_chooseCone
  -- Step 2: Form the composite `F_colim = (R ≫ eP.hom)^J ≫ colim_J^{P(C)} ≫ eP.inv ≫ L`
  -- and prove `F_colim ⊣ δ_X` via `isQuasicategoryLeftAdjoint_of_fullyFaithful`.
  let R' : X ⟶ printedPresheaves C := R ≫ eP.hom
  let L' : printedPresheaves C ⟶ X := eP.inv ≫ L
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' :=
    hAdj.of_endpointIso eP.symm (Iso.refl X) (by simp [L']) (by simp [R'])
  have hR'ff : SimplicialMap.IsFullyFaithful R' :=
    SimplicialMap.IsFullyFaithful.comp hR
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.hom)).1
  have hCompAdj : IsQuasicategoryLeftAdjoint
      (colimitFunctorFromSection LP.chooseCone ≫ L')
      (R' ≫ diagonalFunctor J (printedPresheaves C)) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hColimAdj hAdj'
  let F_colim : (ihom J).obj X ⟶ X :=
    (ihom J).map R' ≫ colimitFunctorFromSection LP.chooseCone ≫ L'
  have hFAdj : IsQuasicategoryLeftAdjoint F_colim (diagonalFunctor J X) := by
    refine isQuasicategoryLeftAdjoint_of_fullyFaithful
      (i := (ihom J).map R') (j := 𝟙 X)
      (isFullyFaithful_ihom_map hR'ff)
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 X))).1
      hCompAdj ?_ ?_
    · rw [Category.comp_id]
      exact AreHomotopic.refl _
    · change AreHomotopic (𝟙 X ≫ R' ≫ diagonalFunctor J (printedPresheaves C))
        (diagonalFunctor J X ≫ (ihom J).map R')
      rw [Category.id_comp, ← diagonalFunctor_naturality J R']
      exact AreHomotopic.refl _
  -- Step 3: `F_colim` is a composite of three left exact functors, hence left exact!
  have hR'le : IsLeftExact R' := isLeftExact_of_isQuasicategoryLeftAdjoint_right hAdj' hXfin
  have hL'le : IsLeftExact L' := (isLeftExact_of_isIso eP.inv).comp hL
  have hFle : IsLeftExact F_colim :=
    (isLeftExact_ihom_map hXfin hR'le).comp (LP.leftExact.comp hL'le)
  -- Step 4: Any section `s` of `colimitDiagramRestriction J X` has `colimitFunctorFromSection s`
  -- homotopic to `F_colim` (by uniqueness of left adjoints), hence left exact!
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits (K := J) (X := X) (fun d ↦ hXcolim d)
  have hsAdj : IsQuasicategoryLeftAdjoint (colimitFunctorFromSection s) (diagonalFunctor J X) :=
    colimitFunctorFromSection_isQuasicategoryLeftAdjoint J hXcolim s hs
  have hHom : AreHomotopic F_colim (colimitFunctorFromSection s) :=
    hFAdj.areHomotopic_of_commonRightAdjoint hsAdj
  exact ⟨⟨s, hs, isLeftExact_of_areHomotopic (admitsFiniteColimits_op_ihom J X hXfin) hHom hFle⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 7.3.1.5 (left exactness of `δ_!`).** For any ∞-topos `X`, any `u`-small filtered
simplicial set `J`, and any left adjoint `δ_! : Fun(J, X) ⟶ X` of the diagonal functor `δ`,
`δ_!` is left exact. -/
theorem isLeftExact_leftAdjoint_diagonalFunctor_of_isFiltered {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J]
    (hJ : IsFiltered J) {δL : (ihom J).obj X ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint δL (diagonalFunctor J X)) :
    IsLeftExact δL := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory hX
  let : (functorSimplicialSet J X).Quasicategory := functorSimplicialSet_quasicategory J X
  obtain ⟨LX⟩ := hasLeftExactFilteredColimits_of_isInfinityTopos hX J hJ
  have hLXAdj : IsQuasicategoryLeftAdjoint (colimitFunctorFromSection LX.chooseCone)
      (diagonalFunctor J X) :=
    colimitFunctorFromSection_isQuasicategoryLeftAdjoint J (IsInfinityTopos.admitsSmallColimits hX)
      LX.chooseCone LX.restrict_chooseCone
  exact isLeftExact_of_areHomotopic
    (admitsFiniteColimits_op_ihom J X (IsInfinityTopos.admitsFiniteColimits_op hX))
    (hLXAdj.areHomotopic_of_commonRightAdjoint hAdj) LX.leftExact

/-- **HTT Remark 7.3.1.5, first geometric morphism `δ : X ⟶ Fun(J, X)`.** For any ∞-topos `X` and
any small filtered ∞-category `J`, the diagonal functor `δ : X ⟶ Fun(J, X)` is the pushforward of
a geometric morphism whose inverse image is the left exact colimit functor `δ_! : Fun(J, X) ⟶ X`. -/
@[expose]
def diagonalGeometricMorphism {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] (hJ : IsFiltered J) :
    GeometricMorphism.{u, u + 1} X ((ihom J).obj X) :=
  letI : X.Quasicategory := IsInfinityTopos.quasicategory hX
  let hEx := exists_leftAdjoint_diagonalFunctor J (IsInfinityTopos.admitsSmallColimits hX)
  { sourceTopos := hX
    targetTopos := isInfinityTopos_functorSimplicialSet hX J
    pushforward := diagonalFunctor J X
    inverseImage := hEx.choose
    adjunction := hEx.choose_spec
    leftExact := isLeftExact_leftAdjoint_diagonalFunctor_of_isFiltered hX J hJ hEx.choose_spec }

/-- **HTT Remark 7.3.1.5, second geometric morphism `δ_* : Fun(J, X) ⟶ X`.** For any ∞-topos `X`
and any small ∞-category `J` (not necessarily filtered), the limit functor `δ_* : Fun(J, X) ⟶ X`
is the pushforward of a geometric morphism whose inverse image is the left exact diagonal functor
`δ : X ⟶ Fun(J, X)`. -/
@[expose]
def limitGeometricMorphism {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] :
    GeometricMorphism.{u, u + 1} ((ihom J).obj X) X :=
  letI : X.Quasicategory := IsInfinityTopos.quasicategory hX
  let hEx := exists_rightAdjoint_diagonalFunctor hX J
  { sourceTopos := isInfinityTopos_functorSimplicialSet hX J
    targetTopos := hX
    pushforward := hEx.choose
    inverseImage := diagonalFunctor J X
    adjunction := hEx.choose_spec
    leftExact := isLeftExact_diagonalFunctor J X (IsInfinityTopos.admitsFiniteColimits_op hX) }

/-- The composite geometric morphism `X —δ→ Fun(J, X) —δ_*→ X` of HTT Remark 7.3.1.5. -/
@[expose]
def diagonalLimitComposite {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] (hJ : IsFiltered J) :
    GeometricMorphism.{u, u + 1} X X :=
  (diagonalGeometricMorphism hX J hJ).comp (limitGeometricMorphism hX J)

/-! ### Section 5: Base-change rectangle and left-adjointability criterion (HTT Remark 7.3.1.5) -/

/-- Canonical natural isomorphism on homotopy categories witnessing the strict commutativity
`δ_X ≫ p^J = p ≫ δ_Y` of the left square of HTT Remark 7.3.1.5. -/
@[expose]
def leftSquareIso (J : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    mapHomotopyCategory (diagonalFunctor J X) ⋙ mapHomotopyCategory ((ihom J).map p) ≅
      mapHomotopyCategory p ⋙ mapHomotopyCategory (diagonalFunctor J Y) :=
  eqToIso (by
    change Cat.Hom.toFunctor (SSet.hoFunctor.map _ ≫ SSet.hoFunctor.map _) =
      Cat.Hom.toFunctor (SSet.hoFunctor.map _ ≫ SSet.hoFunctor.map _)
    rw [← SSet.hoFunctor.map_comp, ← SSet.hoFunctor.map_comp, diagonalFunctor_naturality J p])

/-- Preservation of all `J`-indexed ∞-categorical colimit diagrams by a map `p : X ⟶ Y`. -/
@[expose]
def PreservesColimitsOfShape (J : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ c : simplicialRightCone J ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ p)

/-- A left fibration into a quasicategory reflects isomorphisms in the homotopy category
(HTT Proposition 2.1.1.5). -/
private theorem isIso_of_isIso_map_of_isLeftFibration {E B : SSet.{u}} [B.Quasicategory]
    {p : E ⟶ B} (hp : IsLeftFibration p) {x y : E.HomotopyCategory} (f : x ⟶ y)
    (hf : IsIso ((mapHomotopyCategory p).map f)) : IsIso f := by
  let : InnerFibration p :=
    (SSet.innerFibration_iff p).2
      (LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
        ((isLeftFibration_iff_leftFibrations p).1 hp))
  let : E.Quasicategory := quasicategory_of_innerFibration p
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
      let e' : E.Edge x y := Edge.mk e.edge e.src_eq e.tgt_eq
      have he' : HomotopyCategory.homMk e' = f := he
      rw [← he', mapHomotopyCategory_map_homMk] at hf
      rw [← he']
      exact isIso_homMk_of_isLeftFibration p hp e' hf

set_option backward.isDefEq.respectTransparency false in
/-- Helper: the two 2-simplices `τ₁, τ₂` in `Fun(J, Y)` built from a 1-simplex `E : J ⋆ Δ[1] ⟶ Y`
witness `nat(q₁) ≫ δ(u₀) = nat(q₂)` in `Fun(J, Y).HomotopyCategory`. -/
private theorem coconeComparison_triangle_eq {J Y : SSet.{u}} [Y.Quasicategory]
    {q₁ q₂ : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ Y}
    (hBase : colimitConeDiagram q₁ = colimitConeDiagram q₂)
    (E : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ Y)
    (hEInl : simplicialJoinInl J (Δ[1] : SSet.{u}) ≫ E = colimitConeDiagram q₁)
    (hE0 : simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ E = q₁)
    (hE1 : simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ E = q₂)
    (eApex : Y.Edge (colimitConeApex q₁) (colimitConeApex q₂))
    (hER : simplicialJoinInr J (Δ[1] : SSet.{u}) ≫ E = SSet.yonedaEquiv.symm eApex.edge) :
    let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
    HomotopyCategory.homMk (colimitConeNatTransEdge q₁) ≫
        HomotopyCategory.homMk (eApex.map (diagonalFunctor J Y)) =
      eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J Y d)) hBase) ≫
        HomotopyCategory.homMk (colimitConeNatTransEdge q₂) := by
  intro _
  let F := colimitConeDiagram q₁
  let σ₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
  let τ₁ : (Δ[2] : SSet.{u}) ⟶ (ihom J).obj Y :=
    curry (lift (lift (fst J (Δ[2] : SSet.{u})) (snd J Δ[2] ≫ σ₀)) (snd J Δ[2] ≫ σ₁) ≫
      fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E)
  let τ₂ : (Δ[2] : SSet.{u}) ⟶ (ihom J).obj Y :=
    curry (lift (lift (fst J (Δ[2] : SSet.{u})) (snd J Δ[2] ≫ σ₁)) (snd J Δ[2] ≫ σ₀) ≫
      fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E)
  let diagEdge : (Δ[1] : SSet.{u}) ⟶ (ihom J).obj Y :=
    curry (lift (lift (fst J (Δ[1] : SSet.{u})) (snd J Δ[1])) (snd J Δ[1]) ≫
      fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E)
  obtain ⟨hδ2_σ1, hδ2_σ0, hδ0_σ1, hδ0_σ0, hδ1_σ1, hδ1_σ0⟩ := stdSimplex_δ_comp_σ.{u}
  have hτ₁_2 : stdSimplex.δ (2 : Fin 3) ≫ τ₁ = colimitConeNaturalTransformation q₁ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, colimitConeNaturalTransformation, uncurry_curry,
      ← hE0, ← Category.assoc, ← Category.assoc, coneEdgeShape, Category.assoc,
      Category.assoc (lift _ _) (fatJoinCylinderComparison J Δ[0]),
      ← fatJoinCylinderComparison_naturality_assoc (𝟙 J) (stdSimplex.δ (1 : Fin 2)),
      ← Category.assoc (lift _ _)]
    change _ ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E =
      _ ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E
    refine congrArg (· ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · dsimp only [σ₀]
        simp only [Category.assoc, lift_snd, lift_fst, whiskerLeft_snd_assoc,
          whiskerRight_fst_assoc, tensorHom_snd,
          stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [hδ2_σ0, SSet.comp_const]
    · dsimp only [σ₁]
      simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerRight_snd,
        hδ2_σ1, Category.comp_id]
  have hτ₁_0 : stdSimplex.δ (0 : Fin 3) ≫ τ₁ =
      SSet.yonedaEquiv.symm (eApex.map (diagonalFunctor J Y)).edge := by
    apply uncurry_injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_natural_left,
      uncurry_curry, diagonalFunctor, uncurry_curry, ← hER]
    have h1 : (J ◁ stdSimplex.δ (0 : Fin 3)) ≫
        lift (lift (fst J Δ[2]) (snd J Δ[2] ≫ σ₀)) (snd J Δ[2] ≫ σ₁) = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · dsimp only [σ₀]
          simp only [Category.assoc, lift_fst, lift_snd, whiskerLeft_snd_assoc,
            SSet.ι₁, Category.id_comp, hδ0_σ0, Category.comp_id]
      · dsimp only [σ₁]
        simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₁]
        rw [hδ0_σ1, SSet.comp_const]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc,
      ι₁_fatJoinCylinderComparison_assoc]
    simp
  have hτ₁_1 : stdSimplex.δ (1 : Fin 3) ≫ τ₁ = diagEdge := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · dsimp only [σ₀]; simp [hδ1_σ0]
    · dsimp only [σ₁]; simp [hδ1_σ1]
  have hτ₂_2 : stdSimplex.δ (2 : Fin 3) ≫ τ₂ =
      SSet.const (SSet.functionSpaceVertexEquiv J Y F) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (J ◁ stdSimplex.δ (2 : Fin 3)) ≫
        lift (lift (fst J Δ[2]) (snd J Δ[2] ≫ σ₁)) (snd J Δ[2] ≫ σ₀) = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · dsimp only [σ₁]
          simp only [Category.assoc, lift_fst, lift_snd, whiskerLeft_snd_assoc,
            SSet.ι₀, Category.id_comp, hδ2_σ1, Category.comp_id]
      · dsimp only [σ₀]
        simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.ι₀]
        rw [hδ2_σ0, SSet.comp_const]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc,
      ι₀_fatJoinCylinderComparison_assoc, hEInl]
    exact (const_functionSpaceVertexEquiv_uncurry F (Δ[1] : SSet.{u})).symm
  have hτ₂_0 : stdSimplex.δ (0 : Fin 3) ≫ τ₂ = colimitConeNaturalTransformation q₂ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, colimitConeNaturalTransformation, uncurry_curry,
      ← hE1, ← Category.assoc, ← Category.assoc, coneEdgeShape, Category.assoc,
      Category.assoc (lift _ _) (fatJoinCylinderComparison J Δ[0]),
      ← fatJoinCylinderComparison_naturality_assoc (𝟙 J) (stdSimplex.δ (0 : Fin 2)),
      ← Category.assoc (lift _ _)]
    change _ ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E =
      _ ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E
    refine congrArg (· ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · dsimp only [σ₁]
        simp only [Category.assoc, lift_snd, lift_fst, whiskerLeft_snd_assoc,
          whiskerRight_fst_assoc, tensorHom_snd,
          stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [hδ0_σ1, SSet.comp_const]
    · dsimp only [σ₀]
      simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerRight_snd,
        hδ0_σ0, Category.comp_id]
  have hτ₂_1 : stdSimplex.δ (1 : Fin 3) ≫ τ₂ = diagEdge := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ fatJoinCylinderComparison J (Δ[1] : SSet.{u}) ≫ E) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · dsimp only [σ₁]; simp [hδ1_σ1]
    · dsimp only [σ₀]; simp [hδ1_σ0]
  let Fv := SSet.functionSpaceVertexEquiv J Y F
  let diagE : ((ihom J).obj Y).Edge Fv ((diagonalFunctor J Y).app (op ⦋0⦌) (colimitConeApex q₂)) :=
    { edge := SSet.yonedaEquiv diagEdge
      src_eq := by
        have h := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) hτ₂_1
        have hσ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        rw [← Category.assoc, hσ, Category.assoc, hτ₂_2, SSet.comp_const,
          SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at h
        exact h.symm
      tgt_eq := by
        have h := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) hτ₂_1
        have hσ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        rw [← Category.assoc, hσ, Category.assoc, hτ₂_0,
          stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
        exact h.symm.trans (colimitConeNatTransEdge q₂).tgt_eq }
  have hComp1 : HomotopyCategory.homMk (colimitConeNatTransEdge q₁) ≫
      HomotopyCategory.homMk (eApex.map (diagonalFunctor J Y)) = HomotopyCategory.homMk diagE :=
    HomotopyCategory.homMk_comp_homMk
      { simplex := SSet.yonedaEquiv τ₁
        d₂ := by
          change ((ihom J).obj Y).δ 2 (SSet.yonedaEquiv τ₁) = SSet.yonedaEquiv (colimitConeNaturalTransformation q₁)
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁_2]
        d₀ := by
          change ((ihom J).obj Y).δ 0 (SSet.yonedaEquiv τ₁) = (eApex.map (diagonalFunctor J Y)).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁_0, Equiv.apply_symm_apply]
        d₁ := by
          change ((ihom J).obj Y).δ 1 (SSet.yonedaEquiv τ₁) = SSet.yonedaEquiv diagEdge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₁_1] }
  have hComp2 : 𝟙 (HomotopyCategory.mk Fv) ≫
      eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J Y d)) hBase) ≫
      HomotopyCategory.homMk (colimitConeNatTransEdge q₂) = HomotopyCategory.homMk diagE := by
    let e2 : ((ihom J).obj Y).Edge Fv ((diagonalFunctor J Y).app (op ⦋0⦌) (colimitConeApex q₂)) :=
      { edge := (colimitConeNatTransEdge q₂).edge
        src_eq := (colimitConeNatTransEdge q₂).src_eq.trans (congrArg _ hBase.symm)
        tgt_eq := (colimitConeNatTransEdge q₂).tgt_eq }
    have hCast : eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J Y d)) hBase) ≫
          HomotopyCategory.homMk (colimitConeNatTransEdge q₂) = HomotopyCategory.homMk e2 := by
      have hc : ∀ {a₁ a₂ b : ((ihom J).obj Y) _⦋0⦌} (ha : a₁ = a₂)
          (e' : ((ihom J).obj Y).Edge a₂ b) (e'' : ((ihom J).obj Y).Edge a₁ b),
          e'.edge = e''.edge →
          eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk e' = HomotopyCategory.homMk e'' := by
        rintro a _ b rfl e' e'' he
        simp only [eqToHom_refl, Category.id_comp]
        congr 1; ext; exact he
      exact hc (congrArg (SSet.functionSpaceVertexEquiv J Y) hBase) _ e2 rfl
    rw [hCast, ← HomotopyCategory.homMk_id]
    exact HomotopyCategory.homMk_comp_homMk
      { simplex := SSet.yonedaEquiv τ₂
        d₂ := by
          change ((ihom J).obj Y).δ 2 (SSet.yonedaEquiv τ₂) = (Edge.id Fv).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂_2]
          exact yonedaEquiv_const_eq_edgeId Fv
        d₀ := by
          change ((ihom J).obj Y).δ 0 (SSet.yonedaEquiv τ₂) = SSet.yonedaEquiv (colimitConeNaturalTransformation q₂)
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂_0]
        d₁ := by
          change ((ihom J).obj Y).δ 1 (SSet.yonedaEquiv τ₂) = SSet.yonedaEquiv diagEdge
          rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂_1] }
  rw [hComp1, ← hComp2, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Given two cocones `q₁, q₂ : J▹ ⟶ Y` with the same base `F : J ⟶ Y` where `q₁` is a colimit
diagram, let `u : colim q₁ ⟶ apex q₂` be the unique morphism in `Y.HomotopyCategory` making
`nat(q₁) ≫ δ(u) = nat(q₂)`. Then `q₂` is a genuine ∞-categorical colimit diagram if and only if
`u` is an isomorphism in `Y.HomotopyCategory`. -/
private theorem isColimitDiagram_iff_isIso_coconeComparison {J Y : SSet.{u}} [Y.Quasicategory]
    {q₁ q₂ : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ Y}
    (hBase : colimitConeDiagram q₁ = colimitConeDiagram q₂)
    (hq₁ : IsColimitDiagram q₁)
    (u : HomotopyCategory.mk (colimitConeApex q₁) ⟶ HomotopyCategory.mk (colimitConeApex q₂))
    (hu : HomotopyCategory.homMk (colimitConeNatTransEdge q₁) ≫
        eqToHom (mapHomotopyCategory_obj_mk (diagonalFunctor J Y) (colimitConeApex q₁)).symm ≫
        (mapHomotopyCategory (diagonalFunctor J Y)).map u =
      eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J Y d)) hBase) ≫
        HomotopyCategory.homMk (colimitConeNatTransEdge q₂) ≫
        eqToHom (mapHomotopyCategory_obj_mk (diagonalFunctor J Y) (colimitConeApex q₂)).symm) :
    IsColimitDiagram q₂ ↔ IsIso u := by
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
  let F := colimitConeDiagram q₁
  let : (simplicialUndercategory F).Quasicategory := quasicategory_simplicialUndercategory F
  let v₁ : (simplicialUndercategory F) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv F).symm ⟨q₁, rfl⟩
  let v₂ : (simplicialUndercategory F) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv F).symm ⟨q₂, hBase.symm⟩
  have hv₁ : SimplicialMap.IsHInitial v₁ := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    simpa only [v₁, Equiv.apply_symm_apply] using hq₁
  have hv₂_iff : IsColimitDiagram q₂ ↔ SimplicialMap.IsHInitial v₂ := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    simp only [v₂, Equiv.apply_symm_apply]
  obtain ⟨init₁⟩ := hv₁.isInitial_homotopyCategory
  let α : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk v₂ := init₁.to (HomotopyCategory.mk v₂)
  obtain ⟨eα, heα⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom α
  let proj := simplicialUndercategoryProjection F
  have hProjV₁ : proj.app (op ⦋0⦌) v₁ = colimitConeApex q₁ := by
    have h := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv F (SSet.yonedaEquiv.symm v₁))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h.trans (congrArg (fun d ↦ SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ d.val))
      ((simplicialUndercategoryVertexEquiv F).apply_symm_apply ⟨q₁, rfl⟩))
  have hProjV₂ : proj.app (op ⦋0⦌) v₂ = colimitConeApex q₂ := by
    have h := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv F (SSet.yonedaEquiv.symm v₂))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h.trans (congrArg (fun d ↦ SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ d.val))
      ((simplicialUndercategoryVertexEquiv F).apply_symm_apply ⟨q₂, hBase.symm⟩))
  let u₀ : HomotopyCategory.mk (colimitConeApex q₁) ⟶ HomotopyCategory.mk (colimitConeApex q₂) :=
    eqToHom (congrArg HomotopyCategory.mk hProjV₁.symm) ≫
      (mapHomotopyCategory proj).map α ≫
      eqToHom (congrArg HomotopyCategory.mk hProjV₂)
  have hu₀_eq : u₀ = u := by
    apply (bijective_colimitConeNatTransEdge_comp q₁ hq₁ (colimitConeApex q₂)).1
    dsimp only
    rw [hu]
    let E : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ Y :=
      (simplicialUndercategoryHomEquiv F (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm eα.edge)).val
    have hEInl : simplicialJoinInl J (Δ[1] : SSet.{u}) ≫ E = F :=
      (simplicialUndercategoryHomEquiv F (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm eα.edge)).property
    have hE0 : simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ E = q₁ := by
      have h0 : SSet.yonedaEquiv.symm v₁ = stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eα.edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact eα.src_eq.symm
      have h1 := simplicialUndercategoryHomEquiv_naturality F (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm eα.edge)
      rw [← h0] at h1
      have h2 := (simplicialUndercategoryVertexEquiv F).apply_symm_apply ⟨q₁, rfl⟩
      exact h1.symm.trans (congrArg Subtype.val h2)
    have hE1 : simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ E = q₂ := by
      have h0 : SSet.yonedaEquiv.symm v₂ = stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eα.edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact eα.tgt_eq.symm
      have h1 := simplicialUndercategoryHomEquiv_naturality F (stdSimplex.δ (0 : Fin 2))
        (SSet.yonedaEquiv.symm eα.edge)
      rw [← h0] at h1
      have h2 := (simplicialUndercategoryVertexEquiv F).apply_symm_apply ⟨q₂, hBase.symm⟩
      exact h1.symm.trans (congrArg Subtype.val h2)
    let eApex : Y.Edge (colimitConeApex q₁) (colimitConeApex q₂) :=
      { edge := (eα.map proj).edge
        src_eq := (eα.map proj).src_eq.trans hProjV₁
        tgt_eq := (eα.map proj).tgt_eq.trans hProjV₂ }
    have hER : simplicialJoinInr J (Δ[1] : SSet.{u}) ≫ E = SSet.yonedaEquiv.symm eApex.edge := by
      change simplicialJoinInr J (Δ[1] : SSet.{u}) ≫ E = SSet.yonedaEquiv.symm (eα.map proj).edge
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (simplicialUndercategoryProjection_homEquiv F (SSet.yonedaEquiv.symm eα.edge)).symm
    have hU0 : (mapHomotopyCategory (diagonalFunctor J Y)).map u₀ =
        HomotopyCategory.homMk (eApex.map (diagonalFunctor J Y)) := by
      dsimp only [u₀]
      rw [Functor.map_comp, Functor.map_comp, ← heα, mapHomotopyCategory_map_homMk,
        mapHomotopyCategory_map_homMk]
      simp only [eqToHom_map]
      have hCast : ∀ {a₁ a₂ b₁ b₂ : ((ihom J).obj Y) _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (e₁ : ((ihom J).obj Y).Edge a₁ b₁) (e₂ : ((ihom J).obj Y).Edge a₂ b₂),
          e₁.edge = e₂.edge →
          eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk e₁ ≫
            eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk e₂ := by
        rintro a _ b _ rfl rfl e₁ e₂ he
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        congr 1; ext; exact he
      exact hCast (congrArg ((diagonalFunctor J Y).app (op ⦋0⦌)) hProjV₁)
        (congrArg ((diagonalFunctor J Y).app (op ⦋0⦌)) hProjV₂) _ _ rfl
    rw [hU0]
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      coconeComparison_triangle_eq hBase E hEInl hE0 hE1 eApex hER
  rw [← hu₀_eq]
  have hIsoU₀ : IsIso u₀ ↔ IsIso ((mapHomotopyCategory proj).map α) := by
    constructor
    · intro h
      have h1 : (mapHomotopyCategory proj).map α =
          eqToHom (congrArg HomotopyCategory.mk hProjV₁) ≫ u₀ ≫
            eqToHom (congrArg HomotopyCategory.mk hProjV₂.symm) := by
        simp [u₀, Category.assoc]
      rw [h1]; infer_instance
    · intro _; dsimp only [u₀]; infer_instance
  rw [hv₂_iff, hIsoU₀]
  constructor
  · intro hv₂
    obtain ⟨init₂⟩ := hv₂.isInitial_homotopyCategory
    have hαIso : IsIso α := by
      have : α = (init₁.uniqueUpToIso init₂).hom := init₁.hom_ext _ _
      rw [this]; infer_instance
    infer_instance
  · intro hMapIso
    have hαIso : IsIso α :=
      isIso_of_isIso_map_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection F)
        α hMapIso
    exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (@asIso _ _ _ _ _ hαIso)).1 hv₁

/-- Helper: at a vertex `F : Fun(J, X) _⦋0⦌`, the push-pull component of the left square is an
isomorphism iff `p` preserves the chosen colimit cocone `sX(F)`. -/
private theorem pushPullTransform_leftSquare_isIso_iff
    {J X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (sX : functorSimplicialSet J X ⟶ (colimitDiagrams J X : SSet.{u}))
    (hsX : sX ≫ colimitDiagramRestriction J X = 𝟙 (functorSimplicialSet J X))
    (sY : functorSimplicialSet J Y ⟶ (colimitDiagrams J Y : SSet.{u}))
    (hsY : sY ≫ colimitDiagramRestriction J Y = 𝟙 (functorSimplicialSet J Y))
    (p : X ⟶ Y) (F : ((ihom J).obj X) _⦋0⦌) :
    let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
    let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
    let adjX := ordinaryColimitAdjunction sX hsX
    let adjY := ordinaryColimitAdjunction sY hsY
    let ηSq := (leftSquareIso J p).hom
    IsIso ((pushPullTransform adjY adjX ηSq).app (HomotopyCategory.mk F)) ↔
      IsColimitDiagram
        (functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) X
          ((sX ≫ (colimitDiagrams J X).ι).app (op ⦋0⦌) F) ≫ p) := by
  intro _ _ adjX adjY ηSq
  let F' : (functorSimplicialSet J X) _⦋0⦌ := F
  let qX := functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) X
    ((sX ≫ (colimitDiagrams J X).ι).app (op ⦋0⦌) F')
  let pF : ((ihom J).obj Y) _⦋0⦌ := ((ihom J).map p).app (op ⦋0⦌) F
  let pF' : (functorSimplicialSet J Y) _⦋0⦌ := pF
  let qY := functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) Y
    ((sY ≫ (colimitDiagrams J Y).ι).app (op ⦋0⦌) pF')
  obtain ⟨hBaseX0, -, hApexX0⟩ := colimitFunctorFromSection_vertex (K := J) (C := X) hsX F'
  obtain ⟨hBaseY0, hqY, hApexY0⟩ := colimitFunctorFromSection_vertex (K := J) (C := Y) hsY pF'
  have hBaseX : colimitConeDiagram qX = functorSimplicialSetVertexEquiv J X F' := hBaseX0
  have hBaseY : colimitConeDiagram qY = functorSimplicialSetVertexEquiv J Y pF' := hBaseY0
  have hBaseEq : colimitConeDiagram qY = colimitConeDiagram (qX ≫ p) := by
    rw [hBaseY, show colimitConeDiagram (qX ≫ p) = colimitConeDiagram qX ≫ p from
      (Category.assoc _ _ _).symm, hBaseX]
    apply (functorSimplicialSetVertexEquiv J Y).symm.injective
    rw [Equiv.symm_apply_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have h1 := functionSpaceVertexEquiv_post (functorSimplicialSetVertexEquiv J X F') p
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.symm_apply_apply] at h1
    exact h1
  have hApexX : (colimitFunctorIhom sX).app (op ⦋0⦌) F =
      SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ qX) := hApexX0
  have hApexY : colimitConeApex qY = (colimitFunctorIhom sY).app (op ⦋0⦌) pF := hApexY0.symm
  have hApexXp : colimitConeApex (qX ≫ p) = p.app (op ⦋0⦌) ((colimitFunctorIhom sX).app (op ⦋0⦌) F) := by
    rw [hApexX, colimitConeApex, ← Category.assoc, SSet.yonedaEquiv_comp]
  have hApexYObj : HomotopyCategory.mk (colimitConeApex qY) =
      (mapHomotopyCategory ((ihom J).map p) ⋙ mapHomotopyCategory (colimitFunctorIhom sY)).obj
        (HomotopyCategory.mk F) :=
    (congrArg HomotopyCategory.mk hApexY).trans
      ((mapHomotopyCategory_obj_mk (colimitFunctorIhom sY) pF).symm.trans
        (congrArg (mapHomotopyCategory (colimitFunctorIhom sY)).obj
          (mapHomotopyCategory_obj_mk ((ihom J).map p) F).symm))
  have hApexXpObj : HomotopyCategory.mk (colimitConeApex (qX ≫ p)) =
      (mapHomotopyCategory (colimitFunctorIhom sX) ⋙ mapHomotopyCategory p).obj
        (HomotopyCategory.mk F) :=
    (congrArg HomotopyCategory.mk hApexXp).trans
      ((mapHomotopyCategory_obj_mk p _).symm.trans
        (congrArg (mapHomotopyCategory p).obj
          (mapHomotopyCategory_obj_mk (colimitFunctorIhom sX) F).symm))
  have hδY : HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) (colimitConeApex qY)) =
      (mapHomotopyCategory (diagonalFunctor J Y)).obj (HomotopyCategory.mk (colimitConeApex qY)) :=
    (mapHomotopyCategory_obj_mk (diagonalFunctor J Y) (colimitConeApex qY)).symm
  have hδXp : HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) (colimitConeApex (qX ≫ p))) =
      (mapHomotopyCategory (diagonalFunctor J Y)).obj (HomotopyCategory.mk (colimitConeApex (qX ≫ p))) :=
    (mapHomotopyCategory_obj_mk (diagonalFunctor J Y) (colimitConeApex (qX ≫ p))).symm
  let γ := (pushPullTransform adjY adjX ηSq).app (HomotopyCategory.mk F)
  let u : HomotopyCategory.mk (colimitConeApex qY) ⟶ HomotopyCategory.mk (colimitConeApex (qX ≫ p)) :=
    eqToHom hApexYObj ≫ γ ≫ eqToHom hApexXpObj.symm
  have hu : HomotopyCategory.homMk (colimitConeNatTransEdge qY) ≫
      eqToHom hδY ≫
      (mapHomotopyCategory (diagonalFunctor J Y)).map u =
    eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J Y d)) hBaseEq) ≫
      HomotopyCategory.homMk (colimitConeNatTransEdge (qX ≫ p)) ≫
      eqToHom hδXp := by
    have hAdjEq := adj_homEquiv_pushPullTransform adjY adjX ηSq (HomotopyCategory.mk F)
    rw [Adjunction.homEquiv_unit] at hAdjEq
    have hUY := ordinaryColimitAdjunction_unit_app sY hsY pF
    have hUX := ordinaryColimitAdjunction_unit_app sX hsX F
    have hEY := colimitSectionUnit_component_edge sY hsY pF
    have hEX := colimitSectionUnit_component_edge sX hsX F
    have hNatPost : colimitConeNaturalTransformation (qX ≫ p) =
        colimitConeNaturalTransformation qX ≫ (ihom J).map p := by
      rw [colimitConeNaturalTransformation, colimitConeNaturalTransformation,
        ← curry_natural_right, Category.assoc]
    have hMapEX : (((colimitSectionUnit sX hsX).component F).map ((ihom J).map p)).edge =
        (colimitConeNatTransEdge (qX ≫ p)).edge := by
      rw [Edge.map_edge, hEX, ← SSet.yonedaEquiv_comp, ← hNatPost]
      rfl
    have hFvY : SSet.functionSpaceVertexEquiv J Y (colimitConeDiagram qY) = pF := by
      rw [hBaseY, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv J Y) pF'
    have hObjPF : (mapHomotopyCategory ((ihom J).map p)).obj (HomotopyCategory.mk F) =
        HomotopyCategory.mk pF :=
      mapHomotopyCategory_obj_mk ((ihom J).map p) F
    have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : ((ihom J).obj Y) _⦋0⦌}
        (ha : a₁ = a₂) (hb : b₁ = b₂)
        (e₁ : ((ihom J).obj Y).Edge a₁ b₁)
        (e₂ : ((ihom J).obj Y).Edge a₂ b₂),
        e₁.edge = e₂.edge →
        HomotopyCategory.homMk e₁ =
          eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk e₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro a _ b _ rfl rfl e₁ e₂ he
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      congr 1; ext; exact he
    have hE1 : adjY.unit.app ((mapHomotopyCategory ((ihom J).map p)).obj (HomotopyCategory.mk F)) =
        eqToHom (hObjPF.trans (congrArg HomotopyCategory.mk hFvY.symm)) ≫
          HomotopyCategory.homMk (colimitConeNatTransEdge qY) ≫
          eqToHom hδY ≫
          (mapHomotopyCategory (diagonalFunctor J Y)).map (eqToHom hApexYObj) := by
      have hMap : eqToHom hδY ≫ (mapHomotopyCategory (diagonalFunctor J Y)).map (eqToHom hApexYObj) =
          eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) z)) hApexY) := by
        rw [eqToHom_map, eqToHom_trans]
        rfl
      have hCore := hEdgeCast hFvY.symm (congrArg ((diagonalFunctor J Y).app (op ⦋0⦌)) hApexY.symm)
        ((colimitSectionUnit sY hsY).component pF) (colimitConeNatTransEdge qY) hEY
      rw [← hMap] at hCore
      exact hUY.trans hCore
    have hE2 : (mapHomotopyCategory ((ihom J).map p)).map
            (adjX.unit.app (HomotopyCategory.mk F)) ≫
          ηSq.app ((mapHomotopyCategory (colimitFunctorIhom sX)).obj
            (HomotopyCategory.mk F)) =
        eqToHom (hObjPF.trans (congrArg HomotopyCategory.mk
            ((congrArg (SSet.functionSpaceVertexEquiv J Y) hBaseEq).symm.trans hFvY).symm)) ≫
          HomotopyCategory.homMk (colimitConeNatTransEdge (qX ≫ p)) ≫
          eqToHom hδXp ≫
          (mapHomotopyCategory (diagonalFunctor J Y)).map (eqToHom hApexXpObj) := by
      have hNat0 : ((ihom J).map p).app (op ⦋0⦌)
          ((diagonalFunctor J X).app (op ⦋0⦌) ((colimitFunctorIhom sX).app (op ⦋0⦌) F)) =
          (diagonalFunctor J Y).app (op ⦋0⦌) (p.app (op ⦋0⦌) ((colimitFunctorIhom sX).app (op ⦋0⦌) F)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (diagonalFunctor_naturality J p) (op ⦋0⦌)) _
      have hSq : ηSq.app ((mapHomotopyCategory (colimitFunctorIhom sX)).obj
            (HomotopyCategory.mk F)) =
          eqToHom (congrArg HomotopyCategory.mk hNat0) := by
        simp [ηSq, leftSquareIso]
      have hMapUX : (mapHomotopyCategory ((ihom J).map p)).map (adjX.unit.app (HomotopyCategory.mk F)) =
          HomotopyCategory.homMk (((colimitSectionUnit sX hsX).component F).map ((ihom J).map p)) :=
        (congrArg (mapHomotopyCategory ((ihom J).map p)).map hUX).trans
          (mapHomotopyCategory_map_homMk _ _)
      have hSrcEq : pF = SSet.functionSpaceVertexEquiv J Y (colimitConeDiagram (qX ≫ p)) :=
        ((congrArg (SSet.functionSpaceVertexEquiv J Y) hBaseEq).symm.trans hFvY).symm
      have hTgtEq : ((ihom J).map p).app (op ⦋0⦌)
            ((diagonalFunctor J X).app (op ⦋0⦌) ((colimitFunctorIhom sX).app (op ⦋0⦌) F)) =
          (diagonalFunctor J Y).app (op ⦋0⦌) (colimitConeApex (qX ≫ p)) :=
        hNat0.trans (congrArg ((diagonalFunctor J Y).app (op ⦋0⦌)) hApexXp.symm)
      have hStep := hEdgeCast hSrcEq hTgtEq
        (((colimitSectionUnit sX hsX).component F).map ((ihom J).map p))
        (colimitConeNatTransEdge (qX ≫ p)) hMapEX
      have hMap2 : eqToHom hδXp ≫ (mapHomotopyCategory (diagonalFunctor J Y)).map (eqToHom hApexXpObj) =
          eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) z)) hApexXp) := by
        rw [eqToHom_map, eqToHom_trans]
        rfl
      have hCore : HomotopyCategory.homMk (((colimitSectionUnit sX hsX).component F).map ((ihom J).map p)) ≫
            eqToHom (congrArg HomotopyCategory.mk hNat0) =
          eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
            HomotopyCategory.homMk (colimitConeNatTransEdge (qX ≫ p)) ≫
            eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) z)) hApexXp) := by
        rw [hStep, Category.assoc, Category.assoc, eqToHom_trans]
      rw [← hMap2] at hCore
      exact (congrArg₂ (· ≫ ·) hMapUX hSq).trans hCore
    have hCombined : adjY.unit.app ((mapHomotopyCategory ((ihom J).map p)).obj (HomotopyCategory.mk F)) ≫
          (mapHomotopyCategory (diagonalFunctor J Y)).map γ =
        (mapHomotopyCategory ((ihom J).map p)).map
            (adjX.unit.app (HomotopyCategory.mk F)) ≫
          ηSq.app ((mapHomotopyCategory (colimitFunctorIhom sX)).obj
            (HomotopyCategory.mk F)) :=
      hAdjEq
    rw [hE1, hE2] at hCombined
    have hSplit : eqToHom (hObjPF.trans (congrArg HomotopyCategory.mk
          ((congrArg (SSet.functionSpaceVertexEquiv J Y) hBaseEq).symm.trans hFvY).symm)) =
        eqToHom (hObjPF.trans (congrArg HomotopyCategory.mk hFvY.symm)) ≫
          eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (SSet.functionSpaceVertexEquiv J Y d)) hBaseEq) := by
      rw [eqToHom_trans]
    rw [hSplit] at hCombined
    have hCancel := (cancel_epi (eqToHom (hObjPF.trans (congrArg HomotopyCategory.mk hFvY.symm)))).1 (by
      simpa only [Category.assoc] using hCombined)
    have hFinal := congrArg (· ≫ (mapHomotopyCategory (diagonalFunctor J Y)).map
      (eqToHom hApexXpObj.symm)) hCancel
    have hCancelXp : (mapHomotopyCategory (diagonalFunctor J Y)).map (eqToHom hApexXpObj) ≫
        (mapHomotopyCategory (diagonalFunctor J Y)).map (eqToHom hApexXpObj.symm) = 𝟙 _ := by
      rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl,
        (mapHomotopyCategory (diagonalFunctor J Y)).map_id]
    dsimp only [u, γ]
    simp only [Functor.map_comp, Category.assoc] at hFinal ⊢
    rw [hCancelXp, Category.comp_id] at hFinal
    exact hFinal
  have hIsoEq : IsIso γ ↔ IsIso u := by
    constructor
    · intro _; dsimp only [u]; infer_instance
    · intro _
      have : γ = eqToHom hApexYObj.symm ≫ u ≫ eqToHom hApexXpObj := by
        simp only [u, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      rw [this]; infer_instance
  exact hIsoEq.trans (isColimitDiagram_iff_isIso_coconeComparison hBaseEq hqY u hu).symm

/-- **HTT Remark 7.3.1.5, main left-adjointability equivalence.** Let `X` and `Y` be
quasicategories admitting `J`-indexed colimits, and let `p : X ⟶ Y` be any functor. Then the left
square of HTT Remark 7.3.1.5
```
X --δ_X--> Fun(J, X)
|              |
p            p^J
v              v
Y --δ_Y--> Fun(J, Y)
```
is left adjointable (in the sense of HTT Definitions 7.3.1.1 and 7.3.1.2) **if and only if** `p`
preserves all `J`-indexed ∞-categorical colimit diagrams. -/
theorem isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
    {J X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : ∀ d : J ⟶ X, ∃ c : simplicialRightCone J ⟶ X,
      simplicialRightConeDiagram.app J ≫ c = d ∧ IsColimitDiagram c)
    (hY : ∀ d : J ⟶ Y, ∃ c : simplicialRightCone J ⟶ Y,
      simplicialRightConeDiagram.app J ≫ c = d ∧ IsColimitDiagram c)
    (p : X ⟶ Y) :
    IsLeftAdjointableSquare (leftSquareIso J p) ↔ PreservesColimitsOfShape J p := by
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
  obtain ⟨sX, hsX⟩ := exists_colimitDiagramSection_of_colimits hX
  obtain ⟨sY, hsY⟩ := exists_colimitDiagramSection_of_colimits hY
  let adjX := ordinaryColimitAdjunction sX hsX
  let adjY := ordinaryColimitAdjunction sY hsY
  change IsLeftAdjointable (leftSquareIso J p) ↔ PreservesColimitsOfShape J p
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adjY adjX]
  have hIsoIff : IsIso (pushPullTransform adjY adjX (leftSquareIso J p).hom) ↔
      ∀ F : ((ihom J).obj X) _⦋0⦌,
        IsIso ((pushPullTransform adjY adjX (leftSquareIso J p).hom).app
          (HomotopyCategory.mk F)) := by
    constructor
    · intro _ F; infer_instance
    · intro h
      have : ∀ x : ((ihom J).obj X).HomotopyCategory,
          IsIso ((pushPullTransform adjY adjX (leftSquareIso J p).hom).app x) := by
        intro x; induction x using HomotopyCategory.rec with | mk F => exact h F
      exact NatIso.isIso_of_isIso_app _
  rw [hIsoIff]
  have hVertex (F : ((ihom J).obj X) _⦋0⦌) :=
    pushPullTransform_leftSquare_isIso_iff sX hsX sY hsY p F
  constructor
  · intro h c hc
    let F := (functorSimplicialSetVertexEquiv J X).symm (colimitConeDiagram c)
    let qX := functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) X
      ((sX ≫ (colimitDiagrams J X).ι).app (op ⦋0⦌) F)
    obtain ⟨hBaseX, hqX, -⟩ := colimitFunctorFromSection_vertex (K := J) (C := X) hsX F
    have hBaseEq : simplicialRightConeDiagram.app J ≫ c = simplicialRightConeDiagram.app J ≫ qX := by
      have hF2 : functorSimplicialSetVertexEquiv J X F = colimitConeDiagram c :=
        Equiv.apply_symm_apply _ _
      exact (hBaseX.trans hF2).symm
    exact isColimitDiagram_comp_of_base_eq p hBaseEq hc hqX ((hVertex F).1 (h F))
  · intro hPres F
    exact (hVertex F).2 (hPres _ ((mem_colimitDiagrams_vertex _).1 (sX.app (op ⦋0⦌) F).property))

/-- **HTT Remark 7.3.1.5, specialization to geometric morphisms (left square).** For any geometric
morphism `p : GeometricMorphism X Y` of ∞-topoi and any `u`-small simplicial set `J`, the left
base-change square for `p.pushforward` is left adjointable if and only if `p.pushforward`
preserves all `J`-indexed colimit diagrams. -/
theorem isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape_geometricMorphism
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] :
    IsLeftAdjointableSquare (leftSquareIso J p.pushforward) ↔
      PreservesColimitsOfShape J p.pushforward := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory p.sourceTopos
  let : Y.Quasicategory := IsInfinityTopos.quasicategory p.targetTopos
  exact isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
    (fun d ↦ IsInfinityTopos.admitsSmallColimits p.sourceTopos d)
    (fun d ↦ IsInfinityTopos.admitsSmallColimits p.targetTopos d)
    p.pushforward

/-- Compatibility of `η` and `η.postcompose J` along the diagonal functor `δ_Y`: on edges,
`δ_Y(η_y)` equals `(η.postcompose J)_{δ_Y(y)}`. -/
private theorem postcompose_component_diagonalFunctor {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (J : SSet.{u}) (y : C _⦋0⦌) :
    ((η.component y).map (diagonalFunctor J C)).edge =
      ((η.postcompose J).component ((diagonalFunctor J C).app (op ⦋0⦌) y)).edge := by
  let y₀ : ((ihom (Δ[0] : SSet.{u})).obj C) _⦋0⦌ := (pointFunctorIso C).inv.app (op ⦋0⦌) y
  have h0 : (((η.postcompose (Δ[0] : SSet.{u})).component y₀).map (pointFunctorIso C).hom).edge =
      (η.component y).edge := by
    have h := η.postcompose_component y₀ (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hy : (evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) C).app (op ⦋0⦌) y₀ = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pointFunctorIso C).inv_hom_id (op ⦋0⦌)) y
    have hCast : ∀ {a b : C _⦋0⦌} (hab : a = b), (η.component a).edge = (η.component b).edge := by
      rintro a _ rfl; rfl
    exact h.trans (hCast hy)
  have h1 : ((η.component y).map (pointFunctorIso C).inv).edge =
      ((η.postcompose (Δ[0] : SSet.{u})).component y₀).edge := by
    have h := congrArg ((pointFunctorIso C).inv.app (op ⦋1⦌)) h0.symm
    have hinv : ((pointFunctorIso C).inv.app (op ⦋1⦌))
        ((((η.postcompose (Δ[0] : SSet.{u})).component y₀).map (pointFunctorIso C).hom).edge) =
        ((η.postcompose (Δ[0] : SSet.{u})).component y₀).edge :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pointFunctorIso C).hom_inv_id (op ⦋1⦌)) _
    exact h.trans hinv
  have h2 := congrArg (((pre (stdSimplex.isTerminalObj₀.from J)).app C).app (op ⦋1⦌)) h1
  have h3 := η.postcompose_component_pre (stdSimplex.isTerminalObj₀.from J) y₀
  have hdiag : ((pre (stdSimplex.isTerminalObj₀.from J)).app C).app (op ⦋0⦌) y₀ =
      (diagonalFunctor J C).app (op ⦋0⦌) y := by
    rw [diagonalFunctor_eq_pre_terminal J C]; rfl
  have hdiag1 : (((pre (stdSimplex.isTerminalObj₀.from J)).app C).app (op ⦋1⦌))
      (((η.component y).map (pointFunctorIso C).inv).edge) =
      ((η.component y).map (diagonalFunctor J C)).edge := by
    rw [diagonalFunctor_eq_pre_terminal J C]; rfl
  have hCast2 : ∀ {a b : ((ihom J).obj C) _⦋0⦌} (hab : a = b),
      ((η.postcompose J).component a).edge = ((η.postcompose J).component b).edge := by
    rintro a _ rfl; rfl
  rw [hdiag1] at h2
  exact h2.trans (h3.trans (hCast2 hdiag))

/-- Helper packaging the coherent pair of ordinary adjunctions `(p^* ⊣ p_*, (p^*)^J ⊣ p_*^J)` built
from a single unit transformation of `p.adjunction`. -/
private def coherentFunctorAdjunctions {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) :
    Σ' (adjP : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
       (adjPJ : mapHomotopyCategory ((ihom J).map p.inverseImage) ⊣
         mapHomotopyCategory ((ihom J).map p.pushforward)),
      ∀ y : Y.HomotopyCategory,
        adjPJ.unit.app ((mapHomotopyCategory (diagonalFunctor J Y)).obj y) ≫
            (mapHomotopyCategory ((ihom J).map p.pushforward)).map
              ((leftSquareIso J p.inverseImage).hom.app y) =
          (mapHomotopyCategory (diagonalFunctor J Y)).map (adjP.unit.app y) ≫
            (leftSquareIso J p.pushforward).inv.app ((mapHomotopyCategory p.inverseImage).obj y) := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory p.sourceTopos
  let : Y.Quasicategory := IsInfinityTopos.quasicategory p.targetTopos
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
  let hEx := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
  let ηP := hEx.choose
  have hηP : ηP.IsUnit := hEx.choose_spec
  let adjP := ordinaryAdjunction ηP hηP
  let hPJ := ηP.exists_adjunction_postcompose hηP J
  let adjPJ := hPJ.choose
  have hadjPJ := hPJ.choose_spec
  refine ⟨adjP, adjPJ, fun y ↦ ?_⟩
  induction y using HomotopyCategory.rec with
  | mk y =>
    have hUnitP : adjP.unit.app (HomotopyCategory.mk y) = HomotopyCategory.homMk (ηP.component y) := rfl
    have hUnitPJ : adjPJ.unit.app (HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) y)) =
        HomotopyCategory.homMk ((ηP.postcompose J).component ((diagonalFunctor J Y).app (op ⦋0⦌) y)) :=
      hadjPJ ((diagonalFunctor J Y).app (op ⦋0⦌) y)
    have hEdge := postcompose_component_diagonalFunctor ηP J y
    change adjPJ.unit.app (HomotopyCategory.mk ((diagonalFunctor J Y).app (op ⦋0⦌) y)) ≫
        (mapHomotopyCategory ((ihom J).map p.pushforward)).map
          ((leftSquareIso J p.inverseImage).hom.app (HomotopyCategory.mk y)) =
      (mapHomotopyCategory (diagonalFunctor J Y)).map (adjP.unit.app (HomotopyCategory.mk y)) ≫
        (leftSquareIso J p.pushforward).inv.app
          (HomotopyCategory.mk (p.inverseImage.app (op ⦋0⦌) y))
    have hRHS : (mapHomotopyCategory (diagonalFunctor J Y)).map (adjP.unit.app (HomotopyCategory.mk y)) =
        HomotopyCategory.homMk ((ηP.component y).map (diagonalFunctor J Y)) :=
      (congrArg (mapHomotopyCategory (diagonalFunctor J Y)).map hUnitP).trans
        (mapHomotopyCategory_map_homMk _ _)
    have hCast : ∀ {a b c : ((ihom J).obj Y) _⦋0⦌} (e₁ : ((ihom J).obj Y).Edge a b)
        (e₂ : ((ihom J).obj Y).Edge a c) (hb : b = c),
        e₁.edge = e₂.edge → HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) =
          HomotopyCategory.homMk e₂ := by
      rintro a b _ e₁ e₂ rfl he
      simp only [eqToHom_refl, Category.comp_id]
      congr 1; ext; exact he
    have hEq1 : (mapHomotopyCategory ((ihom J).map p.pushforward)).map
          ((leftSquareIso J p.inverseImage).hom.app (HomotopyCategory.mk y)) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (((ihom J).map p.pushforward).app (op ⦋0⦌) z))
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (diagonalFunctor_naturality J p.inverseImage) (op ⦋0⦌)) y)) := by
      simp only [leftSquareIso, eqToIso.hom, eqToHom_app, eqToHom_map]
      rfl
    have hEq2 : (leftSquareIso J p.pushforward).inv.app
          (HomotopyCategory.mk (p.inverseImage.app (op ⦋0⦌) y)) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app (diagonalFunctor_naturality J p.pushforward).symm (op ⦋0⦌))
          (p.inverseImage.app (op ⦋0⦌) y))) := by
      simp [leftSquareIso]
    have hMid : ((ihom J).map p.pushforward).app (op ⦋0⦌)
        (((ihom J).map p.inverseImage).app (op ⦋0⦌) ((diagonalFunctor J Y).app (op ⦋0⦌) y)) =
        (diagonalFunctor J Y).app (op ⦋0⦌) (p.pushforward.app (op ⦋0⦌) (p.inverseImage.app (op ⦋0⦌) y)) := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (diagonalFunctor_naturality J p.inverseImage) (op ⦋0⦌)) y
      have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (diagonalFunctor_naturality J p.pushforward) (op ⦋0⦌))
        (p.inverseImage.app (op ⦋0⦌) y)
      exact (congrArg (((ihom J).map p.pushforward).app (op ⦋0⦌)) h1).trans h2
    have hCore : HomotopyCategory.homMk
            ((ηP.postcompose J).component ((diagonalFunctor J Y).app (op ⦋0⦌) y)) ≫
          eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (((ihom J).map p.pushforward).app (op ⦋0⦌) z))
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (diagonalFunctor_naturality J p.inverseImage) (op ⦋0⦌)) y)) =
        HomotopyCategory.homMk ((ηP.component y).map (diagonalFunctor J Y)) ≫
          eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
            (NatTrans.congr_app (diagonalFunctor_naturality J p.pushforward).symm (op ⦋0⦌))
            (p.inverseImage.app (op ⦋0⦌) y))) := by
      have hStep := hCast ((ηP.postcompose J).component ((diagonalFunctor J Y).app (op ⦋0⦌) y))
        ((ηP.component y).map (diagonalFunctor J Y)) hMid hEdge.symm
      rw [← hStep, Category.assoc, eqToHom_trans]
    exact (congrArg₂ (· ≫ ·) hUnitPJ hEq1).trans (hCore.trans (congrArg₂ (· ≫ ·) hRHS hEq2).symm)

/-- Abstract categorical mate calculation for the right square of HTT Remark 7.3.1.5: given
ordinary adjunctions `adjP : p^* ⊣ p_*`, `adjPJ : p^*_J ⊣ p_*_J`, `adjRX : δ_X ⊣ δ_*^X`,
`adjRY : δ_Y ⊣ δ_*^Y` with coherent units, the right-adjoint uniqueness isomorphism
`δ_*^X ⋙ p_* ≅ p_*_J ⋙ δ_*^Y` has push-pull transformation equal to `(leftSquareIso J p_*).inv`. -/
private theorem pushPullTransform_rightSquareAux
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    {pL : D ⥤ C} {pR : C ⥤ D} {pJL : D' ⥤ C'} {pJR : C' ⥤ D'}
    {δX : C ⥤ C'} {δRX : C' ⥤ C} {δY : D ⥤ D'} {δRY : D' ⥤ D}
    (adjP : pL ⊣ pR) (adjPJ : pJL ⊣ pJR) (adjRX : δX ⊣ δRX) (adjRY : δY ⊣ δRY)
    (αL : δY ⋙ pJL ≅ pL ⋙ δX) (αR : δX ⋙ pJR ≅ pR ⋙ δY)
    (hUnitCompat : ∀ y : D,
      adjPJ.unit.app (δY.obj y) ≫ pJR.map (αL.hom.app y) =
        δY.map (adjP.unit.app y) ≫ αR.inv.app (pL.obj y)) :
    pushPullTransform adjRY adjRX
        (((adjP.comp adjRX).ofNatIsoLeft αL.symm).rightAdjointUniq (adjRY.comp adjPJ)).hom =
      αR.inv := by
  let adjComp1 := adjP.comp adjRX
  let adjComp2 := adjRY.comp adjPJ
  let ηR := (adjComp1.ofNatIsoLeft αL.symm).rightAdjointUniq adjComp2
  ext x
  apply (adjPJ.homEquiv (δY.obj (pR.obj x)) (δX.obj x)).symm.injective
  have hLHS : (adjPJ.homEquiv (δY.obj (pR.obj x)) (δX.obj x)).symm
        ((pushPullTransform adjRY adjRX ηR.hom).app x) =
      (adjComp2.homEquiv (pR.obj x) (δX.obj x)).symm
        (pR.map (adjRX.unit.app x) ≫ ηR.hom.app (δX.obj x)) := by
    have hPP := adj_homEquiv_pushPullTransform adjRY adjRX ηR.hom x
    rw [← hPP, Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  have hUniq : (adjComp2.homEquiv (pR.obj x) (δX.obj x)).symm
        (pR.map (adjRX.unit.app x) ≫ ηR.hom.app (δX.obj x)) =
      ((adjComp1.ofNatIsoLeft αL.symm).homEquiv (pR.obj x) (δX.obj x)).symm
        (pR.map (adjRX.unit.app x)) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      Adjunction.rightAdjointUniq_hom_app_counit]
  have hMid : ((adjComp1.ofNatIsoLeft αL.symm).homEquiv (pR.obj x) (δX.obj x)).symm
        (pR.map (adjRX.unit.app x)) =
      αL.hom.app (pR.obj x) ≫ δX.map (adjP.counit.app x) := by
    rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
      Equiv.symm_trans_apply]
    dsimp only [Iso.symm_inv]
    congr 1
    have hp1 : (adjP.homEquiv (pR.obj x) (δRX.obj (δX.obj x))).symm (pR.map (adjRX.unit.app x)) =
        adjP.counit.app x ≫ adjRX.unit.app x := by
      apply (adjP.homEquiv _ _).injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
      have htri := adjP.right_triangle_components x
      rw [htri, Category.id_comp]
    rw [hp1]
    apply (adjRX.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    have hnat := adjRX.unit.naturality (adjP.counit.app x)
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    exact hnat
  rw [hLHS, hUniq, hMid]
  apply (adjPJ.homEquiv (δY.obj (pR.obj x)) (δX.obj x)).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    hUnitCompat (pR.obj x), Category.assoc]
  have hnat := αR.inv.naturality (adjP.counit.app x)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
  rw [← hnat, ← Category.assoc, ← Functor.map_comp]
  have htri : adjP.unit.app (pR.obj x) ≫ pR.map (adjP.counit.app x) = 𝟙 (pR.obj x) :=
    adjP.right_triangle_components x
  exact (congrArg (· ≫ αR.inv.app x) ((congrArg δY.map htri).trans (δY.map_id (pR.obj x)))).trans
    (Category.id_comp _)

/-- **HTT Remark 7.3.1.5, right square commutativity.** For any geometric morphism
`p : GeometricMorphism X Y` of ∞-topoi and any small quasicategory `J`, the right square of the
rectangle
```
Fun(J, X) --δ_*^X--> X
    |                 |
  p_*^J              p_*
    v                 v
Fun(J, Y) --δ_*^Y--> Y
```
commutes up to a canonical natural isomorphism on homotopy categories (because `p_*` is a right
adjoint, hence commutes with `J`-indexed limits). -/
def rightSquareIso {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] :
    mapHomotopyCategory (limitGeometricMorphism p.sourceTopos J).pushforward ⋙
        mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory ((ihom J).map p.pushforward) ⋙
        mapHomotopyCategory (limitGeometricMorphism p.targetTopos J).pushforward :=
  let : X.Quasicategory := IsInfinityTopos.quasicategory p.sourceTopos
  let : Y.Quasicategory := IsInfinityTopos.quasicategory p.targetTopos
  let adjRX : mapHomotopyCategory (diagonalFunctor J X) ⊣
      mapHomotopyCategory (limitGeometricMorphism p.sourceTopos J).pushforward :=
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (limitGeometricMorphism p.sourceTopos J).adjunction).some
  let adjRY : mapHomotopyCategory (diagonalFunctor J Y) ⊣
      mapHomotopyCategory (limitGeometricMorphism p.targetTopos J).pushforward :=
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (limitGeometricMorphism p.targetTopos J).adjunction).some
  let data := coherentFunctorAdjunctions p J
  ((data.1.comp adjRX).ofNatIsoLeft (leftSquareIso J p.inverseImage).symm).rightAdjointUniq
    (adjRY.comp data.2.1)

/-- **HTT Remark 7.3.1.5, left adjointability of the right square.** The right square of the
base-change rectangle for any geometric morphism `p : GeometricMorphism X Y` and small
quasicategory `J` is always left adjointable (its push-pull transformation coincides with
`(leftSquareIso J p.pushforward).inv`, hence is an isomorphism). -/
theorem isLeftAdjointableSquare_rightSquare {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] [J.Quasicategory] :
    IsLeftAdjointableSquare (rightSquareIso p J) := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory p.sourceTopos
  let : Y.Quasicategory := IsInfinityTopos.quasicategory p.targetTopos
  let adjRX : mapHomotopyCategory (diagonalFunctor J X) ⊣
      mapHomotopyCategory (limitGeometricMorphism p.sourceTopos J).pushforward :=
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (limitGeometricMorphism p.sourceTopos J).adjunction).some
  let adjRY : mapHomotopyCategory (diagonalFunctor J Y) ⊣
      mapHomotopyCategory (limitGeometricMorphism p.targetTopos J).pushforward :=
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (limitGeometricMorphism p.targetTopos J).adjunction).some
  let data := coherentFunctorAdjunctions p J
  change IsLeftAdjointable (rightSquareIso p J)
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adjRY adjRX]
  have hEq : pushPullTransform adjRY adjRX (rightSquareIso p J).hom =
      (leftSquareIso J p.pushforward).inv :=
    pushPullTransform_rightSquareAux data.1 data.2.1 adjRX adjRY
      (leftSquareIso J p.inverseImage) (leftSquareIso J p.pushforward) data.2.2
  rw [hEq]
  infer_instance

/-- **HTT Remark 7.3.1.5, filtered-colimit conclusion.** A geometric morphism
`p : GeometricMorphism X Y` of ∞-topoi has left adjointable left base-change squares for all
`u`-small filtered simplicial sets `J` if and only if its pushforward `p.pushforward : X ⟶ Y` is
`ω`-continuous (`IsKappaContinuousOfSize p.pushforward Cardinal.aleph0`, i.e., commutes with all
small filtered colimits). -/
theorem forall_isLeftAdjointableSquare_filtered_iff_isKappaContinuous
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    (∀ (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J], IsFiltered J →
      IsLeftAdjointableSquare (leftSquareIso J p.pushforward)) ↔
      IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u} := by
  let : X.Quasicategory := IsInfinityTopos.quasicategory p.sourceTopos
  let : Y.Quasicategory := IsInfinityTopos.quasicategory p.targetTopos
  constructor
  · intro h
    refine
      { sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        isRegular := Cardinal.isRegular_aleph0
        exists_colimit := fun {K} _ _ d ↦ IsInfinityTopos.admitsSmallColimits p.sourceTopos d
        preserves_colimit := fun {K} _ hK c hc ↦ by
          have hK' : IsFiltered K := by
            rw [IsFiltered, ← Cardinal.lift_aleph0.{u + 1, u}]
            exact (isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}).2 hK
          exact (isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape_geometricMorphism p K).1
            (h K hK') c hc }
  · intro h J _ hJ
    have hJ' : IsKappaFiltered J Cardinal.aleph0.{u} := by
      refine (isKappaFiltered_lift_iff.{u + 1, u, u + 1} J Cardinal.aleph0.{u}).1 ?_
      rw [Cardinal.lift_aleph0]
      exact hJ
    exact (isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape_geometricMorphism p J).2
      fun c hc ↦ h.preserves_colimit hJ' c hc

end

end FilteredDiagonalBaseChange

end HigherToposTheory
