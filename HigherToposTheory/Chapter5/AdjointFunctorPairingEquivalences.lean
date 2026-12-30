module

public import HigherToposTheory.Chapter5.AdjointFunctorPairings
public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter1.ClosedSelfEnrichment
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import all HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.IndObjects
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.RightExactInvariance
import all HigherToposTheory.Chapter2.OrdinalStraightening
import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedEdge
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Pairing equivalences for adjoint functor quasicategories

This module fills the mathematical comparison named in `AdjointFunctorPairings.lean` for
[HTT Proposition 5.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=378) and
[HTT Remark 5.2.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=380) (April 9, 2017
edition, printed pp. 360, 362–363).

## Attribution

The paper-level receiver architecture formalized here follows Keima Akasaka (`@Yonoha`) in
[Hub #3581](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3581)
and specifically
[Hub #3581#issuecomment-8021943952](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3581#issuecomment-8021943952):

- **Step 1** (`printedCovariantYonedaEmbedding`, `printedCovariantYonedaEmbedding_eq`,
  `printedCovariantYonedaEmbedding_vertex`,
  `printedCovariantYonedaRightMappingSpaceMap_geometric`,
  `printedCovariantYonedaEmbedding_isFullyFaithful`, `rightMappingPairing`, `leftMappingPairing`,
  `rightMappingPairing_isFullyFaithful`, `leftMappingPairing_isFullyFaithful`):
  retains the actual two-variable `printedYonedaMap`, factors the covariant Yoneda map directly
  through `coherentCovariantEmbedding (realizationSingularCategory_kanComplex A)`, and deduces
  full faithfulness of both unrestricted two-variable represented-correspondence maps by
  exponentiation.
- **Step 2** (`AdjunctionUnitTransformation.isUnit_iff_isIso_unitMappingSpaceMap`,
  `isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram`):
  proves the native biconditional unit criterion on `unitMappingSpaceMap` from
  `AdjointMappingSpaceComponents` and characterizes adjunctions by equivalence of their
  actual two-variable mapping-space diagrams.
- **Step 3** (`rightAdjointPairing_isFullyFaithful`, `leftAdjointPairing_isFullyFaithful`,
  `rightAdjointPairing_isCategoricalEquivalence`, `leftAdjointPairing_isCategoricalEquivalence`,
  `categoricalEquivalences_rightAdjointPairing`, `categoricalEquivalences_leftAdjointPairing`):
  proves that both actual pairing functors `rightAdjointPairing C D` and `leftAdjointPairing C D`
  into `BirepresentableDiagrams C D` are categorical equivalences.
- **Step 4** (`pairedEndpoints_homotopyCategoryNatIso`,
  `adjointComparisonSection_homotopyCategoryNatIso`,
  `exists_adjointFunctorEquivalence_compatible_with_pairings`,
  `adjointComparisonSection_restrictBirepresentable_homotopyCategory`):
  compares `AdjointFunctorCategories.Paired D C` (and any section `Funᴸ(D, C) ⟶ Paired D C`
  witnessing `exists_adjointFunctorEquivalence D C`) against the actual two-variable pairings
  `leftAdjointPairing C D` and `rightAdjointPairing C D` via natural isomorphisms on homotopy
  categories, verifying moving-unit mate-square naturality along every 1-simplex of `Paired D C`
  and deducing the HTT Remark 5.2.6.4 naturality square on homotopy categories.

## Scope note

Steps 1–3 are full ∞-categorical results (categorical equivalences in `SSet`). Step 4 establishes
natural isomorphism on homotopy categories (`h((Paired D C)ᵒᵖ)`, `h(Funᴸ(D, C)ᵒᵖ)`,
`h(BirepresentableDiagrams C D)`, and `h(Funᴿ(C, D))`) using the explicit 1-simplex moving-unit
mate squares `unitSquare p fromFirstIdentity` and `unitSquare p fromSecondIdentity` of
`Paired D C`. Upgrading Step 4 to an all-simplex (`n ≥ 2`) coherent homotopy `AreHomotopic` over
`Paired D C` (e.g. via twisted-arrow / GHN end coherence) remains an explicit open refinement.

## Main results

- `printedCovariantYonedaEmbedding_isFullyFaithful`:
  full faithfulness of the covariant Yoneda embedding obtained from the actual `printedYonedaMap`.
- `rightMappingPairing_isFullyFaithful`, `leftMappingPairing_isFullyFaithful`:
  full faithfulness of the unrestricted represented-correspondence maps on `Fun(C, D)` and
  `Fun(D, C)ᵒᵖ`.
- `AdjunctionUnitTransformation.isUnit_iff_isIso_unitMappingSpaceMap`:
  `η.IsUnit` holds iff `unitMappingSpaceMap η x y` is a weak homotopy equivalence for all `x, y`.
- `isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram`:
  `IsQuasicategoryLeftAdjoint l r` holds iff `Map_C(l -, -)` and `Map_D(-, r -)` are homotopic
  in `Fun(L(C × Dᵒᵖ), spaces)`.
- `rightAdjointPairing_isCategoricalEquivalence`, `leftAdjointPairing_isCategoricalEquivalence`:
  both actual functors into `BirepresentableDiagrams C D` are categorical equivalences.
- `pairedEndpoints_homotopyCategoryNatIso`, `adjointComparisonSection_homotopyCategoryNatIso`,
  `exists_adjointFunctorEquivalence_compatible_with_pairings`,
  `adjointComparisonSection_restrictBirepresentable_homotopyCategory`:
  homotopy-category compatibility between `Paired D C` / `exists_adjointFunctorEquivalence`,
  the two pairing equivalences into `BirepresentableDiagrams C D`, and the HTT Remark 5.2.6.4
  restriction squares.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap
  homMap_comp realizedHomMap realizedHomMap_comp)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 1, u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev O := NativeCoherentOpposite.O
private abbrev RS := realizationSingularCategory

/-! ### Section 1: Covariant Yoneda embedding and full faithfulness -/

section CovariantYoneda

public section

/-- The covariant Yoneda embedding `L(Aᵒᵖ) ⟶ Fun(L A, spaces)` obtained directly by swapping and
currying the actual two-variable `printedYonedaMap A`. -/
@[expose] def printedCovariantYonedaEmbedding (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj A.op ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj A) spaces.{u} :=
  mappingSpaceFamily (snd A A.op) (fst A A.op)

/-- Uncurried formula for `printedCovariantYonedaEmbedding A`: it is literally the swap of
`printedYonedaMap A` curried in the contravariant variable. -/
theorem printedCovariantYonedaEmbedding_eq (A : SSet.{u}) :
    printedCovariantYonedaEmbedding A =
      curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} A A.op ≫
        (SSet.uliftFunctor.{u + 1, u}).map (β_ A A.op).hom ≫ printedYonedaMap A) := by
  rw [printedCovariantYonedaEmbedding, mappingSpaceFamily_eq]
  rfl

/-- On vertices, `printedCovariantYonedaEmbedding A` sends `a : Aᵒᵖ` to `corepresentedDiagram a`. -/
theorem printedCovariantYonedaEmbedding_vertex (A : SSet.{u}) (a : A.op _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _
        ((printedCovariantYonedaEmbedding A).app (op ⦋0⦌) (ULift.up a)) =
      corepresentedDiagram (SSet.opObjEquiv a) := by
  refine (mappingSpaceFamily_vertex (snd A A.op) (fst A A.op) a).trans ?_
  rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
  have h : SSet.opObjEquiv.symm (SSet.opObjEquiv a) = a := Equiv.symm_apply_apply _ a
  rw [corepresentedDiagram, h]

end

set_option backward.isDefEq.respectTransparency false in
/-- Exact all-simplex factorization of `printedCovariantYonedaEmbedding A` through
`coherentCovariantEmbedding (realizationSingularCategory_kanComplex A)`, retaining both
presentation maps `oppositeNerveUnit A` and `realizationSingularNerveUnit A`. -/
private theorem printedCovariantYonedaEmbedding_factor (A : SSet.{u}) :
    printedCovariantYonedaEmbedding A =
      (SSet.uliftFunctor.{u + 1, u}).map (oppositeNerveUnit A) ≫
        coherentCovariantEmbedding (realizationSingularCategory_kanComplex A) ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (realizationSingularNerveUnit A))).app spaces.{u} := by
  apply uncurry_injective
  rw [printedCovariantYonedaEmbedding_eq, uncurry_curry]
  conv_rhs =>
    rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, coherentCovariantEmbedding,
      uncurry_curry, ← MonoidalCategory.tensorHom_def_assoc]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ⟨q⟩⟩
  change (printedYonedaMap A).app d
      ((U.map (β_ A A.op).hom).app d
        ((Functor.LaxMonoidal.μ U A A.op).app d (ULift.up x, ULift.up q))) =
    (liftedProductNerveLabel (coherentTwoVariableHom (RS A)
      (realizationSingularCategory_kanComplex A))).app d
      (ULift.up ((oppositeNerveUnit A).app d q),
       ULift.up ((realizationSingularNerveUnit A).app d x))
  rw [liftedProduct_apply, liftedProductNerveLabel_simplex]
  exact printedYonedaMap_simplex A d (q, x)

private theorem oppositeNerveUnit_isCategoricalEquivalence (A : SSet.{u}) :
    SSet.categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map (oppositeNerveUnit A)) := by
  have h1 : SSet.categoricalEquivalences (realizationSingularNerveUnit A) :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
  have h2 : SSet.categoricalEquivalences (opFunctor.map (realizationSingularNerveUnit A)) :=
    (categoricalEquivalences_op_iff (realizationSingularNerveUnit A)).2 h1
  have h3 : SSet.categoricalEquivalences (coherentNerveOpIso (RS A)).hom :=
    SSet.categoricalEquivalences.of_isIso (coherentNerveOpIso (RS A)).hom
  have h4 : SSet.categoricalEquivalences (oppositeNerveUnit A) :=
    SSet.categoricalEquivalences.comp_mem _ _ h2 h3
  exact categoricalEquivalences_uliftFunctor_map h4

private theorem realizationSingularNerveUnit_isCategoricalEquivalence (A : SSet.{u}) :
    SSet.categoricalEquivalences
      ((SSet.uliftFunctor.{u + 1, u}).map (realizationSingularNerveUnit A)) :=
  categoricalEquivalences_uliftFunctor_map
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences

private theorem fullyFaithful_of_categorical_univ {X Y : SSet.{v}} (f : X ⟶ Y)
    (hf : SSet.categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1

private theorem geometric_rightMap_of_categorical_univ {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : SSet.categoricalEquivalences f) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
      (fullyFaithful_of_categorical_univ f hf) x y)

private theorem fullyFaithful_of_rightMap_geometric_univ {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : ∀ x y, simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y)) :
    SimplicialMap.IsFullyFaithful f := by
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).2
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (h x y))

public section

set_option backward.isDefEq.respectTransparency false in
/-- The actual induced maps of right mapping spaces for `printedCovariantYonedaEmbedding A`
are geometric weak equivalences. -/
theorem printedCovariantYonedaRightMappingSpaceMap_geometric (A : SSet.{u}) [A.Quasicategory]
    (x y : ((SSet.uliftFunctor.{u + 1, u}).obj A.op) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap (printedCovariantYonedaEmbedding A) x y) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 quasicategory_op
  let : (U.obj (N.obj (RS A))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (realizationSingularCategory_kanComplex A))
  let : (U.obj (N.obj (O (RS A)))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _
      (fun a b ↦ realizationSingularCategory_kanComplex A b.unop a.unop))
  let i := U.map (oppositeNerveUnit A)
  let t := coherentCovariantEmbedding (realizationSingularCategory_kanComplex A)
  let j := (pre (U.map (realizationSingularNerveUnit A))).app spaces.{u}
  let a := i.app (op ⦋0⦌) x
  let b := i.app (op ⦋0⦌) y
  have hj : SSet.categoricalEquivalences j :=
    (SSet.categoricalEquivalences_iff_pre (U.map (realizationSingularNerveUnit A))).1
      (realizationSingularNerveUnit_isCategoricalEquivalence A) spaces.{u}
  have hI := geometric_rightMap_of_categorical_univ i
    (oppositeNerveUnit_isCategoricalEquivalence A) x y
  have hT := coherentCovariantEmbedding_geometric (realizationSingularCategory_kanComplex A) a b
  have hJ := geometric_rightMap_of_categorical_univ j hj (t.app (op ⦋0⦌) a) (t.app (op ⦋0⦌) b)
  have h : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (i ≫ t ≫ j) x y) := by
    rw [rightMappingMap_comp, rightMappingMap_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hI
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hT hJ)
  exact (congrArg (fun k ↦ simplicialGeometricWeakEquivalences (rightMappingSpaceMap k x y))
    (printedCovariantYonedaEmbedding_factor A)).mpr h

/-- The actual covariant Yoneda embedding `printedCovariantYonedaEmbedding A` is fully faithful
for every simplicial set `A`. -/
theorem printedCovariantYonedaEmbedding_isFullyFaithful (A : SSet.{u}) :
    SimplicialMap.IsFullyFaithful (printedCovariantYonedaEmbedding A) := by
  rw [printedCovariantYonedaEmbedding_factor]
  let : (U.obj (N.obj (RS A))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (realizationSingularCategory_kanComplex A))
  let : (U.obj (N.obj (O (RS A)))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _
      (fun a b ↦ realizationSingularCategory_kanComplex A b.unop a.unop))
  have hj := (SSet.categoricalEquivalences_iff_pre (U.map (realizationSingularNerveUnit A))).1
    (realizationSingularNerveUnit_isCategoricalEquivalence A) spaces.{u}
  exact (fullyFaithful_of_categorical_univ _ (oppositeNerveUnit_isCategoricalEquivalence A)).comp
    ((fullyFaithful_of_rightMap_geometric_univ _
      (coherentCovariantEmbedding_geometric (realizationSingularCategory_kanComplex A))).comp
      (fullyFaithful_of_categorical_univ _ hj))

end

end CovariantYoneda

/-! ### Section 2: Exponentiation and unrestricted represented-correspondence maps -/

section Exponentiation

private theorem isIso_toFullVertexImage_ihom_fullSubcategory (K : SSet.{v}) {Y : SSet.{v}}
    (P : ObjectProperty Y.HomotopyCategory) :
    IsIso (toFullVertexImage ((ihom K).map (fullSubcategory Y P).ι)) := by
  let S := fullSubcategory Y P
  let j := (ihom K).map S.ι
  have hMonoJ : Mono j := by
    refine ⟨fun {Z} a b h ↦ ?_⟩
    apply uncurry_injective
    apply (cancel_mono S.ι).1
    rw [← uncurry_natural_right, ← uncurry_natural_right]
    exact congrArg uncurry h
  let F := fullVertexImage j
  have hMono : Mono (toFullVertexImage j) := mono_of_mono_fac (toFullVertexImage_ι j)
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  refine ⟨(mono_iff_injective _).1 (inferInstanceAs (Mono ((toFullVertexImage j).app d))), ?_⟩
  rintro ⟨x, hx⟩
  let f : K ⊗ stdSimplex.obj d.unop ⟶ Y := uncurry (SSet.yonedaEquiv.symm x)
  have hRange : Subcomplex.range f ≤ S := by
    refine range_le_fullSubcategory_of_vertices P f fun kv ↦ ?_
    obtain ⟨k, v⟩ := kv
    let v' : (Δ[0] : SSet.{v}) ⟶ stdSimplex.obj d.unop := SSet.const v
    have hmem : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) v ∈ F.obj (op ⦋0⦌) := by
      have hmap : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) v =
          ((ihom K).obj Y).map (stdSimplex.objEquiv v).op x :=
        SSet.yonedaEquiv_symm_app x v
      rw [hmap]
      exact F.map (stdSimplex.objEquiv v).op hx
    obtain ⟨u, hu⟩ := (mem_fullVertexImage_vertex_iff j _).1 hmem
    have h1 : (K ◁ v') ≫ f = uncurry (v' ≫ SSet.yonedaEquiv.symm x) :=
      (uncurry_natural_left v' (SSet.yonedaEquiv.symm x)).symm
    have h2 : v' ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) u) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, hu]
      change SSet.yonedaEquiv (SSet.const v ≫ SSet.yonedaEquiv.symm x) = _
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    have h3 : f.app (op ⦋0⦌) (k, v) =
        (uncurry (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) u))).app (op ⦋0⦌)
          (k, stdSimplex.obj₀Equiv.symm 0) := by
      have hkv := congrArg (fun m : K ⊗ (Δ[0] : SSet.{v}) ⟶ Y ↦
        m.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)) (h1.trans (congrArg uncurry h2))
      have hLHS : ((K ◁ v') ≫ f).app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0) =
          f.app (op ⦋0⦌) (k, v) := by
        change f.app (op ⦋0⦌) (k, v'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        simp [v', SSet.const_app]
      exact hLHS.symm.trans hkv
    rw [h3]
    have h4 : uncurry (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) u)) =
        uncurry (SSet.yonedaEquiv.symm u) ≫ S.ι := by
      rw [← uncurry_natural_right, ← SSet.yonedaEquiv_symm_comp]
    rw [h4]
    exact (mem_fullSubcategory_obj_zero P _).1
      ((uncurry (SSet.yonedaEquiv.symm u)).app (op ⦋0⦌)
        (k, stdSimplex.obj₀Equiv.symm 0)).property
  let g : stdSimplex.obj d.unop ⟶ (ihom K).obj S := curry (Subcomplex.lift f hRange)
  refine ⟨SSet.yonedaEquiv g, Subtype.ext ?_⟩
  have hval : ((toFullVertexImage j).app d (SSet.yonedaEquiv g)).val = j.app d (SSet.yonedaEquiv g) := by
    change (toFullVertexImage j ≫ (fullVertexImage j).ι).app d (SSet.yonedaEquiv g) = _
    exact ConcreteCategory.congr_hom (congr_app (toFullVertexImage_ι j) d) (SSet.yonedaEquiv g)
  change ((toFullVertexImage j).app d (SSet.yonedaEquiv g)).val = x
  rw [hval, ← SSet.yonedaEquiv_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]

/-- Exponentiation by any simplicial set preserves fully faithful maps between quasicategories. -/
private theorem isFullyFaithful_ihom_map {K X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) :
    SimplicialMap.IsFullyFaithful ((ihom K).map i) := by
  let : (fullVertexImage i : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have heq : SSet.categoricalEquivalences (toFullVertexImage i) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff i).2 hi).categoricalEquivalences
  have h1 : SSet.categoricalEquivalences ((ihom K).map (toFullVertexImage i)) :=
    SSet.categoricalEquivalences.ihom_map heq K
  have hPost : (ihom K).map i = (ihom K).map (toFullVertexImage i) ≫
      (ihom K).map (fullVertexImage i).ι := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [hPost]
  let : IsIso (toFullVertexImage ((ihom K).map (fullVertexImage i).ι)) :=
    isIso_toFullVertexImage_ihom_fullSubcategory K _
  rw [← toFullVertexImage_ι ((ihom K).map (fullVertexImage i).ι)]
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (fullVertexImage i : SSet.{v})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullVertexImage ((ihom K).map (fullVertexImage i).ι) : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (fullyFaithful_of_categorical_univ _ h1).comp
    ((fullyFaithful_of_categorical_univ _ (SSet.categoricalEquivalences.of_isIso _)).comp
      (isFullyFaithful_fullSubcategory_ι _))

/-- If `f ≫ i` is fully faithful and `i` is fully faithful, then `f` is fully faithful. -/
private theorem isFullyFaithful_of_comp {X Y Z : SSet.{v}} {f : X ⟶ Y} {i : Y ⟶ Z}
    (hi : SimplicialMap.IsFullyFaithful i) (hfi : SimplicialMap.IsFullyFaithful (f ≫ i)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hi hfi ⊢
  intro x y
  let R := coherentRealization
  let rv := coherentRealizationObjectsIso
  let HoQ := toSimplicialGeometricHomotopyCategory
  have hComp : HoQ.map (realizedHomMap R rv f (x := x) (y := y) rfl rfl) ≫
      HoQ.map (realizedHomMap R rv i (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) =
      HoQ.map (realizedHomMap R rv (f ≫ i) (x := x) (y := y) rfl rfl) := by
    rw [← HoQ.map_comp, realizedHomMap_comp R rv (f := f) (g := i) rfl rfl rfl rfl rfl rfl rfl]
  have : IsIso (HoQ.map (realizedHomMap R rv i (x := f.app (op ⦋0⦌) x)
      (y := f.app (op ⦋0⦌) y) rfl rfl)) := hi _ _
  have : IsIso (HoQ.map (realizedHomMap R rv f (x := x) (y := y) rfl rfl) ≫
      HoQ.map (realizedHomMap R rv i (x := f.app (op ⦋0⦌) x)
        (y := f.app (op ⦋0⦌) y) rfl rfl)) := hComp.symm ▸ hfi x y
  exact IsIso.of_isIso_comp_right _
    (HoQ.map (realizedHomMap R rv i (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl))

/-- Canonical currying isomorphism `(ihom (A ⊗ B)).obj D ≅ (ihom A).obj ((ihom B).obj D)`. -/
private def ihomProdCurryIso (A B Z : SSet.{v}) :
    (ihom (A ⊗ B)).obj Z ≅ (ihom A).obj ((ihom B).obj Z) :=
  ({ hom := (pre (β_ B A).hom).app Z
     inv := (pre (β_ B A).inv).app Z
     hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
     inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl } :
      (ihom (A ⊗ B)).obj Z ≅ (ihom (B ⊗ A)).obj Z) ≪≫
    (selfEnrichmentTensorIso B A).app Z

/-- Canonical isomorphism `Fun(D, C)ᵒᵖ ≅ Fun(Dᵒᵖ, Cᵒᵖ)`. -/
private def opIhomIso (D C : SSet.{v}) :
    ((ihom D).obj C).op ≅ (ihom D.op).obj C.op := by
  let : opFunctor.{v}.IsEquivalence := opEquivalence.{v}.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{v} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{v}
      (show opFunctor.{v} ⊣ opFunctor.{v} from opEquivalence.{v}.symm.toAdjunction)
  exact asIso ((expComparison opFunctor.{v} D).app C)

public section

/-- The unrestricted right represented-correspondence map
`L(Fun(C, D)) ⟶ Fun(L(C × Dᵒᵖ), spaces)` sending `r` to `(c, d) ↦ Map_D(d, r c)`. -/
@[expose] def rightMappingPairing (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet C D) ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op)) spaces.{u} :=
  mappingSpaceFamily (fst (C ⊗ D.op) (functorSimplicialSet C D) ≫ snd C D.op)
    (fst C D.op ▷ (functorSimplicialSet C D) ≫ (ihom.ev C).app D)

/-- The unrestricted left represented-correspondence map
`L(Fun(D, C)ᵒᵖ) ⟶ Fun(L(C × Dᵒᵖ), spaces)` sending `l` to `(c, d) ↦ Map_C(l d, c)`. -/
@[expose] def leftMappingPairing (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet D C).op ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op)) spaces.{u} :=
  mappingSpaceFamily (A := C)
    (snd C D.op ▷ (functorSimplicialSet D C).op ≫ opFunctor.map ((ihom.ev D).app C))
    (fst (C ⊗ D.op) (functorSimplicialSet D C).op ≫ fst C D.op)

/-- `rightAdjointPairing` is literally the restriction of `rightMappingPairing` to `Funᴿ(C, D)`. -/
theorem rightAdjointPairing_ι_eq_rightMappingPairing (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι =
      (SSet.uliftFunctor.{u + 1, u}).map (AdjointFunctorCategories.FunRight C D).ι ≫
        rightMappingPairing C D := by
  rw [rightAdjointPairing_ι, rightMappingPairing, map_mappingSpaceFamily]
  congr 1

/-- `leftAdjointPairing` is literally the restriction of `leftMappingPairing` to `Funᴸ(D, C)ᵒᵖ`. -/
theorem leftAdjointPairing_ι_eq_leftMappingPairing (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι =
      (SSet.uliftFunctor.{u + 1, u}).map
          (opFunctor.map (AdjointFunctorCategories.FunLeft D C).ι) ≫
        leftMappingPairing C D := by
  rw [leftAdjointPairing_ι, leftMappingPairing, map_mappingSpaceFamily]
  congr 1

end

/-- Target currying isomorphism `Fun(L(C × Dᵒᵖ), spaces) ≅ Fun(L C, Fun(L Dᵒᵖ, spaces))`. -/
private def rightTargetIso (C D : SSet.{u}) :
    (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} ≅
      (ihom (U.obj C)).obj ((ihom (U.obj D.op)).obj spaces.{u}) :=
  ({ hom := (pre (asIso (Functor.LaxMonoidal.μ U C D.op)).hom).app spaces.{u}
     inv := (pre (asIso (Functor.LaxMonoidal.μ U C D.op)).inv).app spaces.{u}
     hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
     inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl } :
      (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} ≅
        (ihom (U.obj C ⊗ U.obj D.op)).obj spaces.{u}) ≪≫
    ihomProdCurryIso (U.obj C) (U.obj D.op) spaces.{u}

/-- Target currying isomorphism `Fun(L(C × Dᵒᵖ), spaces) ≅ Fun(L Dᵒᵖ, Fun(L C, spaces))`. -/
private def leftTargetIso (C D : SSet.{u}) :
    (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} ≅
      (ihom (U.obj D.op)).obj ((ihom (U.obj C)).obj spaces.{u}) :=
  let iso : U.obj D.op ⊗ U.obj C ≅ U.obj (C ⊗ D.op) :=
    (β_ (U.obj D.op) (U.obj C)) ≪≫ asIso (Functor.LaxMonoidal.μ U C D.op)
  ({ hom := (pre iso.hom).app spaces.{u}
     inv := (pre iso.inv).app spaces.{u}
     hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
     inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl } :
      (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} ≅
        (ihom (U.obj D.op ⊗ U.obj C)).obj spaces.{u}) ≪≫
    ihomProdCurryIso (U.obj D.op) (U.obj C) spaces.{u}

private theorem uncurry_pre_comp {X Y Z W : SSet.{v}} (h : X ⟶ Y) (k : Z ⟶ (ihom Y).obj W) :
    uncurry (k ≫ (pre h).app W) = (h ▷ Z) ≫ uncurry k := by
  rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
    ← uncurry_eq]

private theorem uncurry_uncurry_rightTargetIso {C D : SSet.{u}} {T : SSet.{u + 1}}
    (k : T ⟶ (ihom (U.obj (C ⊗ D.op))).obj spaces.{u}) :
    uncurry (A := U.obj D.op) (uncurry (A := U.obj C) (k ≫ (rightTargetIso C D).hom)) =
      (α_ (U.obj D.op) (U.obj C) T).inv ≫
        ((β_ (U.obj D.op) (U.obj C)).hom ≫ Functor.LaxMonoidal.μ U C D.op) ▷ T ≫ uncurry k := by
  change uncurry (A := U.obj D.op) (uncurry (A := U.obj C)
    ((k ≫ (pre (Functor.LaxMonoidal.μ U C D.op)).app spaces.{u} ≫
      (pre (β_ (U.obj D.op) (U.obj C)).hom).app spaces.{u}) ≫
      (selfEnrichmentTensorIso (U.obj D.op) (U.obj C)).hom.app spaces.{u})) = _
  rw [selfEnrichmentTensorIso_uncurry, ← Category.assoc, uncurry_pre_comp, uncurry_pre_comp,
    comp_whiskerRight_assoc]

private theorem uncurry_uncurry_leftTargetIso {C D : SSet.{u}} {T : SSet.{u + 1}}
    (k : T ⟶ (ihom (U.obj (C ⊗ D.op))).obj spaces.{u}) :
    uncurry (A := U.obj C) (uncurry (A := U.obj D.op) (k ≫ (leftTargetIso C D).hom)) =
      (α_ (U.obj C) (U.obj D.op) T).inv ≫ Functor.LaxMonoidal.μ U C D.op ▷ T ≫ uncurry k := by
  change uncurry (A := U.obj C) (uncurry (A := U.obj D.op)
    ((k ≫ (pre ((β_ (U.obj D.op) (U.obj C)).hom ≫ Functor.LaxMonoidal.μ U C D.op)).app spaces.{u} ≫
      (pre (β_ (U.obj C) (U.obj D.op)).hom).app spaces.{u}) ≫
      (selfEnrichmentTensorIso (U.obj C) (U.obj D.op)).hom.app spaces.{u})) = _
  rw [selfEnrichmentTensorIso_uncurry, ← Category.assoc, uncurry_pre_comp, uncurry_pre_comp,
    ← comp_whiskerRight_assoc, SymmetricCategory.symmetry_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Under the canonical currying and universe-lift isomorphisms, `rightMappingPairing C D` is
literally postcomposition by `printedYonedaEmbedding D`. -/
private theorem rightMappingPairing_comp_rightTargetIso (C D : SSet.{u}) :
    rightMappingPairing C D ≫ (rightTargetIso C D).hom =
      simplicialULiftExpComparison.{u, u + 1} C D ≫
        (ihom (U.obj C)).map (printedYonedaEmbedding D) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_rightTargetIso]
  have hLHS : uncurry (rightMappingPairing C D) =
      Functor.LaxMonoidal.μ U (C ⊗ D.op) (functorSimplicialSet C D) ≫
        U.map (lift (fst (C ⊗ D.op) (functorSimplicialSet C D) ≫ snd C D.op)
          (fst C D.op ▷ (functorSimplicialSet C D) ≫ (ihom.ev C).app D)) ≫
        printedYonedaMap D := by
    rw [rightMappingPairing, mappingSpaceFamily_eq, uncurry_curry]
  rw [hLHS, uncurry_natural_right, uncurry_natural_left,
    simplicialULiftExpComparison, uncurry_curry]
  have hYon : uncurry (printedYonedaEmbedding D) =
      Functor.LaxMonoidal.μ U D.op D ≫ printedYonedaMap D := by
    rw [printedYonedaEmbedding_eq_mappingSpaceFamily, mappingSpaceFamily_eq, uncurry_curry]
    have hId : lift (fst D.op D) (snd D.op D) = 𝟙 (D.op ⊗ D) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hId, U.map_id, Category.id_comp]
  rw [hYon]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨y⟩, ⟨x⟩, ⟨f⟩⟩
  change (printedYonedaMap D).app d
      ((U.map (lift (fst (C ⊗ D.op) (functorSimplicialSet C D) ≫ snd C D.op)
          (fst C D.op ▷ functorSimplicialSet C D ≫ (ihom.ev C).app D))).app d
        ((Functor.LaxMonoidal.μ U (C ⊗ D.op) (functorSimplicialSet C D)).app d
          ((Functor.LaxMonoidal.μ U C D.op).app d (ULift.up x, ULift.up y), ULift.up f))) =
    (printedYonedaMap D).app d
      ((Functor.LaxMonoidal.μ U D.op D).app d
        (ULift.up y, (U.map ((ihom.ev C).app D)).app d
          ((Functor.LaxMonoidal.μ U C (functorSimplicialSet C D)).app d (ULift.up x, ULift.up f))))
  rw [liftedProduct_apply, liftedProduct_apply, liftedProduct_apply, liftedProduct_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Under the canonical opposite, currying, and universe-lift isomorphisms, `leftMappingPairing C D`
is literally postcomposition by `printedCovariantYonedaEmbedding C`. -/
private theorem leftMappingPairing_comp_leftTargetIso (C D : SSet.{u}) :
    leftMappingPairing C D ≫ (leftTargetIso C D).hom =
      U.map (opIhomIso D C).hom ≫
        simplicialULiftExpComparison.{u, u + 1} D.op C.op ≫
        (ihom (U.obj D.op)).map (printedCovariantYonedaEmbedding C) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_leftTargetIso]
  have hLHS : uncurry (leftMappingPairing C D) =
      Functor.LaxMonoidal.μ U (C ⊗ D.op) (functorSimplicialSet D C).op ≫
        U.map (lift
          (snd C D.op ▷ (functorSimplicialSet D C).op ≫ opFunctor.map ((ihom.ev D).app C))
          (fst (C ⊗ D.op) (functorSimplicialSet D C).op ≫ fst C D.op)) ≫
        printedYonedaMap C := by
    rw [leftMappingPairing, mappingSpaceFamily_eq, uncurry_curry]
  have hCoY : uncurry (printedCovariantYonedaEmbedding C) =
      Functor.LaxMonoidal.μ U C C.op ≫ U.map (β_ C C.op).hom ≫ printedYonedaMap C := by
    rw [printedCovariantYonedaEmbedding_eq, uncurry_curry]
  rw [hLHS, ← Category.assoc (U.map _), uncurry_natural_right, uncurry_natural_left,
    uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry, hCoY]
  have hop : uncurry (opIhomIso D C).hom = opFunctor.map ((ihom.ev D).app C) := by
    let : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
    let : MonoidalClosedFunctor opFunctor.{u} :=
      cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
        (show opFunctor.{u} ⊣ opFunctor.{u} from opEquivalence.{u}.symm.toAdjunction)
    have hpc : CartesianMonoidalCategory.prodComparison opFunctor.{u} D ((ihom D).obj C) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    change uncurry ((expComparison opFunctor.{u} D).app C) = _
    rw [uncurry_expComparison]
    have hinv : inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} D ((ihom D).obj C)) = 𝟙 _ := by
      apply (IsIso.eq_inv_of_hom_inv_id ?_).symm
      rw [hpc, Category.id_comp]
      rfl
    change inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} D ((ihom D).obj C)) ≫
        opFunctor.map ((ihom.ev D).app C) = _
    rw [hinv, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ⟨y⟩, ⟨f⟩⟩
  have hev : ((ihom.ev D.op).app C.op).app d (y, (opIhomIso D C).hom.app d f) =
      (opFunctor.map ((ihom.ev D).app C)).app d (y, f) :=
    congrArg (fun m : D.op ⊗ ((ihom D).obj C).op ⟶ C.op ↦ m.app d (y, f))
      ((uncurry_eq (opIhomIso D C).hom).symm.trans hop)
  change (printedYonedaMap C).app d
      ((U.map (lift
          (snd C D.op ▷ (functorSimplicialSet D C).op ≫ opFunctor.map ((ihom.ev D).app C))
          (fst (C ⊗ D.op) (functorSimplicialSet D C).op ≫ fst C D.op))).app d
        ((Functor.LaxMonoidal.μ U (C ⊗ D.op) (functorSimplicialSet D C).op).app d
          ((Functor.LaxMonoidal.μ U C D.op).app d (ULift.up x, ULift.up y), ULift.up f))) =
    (printedYonedaMap C).app d
      ((U.map (β_ C C.op).hom).app d
        ((Functor.LaxMonoidal.μ U C C.op).app d
          (ULift.up x, (U.map ((ihom.ev D.op).app C.op)).app d
            ((Functor.LaxMonoidal.μ U D.op ((ihom D.op).obj C.op)).app d
              (ULift.up y, ULift.up ((opIhomIso D C).hom.app d f))))))
  rw [liftedProduct_apply, liftedProduct_apply, liftedProduct_apply, liftedProduct_apply]
  exact congrArg (fun z : C.op.obj d ↦ (printedYonedaMap C).app d (ULift.up (z, x))) hev.symm

public section

set_option backward.isDefEq.respectTransparency false in
/-- The unrestricted right represented-correspondence map
`L(Fun(C, D)) ⟶ Fun(L(C × Dᵒᵖ), spaces)` is fully faithful for all quasicategories `C, D`. -/
theorem rightMappingPairing_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (rightMappingPairing C D) := by
  let : IsIso (simplicialULiftExpComparison.{u, u + 1} C D) :=
    isIso_simplicialULiftExpComparison C D
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (functorSimplicialSet (U.obj D.op) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hRHS : SimplicialMap.IsFullyFaithful
      (simplicialULiftExpComparison.{u, u + 1} C D ≫
        (ihom (U.obj C)).map (printedYonedaEmbedding D)) :=
    (fullyFaithful_of_categorical_univ _ (SSet.categoricalEquivalences.of_isIso _)).comp
      (isFullyFaithful_ihom_map (printedYonedaEmbedding_isFullyFaithful D))
  exact isFullyFaithful_of_comp
    (fullyFaithful_of_categorical_univ (rightTargetIso C D).hom
      (SSet.categoricalEquivalences.of_isIso (rightTargetIso C D).hom))
    ((rightMappingPairing_comp_rightTargetIso C D).symm ▸ hRHS)

set_option backward.isDefEq.respectTransparency false in
/-- The unrestricted left represented-correspondence map
`L(Fun(D, C)ᵒᵖ) ⟶ Fun(L(C × Dᵒᵖ), spaces)` is fully faithful for all quasicategories `C, D`. -/
theorem leftMappingPairing_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (leftMappingPairing C D) := by
  let : IsIso (simplicialULiftExpComparison.{u, u + 1} D.op C.op) :=
    isIso_simplicialULiftExpComparison D.op C.op
  let : (U.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : (functorSimplicialSet (U.obj C) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hRHS : SimplicialMap.IsFullyFaithful
      (U.map (opIhomIso D C).hom ≫
        simplicialULiftExpComparison.{u, u + 1} D.op C.op ≫
        (ihom (U.obj D.op)).map (printedCovariantYonedaEmbedding C)) :=
    (fullyFaithful_of_categorical_univ _ (SSet.categoricalEquivalences.of_isIso _)).comp
      ((fullyFaithful_of_categorical_univ _ (SSet.categoricalEquivalences.of_isIso _)).comp
        (isFullyFaithful_ihom_map (printedCovariantYonedaEmbedding_isFullyFaithful C)))
  exact isFullyFaithful_of_comp
    (fullyFaithful_of_categorical_univ (leftTargetIso C D).hom
      (SSet.categoricalEquivalences.of_isIso (leftTargetIso C D).hom))
    ((leftMappingPairing_comp_leftTargetIso C D).symm ▸ hRHS)

end

private theorem isFullyFaithful_ulift_fullSubcategory_ι {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) :
    SimplicialMap.IsFullyFaithful (U.map (fullSubcategory X P).ι) := by
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hMonoU : Mono (U.map (fullSubcategory X P).ι) := by
    have : ∀ d, Mono ((U.map (fullSubcategory X P).ι).app d) := fun d ↦ by
      rw [mono_iff_injective]
      rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up ((mono_iff_injective _).1
        (inferInstanceAs (Mono ((fullSubcategory X P).ι.app d))) (congrArg ULift.down hab))
    exact NatTrans.mono_of_mono_app _
  have hMonoTo : Mono (toFullVertexImage (U.map (fullSubcategory X P).ι)) :=
    mono_of_mono_fac (toFullVertexImage_ι _)
  have hIsoTo : IsIso (toFullVertexImage (U.map (fullSubcategory X P).ι)) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (CategoryTheory.isIso_iff_bijective _).2
    refine ⟨(mono_iff_injective _).1
      (inferInstanceAs (Mono ((toFullVertexImage (U.map (fullSubcategory X P).ι)).app d))), ?_⟩
    rintro ⟨⟨s⟩, hs⟩
    have hmem : s ∈ (fullSubcategory X P).obj d := by
      have h0 : ∀ v : (stdSimplex.obj d.unop) _⦋0⦌,
          (SSet.yonedaEquiv.symm s).app (op ⦋0⦌) v ∈ (fullSubcategory X P).obj (op ⦋0⦌) := by
        intro v
        have hv : ULift.up ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) v) ∈
            (fullVertexImage (U.map (fullSubcategory X P).ι)).obj (op ⦋0⦌) := by
          have hv' := (fullVertexImage (U.map (fullSubcategory X P).ι)).map
            (stdSimplex.objEquiv v).op hs
          rw [SSet.yonedaEquiv_symm_app]
          exact hv'
        obtain ⟨⟨a⟩, ha⟩ := (mem_fullVertexImage_vertex_iff _ _).1 hv
        have ha' : a.val = (SSet.yonedaEquiv.symm s).app (op ⦋0⦌) v := congrArg ULift.down ha
        exact ha' ▸ a.property
      have hR : Subcomplex.range (SSet.yonedaEquiv.symm s) ≤ fullSubcategory X P :=
        range_le_fullSubcategory_of_vertices P (SSet.yonedaEquiv.symm s) fun v ↦
          (mem_fullSubcategory_obj_zero P _).1 (h0 v)
      exact hR d ⟨stdSimplex.objEquiv.symm (𝟙 d.unop), by
        rw [SSet.yonedaEquiv_symm_app]
        simp⟩
    refine ⟨ULift.up ⟨s, hmem⟩, Subtype.ext ?_⟩
    exact congrFun (congrArg (fun (m : U.obj (fullSubcategory X P : SSet.{u}) ⟶ U.obj X) ↦
      (m.app d : _ → _)) (toFullVertexImage_ι (U.map (fullSubcategory X P).ι)))
      (ULift.up ⟨s, hmem⟩)
  rw [← toFullVertexImage_ι (U.map (fullSubcategory X P).ι)]
  exact (fullyFaithful_of_categorical_univ _ (SSet.categoricalEquivalences.of_isIso _)).comp
    (isFullyFaithful_fullSubcategory_ι _)

public section

/-- `rightAdjointPairing C D` is fully faithful. -/
theorem rightAdjointPairing_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (rightAdjointPairing C D) := by
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine isFullyFaithful_of_comp (isFullyFaithful_fullSubcategory_ι _) ?_
  rw [rightAdjointPairing_ι_eq_rightMappingPairing]
  exact (isFullyFaithful_ulift_fullSubcategory_ι _).comp (rightMappingPairing_isFullyFaithful C D)

/-- `leftAdjointPairing C D` is fully faithful. -/
theorem leftAdjointPairing_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (leftAdjointPairing C D) := by
  let : (functorSimplicialSet D C).Quasicategory := functorSimplicialSet_quasicategory D C
  let : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine isFullyFaithful_of_comp (isFullyFaithful_fullSubcategory_ι _) ?_
  rw [leftAdjointPairing_ι_eq_leftMappingPairing]
  have hOp : SimplicialMap.IsFullyFaithful
      (U.map (opFunctor.map (AdjointFunctorCategories.FunLeft D C).ι)) := by
    let : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hFFop : SimplicialMap.IsFullyFaithful
        (opFunctor.map (AdjointFunctorCategories.FunLeft D C).ι) :=
      SimplicialMap.isFullyFaithful_op (isFullyFaithful_fullSubcategory_ι _)
    let : (functorSimplicialSet D C).op.Quasicategory := quasicategory_op
    let : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op.Quasicategory := quasicategory_op
    have hCat : SSet.categoricalEquivalences
        (toFullVertexImage (opFunctor.map (AdjointFunctorCategories.FunLeft D C).ι)) :=
      ((isCategoricalEquivalence_toFullVertexImage_iff _).2 hFFop).categoricalEquivalences
    rw [← toFullVertexImage_ι (opFunctor.map (AdjointFunctorCategories.FunLeft D C).ι),
      Functor.map_comp]
    exact (fullyFaithful_of_categorical_univ _
      (categoricalEquivalences_uliftFunctor_map hCat)).comp
      (isFullyFaithful_ulift_fullSubcategory_ι _)
  exact hOp.comp (leftMappingPairing_isFullyFaithful C D)

end

end Exponentiation

/-! ### Section 3: Native unit criterion and mapping-space adjunction characterization -/

section UnitCriterion

local notation "HoQ" => toSimplicialGeometricHomotopyCategory
local notation "CohR" => coherentRealization
local notation "CohRV" => coherentRealizationObjectsIso

public section

/-- Native biconditional unit criterion on `unitMappingSpaceMap` (Step 2 of
`#3581#issuecomment-8021943952`): a transformation `η : 𝟙 C ⟹ f ≫ g` is a universal unit
if and only if every `unitMappingSpaceMap η x y` is a weak homotopy equivalence. -/
theorem AdjunctionUnitTransformation.isUnit_iff_isIso_unitMappingSpaceMap
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) :
    η.IsUnit ↔ ∀ (x : C _⦋0⦌) (y : D _⦋0⦌),
      IsIso ((HoQ).map (unitMappingSpaceMap η x y)) := by
  refine ⟨fun hη x y ↦ isIso_unitMappingSpaceMap η hη x y, fun h ↦ ?_⟩
  apply η.isUnit_iff_isIso_geometricHomMap.2
  intro x y
  let a := vertex CohR CohRV (f.app (op ⦋0⦌) x)
  let b := vertex CohR CohRV y
  have hu := isIso_realizationSingularUnit_map D a b
  have hu' := isIso_realizationSingularUnit_map C (vertex CohR CohRV x)
    (vertex CohR CohRV (g.app (op ⦋0⦌) y))
  have hnat : (realizationSingularUnit D).map a b ≫ homMap (realizationSingularFunctor g)
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y) =
      realizedHomMap CohR CohRV g (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
        (realizationSingularUnit C).map _ _ := by
    have h₁ := homMap_comp (realizationSingularUnit_naturality g) (a := a) (b := b) rfl rfl
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y)
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y)
    have h₂ := homMap_comp (F := (CohR).map g) (G := realizationSingularUnit C) rfl
      (a := a) (b := b) (vertex_map CohR CohRV g _) (vertex_map CohR CohRV g y) rfl rfl
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y)
    have e := h₁.trans h₂.symm
    simp only [homMap, eqToHom_refl, Category.comp_id] at e
    exact e
  have key : (HoQ).map ((realizationSingularUnit D).map a b) ≫
      (HoQ).map (unitMappingSpaceMap η x y) =
      η.geometricHomMap x y ≫ (HoQ).map ((realizationSingularUnit C).map (vertex CohR CohRV x)
        (vertex CohR CohRV (g.app (op ⦋0⦌) y))) := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq,
      homotopyEnrichmentEdge_eq_realizedEdgePoint]
    refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (homotopyHomMap g rfl rfl ≫ ·)
      (map_precomposeVertex_eq (realizedEdgePoint (η.component x))
        (vertex CohR CohRV (g.app (op ⦋0⦌) y)))))
    refine ((HoQ).map_comp _ _).symm.trans (Eq.trans (congrArg (HoQ).map ?_)
      (((HoQ).map_comp _ _).trans (congrArg (· ≫ _) ((HoQ).map_comp _ _))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact (map_precomposeVertex (realizationSingularUnit C) (realizedEdgePoint (η.component x))
      (vertex CohR CohRV (g.app (op ⦋0⦌) y))).symm
  have hComp : IsIso (η.geometricHomMap x y ≫
      (HoQ).map ((realizationSingularUnit C).map (vertex CohR CohRV x)
        (vertex CohR CohRV (g.app (op ⦋0⦌) y)))) := by
    rw [← key]
    exact IsIso.comp_isIso' hu (h x y)
  exact IsIso.of_isIso_comp_right _
    ((HoQ).map ((realizationSingularUnit C).map (vertex CohR CohRV x)
      (vertex CohR CohRV (g.app (op ⦋0⦌) y))))

end

private theorem leftFibrationTotal_quasicategory {C E : SSet.{v}} [C.Quasicategory]
    {p : E ⟶ C} (hp : leftFibrations p) : E.Quasicategory :=
  have : InnerFibration p := (innerFibration_iff p).2 (leftFibrations_le_innerFibrations p hp)
  quasicategory_of_innerFibration p

private theorem categoricalEquivalences_of_covariant_leftFibrations
    {S : SSet.{v}} [S.Quasicategory] {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) : SSet.categoricalEquivalences f.left := by
  let F := overOpFunctor S
  let g := F.map f
  have hp' : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hq' : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).1 hq
  have hpg : rightFibrations (g.left ≫ (F.obj Q).hom) := g.w.symm ▸ hp'
  let : S.op.Quasicategory := quasicategory_op
  have hCart := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hpg)
  have hCartQ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hq')
  have hFiberKan := (isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _).1
    ((isRightFibration_iff_rightFibrations _).2 hp')
  have hFiberKanQ := (isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _).1
    ((isRightFibration_iff_rightFibrations _).2 hq')
  have hPoint := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences g hp' hq'
    (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  apply (categoricalEquivalences_op_iff f.left).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers g.left (F.obj Q).hom
    hCart.1 hCartQ.1 (fun e _ ↦ hCartQ.2 (e ≫ g.left))
  intro s
  let t : (Δ[0] : SSet.{v}) ⟶ S.op := SSet.const s
  have hK := hFiberKan.2 s
  have hL := hFiberKanQ.2 s
  have hpb : IsPullback (pullback.fst (g.left ≫ (F.obj Q).hom) t)
      (pullback.snd (g.left ≫ (F.obj Q).hom) t) (F.obj P).hom t :=
    g.w ▸ IsPullback.of_hasPullback (g.left ≫ (F.obj Q).hom) t
  let e := hpb.isoPullback
  have hMap : baseChangeMap (r := g.left) (q := (F.obj Q).hom) rfl t =
      e.hom ≫ ((Over.pullback t).map g).left := by
    let lmap : pullback (F.obj P).hom t ⟶ pullback (F.obj Q).hom t :=
      pullback.lift (pullback.fst _ _ ≫ g.left) (pullback.snd _ _) (by
        rw [Category.assoc, g.w, pullback.condition])
    change _ = e.hom ≫ lmap
    apply pullback.hom_ext
    · rw [baseChangeMap_fst, Category.assoc]
      change _ = e.hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, hpb.isoPullback_hom_fst_assoc]
    · rw [baseChangeMap_snd, Category.assoc]
      change _ = e.hom ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
      rw [pullback.lift_snd, hpb.isoPullback_hom_snd]
  rw [hMap]
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom).comp
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  let : (pullback (F.obj Q).hom t).KanComplex := hL
  exact (categoricalEquivalences_iff_kanComplex_and_isIso _).2 ⟨hK,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hPoint t))⟩

private theorem exists_final_iff_of_categoricalEquivalences_univ {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    (∃ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal X x) ↔
      ∃ y : Y _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal Y y := by
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩)
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f.app (op ⦋0⦌) x, (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence he x).2
        ((SimplicialMap.isHFinal_iff_isFinal x).2 hx))⟩
  · rintro ⟨y, hy⟩
    exact ⟨g.app (op ⦋0⦌) y, (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hg y).2
        ((SimplicialMap.isHFinal_iff_isFinal y).2 hy))⟩

private theorem exists_final_op_iff_of_zigzag {S : SSet.{v}} [S.Quasicategory]
    {P Q : Over S} (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (h : LeftFibrationCovariantZigzag P Q) :
    (∃ x : P.left.op _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal P.left.op x) ↔
      ∃ y : Q.left.op _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal Q.left.op y := by
  induction h with
  | rel A B hAB =>
    obtain ⟨hA, hB, f, hf⟩ := hAB
    let : A.left.Quasicategory := leftFibrationTotal_quasicategory hA
    let : B.left.Quasicategory := leftFibrationTotal_quasicategory hB
    let : A.left.op.Quasicategory := quasicategory_op
    let : B.left.op.Quasicategory := quasicategory_op
    exact exists_final_iff_of_categoricalEquivalences_univ
      ((categoricalEquivalences_op_iff f.left).2
        (categoricalEquivalences_of_covariant_leftFibrations f hA hB hf))
  | refl => rfl
  | symm _ _ _ ih => exact (ih hq hp).symm
  | trans A B C hAB hBC ihAB ihBC =>
    have hleft (X Y : Over S) (hXY : LeftFibrationCovariantZigzag X Y) :
        leftFibrations X.hom ↔ leftFibrations Y.hom := by
      induction hXY with
      | rel _ _ h' => exact ⟨fun _ ↦ h'.2.1, fun _ ↦ h'.1⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hB : leftFibrations B.hom := (hleft A B hAB).1 hp
    exact (ihAB hp hB).trans (ihBC hB hq)

private def uliftBoundaryIso (n : ℕ) :
    U.obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{u + 1}) where
  hom :=
    { app := fun d ↦ ↾fun s ↦
        ⟨(uliftStdIso.{u, u + 1} ⦋n⦌).hom.app d (ULift.up s.down.val), s.down.property⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun d ↦ ↾fun s ↦
        ULift.up ⟨((uliftStdIso.{u, u + 1} ⦋n⦌).inv.app d s.val).down, s.property⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem uliftBoundaryIso_ι (n : ℕ) :
    (uliftBoundaryIso n).hom ≫ (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι =
      U.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ (uliftStdIso.{u, u + 1} ⦋n⦌).hom :=
  rfl

private theorem exists_final_ulift_iff {X : SSet.{u}} [X.Quasicategory] :
    (∃ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal X x) ↔
      ∃ x : (U.obj X) _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal (U.obj X) x := by
  let ff : U.FullyFaithful := fullyFaithfulSSetULift
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨ULift.up x, fun n b hb ↦ ?_⟩
    let b' : (∂Δ[n + 1] : SSet.{u}) ⟶ X := ff.preimage ((uliftBoundaryIso (n + 1)).hom ≫ b)
    have hb' : b'.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) = x := by
      let v₀ : (U.obj (∂Δ[n + 1] : SSet.{u})) _⦋0⦌ :=
        ULift.up (LeanFormalizations.Quasicategories.boundaryLastVertex n)
      have h1 : (U.map b').app (op ⦋0⦌) v₀ = ((uliftBoundaryIso (n + 1)).hom ≫ b).app (op ⦋0⦌) v₀ :=
        congrFun (congrArg (fun (m : U.obj (∂Δ[n + 1] : SSet.{u}) ⟶ U.obj X) ↦
          (m.app (op ⦋0⦌) : _ → _))
          (ff.map_preimage ((uliftBoundaryIso (n + 1)).hom ≫ b))) v₀
      exact congrArg ULift.down (h1.trans hb)
    obtain ⟨g, hg⟩ := hx n b' hb'
    refine ⟨(uliftStdIso.{u, u + 1} ⦋n + 1⦌).inv ≫ U.map g, ?_⟩
    apply (cancel_epi (uliftBoundaryIso (n + 1)).hom).1
    rw [← Category.assoc, uliftBoundaryIso_ι, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp, hg]
    exact ff.map_preimage _
  · rintro ⟨⟨x⟩, hx⟩
    refine ⟨x, fun n b hb ↦ ?_⟩
    let b' : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ U.obj X := (uliftBoundaryIso (n + 1)).inv ≫ U.map b
    have hb' : b'.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
        ULift.up x := congrArg ULift.up hb
    obtain ⟨g, hg⟩ := hx n b' hb'
    refine ⟨ff.preimage ((uliftStdIso.{u, u + 1} ⦋n + 1⦌).hom ≫ g), ?_⟩
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← uliftBoundaryIso_ι,
      Category.assoc, hg, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- If `L(lᵒᵖ) ≫ printedYonedaPresheaf c` is homotopic to `printedYonedaPresheaf d` for every
`c ∈ C`, then `l : D ⟶ C` admits a right adjoint (HTT Proposition 5.2.4.2 via Yoneda). -/
private theorem exists_rightAdjoint_of_pullback_yoneda_representable
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (l : D ⟶ C)
    (h : ∀ c : C _⦋0⦌, ∃ d : D _⦋0⦌,
      AreHomotopic (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c)
        (printedYonedaPresheaf d)) :
    ∃ r : C ⟶ D, IsQuasicategoryLeftAdjoint l r := by
  apply (PresentableAdjointFunctor.exists_rightAdjoint_iff_pointOvercategory_final l).2
  intro c
  obtain ⟨d, hd⟩ := h c
  let py := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  let pC := printedPresheafRightFibration C (printedYonedaVertex c)
  let qC := pullback.snd pointedSpacesProjection (printedYonedaPresheaf c)
  let qL := pullback.snd pointedSpacesProjection (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c)
  let qD := pullback.snd pointedSpacesProjection (printedYonedaPresheaf d)
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 quasicategory_op
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have hqL_lf : leftFibrations qL :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hqD_lf : leftFibrations qD :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hZig : LeftFibrationCovariantZigzag (Over.mk qL) (Over.mk qD) :=
    pointedSpacesPullback_zigzag_of_areHomotopic hd
  have hFinalD : ∃ x : (pullback pointedSpacesProjection (printedYonedaPresheaf d)).op _⦋0⦌,
      LeanFormalizations.Quasicategories.IsFinal _ x := by
    let : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (U.obj (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let pD := printedPresheafRightFibration D (printedYonedaVertex d)
    let : InnerFibration pD := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
      (rightFibrations_printedPresheafRightFibration D (printedYonedaVertex d)))
    let : ((pullback pointedSpacesProjection
        (printedPresheafMap D (printedYonedaVertex d))).op).Quasicategory :=
      quasicategory_of_innerFibration pD
    have hD0 : ∃ x : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌,
        LeanFormalizations.Quasicategories.IsFinal _ x :=
      (isRepresentableRightFibration_pointOvercategory d).2
    have hDU : ∃ x : (U.obj (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))) _⦋0⦌,
        LeanFormalizations.Quasicategories.IsFinal _ x := exists_final_ulift_iff.1 hD0
    have hCatD : SSet.categoricalEquivalences (printedYonedaOvercategoryToClassifier d) :=
      categoricalEquivalences_printedYonedaOvercategoryToClassifier d
    exact (exists_final_iff_of_categoricalEquivalences_univ hCatD).1 hDU
  have hFinalL : ∃ x : (pullback pointedSpacesProjection
      (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c)).op _⦋0⦌,
      LeanFormalizations.Quasicategories.IsFinal _ x :=
    (exists_final_op_iff_of_zigzag hqL_lf hqD_lf hZig).2 hFinalD
  have hRight_py : rightFibrations (U.map py) :=
    rightFibrations_ulift ((isRightFibration_iff_rightFibrations py).1
      (isRightFibration_simplicialOvercategoryProjection _))
  have hRight_pC : rightFibrations pC :=
    rightFibrations_printedPresheafRightFibration C (printedYonedaVertex c)
  have hpbU : IsPullback (U.map (pullback.fst py l)) (U.map (pullback.snd py l))
      (U.map py) (U.map l) :=
    U.map_isPullback (IsPullback.of_hasPullback py l)
  let P_op := (pullback pointedSpacesProjection
    (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c)).op
  let tL : pullback pointedSpacesProjection
      (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c) ⟶
      pullback pointedSpacesProjection (printedYonedaPresheaf c) :=
    pullback.lift (pullback.fst pointedSpacesProjection
      (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c))
      (qL ≫ U.map (opFunctor.map l))
      (by rw [pullback.condition, Category.assoc])
  have hpb_qL : IsPullback tL qL qC (U.map (opFunctor.map l)) := by
    have hOut : IsPullback
        (tL ≫ pullback.fst pointedSpacesProjection (printedYonedaPresheaf c))
        qL pointedSpacesProjection (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c) := by
      rw [pullback.lift_fst]
      exact IsPullback.of_hasPullback _ _
    exact hOut.of_right (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf c))
  let bC := printedPresheafRightFibrationBaseIso C
  let bD := printedPresheafRightFibrationBaseIso D
  have hnat_b : opFunctor.map (U.map (opFunctor.map l)) ≫ bC.hom = bD.hom ≫ U.map l := by
    change U.map (opFunctor.map (opFunctor.map l)) ≫
        U.map (SSet.opFunctorCompOpFunctorIso.hom.app C) =
      U.map (SSet.opFunctorCompOpFunctorIso.hom.app D) ≫ U.map l
    rw [← U.map_comp, ← U.map_comp]
    exact congrArg U.map (SSet.opFunctorCompOpFunctorIso.hom.naturality l)
  let Op := SSet.opFunctor.{u + 1}
  let : Op.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hpb_Pop : IsPullback (Op.map tL) (Op.map qL ≫ bD.hom) pC (U.map l) :=
    (Op.map_isPullback hpb_qL).paste_vert (IsPullback.of_vert_isIso ⟨hnat_b⟩)
  let : (U.obj (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (quasicategory_simplicialOvercategory _)
  let : InnerFibration pC := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRight_pC)
  let : ((pullback pointedSpacesProjection
      (printedPresheafMap C (printedYonedaVertex c))).op).Quasicategory :=
    quasicategory_of_innerFibration pC
  let : (pullback py l).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback
      (IsPullback.of_hasPullback py l)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection _))).1
  let : (U.obj (pullback py l)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : P_op.Quasicategory := by
    have : (pullback pointedSpacesProjection
        (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c)).Quasicategory :=
      leftFibrationTotal_quasicategory hqL_lf
    exact quasicategory_op
  let hIsoU : U.obj (pullback py l) ⟶ P_op :=
    hpb_Pop.lift (U.map (pullback.fst py l) ≫ printedYonedaOvercategoryToClassifier c)
      (U.map (pullback.snd py l)) (by
        rw [Category.assoc, printedYonedaOvercategoryToClassifier_projection,
          ← Functor.map_comp, pullback.condition, Functor.map_comp])
  have hCat_pb : SSet.categoricalEquivalences hIsoU :=
    categoricalEquivalences_of_pullbackMap hpbU.flip hpb_Pop.flip
      (quasicategoryIsofibrations_of_isRightFibration
        ((isRightFibration_iff_rightFibrations _).2 hRight_py))
      (quasicategoryIsofibrations_of_isRightFibration
        ((isRightFibration_iff_rightFibrations _).2 hRight_pC))
      (by simp : U.map l ≫ 𝟙 (U.obj C) = 𝟙 (U.obj D) ≫ U.map l)
      (by rw [Category.comp_id]; exact (printedYonedaOvercategoryToClassifier_projection c).symm)
      (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.id_mem _)
      (categoricalEquivalences_printedYonedaOvercategoryToClassifier c)
      (m := hIsoU) (hpb_Pop.lift_snd _ _ _) (hpb_Pop.lift_fst _ _ _)
  exact exists_final_ulift_iff.2
    ((exists_final_iff_of_categoricalEquivalences_univ hCat_pb).2 hFinalL)

private theorem areHomotopic_iff_mk_iso {A B : SSet.{v}} [B.Quasicategory] (f g : A ⟶ B) :
    AreHomotopic f g ↔
      Nonempty (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv A B).symm f) ≅
        SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv A B).symm g)) := by
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem lift_const_ihom_ev_univ {K X : SSet.{v}} (x : (functorSimplicialSet K X) _⦋0⦌) :
    lift (𝟙 K) (SSet.const x) ≫ (ihom.ev K).app X = functorSimplicialSetVertexEquiv K X x := by
  have h1 : functorSimplicialSetSimplexEquiv K X ⦋0⦌ x = K ◁ SSet.const x ≫ (ihom.ev K).app X :=
    (congrArg uncurry (SSet.yonedaEquiv_symm_zero x)).trans (uncurry_eq _)
  have h2 := (functorSimplicialSetVertexEquiv_apply x).trans
    (congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) h1)
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const] at h2
  exact h2.symm

public section

set_option backward.isDefEq.respectTransparency false in
/-- Two functors `l : D ⟶ C` and `r : C ⟶ D` between quasicategories are adjoint if and only if
their actual two-variable mapping-space diagrams `Map_C(l d, c)` and `Map_D(d, r c)` are homotopic
in `Fun(L(C × Dᵒᵖ), spaces)`. -/
theorem isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (l : D ⟶ C) (r : C ⟶ D) :
    IsQuasicategoryLeftAdjoint l r ↔
      AreHomotopic
        (mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op))
        (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) := by
  constructor
  · intro h
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 h
    exact η.areHomotopic_mappingSpaceDiagram hη (snd C D.op) (fst C D.op)
  · intro h
    have hRep : ∀ c : C _⦋0⦌, ∃ d : D _⦋0⦌,
        AreHomotopic (U.map (opFunctor.map l) ≫ printedYonedaPresheaf c)
          (printedYonedaPresheaf d) := by
      intro c
      refine ⟨r.app (op ⦋0⦌) c, ?_⟩
      have hc := h.comp_left (U.map (lift (SSet.const c) (𝟙 D.op)))
      rw [map_mappingSpaceDiagram, map_mappingSpaceDiagram,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst_assoc,
        SSet.const_comp] at hc
      rw [printedYonedaPresheaf_eq_mappingSpaceDiagram, printedYonedaPresheaf_eq_mappingSpaceDiagram,
        map_mappingSpaceDiagram, Category.comp_id, SSet.comp_const]
      exact hc
    obtain ⟨r', hr'⟩ := exists_rightAdjoint_of_pullback_yoneda_representable l hRep
    obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r').1 hr'
    have hDiag : AreHomotopic
        (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r'))
        (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) :=
      (η'.areHomotopic_mappingSpaceDiagram hη' (snd C D.op) (fst C D.op)).symm.trans h
    let v' : (functorSimplicialSet C D) _⦋0⦌ := (functorSimplicialSetVertexEquiv C D).symm r'
    let v : (functorSimplicialSet C D) _⦋0⦌ := (functorSimplicialSetVertexEquiv C D).symm r
    have hv (f : C ⟶ D) :
        functorSimplicialSetVertexEquiv _ _
          ((rightMappingPairing C D).app (op ⦋0⦌)
            (ULift.up ((functorSimplicialSetVertexEquiv C D).symm f))) =
          mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ f) := by
      refine (mappingSpaceFamily_vertex _ _ _).trans (congrArg₂ mappingSpaceDiagram ?_ ?_)
      · rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · have hEv : lift (𝟙 C) (SSet.const ((functorSimplicialSetVertexEquiv C D).symm f)) ≫
            (ihom.ev C).app D = f :=
          (lift_const_ihom_ev_univ _).trans (Equiv.apply_symm_apply _ f)
        have hL : lift (𝟙 (C ⊗ D.op)) (SSet.const ((functorSimplicialSetVertexEquiv C D).symm f)) ≫
            fst C D.op ▷ functorSimplicialSet C D =
            fst C D.op ≫ lift (𝟙 C) (SSet.const ((functorSimplicialSetVertexEquiv C D).symm f)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hL, Category.assoc, hEv]
    have h1 : (rightMappingPairing C D).app (op ⦋0⦌) (ULift.up v') =
        (functorSimplicialSetVertexEquiv _ _).symm
          (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r')) :=
      (Equiv.eq_symm_apply _).2 (hv r')
    have h2 : (rightMappingPairing C D).app (op ⦋0⦌) (ULift.up v) =
        (functorSimplicialSetVertexEquiv _ _).symm
          (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) :=
      (Equiv.eq_symm_apply _).2 (hv r)
    obtain ⟨eDiag⟩ := (areHomotopic_iff_mk_iso _ _).1 hDiag
    have eImg : (SSet.mapHomotopyCategory (rightMappingPairing C D)).obj
          (SSet.HomotopyCategory.mk (ULift.up v')) ≅
        (SSet.mapHomotopyCategory (rightMappingPairing C D)).obj
          (SSet.HomotopyCategory.mk (ULift.up v)) :=
      eqToIso (congrArg SSet.HomotopyCategory.mk h1) ≪≫ eDiag ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk h2.symm)
    obtain ⟨hFF⟩ := (rightMappingPairing_isFullyFaithful C D).ordinary
    let eLift : SSet.HomotopyCategory.mk (ULift.up v' : (U.obj (functorSimplicialSet C D)) _⦋0⦌) ≅
        SSet.HomotopyCategory.mk (ULift.up v) :=
      hFF.preimageIso eImg
    let eDown : SSet.HomotopyCategory.mk v' ≅ SSet.HomotopyCategory.mk v :=
      (homotopyCategoryULiftDown (functorSimplicialSet C D)).mapIso eLift
    have hHom : AreHomotopic r' r := (areHomotopic_iff_mk_iso r' r).2 ⟨eDown⟩
    exact hr'.of_areHomotopic_right hHom

end

end UnitCriterion

/-! ### Section 4: Both actual pairing functors are categorical equivalences -/

section PairingEquivalences

private theorem toEssentialImage_isCategoricalEquivalence {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful f) :
    SSet.categoricalEquivalences (toEssentialImage f) := by
  let : (essentialImageSubcategory f : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hFF : SimplicialMap.IsFullyFaithful (toEssentialImage f) :=
    isFullyFaithful_of_comp (isFullyFaithful_fullSubcategory_ι _)
      ((toEssentialImage_ι f).symm ▸ hf)
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (SimplicialMap.isGeometricEquivalence_iff (toEssentialImage f)).2
  refine ⟨hFF, ⟨fun y ↦ ?_⟩⟩
  induction y using SSet.HomotopyCategory.rec with
  | mk y =>
    obtain ⟨x, ⟨e⟩⟩ := (mem_fullSubcategory_obj_zero (essentialImageProperty f) y.val).1 y.property
    obtain ⟨hFFι⟩ := (isFullyFaithful_fullSubcategory_ι (essentialImageProperty f)).ordinary
    have hcomp : SSet.mapHomotopyCategory (toEssentialImage f) ⋙
        SSet.mapHomotopyCategory (essentialImageSubcategory f).ι = SSet.mapHomotopyCategory f :=
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _).symm).trans
        (congrArg SSet.mapHomotopyCategory (toEssentialImage_ι f))
    exact ⟨x, ⟨hFFι.preimageIso (eqToIso (Functor.congr_obj hcomp x) ≪≫ e)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem vertexEquiv_ihom_map {K X Y : SSet.{v}} (g : X ⟶ Y) (f : K ⟶ X) :
    functorSimplicialSetVertexEquiv K Y
        (((ihom K).map g).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv K X).symm f)) =
      f ≫ g := by
  rw [← lift_const_ihom_ev_univ]
  have h1 : lift (𝟙 K) (SSet.const (((ihom K).map g).app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv K X).symm f))) =
      lift (𝟙 K) (SSet.const ((functorSimplicialSetVertexEquiv K X).symm f)) ≫
        K ◁ (ihom K).map g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.const_comp]
      rfl
  rw [h1, Category.assoc, ihom.ev_naturality, ← Category.assoc, lift_const_ihom_ev_univ,
    Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem comp_app_zero {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) (x : X _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = h.app (op ⦋0⦌) x := by
  subst w
  rfl

private theorem iso_inv_hom_apply_zero {X Y : SSet.{v}} (e : X ≅ Y) (x : X _⦋0⦌) :
    e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
  ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x

set_option backward.isDefEq.respectTransparency false in
private theorem rightLift_apply_eq {C D : SSet.{u}}
    (rLiftVert : ((ihom (U.obj C)).obj (U.obj D)) _⦋0⦌) :
    let srcIsoR : U.obj (functorSimplicialSet C D) ≅ (ihom (U.obj C)).obj (U.obj D) :=
      @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} C D)
        (isIso_simplicialULiftExpComparison C D)
    let post : (ihom (U.obj C)).obj (RepresentablePresheaves D : SSet.{u + 1}) ⟶
        (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} :=
      (ihom (U.obj C)).map (RepresentablePresheaves D).ι ≫ (rightTargetIso C D).inv
    post.app (op ⦋0⦌)
        (((ihom (U.obj C)).map (toEssentialImage (printedYonedaEmbedding D))).app (op ⦋0⦌)
          rLiftVert) =
      (rightMappingPairing C D).app (op ⦋0⦌) (srcIsoR.inv.app (op ⦋0⦌) rLiftVert) := by
  let srcIsoR : U.obj (functorSimplicialSet C D) ≅ (ihom (U.obj C)).obj (U.obj D) :=
    @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} C D)
      (isIso_simplicialULiftExpComparison C D)
  let post : (ihom (U.obj C)).obj (RepresentablePresheaves D : SSet.{u + 1}) ⟶
      (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} :=
    (ihom (U.obj C)).map (RepresentablePresheaves D).ι ≫ (rightTargetIso C D).inv
  have hcomp : (ihom (U.obj C)).map (toEssentialImage (printedYonedaEmbedding D)) ≫ post =
      (ihom (U.obj C)).map (printedYonedaEmbedding D) ≫ (rightTargetIso C D).inv := by
    dsimp only [post]
    rw [← Category.assoc, ← Functor.map_comp, toEssentialImage_ι]
  have hcomp2 : srcIsoR.inv ≫ rightMappingPairing C D =
      (ihom (U.obj C)).map (printedYonedaEmbedding D) ≫ (rightTargetIso C D).inv := by
    have h1 := congrArg (· ≫ (rightTargetIso C D).inv)
      (rightMappingPairing_comp_rightTargetIso C D)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at h1
    change srcIsoR.inv ≫ rightMappingPairing C D = _
    rw [h1]
    exact Iso.inv_hom_id_assoc srcIsoR _
  exact (comp_app_zero (hcomp.trans hcomp2.symm) rLiftVert).trans
    (comp_app_zero rfl rLiftVert).symm

set_option backward.isDefEq.respectTransparency false in
private theorem leftLift_apply_eq {C D : SSet.{u}}
    (lLiftVert : ((ihom (U.obj D.op)).obj (U.obj C.op)) _⦋0⦌) :
    let srcIsoL : U.obj (functorSimplicialSet D C).op ≅
        (ihom (U.obj D.op)).obj (U.obj C.op) :=
      U.mapIso (opIhomIso D C) ≪≫
        @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} D.op C.op)
          (isIso_simplicialULiftExpComparison D.op C.op)
    let CorepC := essentialImageSubcategory (printedCovariantYonedaEmbedding C)
    let post : (ihom (U.obj D.op)).obj (CorepC : SSet.{u + 1}) ⟶
        (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} :=
      (ihom (U.obj D.op)).map CorepC.ι ≫ (leftTargetIso C D).inv
    post.app (op ⦋0⦌)
        (((ihom (U.obj D.op)).map (toEssentialImage (printedCovariantYonedaEmbedding C))).app
          (op ⦋0⦌) lLiftVert) =
      (leftMappingPairing C D).app (op ⦋0⦌) (srcIsoL.inv.app (op ⦋0⦌) lLiftVert) := by
  let srcIsoL : U.obj (functorSimplicialSet D C).op ≅
      (ihom (U.obj D.op)).obj (U.obj C.op) :=
    U.mapIso (opIhomIso D C) ≪≫
      @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} D.op C.op)
        (isIso_simplicialULiftExpComparison D.op C.op)
  let CorepC := essentialImageSubcategory (printedCovariantYonedaEmbedding C)
  let post : (ihom (U.obj D.op)).obj (CorepC : SSet.{u + 1}) ⟶
      (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} :=
    (ihom (U.obj D.op)).map CorepC.ι ≫ (leftTargetIso C D).inv
  have hcomp : (ihom (U.obj D.op)).map (toEssentialImage (printedCovariantYonedaEmbedding C)) ≫
      post =
      (ihom (U.obj D.op)).map (printedCovariantYonedaEmbedding C) ≫ (leftTargetIso C D).inv := by
    dsimp only [post]
    rw [← Category.assoc, ← Functor.map_comp, toEssentialImage_ι]
  have hcomp2 : srcIsoL.inv ≫ leftMappingPairing C D =
      (ihom (U.obj D.op)).map (printedCovariantYonedaEmbedding C) ≫
        (leftTargetIso C D).inv := by
    have h1 := congrArg (· ≫ (leftTargetIso C D).inv)
      (leftMappingPairing_comp_leftTargetIso C D)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
      Category.assoc (U.map _ ≫ _)] at h1
    change srcIsoL.inv ≫ leftMappingPairing C D = _
    rw [h1]
    exact Iso.inv_hom_id_assoc srcIsoL _
  exact (comp_app_zero (hcomp.trans hcomp2.symm) lLiftVert).trans
    (comp_app_zero rfl lLiftVert).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every birepresentable diagram `G` is represented by some `r : C ⟶ D`. -/
private theorem exists_right_of_isBirepresentable {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (G : U.obj (C ⊗ D.op) ⟶ spaces.{u}) (hG : IsBirepresentable G) :
    ∃ r : C ⟶ D, AreHomotopic (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) G := by
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (functorSimplicialSet (U.obj D.op) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (RepresentablePresheaves D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let Gv : ((ihom (U.obj (C ⊗ D.op))).obj spaces.{u}) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv _ _).symm G
  have hGv : uncurry (SSet.yonedaEquiv.symm Gv) =
      fst (U.obj (C ⊗ D.op)) (Δ[0] : SSet.{u + 1}) ≫ G := by
    have h1 : SSet.yonedaEquiv.symm Gv =
        curry (fst (U.obj (C ⊗ D.op)) (Δ[0] : SSet.{u + 1}) ≫ G) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv (f := G)
    rw [h1, uncurry_curry]
  let gR : U.obj C ⟶ (ihom (U.obj D.op)).obj spaces.{u} :=
    functorSimplicialSetVertexEquiv _ _ ((rightTargetIso C D).hom.app (op ⦋0⦌) Gv)
  have hgR_eq : gR = curry ((β_ (U.obj D.op) (U.obj C)).hom ≫
      Functor.LaxMonoidal.μ U C D.op ≫ G) := by
    have hcomp : SSet.yonedaEquiv.symm ((rightTargetIso C D).hom.app (op ⦋0⦌) Gv) =
        SSet.yonedaEquiv.symm Gv ≫ (rightTargetIso C D).hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hgR' : gR = lift (𝟙 (U.obj C)) (stdSimplex.isTerminalObj₀.from (U.obj C)) ≫
        uncurry (SSet.yonedaEquiv.symm ((rightTargetIso C D).hom.app (op ⦋0⦌) Gv)) :=
      functorSimplicialSetVertexEquiv_apply _
    rw [hgR', hcomp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_uncurry_rightTargetIso, hGv]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨y⟩, ⟨x⟩⟩; rfl
  have hgR_range : Subcomplex.range gR ≤ RepresentablePresheaves D := by
    refine range_le_fullSubcategory_of_vertices _ gR fun c ↦ ?_
    obtain ⟨d, hd⟩ := hG.representable c.down
    refine ⟨SSet.HomotopyCategory.mk (ULift.up d), ?_⟩
    have hv : functorSimplicialSetVertexEquiv _ _ (gR.app (op ⦋0⦌) c) =
        U.map (lift (SSet.const c.down) (𝟙 D.op)) ≫ G := by
      have h1 : lift (𝟙 (U.obj D.op)) (SSet.const c) ≫ uncurry gR =
          functorSimplicialSetVertexEquiv _ _ (gR.app (op ⦋0⦌) c) := by
        rw [← lift_const_ihom_ev_univ (K := U.obj D.op) (X := spaces.{u}) (gR.app (op ⦋0⦌) c),
          uncurry_eq, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
      rw [← h1, hgR_eq, uncurry_curry]
      have h2 : (lift (𝟙 (U.obj D.op)) (SSet.const c) ≫ (β_ (U.obj D.op) (U.obj C)).hom) ≫
          Functor.LaxMonoidal.μ U C D.op = U.map (lift (SSet.const c.down) (𝟙 D.op)) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨y⟩
        exact liftedProduct_apply (ULift.up ((SSet.const c.down).app n y)) (ULift.up y)
      rw [← Category.assoc, ← Category.assoc, h2]
    have hy : (functorSimplicialSetVertexEquiv _ _).symm (printedYonedaPresheaf d) =
        (printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up d) := by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact (printedYonedaPresheaf_asVertex d).symm
    have hEq : gR.app (op ⦋0⦌) c =
        (functorSimplicialSetVertexEquiv _ _).symm
          (U.map (lift (SSet.const c.down) (𝟙 D.op)) ≫ G) :=
      (Equiv.eq_symm_apply _).2 hv
    obtain ⟨ed⟩ := (areHomotopic_iff_mk_iso _ _).1 hd.symm
    exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hy.symm) ≪≫ ed ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hEq.symm)⟩
  let gR_sub : U.obj C ⟶ (RepresentablePresheaves D : SSet.{u + 1}) :=
    Subcomplex.lift gR hgR_range
  have hEquivR : SSet.categoricalEquivalences
      ((ihom (U.obj C)).map (toEssentialImage (printedYonedaEmbedding D))) :=
    SSet.categoricalEquivalences.ihom_map
      (toEssentialImage_isCategoricalEquivalence (printedYonedaEmbedding_isFullyFaithful D)) _
  let hEssR := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEquivR
    |>.isEquivalence_mapHomotopyCategory).essSurj
  obtain ⟨rLiftObj, ⟨eR⟩⟩ := hEssR.mem_essImage
    (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm gR_sub))
  induction rLiftObj using SSet.HomotopyCategory.rec with
  | mk rLiftVert =>
    let srcIsoR : U.obj (functorSimplicialSet C D) ≅ (ihom (U.obj C)).obj (U.obj D) :=
      @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} C D)
        (isIso_simplicialULiftExpComparison C D)
    let rVert : (functorSimplicialSet C D) _⦋0⦌ := (srcIsoR.inv.app (op ⦋0⦌) rLiftVert).down
    let r : C ⟶ D := functorSimplicialSetVertexEquiv C D rVert
    refine ⟨r, ?_⟩
    let post : (ihom (U.obj C)).obj (RepresentablePresheaves D : SSet.{u + 1}) ⟶
        (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} :=
      (ihom (U.obj C)).map (RepresentablePresheaves D).ι ≫ (rightTargetIso C D).inv
    have hTarget : post.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm gR_sub) = Gv := by
      have h1 : ((ihom (U.obj C)).map (RepresentablePresheaves D).ι).app (op ⦋0⦌)
          ((functorSimplicialSetVertexEquiv _ _).symm gR_sub) =
          (rightTargetIso C D).hom.app (op ⦋0⦌) Gv := by
        apply (functorSimplicialSetVertexEquiv _ _).injective
        exact (vertexEquiv_ihom_map (RepresentablePresheaves D).ι gR_sub).trans
          (Subcomplex.lift_ι gR hgR_range)
      exact (congrArg ((rightTargetIso C D).inv.app (op ⦋0⦌)) h1).trans
        (iso_inv_hom_apply_zero (rightTargetIso C D) Gv)
    have hSrc := rightLift_apply_eq (C := C) (D := D) rLiftVert
    have hRimg : (rightMappingPairing C D).app (op ⦋0⦌) (srcIsoR.inv.app (op ⦋0⦌) rLiftVert) =
        (functorSimplicialSetVertexEquiv _ _).symm
          (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) := by
      change (rightMappingPairing C D).app (op ⦋0⦌) (ULift.up rVert) = _
      apply (functorSimplicialSetVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply]
      refine (mappingSpaceFamily_vertex _ _ _).trans (congrArg₂ mappingSpaceDiagram ?_ ?_)
      · rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · have hL : lift (𝟙 (C ⊗ D.op)) (SSet.const rVert) ≫ fst C D.op ▷ functorSimplicialSet C D =
            fst C D.op ≫ lift (𝟙 C) (SSet.const rVert) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hL, Category.assoc, lift_const_ihom_ev_univ]
    have eMapped := (SSet.mapHomotopyCategory post).mapIso eR
    exact (areHomotopic_iff_mk_iso _ _).2
      ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (hSrc.trans hRimg).symm) ≪≫ eMapped ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk hTarget)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every birepresentable diagram `G` is corepresented by some `l : D ⟶ C`. -/
private theorem exists_left_of_isBirepresentable {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (G : U.obj (C ⊗ D.op) ⟶ spaces.{u}) (hG : IsBirepresentable G) :
    ∃ l : D ⟶ C, AreHomotopic (mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op)) G := by
  let : (U.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : (functorSimplicialSet (U.obj C) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let CorepC := essentialImageSubcategory (printedCovariantYonedaEmbedding C)
  let : (CorepC : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let Gv : ((ihom (U.obj (C ⊗ D.op))).obj spaces.{u}) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv _ _).symm G
  have hGv : uncurry (SSet.yonedaEquiv.symm Gv) =
      fst (U.obj (C ⊗ D.op)) (Δ[0] : SSet.{u + 1}) ≫ G := by
    have h1 : SSet.yonedaEquiv.symm Gv =
        curry (fst (U.obj (C ⊗ D.op)) (Δ[0] : SSet.{u + 1}) ≫ G) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv (f := G)
    rw [h1, uncurry_curry]
  let gL : U.obj D.op ⟶ (ihom (U.obj C)).obj spaces.{u} :=
    functorSimplicialSetVertexEquiv _ _ ((leftTargetIso C D).hom.app (op ⦋0⦌) Gv)
  have hgL_eq : gL = curry (Functor.LaxMonoidal.μ U C D.op ≫ G) := by
    have hcomp : SSet.yonedaEquiv.symm ((leftTargetIso C D).hom.app (op ⦋0⦌) Gv) =
        SSet.yonedaEquiv.symm Gv ≫ (leftTargetIso C D).hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hgL' : gL = lift (𝟙 (U.obj D.op)) (stdSimplex.isTerminalObj₀.from (U.obj D.op)) ≫
        uncurry (SSet.yonedaEquiv.symm ((leftTargetIso C D).hom.app (op ⦋0⦌) Gv)) :=
      functorSimplicialSetVertexEquiv_apply _
    rw [hgL', hcomp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_uncurry_leftTargetIso, hGv]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨x⟩, ⟨y⟩⟩; rfl
  have hgL_range : Subcomplex.range gL ≤ CorepC := by
    refine range_le_fullSubcategory_of_vertices _ gL fun d ↦ ?_
    obtain ⟨c, hc⟩ := hG.corepresentable d.down
    refine ⟨SSet.HomotopyCategory.mk (ULift.up (SSet.opObjEquiv.symm c)), ?_⟩
    have hv : functorSimplicialSetVertexEquiv _ _ (gL.app (op ⦋0⦌) d) =
        U.map (lift (𝟙 C) (SSet.const d.down)) ≫ G := by
      have h1 : lift (𝟙 (U.obj C)) (SSet.const d) ≫ uncurry gL =
          functorSimplicialSetVertexEquiv _ _ (gL.app (op ⦋0⦌) d) := by
        rw [← lift_const_ihom_ev_univ (K := U.obj C) (X := spaces.{u}) (gL.app (op ⦋0⦌) d),
          uncurry_eq, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
      rw [← h1, hgL_eq, uncurry_curry]
      have h2 : lift (𝟙 (U.obj C)) (SSet.const d) ≫ Functor.LaxMonoidal.μ U C D.op =
          U.map (lift (𝟙 C) (SSet.const d.down)) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
        exact liftedProduct_apply (ULift.up x) (ULift.up ((SSet.const d.down).app n x))
      rw [← Category.assoc, h2]
    have hy : (functorSimplicialSetVertexEquiv _ _).symm (corepresentedDiagram c) =
        (printedCovariantYonedaEmbedding C).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm c)) := by
      apply (functorSimplicialSetVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply, printedCovariantYonedaEmbedding_vertex,
        Equiv.apply_symm_apply]
    have hEq : gL.app (op ⦋0⦌) d =
        (functorSimplicialSetVertexEquiv _ _).symm
          (U.map (lift (𝟙 C) (SSet.const d.down)) ≫ G) :=
      (Equiv.eq_symm_apply _).2 hv
    obtain ⟨ec⟩ := (areHomotopic_iff_mk_iso _ _).1 hc.symm
    exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hy.symm) ≪≫ ec ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hEq.symm)⟩
  let gL_sub : U.obj D.op ⟶ (CorepC : SSet.{u + 1}) := Subcomplex.lift gL hgL_range
  have hEquivL : SSet.categoricalEquivalences
      ((ihom (U.obj D.op)).map (toEssentialImage (printedCovariantYonedaEmbedding C))) :=
    SSet.categoricalEquivalences.ihom_map
      (toEssentialImage_isCategoricalEquivalence
        (printedCovariantYonedaEmbedding_isFullyFaithful C)) _
  let hEssL := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEquivL
    |>.isEquivalence_mapHomotopyCategory).essSurj
  obtain ⟨lLiftObj, ⟨eL⟩⟩ := hEssL.mem_essImage
    (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm gL_sub))
  induction lLiftObj using SSet.HomotopyCategory.rec with
  | mk lLiftVert =>
    let srcIsoL : U.obj (functorSimplicialSet D C).op ≅
        (ihom (U.obj D.op)).obj (U.obj C.op) :=
      U.mapIso (opIhomIso D C) ≪≫
        @asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} D.op C.op)
          (isIso_simplicialULiftExpComparison D.op C.op)
    let lOpVert : (functorSimplicialSet D C).op _⦋0⦌ :=
      (srcIsoL.inv.app (op ⦋0⦌) lLiftVert).down
    let l : D ⟶ C := functorSimplicialSetVertexEquiv D C (SSet.opObjEquiv lOpVert)
    refine ⟨l, ?_⟩
    let post : (ihom (U.obj D.op)).obj (CorepC : SSet.{u + 1}) ⟶
        (ihom (U.obj (C ⊗ D.op))).obj spaces.{u} :=
      (ihom (U.obj D.op)).map CorepC.ι ≫ (leftTargetIso C D).inv
    have hTarget : post.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm gL_sub) = Gv := by
      have h1 : ((ihom (U.obj D.op)).map CorepC.ι).app (op ⦋0⦌)
          ((functorSimplicialSetVertexEquiv _ _).symm gL_sub) =
          (leftTargetIso C D).hom.app (op ⦋0⦌) Gv := by
        apply (functorSimplicialSetVertexEquiv _ _).injective
        exact (vertexEquiv_ihom_map CorepC.ι gL_sub).trans (Subcomplex.lift_ι gL hgL_range)
      exact (congrArg ((leftTargetIso C D).inv.app (op ⦋0⦌)) h1).trans
        (iso_inv_hom_apply_zero (leftTargetIso C D) Gv)
    have hSrc := leftLift_apply_eq (C := C) (D := D) lLiftVert
    have hLimg : (leftMappingPairing C D).app (op ⦋0⦌) (srcIsoL.inv.app (op ⦋0⦌) lLiftVert) =
        (functorSimplicialSetVertexEquiv _ _).symm
          (mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op)) := by
      change (leftMappingPairing C D).app (op ⦋0⦌) (ULift.up lOpVert) = _
      apply (functorSimplicialSetVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply]
      refine (mappingSpaceFamily_vertex _ _ _).trans (congrArg₂ mappingSpaceDiagram ?_ ?_)
      · dsimp only [l]
        rw [← lift_const_ihom_ev_univ (SSet.opObjEquiv lOpVert), Functor.map_comp,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ opFunctor.map ((ihom.ev D).app C)) rfl
      · rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    have eMapped := (SSet.mapHomotopyCategory post).mapIso eL
    exact (areHomotopic_iff_mk_iso _ _).2
      ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (hSrc.trans hLimg).symm) ≪≫ eMapped ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk hTarget)⟩

/-- For any birepresentable diagram `G : L(C × Dᵒᵖ) ⟶ spaces`, there exist adjoint functors
`l : D ⟶ C` and `r : C ⟶ D` (`IsQuasicategoryLeftAdjoint l r`) such that `G` is homotopic to both
`Map_C(l -, -)` and `Map_D(-, r -)`. -/
private theorem exists_adjoint_for_birepresentable {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (G : U.obj (C ⊗ D.op) ⟶ spaces.{u}) (hG : IsBirepresentable G) :
    ∃ (l : D ⟶ C) (r : C ⟶ D), IsQuasicategoryLeftAdjoint l r ∧
      AreHomotopic (mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op)) G ∧
      AreHomotopic (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) G := by
  obtain ⟨r, hIsoR⟩ := exists_right_of_isBirepresentable G hG
  obtain ⟨l, hIsoL⟩ := exists_left_of_isBirepresentable G hG
  exact ⟨l, r,
    (isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram l r).2
      (hIsoL.trans hIsoR.symm),
    hIsoL, hIsoR⟩

public section

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.2.6.2 / Remark 5.2.6.4**: the actual right-adjoint pairing
`rightAdjointPairing C D : L(Funᴿ(C, D)) ⟶ BirepresentableDiagrams C D` is a categorical
equivalence of ∞-categories. -/
theorem rightAdjointPairing_isCategoricalEquivalence (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (rightAdjointPairing C D) := by
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (AdjointFunctorCategories.FunRight C D : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (U.obj (AdjointFunctorCategories.FunRight C D : SSet.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (BirepresentableDiagrams C D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  apply (SimplicialMap.isGeometricEquivalence_iff (rightAdjointPairing C D)).2
  refine ⟨rightAdjointPairing_isFullyFaithful C D, ⟨fun Gobj ↦ ?_⟩⟩
  induction Gobj using SSet.HomotopyCategory.rec with
  | mk Gsub =>
    have hG : IsBirepresentable (functorSimplicialSetVertexEquiv _ _ Gsub.val) :=
      (mem_birepresentableDiagrams_iff Gsub.val).1 Gsub.property
    obtain ⟨l, r, hAdj, _, hIsoR⟩ :=
      exists_adjoint_for_birepresentable (functorSimplicialSetVertexEquiv _ _ Gsub.val) hG
    let rVert : (AdjointFunctorCategories.FunRight C D : SSet.{u}) _⦋0⦌ :=
      ⟨(functorSimplicialSetVertexEquiv C D).symm r, (mem_funRight_iff _).2
        ⟨l, ((functorSimplicialSetVertexEquiv C D).apply_symm_apply r).symm ▸ hAdj⟩⟩
    obtain ⟨hFFι⟩ := (isFullyFaithful_fullSubcategory_ι (C := functorSimplicialSet
      (U.obj (C ⊗ D.op)) spaces.{u}) _).ordinary
    have hVal : functorSimplicialSetVertexEquiv _ _
        ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up rVert)).val =
        mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r) :=
      (rightAdjointPairing_vertex rVert).trans
        (congrArg (fun m ↦ mappingSpaceDiagram _ (_ ≫ m))
          ((functorSimplicialSetVertexEquiv C D).apply_symm_apply r))
    have h1 : ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up rVert)).val =
        (functorSimplicialSetVertexEquiv _ _).symm
          (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) :=
      (Equiv.eq_symm_apply _).2 hVal
    have h2 : (functorSimplicialSetVertexEquiv _ _).symm
        (functorSimplicialSetVertexEquiv _ _ Gsub.val) = Gsub.val :=
      Equiv.symm_apply_apply _ _
    obtain ⟨eIsoR⟩ := (areHomotopic_iff_mk_iso _ _).1 hIsoR
    let eAmb : SSet.HomotopyCategory.mk
          (((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up rVert)).val) ≅
        SSet.HomotopyCategory.mk Gsub.val :=
      eqToIso (congrArg SSet.HomotopyCategory.mk h1) ≪≫ eIsoR ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk h2)
    exact ⟨SSet.HomotopyCategory.mk (ULift.up rVert), ⟨hFFι.preimageIso eAmb⟩⟩

/-- `SSet.categoricalEquivalences` version of `rightAdjointPairing_isCategoricalEquivalence`. -/
theorem categoricalEquivalences_rightAdjointPairing (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SSet.categoricalEquivalences (rightAdjointPairing C D) :=
  (rightAdjointPairing_isCategoricalEquivalence C D).categoricalEquivalences

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.2.6.2 / Remark 5.2.6.4**: the actual left-adjoint pairing
`leftAdjointPairing C D : L(Funᴸ(D, C)ᵒᵖ) ⟶ BirepresentableDiagrams C D` is a categorical
equivalence of ∞-categories. -/
theorem leftAdjointPairing_isCategoricalEquivalence (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (leftAdjointPairing C D) := by
  let : (functorSimplicialSet D C).Quasicategory := functorSimplicialSet_quasicategory D C
  let : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op.Quasicategory := quasicategory_op
  let : (U.obj (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (BirepresentableDiagrams C D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  apply (SimplicialMap.isGeometricEquivalence_iff (leftAdjointPairing C D)).2
  refine ⟨leftAdjointPairing_isFullyFaithful C D, ⟨fun Gobj ↦ ?_⟩⟩
  induction Gobj using SSet.HomotopyCategory.rec with
  | mk Gsub =>
    have hG : IsBirepresentable (functorSimplicialSetVertexEquiv _ _ Gsub.val) :=
      (mem_birepresentableDiagrams_iff Gsub.val).1 Gsub.property
    obtain ⟨l, r, hAdj, hIsoL, _⟩ :=
      exists_adjoint_for_birepresentable (functorSimplicialSetVertexEquiv _ _ Gsub.val) hG
    let lVert : (AdjointFunctorCategories.FunLeft D C : SSet.{u}) _⦋0⦌ :=
      ⟨(functorSimplicialSetVertexEquiv D C).symm l, (mem_funLeft_iff _).2
        ⟨r, ((functorSimplicialSetVertexEquiv D C).apply_symm_apply l).symm ▸ hAdj⟩⟩
    let lOpVert : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op _⦋0⦌ :=
      SSet.opObjEquiv.symm lVert
    obtain ⟨hFFι⟩ := (isFullyFaithful_fullSubcategory_ι (C := functorSimplicialSet
      (U.obj (C ⊗ D.op)) spaces.{u}) _).ordinary
    have hVal : functorSimplicialSetVertexEquiv _ _
        ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up lOpVert)).val =
        mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op) := by
      refine (leftAdjointPairing_vertex lOpVert).trans ?_
      simp only [lOpVert, Equiv.apply_symm_apply]
      exact congrArg (fun m ↦ mappingSpaceDiagram (_ ≫ opFunctor.map m) _)
        ((functorSimplicialSetVertexEquiv D C).apply_symm_apply l)
    have h1 : ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up lOpVert)).val =
        (functorSimplicialSetVertexEquiv _ _).symm
          (mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op)) :=
      (Equiv.eq_symm_apply _).2 hVal
    have h2 : (functorSimplicialSetVertexEquiv _ _).symm
        (functorSimplicialSetVertexEquiv _ _ Gsub.val) = Gsub.val :=
      Equiv.symm_apply_apply _ _
    obtain ⟨eIsoL⟩ := (areHomotopic_iff_mk_iso _ _).1 hIsoL
    let eAmb : SSet.HomotopyCategory.mk
          (((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up lOpVert)).val) ≅
        SSet.HomotopyCategory.mk Gsub.val :=
      eqToIso (congrArg SSet.HomotopyCategory.mk h1) ≪≫ eIsoL ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk h2)
    exact ⟨SSet.HomotopyCategory.mk (ULift.up lOpVert), ⟨hFFι.preimageIso eAmb⟩⟩

/-- `SSet.categoricalEquivalences` version of `leftAdjointPairing_isCategoricalEquivalence`. -/
theorem categoricalEquivalences_leftAdjointPairing (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SSet.categoricalEquivalences (leftAdjointPairing C D) :=
  (leftAdjointPairing_isCategoricalEquivalence C D).categoricalEquivalences

end

end PairingEquivalences

/-! ### Section 5: Homotopy-category comparison with `Paired D C` and Remark 5.2.6.4 -/
/-! ### Section 5: Homotopy-category comparison with `Paired D C` and Remark 5.2.6.4 -/

section PairedComparison

/-! #### 5.1 Cylinders, 2-simplices, and squares in `hFun(U K, spaces)` -/

private def liftedCylinderEdge {K : SSet.{u}} {X : SSet.{u + 1}}
    {a b : U.obj K ⟶ X} (h : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X)
    (h₀ : U.map (coherentCylinderEndpoint K 0) ≫ h = a)
    (h₁ : U.map (coherentCylinderEndpoint K 1) ≫ h = b) :
    Edge ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)
      ((functorSimplicialSetVertexEquiv (U.obj K) X).symm b) :=
  (functorSimplicialSetEdgeEquiv a b).symm (liftedHomotopy h h₀ h₁)

private def liftedCylinderHom {K : SSet.{u}} {X : SSet.{u + 1}}
    {a b : U.obj K ⟶ X} (h : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X)
    (h₀ : U.map (coherentCylinderEndpoint K 0) ≫ h = a)
    (h₁ : U.map (coherentCylinderEndpoint K 1) ≫ h = b) :
    SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a) ⟶
      SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv (U.obj K) X).symm b) :=
  SSet.HomotopyCategory.homMk (liftedCylinderEdge h h₀ h₁)

private theorem liftedCylinderHom_eq_of_eq {K : SSet.{u}} {X : SSet.{u + 1}}
    {a b : U.obj K ⟶ X} {h h' : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X}
    (hh : h = h')
    (h₀ : U.map (coherentCylinderEndpoint K 0) ≫ h = a)
    (h₁ : U.map (coherentCylinderEndpoint K 1) ≫ h = b)
    (h₀' : U.map (coherentCylinderEndpoint K 0) ≫ h' = a)
    (h₁' : U.map (coherentCylinderEndpoint K 1) ≫ h' = b) :
    liftedCylinderHom h h₀ h₁ = liftedCylinderHom h' h₀' h₁' := by
  subst hh
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCylinderHom_const {K : SSet.{u}} {X : SSet.{u + 1}}
    (a : U.obj K ⟶ X) :
    liftedCylinderHom (U.map (fst K (Δ[1] : SSet.{u})) ≫ a)
      (by
        rw [← U.map_comp_assoc, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst,
          U.map_id, Category.id_comp])
      (by
        rw [← U.map_comp_assoc, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst,
          U.map_id, Category.id_comp]) = 𝟙 _ := by
  rw [liftedCylinderHom, ← SSet.HomotopyCategory.homMk_id]
  refine congrArg SSet.HomotopyCategory.homMk (Edge.ext ?_)
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫
      U.map (fst K (Δ[1] : SSet.{u})) ≫ a))) = _
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_curry]
  have hfst : (liftedCylinderIso K).inv ≫ U.map (fst K (Δ[1] : SSet.{u})) =
      fst (U.obj K) (Δ[1] : SSet.{u + 1}) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨k⟩, _⟩; rfl
  rw [← Category.assoc, hfst]
  have hσ : SSet.yonedaEquiv.symm
      ((Edge.id ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)).edge) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
        SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
  rw [hσ]
  have hun : uncurry (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
        SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)) =
      (U.obj K ◁ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ≫
        uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)) :=
    uncurry_natural_left (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}))
      (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a))
  have ha : uncurry (SSet.yonedaEquiv.symm
      ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)) =
      fst (U.obj K) (Δ[0] : SSet.{u + 1}) ≫ a := by
    have h0 := functorSimplicialSetVertexEquiv_apply
      ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)
    rw [Equiv.apply_symm_apply] at h0
    have h2 : fst (U.obj K) (Δ[0] : SSet.{u + 1}) ≫
        lift (𝟙 (U.obj K)) (stdSimplex.isTerminalObj₀.from (U.obj K)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h0' : lift (𝟙 (U.obj K)) (stdSimplex.isTerminalObj₀.from (U.obj K)) ≫
        uncurry (SSet.yonedaEquiv.symm
          ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)) = a :=
      h0.symm
    calc
      uncurry (SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a))
          = (fst (U.obj K) (Δ[0] : SSet.{u + 1}) ≫
              lift (𝟙 (U.obj K)) (stdSimplex.isTerminalObj₀.from (U.obj K))) ≫
              uncurry (SSet.yonedaEquiv.symm
                ((functorSimplicialSetVertexEquiv (U.obj K) X).symm a)) := by
            rw [h2, Category.id_comp]
      _ = fst (U.obj K) (Δ[0] : SSet.{u + 1}) ≫ a :=
            (Category.assoc _ _ _).trans
              (congrArg (fst (U.obj K) (Δ[0] : SSet.{u + 1}) ≫ ·) h0')
  exact Eq.trans (by rw [← CartesianMonoidalCategory.whiskerLeft_fst_assoc, ← ha]) hun.symm

private theorem liftedCylinderHom_cast {K : SSet.{u}} {X : SSet.{u + 1}}
    {a b a' b' : U.obj K ⟶ X} {h h' : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X}
    (hh : h = h') (ha : a = a') (hb : b = b')
    (h0 : U.map (coherentCylinderEndpoint K 0) ≫ h = a)
    (h1 : U.map (coherentCylinderEndpoint K 1) ≫ h = b)
    (h0' : U.map (coherentCylinderEndpoint K 0) ≫ h' = a')
    (h1' : U.map (coherentCylinderEndpoint K 1) ≫ h' = b') :
    liftedCylinderHom h h0 h1 =
      eqToHom (congrArg (fun u ↦ SSet.HomotopyCategory.mk
          ((functorSimplicialSetVertexEquiv (U.obj K) X).symm u)) ha) ≫
      liftedCylinderHom h' h0' h1' ≫
      eqToHom (congrArg (fun u ↦ SSet.HomotopyCategory.mk
          ((functorSimplicialSetVertexEquiv (U.obj K) X).symm u)) hb.symm) := by
  subst hh ha hb; simp

private def liftedSimplexIso (K : SSet.{u}) (n : ℕ) :
    U.obj (K ⊗ (Δ[n] : SSet.{u})) ≅ U.obj K ⊗ (Δ[n] : SSet.{u + 1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun z ↦ ⟨ULift.up z.down.1, ULift.up z.down.2.down⟩
      invFun := fun z ↦ ULift.up ⟨z.1.down, ULift.up z.2.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem liftedSimplexIso_inv_natural (K : SSet.{u}) {m n : ℕ}
    (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (U.obj K ◁ stdSimplex.map φ) ≫ (liftedSimplexIso K n).inv =
      (liftedSimplexIso K m).inv ≫ U.map (K ◁ stdSimplex.map φ) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨k⟩, ⟨s⟩⟩; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCylinderHom_comp_of_simplex {K : SSet.{u}} {X : SSet.{u + 1}}
    {a b c : U.obj K ⟶ X}
    (T : U.obj (K ⊗ (Δ[2] : SSet.{u})) ⟶ X)
    {h₀₁ h₁₂ h₀₂ : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X}
    (h₂ : U.map (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = h₀₁)
    (h₀ : U.map (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = h₁₂)
    (h₁ : U.map (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = h₀₂)
    (h₀₁_0 : U.map (coherentCylinderEndpoint K 0) ≫ h₀₁ = a)
    (h₀₁_1 : U.map (coherentCylinderEndpoint K 1) ≫ h₀₁ = b)
    (h₁₂_0 : U.map (coherentCylinderEndpoint K 0) ≫ h₁₂ = b)
    (h₁₂_1 : U.map (coherentCylinderEndpoint K 1) ≫ h₁₂ = c)
    (h₀₂_0 : U.map (coherentCylinderEndpoint K 0) ≫ h₀₂ = a)
    (h₀₂_1 : U.map (coherentCylinderEndpoint K 1) ≫ h₀₂ = c) :
    liftedCylinderHom h₀₁ h₀₁_0 h₀₁_1 ≫ liftedCylinderHom h₁₂ h₁₂_0 h₁₂_1 =
      liftedCylinderHom h₀₂ h₀₂_0 h₀₂_1 := by
  unfold liftedCylinderHom
  apply SSet.HomotopyCategory.homMk_comp_homMk
  let σ : (functorSimplicialSet (U.obj K) X) _⦋2⦌ :=
    SSet.yonedaEquiv (curry ((liftedSimplexIso K 2).inv ≫ T))
  have hmap : ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌),
      SSet.yonedaEquiv.symm ((functorSimplicialSet (U.obj K) X).map φ.op σ) =
        stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ := fun φ ↦
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      calc
        (functorSimplicialSet (U.obj K) X).map φ.op σ
            = (functorSimplicialSet (U.obj K) X).map φ.op
                (SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ)) := by rw [Equiv.apply_symm_apply]
        _ = SSet.yonedaEquiv (stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ) :=
              (SSet.yonedaEquiv_naturality φ (SSet.yonedaEquiv.symm σ)).symm)
  have hσ : SSet.yonedaEquiv.symm σ = curry ((liftedSimplexIso K 2).inv ≫ T) :=
    Equiv.symm_apply_apply _ _
  refine ⟨σ, ?_, ?_, ?_⟩
  · change (functorSimplicialSet (U.obj K) X).map (SimplexCategory.δ (2 : Fin 3)).op σ =
      SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫ h₀₁))
    apply SSet.yonedaEquiv.symm.injective
    have hr : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫ h₀₁))) =
        curry ((liftedCylinderIso K).inv ≫ h₀₁) := Equiv.symm_apply_apply _ _
    refine (hmap _).trans (Eq.trans (congrArg (stdSimplex.map _ ≫ ·) hσ) (Eq.trans ?_ hr.symm))
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
      liftedSimplexIso_inv_natural K (SimplexCategory.δ (2 : Fin 3)), Category.assoc]
    exact congrArg ((liftedCylinderIso K).inv ≫ ·) h₂
  · change (functorSimplicialSet (U.obj K) X).map (SimplexCategory.δ (0 : Fin 3)).op σ =
      SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫ h₁₂))
    apply SSet.yonedaEquiv.symm.injective
    have hr : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫ h₁₂))) =
        curry ((liftedCylinderIso K).inv ≫ h₁₂) := Equiv.symm_apply_apply _ _
    refine (hmap _).trans (Eq.trans (congrArg (stdSimplex.map _ ≫ ·) hσ) (Eq.trans ?_ hr.symm))
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
      liftedSimplexIso_inv_natural K (SimplexCategory.δ (0 : Fin 3)), Category.assoc]
    exact congrArg ((liftedCylinderIso K).inv ≫ ·) h₀
  · change (functorSimplicialSet (U.obj K) X).map (SimplexCategory.δ (1 : Fin 3)).op σ =
      SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫ h₀₂))
    apply SSet.yonedaEquiv.symm.injective
    have hr : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫ h₀₂))) =
        curry ((liftedCylinderIso K).inv ≫ h₀₂) := Equiv.symm_apply_apply _ _
    refine (hmap _).trans (Eq.trans (congrArg (stdSimplex.map _ ≫ ·) hσ) (Eq.trans ?_ hr.symm))
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
      liftedSimplexIso_inv_natural K (SimplexCategory.δ (1 : Fin 3)), Category.assoc]
    exact congrArg ((liftedCylinderIso K).inv ≫ ·) h₁

private def sqLower : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩))
    (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 0, 1], by decide⟩))

private def sqUpper : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 0, 1], by decide⟩))
    (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩))

private def sqDiag : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 _) (𝟙 _)

private def sqLeft : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

private def sqRight : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

private def sqBottom : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

private def sqTop : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

private theorem sq_hom_ext {m : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ i : Fin (m + 1),
      (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom i =
        (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom i) : f = g := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; exact congrArg Fin.val (h i)

private theorem sqLower_δ2 : stdSimplex.δ (2 : Fin 3) ≫ sqLower.{u} = sqBottom := by
  apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [sqLower, sqBottom, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd];
     apply sq_hom_ext; intro i; fin_cases i <;> rfl)

private theorem sqLower_δ0 : stdSimplex.δ (0 : Fin 3) ≫ sqLower.{u} = sqRight := by
  apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [sqLower, sqRight, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd];
     apply sq_hom_ext; intro i; fin_cases i <;> rfl)

private theorem sqLower_δ1 : stdSimplex.δ (1 : Fin 3) ≫ sqLower.{u} = sqDiag := by
  apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [sqLower, sqDiag, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd];
     apply sq_hom_ext; intro i; fin_cases i <;> rfl)

private theorem sqUpper_δ2 : stdSimplex.δ (2 : Fin 3) ≫ sqUpper.{u} = sqLeft := by
  apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [sqUpper, sqLeft, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd];
     apply sq_hom_ext; intro i; fin_cases i <;> rfl)

private theorem sqUpper_δ0 : stdSimplex.δ (0 : Fin 3) ≫ sqUpper.{u} = sqTop := by
  apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [sqUpper, sqTop, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd];
     apply sq_hom_ext; intro i; fin_cases i <;> rfl)

private theorem sqUpper_δ1 : stdSimplex.δ (1 : Fin 3) ≫ sqUpper.{u} = sqDiag := by
  apply CartesianMonoidalCategory.hom_ext <;>
    (simp only [sqUpper, sqDiag, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd];
     apply sq_hom_ext; intro i; fin_cases i <;> rfl)

private theorem liftedCylinderHom_square {K : SSet.{u}} {X : SSet.{u + 1}}
    {a₀₀ a₁₀ a₀₁ a₁₁ : U.obj K ⟶ X}
    (S : U.obj ((K ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u})) ⟶ X)
    {hBot hTop hLeft hRight : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X}
    (hBot_eq : U.map (coherentCylinderEndpoint (K ⊗ (Δ[1] : SSet.{u})) 0) ≫ S = hBot)
    (hTop_eq : U.map (coherentCylinderEndpoint (K ⊗ (Δ[1] : SSet.{u})) 1) ≫ S = hTop)
    (hLeft_eq : U.map (coherentCylinderEndpoint K 0 ▷ (Δ[1] : SSet.{u})) ≫ S = hLeft)
    (hRight_eq : U.map (coherentCylinderEndpoint K 1 ▷ (Δ[1] : SSet.{u})) ≫ S = hRight)
    (hb0 : U.map (coherentCylinderEndpoint K 0) ≫ hBot = a₀₀)
    (hb1 : U.map (coherentCylinderEndpoint K 1) ≫ hBot = a₁₀)
    (ht0 : U.map (coherentCylinderEndpoint K 0) ≫ hTop = a₀₁)
    (ht1 : U.map (coherentCylinderEndpoint K 1) ≫ hTop = a₁₁)
    (hl0 : U.map (coherentCylinderEndpoint K 0) ≫ hLeft = a₀₀)
    (hl1 : U.map (coherentCylinderEndpoint K 1) ≫ hLeft = a₀₁)
    (hr0 : U.map (coherentCylinderEndpoint K 0) ≫ hRight = a₁₀)
    (hr1 : U.map (coherentCylinderEndpoint K 1) ≫ hRight = a₁₁) :
    liftedCylinderHom hBot hb0 hb1 ≫ liftedCylinderHom hRight hr0 hr1 =
      liftedCylinderHom hLeft hl0 hl1 ≫ liftedCylinderHom hTop ht0 ht1 := by
  let α := (α_ K (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv
  let Tlow : U.obj (K ⊗ (Δ[2] : SSet.{u})) ⟶ X := U.map ((K ◁ sqLower) ≫ α) ≫ S
  let Tupp : U.obj (K ⊗ (Δ[2] : SSet.{u})) ⟶ X := U.map ((K ◁ sqUpper) ≫ α) ≫ S
  let hDiag : U.obj (K ⊗ (Δ[1] : SSet.{u})) ⟶ X := U.map ((K ◁ sqDiag) ≫ α) ≫ S
  have hsqBot : (K ◁ sqBottom) ≫ α = coherentCylinderEndpoint (K ⊗ (Δ[1] : SSet.{u})) 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [α, sqBottom, coherentCylinderEndpoint]
    · simp [α, sqBottom, coherentCylinderEndpoint, SSet.comp_const]
  have hsqTop : (K ◁ sqTop) ≫ α = coherentCylinderEndpoint (K ⊗ (Δ[1] : SSet.{u})) 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [α, sqTop, coherentCylinderEndpoint]
    · simp [α, sqTop, coherentCylinderEndpoint, SSet.comp_const]
  have hsqLeft : (K ◁ sqLeft) ≫ α = coherentCylinderEndpoint K 0 ▷ (Δ[1] : SSet.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [α, sqLeft, coherentCylinderEndpoint]
      · simp [α, sqLeft, coherentCylinderEndpoint, SSet.comp_const]
    · simp [α, sqLeft, coherentCylinderEndpoint]
  have hsqRight : (K ◁ sqRight) ≫ α = coherentCylinderEndpoint K 1 ▷ (Δ[1] : SSet.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [α, sqRight, coherentCylinderEndpoint]
      · simp [α, sqRight, coherentCylinderEndpoint, SSet.comp_const]
    · simp [α, sqRight, coherentCylinderEndpoint]
  have hd0 : U.map (coherentCylinderEndpoint K 0) ≫ hDiag = a₀₀ := by
    have h : coherentCylinderEndpoint K 0 ≫ (K ◁ sqDiag) ≫ α =
        coherentCylinderEndpoint K 0 ≫ coherentCylinderEndpoint (K ⊗ (Δ[1] : SSet.{u})) 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [α, sqDiag, coherentCylinderEndpoint, SSet.comp_const]
      · simp [α, sqDiag, coherentCylinderEndpoint, SSet.comp_const]
    dsimp only [hDiag]
    rw [← U.map_comp_assoc, h, U.map_comp_assoc, hBot_eq, hb0]
  have hd1 : U.map (coherentCylinderEndpoint K 1) ≫ hDiag = a₁₁ := by
    have h : coherentCylinderEndpoint K 1 ≫ (K ◁ sqDiag) ≫ α =
        coherentCylinderEndpoint K 1 ≫ coherentCylinderEndpoint (K ⊗ (Δ[1] : SSet.{u})) 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [α, sqDiag, coherentCylinderEndpoint, SSet.comp_const]
      · simp [α, sqDiag, coherentCylinderEndpoint, SSet.comp_const]
    dsimp only [hDiag]
    rw [← U.map_comp_assoc, h, U.map_comp_assoc, hTop_eq, ht1]
  have h1 : liftedCylinderHom hBot hb0 hb1 ≫ liftedCylinderHom hRight hr0 hr1 =
      liftedCylinderHom hDiag hd0 hd1 := by
    refine liftedCylinderHom_comp_of_simplex Tlow ?_ ?_ ?_ hb0 hb1 hr0 hr1 hd0 hd1
    · rw [← U.map_comp_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        sqLower_δ2, hsqBot, hBot_eq]
    · rw [← U.map_comp_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        sqLower_δ0, hsqRight, hRight_eq]
    · rw [← U.map_comp_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, sqLower_δ1]
  have h2 : liftedCylinderHom hLeft hl0 hl1 ≫ liftedCylinderHom hTop ht0 ht1 =
      liftedCylinderHom hDiag hd0 hd1 := by
    refine liftedCylinderHom_comp_of_simplex Tupp ?_ ?_ ?_ hl0 hl1 ht0 ht1 hd0 hd1
    · rw [← U.map_comp_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        sqUpper_δ2, hsqLeft, hLeft_eq]
    · rw [← U.map_comp_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        sqUpper_δ0, hsqTop, hTop_eq]
    · rw [← U.map_comp_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, sqUpper_δ1]
  exact h1.trans h2.symm

/-! #### 5.2 Endpoint helpers and pointwise unit isomorphism -/

private theorem nerveHomTrans_source_diag {A B K : SSet.{u}} (g : A ⟶ B)
    (a : K ⟶ A.op) (b : K ⟶ A) :
    U.map (coherentCylinderEndpoint K 0) ≫
      nerveHomTransformation (realizationSingularFunctor g)
        (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
        (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A) =
      mappingSpaceDiagram a b :=
  nerveHomTransformation_source _ _ _ _ _

private theorem nerveHomTrans_target_diag {A B K : SSet.{u}} (g : A ⟶ B)
    (a : K ⟶ A.op) (b : K ⟶ A) :
    U.map (coherentCylinderEndpoint K 1) ≫
      nerveHomTransformation (realizationSingularFunctor g)
        (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
        (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A) =
      mappingSpaceDiagram (a ≫ opFunctor.map g) (b ≫ g) := by
  refine (nerveHomTransformation_target _ _ _ _ _).trans ?_
  rw [mappingSpaceDiagram, Category.assoc, ← oppositeNerveUnit_naturality,
    Category.assoc, ← realizationSingularNerveUnit_naturality]
  rfl

private theorem revCyl_zero {A K : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ A)
    {f₁ : A ⟶ A} (hf₁ : coherentCylinderEndpoint A 1 ≫ h = f₁)
    (a : K ⟶ A.op) (b : K ⟶ A) :
    U.map (coherentCylinderEndpoint K 0) ≫
      mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder h)
        (fst K (Δ[1] : SSet.{u}) ≫ b) =
      mappingSpaceDiagram (a ≫ opFunctor.map f₁) b := by
  rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0, oppositeReversedCylinder_zero,
    hf₁, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem revCyl_one {A K : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ A)
    {f₀ : A ⟶ A} (hf₀ : coherentCylinderEndpoint A 0 ≫ h = f₀)
    (a : K ⟶ A.op) (b : K ⟶ A) :
    U.map (coherentCylinderEndpoint K 1) ≫
      mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder h)
        (fst K (Δ[1] : SSet.{u}) ≫ b) =
      mappingSpaceDiagram (a ≫ opFunctor.map f₀) b := by
  rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1, oppositeReversedCylinder_one,
    hf₀, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem revCyl_one_id {A K : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ A)
    (hf₀ : coherentCylinderEndpoint A 0 ≫ h = 𝟙 A)
    (a : K ⟶ A.op) (b : K ⟶ A) :
    U.map (coherentCylinderEndpoint K 1) ≫
      mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder h)
        (fst K (Δ[1] : SSet.{u}) ≫ b) =
      mappingSpaceDiagram a b := by
  refine (revCyl_one h hf₀ a b).trans ?_
  rw [opFunctor.map_id, Category.comp_id]

private def actionHom {A B K : SSet.{u}} (g : A ⟶ B) (a : K ⟶ A.op) (b : K ⟶ A) :
    SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
      (mappingSpaceDiagram a b)) ⟶
    SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
      (mappingSpaceDiagram (a ≫ opFunctor.map g) (b ≫ g))) :=
  liftedCylinderHom
    (nerveHomTransformation (realizationSingularFunctor g)
      (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
      (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A))
    (nerveHomTrans_source_diag g a b) (nerveHomTrans_target_diag g a b)

private def unitPrecompHom {C D K : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (a : K ⟶ C.op) (b : K ⟶ C) :
    SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
      (mappingSpaceDiagram ((a ≫ opFunctor.map f) ≫ opFunctor.map g) b)) ⟶
    SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
      (mappingSpaceDiagram a b)) :=
  liftedCylinderHom
    (mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder η.h)
      (fst K (Δ[1] : SSet.{u}) ≫ b))
    (by
      refine (revCyl_zero η.h η.h₁ a b).trans ?_
      rw [opFunctor.map_comp, Category.assoc])
    (revCyl_one_id η.h η.h₀ a b)

private theorem isIso_unitDiagramComp {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (a : K ⟶ C.op) (b : K ⟶ D) :
    IsIso (actionHom g (a ≫ opFunctor.map f) b ≫ unitPrecompHom η a (b ≫ g)) := by
  let P := U.obj K
  let h₁ := nerveHomTransformation (realizationSingularFunctor g)
    (realizationSingularCategory_kanComplex D) (realizationSingularCategory_kanComplex C)
    ((a ≫ opFunctor.map f) ≫ oppositeNerveUnit D) (b ≫ realizationSingularNerveUnit D)
  let h₂ := mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder η.h)
    (fst K (Δ[1] : SSet.{u}) ≫ b ≫ g)
  let E₁ := liftedCylinderEdge h₁ (nerveHomTrans_source_diag g _ _)
    (nerveHomTrans_target_diag g _ _)
  let E₂ := liftedCylinderEdge (a := mappingSpaceDiagram ((a ≫ opFunctor.map f) ≫ opFunctor.map g) (b ≫ g))
    h₂
    (by refine (revCyl_zero η.h η.h₁ a (b ≫ g)).trans ?_; rw [opFunctor.map_comp, Category.assoc])
    (revCyl_one_id η.h η.h₀ a (b ≫ g))
  change IsIso (SSet.HomotopyCategory.homMk E₁ ≫ SSet.HomotopyCategory.homMk E₂)
  apply (PointwiseIsomorphisms.isIso_iff (P := P) _).2
  intro k
  refine (congrArg (fun m ↦ IsIso m) ((mapHomotopyCategory
    (PointwiseIsomorphisms.evaluation P spaces.{u} k)).map_comp
      (SSet.HomotopyCategory.homMk E₁) (SSet.HomotopyCategory.homMk E₂))).mpr ?_
  change IsIso (SSet.HomotopyCategory.homMk (E₁.map (PointwiseIsomorphisms.evaluation P spaces.{u} k)) ≫
    SSet.HomotopyCategory.homMk (E₂.map (PointwiseIsomorphisms.evaluation P spaces.{u} k)))
  let x : C _⦋0⦌ := SSet.opObjEquiv (a.app (op ⦋0⦌) k.down)
  let y : D _⦋0⦌ := b.app (op ⦋0⦌) k.down
  let X : KanCat.{u} := ⟨printedYonedaObject (f.app (op ⦋0⦌) x) ⟶[SSet.{u}] printedYonedaObject y,
    realizationSingularCategory_kanComplex D _ _⟩
  let Y : KanCat.{u} := ⟨printedYonedaObject (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) ⟶[SSet.{u}]
    printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
  let Z : KanCat.{u} := ⟨printedYonedaObject x ⟶[SSet.{u}]
    printedYonedaObject (g.app (op ⦋0⦌) y), realizationSingularCategory_kanComplex C _ _⟩
  let m₁ : X ⟶ Y := ObjectProperty.homMk (homMap (realizationSingularFunctor g)
    (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y))
  let m₂ : Y ⟶ Z := ObjectProperty.homMk (precomposeVertex (singularEdgePoint (η.component x)) _)
  refine isIso_homMk_comp_of_edge_eq _ _ (spacesEdgeOfHom m₁) (spacesEdgeOfHom m₂) ?_ ?_ ?_
  · refine (map_evaluation_edge _ k).trans (Eq.trans ?_
      ((nerveHomTransformation_edge (realizationSingularFunctor g)
        (realizationSingularCategory_kanComplex D) (realizationSingularCategory_kanComplex C)
        ((a ≫ opFunctor.map f) ≫ oppositeNerveUnit D) (b ≫ realizationSingularNerveUnit D)
        k.down (printedYonedaObject (f.app (op ⦋0⦌) x)) (printedYonedaObject y)
        (by
          change (oppositeNerveUnit D).app (op ⦋0⦌)
            ((opFunctor.map f).app (op ⦋0⦌) (a.app (op ⦋0⦌) k.down)) = _
          have ha : (opFunctor.map f).app (op ⦋0⦌) (a.app (op ⦋0⦌) k.down) =
              SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x) := by
            apply SSet.opObjEquiv.injective; rfl
          rw [ha]; exact oppositeNerveUnit_vertex (f.app (op ⦋0⦌) x))
        (by
          change (realizationSingularNerveUnit D).app (op ⦋0⦌) y = _
          exact realizationSingularNerveUnit_vertex y)).trans (spacesEdgeOfHom_homMap _ _ _ _ _)))
    rfl
  · refine (map_evaluation_edge _ k).trans ?_
    let r : (Δ[1] : SSet.{u}) ⟶ K ⊗ (Δ[1] : SSet.{u}) := lift (SSet.const k.down) (𝟙 _)
    let e := realizationSingularNerveEdge (η.component x)
    have hr : r ≫ a ▷ _ ≫ oppositeReversedCylinder η.h =
        opEdgeMap (SSet.yonedaEquiv.symm (η.component x).edge) := by
      rw [η.component_yoneda, ← oppositeReversedCylinder_edge, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]; rfl
    have hr' : (r ≫ a ▷ _ ≫ oppositeReversedCylinder η.h) ≫ oppositeNerveUnit C = e.op.val := by
      rw [hr, oppositeNerveUnit, ← Category.assoc, ← opEdgeMap_comp]; rfl
    have hs : (r ≫ fst K Δ[1] ≫ b ≫ g) ≫ realizationSingularNerveUnit C =
        SSet.const ((coherentNerveVertexEquiv (RS C)).symm
          (printedYonedaObject (g.app (op ⦋0⦌) y))) := by
      rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (realizationSingularNerveUnit_vertex (g.app (op ⦋0⦌) y))
    have h := (map_mappingSpaceDiagram r (a ▷ _ ≫ oppositeReversedCylinder η.h)
      (fst K Δ[1] ≫ b ≫ g)).trans (congrArg₂ (nerveHomDiagram _) hr' hs)
    refine (congrArg (fun m ↦ m.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _)))) h).trans ?_
    exact nerveHomDiagram_edge_precompose _ _ e.op (singularEdgePoint (η.component x))
      ((coherentNerveEdgeEquiv_op e).trans
        (coherentNerveEdgeEquiv_realizationSingularNerveEdge (η.component x)))
  · rw [← homMk_spacesEdgeOfHom_comp]
    exact isIso_homMk_spacesEdgeOfHom _
      (hasHomotopyInverse_of_isIso_map _ (isIso_unitMappingSpaceMap η hη x y))

/-! #### 5.3 Functoriality of `nerveHomTransformation` via iterated collages -/

private abbrev OrdCat (n : ℕ) : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))

private def ordNerveMap (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ (N).obj (OrdCat.{u} n) :=
  (SSet.stdSimplex.isoNerve n).hom ≫ (discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1)))).inv

private def ordFunctor {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ULift.{u} (Fin (m + 1)) ⥤ ULift.{u} (Fin (n + 1)) :=
  (show Monotone (fun i : ULift.{u} (Fin (m + 1)) ↦ ULift.up (φ.toOrderHom i.down)) from
    fun _ _ h ↦ φ.toOrderHom.monotone h).functor

private theorem ordNerveMap_natural {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.map φ ≫ ordNerveMap.{u} n =
      ordNerveMap.{u} m ≫ (N).map (discreteSimplicialMap (ordFunctor φ).toCatHom) := by
  unfold ordNerveMap
  have h1 : stdSimplex.map φ ≫ (SSet.stdSimplex.isoNerve n).hom =
      (SSet.stdSimplex.isoNerve m).hom ≫ nerveMap (ordFunctor φ) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply nerve.ext_of_isThin; rfl
  have h2 : nerveMap (ordFunctor φ) ≫ (discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1)))).inv =
      (discreteOrdinalNerveIso (ULift.{u} (Fin (m + 1)))).inv ≫
        (N).map (discreteSimplicialMap (ordFunctor φ).toCatHom) := by
    rw [Iso.comp_inv_eq, Category.assoc, discreteOrdinalNerveIso_naturality, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

private def ordProdMap (A : SmallSimplicialCategory.{u}) (n : ℕ) :
    (N).obj A ⊗ (Δ[n] : SSet.{u}) ⟶ (N).obj (SimplicialCategoryProduct.obj A (OrdCat.{u} n)) :=
  ((N).obj A ◁ ordNerveMap.{u} n) ≫ nerveProductPair A (OrdCat.{u} n)

private theorem ordProdMap_natural (A : SmallSimplicialCategory.{u}) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((N).obj A ◁ stdSimplex.map φ) ≫ ordProdMap A n =
      ordProdMap A m ≫ (N).map (SimplicialCategoryProduct.map (𝟙 A)
        (discreteSimplicialMap (ordFunctor φ).toCatHom)) := by
  unfold ordProdMap
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ordNerveMap_natural,
    MonoidalCategory.whiskerLeft_comp_assoc]
  have h := nerveProductPair_naturality (𝟙 A) (discreteSimplicialMap (ordFunctor φ).toCatHom)
  rw [(N).map_id, MonoidalCategory.id_tensorHom] at h
  rw [h, Category.assoc]

private def ordHomElim {n : ℕ} {i j : OrdCat.{u} n} (h : ¬ i.down ≤ j.down) {X : SSet.{u}} :
    (i ⟶[SSet.{u}] j) ⟶ X where
  app _ := ↾fun f ↦ False.elim (h (leOfHom (X := ULift.{u} (Fin (n + 1))) f))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro f
    exact False.elim (h (leOfHom (X := ULift.{u} (Fin (n + 1))) f))

set_option backward.isDefEq.respectTransparency false in
private def doubleCollageMap {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) :
    SimplicialCategoryProduct.obj A (OrdCat.{u} 1) ⟶ simplicialCollage F where
  obj
    | (a, ⟨⟨0, _⟩⟩) => SimplicialEnrichedCollage.source F a
    | (a, ⟨⟨1, _⟩⟩) => SimplicialEnrichedCollage.target F (F.obj a)
  map
    | (_, ⟨⟨0, _⟩⟩), (_, ⟨⟨0, _⟩⟩) => fst _ _
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨1, _⟩⟩) => fst _ _ ≫ F.map a b
    | (_, ⟨⟨1, _⟩⟩), (_, ⟨⟨0, _⟩⟩) => snd _ _ ≫ ordHomElim (show ¬ (1 : Fin 2) ≤ 0 by decide)
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨1, _⟩⟩) => fst _ _ ≫ F.map a b
  map_id
    | (a, ⟨⟨0, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
    | (a, ⟨⟨1, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
        exact congrArg (fun k : (𝟙_ SSet.{u}) ⟶ (F.obj a ⟶[SSet.{u}] F.obj a) ↦
          k.app d PUnit.unit) (F.map_id a)
  map_comp
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨0, _⟩⟩), (c, ⟨⟨0, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; rfl
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨0, _⟩⟩), (c, ⟨⟨1, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩
        exact congrArg (fun m : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
          (F.obj a ⟶[SSet.{u}] F.obj c) ↦ m.app d (f, g)) (F.map_comp a b c)
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨1, _⟩⟩), (c, ⟨⟨0, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, ⟨_, hj⟩⟩
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0)
          (leOfHom (X := ULift.{u} (Fin 2)) hj))
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨1, _⟩⟩), (c, ⟨⟨1, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩
        exact congrArg (fun m : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
          (F.obj a ⟶[SSet.{u}] F.obj c) ↦ m.app d (f, g)) (F.map_comp a b c)
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨0, _⟩⟩), (c, ⟨⟨0, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, hi⟩, ⟨_, _⟩⟩
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0)
          (leOfHom (X := ULift.{u} (Fin 2)) hi))
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨0, _⟩⟩), (c, ⟨⟨1, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, hi⟩, ⟨_, _⟩⟩
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0)
          (leOfHom (X := ULift.{u} (Fin 2)) hi))
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨1, _⟩⟩), (c, ⟨⟨0, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, ⟨_, hj⟩⟩
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0)
          (leOfHom (X := ULift.{u} (Fin 2)) hj))
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨1, _⟩⟩), (c, ⟨⟨1, _⟩⟩) => by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩
        exact congrArg (fun m : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
          (F.obj a ⟶[SSet.{u}] F.obj c) ↦ m.app d (f, g)) (F.map_comp a b c)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentCollageCylinder_eq_ordProdMap {A B : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) :
    coherentCollageCylinder F = ordProdMap A 1 ≫ (N).map (doubleCollageMap F) := by
  let P := SimplicialCategoryProduct.obj A (OrdCat.{u} 1)
  let toProd : simplicialCollage (𝟙 A) ⟶ P :=
    SimplicialCategoryProduct.pair (identityCollageCategoryProjection A)
      (identityCollageIntervalProjection A ≫ thickeningToOrdinal (ULift.{u} (Fin 2)))
  have hobj0 : (thickeningToOrdinal (ULift.{u} (Fin 2))).obj ⟨⟨(0 : Fin 2)⟩⟩ = ⟨0⟩ :=
    thickeningToOrdinal_obj (ULift.{u} (Fin 2)) ⟨⟨0⟩⟩
  have hobj1 : (thickeningToOrdinal (ULift.{u} (Fin 2))).obj ⟨⟨(1 : Fin 2)⟩⟩ = ⟨1⟩ :=
    thickeningToOrdinal_obj (ULift.{u} (Fin 2)) ⟨⟨1⟩⟩
  have hfac : toProd ≫ doubleCollageMap F = collageMap F := by
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ ?_) (fun x y ↦ ?_)
    · rcases x with a | a
      · change (doubleCollageMap F).obj (a, (thickeningToOrdinal (ULift.{u} (Fin 2))).obj ⟨⟨0⟩⟩) = _
        rw [hobj0]; rfl
      · change (doubleCollageMap F).obj (a, (thickeningToOrdinal (ULift.{u} (Fin 2))).obj ⟨⟨1⟩⟩) = _
        rw [hobj1]; rfl
    · have hmap_eq : ∀ {u₁ u₂ v₁ v₂ : OrdCat.{u} 1} (a b : A)
          (hu : u₁ = u₂) (hv : v₁ = v₂)
          (m : (a ⟶[SSet.{u}] b) ⟶ (u₁ ⟶[SSet.{u}] v₁)),
          lift (𝟙 (a ⟶[SSet.{u}] b)) m ≫ (doubleCollageMap F).map (a, u₁) (b, v₁) ≫
            eqToHom (by rw [hu, hv]) =
          lift (𝟙 (a ⟶[SSet.{u}] b)) (m ≫ eqToHom (by rw [hu, hv])) ≫
            (doubleCollageMap F).map (a, u₂) (b, v₂) := by
        rintro _ _ _ _ a b rfl rfl m; simp
      rcases x with a | a <;> rcases y with b | b
      · refine (Category.assoc _ _ _).trans ((hmap_eq a b hobj0 hobj0 _).trans ?_)
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f; rfl
      · refine (Category.assoc _ _ _).trans ((hmap_eq a b hobj0 hobj1 _).trans ?_)
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f; rfl
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f
        exact False.elim f.property
      · refine (Category.assoc _ _ _).trans ((hmap_eq a b hobj1 hobj1 _).trans ?_)
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f; rfl
  have hnerve : (coherentIdentityCollageIso A).hom ≫ ordProdMap A 1 = (N).map toProd := by
    let : PreservesLimits (N.{u}) := coherentRealizationAdjunction.rightAdjoint_preservesLimits
    let hLim := mapIsLimitOfPreservesOfIsLimit (N.{u}) _ _
      (SimplicialCategoryProduct.isLimit A (OrdCat.{u} 1))
    apply BinaryFan.IsLimit.hom_ext hLim
    · change ((coherentIdentityCollageIso A).hom ≫ ordProdMap A 1) ≫
          (N).map (SimplicialCategoryProduct.π₁ A (OrdCat.{u} 1)) =
        (N).map toProd ≫ (N).map (SimplicialCategoryProduct.π₁ A (OrdCat.{u} 1))
      rw [← (N).map_comp, SimplicialCategoryProduct.pair_π₁, Category.assoc]
      have hπ₁ : ordProdMap A 1 ≫ (N).map (SimplicialCategoryProduct.π₁ A (OrdCat.{u} 1)) =
          fst _ _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
        exact SimplicialCategoryProduct.pair_π₁ s _
      rw [hπ₁, coherentIdentityCollageIso_hom_fst]
    · change ((coherentIdentityCollageIso A).hom ≫ ordProdMap A 1) ≫
          (N).map (SimplicialCategoryProduct.π₂ A (OrdCat.{u} 1)) =
        (N).map toProd ≫ (N).map (SimplicialCategoryProduct.π₂ A (OrdCat.{u} 1))
      rw [← (N).map_comp, SimplicialCategoryProduct.pair_π₂, Category.assoc]
      have hπ₂ : ordProdMap A 1 ≫ (N).map (SimplicialCategoryProduct.π₂ A (OrdCat.{u} 1)) =
          snd _ _ ≫ ordNerveMap 1 := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
        exact SimplicialCategoryProduct.pair_π₂ s _
      rw [hπ₂, coherentIdentityCollageIso_hom_snd_assoc]
      rw [enrichedIntervalNerveIso, ordNerveMap]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, ← (N).map_comp]
  unfold coherentCollageCylinder
  rw [← hfac, (N).map_comp, ← hnerve, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private def tripleCollageMap {A B C : SmallSimplicialCategory.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    SimplicialCategoryProduct.obj A (OrdCat.{u} 2) ⟶
      simplicialCollage (F ≫ collageSourceBlock G) where
  obj x :=
    match x.2.down with
    | ⟨0, _⟩ => SimplicialEnrichedCollage.source (F ≫ collageSourceBlock G) x.1
    | ⟨1, _⟩ => SimplicialEnrichedCollage.target (F ≫ collageSourceBlock G)
        (SimplicialEnrichedCollage.source G (F.obj x.1))
    | ⟨2, _⟩ => SimplicialEnrichedCollage.target (F ≫ collageSourceBlock G)
        (SimplicialEnrichedCollage.target G (G.obj (F.obj x.1)))
  map x y :=
    match x, y with
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨0, _⟩⟩) => fst _ _
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨1, _⟩⟩) => fst _ _ ≫ F.map a b
    | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨2, _⟩⟩) => fst _ _ ≫ (F ≫ G).map a b
    | (_, ⟨⟨1, _⟩⟩), (_, ⟨⟨0, _⟩⟩) => snd _ _ ≫ ordHomElim (show ¬ (1 : Fin 3) ≤ 0 by decide)
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨1, _⟩⟩) => fst _ _ ≫ F.map a b
    | (a, ⟨⟨1, _⟩⟩), (b, ⟨⟨2, _⟩⟩) => fst _ _ ≫ (F ≫ G).map a b
    | (_, ⟨⟨2, _⟩⟩), (_, ⟨⟨0, _⟩⟩) => snd _ _ ≫ ordHomElim (show ¬ (2 : Fin 3) ≤ 0 by decide)
    | (_, ⟨⟨2, _⟩⟩), (_, ⟨⟨1, _⟩⟩) => snd _ _ ≫ ordHomElim (show ¬ (2 : Fin 3) ≤ 1 by decide)
    | (a, ⟨⟨2, _⟩⟩), (b, ⟨⟨2, _⟩⟩) => fst _ _ ≫ (F ≫ G).map a b
  map_id x := by
    rcases x with ⟨a, ⟨⟨_ | _ | _ | n, hn⟩⟩⟩
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
      exact congrArg (fun k : (𝟙_ SSet.{u}) ⟶ (F.obj a ⟶[SSet.{u}] F.obj a) ↦
        k.app d PUnit.unit) (F.map_id a)
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
      exact congrArg (fun k : (𝟙_ SSet.{u}) ⟶ ((F ≫ G).obj a ⟶[SSet.{u}] (F ≫ G).obj a) ↦
        k.app d PUnit.unit) ((F ≫ G).map_id a)
    · exact absurd hn (by omega)
  map_comp x y z := by
    rcases x with ⟨a, ⟨i⟩⟩; rcases y with ⟨b, ⟨j⟩⟩; rcases z with ⟨c, ⟨k⟩⟩
    have hF : ∀ (d : SimplexCategoryᵒᵖ) (f : (a ⟶[SSet.{u}] b).obj d) (g : (b ⟶[SSet.{u}] c).obj d),
        (F.map a c).app d ((eComp SSet.{u} a b c).app d (f, g)) =
        (eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c)).app d ((F.map a b).app d f, (F.map b c).app d g) :=
      fun d f g ↦ congrArg (fun m : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
        (F.obj a ⟶[SSet.{u}] F.obj c) ↦ m.app d (f, g)) (F.map_comp a b c)
    have hFG : ∀ (d : SimplexCategoryᵒᵖ) (f : (a ⟶[SSet.{u}] b).obj d) (g : (b ⟶[SSet.{u}] c).obj d),
        ((F ≫ G).map a c).app d ((eComp SSet.{u} a b c).app d (f, g)) =
        (eComp SSet.{u} ((F ≫ G).obj a) ((F ≫ G).obj b) ((F ≫ G).obj c)).app d
          (((F ≫ G).map a b).app d f, ((F ≫ G).map b c).app d g) :=
      fun d f g ↦ congrArg (fun m : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
        ((F ≫ G).obj a ⟶[SSet.{u}] (F ≫ G).obj c) ↦ m.app d (f, g)) ((F ≫ G).map_comp a b c)
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · rcases k with ⟨_ | _ | _ | _, hk⟩
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hF d f g
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hFG d f g
        · exact absurd hk (by omega)
      · rcases k with ⟨_ | _ | _ | _, hk⟩
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hF d f g
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hFG d f g
        · exact absurd hk (by omega)
      · rcases k with ⟨_ | _ | _ | _, hk⟩
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hFG d f g
        · exact absurd hk (by omega)
      · exact absurd hj (by omega)
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
        exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
      · rcases k with ⟨_ | _ | _ | _, hk⟩
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hF d f g
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hFG d f g
        · exact absurd hk (by omega)
      · rcases k with ⟨_ | _ | _ | _, hk⟩
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hFG d f g
        · exact absurd hk (by omega)
      · exact absurd hj (by omega)
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
        exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
        exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) (leOfHom (X := ULift.{u} (Fin 3)) h))
      · rcases k with ⟨_ | _ | _ | _, hk⟩
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_, h⟩⟩
          exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) (leOfHom (X := ULift.{u} (Fin 3)) h))
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨f, _⟩, ⟨g, _⟩⟩; exact hFG d f g
        · exact absurd hk (by omega)
      · exact absurd hj (by omega)
    · exact absurd hi (by omega)

set_option backward.isDefEq.respectTransparency false in
private def tripleEmb01 {A B C : SmallSimplicialCategory.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    simplicialCollage F ⟶ simplicialCollage (F ≫ collageSourceBlock G) where
  obj
    | .inl a => .inl a
    | .inr b => .inr (.inl b)
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => 𝟙 _
    | .inr _, .inr _ => 𝟙 _
  map_id := by
    rintro (a | b) <;> exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, g⟩
    all_goals rfl

set_option backward.isDefEq.respectTransparency false in
private def tripleEmb02 {A B C : SmallSimplicialCategory.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    simplicialCollage (F ≫ G) ⟶ simplicialCollage (F ≫ collageSourceBlock G) where
  obj
    | .inl a => .inl a
    | .inr c => .inr (.inr c)
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => 𝟙 _
    | .inr _, .inr _ => 𝟙 _
  map_id := by
    rintro (a | c) <;> exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, g⟩
    all_goals rfl

private theorem nerveHomDiagram_comp_het {A₁ A₂ B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) {K : SSet.{u}}
    (p : K ⟶ (N).obj (O A₁)) (q : K ⟶ (N).obj A₂) (G : A₁ ⟶ B) (G' : A₂ ⟶ B)
    (H : EnrichedFunctor SSet.{u} (SimplicialCategoryProduct.obj (O A₁) A₂) KanCat.{u})
    (h : (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom G) G').comp SSet.{u}
      (coherentTwoVariableHom B hB) = H) :
    nerveHomDiagram hB (p ≫ (N).map (NativeCoherentOpposite.opHom G)) (q ≫ (N).map G') =
      (SSet.uliftFunctor.{u + 1, u}).map (lift p q ≫ nerveProductPair (O A₁) A₂) ≫
        liftedSimplicialNerveMap H := by
  subst h
  rw [nerveHomDiagram, ← CartesianMonoidalCategory.lift_map_assoc, nerveProductPair_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveHomTransformation_comp {A B C : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) (G : B ⟶ C)
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    {K : SSet.{u}} (p : K ⟶ (N).obj (O A)) (q : K ⟶ (N).obj A) :
    liftedCylinderHom (nerveHomTransformation F hA hB p q)
      (nerveHomTransformation_source F hA hB p q)
      (nerveHomTransformation_target F hA hB p q) ≫
    liftedCylinderHom (nerveHomTransformation G hB hC
      (p ≫ (N).map (NativeCoherentOpposite.opHom F)) (q ≫ (N).map F))
      (nerveHomTransformation_source G hB hC _ _)
      (by
        refine (nerveHomTransformation_target G hB hC _ _).trans ?_
        rw [Category.assoc, ← (N).map_comp, Category.assoc, ← (N).map_comp]; rfl) =
    liftedCylinderHom (nerveHomTransformation (F ≫ G) hA hC p q)
      (nerveHomTransformation_source (F ≫ G) hA hC p q)
      (nerveHomTransformation_target (F ≫ G) hA hC p q) := by
  let M := simplicialCollage G
  let hM := simplicialCollage_kanComplex G hB hC
  let Tcat := simplicialCollage (F ≫ collageSourceBlock G)
  let hT := simplicialCollage_kanComplex (F ≫ collageSourceBlock G) hA hM
  let T : U.obj (K ⊗ (Δ[2] : SSet.{u})) ⟶ spaces.{u} :=
    nerveHomDiagram hT
      (fst K (Δ[2] : SSet.{u}) ≫ p ≫ (N).map (NativeCoherentOpposite.opHom (collageSourceBlock _)))
      ((q ▷ (Δ[2] : SSet.{u})) ≫ ordProdMap A 2 ≫ (N).map (tripleCollageMap F G))
  refine liftedCylinderHom_comp_of_simplex T ?_ ?_ ?_ _ _ _ _ _ _
  · rw [map_nerveHomDiagram, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      whisker_exchange_assoc]
    change nerveHomDiagram hT _
      (q ▷ (Δ[1] : SSet.{u}) ≫ ((N).obj A ◁ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
        ordProdMap A 2) ≫ (N).map (tripleCollageMap F G)) = _
    rw [ordProdMap_natural, Category.assoc, ← (N).map_comp]
    have hfac : SimplicialCategoryProduct.map (𝟙 A)
          (discreteSimplicialMap (ordFunctor (SimplexCategory.δ (2 : Fin 3))).toCatHom) ≫
        tripleCollageMap F G = doubleCollageMap F ≫ tripleEmb01 F G := by
      refine EnrichedFunctor.ext SSet.{u}
        (by rintro ⟨a, ⟨i⟩⟩; fin_cases i <;> dsimp <;> rfl)
        fun x y ↦ ?_
      rcases x with ⟨a, ⟨i⟩⟩; rcases y with ⟨b, ⟨j⟩⟩
      fin_cases i <;> fin_cases j
      all_goals apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, h⟩
      all_goals (try exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (X := ULift.{u} (Fin 2)) h)))
      all_goals rfl
    have hsrc : collageSourceBlock (F ≫ collageSourceBlock G) =
        collageSourceBlock F ≫ tripleEmb01 F G := by
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
    have hhom : (SimplicialCategoryProduct.map
          (NativeCoherentOpposite.opHom (tripleEmb01 F G)) (tripleEmb01 F G)).comp SSet.{u}
        (coherentTwoVariableHom Tcat hT) =
        coherentTwoVariableHom (simplicialCollage F) (simplicialCollage_kanComplex F hA hB) := by
      refine EnrichedFunctor.ext SSet.{u}
        (by rintro ⟨⟨x₁ | x₁⟩, x₂ | x₂⟩ <;> rfl) fun x y ↦ ?_
      apply uncurry_injective
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨h, f, g⟩
      rcases x with ⟨⟨x₁ | x₁⟩, x₂ | x₂⟩ <;> rcases y with ⟨⟨y₁ | y₁⟩, y₂ | y₂⟩
      all_goals rfl
    rw [hfac, (N).map_comp, ← Category.assoc (ordProdMap A 1),
      ← coherentCollageCylinder_eq_ordProdMap F, hsrc]
    have hop : NativeCoherentOpposite.opHom (collageSourceBlock F ≫ tripleEmb01 F G) =
        NativeCoherentOpposite.opHom (collageSourceBlock F) ≫
          NativeCoherentOpposite.opHom (tripleEmb01 F G) := rfl
    rw [hop, (N).map_comp, ← Category.assoc p, ← Category.assoc (fst K _), ← Category.assoc (q ▷ _)]
    rw [nerveHomDiagram_comp hT _ _ (tripleEmb01 F G) (tripleEmb01 F G) _ hhom]; rfl
  · rw [map_nerveHomDiagram, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      whisker_exchange_assoc]
    change nerveHomDiagram hT _
      (q ▷ (Δ[1] : SSet.{u}) ≫ ((N).obj A ◁ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
        ordProdMap A 2) ≫ (N).map (tripleCollageMap F G)) = _
    rw [ordProdMap_natural, Category.assoc, ← (N).map_comp]
    have hfac : SimplicialCategoryProduct.map (𝟙 A)
          (discreteSimplicialMap (ordFunctor (SimplexCategory.δ (0 : Fin 3))).toCatHom) ≫
        tripleCollageMap F G =
        SimplicialCategoryProduct.map F (𝟙 (OrdCat.{u} 1)) ≫
          doubleCollageMap G ≫ collageTargetBlock (F ≫ collageSourceBlock G) := by
      refine EnrichedFunctor.ext SSet.{u}
        (by rintro ⟨a, ⟨i⟩⟩; fin_cases i <;> dsimp <;> rfl)
        fun x y ↦ ?_
      rcases x with ⟨a, ⟨i⟩⟩; rcases y with ⟨b, ⟨j⟩⟩
      fin_cases i <;> fin_cases j
      all_goals apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, h⟩
      all_goals (try exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (X := ULift.{u} (Fin 2)) h)))
      all_goals rfl
    have hq : (q ▷ (Δ[1] : SSet.{u})) ≫ ordProdMap A 1 ≫
        (N).map (SimplicialCategoryProduct.map F (𝟙 (OrdCat.{u} 1))) =
        ((q ≫ (N).map F) ▷ (Δ[1] : SSet.{u})) ≫ ordProdMap B 1 := by
      unfold ordProdMap
      rw [Category.assoc ((N).obj A ◁ ordNerveMap 1), ← nerveProductPair_naturality, (N).map_id,
        ← Category.assoc ((N).obj A ◁ ordNerveMap 1), ← Category.assoc (q ▷ _),
        ← Category.assoc (q ▷ _), MonoidalCategory.tensorHom_id,
        ← Category.assoc ((q ≫ (N).map F) ▷ _)]
      refine congrArg (· ≫ nerveProductPair B (OrdCat.{u} 1)) ?_
      rw [Category.assoc (q ▷ _), MonoidalCategory.whisker_exchange, ← Category.assoc (q ▷ _),
        ← MonoidalCategory.comp_whiskerRight]
    rw [hfac, (N).map_comp, (N).map_comp, ← Category.assoc (ordProdMap A 1),
      ← Category.assoc (q ▷ _), hq, Category.assoc,
      ← Category.assoc (ordProdMap B 1), ← coherentCollageCylinder_eq_ordProdMap G]
    have hhom : (SimplicialCategoryProduct.map
          (NativeCoherentOpposite.opHom (collageSourceBlock (F ≫ collageSourceBlock G)))
          (collageTargetBlock (F ≫ collageSourceBlock G))).comp SSet.{u}
        (coherentTwoVariableHom Tcat hT) =
        (SimplicialCategoryProduct.map
          (NativeCoherentOpposite.opHom (F ≫ collageSourceBlock G)) (𝟙 M)).comp SSet.{u}
        (coherentTwoVariableHom M hM) := by
      refine EnrichedFunctor.ext SSet.{u}
        (by rintro ⟨⟨x₁⟩, x₂ | x₂⟩ <;> rfl) fun x y ↦ ?_
      simp only [eqToHom_refl, Category.comp_id]
      let S₁ := SimplicialCategoryProduct.map
        (NativeCoherentOpposite.opHom (collageSourceBlock (F ≫ collageSourceBlock G)))
        (collageTargetBlock (F ≫ collageSourceBlock G))
      let S₂ := SimplicialCategoryProduct.map
        (NativeCoherentOpposite.opHom (F ≫ collageSourceBlock G)) (𝟙 M)
      change S₁.map x y ≫ MonoidalClosed.curry (homAction (B := Tcat) (S₁.obj x) (S₁.obj y)) =
        S₂.map x y ≫ MonoidalClosed.curry (homAction (B := M) (S₂.obj x) (S₂.obj y))
      apply uncurry_injective
      simp only [uncurry_natural_left, uncurry_curry]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨h, f, g⟩
      rcases x with ⟨⟨x₁⟩, x₂ | x₂⟩ <;> rcases y with ⟨⟨y₁⟩, y₂ | y₂⟩
      all_goals rfl
    rw [← Category.assoc (fst K _), ← Category.assoc ((q ≫ (N).map F) ▷ _)]
    rw [nerveHomDiagram_comp_het hT _ _ (collageSourceBlock (F ≫ collageSourceBlock G))
      (collageTargetBlock (F ≫ collageSourceBlock G)) _ hhom]
    rw [nerveHomTransformation, ← Category.assoc, ← Category.assoc]
    have hcomp := nerveHomDiagram_comp_het hM (fst K (Δ[1] : SSet.{u}) ≫ p)
      (((q ≫ (N).map F) ▷ (Δ[1] : SSet.{u})) ≫ coherentCollageCylinder G)
      (F ≫ collageSourceBlock G) (𝟙 M) _ rfl
    rw [(N).map_id, Category.comp_id] at hcomp
    have hNop : (N).map (NativeCoherentOpposite.opHom (F ≫ collageSourceBlock G)) =
        (N).map (NativeCoherentOpposite.opHom F) ≫
          (N).map (NativeCoherentOpposite.opHom (collageSourceBlock G)) :=
      (N).map_comp (NativeCoherentOpposite.opHom F)
        (NativeCoherentOpposite.opHom (collageSourceBlock G))
    rw [hNop] at hcomp
    simpa only [Category.assoc] using hcomp.symm
  · rw [map_nerveHomDiagram, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      whisker_exchange_assoc]
    change nerveHomDiagram hT _
      (q ▷ (Δ[1] : SSet.{u}) ≫ ((N).obj A ◁ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
        ordProdMap A 2) ≫ (N).map (tripleCollageMap F G)) = _
    rw [ordProdMap_natural, Category.assoc, ← (N).map_comp]
    have hfac : SimplicialCategoryProduct.map (𝟙 A)
          (discreteSimplicialMap (ordFunctor (SimplexCategory.δ (1 : Fin 3))).toCatHom) ≫
        tripleCollageMap F G = doubleCollageMap (F ≫ G) ≫ tripleEmb02 F G := by
      refine EnrichedFunctor.ext SSet.{u}
        (by rintro ⟨a, ⟨i⟩⟩; fin_cases i <;> dsimp <;> rfl)
        fun x y ↦ ?_
      rcases x with ⟨a, ⟨i⟩⟩; rcases y with ⟨b, ⟨j⟩⟩
      fin_cases i <;> fin_cases j
      all_goals apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, h⟩
      all_goals (try exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (X := ULift.{u} (Fin 2)) h)))
      all_goals rfl
    have hsrc : collageSourceBlock (F ≫ collageSourceBlock G) =
        collageSourceBlock (F ≫ G) ≫ tripleEmb02 F G := by
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
    have hhom : (SimplicialCategoryProduct.map
          (NativeCoherentOpposite.opHom (tripleEmb02 F G)) (tripleEmb02 F G)).comp SSet.{u}
        (coherentTwoVariableHom Tcat hT) =
        coherentTwoVariableHom (simplicialCollage (F ≫ G))
          (simplicialCollage_kanComplex (F ≫ G) hA hC) := by
      refine EnrichedFunctor.ext SSet.{u}
        (by rintro ⟨⟨x₁ | x₁⟩, x₂ | x₂⟩ <;> rfl) fun x y ↦ ?_
      apply uncurry_injective
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨h, f, g⟩
      rcases x with ⟨⟨x₁ | x₁⟩, x₂ | x₂⟩ <;> rcases y with ⟨⟨y₁ | y₁⟩, y₂ | y₂⟩
      all_goals rfl
    rw [hfac, (N).map_comp, ← Category.assoc (ordProdMap A 1),
      ← coherentCollageCylinder_eq_ordProdMap (F ≫ G), hsrc]
    have hop : NativeCoherentOpposite.opHom (collageSourceBlock (F ≫ G) ≫ tripleEmb02 F G) =
        NativeCoherentOpposite.opHom (collageSourceBlock (F ≫ G)) ≫
          NativeCoherentOpposite.opHom (tripleEmb02 F G) := rfl
    rw [hop, (N).map_comp, ← Category.assoc p, ← Category.assoc (fst K _), ← Category.assoc (q ▷ _)]
    rw [nerveHomDiagram_comp hT _ _ (tripleEmb02 F G) (tripleEmb02 F G) _ hhom]; rfl

private theorem nerveHomTransformation_id {A : SmallSimplicialCategory.{u}}
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    {K : SSet.{u}} (p : K ⟶ (N).obj (O A)) (q : K ⟶ (N).obj A) :
    liftedCylinderHom (b := nerveHomDiagram hA p q) (nerveHomTransformation (𝟙 A) hA hA p q)
      (nerveHomTransformation_source (𝟙 A) hA hA p q)
      (by
        refine (nerveHomTransformation_target (𝟙 A) hA hA p q).trans ?_
        have hop : NativeCoherentOpposite.opHom (𝟙 A) = 𝟙 (O A) := rfl
        rw [hop, (N).map_id, (N).map_id, Category.comp_id, Category.comp_id]) = 𝟙 _ := by
  let hTgt : U.map (coherentCylinderEndpoint K 1) ≫ nerveHomTransformation (𝟙 A) hA hA p q =
      nerveHomDiagram hA p q := by
    refine (nerveHomTransformation_target (𝟙 A) hA hA p q).trans ?_
    have hop : NativeCoherentOpposite.opHom (𝟙 A) = 𝟙 (O A) := rfl
    rw [hop, (N).map_id, (N).map_id, Category.comp_id, Category.comp_id]
  let e := liftedCylinderHom (nerveHomTransformation (𝟙 A) hA hA p q)
    (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt
  have hidem : e ≫ e = e := by
    have h := nerveHomTransformation_comp (𝟙 A) (𝟙 A) hA hA hA p q
    have hop : NativeCoherentOpposite.opHom (𝟙 A) = 𝟙 (O A) := rfl
    have hP : p ≫ (N).map (NativeCoherentOpposite.opHom (𝟙 A)) = p := by
      rw [hop, (N).map_id, Category.comp_id]
    have hQ : q ≫ (N).map (𝟙 A) = q := by rw [(N).map_id, Category.comp_id]
    have hT1 : nerveHomDiagram hA (p ≫ (N).map (NativeCoherentOpposite.opHom (𝟙 A)))
          (q ≫ (N).map (𝟙 A)) = nerveHomDiagram hA p q := by rw [hP, hQ]
    have hT2 : nerveHomDiagram hA (p ≫ (N).map (NativeCoherentOpposite.opHom (𝟙 A ≫ 𝟙 A)))
          (q ≫ (N).map (𝟙 A ≫ 𝟙 A)) = nerveHomDiagram hA p q := by
      rw [Category.id_comp, hP, hQ]
    have hR := liftedCylinderHom_cast
      (by rw [Category.id_comp] : nerveHomTransformation (𝟙 A ≫ 𝟙 A) hA hA p q =
        nerveHomTransformation (𝟙 A) hA hA p q)
      rfl hT2
      (nerveHomTransformation_source (𝟙 A ≫ 𝟙 A) hA hA p q)
      (nerveHomTransformation_target (𝟙 A ≫ 𝟙 A) hA hA p q)
      (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt
    have h2 := liftedCylinderHom_cast
      (by rw [hP, hQ] : nerveHomTransformation (𝟙 A) hA hA
          (p ≫ (N).map (NativeCoherentOpposite.opHom (𝟙 A))) (q ≫ (N).map (𝟙 A)) =
        nerveHomTransformation (𝟙 A) hA hA p q)
      hT1 hT2
      (nerveHomTransformation_source (𝟙 A) hA hA _ _)
      (by
        refine (nerveHomTransformation_target (𝟙 A) hA hA _ _).trans ?_
        rw [Category.assoc, ← (N).map_comp, Category.assoc, ← (N).map_comp]; rfl)
      (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt
    have h1 := liftedCylinderHom_cast rfl rfl hT1
      (nerveHomTransformation_source (𝟙 A) hA hA p q)
      (nerveHomTransformation_target (𝟙 A) hA hA p q)
      (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt
    rw [h1, h2, hR] at h
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, eqToHom_trans_assoc] at h
    exact (cancel_mono (eqToHom _)).1 (by simpa [e, Category.assoc] using h)
  have hiso : IsIso e := by
    apply (PointwiseIsomorphisms.isIso_iff (P := U.obj K) e).2
    intro k
    let a := (coherentNerveVertexEquiv (O A) (p.app (op ⦋0⦌) k.down)).unop
    let y := coherentNerveVertexEquiv A (q.app (op ⦋0⦌) k.down)
    have hp : p.app (op ⦋0⦌) k.down = (coherentNerveVertexEquiv (O A)).symm (op a) :=
      (Equiv.symm_apply_apply _ _).symm
    have hq : q.app (op ⦋0⦌) k.down = (coherentNerveVertexEquiv A).symm y :=
      (Equiv.symm_apply_apply _ _).symm
    have hedge : ((liftedCylinderEdge (nerveHomTransformation (𝟙 A) hA hA p q)
        (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt).map
        (PointwiseIsomorphisms.evaluation (U.obj K) spaces.{u} k)).edge =
        (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] y, hA _ _⟩)
          (Y := ⟨a ⟶[SSet.{u}] y, hA _ _⟩) (𝟙 _)).edge := by
      refine (map_evaluation_edge _ k).trans (Eq.trans ?_
        (nerveHomTransformation_edge (𝟙 A) hA hA p q k.down a y hp hq))
      rfl
    have hev : (mapHomotopyCategory (PointwiseIsomorphisms.evaluation (U.obj K) spaces.{u} k)).map e =
        SSet.HomotopyCategory.homMk
          ((liftedCylinderEdge (nerveHomTransformation (𝟙 A) hA hA p q)
            (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt).map
            (PointwiseIsomorphisms.evaluation (U.obj K) spaces.{u} k)) := rfl
    rw [hev]
    have hcomp : IsIso (SSet.HomotopyCategory.homMk
        (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] y, hA _ _⟩) (Y := ⟨a ⟶[SSet.{u}] y, hA _ _⟩) (𝟙 _))) :=
      isIso_homMk_spacesEdgeOfHom _ ⟨𝟙 _, ⟨.refl _⟩, ⟨.refl _⟩⟩
    have hs :
        (PointwiseIsomorphisms.evaluation (U.obj K) spaces.{u} k).app (op ⦋0⦌)
          ((functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm (nerveHomDiagram hA p q)) =
        spaces.ofKan ⟨a ⟶[SSet.{u}] y, hA _ _⟩ :=
      (Edge.src_eq _).symm.trans ((congrArg (spaces.{u}.δ 1) hedge).trans (Edge.src_eq _))
    let e₁ := (liftedCylinderEdge (nerveHomTransformation (𝟙 A) hA hA p q)
      (nerveHomTransformation_source (𝟙 A) hA hA p q) hTgt).map
      (PointwiseIsomorphisms.evaluation (U.obj K) spaces.{u} k)
    let e₂ := spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] y, hA _ _⟩)
      (Y := ⟨a ⟶[SSet.{u}] y, hA _ _⟩) (𝟙 _)
    change IsIso (SSet.HomotopyCategory.homMk e₁)
    have hIsoOfEq : ∀ {u v : spaces.{u} _⦋0⦌} (huv : u = v) (e₁ : Edge u u) (e₂ : Edge v v),
        e₁.edge = e₂.edge → IsIso (SSet.HomotopyCategory.homMk e₂) →
        IsIso (SSet.HomotopyCategory.homMk e₁) := by
      rintro u _ rfl e₁ e₂ h hI; rw [Edge.ext h]; exact hI
    exact hIsoOfEq hs e₁ e₂ hedge hcomp
  exact (cancel_mono e).1 (hidem.trans (Category.id_comp e).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem actionHom_comp {A B C K : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (a : K ⟶ A.op) (b : K ⟶ A) :
    actionHom f a b ≫ actionHom g (a ≫ opFunctor.map f) (b ≫ f) =
      actionHom (f ≫ g) a b ≫ eqToHom (by rw [opFunctor.map_comp, Category.assoc, Category.assoc]) := by
  have hComp := nerveHomTransformation_comp (realizationSingularFunctor f)
    (realizationSingularFunctor g) (realizationSingularCategory_kanComplex A)
    (realizationSingularCategory_kanComplex B) (realizationSingularCategory_kanComplex C)
    (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A)
  have hEq1 : (a ≫ oppositeNerveUnit A) ≫
      (N).map (NativeCoherentOpposite.opHom (realizationSingularFunctor f)) =
      (a ≫ opFunctor.map f) ≫ oppositeNerveUnit B := by
    rw [Category.assoc, ← oppositeNerveUnit_naturality, Category.assoc]
  have hEq2 : (b ≫ realizationSingularNerveUnit A) ≫ (N).map (realizationSingularFunctor f) =
      (b ≫ f) ≫ realizationSingularNerveUnit B := by
    rw [Category.assoc, ← realizationSingularNerveUnit_naturality, Category.assoc]
  have hRS : realizationSingularFunctor f ≫ realizationSingularFunctor g =
      realizationSingularFunctor (f ≫ g) :=
    (CategoryTheory.Functor.map_comp
      (topologicalCoherentRealization ⋙ cgSingularEnrichmentFunctor) f g).symm
  have hMid :
      nerveHomDiagram (realizationSingularCategory_kanComplex C)
        ((a ≫ oppositeNerveUnit A) ≫ (N).map (NativeCoherentOpposite.opHom
          (realizationSingularFunctor f ≫ realizationSingularFunctor g)))
        ((b ≫ realizationSingularNerveUnit A) ≫ (N).map
          (realizationSingularFunctor f ≫ realizationSingularFunctor g)) =
      mappingSpaceDiagram (a ≫ opFunctor.map (f ≫ g)) (b ≫ (f ≫ g)) := by
    rw [hRS, mappingSpaceDiagram, Category.assoc, ← oppositeNerveUnit_naturality,
      Category.assoc, ← realizationSingularNerveUnit_naturality]; rfl
  have hEnd : mappingSpaceDiagram ((a ≫ opFunctor.map f) ≫ opFunctor.map g) ((b ≫ f) ≫ g) =
      mappingSpaceDiagram (a ≫ opFunctor.map (f ≫ g)) (b ≫ (f ≫ g)) := by
    rw [opFunctor.map_comp, Category.assoc, Category.assoc]
  have hSrcEq :
      mappingSpaceDiagram (a ≫ opFunctor.map f) (b ≫ f) =
      nerveHomDiagram (realizationSingularCategory_kanComplex B)
        ((a ≫ oppositeNerveUnit A) ≫ (N).map (NativeCoherentOpposite.opHom (realizationSingularFunctor f)))
        ((b ≫ realizationSingularNerveUnit A) ≫ (N).map (realizationSingularFunctor f)) := by
    rw [hEq1, hEq2]; rfl
  have hTgtEq :
      mappingSpaceDiagram ((a ≫ opFunctor.map f) ≫ opFunctor.map g) ((b ≫ f) ≫ g) =
      nerveHomDiagram (realizationSingularCategory_kanComplex C)
        ((a ≫ oppositeNerveUnit A) ≫ (N).map (NativeCoherentOpposite.opHom
          (realizationSingularFunctor f ≫ realizationSingularFunctor g)))
        ((b ≫ realizationSingularNerveUnit A) ≫ (N).map
          (realizationSingularFunctor f ≫ realizationSingularFunctor g)) :=
    hEnd.trans hMid.symm
  unfold actionHom
  have h1 := liftedCylinderHom_cast
    (congrArg₂ (nerveHomTransformation _ _ _) hEq1.symm hEq2.symm) hSrcEq hTgtEq
    (nerveHomTrans_source_diag g _ _) (nerveHomTrans_target_diag g _ _)
    (nerveHomTransformation_source _ _ _ _ _)
    (by refine (nerveHomTransformation_target _ _ _ _ _).trans ?_;
        rw [Category.assoc (a ≫ oppositeNerveUnit A), ← (N).map_comp,
          Category.assoc (b ≫ realizationSingularNerveUnit A), ← (N).map_comp]; rfl)
  have h0 := liftedCylinderHom_cast rfl rfl hSrcEq
    (nerveHomTrans_source_diag f a b) (nerveHomTrans_target_diag f a b)
    (nerveHomTransformation_source _ _ _ _ _) (nerveHomTransformation_target _ _ _ _ _)
  have h2 := liftedCylinderHom_cast
    (by rw [hRS] : nerveHomTransformation (realizationSingularFunctor f ≫ realizationSingularFunctor g)
          (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex C)
          (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A) =
        nerveHomTransformation (realizationSingularFunctor (f ≫ g))
          (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex C)
          (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A))
    rfl hMid
    (nerveHomTransformation_source _ _ _ _ _) (nerveHomTransformation_target _ _ _ _ _)
    (nerveHomTrans_source_diag (f ≫ g) a b) (nerveHomTrans_target_diag (f ≫ g) a b)
  rw [h0, h1]
  simp only [eqToHom_refl, Category.id_comp]
  rw [Category.assoc (liftedCylinderHom _ _ _), eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← Category.assoc (liftedCylinderHom _ _ _), hComp, h2]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem actionHom_id {A K : SSet.{u}} (a : K ⟶ A.op) (b : K ⟶ A) :
    actionHom (𝟙 A) a b = eqToHom (by rw [opFunctor.map_id, Category.comp_id, Category.comp_id]) := by
  have hId := nerveHomTransformation_id (realizationSingularCategory_kanComplex A)
    (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A)
  have hRS : realizationSingularFunctor (𝟙 A) = 𝟙 (RS A) :=
    CategoryTheory.Functor.map_id
      (topologicalCoherentRealization ⋙ cgSingularEnrichmentFunctor) A
  have hEnd : mappingSpaceDiagram (a ≫ opFunctor.map (𝟙 A)) (b ≫ 𝟙 A) =
      nerveHomDiagram (realizationSingularCategory_kanComplex A)
        (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A) := by
    rw [opFunctor.map_id, Category.comp_id, Category.comp_id]; rfl
  have hL := liftedCylinderHom_cast
    (by rw [hRS] : nerveHomTransformation (realizationSingularFunctor (𝟙 A))
          (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex A)
          (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A) =
        nerveHomTransformation (𝟙 (RS A))
          (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex A)
          (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A))
    rfl hEnd
    (nerveHomTrans_source_diag (𝟙 A) a b) (nerveHomTrans_target_diag (𝟙 A) a b)
    (nerveHomTransformation_source _ _ _ _ _)
    (by
      refine (nerveHomTransformation_target _ _ _ _ _).trans ?_
      have hop : NativeCoherentOpposite.opHom (𝟙 (RS A)) = 𝟙 (O (RS A)) := rfl
      rw [hop, (N).map_id, (N).map_id, Category.comp_id, Category.comp_id])
  unfold actionHom
  rw [hL]
  have hId' : liftedCylinderHom
      (nerveHomTransformation (𝟙 (RS A))
        (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex A)
        (a ≫ oppositeNerveUnit A) (b ≫ realizationSingularNerveUnit A))
      (nerveHomTransformation_source _ _ _ _ _)
      (by
        refine (nerveHomTransformation_target _ _ _ _ _).trans ?_
        have hop : NativeCoherentOpposite.opHom (𝟙 (RS A)) = 𝟙 (O (RS A)) := rfl
        rw [hop, (N).map_id, (N).map_id, Category.comp_id, Category.comp_id]) = 𝟙 _ := hId
  rw [hId']
  simp; rfl

/-! #### 5.4 Cylinder-hom exchange law via `coherentCylinderEndpoint C 0 ⊣ fst C Δ[1]` -/

private theorem isQuasicategoryLeftAdjoint_i₀_fst (C : SSet.{u}) [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (coherentCylinderEndpoint C 0) (fst C (Δ[1] : SSet.{u})) := by
  let F₀ : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 2) :=
    (show Monotone (fun _ : ULift.{u} (Fin 1) ↦ ULift.up (0 : Fin 2)) from
      fun _ _ _ ↦ le_rfl).functor
  let G₀ : ULift.{u} (Fin 2) ⥤ ULift.{u} (Fin 1) :=
    (show Monotone (fun _ : ULift.{u} (Fin 2) ↦ ULift.up (0 : Fin 1)) from
      fun _ _ _ ↦ le_rfl).functor
  have adj₀ : F₀ ⊣ G₀ := Adjunction.mkOfHomEquiv
    { homEquiv := fun x y ↦
        { toFun := fun _ ↦ homOfLE (show x ≤ G₀.obj y from
            show x.down ≤ (0 : Fin 1) from Fin.le_zero_iff.2 (Fin.eq_zero x.down))
          invFun := fun _ ↦ homOfLE (show F₀.obj x ≤ y from
            show (0 : Fin 2) ≤ y.down from Fin.zero_le _)
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ } }
  have hΔ : IsQuasicategoryLeftAdjoint (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
    refine (isQuasicategoryLeftAdjoint_nerveMap adj₀).of_endpointIso
      (SSet.stdSimplex.isoNerve 0) (SSet.stdSimplex.isoNerve 1) ?_ ?_
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply nerve.ext_of_isThin; funext i; apply ULift.ext
      change (0 : Fin 2) = (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x.down.toOrderHom i)
      rw [Fin.eq_zero (x.down.toOrderHom i)]; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply nerve.ext_of_isThin; funext i; apply ULift.ext; exact Fin.eq_zero _
  let X : ULift.{u} Bool → SSet.{u} := fun b ↦ if b.down then C else (Δ[0] : SSet.{u})
  let Y : ULift.{u} Bool → SSet.{u} := fun b ↦ if b.down then C else (Δ[1] : SSet.{u})
  let f : ∀ b, X b ⟶ Y b := fun b ↦ match b with
    | ⟨true⟩ => 𝟙 C
    | ⟨false⟩ => stdSimplex.δ (1 : Fin 2)
  let g : ∀ b, Y b ⟶ X b := fun b ↦ match b with
    | ⟨true⟩ => 𝟙 C
    | ⟨false⟩ => stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  have hfg : ∀ b, IsQuasicategoryLeftAdjoint (f b) (g b) := by
    rintro ⟨b⟩
    cases b
    · exact hΔ
    · change IsQuasicategoryLeftAdjoint (𝟙 C) (𝟙 C)
      exact isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Category.comp_id]; exact .refl _) (by rw [Category.comp_id]; exact .refl _)
  let eX : C ≅ ∏ᶜ X :=
    { hom := Pi.lift fun b ↦ match b with
        | ⟨true⟩ => 𝟙 C
        | ⟨false⟩ => stdSimplex.isTerminalObj₀.from C
      inv := Pi.π X (ULift.up true)
      hom_inv_id := Pi.lift_comp_π _ (ULift.up true)
      inv_hom_id := by
        apply Pi.hom_ext; rintro ⟨b⟩; cases b
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, Pi.lift_comp_π, Category.comp_id, Category.id_comp] }
  let eY : C ⊗ (Δ[1] : SSet.{u}) ≅ ∏ᶜ Y :=
    { hom := Pi.lift fun b ↦ match b with
        | ⟨true⟩ => fst C (Δ[1] : SSet.{u})
        | ⟨false⟩ => snd C (Δ[1] : SSet.{u})
      inv := lift (Pi.π Y (ULift.up true)) (Pi.π Y (ULift.up false))
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by
        apply Pi.hom_ext; rintro ⟨b⟩; cases b
        · rw [Category.assoc, Pi.lift_comp_π]; dsimp only [Y]; simp
        · rw [Category.assoc, Pi.lift_comp_π]; dsimp only [Y]; simp }
  let : (C ⊗ (Δ[1] : SSet.{u})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd C (Δ[1] : SSet.{u}))
  refine (isQuasicategoryLeftAdjoint_piMap hfg).of_endpointIso eX eY ?_ ?_
  · apply Pi.hom_ext; rintro ⟨b⟩; cases b
    · rw [Category.assoc, Limits.Pi.map_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
      change stdSimplex.isTerminalObj₀.from C ≫ stdSimplex.δ (1 : Fin 2) =
        coherentCylinderEndpoint C 0 ≫ snd C (Δ[1] : SSet.{u})
      rw [coherentCylinderEndpoint, CartesianMonoidalCategory.lift_snd, stdSimplex.δ_one_eq_const,
        SSet.comp_const]
    · rw [Category.assoc, Limits.Pi.map_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
      change 𝟙 C ≫ 𝟙 C = coherentCylinderEndpoint C 0 ≫ fst C (Δ[1] : SSet.{u})
      rw [coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst, Category.comp_id]
  · apply Pi.hom_ext; rintro ⟨b⟩; cases b
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, Limits.Pi.map_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]

private theorem coherentCylinderEndpoint_fst (K : SSet.{u}) (i : Fin 2) :
    coherentCylinderEndpoint K i ≫ fst K (Δ[1] : SSet.{u}) = 𝟙 K :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem actionHom_natural_cov {A B K : SSet.{u}} (g : A ⟶ B)
    (a : K ⟶ A.op) (β : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) {b₀ b₁ : K ⟶ A}
    (hb₀ : coherentCylinderEndpoint K 0 ≫ β = b₀) (hb₁ : coherentCylinderEndpoint K 1 ≫ β = b₁) :
    liftedCylinderHom (mappingSpaceDiagram (fst K (Δ[1] : SSet.{u}) ≫ a) β)
      (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← coherentCylinderEndpoint,
            hb₀])
      (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← coherentCylinderEndpoint,
            hb₁]) ≫
    actionHom g a b₁ =
    actionHom g a b₀ ≫
    liftedCylinderHom (mappingSpaceDiagram (fst K (Δ[1] : SSet.{u}) ≫ a ≫ opFunctor.map g) (β ≫ g))
      (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← coherentCylinderEndpoint,
            ← Category.assoc, hb₀])
      (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← coherentCylinderEndpoint,
            ← Category.assoc, hb₁]) := by
  let I := (Δ[1] : SSet.{u})
  let S : U.obj ((K ⊗ I) ⊗ I) ⟶ spaces.{u} :=
    nerveHomTransformation (realizationSingularFunctor g)
      (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
      ((fst K I ≫ a) ≫ oppositeNerveUnit A) (β ≫ realizationSingularNerveUnit A)
  refine liftedCylinderHom_square S
    (nerveHomTrans_source_diag g _ _)
    (by
      refine (nerveHomTrans_target_diag g _ _).trans ?_
      rw [Category.assoc])
    (by
      dsimp only [S]
      rw [nerveHomTransformation, map_nerveHomDiagram,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 0),
        ← Category.assoc (coherentCylinderEndpoint K 0),
        reassoc_of% coherentCylinderEndpoint_fst K 0,
        ← MonoidalCategory.comp_whiskerRight_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 0), hb₀]; rfl)
    (by
      dsimp only [S]
      rw [nerveHomTransformation, map_nerveHomDiagram,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 1),
        ← Category.assoc (coherentCylinderEndpoint K 1),
        reassoc_of% coherentCylinderEndpoint_fst K 1,
        ← MonoidalCategory.comp_whiskerRight_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 1), hb₁]; rfl)
    _ _ _ _ _ _ _ _

private theorem actionHom_natural_contra {A B K : SSet.{u}} (g : A ⟶ B)
    (α : K ⊗ (Δ[1] : SSet.{u}) ⟶ A.op) (b : K ⟶ A) {a₀ a₁ : K ⟶ A.op}
    (ha₀ : coherentCylinderEndpoint K 0 ≫ α = a₀) (ha₁ : coherentCylinderEndpoint K 1 ≫ α = a₁) :
    liftedCylinderHom (mappingSpaceDiagram α (fst K (Δ[1] : SSet.{u}) ≫ b))
      (by rw [map_mappingSpaceDiagram, ha₀, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
      (by rw [map_mappingSpaceDiagram, ha₁, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) ≫
    actionHom g a₁ b =
    actionHom g a₀ b ≫
    liftedCylinderHom (mappingSpaceDiagram (α ≫ opFunctor.map g) (fst K (Δ[1] : SSet.{u}) ≫ b ≫ g))
      (by rw [map_mappingSpaceDiagram, ← Category.assoc, ha₀, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
      (by rw [map_mappingSpaceDiagram, ← Category.assoc, ha₁, coherentCylinderEndpoint,
            CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) := by
  let I := (Δ[1] : SSet.{u})
  let S : U.obj ((K ⊗ I) ⊗ I) ⟶ spaces.{u} :=
    nerveHomTransformation (realizationSingularFunctor g)
      (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
      (α ≫ oppositeNerveUnit A) ((fst K I ≫ b) ≫ realizationSingularNerveUnit A)
  refine liftedCylinderHom_square S
    (nerveHomTrans_source_diag g _ _)
    (by
      refine (nerveHomTrans_target_diag g _ _).trans ?_
      rw [Category.assoc])
    (by
      dsimp only [S]
      rw [nerveHomTransformation, map_nerveHomDiagram,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 0),
        ← Category.assoc (coherentCylinderEndpoint K 0), ha₀,
        ← MonoidalCategory.comp_whiskerRight_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 0),
        reassoc_of% coherentCylinderEndpoint_fst K 0]; rfl)
    (by
      dsimp only [S]
      rw [nerveHomTransformation, map_nerveHomDiagram,
        CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 1),
        ← Category.assoc (coherentCylinderEndpoint K 1), ha₁,
        ← MonoidalCategory.comp_whiskerRight_assoc,
        ← Category.assoc (coherentCylinderEndpoint K 1),
        reassoc_of% coherentCylinderEndpoint_fst K 1]; rfl)
    _ _ _ _ _ _ _ _

private theorem cylinder_hom_exchange {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (β : C ⊗ (Δ[1] : SSet.{u}) ⟶ D) (a : K ⟶ C.op) (b : K ⟶ C) :
    let g₁ := coherentCylinderEndpoint C 0 ≫ β
    let g₀ := coherentCylinderEndpoint C 1 ≫ β
    actionHom g₁ a b ≫
    liftedCylinderHom
      (mappingSpaceDiagram (fst K (Δ[1] : SSet.{u}) ≫ a ≫ opFunctor.map g₁)
        ((b ▷ (Δ[1] : SSet.{u})) ≫ β))
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
            reassoc_of% endpoint_whisker b 0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
            reassoc_of% endpoint_whisker b 1]) =
    actionHom g₀ a b ≫
    liftedCylinderHom
      (mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder β)
        (fst K (Δ[1] : SSet.{u}) ≫ b ≫ g₀))
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0, oppositeReversedCylinder_zero,
            reassoc_of% coherentCylinderEndpoint_fst K 0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1, oppositeReversedCylinder_one,
            reassoc_of% coherentCylinderEndpoint_fst K 1]) := by
  intro g₁ g₀
  let I := (Δ[1] : SSet.{u})
  let i₀ := coherentCylinderEndpoint C 0
  let i₁ := coherentCylinderEndpoint C 1
  let p := fst C I
  have hi₀p : i₀ ≫ p = 𝟙 C := CartesianMonoidalCategory.lift_fst _ _
  have hi₁p : i₁ ≫ p = 𝟙 C := CartesianMonoidalCategory.lift_fst _ _
  -- Universal case `β = 𝟙 (C ⊗ Δ[1])`.
  have hUniv :
      actionHom i₀ a b ≫
      liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ a ≫ opFunctor.map i₀) (b ▷ I))
        (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
              endpoint_whisker b 0])
        (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
              endpoint_whisker b 1]) =
      actionHom i₁ a b ≫
      liftedCylinderHom
        (mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) (fst K I ≫ b ≫ i₁))
        (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0,
              oppositeReversedCylinder_zero, Category.comp_id,
              reassoc_of% coherentCylinderEndpoint_fst K 0])
        (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1,
              oppositeReversedCylinder_one, Category.comp_id,
              reassoc_of% coherentCylinderEndpoint_fst K 1]) := by
    let : (C ⊗ I).Quasicategory := SSet.quasicategory_of_innerFibration (snd C I)
    obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation i₀ p).1
      (isQuasicategoryLeftAdjoint_i₀_fst C)
    have hPath1 :
        (actionHom i₀ a b ≫
          liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ a ≫ opFunctor.map i₀) (b ▷ I))
            (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
                  endpoint_whisker b 0])
            (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
                  endpoint_whisker b 1])) ≫
        actionHom p (a ≫ opFunctor.map i₀) (b ≫ i₁) =
        eqToHom (by
          rw [Category.assoc, ← opFunctor.map_comp, hi₀p, opFunctor.map_id, Category.comp_id,
            Category.assoc, hi₁p, Category.comp_id]) := by
      rw [Category.assoc (actionHom i₀ a b), actionHom_natural_cov p (a ≫ opFunctor.map i₀) (b ▷ I)
        (endpoint_whisker b 0) (endpoint_whisker b 1), ← Category.assoc (actionHom i₀ a b),
        actionHom_comp i₀ p a b]
      have hEq : mappingSpaceDiagram (fst K I ≫ (a ≫ opFunctor.map i₀) ≫ opFunctor.map p)
          ((b ▷ I) ≫ p) = U.map (fst K I) ≫ mappingSpaceDiagram a b := by
        rw [map_mappingSpaceDiagram, Category.assoc a, ← opFunctor.map_comp, hi₀p,
          opFunctor.map_id, Category.comp_id, CartesianMonoidalCategory.whiskerRight_fst]
      have h0 : mappingSpaceDiagram ((a ≫ opFunctor.map i₀) ≫ opFunctor.map p) ((b ≫ i₀) ≫ p) =
          mappingSpaceDiagram a b := by
        rw [Category.assoc, ← opFunctor.map_comp, hi₀p, opFunctor.map_id, Category.comp_id,
          Category.assoc, hi₀p, Category.comp_id]
      have h1 : mappingSpaceDiagram ((a ≫ opFunctor.map i₀) ≫ opFunctor.map p) ((b ≫ i₁) ≫ p) =
          mappingSpaceDiagram a b := by
        rw [Category.assoc, ← opFunctor.map_comp, hi₀p, opFunctor.map_id, Category.comp_id,
          Category.assoc, hi₁p, Category.comp_id]
      rw [liftedCylinderHom_cast hEq h0 h1 _ _
        (by rw [← U.map_comp_assoc, coherentCylinderEndpoint_fst, U.map_id, Category.id_comp])
        (by rw [← U.map_comp_assoc, coherentCylinderEndpoint_fst, U.map_id, Category.id_comp]),
        liftedCylinderHom_const]
      have hActEq : ∀ {u v : C ⟶ C} (huv : u = v),
          actionHom u a b = actionHom v a b ≫ eqToHom (by rw [huv]) := by
        rintro u _ rfl; simp
      rw [hActEq hi₀p, actionHom_id]
      simp
    have hPath2 :
        (actionHom i₁ a b ≫
          liftedCylinderHom
            (mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) (fst K I ≫ b ≫ i₁))
            (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0,
                  oppositeReversedCylinder_zero, Category.comp_id,
                  reassoc_of% coherentCylinderEndpoint_fst K 0])
            (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1,
                  oppositeReversedCylinder_one, Category.comp_id,
                  reassoc_of% coherentCylinderEndpoint_fst K 1])) ≫
        actionHom p (a ≫ opFunctor.map i₀) (b ≫ i₁) =
        eqToHom (by
          rw [Category.assoc, ← opFunctor.map_comp, hi₀p, opFunctor.map_id, Category.comp_id,
            Category.assoc, hi₁p, Category.comp_id]) := by
      rw [Category.assoc (actionHom i₁ a b),
        actionHom_natural_contra p ((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) (b ≫ i₁)
        (by rw [reassoc_of% endpoint_whisker a 0, oppositeReversedCylinder_zero, Category.comp_id])
        (by rw [reassoc_of% endpoint_whisker a 1, oppositeReversedCylinder_one, Category.comp_id]),
        ← Category.assoc (actionHom i₁ a b), actionHom_comp i₁ p a b]
      have hOppP : oppositeReversedCylinder (𝟙 (C ⊗ I)) ≫ opFunctor.map p = fst C.op I := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨c, _⟩; rfl
      have hEq : mappingSpaceDiagram
          (((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) ≫ opFunctor.map p)
          (fst K I ≫ (b ≫ i₁) ≫ p) = U.map (fst K I) ≫ mappingSpaceDiagram a b := by
        rw [map_mappingSpaceDiagram, Category.assoc (a ▷ I), hOppP,
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc b, hi₁p, Category.comp_id]
      have h0 : mappingSpaceDiagram ((a ≫ opFunctor.map i₁) ≫ opFunctor.map p) ((b ≫ i₁) ≫ p) =
          mappingSpaceDiagram a b := by
        rw [Category.assoc, ← opFunctor.map_comp, hi₁p, opFunctor.map_id, Category.comp_id,
          Category.assoc, hi₁p, Category.comp_id]
      have h1 : mappingSpaceDiagram ((a ≫ opFunctor.map i₀) ≫ opFunctor.map p) ((b ≫ i₁) ≫ p) =
          mappingSpaceDiagram a b := by
        rw [Category.assoc, ← opFunctor.map_comp, hi₀p, opFunctor.map_id, Category.comp_id,
          Category.assoc, hi₁p, Category.comp_id]
      rw [liftedCylinderHom_cast hEq h0 h1 _ _
        (by rw [← U.map_comp_assoc, coherentCylinderEndpoint_fst, U.map_id, Category.id_comp])
        (by rw [← U.map_comp_assoc, coherentCylinderEndpoint_fst, U.map_id, Category.id_comp]),
        liftedCylinderHom_const]
      have hActEq : ∀ {u v : C ⟶ C} (huv : u = v),
          actionHom u a b = actionHom v a b ≫ eqToHom (by rw [huv]) := by
        rintro u _ rfl; simp
      rw [hActEq hi₁p, actionHom_id]
      simp
    have hUnitIso : IsIso (actionHom p (a ≫ opFunctor.map i₀) (b ≫ i₁) ≫
        unitPrecompHom η' a ((b ≫ i₁) ≫ p)) :=
      isIso_unitDiagramComp η' hη' a (b ≫ i₁)
    apply (cancel_mono (actionHom p (a ≫ opFunctor.map i₀) (b ≫ i₁) ≫
      unitPrecompHom η' a ((b ≫ i₁) ≫ p))).1
    rw [← Category.assoc (actionHom i₀ a b ≫ _), ← Category.assoc (actionHom i₁ a b ≫ _),
      hPath1, hPath2]
  -- Postcompose `hUniv` with `actionHom β (a ≫ opFunctor.map i₀) (b ≫ i₁)`.
  have h1 :
      (actionHom i₀ a b ≫
        liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ a ≫ opFunctor.map i₀) (b ▷ I))
          (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
                endpoint_whisker b 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
                endpoint_whisker b 1])) ≫
      actionHom β (a ≫ opFunctor.map i₀) (b ≫ i₁) =
      (actionHom g₁ a b ≫
        liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ a ≫ opFunctor.map g₁) ((b ▷ I) ≫ β))
          (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
                reassoc_of% endpoint_whisker b 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
                reassoc_of% endpoint_whisker b 1])) ≫
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]) := by
    rw [Category.assoc (actionHom i₀ a b), actionHom_natural_cov β (a ≫ opFunctor.map i₀) (b ▷ I)
      (endpoint_whisker b 0) (endpoint_whisker b 1), ← Category.assoc (actionHom i₀ a b),
      actionHom_comp i₀ β a b]
    have hL :
        liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ (a ≫ opFunctor.map i₀) ≫ opFunctor.map β)
          ((b ▷ I) ≫ β))
          (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
                CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← coherentCylinderEndpoint,
                ← Category.assoc, endpoint_whisker b 0])
          (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
                CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← coherentCylinderEndpoint,
                ← Category.assoc, endpoint_whisker b 1]) =
        eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]) ≫
        liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ a ≫ opFunctor.map g₁) ((b ▷ I) ≫ β))
          (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
                reassoc_of% endpoint_whisker b 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
                reassoc_of% endpoint_whisker b 1]) ≫
        eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]) := by
      have ha : (a ≫ opFunctor.map i₀) ≫ opFunctor.map β = a ≫ opFunctor.map g₁ := by
        rw [Category.assoc, ← opFunctor.map_comp]
      have hb0 : (b ≫ i₀) ≫ β = b ≫ g₁ := Category.assoc _ _ _
      have hb1 : (b ≫ i₁) ≫ β = b ≫ g₀ := Category.assoc _ _ _
      exact liftedCylinderHom_cast (by rw [ha]) (by rw [ha, hb0]) (by rw [ha, hb1]) _ _ _ _
    rw [hL]; simp [Category.assoc]; rfl
  have h2 :
      (actionHom i₁ a b ≫
        liftedCylinderHom
          (mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) (fst K I ≫ b ≫ i₁))
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0,
                oppositeReversedCylinder_zero, Category.comp_id,
                reassoc_of% coherentCylinderEndpoint_fst K 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1,
                oppositeReversedCylinder_one, Category.comp_id,
                reassoc_of% coherentCylinderEndpoint_fst K 1])) ≫
      actionHom β (a ≫ opFunctor.map i₀) (b ≫ i₁) =
      (actionHom g₀ a b ≫
        liftedCylinderHom
          (mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder β) (fst K I ≫ b ≫ g₀))
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0,
                oppositeReversedCylinder_zero, reassoc_of% coherentCylinderEndpoint_fst K 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1,
                oppositeReversedCylinder_one, reassoc_of% coherentCylinderEndpoint_fst K 1])) ≫
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]) := by
    rw [Category.assoc (actionHom i₁ a b), actionHom_natural_contra β
      ((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) (b ≫ i₁)
      (by rw [reassoc_of% endpoint_whisker a 0, oppositeReversedCylinder_zero, Category.comp_id])
      (by rw [reassoc_of% endpoint_whisker a 1, oppositeReversedCylinder_one, Category.comp_id]),
      ← Category.assoc (actionHom i₁ a b), actionHom_comp i₁ β a b]
    have hOppβ : oppositeReversedCylinder (𝟙 (C ⊗ I)) ≫ opFunctor.map β =
        oppositeReversedCylinder β := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl
    have hR :
        liftedCylinderHom (mappingSpaceDiagram
          (((a ▷ I) ≫ oppositeReversedCylinder (𝟙 (C ⊗ I))) ≫ opFunctor.map β)
          (fst K I ≫ (b ≫ i₁) ≫ β))
          (by rw [map_mappingSpaceDiagram, ← Category.assoc, reassoc_of% endpoint_whisker a 0,
                oppositeReversedCylinder_zero, Category.comp_id,
                reassoc_of% coherentCylinderEndpoint_fst K 0])
          (by rw [map_mappingSpaceDiagram, ← Category.assoc, reassoc_of% endpoint_whisker a 1,
                oppositeReversedCylinder_one, Category.comp_id,
                reassoc_of% coherentCylinderEndpoint_fst K 1]) =
        eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]) ≫
        liftedCylinderHom
          (mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder β) (fst K I ≫ b ≫ g₀))
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 0,
                oppositeReversedCylinder_zero, reassoc_of% coherentCylinderEndpoint_fst K 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a 1,
                oppositeReversedCylinder_one, reassoc_of% coherentCylinderEndpoint_fst K 1]) ≫
        eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]) := by
      have ha0 : (a ≫ opFunctor.map i₁) ≫ opFunctor.map β = a ≫ opFunctor.map g₀ := by
        rw [Category.assoc, ← opFunctor.map_comp]
      have ha1 : (a ≫ opFunctor.map i₀) ≫ opFunctor.map β = a ≫ opFunctor.map g₁ := by
        rw [Category.assoc, ← opFunctor.map_comp]
      have hb1 : (b ≫ i₁) ≫ β = b ≫ g₀ := Category.assoc _ _ _
      exact liftedCylinderHom_cast (by rw [Category.assoc (a ▷ I), hOppβ, hb1])
        (by rw [ha0, hb1]) (by rw [ha1, hb1]) _ _ _ _
    rw [hR]; simp [Category.assoc]; rfl
  have hEq := h1.symm.trans ((congrArg (· ≫ actionHom β (a ≫ opFunctor.map i₀) (b ≫ i₁)) hUniv).trans h2)
  exact (cancel_mono (eqToHom (by rw [Category.assoc, ← opFunctor.map_comp, Category.assoc]))).1 hEq

/-! #### 5.5 Moving-unit mate-square naturality along every 1-simplex of `Paired D C` -/

private theorem unitSquare_triangle {D K : SSet.{u}}
    (W : (D ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ D)
    {h₀ h₁ hTop : D ⊗ (Δ[1] : SSet.{u}) ⟶ D}
    {f₀ f₁ : D ⟶ D}
    (hBot : coherentCylinderEndpoint (D ⊗ (Δ[1] : SSet.{u})) 0 ≫ W = fst D (Δ[1] : SSet.{u}))
    (hTop_eq : coherentCylinderEndpoint (D ⊗ (Δ[1] : SSet.{u})) 1 ≫ W = hTop)
    (hLeft_eq : (coherentCylinderEndpoint D 0 ▷ (Δ[1] : SSet.{u})) ≫ W = h₀)
    (hRight_eq : (coherentCylinderEndpoint D 1 ▷ (Δ[1] : SSet.{u})) ≫ W = h₁)
    (hf₀ : coherentCylinderEndpoint D 0 ≫ hTop = f₀)
    (hf₁ : coherentCylinderEndpoint D 1 ≫ hTop = f₁)
    (h₀0 : coherentCylinderEndpoint D 0 ≫ h₀ = 𝟙 D)
    (h₀1 : coherentCylinderEndpoint D 1 ≫ h₀ = f₀)
    (h₁0 : coherentCylinderEndpoint D 0 ≫ h₁ = 𝟙 D)
    (h₁1 : coherentCylinderEndpoint D 1 ≫ h₁ = f₁)
    (a : K ⟶ D.op) (b : K ⟶ D) :
    liftedCylinderHom
      (mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder hTop)
        (fst K (Δ[1] : SSet.{u}) ≫ b))
      (revCyl_zero hTop hf₁ a b) (revCyl_one hTop hf₀ a b) ≫
    liftedCylinderHom
      (mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder h₀)
        (fst K (Δ[1] : SSet.{u}) ≫ b))
      (revCyl_zero h₀ h₀1 a b) (revCyl_one_id h₀ h₀0 a b) =
    liftedCylinderHom
      (mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u})) ≫ oppositeReversedCylinder h₁)
        (fst K (Δ[1] : SSet.{u}) ≫ b))
      (revCyl_zero h₁ h₁1 a b) (revCyl_one_id h₁ h₁0 a b) := by
  let I := (Δ[1] : SSet.{u})
  let rev : I ⟶ I.op := (stdSimplex.opIso ⦋1⦌).inv
  let Wrev : (D.op ⊗ I) ⊗ I ⟶ D.op :=
    ((D.op ◁ rev) ▷ I) ≫ ((D.op ⊗ I.op) ◁ rev) ≫ opFunctor.map W
  let S : U.obj ((K ⊗ I) ⊗ I) ⟶ spaces.{u} :=
    mappingSpaceDiagram (((a ▷ I) ▷ I) ≫ Wrev) (fst (K ⊗ I) I ≫ fst K I ≫ b)
  have hRev0 : coherentCylinderEndpoint (D.op ⊗ I) 0 ≫ Wrev = oppositeReversedCylinder hTop := by
    rw [← hTop_eq, oppositeReversedCylinder, Functor.map_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩
    change (opFunctor.map W).app d _ = (opFunctor.map W).app d _
    congr 1
  have hRev1 : coherentCylinderEndpoint (D.op ⊗ I) 1 ≫ Wrev = fst D.op I := by
    have h1 : coherentCylinderEndpoint (D.op ⊗ I) 1 ≫ Wrev =
        (D.op ◁ rev) ≫ opFunctor.map (coherentCylinderEndpoint (D ⊗ I) 0 ≫ W) := by
      rw [Functor.map_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩
      change (opFunctor.map W).app d _ = (opFunctor.map W).app d _
      congr 1
    rw [h1, hBot]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; rfl
  have hRevL : (coherentCylinderEndpoint D.op 0 ▷ I) ≫ Wrev = oppositeReversedCylinder h₁ := by
    rw [← hRight_eq, oppositeReversedCylinder, Functor.map_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, t⟩
    change (opFunctor.map W).app d _ = (opFunctor.map W).app d _
    congr 1
  have hRevR : (coherentCylinderEndpoint D.op 1 ▷ I) ≫ Wrev = oppositeReversedCylinder h₀ := by
    rw [← hLeft_eq, oppositeReversedCylinder, Functor.map_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, t⟩
    change (opFunctor.map W).app d _ = (opFunctor.map W).app d _
    congr 1
  have hSq := liftedCylinderHom_square S
    (hBot := mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder hTop) (fst K I ≫ b))
    (hTop := U.map (fst K I) ≫ mappingSpaceDiagram a b)
    (hLeft := mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder h₁) (fst K I ≫ b))
    (hRight := mappingSpaceDiagram ((a ▷ I) ≫ oppositeReversedCylinder h₀) (fst K I ≫ b))
    (by
      rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a ▷ I) 0, hRev0,
        coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
    (by
      rw [map_mappingSpaceDiagram, map_mappingSpaceDiagram,
        reassoc_of% endpoint_whisker (a ▷ I) 1, hRev1,
        CartesianMonoidalCategory.whiskerRight_fst, coherentCylinderEndpoint,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
    (by
      rw [map_mappingSpaceDiagram, ← MonoidalCategory.comp_whiskerRight_assoc,
        endpoint_whisker a 0, MonoidalCategory.comp_whiskerRight_assoc, hRevL,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, coherentCylinderEndpoint,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
    (by
      rw [map_mappingSpaceDiagram, ← MonoidalCategory.comp_whiskerRight_assoc,
        endpoint_whisker a 1, MonoidalCategory.comp_whiskerRight_assoc, hRevR,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, coherentCylinderEndpoint,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
    (revCyl_zero hTop hf₁ a b) (revCyl_one hTop hf₀ a b)
    (by rw [← U.map_comp_assoc, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst,
          U.map_id, Category.id_comp])
    (by rw [← U.map_comp_assoc, coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst,
          U.map_id, Category.id_comp])
    (revCyl_zero h₁ h₁1 a b) (revCyl_one_id h₁ h₁0 a b)
    (revCyl_zero h₀ h₀1 a b) (revCyl_one_id h₀ h₀0 a b)
  exact hSq.trans (by rw [liftedCylinderHom_const, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
private theorem leftAt_vertex_eq {C D : SSet.{u}} [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋0⦌) :
    AdjointFunctorCategories.leftAt p.val.left (𝟙 (Δ[0] : SSet.{u})) =
      functorSimplicialSetVertexEquiv D C
        ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) p).val := by
  change lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D ≫ 𝟙 (Δ[0] : SSet.{u})) ≫
      uncurry (p.val.left ≫ (AdjointFunctorCategories.FunLeft D C).ι) = _
  have hcomp : p.val.left ≫ (AdjointFunctorCategories.FunLeft D C).ι =
      SSet.yonedaEquiv.symm
        ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) p).val := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← AdjointFunctorCategories.leftEndpoint_app_yoneda p,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  rw [Category.comp_id, hcomp]
  exact (functorSimplicialSetVertexEquiv_apply _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightAt_vertex_eq {C D : SSet.{u}} [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋0⦌) :
    AdjointFunctorCategories.rightAt p.val.right (𝟙 (Δ[0] : SSet.{u})) =
      functorSimplicialSetVertexEquiv C D
        (((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) p)))).val := by
  let r₀ : (AdjointFunctorCategories.FunRight C D : SSet.{u}) _⦋0⦌ :=
    (opFunctorCompOpFunctorIso.hom.app
      (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) p))
  have hr : AdjointFunctorCategories.opPoint ≫ opFunctor.map p.val.right ≫
      opFunctorCompOpFunctorIso.hom.app (AdjointFunctorCategories.FunRight C D : SSet.{u}) ≫
      (AdjointFunctorCategories.FunRight C D).ι = SSet.yonedaEquiv.symm r₀.val := by
    rw [SSet.yonedaEquiv_symm_zero]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
    have h0 : p.val.right = SSet.yonedaEquiv.symm
        ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) p) :=
      (AdjointFunctorCategories.rightEndpoint_app_yoneda p).symm
    change ((AdjointFunctorCategories.FunRight C D).ι.app d
      ((opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app d
          (SSet.opObjEquiv.symm (p.val.right.app d (SSet.opObjEquiv
            (AdjointFunctorCategories.opPoint.app d _)))))) =
      (functorSimplicialSet C D).map _ r₀.val
    rw [h0, SSet.yonedaEquiv_symm_zero]; rfl
  change lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ AdjointFunctorCategories.opPoint ≫
      opFunctor.map (𝟙 (Δ[0] : SSet.{u}))) ≫
      uncurry (opFunctor.map p.val.right ≫
        opFunctorCompOpFunctorIso.hom.app (AdjointFunctorCategories.FunRight C D : SSet.{u}) ≫
        (AdjointFunctorCategories.FunRight C D).ι) = _
  rw [opFunctor.map_id, Category.comp_id]
  have h1 : lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ AdjointFunctorCategories.opPoint) =
      lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ (C ◁ AdjointFunctorCategories.opPoint) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, Category.assoc, ← uncurry_natural_left, hr]
  exact (functorSimplicialSetVertexEquiv_apply _).symm

private theorem pairedVertex_unit_isUnit {C D : SSet.{u}} [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋0⦌) :
    (p.val.unit (𝟙 (Δ[0] : SSet.{u}))).IsUnit := by
  obtain ⟨η, hηeq, hη⟩ := p.property (𝟙 (Δ[0] : SSet.{u}))
  have heq : η = p.val.unit (𝟙 (Δ[0] : SSet.{u})) :=
    SSet.RelativeMorphism.Homotopy.ext hηeq
  exact heq ▸ hη

private def pairedVertexAmbientIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋0⦌) :
    SSet.HomotopyCategory.mk
      ((leftAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) p)))).val ≅
    SSet.HomotopyCategory.mk
      ((rightAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) p))))).val := by
  let K := C ⊗ D.op
  let a₀ : K ⟶ D.op := snd C D.op
  let b₀ : K ⟶ C := fst C D.op
  let f := AdjointFunctorCategories.leftAt p.val.left (𝟙 (Δ[0] : SSet.{u}))
  let g := AdjointFunctorCategories.rightAt p.val.right (𝟙 (Δ[0] : SSet.{u}))
  let η := p.val.unit (𝟙 (Δ[0] : SSet.{u}))
  have hη : η.IsUnit := pairedVertex_unit_isUnit p
  have hIso := isIso_unitDiagramComp η hη a₀ b₀
  let eDiag := @asIso _ _ _ _ _ hIso
  have hL : ((leftAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) p)))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram (a₀ ≫ opFunctor.map f) b₀) := by
    apply (Equiv.eq_symm_apply _).2
    refine (leftAdjointPairing_vertex _).trans ?_
    simp only [Equiv.apply_symm_apply, ← leftAt_vertex_eq p]; rfl
  have hR : ((rightAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) p))))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram a₀ (b₀ ≫ g)) := by
    apply (Equiv.eq_symm_apply _).2
    refine (rightAdjointPairing_vertex _).trans ?_
    simp only [← rightAt_vertex_eq p]; rfl
  exact eqToIso (congrArg SSet.HomotopyCategory.mk hL) ≪≫ eDiag ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk hR.symm)

private def uliftIntervalIso : (Δ[1] : SSet.{u + 1}) ≅ U.obj (Δ[1] : SSet.{u}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (ULift.up x.down)
      invFun := fun x ↦ ULift.up x.down.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private def pairedOpEdge {C D : SSet.{u}} [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    Edge (X := U.obj (AdjointFunctorCategories.Paired D C).op)
      (ULift.up (SSet.opObjEquiv.symm ((AdjointFunctorCategories.Paired D C).δ 0 p)))
      (ULift.up (SSet.opObjEquiv.symm ((AdjointFunctorCategories.Paired D C).δ 1 p))) :=
  Edge.mk (X := U.obj (AdjointFunctorCategories.Paired D C).op)
    (ULift.up (SSet.opObjEquiv.symm p))
    (congrArg ULift.up (by
      change (AdjointFunctorCategories.Paired D C).op.δ (1 : Fin 2) (SSet.opObjEquiv.symm p) = _
      rw [SSet.op_δ]; rfl))
    (congrArg ULift.up (by
      change (AdjointFunctorCategories.Paired D C).op.δ (0 : Fin 2) (SSet.opObjEquiv.symm p) = _
      rw [SSet.op_δ]; rfl))

set_option backward.isDefEq.respectTransparency false in
private theorem edge_map_family {A K T : SSet.{u}}
    (a : K ⊗ T ⟶ A.op) (b : K ⊗ T ⟶ A) (e : (Δ[1] : SSet.{u}) ⟶ T)
    (t₀ t₁ : T _⦋0⦌)
    (ht₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t₀)
    (ht₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t₁)
    (h₀ : U.map (coherentCylinderEndpoint K 0) ≫ mappingSpaceDiagram ((K ◁ e) ≫ a) ((K ◁ e) ≫ b) =
      functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}
        ((mappingSpaceFamily a b).app (op ⦋0⦌) (ULift.up t₀)))
    (h₁ : U.map (coherentCylinderEndpoint K 1) ≫ mappingSpaceDiagram ((K ◁ e) ≫ a) ((K ◁ e) ≫ b) =
      functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}
        ((mappingSpaceFamily a b).app (op ⦋0⦌) (ULift.up t₁))) :
    SSet.HomotopyCategory.homMk
      (Edge.mk (X := functorSimplicialSet (U.obj K) spaces.{u})
        (SSet.yonedaEquiv (uliftIntervalIso.hom ≫ U.map e ≫ mappingSpaceFamily a b))
        (by
          have hnat := SSet.yonedaEquiv_naturality (X := functorSimplicialSet (U.obj K) spaces.{u})
            (SimplexCategory.δ (1 : Fin 2)) (uliftIntervalIso.hom ≫ U.map e ≫ mappingSpaceFamily a b)
          refine hnat.trans ?_
          rw [SSet.yonedaEquiv_comp]
          have hpt : uliftIntervalIso.hom.app (op ⦋0⦌)
              (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))) =
              ULift.up (stdSimplex.obj₀Equiv.symm 0) := by
            apply ULift.ext; apply (stdSimplex.obj₀Equiv (n := 1)).injective; rfl
          rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, hpt]
          exact congrArg (fun t ↦ (mappingSpaceFamily a b).app (op ⦋0⦌) (ULift.up t)) ht₀)
        (by
          have hnat := SSet.yonedaEquiv_naturality (X := functorSimplicialSet (U.obj K) spaces.{u})
            (SimplexCategory.δ (0 : Fin 2)) (uliftIntervalIso.hom ≫ U.map e ≫ mappingSpaceFamily a b)
          refine hnat.trans ?_
          rw [SSet.yonedaEquiv_comp]
          have hpt : uliftIntervalIso.hom.app (op ⦋0⦌)
              (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))) =
              ULift.up (stdSimplex.obj₀Equiv.symm 1) := by
            apply ULift.ext; apply (stdSimplex.obj₀Equiv (n := 1)).injective; rfl
          rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, hpt]
          exact congrArg (fun t ↦ (mappingSpaceFamily a b).app (op ⦋0⦌) (ULift.up t)) ht₁)) =
    eqToHom (congrArg SSet.HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm) ≫
    liftedCylinderHom (mappingSpaceDiagram ((K ◁ e) ≫ a) ((K ◁ e) ≫ b)) h₀ h₁ ≫
    eqToHom (congrArg SSet.HomotopyCategory.mk (Equiv.symm_apply_apply _ _)) := by
  have heq :
      ∀ {x y x' y' : (functorSimplicialSet (U.obj K) spaces.{u}) _⦋0⦌}
        (hx : x = x') (hy : y = y') (e₁ : Edge x y) (e₂ : Edge x' y'),
        e₁.edge = e₂.edge →
        SSet.HomotopyCategory.homMk e₁ =
          eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫
          SSet.HomotopyCategory.homMk e₂ ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm) := by
    rintro x y _ _ rfl rfl e₁ e₂ h; rw [Edge.ext h]; simp
  refine heq (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm _ _ ?_
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (uliftIntervalIso.hom ≫ U.map e ≫ mappingSpaceFamily a b)) =
    SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (curry ((liftedCylinderIso K).inv ≫
        mappingSpaceDiagram ((K ◁ e) ≫ a) ((K ◁ e) ≫ b))))
  refine (Equiv.symm_apply_apply _ _).trans (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm)
  apply uncurry_injective
  rw [uncurry_curry, map_mappingSpaceFamily, mappingSpaceFamily_eq, uncurry_natural_left,
    uncurry_curry, ← Category.assoc, printedYonedaMap_eq_mappingSpaceDiagram,
    map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd]
  refine congrArg (· ≫ mappingSpaceDiagram ((K ◁ e) ≫ a) ((K ◁ e) ≫ b)) ?_
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, s⟩
  exact liftedProduct_apply k (uliftIntervalIso.hom.app d s)

set_option backward.isDefEq.respectTransparency false in
private theorem pairedVertex_hLHS {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    let y : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 1 p
    let x : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 0 p
    let I := (Δ[1] : SSet.{u})
    let K := C ⊗ D.op
    let a₀ : K ⟶ D.op := snd C D.op
    let b₀ : K ⟶ C := fst C D.op
    let f₀ := AdjointFunctorCategories.leftAt y.val.left (𝟙 (Δ[0] : SSet.{u}))
    let g₀ := AdjointFunctorCategories.rightAt y.val.right (𝟙 (Δ[0] : SSet.{u}))
    let f₁ := AdjointFunctorCategories.leftAt x.val.left (𝟙 (Δ[0] : SSet.{u}))
    let η₀ := y.val.unit (𝟙 (Δ[0] : SSet.{u}))
    let α : D ⊗ I ⟶ C := AdjointFunctorCategories.leftFamily p.val.left
    let U₁ := AdjointFunctorCategories.unitSquare p.val AdjointFunctorCategories.fromFirstIdentity
    let η₀₁_h : D ⊗ I ⟶ D := (coherentCylinderEndpoint D 1 ▷ I) ≫ U₁
    (hα0 : coherentCylinderEndpoint D 0 ≫ α = f₀) →
    (hα1 : coherentCylinderEndpoint D 1 ≫ α = f₁) →
    (hη₀₁_0 : coherentCylinderEndpoint D 0 ≫ η₀₁_h = 𝟙 D) →
    (hη₀₁_1 : coherentCylinderEndpoint D 1 ≫ η₀₁_h = f₁ ≫ g₀) →
    liftedCylinderHom
      (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder α) (fst K I ≫ b₀))
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 0,
            oppositeReversedCylinder_zero, hα1, reassoc_of% coherentCylinderEndpoint_fst K 0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 1,
            oppositeReversedCylinder_one, hα0, reassoc_of% coherentCylinderEndpoint_fst K 1]) ≫
    (actionHom g₀ (a₀ ≫ opFunctor.map f₀) b₀ ≫ unitPrecompHom η₀ a₀ (b₀ ≫ g₀)) =
    actionHom g₀ (a₀ ≫ opFunctor.map f₁) b₀ ≫
    eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) ≫
    liftedCylinderHom
      (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₀₁_h) (fst K I ≫ b₀ ≫ g₀))
      (revCyl_zero η₀₁_h hη₀₁_1 a₀ (b₀ ≫ g₀)) (revCyl_one_id η₀₁_h hη₀₁_0 a₀ (b₀ ≫ g₀)) := by
  intro y x I K a₀ b₀ f₀ g₀ f₁ η₀ α U₁ η₀₁_h hα0 hα1 hη₀₁_0 hη₀₁_1
  have hU₁_bot : coherentCylinderEndpoint (D ⊗ I) 0 ≫ U₁ = fst D I := by
    change IntervalCorrespondence.intervalFace (D ⊗ I) 0 ≫
      ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ▷ I) ≫ p.val.unitFamily.h = _
    rw [← Category.assoc, AdjointFunctorCategories.intervalFace_whiskerRight, Category.assoc]
    exact (congrArg ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ≫ ·)
      p.val.unitFamily.h₀).trans (CartesianMonoidalCategory.whiskerLeft_fst _ _)
  have hU₁_top : coherentCylinderEndpoint (D ⊗ I) 1 ≫ U₁ = α ≫ g₀ := by
    change IntervalCorrespondence.intervalFace (D ⊗ I) 1 ≫
      ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ▷ I) ≫ p.val.unitFamily.h = _
    rw [← Category.assoc, AdjointFunctorCategories.intervalFace_whiskerRight, Category.assoc]
    refine (congrArg ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ≫ ·)
      p.val.unitFamily.h₁).trans ?_
    unfold AdjointFunctorCategories.composite
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← MonoidalCategory.whiskerLeft_comp_assoc,
      AdjointFunctorCategories.fromFirstIdentity_projects.2, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      AdjointFunctorCategories.fromFirstIdentity_projects.1]
    have hg0 : g₀ = AdjointFunctorCategories.atPoint C (AdjointFunctorCategories.opPoint ≫
        opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
        AdjointFunctorCategories.rightFamily p.val.right := by
      have h := AdjointFunctorCategories.rightAt_comp p.val.right (stdSimplex.δ (1 : Fin 2)) (𝟙 _)
      rw [Category.id_comp] at h; exact h
    rw [hg0, ← Category.assoc, Category.assoc (snd D I)]
    have hEq1 : lift (AdjointFunctorCategories.leftFamily p.val.left)
          (snd D I ≫ (stdSimplex.opIso ⦋1⦌).inv ≫
            opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm 0))) =
        α ≫ AdjointFunctorCategories.atPoint C (AdjointFunctorCategories.opPoint ≫
          opFunctor.map (stdSimplex.δ (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [AdjointFunctorCategories.atPoint, α]
      · simp only [AdjointFunctorCategories.atPoint, CartesianMonoidalCategory.lift_snd,
          Category.assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨dd, ii⟩
        apply SSet.opObjEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; rfl
    rw [hEq1, Category.assoc]
  have hU₁_left : (coherentCylinderEndpoint D 0 ▷ I) ≫ U₁ = η₀.h := by
    have h0 := AdjointFunctorCategories.Families.unit_restrict_h p.val (stdSimplex.δ (1 : Fin 2)) (𝟙 _)
    rw [Category.id_comp] at h0
    refine Eq.trans ?_ h0.symm
    change (coherentCylinderEndpoint D 0 ▷ I) ≫
      ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ▷ I) ≫ p.val.unitFamily.h =
      (AdjointFunctorCategories.atPoint D (AdjointFunctorCategories.twistedPoint ≫
        AdjointFunctorCategories.Tmap (stdSimplex.δ (1 : Fin 2))) ▷ I) ≫ p.val.unitFamily.h
    rw [← MonoidalCategory.comp_whiskerRight_assoc]; congr 2
    have hleg : stdSimplex.δ (1 : Fin 2) ≫ AdjointFunctorCategories.fromFirstIdentity.{u} =
        AdjointFunctorCategories.twistedPoint ≫
          AdjointFunctorCategories.Tmap (stdSimplex.δ (1 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply SSet.opObjEquiv.injective
      apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective; decide
    apply CartesianMonoidalCategory.hom_ext
    · simp [coherentCylinderEndpoint, AdjointFunctorCategories.atPoint]
    · simp only [coherentCylinderEndpoint, AdjointFunctorCategories.atPoint,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_whiskerLeft]
      have h0const : SSet.const (X := D) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.isTerminalObj₀.from D ≫ stdSimplex.δ (1 : Fin 2) := by
        rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [h0const, Category.assoc, hleg]
  have hSqα := actionHom_natural_contra g₀ ((a₀ ▷ I) ≫ oppositeReversedCylinder α) b₀
    (by rw [reassoc_of% endpoint_whisker a₀ 0, oppositeReversedCylinder_zero, hα1])
    (by rw [reassoc_of% endpoint_whisker a₀ 1, oppositeReversedCylinder_one, hα0])
  have hOppα : oppositeReversedCylinder α ≫ opFunctor.map g₀ = oppositeReversedCylinder (α ≫ g₀) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨dd, ii⟩; rfl
  have hTri1 := unitSquare_triangle U₁ hU₁_bot hU₁_top hU₁_left rfl
    (by rw [← Category.assoc, hα0]) (by rw [← Category.assoc, hα1])
    η₀.h₀ η₀.h₁ hη₀₁_0 hη₀₁_1 a₀ (b₀ ≫ g₀)
  rw [← Category.assoc, hSqα, Category.assoc]
  refine congrArg (actionHom g₀ (a₀ ≫ opFunctor.map f₁) b₀ ≫ ·) ?_
  have hC1 :
      liftedCylinderHom
        (mappingSpaceDiagram (((a₀ ▷ I) ≫ oppositeReversedCylinder α) ≫ opFunctor.map g₀)
          (fst K I ≫ b₀ ≫ g₀))
        (by rw [map_mappingSpaceDiagram, ← Category.assoc, reassoc_of% endpoint_whisker a₀ 0,
              oppositeReversedCylinder_zero, hα1, coherentCylinderEndpoint,
              CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
        (by rw [map_mappingSpaceDiagram, ← Category.assoc, reassoc_of% endpoint_whisker a₀ 1,
              oppositeReversedCylinder_one, hα0, coherentCylinderEndpoint,
              CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) =
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) ≫
      liftedCylinderHom
        (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder (α ≫ g₀)) (fst K I ≫ b₀ ≫ g₀))
        (revCyl_zero (α ≫ g₀) (by rw [← Category.assoc, hα1]) a₀ (b₀ ≫ g₀))
        (revCyl_one (α ≫ g₀) (by rw [← Category.assoc, hα0]) a₀ (b₀ ≫ g₀)) ≫
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) := by
    have h1 : (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₀ = a₀ ≫ opFunctor.map (f₁ ≫ g₀) := by
      rw [Category.assoc, ← opFunctor.map_comp]
    have h0 : (a₀ ≫ opFunctor.map f₀) ≫ opFunctor.map g₀ = a₀ ≫ opFunctor.map (f₀ ≫ g₀) := by
      rw [Category.assoc, ← opFunctor.map_comp]
    exact liftedCylinderHom_cast (by rw [Category.assoc (a₀ ▷ I), hOppα])
      (by rw [h1]) (by rw [h0]) _ _ _ _
  have hC2 :
      unitPrecompHom η₀ a₀ (b₀ ≫ g₀) =
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) ≫
      liftedCylinderHom
        (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₀.h) (fst K I ≫ b₀ ≫ g₀))
        (revCyl_zero η₀.h η₀.h₁ a₀ (b₀ ≫ g₀)) (revCyl_one_id η₀.h η₀.h₀ a₀ (b₀ ≫ g₀)) := by
    have h0 : (a₀ ≫ opFunctor.map f₀) ≫ opFunctor.map g₀ = a₀ ≫ opFunctor.map (f₀ ≫ g₀) := by
      rw [Category.assoc, ← opFunctor.map_comp]
    unfold unitPrecompHom; cases h0; simp; rfl
  rw [hC1, hC2]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [hTri1]

set_option backward.isDefEq.respectTransparency false in
private theorem pairedVertex_hRHS {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    let y : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 1 p
    let x : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 0 p
    let I := (Δ[1] : SSet.{u})
    let K := C ⊗ D.op
    let a₀ : K ⟶ D.op := snd C D.op
    let b₀ : K ⟶ C := fst C D.op
    let g₀ := AdjointFunctorCategories.rightAt y.val.right (𝟙 (Δ[0] : SSet.{u}))
    let f₁ := AdjointFunctorCategories.leftAt x.val.left (𝟙 (Δ[0] : SSet.{u}))
    let g₁ := AdjointFunctorCategories.rightAt x.val.right (𝟙 (Δ[0] : SSet.{u}))
    let η₁ := x.val.unit (𝟙 (Δ[0] : SSet.{u}))
    let β : C ⊗ I ⟶ D := (C ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
      AdjointFunctorCategories.rightFamily p.val.right
    let U₁ := AdjointFunctorCategories.unitSquare p.val AdjointFunctorCategories.fromFirstIdentity
    let η₀₁_h : D ⊗ I ⟶ D := (coherentCylinderEndpoint D 1 ▷ I) ≫ U₁
    (hα1 : coherentCylinderEndpoint D 1 ≫ AdjointFunctorCategories.leftFamily p.val.left = f₁) →
    (hβ0 : coherentCylinderEndpoint C 0 ≫ β = g₁) →
    (hβ1 : coherentCylinderEndpoint C 1 ≫ β = g₀) →
    (hη₀₁_0 : coherentCylinderEndpoint D 0 ≫ η₀₁_h = 𝟙 D) →
    (hη₀₁_1 : coherentCylinderEndpoint D 1 ≫ η₀₁_h = f₁ ≫ g₀) →
    (actionHom g₁ (a₀ ≫ opFunctor.map f₁) b₀ ≫ unitPrecompHom η₁ a₀ (b₀ ≫ g₁)) ≫
    liftedCylinderHom (mappingSpaceDiagram (fst K I ≫ a₀) ((b₀ ▷ I) ≫ β))
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
            reassoc_of% endpoint_whisker b₀ 0, hβ0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
            reassoc_of% endpoint_whisker b₀ 1, hβ1]) =
    actionHom g₀ (a₀ ≫ opFunctor.map f₁) b₀ ≫
    eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) ≫
    liftedCylinderHom
      (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₀₁_h) (fst K I ≫ b₀ ≫ g₀))
      (revCyl_zero η₀₁_h hη₀₁_1 a₀ (b₀ ≫ g₀)) (revCyl_one_id η₀₁_h hη₀₁_0 a₀ (b₀ ≫ g₀)) := by
  intro y x I K a₀ b₀ g₀ f₁ g₁ η₁ β U₁ η₀₁_h hα1 hβ0 hβ1 hη₀₁_0 hη₀₁_1
  let U₂ := AdjointFunctorCategories.unitSquare p.val AdjointFunctorCategories.fromSecondIdentity
  have hU₁_U₂ : (coherentCylinderEndpoint D 1 ▷ I) ≫ U₂ = η₀₁_h := by
    have hag := AdjointFunctorCategories.unitSquares_agree p.val
    have hface : coherentCylinderEndpoint D 1 =
        ((ρ_ D).inv ≫ (D ◁ (stdSimplex.isTerminalObj₀.uniqueUpToIso
          CartesianMonoidalCategory.isTerminalTensorUnit).inv)) ≫
        (D ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [coherentCylinderEndpoint]
      · simp [coherentCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hfac1 : (coherentCylinderEndpoint D 1 ▷ I) ≫ U₁ =
        (((ρ_ D).inv ≫ (D ◁ (stdSimplex.isTerminalObj₀.uniqueUpToIso
          CartesianMonoidalCategory.isTerminalTensorUnit).inv)) ▷ I) ≫
        ((D ◁ stdSimplex.δ (0 : Fin 2)) ▷ I) ≫ U₁ := by
      rw [← MonoidalCategory.comp_whiskerRight_assoc, ← hface]
    have hfac2 : (coherentCylinderEndpoint D 1 ▷ I) ≫ U₂ =
        (((ρ_ D).inv ≫ (D ◁ (stdSimplex.isTerminalObj₀.uniqueUpToIso
          CartesianMonoidalCategory.isTerminalTensorUnit).inv)) ▷ I) ≫
        ((D ◁ stdSimplex.δ (0 : Fin 2)) ▷ I) ≫ U₂ := by
      rw [← MonoidalCategory.comp_whiskerRight_assoc, ← hface]
    rw [hfac2, ← hag, ← hfac1]
  have hU₂_bot : coherentCylinderEndpoint (D ⊗ I) 0 ≫ U₂ = fst D I := by
    change IntervalCorrespondence.intervalFace (D ⊗ I) 0 ≫
      ((D ◁ AdjointFunctorCategories.fromSecondIdentity) ▷ I) ≫ p.val.unitFamily.h = _
    rw [← Category.assoc, AdjointFunctorCategories.intervalFace_whiskerRight, Category.assoc]
    exact (congrArg ((D ◁ AdjointFunctorCategories.fromSecondIdentity) ≫ ·)
      p.val.unitFamily.h₀).trans (CartesianMonoidalCategory.whiskerLeft_fst _ _)
  have hU₂_top : coherentCylinderEndpoint (D ⊗ I) 1 ≫ U₂ = (f₁ ▷ I) ≫ β := by
    change IntervalCorrespondence.intervalFace (D ⊗ I) 1 ≫
      ((D ◁ AdjointFunctorCategories.fromSecondIdentity) ▷ I) ≫ p.val.unitFamily.h = _
    rw [← Category.assoc, AdjointFunctorCategories.intervalFace_whiskerRight, Category.assoc]
    refine (congrArg ((D ◁ AdjointFunctorCategories.fromSecondIdentity) ≫ ·)
      p.val.unitFamily.h₁).trans ?_
    unfold AdjointFunctorCategories.composite
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← MonoidalCategory.whiskerLeft_comp_assoc,
      AdjointFunctorCategories.fromSecondIdentity_projects.2,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      AdjointFunctorCategories.fromSecondIdentity_projects.1]
    dsimp only [β]
    rw [← Category.assoc]
    have hEq2 : lift ((D ◁ SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            AdjointFunctorCategories.leftFamily p.val.left)
          (snd D I ≫ (stdSimplex.opIso ⦋1⦌).inv) =
        (f₁ ▷ I) ≫ (C ◁ (stdSimplex.opIso ⦋1⦌).inv) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerRight_fst]
        rw [← hα1, ← Category.assoc]
        have hEq2' : D ◁ SSet.const (stdSimplex.obj₀Equiv.symm 1) =
            fst D I ≫ coherentCylinderEndpoint D 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [coherentCylinderEndpoint]
          · simp [coherentCylinderEndpoint, SSet.comp_const]
        exact congrArg (· ≫ AdjointFunctorCategories.leftFamily p.val.left) hEq2'
      · simp [CartesianMonoidalCategory.lift_snd]
    rw [hEq2]
  have hU₂_left : (coherentCylinderEndpoint D 0 ▷ I) ≫ U₂ = η₁.h := by
    have h1 := AdjointFunctorCategories.Families.unit_restrict_h p.val (stdSimplex.δ (0 : Fin 2)) (𝟙 _)
    rw [Category.id_comp] at h1
    refine Eq.trans ?_ h1.symm
    change (coherentCylinderEndpoint D 0 ▷ I) ≫
      ((D ◁ AdjointFunctorCategories.fromSecondIdentity) ▷ I) ≫ p.val.unitFamily.h =
      (AdjointFunctorCategories.atPoint D (AdjointFunctorCategories.twistedPoint ≫
        AdjointFunctorCategories.Tmap (stdSimplex.δ (0 : Fin 2))) ▷ I) ≫ p.val.unitFamily.h
    rw [← MonoidalCategory.comp_whiskerRight_assoc]; congr 2
    have hleg : stdSimplex.δ (1 : Fin 2) ≫ AdjointFunctorCategories.fromSecondIdentity.{u} =
        AdjointFunctorCategories.twistedPoint ≫
          AdjointFunctorCategories.Tmap (stdSimplex.δ (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply SSet.opObjEquiv.injective
      apply (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).injective; decide
    apply CartesianMonoidalCategory.hom_ext
    · simp [coherentCylinderEndpoint, AdjointFunctorCategories.atPoint]
    · simp only [coherentCylinderEndpoint, AdjointFunctorCategories.atPoint,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_whiskerLeft]
      have h0const : SSet.const (X := D) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.isTerminalObj₀.from D ≫ stdSimplex.δ (1 : Fin 2) := by
        rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [h0const, Category.assoc, hleg]
  have hη1_0 : coherentCylinderEndpoint D 0 ≫ η₁.h = 𝟙 D := η₁.h₀
  have hη1_1 : coherentCylinderEndpoint D 1 ≫ η₁.h = f₁ ≫ g₁ := η₁.h₁
  let Sβ : U.obj ((K ⊗ I) ⊗ I) ⟶ spaces.{u} :=
    mappingSpaceDiagram
      (fst (K ⊗ I) I ≫ (a₀ ▷ I) ≫ oppositeReversedCylinder η₁.h)
      (lift (fst (K ⊗ I) I ≫ fst K I ≫ b₀) (snd (K ⊗ I) I) ≫ β)
  have hSqβ := liftedCylinderHom_square Sβ
    (a₀₀ := mappingSpaceDiagram ((a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁) (b₀ ≫ g₁))
    (a₀₁ := mappingSpaceDiagram ((a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁) (b₀ ≫ g₀))
    (hBot := mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₁.h) (fst K I ≫ b₀ ≫ g₁))
    (hTop := mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₁.h) (fst K I ≫ b₀ ≫ g₀))
    (hLeft := mappingSpaceDiagram (fst K I ≫ (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁) ((b₀ ▷ I) ≫ β))
    (hRight := mappingSpaceDiagram (fst K I ≫ a₀) ((b₀ ▷ I) ≫ β))
    (by
      rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← hβ0]
      congr 1)
    (by
      rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, ← hβ1]
      congr 1)
    (by
      rw [map_mappingSpaceDiagram]
      congr 1
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% endpoint_whisker a₀ 0,
        oppositeReversedCylinder_zero, hη1_1, opFunctor.map_comp, Category.assoc])
    (by
      rw [map_mappingSpaceDiagram]
      congr 1
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% endpoint_whisker a₀ 1,
        oppositeReversedCylinder_one, hη1_0, opFunctor.map_id, Category.comp_id])
    (by refine (revCyl_zero η₁.h η₁.h₁ a₀ (b₀ ≫ g₁)).trans ?_; rw [opFunctor.map_comp, Category.assoc])
    (revCyl_one_id η₁.h η₁.h₀ a₀ (b₀ ≫ g₁))
    (by refine (revCyl_zero η₁.h η₁.h₁ a₀ (b₀ ≫ g₀)).trans ?_; rw [opFunctor.map_comp, Category.assoc])
    (revCyl_one_id η₁.h η₁.h₀ a₀ (b₀ ≫ g₀))
    (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
          ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 0, hβ0])
    (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
          ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 1, hβ1])
    (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
          ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 0, hβ0])
    (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
          ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 1, hβ1])
  have hEx := cylinder_hom_exchange β (a₀ ≫ opFunctor.map f₁) b₀
  have hTri2 := unitSquare_triangle U₂ hU₂_bot hU₂_top hU₂_left hU₁_U₂
    (by rw [← Category.assoc, endpoint_whisker f₁ 0, Category.assoc, hβ0])
    (by rw [← Category.assoc, endpoint_whisker f₁ 1, Category.assoc, hβ1])
    η₁.h₀ η₁.h₁ hη₀₁_0 hη₀₁_1 a₀ (b₀ ≫ g₀)
  rw [Category.assoc]
  change actionHom g₁ (a₀ ≫ opFunctor.map f₁) b₀ ≫
    (liftedCylinderHom _ _ _ ≫ liftedCylinderHom _ _ _) = _
  rw [hSqβ, ← Category.assoc]
  have hEx' :
      actionHom g₁ (a₀ ≫ opFunctor.map f₁) b₀ ≫
      liftedCylinderHom
        (mappingSpaceDiagram (fst K I ≫ (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁)
          ((b₀ ▷ I) ≫ β))
        (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
              CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
              ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 0, hβ0])
        (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
              CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
              ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 1, hβ1]) =
      actionHom g₀ (a₀ ≫ opFunctor.map f₁) b₀ ≫
      liftedCylinderHom
        (mappingSpaceDiagram (((a₀ ≫ opFunctor.map f₁) ▷ I) ≫ oppositeReversedCylinder β)
          (fst K I ≫ b₀ ≫ g₀))
        (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a₀ ≫ opFunctor.map f₁) 0,
              oppositeReversedCylinder_zero, hβ1, ← Category.assoc,
              reassoc_of% coherentCylinderEndpoint_fst K 0])
        (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a₀ ≫ opFunctor.map f₁) 1,
              oppositeReversedCylinder_one, hβ0, ← Category.assoc,
              reassoc_of% coherentCylinderEndpoint_fst K 1]) := by
    have hgen : ∀ (u v : C ⟶ D) (hu : coherentCylinderEndpoint C 0 ≫ β = u)
        (hv : coherentCylinderEndpoint C 1 ≫ β = v),
        actionHom u (a₀ ≫ opFunctor.map f₁) b₀ ≫
        liftedCylinderHom
          (mappingSpaceDiagram (fst K I ≫ (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map u)
            ((b₀ ▷ I) ≫ β))
          (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
                CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
                ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 0, hu])
          (by rw [map_mappingSpaceDiagram, coherentCylinderEndpoint,
                CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
                ← coherentCylinderEndpoint, reassoc_of% endpoint_whisker b₀ 1, hv]) =
        actionHom v (a₀ ≫ opFunctor.map f₁) b₀ ≫
        liftedCylinderHom
          (mappingSpaceDiagram (((a₀ ≫ opFunctor.map f₁) ▷ I) ≫ oppositeReversedCylinder β)
            (fst K I ≫ b₀ ≫ v))
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a₀ ≫ opFunctor.map f₁) 0,
                oppositeReversedCylinder_zero, hv, ← Category.assoc,
                reassoc_of% coherentCylinderEndpoint_fst K 0])
          (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a₀ ≫ opFunctor.map f₁) 1,
                oppositeReversedCylinder_one, hu, ← Category.assoc,
                reassoc_of% coherentCylinderEndpoint_fst K 1]) := by
      rintro _ _ rfl rfl; exact hEx
    exact hgen g₁ g₀ hβ0 hβ1
  rw [hEx', Category.assoc]
  refine congrArg (actionHom g₀ (a₀ ≫ opFunctor.map f₁) b₀ ≫ ·) ?_
  have h2 : ((a₀ ≫ opFunctor.map f₁) ▷ I) ≫ oppositeReversedCylinder β =
      (a₀ ▷ I) ≫ oppositeReversedCylinder ((f₁ ▷ I) ≫ β) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, _⟩; rfl
  have hC1 :
      liftedCylinderHom
        (mappingSpaceDiagram (((a₀ ≫ opFunctor.map f₁) ▷ I) ≫ oppositeReversedCylinder β)
          (fst K I ≫ b₀ ≫ g₀))
        (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a₀ ≫ opFunctor.map f₁) 0,
              oppositeReversedCylinder_zero, hβ1, ← Category.assoc,
              reassoc_of% coherentCylinderEndpoint_fst K 0])
        (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker (a₀ ≫ opFunctor.map f₁) 1,
              oppositeReversedCylinder_one, hβ0, ← Category.assoc,
              reassoc_of% coherentCylinderEndpoint_fst K 1]) =
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) ≫
      liftedCylinderHom
        (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder ((f₁ ▷ I) ≫ β))
          (fst K I ≫ b₀ ≫ g₀))
        (revCyl_zero ((f₁ ▷ I) ≫ β)
          (by rw [← Category.assoc, endpoint_whisker f₁ 1, Category.assoc, hβ1]) a₀ (b₀ ≫ g₀))
        (revCyl_one ((f₁ ▷ I) ≫ β)
          (by rw [← Category.assoc, endpoint_whisker f₁ 0, Category.assoc, hβ0]) a₀ (b₀ ≫ g₀)) ≫
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) := by
    have ha1 : (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₀ = a₀ ≫ opFunctor.map (f₁ ≫ g₀) := by
      rw [Category.assoc, ← opFunctor.map_comp]
    have ha0 : (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁ = a₀ ≫ opFunctor.map (f₁ ≫ g₁) := by
      rw [Category.assoc, ← opFunctor.map_comp]
    exact liftedCylinderHom_cast (by rw [h2]) (by rw [ha1]) (by rw [ha0]) _ _ _ _
  have hC2 :
      liftedCylinderHom
        (a := mappingSpaceDiagram ((a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁) (b₀ ≫ g₀))
        (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₁.h) (fst K I ≫ b₀ ≫ g₀))
        (by refine (revCyl_zero η₁.h η₁.h₁ a₀ (b₀ ≫ g₀)).trans ?_; rw [opFunctor.map_comp, Category.assoc])
        (revCyl_one_id η₁.h η₁.h₀ a₀ (b₀ ≫ g₀)) =
      eqToHom (by rw [Category.assoc, ← opFunctor.map_comp]) ≫
      liftedCylinderHom
        (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder η₁.h) (fst K I ≫ b₀ ≫ g₀))
        (revCyl_zero η₁.h η₁.h₁ a₀ (b₀ ≫ g₀)) (revCyl_one_id η₁.h η₁.h₀ a₀ (b₀ ≫ g₀)) := by
    have ha0 : (a₀ ≫ opFunctor.map f₁) ≫ opFunctor.map g₁ = a₀ ≫ opFunctor.map (f₁ ≫ g₁) := by
      rw [Category.assoc, ← opFunctor.map_comp]
    exact (liftedCylinderHom_cast rfl (by rw [ha0]) rfl
      (by refine (revCyl_zero η₁.h η₁.h₁ a₀ (b₀ ≫ g₀)).trans ?_; rw [opFunctor.map_comp, Category.assoc])
      (revCyl_one_id η₁.h η₁.h₀ a₀ (b₀ ≫ g₀))
      (revCyl_zero η₁.h η₁.h₁ a₀ (b₀ ≫ g₀))
      (revCyl_one_id η₁.h η₁.h₀ a₀ (b₀ ≫ g₀))).trans (by simp; rfl)
  rw [hC1, hC2]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [hTri2]

set_option backward.isDefEq.respectTransparency false in
private theorem pairedVertex_hCore {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    let y : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 1 p
    let x : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 0 p
    let I := (Δ[1] : SSet.{u})
    let K := C ⊗ D.op
    let a₀ : K ⟶ D.op := snd C D.op
    let b₀ : K ⟶ C := fst C D.op
    let f₀ := AdjointFunctorCategories.leftAt y.val.left (𝟙 (Δ[0] : SSet.{u}))
    let g₀ := AdjointFunctorCategories.rightAt y.val.right (𝟙 (Δ[0] : SSet.{u}))
    let f₁ := AdjointFunctorCategories.leftAt x.val.left (𝟙 (Δ[0] : SSet.{u}))
    let g₁ := AdjointFunctorCategories.rightAt x.val.right (𝟙 (Δ[0] : SSet.{u}))
    let η₀ := y.val.unit (𝟙 (Δ[0] : SSet.{u}))
    let η₁ := x.val.unit (𝟙 (Δ[0] : SSet.{u}))
    let α : D ⊗ I ⟶ C := AdjointFunctorCategories.leftFamily p.val.left
    let β : C ⊗ I ⟶ D := (C ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
      AdjointFunctorCategories.rightFamily p.val.right
    (hα0 : coherentCylinderEndpoint D 0 ≫ α = f₀) →
    (hα1 : coherentCylinderEndpoint D 1 ≫ α = f₁) →
    (hβ0 : coherentCylinderEndpoint C 0 ≫ β = g₁) →
    (hβ1 : coherentCylinderEndpoint C 1 ≫ β = g₀) →
    liftedCylinderHom
      (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder α) (fst K I ≫ b₀))
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 0,
            oppositeReversedCylinder_zero, hα1, reassoc_of% coherentCylinderEndpoint_fst K 0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 1,
            oppositeReversedCylinder_one, hα0, reassoc_of% coherentCylinderEndpoint_fst K 1]) ≫
    (actionHom g₀ (a₀ ≫ opFunctor.map f₀) b₀ ≫ unitPrecompHom η₀ a₀ (b₀ ≫ g₀)) =
    (actionHom g₁ (a₀ ≫ opFunctor.map f₁) b₀ ≫ unitPrecompHom η₁ a₀ (b₀ ≫ g₁)) ≫
    liftedCylinderHom
      (mappingSpaceDiagram (fst K I ≫ a₀) ((b₀ ▷ I) ≫ β))
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
            reassoc_of% endpoint_whisker b₀ 0, hβ0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
            reassoc_of% endpoint_whisker b₀ 1, hβ1]) := by
  intro y x I K a₀ b₀ f₀ g₀ f₁ g₁ η₀ η₁ α β hα0 hα1 hβ0 hβ1
  let U₁ := AdjointFunctorCategories.unitSquare p.val AdjointFunctorCategories.fromFirstIdentity
  let η₀₁_h : D ⊗ I ⟶ D := (coherentCylinderEndpoint D 1 ▷ I) ≫ U₁
  have hU₁_bot : coherentCylinderEndpoint (D ⊗ I) 0 ≫ U₁ = fst D I := by
    change IntervalCorrespondence.intervalFace (D ⊗ I) 0 ≫
      ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ▷ I) ≫ p.val.unitFamily.h = _
    rw [← Category.assoc, AdjointFunctorCategories.intervalFace_whiskerRight, Category.assoc]
    exact (congrArg ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ≫ ·)
      p.val.unitFamily.h₀).trans (CartesianMonoidalCategory.whiskerLeft_fst _ _)
  have hU₁_top : coherentCylinderEndpoint (D ⊗ I) 1 ≫ U₁ = α ≫ g₀ := by
    change IntervalCorrespondence.intervalFace (D ⊗ I) 1 ≫
      ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ▷ I) ≫ p.val.unitFamily.h = _
    rw [← Category.assoc, AdjointFunctorCategories.intervalFace_whiskerRight, Category.assoc]
    refine (congrArg ((D ◁ AdjointFunctorCategories.fromFirstIdentity) ≫ ·)
      p.val.unitFamily.h₁).trans ?_
    unfold AdjointFunctorCategories.composite
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← MonoidalCategory.whiskerLeft_comp_assoc,
      AdjointFunctorCategories.fromFirstIdentity_projects.2, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      AdjointFunctorCategories.fromFirstIdentity_projects.1]
    have hg0 : g₀ = AdjointFunctorCategories.atPoint C (AdjointFunctorCategories.opPoint ≫
        opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫
        AdjointFunctorCategories.rightFamily p.val.right := by
      have h := AdjointFunctorCategories.rightAt_comp p.val.right (stdSimplex.δ (1 : Fin 2)) (𝟙 _)
      rw [Category.id_comp] at h; exact h
    rw [hg0, ← Category.assoc, Category.assoc (snd D I)]
    have hEq1 : lift (AdjointFunctorCategories.leftFamily p.val.left)
          (snd D I ≫ (stdSimplex.opIso ⦋1⦌).inv ≫
            opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm 0))) =
        α ≫ AdjointFunctorCategories.atPoint C (AdjointFunctorCategories.opPoint ≫
          opFunctor.map (stdSimplex.δ (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [AdjointFunctorCategories.atPoint, α]
      · simp only [AdjointFunctorCategories.atPoint, CartesianMonoidalCategory.lift_snd,
          Category.assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨dd, ii⟩
        apply SSet.opObjEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; rfl
    rw [hEq1, Category.assoc]
  have hη₀₁_0 : coherentCylinderEndpoint D 0 ≫ η₀₁_h = 𝟙 D := by
    have h : coherentCylinderEndpoint D 0 ≫ (coherentCylinderEndpoint D 1 ▷ I) =
        coherentCylinderEndpoint D 1 ≫ coherentCylinderEndpoint (D ⊗ I) 0 := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc, h, Category.assoc, hU₁_bot, coherentCylinderEndpoint,
      CartesianMonoidalCategory.lift_fst]
  have hη₀₁_1 : coherentCylinderEndpoint D 1 ≫ η₀₁_h = f₁ ≫ g₀ := by
    have h : coherentCylinderEndpoint D 1 ≫ (coherentCylinderEndpoint D 1 ▷ I) =
        coherentCylinderEndpoint D 1 ≫ coherentCylinderEndpoint (D ⊗ I) 1 := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc, h, Category.assoc, hU₁_top, ← Category.assoc, hα1]
  exact (pairedVertex_hLHS p hα0 hα1 hη₀₁_0 hη₀₁_1).trans
    (pairedVertex_hRHS p hα1 hβ0 hβ1 hη₀₁_0 hη₀₁_1).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pairedVertex_hMapL {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    let y : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 1 p
    let x : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 0 p
    let I := (Δ[1] : SSet.{u})
    let K := C ⊗ D.op
    let a₀ : K ⟶ D.op := snd C D.op
    let b₀ : K ⟶ C := fst C D.op
    let f₀ := AdjointFunctorCategories.leftAt y.val.left (𝟙 (Δ[0] : SSet.{u}))
    let f₁ := AdjointFunctorCategories.leftAt x.val.left (𝟙 (Δ[0] : SSet.{u}))
    let α : D ⊗ I ⟶ C := AdjointFunctorCategories.leftFamily p.val.left
    (hα0 : coherentCylinderEndpoint D 0 ≫ α = f₀) →
    (hα1 : coherentCylinderEndpoint D 1 ≫ α = f₁) →
    (hL_x : ((leftAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x)))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram (a₀ ≫ opFunctor.map f₁) b₀)) →
    (hL_y : ((leftAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y)))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram (a₀ ≫ opFunctor.map f₀) b₀)) →
    (SSet.mapHomotopyCategory (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).map
      (SSet.HomotopyCategory.homMk
        ((pairedOpEdge p).map
          (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))))) =
    eqToHom (congrArg SSet.HomotopyCategory.mk hL_x) ≫
    liftedCylinderHom
      (mappingSpaceDiagram ((a₀ ▷ I) ≫ oppositeReversedCylinder α) (fst K I ≫ b₀))
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 0,
            oppositeReversedCylinder_zero, hα1, reassoc_of% coherentCylinderEndpoint_fst K 0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 1,
            oppositeReversedCylinder_one, hα0, reassoc_of% coherentCylinderEndpoint_fst K 1]) ≫
    eqToHom (congrArg SSet.HomotopyCategory.mk hL_y.symm) := by
  intro y x I K a₀ b₀ f₀ f₁ α hα0 hα1 hL_x hL_y
  have hys : ∀ {A B : SSet.{u + 1}} (m : A ⟶ B) (z : A _⦋1⦌),
      SSet.yonedaEquiv.symm (m.app (op ⦋1⦌) z) = SSet.yonedaEquiv.symm z ≫ m := fun m z ↦
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply])
  let eL_map : I ⟶ (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map p.val.left
  let aL := snd C D.op ▷ (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ≫
    opFunctor.map (D ◁ (AdjointFunctorCategories.FunLeft D C).ι ≫ (ihom.ev D).app C)
  let bL := fst (C ⊗ D.op) (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ≫ fst C D.op
  have h1 : (K ◁ eL_map) ≫ aL = (a₀ ▷ I) ≫ oppositeReversedCylinder α := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, _⟩; rfl
  have h2 : (K ◁ eL_map) ≫ bL = fst K I ≫ b₀ :=
    CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _
  have hvx : functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}
        ((mappingSpaceFamily aL bL).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x)))) =
      mappingSpaceDiagram (a₀ ≫ opFunctor.map f₁) b₀ := by
    have hv : (mappingSpaceFamily aL bL).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x))) =
        ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x)))).val :=
      congrArg (fun m : U.obj (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ⟶
          functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
        (leftAdjointPairing_ι C D).symm
    rw [hv, hL_x, Equiv.apply_symm_apply]
  have hvy : functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}
        ((mappingSpaceFamily aL bL).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y)))) =
      mappingSpaceDiagram (a₀ ≫ opFunctor.map f₀) b₀ := by
    have hv : (mappingSpaceFamily aL bL).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y))) =
        ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y)))).val :=
      congrArg (fun m : U.obj (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ⟶
          functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
        (leftAdjointPairing_ι C D).symm
    rw [hv, hL_y, Equiv.apply_symm_apply]
  have h0id : stdSimplex.objEquiv (stdSimplex.const.{u} 0 0 (op ⦋0⦌)) = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hv_x_eq : (mappingSpaceFamily aL bL).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
        ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x))) =
      ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
        ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x)))).val :=
    congrArg (fun m : U.obj (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ⟶
        functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
      (leftAdjointPairing_ι C D).symm
  have hv_y_eq : (mappingSpaceFamily aL bL).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
        ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y))) =
      ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm
        ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y)))).val :=
    congrArg (fun m : U.obj (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ⟶
        functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
      (leftAdjointPairing_ι C D).symm
  have hLeftFam := edge_map_family aL bL eL_map
    (SSet.opObjEquiv.symm ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x))
    (SSet.opObjEquiv.symm ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y))
    (by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      change p.val.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
      have hx0 : p.val.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          x.val.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
      have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (AdjointFunctorCategories.leftEndpoint_app_yoneda x)
      exact hx0.trans (h.symm.trans (by
        rw [SSet.yonedaEquiv_symm_app]; apply Subtype.ext
        change (functorSimplicialSet D C).map (stdSimplex.objEquiv (stdSimplex.const 0 0 (op ⦋0⦌))).op _ = _
        rw [h0id, op_id, CategoryTheory.Functor.map_id]; rfl)))
    (by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      change p.val.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      have hy0 : p.val.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          y.val.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
      have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (AdjointFunctorCategories.leftEndpoint_app_yoneda y)
      exact hy0.trans (h.symm.trans (by
        rw [SSet.yonedaEquiv_symm_app]; apply Subtype.ext
        change (functorSimplicialSet D C).map (stdSimplex.objEquiv (stdSimplex.const 0 0 (op ⦋0⦌))).op _ = _
        rw [h0id, op_id, CategoryTheory.Functor.map_id]; rfl)))
    (by
      rw [h1, h2, hvx, map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 0,
        oppositeReversedCylinder_zero, hα1, reassoc_of% coherentCylinderEndpoint_fst K 0])
    (by
      rw [h1, h2, hvy, map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 1,
        oppositeReversedCylinder_one, hα0, reassoc_of% coherentCylinderEndpoint_fst K 1])
  have hEqEdge :
      (((pairedOpEdge p).map
          (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)))).map
          (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).edge =
        SSet.yonedaEquiv (uliftIntervalIso.hom ≫ U.map eL_map ≫ mappingSpaceFamily aL bL) := by
    have hli : mappingSpaceFamily aL bL =
        leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι :=
      (leftAdjointPairing_ι C D).symm
    rw [hli]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    let q : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋1⦌ :=
      ULift.up (SSet.opObjEquiv.symm p)
    change SSet.yonedaEquiv.symm ((leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app
      (op ⦋1⦌) ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋1⦌) q)) = _
    rw [hys (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)]
    have hq : SSet.yonedaEquiv.symm
          ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋1⦌) q) =
        uliftIntervalIso.hom ≫ U.map eL_map := by
      refine (hys (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))) q).trans ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply ULift.ext; apply SSet.opObjEquiv.injective
      change ((AdjointFunctorCategories.leftEndpoint D C).app d
        ((AdjointFunctorCategories.Paired D C).map
          (SimplexCategory.rev.op.map (Quiver.Hom.op (stdSimplex.objEquiv s))) p)) =
        p.val.left.app d (((stdSimplex.opIso ⦋1⦌).inv.app d)
          ((uliftIntervalIso.hom.app d) s).down)
      have hnat := ConcreteCategory.congr_hom
        ((AdjointFunctorCategories.leftEndpoint D C).naturality
          (SimplexCategory.rev.op.map (Quiver.Hom.op (stdSimplex.objEquiv s)))) p
      exact hnat.trans (by
        rw [← AdjointFunctorCategories.leftEndpoint_app_yoneda p]; rfl)
    exact (congrArg (· ≫ (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)) hq).trans
      (Category.assoc _ _ _)
  have hcast : ∀ {a b a' b' : (functorSimplicialSet (U.obj K) spaces.{u}) _⦋0⦌}
      {rhs : SSet.HomotopyCategory.mk a' ⟶ SSet.HomotopyCategory.mk b'}
      (ha : a = a') (hb : b = b') (u : Edge a b) {v : Edge a' b'},
      SSet.HomotopyCategory.homMk v = rhs → u.edge = v.edge →
      SSet.HomotopyCategory.homMk u =
        eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫
        rhs ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) := by
    rintro a b _ _ rhs rfl rfl u v hrhs huv; rw [Edge.ext huv, hrhs]; simp
  change SSet.HomotopyCategory.homMk
    ((((pairedOpEdge p).map
        (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)))).map
        (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι))) = _
  rw [hcast hv_x_eq.symm hv_y_eq.symm _ hLeftFam hEqEdge]
  have hCyl := liftedCylinderHom_cast (congrArg₂ mappingSpaceDiagram h1 h2) hvx hvy
    (by rw [h1, h2, hvx, map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 0,
          oppositeReversedCylinder_zero, hα1, reassoc_of% coherentCylinderEndpoint_fst K 0])
    (by rw [h1, h2, hvy, map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 1,
          oppositeReversedCylinder_one, hα0, reassoc_of% coherentCylinderEndpoint_fst K 1])
    (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 0,
          oppositeReversedCylinder_zero, hα1, reassoc_of% coherentCylinderEndpoint_fst K 0])
    (by rw [map_mappingSpaceDiagram, reassoc_of% endpoint_whisker a₀ 1,
          oppositeReversedCylinder_one, hα0, reassoc_of% coherentCylinderEndpoint_fst K 1])
  dsimp only [K] at hCyl
  rw [hCyl]; simp [Category.assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pairedVertex_hMapR {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    let y : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 1 p
    let x : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 0 p
    let I := (Δ[1] : SSet.{u})
    let K := C ⊗ D.op
    let a₀ : K ⟶ D.op := snd C D.op
    let b₀ : K ⟶ C := fst C D.op
    let g₀ := AdjointFunctorCategories.rightAt y.val.right (𝟙 (Δ[0] : SSet.{u}))
    let g₁ := AdjointFunctorCategories.rightAt x.val.right (𝟙 (Δ[0] : SSet.{u}))
    let β : C ⊗ I ⟶ D := (C ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
      AdjointFunctorCategories.rightFamily p.val.right
    (hβ0 : coherentCylinderEndpoint C 0 ≫ β = g₁) →
    (hβ1 : coherentCylinderEndpoint C 1 ≫ β = g₀) →
    (hR_x : ((rightAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x))))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram a₀ (b₀ ≫ g₁))) →
    (hR_y : ((rightAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y))))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram a₀ (b₀ ≫ g₀))) →
    (SSet.mapHomotopyCategory (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).map
      (SSet.HomotopyCategory.homMk
        ((pairedOpEdge p).map
          (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u}))))) =
    eqToHom (congrArg SSet.HomotopyCategory.mk hR_x) ≫
    liftedCylinderHom
      (mappingSpaceDiagram (fst K I ≫ a₀) ((b₀ ▷ I) ≫ β))
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
            reassoc_of% endpoint_whisker b₀ 0, hβ0])
      (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
            reassoc_of% endpoint_whisker b₀ 1, hβ1]) ≫
    eqToHom (congrArg SSet.HomotopyCategory.mk hR_y.symm) := by
  intro y x I K a₀ b₀ g₀ g₁ β hβ0 hβ1 hR_x hR_y
  have hys : ∀ {A B : SSet.{u + 1}} (m : A ⟶ B) (z : A _⦋1⦌),
      SSet.yonedaEquiv.symm (m.app (op ⦋1⦌) z) = SSet.yonedaEquiv.symm z ≫ m := fun m z ↦
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply])
  let eR_map : I ⟶ (AdjointFunctorCategories.FunRight C D : SSet.{u}) :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map p.val.right ≫
      opFunctorCompOpFunctorIso.hom.app _
  let aR := fst (C ⊗ D.op) (AdjointFunctorCategories.FunRight C D : SSet.{u}) ≫ snd C D.op
  let bR := fst C D.op ▷ (AdjointFunctorCategories.FunRight C D : SSet.{u}) ≫
    C ◁ (AdjointFunctorCategories.FunRight C D).ι ≫ (ihom.ev C).app D
  have h1 : (K ◁ eR_map) ≫ aR = fst K I ≫ a₀ :=
    CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _
  have h2 : (K ◁ eR_map) ≫ bR = (b₀ ▷ I) ≫ β := by
    dsimp only [bR, eR_map, b₀, β]
    rw [MonoidalCategory.whisker_exchange_assoc, AdjointFunctorCategories.rightFamily, uncurry_eq,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  have hvx : functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}
        ((mappingSpaceFamily aR bR).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x))))) =
      mappingSpaceDiagram a₀ (b₀ ≫ g₁) := by
    have hv : (mappingSpaceFamily aR bR).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x)))) =
        ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x))))).val :=
      congrArg (fun m : U.obj (AdjointFunctorCategories.FunRight C D : SSet.{u}) ⟶
          functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
        (rightAdjointPairing_ι C D).symm
    rw [hv, hR_x, Equiv.apply_symm_apply]
  have hvy : functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}
        ((mappingSpaceFamily aR bR).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y))))) =
      mappingSpaceDiagram a₀ (b₀ ≫ g₀) := by
    have hv : (mappingSpaceFamily aR bR).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y)))) =
        ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y))))).val :=
      congrArg (fun m : U.obj (AdjointFunctorCategories.FunRight C D : SSet.{u}) ⟶
          functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
        (rightAdjointPairing_ι C D).symm
    rw [hv, hR_y, Equiv.apply_symm_apply]
  have h0id : stdSimplex.objEquiv (stdSimplex.const.{u} 0 0 (op ⦋0⦌)) = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hv_x_eq : (mappingSpaceFamily aR bR).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x)))) =
      ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x))))).val :=
    congrArg (fun m : U.obj (AdjointFunctorCategories.FunRight C D : SSet.{u}) ⟶
        functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
      (rightAdjointPairing_ι C D).symm
  have hv_y_eq : (mappingSpaceFamily aR bR).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y)))) =
      ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up ((opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y))))).val :=
    congrArg (fun m : U.obj (AdjointFunctorCategories.FunRight C D : SSet.{u}) ⟶
        functorSimplicialSet (U.obj K) spaces.{u} ↦ m.app (op ⦋0⦌) _)
      (rightAdjointPairing_ι C D).symm
  have hRightFam := edge_map_family aR bR eR_map
    ((opFunctorCompOpFunctorIso.hom.app
      (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x)))
    ((opFunctorCompOpFunctorIso.hom.app
      (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y)))
    (by
      change (opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (p.val.right.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = _
      have hx0 : p.val.right.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          x.val.right.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
      have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (AdjointFunctorCategories.rightEndpoint_app_yoneda x)
      exact congrArg (fun t ↦ (opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm t)) (hx0.trans (h.symm.trans (by
          rw [SSet.yonedaEquiv_symm_app]
          change ((AdjointFunctorCategories.FunRight C D : SSet.{u}).op.map
            (stdSimplex.objEquiv (stdSimplex.const 0 0 (op ⦋0⦌))).op) _ = _
          rw [h0id, op_id, CategoryTheory.Functor.map_id]; rfl))))
    (by
      change (opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (p.val.right.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
      have hy0 : p.val.right.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          y.val.right.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
      have h := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (AdjointFunctorCategories.rightEndpoint_app_yoneda y)
      exact congrArg (fun t ↦ (opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm t)) (hy0.trans (h.symm.trans (by
          rw [SSet.yonedaEquiv_symm_app]
          change ((AdjointFunctorCategories.FunRight C D : SSet.{u}).op.map
            (stdSimplex.objEquiv (stdSimplex.const 0 0 (op ⦋0⦌))).op) _ = _
          rw [h0id, op_id, CategoryTheory.Functor.map_id]; rfl))))
    (by
      rw [h1, h2, hvx, map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
        reassoc_of% endpoint_whisker b₀ 0, hβ0])
    (by
      rw [h1, h2, hvy, map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
        reassoc_of% endpoint_whisker b₀ 1, hβ1])
  have hEqEdge :
      (((pairedOpEdge p).map
          (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u})))).map
          (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).edge =
        SSet.yonedaEquiv (uliftIntervalIso.hom ≫ U.map eR_map ≫ mappingSpaceFamily aR bR) := by
    have hri : mappingSpaceFamily aR bR =
        rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι :=
      (rightAdjointPairing_ι C D).symm
    rw [hri]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    let q : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋1⦌ :=
      ULift.up (SSet.opObjEquiv.symm p)
    change SSet.yonedaEquiv.symm ((rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app
      (op ⦋1⦌) ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
        opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋1⦌) q)) = _
    rw [hys (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)]
    have hq : SSet.yonedaEquiv.symm
          ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋1⦌) q) =
        uliftIntervalIso.hom ≫ U.map eR_map := by
      refine (hys (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
        opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u}))) q).trans ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply ULift.ext
      change ((opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app d (SSet.opObjEquiv.symm
        ((AdjointFunctorCategories.rightEndpoint D C).app d
          ((AdjointFunctorCategories.Paired D C).map
            (SimplexCategory.rev.op.map (Quiver.Hom.op (stdSimplex.objEquiv s))) p)))) =
        ((uliftIntervalIso.hom ≫ U.map eR_map).app d s).down
      have hnat := ConcreteCategory.congr_hom
        ((AdjointFunctorCategories.rightEndpoint D C).naturality
          (SimplexCategory.rev.op.map (Quiver.Hom.op (stdSimplex.objEquiv s)))) p
      exact (congrArg (fun t ↦ (opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})).app d (SSet.opObjEquiv.symm t))
        hnat).trans (by
          dsimp only [eR_map]
          rw [← AdjointFunctorCategories.rightEndpoint_app_yoneda p]; rfl)
    exact (congrArg (· ≫ (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)) hq).trans
      (Category.assoc _ _ _)
  have hcast : ∀ {a b a' b' : (functorSimplicialSet (U.obj K) spaces.{u}) _⦋0⦌}
      {rhs : SSet.HomotopyCategory.mk a' ⟶ SSet.HomotopyCategory.mk b'}
      (ha : a = a') (hb : b = b') (u : Edge a b) {v : Edge a' b'},
      SSet.HomotopyCategory.homMk v = rhs → u.edge = v.edge →
      SSet.HomotopyCategory.homMk u =
        eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫
        rhs ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) := by
    rintro a b _ _ rhs rfl rfl u v hrhs huv; rw [Edge.ext huv, hrhs]; simp
  change SSet.HomotopyCategory.homMk
    ((((pairedOpEdge p).map
        (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
          opFunctorCompOpFunctorIso.hom.app
            (AdjointFunctorCategories.FunRight C D : SSet.{u})))).map
        (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι))) = _
  rw [hcast hv_x_eq.symm hv_y_eq.symm _ hRightFam hEqEdge]
  have hCyl := liftedCylinderHom_cast (congrArg₂ mappingSpaceDiagram h1 h2) hvx hvy
    (by rw [h1, h2, hvx, map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
          reassoc_of% endpoint_whisker b₀ 0, hβ0])
    (by rw [h1, h2, hvy, map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
          reassoc_of% endpoint_whisker b₀ 1, hβ1])
    (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 0,
          reassoc_of% endpoint_whisker b₀ 0, hβ0])
    (by rw [map_mappingSpaceDiagram, reassoc_of% coherentCylinderEndpoint_fst K 1,
          reassoc_of% endpoint_whisker b₀ 1, hβ1])
  dsimp only [K] at hCyl
  rw [hCyl]; simp [Category.assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pairedVertexAmbientIso_naturality {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (p : (AdjointFunctorCategories.Paired D C) _⦋1⦌) :
    let y : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 1 p
    let x : (AdjointFunctorCategories.Paired D C) _⦋0⦌ :=
      (AdjointFunctorCategories.Paired D C).δ 0 p
    (SSet.mapHomotopyCategory (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).map
        (SSet.HomotopyCategory.homMk
          ((pairedOpEdge p).map
            (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))))) ≫
      (pairedVertexAmbientIso y).hom =
    (pairedVertexAmbientIso x).hom ≫
      (SSet.mapHomotopyCategory (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).map
        (SSet.HomotopyCategory.homMk
          ((pairedOpEdge p).map
            (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
              opFunctorCompOpFunctorIso.hom.app
                (AdjointFunctorCategories.FunRight C D : SSet.{u}))))) := by
  intro y x
  let I := (Δ[1] : SSet.{u})
  let K := C ⊗ D.op
  let a₀ : K ⟶ D.op := snd C D.op
  let b₀ : K ⟶ C := fst C D.op
  let f₀ := AdjointFunctorCategories.leftAt y.val.left (𝟙 (Δ[0] : SSet.{u}))
  let g₀ := AdjointFunctorCategories.rightAt y.val.right (𝟙 (Δ[0] : SSet.{u}))
  let f₁ := AdjointFunctorCategories.leftAt x.val.left (𝟙 (Δ[0] : SSet.{u}))
  let g₁ := AdjointFunctorCategories.rightAt x.val.right (𝟙 (Δ[0] : SSet.{u}))
  let η₀ := y.val.unit (𝟙 (Δ[0] : SSet.{u}))
  let η₁ := x.val.unit (𝟙 (Δ[0] : SSet.{u}))
  let α : D ⊗ I ⟶ C := AdjointFunctorCategories.leftFamily p.val.left
  let β : C ⊗ I ⟶ D := (C ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
    AdjointFunctorCategories.rightFamily p.val.right
  have hα0 : coherentCylinderEndpoint D 0 ≫ α = f₀ := by
    have h := AdjointFunctorCategories.leftAt_comp p.val.left (stdSimplex.δ (1 : Fin 2)) (𝟙 _)
    rw [Category.id_comp] at h
    refine Eq.trans ?_ h.symm
    change coherentCylinderEndpoint D 0 ≫ _ =
      AdjointFunctorCategories.atPoint D (stdSimplex.δ (1 : Fin 2)) ≫ _
    congr 1
  have hα1 : coherentCylinderEndpoint D 1 ≫ α = f₁ := by
    have h := AdjointFunctorCategories.leftAt_comp p.val.left (stdSimplex.δ (0 : Fin 2)) (𝟙 _)
    rw [Category.id_comp] at h
    refine Eq.trans ?_ h.symm
    change coherentCylinderEndpoint D 1 ≫ _ =
      AdjointFunctorCategories.atPoint D (stdSimplex.δ (0 : Fin 2)) ≫ _
    congr 1
  have hβ0 : coherentCylinderEndpoint C 0 ≫ β = g₁ := by
    have h := AdjointFunctorCategories.rightAt_comp p.val.right (stdSimplex.δ (0 : Fin 2)) (𝟙 _)
    rw [Category.id_comp] at h
    refine Eq.trans ?_ h.symm
    change coherentCylinderEndpoint C 0 ≫ (C ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ _ =
      AdjointFunctorCategories.atPoint C (AdjointFunctorCategories.opPoint ≫
        opFunctor.map (stdSimplex.δ (0 : Fin 2))) ≫ _
    rw [← Category.assoc]; congr 1
  have hβ1 : coherentCylinderEndpoint C 1 ≫ β = g₀ := by
    have h := AdjointFunctorCategories.rightAt_comp p.val.right (stdSimplex.δ (1 : Fin 2)) (𝟙 _)
    rw [Category.id_comp] at h
    refine Eq.trans ?_ h.symm
    change coherentCylinderEndpoint C 1 ≫ (C ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫ _ =
      AdjointFunctorCategories.atPoint C (AdjointFunctorCategories.opPoint ≫
        opFunctor.map (stdSimplex.δ (1 : Fin 2))) ≫ _
    rw [← Category.assoc]; congr 1
  have hL_x : ((leftAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) x)))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram (a₀ ≫ opFunctor.map f₁) b₀) := by
    apply (Equiv.eq_symm_apply _).2
    refine (leftAdjointPairing_vertex _).trans ?_
    simp only [Equiv.apply_symm_apply, ← leftAt_vertex_eq x]; rfl
  have hL_y : ((leftAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm
          ((AdjointFunctorCategories.leftEndpoint D C).app (op ⦋0⦌) y)))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram (a₀ ≫ opFunctor.map f₀) b₀) := by
    apply (Equiv.eq_symm_apply _).2
    refine (leftAdjointPairing_vertex _).trans ?_
    simp only [Equiv.apply_symm_apply, ← leftAt_vertex_eq y]; rfl
  have hR_x : ((rightAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) x))))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram a₀ (b₀ ≫ g₁)) := by
    apply (Equiv.eq_symm_apply _).2
    refine (rightAdjointPairing_vertex _).trans ?_
    simp only [← rightAt_vertex_eq x]; rfl
  have hR_y : ((rightAdjointPairing C D).app (op ⦋0⦌)
        (ULift.up ((opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm
            ((AdjointFunctorCategories.rightEndpoint D C).app (op ⦋0⦌) y))))).val =
      (functorSimplicialSetVertexEquiv (U.obj K) spaces.{u}).symm
        (mappingSpaceDiagram a₀ (b₀ ≫ g₀)) := by
    apply (Equiv.eq_symm_apply _).2
    refine (rightAdjointPairing_vertex _).trans ?_
    simp only [← rightAt_vertex_eq y]; rfl
  rw [pairedVertex_hMapL p hα0 hα1 hL_x hL_y, pairedVertex_hMapR p hβ0 hβ1 hR_x hR_y]
  have hpx : (pairedVertexAmbientIso x).hom =
      eqToHom (congrArg SSet.HomotopyCategory.mk hL_x) ≫
      (actionHom g₁ (a₀ ≫ opFunctor.map f₁) b₀ ≫ unitPrecompHom η₁ a₀ (b₀ ≫ g₁)) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hR_x.symm) := by
    dsimp only [pairedVertexAmbientIso, Iso.trans_hom, eqToIso.hom, asIso_hom]
  have hpy : (pairedVertexAmbientIso y).hom =
      eqToHom (congrArg SSet.HomotopyCategory.mk hL_y) ≫
      (actionHom g₀ (a₀ ≫ opFunctor.map f₀) b₀ ≫ unitPrecompHom η₀ a₀ (b₀ ≫ g₀)) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hR_y.symm) := by
    dsimp only [pairedVertexAmbientIso, Iso.trans_hom, eqToIso.hom, asIso_hom]
  rw [hpx, hpy]
  have hCancel : ∀ {A B C D' E F : (functorSimplicialSet (U.obj K) spaces.{u}).HomotopyCategory}
      (e₁ : A = B) (e₂ : D' = C) (u : B ⟶ C) (v : C ⟶ E) (e₃ : E = F),
      (eqToHom e₁ ≫ u ≫ eqToHom e₂.symm) ≫ (eqToHom e₂ ≫ v ≫ eqToHom e₃) =
        eqToHom e₁ ≫ (u ≫ v) ≫ eqToHom e₃ := by
    rintro A _ C _ E _ rfl rfl u v rfl; simp
  rw [hCancel, hCancel]
  exact congrArg (eqToHom _ ≫ · ≫ eqToHom _) (pairedVertex_hCore p hα0 hα1 hβ0 hβ1)

/-! #### 5.6 Public homotopy-category comparison theorems -/

public section

set_option backward.isDefEq.respectTransparency false in
/-- **Step 4 (`#3581` / HTT Proposition 5.2.6.2 & Remark 5.2.6.4)**:
on homotopy categories, the two actual pairing functors `leftAdjointPairing C D` and
`rightAdjointPairing C D` become naturally isomorphic after pulling back along the opposite of
`AdjointFunctorCategories.Paired D C`. At each paired adjunction `(l, r, η)`, the component is
induced by the actual unit map `Map_C(l -, -) ≃ Map_D(-, r -)`; naturality along every 1-simplex
of `Paired D C` uses both moving-unit mate squares `unitSquare p fromFirstIdentity` and
`unitSquare p fromSecondIdentity` together with `unitSquares_agree p`. -/
theorem pairedEndpoints_homotopyCategoryNatIso (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    Nonempty
      (SSet.mapHomotopyCategory
         ((SSet.uliftFunctor.{u + 1, u}).map
             (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)) ≫
           leftAdjointPairing C D) ≅
       SSet.mapHomotopyCategory
         ((SSet.uliftFunctor.{u + 1, u}).map
             (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
               opFunctorCompOpFunctorIso.hom.app _) ≫
           rightAdjointPairing C D)) := by
  let : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨hFFι⟩ := (isFullyFaithful_fullSubcategory_ι (C := functorSimplicialSet
    (U.obj (C ⊗ D.op)) spaces.{u}) _).ordinary
  let comp (x : (U.obj (AdjointFunctorCategories.Paired D C).op).HomotopyCategory) :
      (SSet.mapHomotopyCategory
          (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)) ≫
            leftAdjointPairing C D)).obj x ≅
      (SSet.mapHomotopyCategory
          (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app _) ≫
            rightAdjointPairing C D)).obj x :=
    hFFι.preimageIso (pairedVertexAmbientIso (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv x).down))
  refine ⟨SSet.Truncated.HomotopyCategory.mkNatIso (fun x ↦ comp (SSet.HomotopyCategory.mk x))
    fun x y e ↦ ?_⟩
  apply hFFι.map_injective
  let x₀ : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌ := x
  let y₀ : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌ := y
  let e' : Edge (X := U.obj (AdjointFunctorCategories.Paired D C).op) x₀ y₀ :=
    Edge.ofTruncated (X := U.obj (AdjointFunctorCategories.Paired D C).op) e
  let p : (AdjointFunctorCategories.Paired D C) _⦋1⦌ := SSet.opObjEquiv e'.edge.down
  have hNat := pairedVertexAmbientIso_naturality p
  have hx : SSet.opObjEquiv x₀.down =
      (AdjointFunctorCategories.Paired D C).δ 0 p := by
    have h := congrArg (fun t ↦ SSet.opObjEquiv t.down) e'.src_eq.symm
    refine h.trans ?_
    change SSet.opObjEquiv ((AdjointFunctorCategories.Paired D C).op.δ (1 : Fin 2)
      (SSet.opObjEquiv.symm p)) = _
    rw [SSet.op_δ]; rfl
  have hy : SSet.opObjEquiv y₀.down =
      (AdjointFunctorCategories.Paired D C).δ 1 p := by
    have h := congrArg (fun t ↦ SSet.opObjEquiv t.down) e'.tgt_eq.symm
    refine h.trans ?_
    change SSet.opObjEquiv ((AdjointFunctorCategories.Paired D C).op.δ (0 : Fin 2)
      (SSet.opObjEquiv.symm p)) = _
    rw [SSet.op_δ]; rfl
  rw [(SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map_comp,
    (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map_comp]
  have hcomp_hom : ∀ z : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌,
      (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        (comp (SSet.HomotopyCategory.mk z)).hom =
      (pairedVertexAmbientIso (SSet.opObjEquiv z.down)).hom := fun z ↦
    hFFι.map_preimage _
  change (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        ((SSet.mapHomotopyCategory
          (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)) ≫
            leftAdjointPairing C D)).map (SSet.HomotopyCategory.homMk e')) ≫
      (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        (comp (SSet.HomotopyCategory.mk y₀)).hom =
      (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        (comp (SSet.HomotopyCategory.mk x₀)).hom ≫
      (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        ((SSet.mapHomotopyCategory
          (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u})) ≫
            rightAdjointPairing C D)).map (SSet.HomotopyCategory.homMk e'))
  rw [hcomp_hom y₀, hcomp_hom x₀]
  have hcast : ∀ {a b a' b' : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}) _⦋0⦌}
      (ha : a = a') (hb : b = b') (u : Edge a b) (v : Edge a' b'),
      u.edge = v.edge →
      SSet.HomotopyCategory.homMk u =
        eqToHom (congrArg SSet.HomotopyCategory.mk ha) ≫
        SSet.HomotopyCategory.homMk v ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) := by
    rintro a b _ _ rfl rfl u v huv; rw [Edge.ext huv]; simp
  have hxEq : x₀ = ULift.up (SSet.opObjEquiv.symm ((AdjointFunctorCategories.Paired D C).δ 0 p)) := by
    apply ULift.ext; apply SSet.opObjEquiv.injective; simpa using hx
  have hyEq : y₀ = ULift.up (SSet.opObjEquiv.symm ((AdjointFunctorCategories.Paired D C).δ 1 p)) := by
    apply ULift.ext; apply SSet.opObjEquiv.injective; simpa using hy
  have hMapEqL :
      (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        ((SSet.mapHomotopyCategory
          (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)) ≫
            leftAdjointPairing C D)).map (SSet.HomotopyCategory.homMk e')) =
      eqToHom (congrArg (fun z ↦ SSet.HomotopyCategory.mk
        ((leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
          ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋0⦌) z)))
        hxEq) ≫
      (SSet.mapHomotopyCategory (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).map
        (SSet.HomotopyCategory.homMk
          ((pairedOpEdge p).map
            (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))))) ≫
      eqToHom (congrArg (fun z ↦ SSet.HomotopyCategory.mk
        ((leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
          ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋0⦌) z)))
        hyEq.symm) := by
    let uL := (e'.map (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)) ≫
      leftAdjointPairing C D)).map (BirepresentableDiagrams C D).ι
    let vL := ((pairedOpEdge p).map
      (U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)))).map
      (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)
    let fL := fun z : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌ ↦
      (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
        ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋0⦌) z)
    change SSet.HomotopyCategory.homMk uL = _ ≫ SSet.HomotopyCategory.homMk vL ≫ _
    exact hcast (congrArg fL hxEq) (congrArg fL hyEq) uL vL (by
      have he : e'.edge = (ULift.up (SSet.opObjEquiv.symm p) :
          (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋1⦌) := by
        apply ULift.ext; exact (Equiv.symm_apply_apply _ _).symm
      exact congrArg (fun z : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋1⦌ ↦
        (leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋1⦌)
          ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋1⦌) z)) he)
  have hMapEqR :
      (SSet.mapHomotopyCategory (BirepresentableDiagrams C D).ι).map
        ((SSet.mapHomotopyCategory
          (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u})) ≫
            rightAdjointPairing C D)).map (SSet.HomotopyCategory.homMk e')) =
      eqToHom (congrArg (fun z ↦ SSet.HomotopyCategory.mk
        ((rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
          ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋0⦌) z)))
        hxEq) ≫
      (SSet.mapHomotopyCategory (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)).map
        (SSet.HomotopyCategory.homMk
          ((pairedOpEdge p).map
            (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
              opFunctorCompOpFunctorIso.hom.app
                (AdjointFunctorCategories.FunRight C D : SSet.{u}))))) ≫
      eqToHom (congrArg (fun z ↦ SSet.HomotopyCategory.mk
        ((rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
          ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋0⦌) z)))
        hyEq.symm) := by
    let uR := (e'.map (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
      opFunctorCompOpFunctorIso.hom.app
        (AdjointFunctorCategories.FunRight C D : SSet.{u})) ≫
      rightAdjointPairing C D)).map (BirepresentableDiagrams C D).ι
    let vR := ((pairedOpEdge p).map
      (U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
        opFunctorCompOpFunctorIso.hom.app
          (AdjointFunctorCategories.FunRight C D : SSet.{u})))).map
      (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι)
    let fR := fun z : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌ ↦
      (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
        ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
          opFunctorCompOpFunctorIso.hom.app
            (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋0⦌) z)
    change SSet.HomotopyCategory.homMk uR = _ ≫ SSet.HomotopyCategory.homMk vR ≫ _
    exact hcast (congrArg fR hxEq) (congrArg fR hyEq) uR vR (by
      have he : e'.edge = (ULift.up (SSet.opObjEquiv.symm p) :
          (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋1⦌) := by
        apply ULift.ext; exact (Equiv.symm_apply_apply _ _).symm
      exact congrArg (fun z : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋1⦌ ↦
        (rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋1⦌)
          ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
            opFunctorCompOpFunctorIso.hom.app
              (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋1⦌) z)) he)
  rw [hMapEqL, hMapEqR]
  have hconj : ∀ (F G : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌ →
        (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).HomotopyCategory)
      (η : ∀ a, F a ⟶ G a) {a b : (U.obj (AdjointFunctorCategories.Paired D C).op) _⦋0⦌}
      (hab : a = b),
      η a = eqToHom (congrArg F hab) ≫ η b ≫ eqToHom (congrArg G hab.symm) := by
    rintro F G η a _ rfl; simp
  have hpx' := hconj
    (fun z ↦ SSet.HomotopyCategory.mk
      ((leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
        ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋0⦌) z)))
    (fun z ↦ SSet.HomotopyCategory.mk
      ((rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
        ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
          opFunctorCompOpFunctorIso.hom.app
            (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋0⦌) z)))
    (fun z ↦ (pairedVertexAmbientIso (SSet.opObjEquiv z.down)).hom) hxEq
  have hpy' := hconj
    (fun z ↦ SSet.HomotopyCategory.mk
      ((leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
        ((U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C))).app (op ⦋0⦌) z)))
    (fun z ↦ SSet.HomotopyCategory.mk
      ((rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι).app (op ⦋0⦌)
        ((U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
          opFunctorCompOpFunctorIso.hom.app
            (AdjointFunctorCategories.FunRight C D : SSet.{u}))).app (op ⦋0⦌) z)))
    (fun z ↦ (pairedVertexAmbientIso (SSet.opObjEquiv z.down)).hom) hyEq
  rw [hpx', hpy']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((SSet.mapHomotopyCategory _).map _),
    ← Category.assoc ((pairedVertexAmbientIso _).hom)]
  exact congrArg (eqToHom _ ≫ · ≫ eqToHom _) hNat

set_option backward.isDefEq.respectTransparency false in
/-- For any section `s : Funᴸ(D, C) ⟶ Paired D C` of `leftEndpoint D C`, the induced comparison
`s ≫ rightEndpoint D C : Funᴸ(D, C) ⟶ Funᴿ(C, D)ᵒᵖ` intertwines `leftAdjointPairing C D` and
`rightAdjointPairing C D` up to natural isomorphism on homotopy categories. -/
theorem adjointComparisonSection_homotopyCategoryNatIso (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory]
    (s : (AdjointFunctorCategories.FunLeft D C : SSet.{u}) ⟶
      AdjointFunctorCategories.Paired D C)
    (hs : s ≫ AdjointFunctorCategories.leftEndpoint D C = 𝟙 _) :
    Nonempty
      (SSet.mapHomotopyCategory (leftAdjointPairing C D) ≅
       SSet.mapHomotopyCategory
         ((SSet.uliftFunctor.{u + 1, u}).map
             (opFunctor.map (s ≫ AdjointFunctorCategories.rightEndpoint D C) ≫
               opFunctorCompOpFunctorIso.hom.app _) ≫
           rightAdjointPairing C D)) := by
  obtain ⟨e⟩ := pairedEndpoints_homotopyCategoryNatIso C D
  let w := CategoryTheory.Functor.isoWhiskerLeft
    (SSet.mapHomotopyCategory (U.map (opFunctor.map s))) e
  have hComp : ∀ {A B E : SSet.{u + 1}} (u : A ⟶ B) (v : B ⟶ E),
      SSet.mapHomotopyCategory u ⋙ SSet.mapHomotopyCategory v ≅
        SSet.mapHomotopyCategory (u ≫ v) := fun u v ↦
    SSet.Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by
      simp [Category.id_comp, Category.comp_id]; rfl)
  have hL : U.map (opFunctor.map s) ≫
      U.map (opFunctor.map (AdjointFunctorCategories.leftEndpoint D C)) ≫
      leftAdjointPairing C D = leftAdjointPairing C D := by
    rw [← U.map_comp_assoc, ← opFunctor.map_comp, hs, opFunctor.map_id, U.map_id, Category.id_comp]
  have hR : U.map (opFunctor.map s) ≫
      U.map (opFunctor.map (AdjointFunctorCategories.rightEndpoint D C) ≫
        opFunctorCompOpFunctorIso.hom.app _) ≫
      rightAdjointPairing C D =
      U.map (opFunctor.map (s ≫ AdjointFunctorCategories.rightEndpoint D C) ≫
        opFunctorCompOpFunctorIso.hom.app _) ≫
      rightAdjointPairing C D := by
    rw [← U.map_comp_assoc, opFunctor.map_comp, Category.assoc]
  exact ⟨(eqToIso (congrArg SSet.mapHomotopyCategory hL.symm)) ≪≫
    (hComp _ _).symm ≪≫ w ≪≫ (hComp _ _) ≪≫
    (eqToIso (congrArg SSet.mapHomotopyCategory hR))⟩

/-- **HTT Proposition 5.2.6.2 (compatible with actual pairings)**:
there exists a categorical equivalence `F : Funᴸ(D, C) ⟶ Funᴿ(C, D)ᵒᵖ` (from
`AdjointFunctorCategories.TwistedAttachment.relativeComparison`) whose opposite intertwines
`leftAdjointPairing C D` and `rightAdjointPairing C D` up to natural isomorphism on homotopy
categories. -/
theorem exists_adjointFunctorEquivalence_compatible_with_pairings (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    ∃ F : (AdjointFunctorCategories.FunLeft D C : SSet.{u}) ⟶
        (AdjointFunctorCategories.FunRight C D : SSet.{u}).op,
      SSet.categoricalEquivalences F ∧
      Nonempty
        (SSet.mapHomotopyCategory (leftAdjointPairing C D) ≅
         SSet.mapHomotopyCategory
           ((SSet.uliftFunctor.{u + 1, u}).map
               (opFunctor.map F ≫ opFunctorCompOpFunctorIso.hom.app _) ≫
             rightAdjointPairing C D)) := by
  let B := (⊥ : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).Subcomplex)
  obtain ⟨s, hs, _, hEq⟩ := AdjointFunctorCategories.TwistedAttachment.relativeComparison B.ι
    (Subcomplex.isInitialBot.to (AdjointFunctorCategories.Paired D C))
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨s ≫ AdjointFunctorCategories.rightEndpoint D C, hEq,
    adjointComparisonSection_homotopyCategoryNatIso C D s hs⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 5.2.6.4 (naturality square on homotopy categories)**:
for any adjunction `f ⊣ g` between `D` and `D'` and any sections
`s : Funᴸ(D, C) ⟶ Paired D C` and `s' : Funᴸ(D', C) ⟶ Paired D' C` of the left endpoints, the
induced equivalences `Funᴸ(-, C)ᵒᵖ ⟶ Funᴿ(C, -)` commute with `composeLeftAdjoint` and
`composeRightAdjoint` up to natural isomorphism on homotopy categories. -/
theorem adjointComparisonSection_restrictBirepresentable_homotopyCategory
    {C D D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [D'.Quasicategory]
    {f : D ⟶ D'} {g : D' ⟶ D} (h : IsQuasicategoryLeftAdjoint f g)
    (s : (AdjointFunctorCategories.FunLeft D C : SSet.{u}) ⟶
      AdjointFunctorCategories.Paired D C)
    (hs : s ≫ AdjointFunctorCategories.leftEndpoint D C = 𝟙 _)
    (s' : (AdjointFunctorCategories.FunLeft D' C : SSet.{u}) ⟶
      AdjointFunctorCategories.Paired D' C)
    (hs' : s' ≫ AdjointFunctorCategories.leftEndpoint D' C = 𝟙 _) :
    let Φ : (AdjointFunctorCategories.FunLeft D C : SSet.{u}).op ⟶
        (AdjointFunctorCategories.FunRight C D : SSet.{u}) :=
      opFunctor.map (s ≫ AdjointFunctorCategories.rightEndpoint D C) ≫
        opFunctorCompOpFunctorIso.hom.app _
    let Φ' : (AdjointFunctorCategories.FunLeft D' C : SSet.{u}).op ⟶
        (AdjointFunctorCategories.FunRight C D' : SSet.{u}) :=
      opFunctor.map (s' ≫ AdjointFunctorCategories.rightEndpoint D' C) ≫
        opFunctorCompOpFunctorIso.hom.app _
    Nonempty
      (SSet.mapHomotopyCategory
         ((SSet.uliftFunctor.{u + 1, u}).map (Φ' ≫ composeRightAdjoint h C)) ≅
       SSet.mapHomotopyCategory
         ((SSet.uliftFunctor.{u + 1, u}).map
           (opFunctor.map (composeLeftAdjoint h C) ≫ Φ))) := by
  intro Φ Φ'
  let : (functorSimplicialSet (U.obj (C ⊗ D.op)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (BirepresentableDiagrams C D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hComp : ∀ {A B E : SSet.{u + 1}} (u : A ⟶ B) (v : B ⟶ E),
      SSet.mapHomotopyCategory u ⋙ SSet.mapHomotopyCategory v ≅
        SSet.mapHomotopyCategory (u ≫ v) := fun u v ↦
    SSet.Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by
      simp [Category.id_comp, Category.comp_id]; rfl)
  obtain ⟨e⟩ := adjointComparisonSection_homotopyCategoryNatIso C D s hs
  obtain ⟨e'⟩ := adjointComparisonSection_homotopyCategoryNatIso C D' s' hs'
  obtain ⟨hRsq⟩ :=
    (areHomotopic_rightAdjointPairing_restrictBirepresentable (C := C) h).nonempty_mapHomotopyCategory_iso
  let arm1 : SSet.mapHomotopyCategory
        (U.map (Φ' ≫ composeRightAdjoint h C) ≫ rightAdjointPairing C D) ≅
      SSet.mapHomotopyCategory
        (leftAdjointPairing C D' ≫ restrictBirepresentable h C) :=
    eqToIso (by rw [U.map_comp, Category.assoc]) ≪≫
    (hComp (U.map Φ') _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (SSet.mapHomotopyCategory (U.map Φ')) hRsq.symm ≪≫
    hComp (U.map Φ') _ ≪≫
    eqToIso (by rw [Category.assoc]) ≪≫
    (hComp (U.map Φ' ≫ rightAdjointPairing C D') _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight e'.symm (SSet.mapHomotopyCategory (restrictBirepresentable h C)) ≪≫
    hComp (leftAdjointPairing C D') _
  let arm2 : SSet.mapHomotopyCategory
        (U.map (opFunctor.map (composeLeftAdjoint h C) ≫ Φ) ≫ rightAdjointPairing C D) ≅
      SSet.mapHomotopyCategory
        (leftAdjointPairing C D' ≫ restrictBirepresentable h C) :=
    eqToIso (by rw [U.map_comp, Category.assoc]) ≪≫
    (hComp (U.map (opFunctor.map (composeLeftAdjoint h C))) _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft
      (SSet.mapHomotopyCategory (U.map (opFunctor.map (composeLeftAdjoint h C)))) e.symm ≪≫
    hComp (U.map (opFunctor.map (composeLeftAdjoint h C))) _ ≪≫
    eqToIso (congrArg SSet.mapHomotopyCategory
      (leftAdjointPairing_restrictBirepresentable (C := C) h).symm)
  let hBoth : SSet.mapHomotopyCategory (U.map (Φ' ≫ composeRightAdjoint h C)) ⋙
        SSet.mapHomotopyCategory (rightAdjointPairing C D) ≅
      SSet.mapHomotopyCategory (U.map (opFunctor.map (composeLeftAdjoint h C) ≫ Φ)) ⋙
        SSet.mapHomotopyCategory (rightAdjointPairing C D) :=
    hComp _ _ ≪≫ arm1 ≪≫ arm2.symm ≪≫ (hComp _ _).symm
  obtain ⟨hFF⟩ := (rightAdjointPairing_isFullyFaithful C D).ordinary
  refine ⟨NatIso.ofComponents (fun x ↦ hFF.preimageIso (hBoth.app x)) fun {x y} m ↦ ?_⟩
  apply hFF.map_injective
  rw [(SSet.mapHomotopyCategory (rightAdjointPairing C D)).map_comp,
    (SSet.mapHomotopyCategory (rightAdjointPairing C D)).map_comp]
  have hpi : ∀ z, (SSet.mapHomotopyCategory (rightAdjointPairing C D)).map
      (hFF.preimageIso (hBoth.app z)).hom = (hBoth.app z).hom := fun z ↦ hFF.map_preimage _
  rw [hpi y, hpi x]
  exact hBoth.hom.naturality m

end

end PairedComparison

end

end HigherToposTheory
