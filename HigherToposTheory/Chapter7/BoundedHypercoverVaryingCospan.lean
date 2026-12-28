module

public import HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
public import HigherToposTheory.Chapter7.HypercoverFixedCospanReadback
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter4.CofinalKanComplex
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping SliceClassification
open SSet.HomotopyCategory
open HypercoverDisplayedColimit HoyoisLocalizedComparison FilteredDiagonalBaseChange
open HypercoverIndex (ObjectClass)

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- Evaluating the curried cylinder at a test vertex gives the same edge as restricting
the product cylinder at that vertex. This compares the whole diagram edge. -/
private theorem curryHomotopy_vertex_edge {I T Y : SSet.{u}}
    {F G : I ⊗ T ⟶ Y} (H : SSet.Homotopy F G)
    (P : SSet.Homotopy (curry F) (curry G)) (hP : P.h = (curryHomotopy H).h) (k : T _⦋0⦌) :
    (homEdge P k).edge =
      (natTransEdge (homotopyPrecomp (lift (𝟙 I) (SSet.const k)) H)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  change lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ P.h =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry ((lift (𝟙 I) (SSet.const k) ▷
      (Δ[1] : SSet.{u})) ≫ H.h)))
  rw [hP, Equiv.symm_apply_apply]
  apply uncurry_injective
  change uncurry (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
    curry ((α_ I T (Δ[1] : SSet.{u})).inv ≫ H.h)) = _
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
  congr 1

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {X : C} (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)


public abbrev boundedActualCoefficientComposite :=
  boundedCoefficientComposite J hX a L ha hL haLex hLLex
    (boundedSourceTransportViaPrintedPairing J X)
    (boundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (boundedAugmentationTransport_isIso J hX a L ha hL haLex hLLex)

/-- At a fixed Kan test the actual varying cylinder evaluates to the restriction
of the original whole-product composite. -/
public theorem boundedActualCoefficient_testEdge (K : KanCat.{u}) :
    (homEdge (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex) (spaces.ofKan K)).edge =
      ((functorSimplicialSetEdgeEquiv _ _).symm
        (homotopyPrecomp (boundedSourceTestSlice J X K)
          (boundedActualCoefficientComposite J hX a L ha hL haLex hLLex))).edge := by
  let H := boundedActualCoefficientComposite J hX a L ha hL haLex hLLex
  let k := spaces.ofKan K
  have h := curryHomotopy_vertex_edge H (curryHomotopy H) rfl k
  have he : (homEdge (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex) k).edge =
      (homEdge (curryHomotopy H) k).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    rfl
  exact he.trans h

/-- At an original bounded-stage vertex, evaluation gives the actual product
cylinder edge at the pair of that stage with the fixed test. -/
public theorem boundedActualCoefficient_stageEdge (K : KanCat.{u}) (i : (BoundedMappingIndex J X) _⦋0⦌) :
    ((homEdge (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex) (spaces.ofKan K)).map
        (evalAtVertex i spaces.{u})).edge =
      (homEdge (boundedActualCoefficientComposite J hX a L ha hL haLex hLLex)
        ((boundedSourceTestSlice J X K).app (op ⦋0⦌) i)).edge := by
  let H := homotopyPrecomp (boundedSourceTestSlice J X K) (boundedActualCoefficientComposite J hX a L ha hL haLex hLLex)
  calc
    _ = ((natTransEdge H).map (evalAtVertex i spaces.{u})).edge :=
      congrArg ((evalAtVertex i spaces.{u}).app (op ⦋1⦌))
        (boundedActualCoefficient_testEdge J hX a L ha hL haLex hLLex K)
    _ = (homEdge H i).edge := HigherToposTheory.edge_map_evalAtVertex H i
    _ = _ := by rw [homEdge_homotopyPrecomp]


/-- For a weakly contractible index the constant colimit cone is the identity cocone.
Its universal property makes the diagonal bijective on these homotopy classes. -/
private theorem diagonalHom_bijective {I Y : SSet.{u}} [Y.Quasicategory]
    (hI : IsWeaklyContractible I) (x y : Y _⦋0⦌) :
    Function.Bijective (fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦
      (mapHomotopyCategory (diagonalFunctor I Y)).map f) := by
  let q : simplicialRightCone I ⟶ Y := SSet.const x
  have hq : colimitConeDiagram q = SSet.const x := SSet.comp_const _ _
  have hq' : colimitConeApex q = x := by
    unfold colimitConeApex q
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  let e := Edge.id ((diagonalFunctor I Y).app (op ⦋0⦌) x)
  have he : (displayedCocone q hq).edge = e.edge := by
    have hv : (diagonalFunctor I Y).app (op ⦋0⦌) x =
        SSet.functionSpaceVertexEquiv I Y (SSet.const x) :=
      (coconeDiagonal_eq_constVertex I Y x).trans
        (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv I Y _)
    rw [displayedCocone_edge]
    change SSet.yonedaEquiv (colimitConeNaturalTransformation q) =
      ((ihom I).obj Y).σ 0 ((diagonalFunctor I Y).app (op ⦋0⦌) x)
    have hid (z : ((ihom I).obj Y) _⦋0⦌) :
        SSet.yonedaEquiv (SSet.const z : (Δ[1] : SSet.{u}) ⟶ _) = ((ihom I).obj Y).σ 0 z := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rw [← hid]
    apply congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ (ihom I).obj Y ↦ SSet.yonedaEquiv f)
    apply uncurry_injective
    rw [colimitConeNaturalTransformation, uncurry_curry, show q = SSet.const x from rfl,
      SSet.comp_const, hv]
    exact ((const_functionSpaceVertexEquiv_uncurry (SSet.const x : I ⟶ Y) Δ[1]).trans
      (SSet.comp_const _ _)).symm
  have hd : homMk (displayedCocone q hq) =
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I Y x).symm) ≫
        (mapHomotopyCategory (diagonalFunctor I Y)).map (eqToHom (congrArg HomotopyCategory.mk hq'.symm)) := by
    have hh := HypercoverDisplayedColimit.homMk_transport (displayedCocone q hq) e he
    rw [HomotopyCategory.homMk_id, Category.id_comp, eqToHom_map] at *
    exact hh
  have hb := displayedCocone_bijective q (isColimitDiagram_const_of_isWeaklyContractible hI x) hq y
  let u : HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg HomotopyCategory.mk hq')
  let v : HomotopyCategory.mk (coconeDiagramVertex (SSet.const x : I ⟶ Y)) ≅
      HomotopyCategory.mk ((diagonalFunctor I Y).app (op ⦋0⦌) x) :=
    eqToIso (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I Y x).symm)
  let D := mapHomotopyCategory (diagonalFunctor I Y)
  let g := fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦ v.hom ≫ D.map f
  have hg : Function.Bijective g := by
    have hh : _ = g := funext fun f ↦ by
      change homMk (displayedCocone q hq) ≫ D.map (u.hom ≫ f) = g f
      rw [hd]
      change (v.hom ≫ D.map u.inv) ≫ D.map (u.hom ≫ f) = _
      rw [Category.assoc, ← D.map_comp, u.inv_hom_id_assoc]
    exact hh ▸ (hb.comp u.homFromEquiv.symm.bijective)
  have hh : (v.homFromEquiv ∘ g) = (fun f ↦ D.map f) := funext fun f ↦
    v.inv_hom_id_assoc (D.map f)
  exact hh ▸ (v.homFromEquiv.bijective.comp hg)

/-- A specified isomorphism of constant diagrams determines an isomorphism of the
two original constant apex objects. -/
private def constantColimitApexIso {I Y : SSet.{u}} [Y.Quasicategory]
    (hI : IsWeaklyContractible I) {x y : Y _⦋0⦌}
    (b : (mapHomotopyCategory (diagonalFunctor I Y)).obj (HomotopyCategory.mk x) ≅
      (mapHomotopyCategory (diagonalFunctor I Y)).obj (HomotopyCategory.mk y)) :
    HomotopyCategory.mk x ≅ HomotopyCategory.mk y := by
  let D := mapHomotopyCategory (diagonalFunctor I Y)
  let e := Equiv.ofBijective _ (diagonalHom_bijective hI x y)
  let e' := Equiv.ofBijective _ (diagonalHom_bijective hI y x)
  refine ⟨e.symm b.hom, e'.symm b.inv,
    (diagonalHom_bijective hI x x).injective ?_, (diagonalHom_bijective hI y y).injective ?_⟩
  · change D.map (_ ≫ _) = D.map (𝟙 _)
    rw [D.map_comp, D.map_id]
    exact (congrArg₂ (· ≫ ·) (e.apply_symm_apply b.hom) (e'.apply_symm_apply b.inv)).trans b.hom_inv_id
  · change D.map (_ ≫ _) = D.map (𝟙 _)
    rw [D.map_comp, D.map_id]
    exact (congrArg₂ (· ≫ ·) (e'.apply_symm_apply b.inv) (e.apply_symm_apply b.hom)).trans b.inv_hom_id

private theorem constantColimitApexIso_hom {I Y : SSet.{u}} [Y.Quasicategory]
    (hI : IsWeaklyContractible I) {x y : Y _⦋0⦌}
    (b : (mapHomotopyCategory (diagonalFunctor I Y)).obj (HomotopyCategory.mk x) ≅
      (mapHomotopyCategory (diagonalFunctor I Y)).obj (HomotopyCategory.mk y)) :
    (mapHomotopyCategory (diagonalFunctor I Y)).map (constantColimitApexIso hI b).hom = b.hom :=
  (Equiv.ofBijective _ (diagonalHom_bijective hI x y)).apply_symm_apply b.hom


variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (replacement : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations (Cᵒᵖ ⥤ SSet.{u})))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)

private def originalBoundedComparisonAt (K : KanCat.{u}) :=
  homotopyPrecomp (boundedInclusionOp J X)
    (comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K)

private theorem originalBoundedComparisonAt_readback (K : KanCat.{u}) :
    natTransHom (originalBoundedComparisonAt J M replacement hMcof hMw (X := X) K) =
      natTransHom (restrictConstantHomotopy (boundedInclusionOp J X)
        (comparisonCylinder (X := X) M replacement hMcof hMw K)) ≫
        eqToHom (congrArg functorHomotopyObj
          (SSet.comp_const (boundedInclusionOp J X) (value M replacement (X := X) K)).symm) := by
  let i := boundedInclusionOp J X
  let q := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
  let hc := SSet.comp_const i (value M replacement (X := X) K)
  rw [← natTransWhiskerLeft_natTransHom i rfl rfl q
      (originalBoundedComparisonAt J M replacement hMcof hMw K) rfl,
    ← natTransWhiskerLeft_natTransHom i rfl hc q
      (restrictConstantHomotopy i q) rfl]
  simp only [natTransWhiskerLeft, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem originalBoundedComparison_class (K : KanCat.{u}) :
    natTransHom (originalBoundedComparisonAt J M replacement hMcof hMw (X := X) K) ≫
      natTransHom (originalAugmentationAt J X M replacement K) =
        natTransHom (originalCoefficientAt J X M replacement K) := by
  let i := boundedInclusionOp J X
  let q := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
  let A := augmentationHomotopy (J := J) (X := X) M replacement K
  let B := coefficientHomotopy (J := J) (X := X) M replacement K
  obtain ⟨t⟩ := comparisonCylinder_triangle (J := J) (X := X) M replacement hMcof hMw K
  have ht : natTransHom q ≫ natTransHom A = natTransHom B :=
    HomotopyCategory.homMk_comp_homMk t
  have hi := congrArg (natTransWhiskerLeft i rfl rfl) ht
  rw [natTransWhiskerLeft_comp i rfl rfl rfl,
    natTransWhiskerLeft_natTransHom i rfl rfl q
      (originalBoundedComparisonAt J M replacement hMcof hMw K) rfl,
    natTransWhiskerLeft_natTransHom i rfl rfl A (originalAugmentationAt J X M replacement K) rfl,
    natTransWhiskerLeft_natTransHom i rfl rfl B (originalCoefficientAt J X M replacement K) rfl] at hi
  exact hi

/-- The fixed-test triangle identifies the full restricted varying cylinder with the
original fixed cylinder, before taking the colimit. -/
private theorem varyingFixedCospan_class (K : KanCat.{u})
    (B : FixedCospanReadback J X a L ha hL M replacement hX haLex hLLex
      (boundedAugmentationTransport J hX a L ha hL haLex hLLex) K) :
    natTransHom (homotopyPrecomp (testSlice J X K) (boundedActualCoefficientComposite J hX a L ha hL haLex hLLex)) ≫
      B.augmentationSourceIso.hom =
      natTransHom (homotopyPrecomp (testSlice J X K) (boundedSourceTransportViaPrintedPairing J X)) ≫ B.sourceIso.hom ≫
        natTransHom (originalBoundedComparisonAt J M replacement hMcof hMw (X := X) K) := by
  let source := boundedSourceTransportViaPrintedPairing J X
  let s := testSlice J X K
  let A := boundedAugmentationTransport J hX a L ha hL haLex hLLex
  let H := boundedActualCoefficientComposite J hX a L ha hL haLex hLLex
  let U := boundedCoefficientUnit J (X := X) a L ha hL
  let A₀ := originalAugmentationAt J X M replacement K
  have h := congrArg (natTransWhiskerLeft s rfl rfl)
    (boundedCoefficientComposite_class J hX a L ha hL haLex hLLex source A
      (boundedAugmentationTransport_isIso J hX a L ha hL haLex hLLex))
  have h' : natTransHom (homotopyPrecomp s H) ≫ natTransHom (homotopyPrecomp s A) =
      natTransHom (homotopyPrecomp s source) ≫ natTransHom (intrinsicCoefficientAt J X a L ha hL K) := by
    change natTransWhiskerLeft s rfl rfl (natTransHom H ≫ natTransHom A) =
      natTransWhiskerLeft s rfl rfl (natTransHom source ≫ natTransHom U) at h
    rw [natTransWhiskerLeft_comp s rfl rfl rfl,
      natTransWhiskerLeft_comp s rfl rfl rfl,
      natTransWhiskerLeft_natTransHom s rfl rfl H (homotopyPrecomp s H) rfl,
      natTransWhiskerLeft_natTransHom s rfl rfl A (homotopyPrecomp s A) rfl,
      natTransWhiskerLeft_natTransHom s rfl rfl source (homotopyPrecomp s source) rfl,
      natTransWhiskerLeft_natTransHom s rfl rfl U (intrinsicCoefficientAt J X a L ha hL K) rfl] at h
    exact h
  have hA : natTransHom (homotopyPrecomp s A) ≫ B.targetIso.hom =
      B.augmentationSourceIso.hom ≫ natTransHom A₀ := B.augmentation_comm
  have hU : natTransHom (intrinsicCoefficientAt J X a L ha hL K) ≫ B.targetIso.hom =
      B.sourceIso.hom ≫ natTransHom (originalCoefficientAt J X M replacement K) := B.unit_comm
  have : IsIso (natTransHom (homotopyPrecomp s A)) :=
    isIso_homMk_of_homEdge _ fun v ↦ by
      rw [homEdge_homotopyPrecomp]
      exact boundedAugmentationTransport_isIso J hX a L ha hL haLex hLLex _
  have : IsIso (B.augmentationSourceIso.hom ≫ natTransHom A₀) := hA ▸ inferInstance
  have : IsIso (natTransHom A₀) :=
    IsIso.of_isIso_comp_left B.augmentationSourceIso.hom _
  change natTransHom (homotopyPrecomp s H) ≫ B.augmentationSourceIso.hom =
    natTransHom (homotopyPrecomp s source) ≫ B.sourceIso.hom ≫ _
  apply (cancel_mono (natTransHom A₀)).1
  simp only [Category.assoc]
  rw [← hA, reassoc_of% h', hU]
  exact congrArg (fun f ↦ natTransHom (homotopyPrecomp s source) ≫ B.sourceIso.hom ≫ f)
    (originalBoundedComparison_class J M replacement hMcof hMw K).symm

private abbrev restrictedActualComposite (K : KanCat.{u}) :=
  homotopyPrecomp (testSlice J X K) (boundedActualCoefficientComposite J hX a L ha hL haLex hLLex)

private abbrev actualCoefficientTestEdge (K : KanCat.{u}) :=
  homEdge (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex) (spaces.ofKan K)

include hX a L ha hL haLex hLLex in
private theorem actualCoefficientTest_source (K : KanCat.{u}) :
    HomotopyCategory.mk ((boundedMappingDiagram J X).app (op ⦋0⦌) (spaces.ofKan K)) =
      functorHomotopyObj (testSlice J X K ≫ uncurry (boundedMappingDiagram J X)) := by
  let e := actualCoefficientTestEdge J hX a L ha hL haLex hLLex K
  let f := natTransEdge (restrictedActualComposite J hX a L ha hL haLex hLLex K)
  exact congrArg HomotopyCategory.mk (e.src_eq.symm.trans
    ((congrArg (((ihom (BoundedMappingIndex J X)).obj spaces.{u}).δ 1)
      (boundedActualCoefficient_testEdge J hX a L ha hL haLex hLLex K)).trans f.src_eq))

private theorem actualCoefficientTest_target (K : KanCat.{u}) :
    functorHomotopyObj (testSlice J X K ≫ boundedAugmentationSource J hX a L ha hL haLex hLLex) =
      (mapHomotopyCategory (diagonalFunctor (BoundedMappingIndex J X) spaces.{u})).obj
        (HomotopyCategory.mk ((namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) (spaces.ofKan K))) := by
  let e := actualCoefficientTestEdge J hX a L ha hL haLex hLLex K
  let f := natTransEdge (restrictedActualComposite J hX a L ha hL haLex hLLex K)
  exact congrArg HomotopyCategory.mk (f.tgt_eq.symm.trans
    ((congrArg (((ihom (BoundedMappingIndex J X)).obj spaces.{u}).δ 0)
      (boundedActualCoefficient_testEdge J hX a L ha hL haLex hLLex K).symm).trans e.tgt_eq))

private theorem transport_fixed_square {A : Type*} [Category A] {v v' w x' x y : A}
    (p : v ≅ v') (q : x' ≅ x) (s : v' ≅ w) (b : x' ≅ y) (f : v' ⟶ x') (d : w ⟶ y)
    (h : f ≫ b.hom = s.hom ≫ d) :
    (p.hom ≫ f ≫ q.hom) ≫ (q.symm ≪≫ b).hom = (p ≪≫ s).hom ≫ d := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, h]

/-- The installed fixed unit and augmentation squares determine the whole
diagram square for the actual varying comparison. -/
public theorem actualFixedDiagramSquare_of_cospan (K : KanCat.{u})
    (R : FixedCospanReadback J X a L ha hL M replacement hX haLex hLLex
      (boundedAugmentationTransport J hX a L ha hL haLex hLLex) K) :
    ActualFixedDiagramSquare J hX a L ha hL haLex hLLex M replacement hMcof hMw K := by
  let I := BoundedMappingIndex J X
  let i := boundedInclusionOp J X
  let y := value M replacement (X := X) K
  let x := (namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) (spaces.ofKan K)
  let p := actualCoefficientTest_source J hX a L ha hL haLex hLLex K
  let q := actualCoefficientTest_target J hX a L ha hL haLex hLLex K
  let H := restrictedActualComposite J hX a L ha hL haLex hLLex K
  let s := fixedBoundedSourceTransportIso J X K ≪≫ R.sourceIso
  let m := natTransHom (restrictConstantHomotopy i (comparisonCylinder (X := X) M replacement hMcof hMw K)) ≫
    eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} y).symm)
  let c := eqToIso (congrArg functorHomotopyObj (SSet.comp_const i y)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} y).symm)
  let b := R.augmentationSourceIso ≪≫ c
  have hI : IsKappaFiltered I Cardinal.aleph0.{u} :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
        ((isKappaFiltered_iff_shared _ _).1 (smallBoundedIndex_op_filtered (ObjectClass.split J X))))
  let D := mapHomotopyCategory (diagonalFunctor I spaces.{u})
  let t : HomotopyCategory.mk x ≅ HomotopyCategory.mk y :=
    constantColimitApexIso hI.isWeaklyContractible ((eqToIso q).symm ≪≫ b)
  have hc : natTransHom (originalBoundedComparisonAt J M replacement hMcof hMw (X := X) K) ≫ c.hom = m := by
    rw [originalBoundedComparisonAt_readback]
    change (_ ≫ (eqToIso (congrArg functorHomotopyObj (SSet.comp_const i y))).inv) ≫
      (eqToIso (congrArg functorHomotopyObj (SSet.comp_const i y))).hom ≫ _ = m
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hT : natTransHom H ≫ b.hom = s.hom ≫ m := by
    simp only [b, s, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc (natTransHom H),
      varyingFixedCospan_class J hX a L ha hL haLex hLLex M replacement hMcof hMw K R,
      fixedBoundedSourceTransportIso_hom]
    simp only [Category.assoc, hc, testSlice, boundedSourceTestSlice]
  have he : homMk (actualCoefficientTestEdge J hX a L ha hL haLex hLLex K) =
      eqToHom p ≫ natTransHom H ≫ eqToHom q :=
    HypercoverDisplayedColimit.homMk_transport _ (natTransEdge H)
      (boundedActualCoefficient_testEdge J hX a L ha hL haLex hLLex K)
  refine ⟨eqToIso p ≪≫ s, t, ?_⟩
  change homMk (actualCoefficientTestEdge J hX a L ha hL haLex hLLex K) ≫ D.map t.hom = _
  rw [he, constantColimitApexIso_hom]
  exact transport_fixed_square (eqToIso p) (eqToIso q) s b (natTransHom H) m hT

/-- The named augmentation fills in the second leg at the given literal fixed
coefficient square, then the varying comparison uses the resulting cospan. -/
public theorem actualFixedDiagramSquare_of_coefficientReadback (K : KanCat.{u})
    (B : FixedCoefficientReadback J X a L ha hL M replacement K) :
    ActualFixedDiagramSquare J hX a L ha hL haLex hLLex M replacement hMcof hMw K :=
  actualFixedDiagramSquare_of_cospan J hX a L ha hL haLex hLLex M replacement hMcof hMw K
    (boundedAugmentationFixedCospanReadback J X a L ha hL M replacement hX haLex hLLex hMcof hMw K B)

end

end HigherToposTheory.HoyoisTestSpaceNaturality
