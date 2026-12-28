module

public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
public import HigherToposTheory.Chapter7.ToposShape.CartesianUndercategoryTransport
public import HigherToposTheory.Chapter7.ToposShape.VaryingRepresentableSlices
public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping

import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter3.PrescribedVertexHomotopies
import HigherToposTheory.Chapter3.UnmarkedCartesianEquivalence
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactDiagramUndercategories
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SmallSheavesOnTopos
import HigherToposTheory.Chapter7.ToposShape.CoherentShapeComparison
import all HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Representability of `coherentShapeFunctor` on representable pro-spaces (HTT Remark 7.1.6.15, Milestone 1)

This module assembles the full natural mapping-space equivalence and representability theorem for
the coherent shape functor `coherentShapeFunctor : rTop.{u} ⟶ proSpacesLifted.{u}` at every
representable pro-space `spacesToProSpacesLifted.{u} (ULift.up K)`:

1. Pulls back `rightFibrationZigzag_lTopSlice_to_universalSections K` (over `(LTop.{u}).op`) along
   `rTopOverSpacesProjection ≫ rTopToLTopOp` and passes to left fibrations over `(RTop_{/𝒮})ᵒᵖ`.
2. Uses `ClassifiesSameToposFibration rTopOpToLTop (opFunctorCompOpFunctorIso.hom.app rTop.{u})`
   from `LTopRTopDuality` to identify `(pullback lTopMarkedFibration.hom.hom rTopToLTopOp).op` with
   `rTopUniversalProjection.{u}` as bicartesian fibrations over `(rTop.{u}).op`, transporting the
   Cartesian space section `lTopCartesianSpaceSection K` to a coCartesian section whose restriction
   to `(RTop_{/𝒮})ᵒᵖ` is homotopic to the `t = 1` face of `shapeCocartesianLift` / `shapeCartesianLift`.
3. Applies `leftFibrationCovariantZigzag_fixedSource_of_cartesianCylinder` along `shapeCartesianLift`
   and `leftFibrationCovariantZigzag_fiber_undercategory_of_isInitial` on `rTopSpacesFiber ↪ E` to
   land at the pointed-spaces pullback of `shapeOverSpacesOp ≫ U.map (proSpaceFunctors.ι ≫ eval_K)`.
4. Uses the Yoneda evaluation equivalence `printedYonedaEvaluation_corepresentable` to identify this
   with the pullback of `(proSpacesLifted.{u}.op)_{y_Kᵒᵖ /}` along `(shapeOverSpaces)ᵒᵖ`.
5. Pulls back along `(rTopOverSpacesSection)ᵒᵖ` to obtain the **Milestone 1 main theorems**:
   * `leftFibrationCovariantZigzag_op_rTopOver_spaceSlice_rightComma_coherentShape`
   * `exists_covariantHEquivalence_op_rTopOver_spaceSlice_rightComma_coherentShape`
   * `exists_final_rightComma_coherentShape_over_spaceSliceVertex`
   * `isRepresentableRightFibration_rightComma_coherentShape_representable`
   * `exists_mappingSpace_equivalence_rTop_spaceSlice_proSpaces`
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

local instance : SSet.opFunctor.{v}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor

private theorem yonedaEquiv_map_local {X : SSet.{v}} {m n : SimplexCategory} (φ : n ⟶ m)
    (f : Δ[m.len] ⟶ X) :
    X.map φ.op (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.map φ ≫ f) := by
  have hNat := NatTrans.naturality_apply f φ.op (stdSimplex.objEquiv.symm (𝟙 m))
  rw [SSet.yonedaEquiv_comp]
  exact hNat.symm.trans (congrArg (f.app (op n)) (by apply stdSimplex.objEquiv.injective; ext i; rfl))

private theorem yonedaEquiv_symm_map_local {X : SSet.{v}} {m n : SimplexCategory} (φ : n ⟶ m)
    (σ : X.obj (op m)) :
    stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm (X.map φ.op σ) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_map_local, Equiv.apply_symm_apply]

private theorem geometric_rightMap_of_categorical {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (hf : SSet.categoricalEquivalences f) (x y : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) := by
  have hff : SimplicialMap.IsFullyFaithful f :=
    ((SimplicialMap.isGeometricEquivalence_iff f).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1
  have hShared := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1
    hff x y
  have hNat := rightMappingSpaceIso_naturality f x y
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
    (rightMappingSpaceIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom).1
  rw [hNat]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hShared)

private def overPullbackEqIso {S T : SSet.{v}} {f g : S ⟶ T} (h : f = g) (X : Over T) :
    (Over.pullback f).obj X ≅ (Over.pullback g).obj X := by
  subst h; exact Iso.refl _

private theorem nonempty_vertex_iso_of_areHomotopic_const {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : AreHomotopic (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) (SSet.const y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  simpa using h.nonempty_iso_app (stdSimplex.obj₀Equiv.symm 0)

private theorem pre_comp_evalAtVertex {A B C : SSet.{v}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (MonoidalClosed.pre f).app C ≫ evalAtVertex a C = evalAtVertex (f.app (op ⦋0⦌) a) C := by
  dsimp only [evalAtVertex, PointwiseIsomorphisms.evaluation]
  rw [← Category.assoc]
  have hLift : (MonoidalClosed.pre f).app C ≫ lift (SSet.const a) (𝟙 ((ihom A).obj C)) =
      lift (SSet.const a) (𝟙 ((ihom B).obj C)) ≫ (A ◁ (MonoidalClosed.pre f).app C) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        lift_fst, lift_fst, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        lift_snd, lift_snd_assoc, Category.id_comp, Category.comp_id]
  rw [hLift, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev B).app C) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, lift_fst_assoc,
      SSet.const_comp, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, lift_snd, lift_snd]

private theorem curry_comp_evalAtVertex {A B C : SSet.{v}} (f : A ⊗ C ⟶ B) (a : A _⦋0⦌) :
    curry f ≫ evalAtVertex a B = lift (SSet.const a) (𝟙 C) ≫ f := by
  rw [comp_evalAtVertex, MonoidalClosed.uncurry_curry]

private theorem leftCylinderEndpoint_whiskerLeft {A B : SSet.{v}} (i : Fin 2) (f : A ⟶ B) :
    leftCylinderEndpoint i A ≫ ((Δ[1] : SSet.{v}) ◁ f) = f ≫ leftCylinderEndpoint i B := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [leftCylinderEndpoint, leftCylinderEndpoint, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, lift_fst, lift_fst, SSet.comp_const]
  · simp [leftCylinderEndpoint]

private theorem opCyl_edge_eq {S : SSet.{v}} (a : S.op _⦋0⦌) :
    let opCyl : (Δ[1] : SSet.{v}) ⊗ S.op ≅ ((Δ[1] : SSet.{v}) ⊗ S).op :=
      (tensorIso (stdSimplex.opIso ⦋1⦌).symm (Iso.refl S.op)) ≪≫
        (prodComparisonIso SSet.opFunctor Δ[1] S).symm
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const a) ≫ opCyl.hom =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (opObjEquiv a))) := by
  intro opCyl
  apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] S).hom).1
  have hCancel : opCyl.hom ≫ (prodComparisonIso SSet.opFunctor Δ[1] S).hom =
      (stdSimplex.opIso ⦋1⦌).inv ⊗ₘ 𝟙 S.op := by
    dsimp only [opCyl, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, hCancel]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp,
      Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst,
      Category.assoc, ← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, Category.comp_id]
  · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd,
      Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd,
      Category.assoc, ← SSet.opFunctor.map_comp, lift_snd]
    have hC : SSet.opFunctor.map (SSet.const (opObjEquiv a) : (Δ[1] : SSet.{v}) ⟶ S) =
        SSet.const a := by
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro y; rfl
    rw [hC, SSet.comp_const]

private abbrev evalULift := SSet.uliftFunctor.{u + 2, u + 1}

private def evalTensorLift (X : SSet.{u + 1}) (n : SimplexCategory) :
    evalULift.obj (X ⊗ stdSimplex.obj n) ≅ evalULift.obj X ⊗ stdSimplex.obj n :=
  uliftProdIso.{u + 1, u + 2} X (stdSimplex.obj n) ≪≫
    tensorIso (Iso.refl (evalULift.obj X)) (uliftStdIso.{u + 1, u + 2} n)

set_option backward.isDefEq.respectTransparency false in
private theorem uliftIhomIso_inv_app_simplex {X Y : SSet.{u + 1}} (n : SimplexCategory)
    (σ : ((ihom X).obj Y).obj (op n)) :
    (uliftIhomIso.{u + 1, u + 2} X Y).inv.app (op n) (ULift.up σ) =
      SSet.yonedaEquiv (curry ((evalTensorLift X n).inv ≫ evalULift.map (uncurry (SSet.yonedaEquiv.symm σ)))) := by
  change SSet.yonedaEquiv (curry (((evalTensorLift X n).inv ≫ evalULift.map (uncurry (SSet.yonedaEquiv.symm σ))) ≫ 𝟙 _)) = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem uliftIhomIso_inv_evalAtVertex {X Y : SSet.{u + 1}} (x : X _⦋0⦌) :
    (uliftIhomIso.{u + 1, u + 2} X Y).inv ≫ evalAtVertex (ULift.up x : (evalULift.obj X) _⦋0⦌) (evalULift.obj Y) =
      evalULift.map (evalAtVertex x Y) := by
  let xU : (evalULift.obj X) _⦋0⦌ := ULift.up x
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨σ⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftIhomIso_inv_app_simplex]
  have hEval {A B : SSet.{u + 2}} (t : A _⦋0⦌) (g : stdSimplex.obj n ⟶ (ihom A).obj B) :
      (evalAtVertex t B).app (op n) (SSet.yonedaEquiv g) =
        SSet.yonedaEquiv (lift (SSet.const t) (𝟙 (stdSimplex.obj n)) ≫ uncurry g) := by
    rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex]
  rw [hEval, uncurry_curry, ← Category.assoc]
  have hLift : lift (SSet.const xU) (𝟙 (stdSimplex.obj n)) ≫ (evalTensorLift X n).inv =
      (uliftStdIso.{u + 1, u + 2} n).inv ≫
        evalULift.map (lift (SSet.const x) (𝟙 (stdSimplex.obj n))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  rw [hLift, Category.assoc, ← Functor.map_comp, SSet.yonedaEquiv_comp]
  change ULift.up (SSet.yonedaEquiv
    (lift (SSet.const x) (𝟙 (stdSimplex.obj n)) ≫ uncurry (SSet.yonedaEquiv.symm σ))) =
      ULift.up ((evalAtVertex x Y).app (op n) σ)
  congr 1

private theorem uliftIhomIso_hom_evalAtVertex {X Y : SSet.{u + 1}} (x : X _⦋0⦌) :
    (uliftIhomIso.{u + 1, u + 2} X Y).hom ≫ evalULift.map (evalAtVertex x Y) =
      evalAtVertex (ULift.up x : (evalULift.obj X) _⦋0⦌) (evalULift.obj Y) := by
  rw [← uliftIhomIso_inv_evalAtVertex x, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaVertex_eq_printedCovariantYonedaRestriction (K : spaces.{u} _⦋0⦌) :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let ι_op : spaces.{u}.op.op ⟶ spaces.{u} := (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom
    (functionSpaceVertexEquiv (U.obj spaces.{u}.op.op) spaces.{u + 1}).symm
      (printedYonedaVertex (opObjEquiv.symm K)) =
      U.map ι_op ≫ printedCovariantYonedaRestriction K := by
  intro U ι_op
  change printedYonedaPresheaf (opObjEquiv.symm K) = U.map ι_op ≫ printedCovariantYonedaRestriction K
  rw [printedYonedaPresheaf_eq_restriction]
  dsimp only [printedCovariantYonedaRestriction]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ printedYonedaMap spaces.{u}.op) ?_
  have hProd := isLimitOfPreserves SSet.uliftFunctor.{u + 2, u + 1}
    (tensorProductIsBinaryProduct spaces.{u}.op.op spaces.{u}.op)
  refine hProd.hom_ext fun j ↦ ?_
  rcases j with ⟨_ | _⟩
  · change _ ≫ U.map (fst _ _) = _ ≫ U.map (fst _ _)
    rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst, Category.assoc, ← U.map_comp,
      ← U.map_comp, lift_fst, Iso.hom_inv_id, U.map_id]
  · change _ ≫ U.map (snd _ _) = _ ≫ U.map (snd _ _)
    rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd, Category.assoc, ← U.map_comp,
      ← U.map_comp, lift_snd]
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro a; rfl

private def pointOverOpIsoPointUnder {C : SSet.{v}} (x : C _⦋0⦌) :
    Over.mk (SSet.opFunctor.map (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))) ≅
    Over.mk (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let q : (Δ[0] : SSet.{v}) ⟶ C.op := SSet.const (opObjEquiv.symm x)
  have h1 : (stdSimplex.opIso ⦋0⦌).hom ≫ q = SSet.opFunctor.map p ≫ 𝟙 C.op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
  have h2 : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map p = q ≫ 𝟙 C.op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
  let c1 : simplicialUndercategory (SSet.opFunctor.map p) ⟶ simplicialUndercategory q :=
    simplicialUndercategoryChange (r := q) (SSet.opFunctor.map p) (stdSimplex.opIso ⦋0⦌).inv (𝟙 C.op)
      (by rw [Category.comp_id]; exact h2.trans (Category.comp_id _))
  let c2 : simplicialUndercategory q ⟶ simplicialUndercategory (SSet.opFunctor.map p) :=
    simplicialUndercategoryChange (r := SSet.opFunctor.map p) q (stdSimplex.opIso ⦋0⦌).hom (𝟙 C.op)
      (by rw [Category.comp_id]; exact h1.trans (Category.comp_id _))
  let eCh : simplicialUndercategory (SSet.opFunctor.map p) ≅ simplicialUndercategory q :=
    { hom := c1
      inv := c2
      hom_inv_id := by
        dsimp only [c1, c2]
        rw [simplicialUndercategoryChange_comp]
        have hIso : (stdSimplex.opIso ⦋0⦌).hom ≫ (stdSimplex.opIso ⦋0⦌).inv = 𝟙 _ := Iso.hom_inv_id _
        have hIdC : 𝟙 C.op ≫ 𝟙 C.op = 𝟙 C.op := Category.id_comp _
        have hCongr : ∀ {a₁ a₂ : (Δ[0] : SSet.{v}).op ⟶ (Δ[0] : SSet.{v}).op} {b₁ b₂ : C.op ⟶ C.op}
            (ha : a₁ = a₂) (hb : b₁ = b₂)
            (hw₁ : a₁ ≫ SSet.opFunctor.map p ≫ b₁ = SSet.opFunctor.map p)
            (hw₂ : a₂ ≫ SSet.opFunctor.map p ≫ b₂ = SSet.opFunctor.map p),
            simplicialUndercategoryChange (r := SSet.opFunctor.map p) (SSet.opFunctor.map p) a₁ b₁ hw₁ =
              simplicialUndercategoryChange (r := SSet.opFunctor.map p) (SSet.opFunctor.map p) a₂ b₂ hw₂ := by
          intro _ _ _ _ ha hb _ _; subst ha hb; rfl
        exact (hCongr hIso hIdC _ (by rw [Category.id_comp, Category.comp_id])).trans
          (simplicialUndercategoryChange_id_self (SSet.opFunctor.map p))
      inv_hom_id := by
        dsimp only [c1, c2]
        rw [simplicialUndercategoryChange_comp]
        have hIso : (stdSimplex.opIso ⦋0⦌).inv ≫ (stdSimplex.opIso ⦋0⦌).hom = 𝟙 _ := Iso.inv_hom_id _
        have hIdC : 𝟙 C.op ≫ 𝟙 C.op = 𝟙 C.op := Category.id_comp _
        have hCongr : ∀ {a₁ a₂ : (Δ[0] : SSet.{v}) ⟶ (Δ[0] : SSet.{v})} {b₁ b₂ : C.op ⟶ C.op}
            (ha : a₁ = a₂) (hb : b₁ = b₂)
            (hw₁ : a₁ ≫ q ≫ b₁ = q) (hw₂ : a₂ ≫ q ≫ b₂ = q),
            simplicialUndercategoryChange (r := q) q a₁ b₁ hw₁ =
              simplicialUndercategoryChange (r := q) q a₂ b₂ hw₂ := by
          intro _ _ _ _ ha hb _ _; subst ha hb; rfl
        exact (hCongr hIso hIdC _ (by rw [Category.id_comp, Category.comp_id])).trans
          (simplicialUndercategoryChange_id_self q) }
  let e : (simplicialOvercategory p).op ≅ simplicialUndercategory q :=
    simplicialOvercategoryOpIso p ≪≫ eCh
  refine Over.isoMk e ?_
  change ((simplicialOvercategoryOpIso p).hom ≫ c1) ≫ simplicialUndercategoryProjection q =
    SSet.opFunctor.map (simplicialOvercategoryProjection p)
  rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
  have hProj : (simplicialOvercategoryOpIso p).hom ≫
      simplicialUndercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialOvercategoryProjection p) := by
    have hEq := simplicialOvercategoryOpIso_homEquiv p (𝟙 (simplicialOvercategory p))
    rw [SSet.opFunctor.map_id, Category.id_comp] at hEq
    rw [simplicialUndercategoryProjection_homEquiv, hEq]
    have hInr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}).op
          (simplicialOvercategory p).op ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (simplicialOvercategory p) Δ[0]).inv =
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialOvercategory p) Δ[0]) := by
      rw [Iso.comp_inv_eq]
      exact (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (simplicialOvercategory p) Δ[0]).symm
    change (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}).op
          (simplicialOvercategory p).op ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (simplicialOvercategory p) Δ[0]).inv) ≫ _ = _
    rw [hInr]
    exact (SSet.opFunctor.map_comp _ _).symm.trans (congrArg SSet.opFunctor.map
      ((simplicialOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans (Category.id_comp _)))
  exact hProj

/-- Strict isomorphism over `B.op` between the opposite of the pullback of `C_{/x}` along `f : B ⟶ C`
and the pullback of `(C.op)_{xᵒᵖ/}` along `f.op`. -/
private def pullbackOpOverIso {C B : SSet.{v}} (x : C _⦋0⦌) (f : B ⟶ C) :
    Over.mk (SSet.opFunctor.map (pullback.snd
      (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) f)) ≅
    (Over.pullback (SSet.opFunctor.map f)).obj
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op))) := by
  let pOver := simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
  let pUnd := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op)
  let eOver := pointOverOpIsoPointUnder x
  have hwHom : eOver.hom.left ≫ pUnd = SSet.opFunctor.map pOver := Over.w eOver.hom
  have hwInv : eOver.inv.left ≫ SSet.opFunctor.map pOver = pUnd := Over.w eOver.inv
  have hHomInv : eOver.hom.left ≫ eOver.inv.left = 𝟙 _ := congrArg Over.Hom.left eOver.hom_inv_id
  dsimp only [Over.mk_left] at hHomInv
  have hInvHom : eOver.inv.left ≫ eOver.hom.left = 𝟙 _ := congrArg Over.Hom.left eOver.inv_hom_id
  dsimp only [Over.mk_left] at hInvHom
  have hPbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst pOver f))
      (SSet.opFunctor.map (pullback.snd pOver f))
      (SSet.opFunctor.map pOver)
      (SSet.opFunctor.map f) :=
    (IsPullback.of_hasPullback pOver f).map SSet.opFunctor
  let homL : (pullback pOver f).op ⟶ pullback pUnd (SSet.opFunctor.map f) :=
    pullback.lift (SSet.opFunctor.map (pullback.fst pOver f) ≫ eOver.hom.left)
      (SSet.opFunctor.map (pullback.snd pOver f))
      (by rw [Category.assoc, hwHom, ← SSet.opFunctor.map_comp, pullback.condition, SSet.opFunctor.map_comp])
  let invL : pullback pUnd (SSet.opFunctor.map f) ⟶ (pullback pOver f).op :=
    hPbOp.lift (pullback.fst pUnd (SSet.opFunctor.map f) ≫ eOver.inv.left)
      (pullback.snd pUnd (SSet.opFunctor.map f))
      (by rw [Category.assoc, hwInv]; exact pullback.condition)
  refine Over.isoMk { hom := homL, inv := invL, hom_inv_id := ?_, inv_hom_id := ?_ } ?_
  · apply hPbOp.hom_ext
    · dsimp only [homL, invL]
      rw [Category.assoc, hPbOp.lift_fst, Category.id_comp, ← Category.assoc,
        pullback.lift_fst, Category.assoc, hHomInv, Category.comp_id]
    · dsimp only [homL, invL]
      rw [Category.assoc, hPbOp.lift_snd, Category.id_comp, pullback.lift_snd]
  · apply pullback.hom_ext
    · dsimp only [homL, invL, Over.mk_hom]
      rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
        hPbOp.lift_fst, Category.assoc, hInvHom, Category.comp_id]
    · dsimp only [homL, invL, Over.mk_hom]
      rw [Category.assoc, pullback.lift_snd, Category.id_comp, hPbOp.lift_snd]
  · change homL ≫ pullback.snd pUnd (SSet.opFunctor.map f) = _
    exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientFiberCoreIso_point_comp_pointCotensor_fst {S : SSet.{v}}
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    (coefficientFiberCoreIso (Δ[0] : SSet.{v}) Z hZ s).hom ≫
        (equivalenceCore ((ihom (Δ[0] : SSet.{v})).obj (pullback Z.hom.hom s))).ι ≫
        pointCotensorNatIso.hom.app (pullback Z.hom.hom s) ≫
        pullback.fst Z.hom.hom s =
      pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{v}) Z) s ≫
        (coefficientProjectionPointIso Z).hom.left ≫
        (MarkedSSet.markedCore Z.left).ι := by
  have hNat : pointCotensorNatIso.hom.app (pullback Z.hom.hom s) ≫ pullback.fst Z.hom.hom s =
      (ihom (Δ[0] : SSet.{v})).map (pullback.fst Z.hom.hom s) ≫ pointCotensorNatIso.hom.app Z.left.obj :=
    (pointCotensorNatIso.hom.naturality (pullback.fst Z.hom.hom s)).symm
  have hFst := congrArg (· ≫ pointCotensorNatIso.hom.app Z.left.obj)
    (coefficientFiberCoreIso_hom_comp_fst (Δ[0] : SSet.{v}) Z hZ s)
  rw [hNat]
  have h1 : (coefficientFiberCoreIso (Δ[0] : SSet.{v}) Z hZ s).hom ≫
        (equivalenceCore ((ihom (Δ[0] : SSet.{v})).obj (pullback Z.hom.hom s))).ι ≫
        (ihom (Δ[0] : SSet.{v})).map (pullback.fst Z.hom.hom s) ≫
        pointCotensorNatIso.hom.app Z.left.obj =
      pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{v}) Z) s ≫
        (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) (MarkedSSet.sharp.obj S)))).hom ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) Z.left).ι ≫
        pointCotensorNatIso.hom.app Z.left.obj := by
    simpa only [Category.assoc] using hFst
  exact h1.trans (congrArg (pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{v}) Z) s ≫ ·)
    (coefficientProjectionPointIso_hom_left_comp_ι Z).symm)

/-! ### Section 1: Bicartesian equivalence between `LTop` and `RTop` universal fibrations -/

/-- A classifier-preserving equivalence `(rTop.{u}).op ⟶ LTop.{u}` strict on every vertex. -/
private theorem exists_rTopOpToLTopLocal :
    ∃ g : (rTop.{u} : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2}),
      ClassifiesSameToposFibration g (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) ∧
      SSet.categoricalEquivalences g ∧
      ∀ y : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌, g.app (op ⦋0⦌) y = rTopVertexToLTop (opObjEquiv y) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  obtain ⟨g₀, hg₀⟩ := exists_lTop_classifiesSameToposFibration
    (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}))
  obtain ⟨l₀, hl₀⟩ := exists_rTop_classifiesSameToposFibration (𝟙 (LTop.{u} : SSet.{u + 2}))
  let l' : (LTop.{u} : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
    SSet.opFunctorCompOpFunctorIso.inv.app LTop.{u} ≫ SSet.opFunctor.map l₀
  have hGL : AreHomotopic (g₀ ≫ l') (𝟙 (rTop.{u} : SSet.{u + 2}).op) := by
    have h1 := hl₀.precomp g₀
    rw [Category.comp_id] at h1
    have hOp := (areHomotopic_iff_of_classifiesSameToposFibration h1 hg₀).1 (.refl g₀)
    have hOp2 := hOp.op.comp_left (SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op)
    have hL : SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op ≫
        SSet.opFunctor.map (SSet.opFunctor.map g₀ ≫ l₀) = g₀ ≫ l' := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    have hR : SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) =
        𝟙 (rTop.{u} : SSet.{u + 2}).op := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    rwa [hL, hR] at hOp2
  have hLG : AreHomotopic (l' ≫ g₀) (𝟙 (LTop.{u} : SSet.{u + 2})) := by
    have h1 := hg₀.precomp l'
    have hEq : SSet.opFunctor.map l' ≫ SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) = l₀ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    rw [hEq] at h1
    exact (areHomotopic_iff_of_classifiesSameToposFibration h1 hl₀).2 (.refl l₀)
  have hg₀_cat : SSet.categoricalEquivalences g₀ :=
    (categoricalEquivalences_iff_exists_inverse g₀).2
      ⟨l', (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hGL,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hLG⟩
  have hVertIso : ∀ y : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌,
      Nonempty (HomotopyCategory.mk (g₀.app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (rTopVertexToLTop (opObjEquiv y))) := by
    intro y
    let x := opObjEquiv y
    let X : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv x.1
    have hX : IsInfinityTopos.{u, u + 1} X.1 := (mem_rTop_vertex_iff x.1).1 x.2
    let : X.1.Quasicategory := X.2
    let φ : GeometricMorphism.{u, u + 1} X.1 X.1 :=
      { sourceTopos := hX
        targetTopos := hX
        pushforward := 𝟙 X.1
        inverseImage := 𝟙 X.1
        adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id
          (by rw [Category.id_comp]; exact .refl _)
          (by rw [Category.id_comp]; exact .refl _)
        leftExact := LeftExactInfinityCategories.isLeftExact_id X.1 }
    have hSamePt := φ.classifiesSameToposFibration_edges.precomp (stdSimplex.δ (1 : Fin 2))
    have hSameG := hg₀.precomp (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    have hEqR : SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).hom ≫ φ.rTopEdge =
        SSet.opFunctor.map (SSet.const y) ≫ SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) := by
      have h1 : SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).hom =
          (stdSimplex.opIso ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro z
        apply stdSimplex.objEquiv.injective; ext i
        change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv z).toOrderHom i.rev)).rev.val =
          ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv z).toOrderHom i.rev).rev).val
        generalize (stdSimplex.objEquiv z).toOrderHom i.rev = j
        fin_cases j; rfl
      rw [← Category.assoc, h1, Category.assoc]
      have hr1 : stdSimplex.δ (0 : Fin 2) ≫ φ.rTopEdge = SSet.const x := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply Subtype.ext
        have hIota : stdSimplex.δ (0 : Fin 2) ≫ φ.rTopEdge ≫ rTop.{u}.ι =
            SSet.const (catInfinity.vertexEquiv.symm X) := by
          rw [GeometricMorphism.rTopEdge_comp_ι]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply catInfinity.vertexEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact ((catInfinity.edgeEquiv X X).symm (𝟙 X.1)).property.2
        have hApp := congrArg SSet.yonedaEquiv hIota
        rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hApp
        exact hApp.trans (Equiv.symm_apply_apply _ _)
      rw [hr1]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    have hHomPt : AreHomotopic (SSet.const y ≫ g₀) (stdSimplex.δ (1 : Fin 2) ≫ φ.lTopEdge) :=
      (areHomotopic_iff_of_classifiesSameToposFibration hSameG hSamePt).2 (hEqR ▸ .refl _)
    have hl1 : stdSimplex.δ (1 : Fin 2) ≫ φ.lTopEdge = SSet.const (rTopVertexToLTop x) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply Subtype.ext
      have hIota : stdSimplex.δ (1 : Fin 2) ≫ φ.lTopEdge ≫ LTop.{u}.ι =
          SSet.const (catInfinity.vertexEquiv.symm X) := by
        rw [GeometricMorphism.lTopEdge_comp_ι]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply catInfinity.vertexEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ((catInfinity.edgeEquiv X X).symm (𝟙 X.1)).property.1
      have hApp := congrArg SSet.yonedaEquiv hIota
      rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hApp
      exact hApp.trans (Equiv.symm_apply_apply _ _)
    rw [hl1, SSet.const_comp] at hHomPt
    exact nonempty_vertex_iso_of_areHomotopic_const hHomPt
  obtain ⟨g, hgg, hgVert⟩ := exists_areHomotopic_of_vertices g₀ (fun y ↦ rTopVertexToLTop (opObjEquiv y)) hVertIso
  refine ⟨g, (classifiesSameToposFibration_iff_of_areHomotopic hgg (.refl _)).1 hg₀, ?_, hgVert⟩
  obtain ⟨invG, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse g₀).1 hg₀_cat
  have h1' : AreHomotopic (g ≫ invG) (𝟙 _) :=
    (hgg.symm.comp_right invG).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1)
  have h2' : AreHomotopic (invG ≫ g) (𝟙 _) :=
    (hgg.symm.comp_left invG).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2)
  exact (categoricalEquivalences_iff_exists_inverse g).2
    ⟨invG, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1',
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2'⟩

private def rTopOpToLTopLocal : (rTop.{u} : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
  exists_rTopOpToLTopLocal.{u}.choose

private theorem classifiesSameToposFibration_rTopOpToLTopLocal :
    ClassifiesSameToposFibration rTopOpToLTopLocal.{u}
      (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) :=
  exists_rTopOpToLTopLocal.{u}.choose_spec.1

private theorem categoricalEquivalences_rTopOpToLTopLocal :
    SSet.categoricalEquivalences rTopOpToLTopLocal.{u} :=
  exists_rTopOpToLTopLocal.{u}.choose_spec.2.1

private theorem rTopOpToLTopLocal_vertex (y : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌) :
    rTopOpToLTopLocal.{u}.app (op ⦋0⦌) y = rTopVertexToLTop (opObjEquiv y) :=
  exists_rTopOpToLTopLocal.{u}.choose_spec.2.2 y

private def rTopToLTopOpLocal : (rTop.{u} : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  SSet.opFunctorCompOpFunctorIso.inv.app rTop.{u} ≫ SSet.opFunctor.map rTopOpToLTopLocal.{u}

private theorem categoricalEquivalences_rTopToLTopOpLocal :
    SSet.categoricalEquivalences rTopToLTopOpLocal.{u} :=
  SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    ((SSet.categoricalEquivalences_op_iff _).2 categoricalEquivalences_rTopOpToLTopLocal.{u})

/-- The pulled-back projection `(pullback lTopMarkedFibration.hom.hom rTopToLTopOpLocal).op ⟶ (rTop.{u}).op`
is strictly isomorphic over `(rTop.{u}).op` to `lTopClassifiedProjection rTopOpToLTopLocal`. -/
private def lTopPullbackOpIsoClassified :
    Over.mk (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) ≅
      Over.mk (lTopClassifiedProjection rTopOpToLTopLocal.{u}) := by
  let U := ambientUniversalProjection.{u + 1}.hom
  let χL := largeOppositeClassifier LTop.{u}.ι
  let χR := largeOppositeClassifier (rTopOpToLTopLocal.{u} ≫ LTop.{u}.ι)
  have hComp : rTopToLTopOpLocal.{u} ≫ χL = SSet.opFunctorCompOpFunctorIso.inv.app rTop.{u} ≫ χR := by
    dsimp only [rTopToLTopOpLocal, χL, χR, largeOppositeClassifier]
    rw [Category.assoc, Category.assoc, ← Category.assoc (SSet.opFunctor.map rTopOpToLTopLocal.{u}),
      ← SSet.opFunctor.map_comp]
  let e1 : pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} ≅
      pullback (pullback.snd U χL) rTopToLTopOpLocal.{u} :=
    { hom := pullback.lift (pullback.fst _ _ ≫ lTopMarkedFibrationForgetIso.{u}.hom)
        (pullback.snd _ _)
        (by rw [Category.assoc, lTopMarkedFibrationForgetIso_hom_snd]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ _ ≫ lTopMarkedFibrationForgetIso.{u}.inv)
        (pullback.snd _ _)
        (by
          rw [Category.assoc, ← lTopMarkedFibrationForgetIso_hom_snd,
            ← Category.assoc (pullback.fst _ _), Category.assoc _ lTopMarkedFibrationForgetIso.{u}.inv,
            Iso.inv_hom_id_assoc]
          exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · simp }
  let e2 : pullback (pullback.snd U χL) rTopToLTopOpLocal.{u} ≅ pullback U (rTopToLTopOpLocal.{u} ≫ χL) :=
    pullbackLeftPullbackSndIso U χL rTopToLTopOpLocal.{u}
  let e3 : pullback U (rTopToLTopOpLocal.{u} ≫ χL) ≅ pullback U χR :=
    { hom := pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ SSet.opFunctorCompOpFunctorIso.inv.app rTop.{u})
        (by rw [Category.assoc, ← hComp]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ SSet.opFunctorCompOpFunctorIso.hom.app rTop.{u})
        (by rw [Category.assoc, hComp, Iso.hom_inv_id_app_assoc]; exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc] }
  let eTot : (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).op ≅
      (pullback U χR).op := SSet.opFunctor.mapIso (e1 ≪≫ e2 ≪≫ e3)
  refine Over.isoMk eTot ?_
  change SSet.opFunctor.map (e1.hom ≫ e2.hom ≫ e3.hom) ≫
      SSet.opFunctor.map (pullback.snd U χR) ≫ SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}).op =
    SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
  rw [← SSet.opFunctor.map_comp_assoc]
  have hSnd : (e1.hom ≫ e2.hom ≫ e3.hom) ≫ pullback.snd U χR =
      pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} ≫
        SSet.opFunctorCompOpFunctorIso.inv.app rTop.{u} := by
    simp only [Category.assoc, e3, pullback.lift_snd, e2, pullbackLeftPullbackSndIso_hom_snd_assoc,
      e1, pullback.lift_snd_assoc]
  rw [hSnd, SSet.opFunctor.map_comp, Category.assoc]
  have hId : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2})) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}).op =
      𝟙 (rTop.{u} : SSet.{u + 2}).op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [hId, Category.comp_id]

/-- `rTopClassifiedProjection (opFunctorCompOpFunctorIso.hom.app rTop.{u})` is strictly isomorphic
over `(rTop.{u}).op` to `rTopUniversalProjection.{u}`. -/
private def rTopClassifiedIsoUniversal :
    Over.mk (rTopClassifiedProjection
      (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}))) ≅
      Over.mk rTopUniversalProjection.{u} := by
  have hEq : oppositeOfClassifier
      (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) ≫ rTop.{u}.ι) =
      rTopOpToAmbient.{u} := by
    dsimp only [oppositeOfClassifier, rTopOpToAmbient]
    rw [← Category.assoc]
    refine congrArg (· ≫ catInfinity.oppositeIso.hom) ?_
    rw [SSet.opFunctor.map_comp, ← Category.assoc]
    have hId : SSet.opFunctorCompOpFunctorIso.inv.app (SSet.opFunctor.obj (rTop.{u} : SSet.{u + 2})) ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) =
        𝟙 (SSet.opFunctor.obj (rTop.{u} : SSet.{u + 2})) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hId, Category.id_comp]
  exact eqToIso (congrArg (fun a ↦ Over.mk (pullback.snd ambientUniversalProjection.{u + 1}.hom a)) hEq)

/-- There exists a bicartesian fibration equivalence
`Φ : (pullback lTopMarkedFibration.hom.hom rTopToLTopOpLocal).op ⟶ rTopUniversalFibration.{u}`
over `(rTop.{u}).op` preserving both Cartesian and coCartesian edges. -/
private theorem exists_lTopToRTopUniversalEquiv :
    ∃ Φ : (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).op ⟶ rTopUniversalFibration.{u},
      Φ ≫ rTopUniversalProjection.{u} =
        SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) ∧
      SSet.categoricalEquivalences Φ ∧
      (∀ e, IsCartesianEdge
        (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) e →
        IsCartesianEdge rTopUniversalProjection.{u} (e ≫ Φ)) ∧
      (∀ e, IsCocartesianEdge
        (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) e →
        IsCocartesianEdge rTopUniversalProjection.{u} (e ≫ Φ)) := by
  have hSame := classifiesSameToposFibration_rTopOpToLTopLocal.{u}
  obtain ⟨f, hf_w, hf_cart, hf_cat⟩ := hSame
  let pL := SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
  let Φ : (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).op ⟶ rTopUniversalFibration.{u} :=
    lTopPullbackOpIsoClassified.{u}.hom.left ≫ f ≫ rTopClassifiedIsoUniversal.{u}.hom.left
  have hwR : rTopClassifiedIsoUniversal.{u}.hom.left ≫ rTopUniversalProjection.{u} =
      rTopClassifiedProjection (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) :=
    Over.w rTopClassifiedIsoUniversal.{u}.hom
  have hwL : lTopPullbackOpIsoClassified.{u}.hom.left ≫ lTopClassifiedProjection rTopOpToLTopLocal.{u} = pL :=
    Over.w lTopPullbackOpIsoClassified.{u}.hom
  have hwRInv : rTopClassifiedIsoUniversal.{u}.inv.left ≫
      rTopClassifiedProjection (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) =
      rTopUniversalProjection.{u} := Over.w rTopClassifiedIsoUniversal.{u}.inv
  have hwLInv : lTopPullbackOpIsoClassified.{u}.inv.left ≫ pL =
      lTopClassifiedProjection rTopOpToLTopLocal.{u} := Over.w lTopPullbackOpIsoClassified.{u}.inv
  have hΦ_w : Φ ≫ rTopUniversalProjection.{u} = pL := by
    dsimp only [Φ]
    rw [Category.assoc, Category.assoc, hwR, hf_w, hwL]
  have hΦ_cat : SSet.categoricalEquivalences Φ :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hf_cat.categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso _))
  have hΦ_cart : ∀ e, IsCartesianEdge pL e → IsCartesianEdge rTopUniversalProjection.{u} (e ≫ Φ) := by
    intro e he
    have h1 : IsCartesianEdge (lTopClassifiedProjection rTopOpToLTopLocal.{u})
        (e ≫ lTopPullbackOpIsoClassified.{u}.hom.left) := by
      have hpb : IsPullback lTopPullbackOpIsoClassified.{u}.inv.left
          (lTopClassifiedProjection rTopOpToLTopLocal.{u}) pL (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hwLInv⟩
      apply isCartesianEdge_of_isPullback hpb
      have hCancel : lTopPullbackOpIsoClassified.{u}.hom.left ≫ lTopPullbackOpIsoClassified.{u}.inv.left = 𝟙 _ :=
        congrArg Over.Hom.left lTopPullbackOpIsoClassified.{u}.hom_inv_id
      dsimp only [Over.mk_left] at hCancel
      rw [Category.assoc, hCancel, Category.comp_id]
      exact he
    have h2 : IsCartesianEdge
        (rTopClassifiedProjection (SSet.opFunctorCompOpFunctorIso.hom.app rTop.{u}))
        ((e ≫ lTopPullbackOpIsoClassified.{u}.hom.left) ≫ f) :=
      hf_cart _ h1
    have hpb2 : IsPullback rTopClassifiedIsoUniversal.{u}.inv.left
        rTopUniversalProjection.{u}
        (rTopClassifiedProjection (SSet.opFunctorCompOpFunctorIso.hom.app rTop.{u})) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hwRInv⟩
    have h3 : IsCartesianEdge rTopUniversalProjection.{u}
        (((e ≫ lTopPullbackOpIsoClassified.{u}.hom.left) ≫ f) ≫
          rTopClassifiedIsoUniversal.{u}.hom.left) := by
      apply isCartesianEdge_of_isPullback hpb2
      have hCancel : rTopClassifiedIsoUniversal.{u}.hom.left ≫ rTopClassifiedIsoUniversal.{u}.inv.left = 𝟙 _ :=
        congrArg Over.Hom.left rTopClassifiedIsoUniversal.{u}.hom_inv_id
      dsimp only [Over.mk_left] at hCancel
      rw [Category.assoc, hCancel, Category.comp_id]
      exact h2
    simpa only [Φ, Category.assoc] using h3
  have hpL_co : IsCocartesianFibration pL := by
    change IsCartesianFibration (SSet.opFunctor.map (SSet.opFunctor.map
      (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})))
    have hPbCart : IsCartesianFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) isCartesianFibration_lTopMarkedFibration.{u}
    have hnat : SSet.opFunctor.map (SSet.opFunctor.map
        (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) =
        SSet.opFunctorCompOpFunctorIso.hom.app _ ≫
          pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality _
    have hEq : SSet.opFunctor.map (SSet.opFunctor.map
        (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) =
        SSet.opFunctorCompOpFunctorIso.hom.app _ ≫
          (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} ≫
          SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2})) := by
      rw [← Category.assoc, ← hnat, Category.assoc]
      have hId : SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) ≫
          SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}) = 𝟙 _ :=
        Iso.hom_inv_id (SSet.opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2}))
      rw [hId]
      exact (Category.comp_id _).symm
    rw [hEq]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp hPbCart (isCartesianFibration_of_isIso _))
  have hpL_cart : IsCartesianFibration pL := by
    have hTop := isToposFibration_lTopClassifiedProjection rTopOpToLTopLocal.{u}
    rw [← hwL]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _) hTop.isCartesian
  have hΦ_co : ∀ e, IsCocartesianEdge pL e → IsCocartesianEdge rTopUniversalProjection.{u} (e ≫ Φ) := by
    have h13 := (cartesianFibrationEquivalence_tfae hpL_cart
      isCartesianFibration_rTopUniversalProjection.{u} Φ hΦ_w hΦ_cart).out 1 3
    have hCartEq := h13.1 (.of_categoricalEquivalences Φ hΦ_cat)
    have hU13 := (MarkedSSet.unmarkedCartesianEquivalence_tfae hpL_cart
      isCartesianFibration_rTopUniversalProjection.{u} Φ hΦ_w).out 1 3
    obtain ⟨r, hL, hR⟩ := hU13.1 ⟨_, rfl, hCartEq⟩
    let ΦOver : Over.mk pL ⟶ Over.mk rTopUniversalProjection.{u} := Over.homMk Φ hΦ_w
    have hL' : MarkedSSet.StronglyHomotopic
        ((MarkedSSet.flatOver (rTop.{u} : SSet.{u + 2}).op).map (ΦOver ≫ r))
        ((MarkedSSet.flatOver (rTop.{u} : SSet.{u + 2}).op).map (𝟙 (Over.mk pL))) := by
      rw [(MarkedSSet.flatOver (rTop.{u} : SSet.{u + 2}).op).map_id]; exact hL
    have hR' : MarkedSSet.StronglyHomotopic
        ((MarkedSSet.flatOver (rTop.{u} : SSet.{u + 2}).op).map (r ≫ ΦOver))
        ((MarkedSSet.flatOver (rTop.{u} : SSet.{u + 2}).op).map (𝟙 (Over.mk rTopUniversalProjection.{u}))) := by
      rw [(MarkedSSet.flatOver (rTop.{u} : SSet.{u + 2}).op).map_id]; exact hR
    obtain ⟨HA, hHA, hA0, hA1⟩ :=
      (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder (ΦOver ≫ r) (𝟙 _)).1 hL'
    obtain ⟨HB, hHB, hB0, hB1⟩ :=
      (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder (r ≫ ΦOver) (𝟙 _)).1 hR'
    dsimp only [Over.mk_left, Over.mk_hom] at HA hHA hA0 hA1 HB hHB hB0 hB1
    let ΦOp := SSet.opFunctor.map Φ
    have hΦOp_w : ΦOp ≫ SSet.opFunctor.map rTopUniversalProjection.{u} = SSet.opFunctor.map pL := by
      rw [← Functor.map_comp, hΦ_w]
    let ΦOpOver : Over.mk (SSet.opFunctor.map pL) ⟶ Over.mk (SSet.opFunctor.map rTopUniversalProjection.{u}) :=
      Over.homMk ΦOp hΦOp_w
    let rOp : Over.mk (SSet.opFunctor.map rTopUniversalProjection.{u}) ⟶ Over.mk (SSet.opFunctor.map pL) :=
      Over.homMk (SSet.opFunctor.map r.left) (by
        have hrw : r.left ≫ pL = rTopUniversalProjection.{u} := Over.w r
        change SSet.opFunctor.map r.left ≫ SSet.opFunctor.map pL = SSet.opFunctor.map rTopUniversalProjection.{u}
        rw [← SSet.opFunctor.map_comp, hrw])
    let HAop := (𝟙 _ ⊗ₘ coherentIsoOpIso.{u + 2}.inv) ≫
      Functor.LaxMonoidal.μ SSet.opFunctor _ SSet.coherentIso.{u + 2} ≫ SSet.opFunctor.map HA
    let HBop := (𝟙 _ ⊗ₘ coherentIsoOpIso.{u + 2}.inv) ≫
      Functor.LaxMonoidal.μ SSet.opFunctor _ SSet.coherentIso.{u + 2} ≫ SSet.opFunctor.map HB
    have hOpConst {A : SSet.{u + 2}} (x : SSet.coherentIso.{u + 2} _⦋0⦌) :
        lift (𝟙 (SSet.opFunctor.obj A)) (SSet.const x) ≫ (𝟙 (SSet.opFunctor.obj A) ⊗ₘ coherentIsoOpIso.{u + 2}.inv) ≫
            Functor.LaxMonoidal.μ SSet.opFunctor A SSet.coherentIso.{u + 2} =
          SSet.opFunctor.map (lift (𝟙 A) (SSet.const x)) := by
      have hProd := isLimitOfPreserves SSet.opFunctor
        (tensorProductIsBinaryProduct A SSet.coherentIso.{u + 2})
      refine hProd.hom_ext fun j ↦ ?_
      rcases j with ⟨_ | _⟩
      · change _ ≫ SSet.opFunctor.map (fst _ _) = _ ≫ SSet.opFunctor.map (fst _ _)
        rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst,
          lift_fst_assoc, Category.comp_id, ← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id]
      · change _ ≫ SSet.opFunctor.map (snd _ _) = _ ≫ SSet.opFunctor.map (snd _ _)
        rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd,
          lift_snd_assoc, ← SSet.opFunctor.map_comp, lift_snd]
        apply (cancel_mono coherentIsoOpIso.{u + 2}.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply (SSet.coherentIso.homEquivVertices (SSet.opFunctor.obj A)).injective
        funext w
        change x.obj 0 = ((coherentIsoOpIso.{u + 2}.hom.app (op ⦋0⦌)) (opObjEquiv.symm x)).obj 0
        have hc : (coherentIsoOpIso.{u + 2}.hom.app (op ⦋0⦌) (opObjEquiv.symm x)) = x := by
          exact ComposableArrows.ext₀ (by
            have h0 : ∀ v : SSet.coherentIso.{u + 2}.op _⦋0⦌,
                (coherentIsoOpIso.{u + 2}.hom.app (op ⦋0⦌) v).obj 0 = (opObjEquiv v).obj 0 := fun v ↦
              congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply
                (fun w : SSet.coherentIso.{u + 2}.op _⦋0⦌ ↦ (opObjEquiv w).obj 0)) v
            exact (h0 (opObjEquiv.symm x)).trans
              (congrArg (fun z : SSet.coherentIso.{u + 2} _⦋0⦌ ↦ z.obj 0) (Equiv.apply_symm_apply _ _)))
        rw [hc]
    have hOpL : MarkedSSet.StronglyHomotopic
        ((MarkedSSet.flatOver _).map (ΦOpOver ≫ rOp)) (𝟙 _) := by
      rw [show 𝟙 _ = (MarkedSSet.flatOver _).map (𝟙 _) from ((MarkedSSet.flatOver _).map_id _).symm]
      refine (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder _ _).2 ⟨HAop, ?_, ?_, ?_⟩
      · dsimp only [HAop, Over.mk_left, Over.mk_hom]
        rw [Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp, hHA, SSet.opFunctor.map_comp,
          ← Category.assoc (Functor.LaxMonoidal.μ _ _ _), Functor.Monoidal.μ_fst,
          ← Category.assoc, tensorHom_fst, Category.comp_id]
      · dsimp only [HAop, ΦOpOver, ΦOp, rOp, Over.mk_left, Over.mk_hom]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hOpConst,
          ← SSet.opFunctor.map_comp, hA0]
        change SSet.opFunctor.map (Φ ≫ r.left) = SSet.opFunctor.map Φ ≫ SSet.opFunctor.map r.left
        rw [SSet.opFunctor.map_comp]
      · dsimp only [HAop, Over.mk_left, Over.mk_hom]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hOpConst,
          ← SSet.opFunctor.map_comp, hA1]
        change SSet.opFunctor.map (𝟙 _) = 𝟙 _
        rw [SSet.opFunctor.map_id]
    have hOpR : MarkedSSet.StronglyHomotopic
        ((MarkedSSet.flatOver _).map (rOp ≫ ΦOpOver)) (𝟙 _) := by
      rw [show 𝟙 _ = (MarkedSSet.flatOver _).map (𝟙 _) from ((MarkedSSet.flatOver _).map_id _).symm]
      refine (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder _ _).2 ⟨HBop, ?_, ?_, ?_⟩
      · dsimp only [HBop, Over.mk_left, Over.mk_hom]
        rw [Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp, hHB, SSet.opFunctor.map_comp,
          ← Category.assoc (Functor.LaxMonoidal.μ _ _ _), Functor.Monoidal.μ_fst,
          ← Category.assoc, tensorHom_fst, Category.comp_id]
      · dsimp only [HBop, ΦOpOver, ΦOp, rOp, Over.mk_left, Over.mk_hom]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hOpConst,
          ← SSet.opFunctor.map_comp, hB0]
        change SSet.opFunctor.map (r.left ≫ Φ) = SSet.opFunctor.map r.left ≫ SSet.opFunctor.map Φ
        rw [SSet.opFunctor.map_comp]
      · dsimp only [HBop, Over.mk_left, Over.mk_hom]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hOpConst,
          ← SSet.opFunctor.map_comp, hB1]
        change SSet.opFunctor.map (𝟙 _) = 𝟙 _
        rw [SSet.opFunctor.map_id]
    have hU34 := (MarkedSSet.unmarkedCartesianEquivalence_tfae hpL_co
      isCocartesianFibration_rTopUniversalProjection.{u} ΦOp hΦOp_w).out 3 4
    have hPresOp := (hU34.1 ⟨rOp, hOpL, hOpR⟩).1
    intro e he
    rw [isCocartesianEdge_iff_shared,
      LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
      ← isCartesianEdge_iff_shared] at he ⊢
    rw [LeanFormalizations.Quasicategories.opEdgeMap_comp]
    exact hPresOp _ he
  exact ⟨Φ, hΦ_w, hΦ_cat, hΦ_cart, hΦ_co⟩

private def lTopToRTopUniversalEquiv :
    (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).op ⟶ rTopUniversalFibration.{u} :=
  exists_lTopToRTopUniversalEquiv.{u}.choose

private theorem lTopToRTopUniversalEquiv_proj :
    lTopToRTopUniversalEquiv.{u} ≫ rTopUniversalProjection.{u} =
      SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) :=
  exists_lTopToRTopUniversalEquiv.{u}.choose_spec.1

private theorem categoricalEquivalences_lTopToRTopUniversalEquiv :
    SSet.categoricalEquivalences lTopToRTopUniversalEquiv.{u} :=
  exists_lTopToRTopUniversalEquiv.{u}.choose_spec.2.1

private theorem isCocartesianEdge_lTopToRTopUniversalEquiv (e :
    (Δ[1] : SSet.{u + 2}) ⟶ (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).op)
    (he : IsCocartesianEdge
      (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) e) :
    IsCocartesianEdge rTopUniversalProjection.{u} (e ≫ lTopToRTopUniversalEquiv.{u}) :=
  exists_lTopToRTopUniversalEquiv.{u}.choose_spec.2.2.2 e he

/-! ### Section 2: Vertex equalities and transported space section -/

private theorem rTopToLTopOpLocal_app_toposVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    rTopToLTopOpLocal.{u}.app (op ⦋0⦌) (toposVertex hX) = lTopOpVertex X hX := by
  apply SSet.opObjEquiv.injective
  dsimp only [lTopOpVertex]
  rw [Equiv.apply_symm_apply]
  change rTopOpToLTopLocal.{u}.app (op ⦋0⦌) (opObjEquiv.symm (toposVertex hX)) = _
  rw [rTopOpToLTopLocal_vertex, Equiv.apply_symm_apply]
  apply Subtype.ext; rfl

private theorem rTopToLTopOpLocal_app_spaceSliceVertex (K : spaces.{u} _⦋0⦌) :
    rTopToLTopOpLocal.{u}.app (op ⦋0⦌) (spaceSliceVertex K) =
      lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K) :=
  rTopToLTopOpLocal_app_toposVertex (isInfinityTopos_spaceSliceTopos K)

private theorem rTopToLTopOpLocal_app_spacesRTopVertex :
    rTopToLTopOpLocal.{u}.app (op ⦋0⦌) spacesRTopVertex.{u} =
      lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u} :=
  rTopToLTopOpLocal_app_toposVertex isInfinityTopos_spaces.{u}

/-- The lifted initial vertex `u₀` inside `pullback lTopMarkedFibration.hom.hom rTopToLTopOpLocal`. -/
private def rTopLTopInitialVertex :
    (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const lTopUniversalInitialVertex.{u})
    (SSet.const spacesRTopVertex.{u}) (by
      rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
      exact congrArg SSet.const lTopUniversalInitialVertex_proj))

/-- The corresponding final vertex `t₀` in `rTopSpacesFiber.{u}` (lying over `spacesRTopOpPoint`). -/
private def rTopSpacesFinalVertex : rTopSpacesFiber.{u} _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.const (lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) (opObjEquiv.symm rTopLTopInitialVertex.{u})))
    (𝟙 Δ[0]) (by
      rw [SSet.const_comp, Category.id_comp]
      have h := ConcreteCategory.congr_hom
        (congr_app lTopToRTopUniversalEquiv_proj.{u} (op ⦋0⦌))
        (opObjEquiv.symm rTopLTopInitialVertex.{u})
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      change SSet.const _ = SSet.const (opObjEquiv.symm spacesRTopVertex.{u})
      rw [h]
      congr 1; apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]
      change (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).app (op ⦋0⦌)
        rTopLTopInitialVertex.{u} = spacesRTopVertex.{u}
      have h2 := congrArg SSet.yonedaEquiv
        (pullback.lift_snd (f := lTopMarkedFibration.{u}.hom.hom) (g := rTopToLTopOpLocal.{u})
          (SSet.const lTopUniversalInitialVertex.{u})
          (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (by
            rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
            exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
              lTopUniversalInitialVertex_proj))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
      exact h2))

private abbrev lTopSpacesPullbackFiber :=
  pullback (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
    (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))

private abbrev lTopSpacesFiber :=
  pullback lTopMarkedFibration.{u}.hom.hom
    (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)

private def lTopSpacesPullbackFiberIso : lTopSpacesPullbackFiber.{u} ≅ lTopSpacesFiber.{u} :=
  pullbackLeftPullbackSndIso lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}
      (SSet.const spacesRTopVertex.{u}) ≪≫
    eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t)
      (by rw [SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]))

private abbrev lTopSpacesOppositePullbackFiber :=
  pullback (SSet.opFunctor.map
    (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) spacesRTopOpPoint.{u}

private def lTopSpacesOppositePullbackFiberIso :
    lTopSpacesPullbackFiber.{u}.op ≅ lTopSpacesOppositePullbackFiber.{u} := by
  have hPbOp_FL : IsPullback
      (SSet.opFunctor.map (pullback.fst (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
        (SSet.const spacesRTopVertex.{u})))
      (SSet.opFunctor.map (pullback.snd (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
        (SSet.const spacesRTopVertex.{u})))
      (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}))
      (SSet.opFunctor.map (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) :=
    (IsPullback.of_hasPullback
      (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
      (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))).map SSet.opFunctor
  have hPtOp1 : (stdSimplex.opIso ⦋0⦌).hom ≫ spacesRTopOpPoint.{u} =
      SSet.opFunctor.map (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
  have hPtOp2 : (stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) =
      spacesRTopOpPoint.{u} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
  exact
    { hom := pullback.lift
        (SSet.opFunctor.map (pullback.fst _ (SSet.const spacesRTopVertex.{u})))
        (SSet.opFunctor.map (pullback.snd _ (SSet.const spacesRTopVertex.{u})) ≫ (stdSimplex.opIso ⦋0⦌).hom)
        (by rw [Category.assoc, hPtOp1, ← SSet.opFunctor.map_comp, pullback.condition, SSet.opFunctor.map_comp])
      inv := hPbOp_FL.lift
        (pullback.fst _ spacesRTopOpPoint.{u})
        (pullback.snd _ spacesRTopOpPoint.{u} ≫ (stdSimplex.opIso ⦋0⦌).inv)
        (by rw [Category.assoc, hPtOp2]; exact pullback.condition)
      hom_inv_id := by
        apply hPbOp_FL.hom_ext
        · rw [Category.assoc, hPbOp_FL.lift_fst, Category.id_comp, pullback.lift_fst]
        · rw [Category.assoc, hPbOp_FL.lift_snd, Category.id_comp, ← Category.assoc,
            pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, hPbOp_FL.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
            hPbOp_FL.lift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id] }

private theorem lTopSpacesOppositePullbackFiberIso_hom_fst :
    lTopSpacesOppositePullbackFiberIso.{u}.hom ≫ pullback.fst _ spacesRTopOpPoint.{u} =
      SSet.opFunctor.map (pullback.fst _ (SSet.const spacesRTopVertex.{u})) :=
  pullback.lift_fst _ _ _

private def lTopSpacesToRTopSpacesFiber : lTopSpacesOppositePullbackFiber.{u} ⟶ rTopSpacesFiber.{u} :=
  pullback.lift (pullback.fst _ spacesRTopOpPoint.{u} ≫ lTopToRTopUniversalEquiv.{u})
    (pullback.snd _ spacesRTopOpPoint.{u})
    (by rw [Category.assoc, lTopToRTopUniversalEquiv_proj]; exact pullback.condition)

private theorem isCartesianFibration_op_lTopPullback :
    IsCartesianFibration (SSet.opFunctor.map
      (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hTop := isToposFibration_lTopClassifiedProjection rTopOpToLTopLocal.{u}
  have hwL : lTopPullbackOpIsoClassified.{u}.hom.left ≫ lTopClassifiedProjection rTopOpToLTopLocal.{u} =
      SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) :=
    Over.w lTopPullbackOpIsoClassified.{u}.hom
  rw [← hwL]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _) hTop.isCartesian

private theorem categoricalEquivalences_lTopSpacesToRTopSpacesFiber :
    SSet.categoricalEquivalences lTopSpacesToRTopSpacesFiber.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hCartL := isCartesianFibration_op_lTopPullback.{u}
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have : (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have : (pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).op.Quasicategory :=
    quasicategory_op
  exact categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback _ spacesRTopOpPoint.{u}).flip
      (IsPullback.of_hasPullback _ spacesRTopOpPoint.{u}).flip
      hCartL.quasicategoryIsofibrations
      isCartesianFibration_rTopUniversalProjection.{u}.quasicategoryIsofibrations
      (by simp)
      (by rw [Category.comp_id]; exact lTopToRTopUniversalEquiv_proj.symm)
      (SSet.categoricalEquivalences.id_mem _)
      (SSet.categoricalEquivalences.id_mem _)
      categoricalEquivalences_lTopToRTopUniversalEquiv.{u}
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)

private theorem isFinal_rTopSpacesFinalVertex :
    IsFinal rTopSpacesFiber.{u} rTopSpacesFinalVertex.{u} := by
  let F_L := lTopSpacesPullbackFiber.{u}
  let F_Z := lTopSpacesFiber.{u}
  let F_Lop := lTopSpacesOppositePullbackFiber.{u}
  let eFZ := lTopSpacesPullbackFiberIso.{u}
  let eOp := lTopSpacesOppositePullbackFiberIso.{u}
  let φ_S := lTopSpacesToRTopSpacesFiber.{u}
  have hCartL := isCartesianFibration_op_lTopPullback.{u}
  have hφ_cat := categoricalEquivalences_lTopSpacesToRTopSpacesFiber.{u}
  let init_FL : F_L _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const rTopLTopInitialVertex.{u}) (𝟙 Δ[0]) (by
      rw [SSet.const_comp, Category.id_comp]
      have h := congrArg SSet.yonedaEquiv
        (pullback.lift_snd (f := lTopMarkedFibration.{u}.hom.hom) (g := rTopToLTopOpLocal.{u})
          (SSet.const lTopUniversalInitialVertex.{u})
          (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (by
            rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
            exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
              lTopUniversalInitialVertex_proj))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg SSet.const h))
  have hInit_FL : IsInitial F_L init_FL := by
    let z₀ : F_Z _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const lTopUniversalInitialVertex.{u}) (𝟙 Δ[0]) (by
      rw [SSet.const_comp, Category.id_comp, lTopUniversalInitialVertex_proj]))
    have hEqV : eFZ.hom.app (op ⦋0⦌) init_FL = z₀ := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · dsimp only [eFZ, lTopSpacesPullbackFiberIso, init_FL, Iso.trans_hom]
        have hCast : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op} (ht : t₁ = t₂),
            (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t) ht)).hom ≫
              pullback.fst lTopMarkedFibration.{u}.hom.hom t₂ =
              pullback.fst lTopMarkedFibration.{u}.hom.hom t₁ := by rintro _ _ rfl; exact Category.id_comp _
        rw [Category.assoc, Category.assoc,
          hCast (by rw [SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]),
          pullbackLeftPullbackSndIso_hom_fst,
          pullback.lift_fst_assoc, Equiv.symm_apply_apply, pullback.lift_fst]
        rw [SSet.const_comp]
        apply congrArg SSet.const
        have h := congrArg SSet.yonedaEquiv
          (pullback.lift_fst (f := lTopMarkedFibration.{u}.hom.hom) (g := rTopToLTopOpLocal.{u})
            (SSet.const lTopUniversalInitialVertex.{u})
            (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (by
              rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
              exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
                lTopUniversalInitialVertex_proj))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
        exact h
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
      isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
    have : InnerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        isCartesianFibration_lTopMarkedFibration.{u}).innerFibration
    have : F_Z.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    have : F_L.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    have hz₀_fst : (pullback.fst lTopMarkedFibration.{u}.hom.hom _).app (op ⦋0⦌) z₀ =
        lTopUniversalInitialVertex.{u} := by
      have h := congrArg SSet.yonedaEquiv
        (pullback.lift_fst (f := lTopMarkedFibration.{u}.hom.hom)
          (g := SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))
          (SSet.const lTopUniversalInitialVertex.{u}) (𝟙 Δ[0])
          (by rw [SSet.const_comp, Category.id_comp, lTopUniversalInitialVertex_proj]))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    have hZ := isInitial_lTopUniversalInitialVertex.{u} z₀ hz₀_fst
    exact (SimplicialMap.isHInitial_iff_isInitial _).1
      ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eFZ.hom) init_FL).1
        (hEqV ▸ (SimplicialMap.isHInitial_iff_isInitial _).2 hZ))
  have hFin_FLop : IsFinal F_Lop (eOp.hom.app (op ⦋0⦌) (opObjEquiv.symm init_FL)) := by
    have hFin0 : IsFinal F_L.op (opObjEquiv.symm init_FL) := (isInitial_iff_isFinal_op _).1 hInit_FL
    exact hFin0.map_iso eOp
  have hImg : φ_S.app (op ⦋0⦌) (eOp.hom.app (op ⦋0⦌) (opObjEquiv.symm init_FL)) = rTopSpacesFinalVertex.{u} := by
    apply SSet.yonedaEquiv.symm.injective
    dsimp only [rTopSpacesFinalVertex]
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · dsimp only [φ_S, lTopSpacesToRTopSpacesFiber]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        ← Category.assoc _ (pullback.fst _ _)]
      have heOpFst : eOp.hom ≫ pullback.fst _ spacesRTopOpPoint.{u} =
          SSet.opFunctor.map (pullback.fst _ (SSet.const spacesRTopVertex.{u})) := lTopSpacesOppositePullbackFiberIso_hom_fst
      rw [heOpFst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) _ = lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) _
      congr 1; apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]
      change (pullback.fst (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
        (SSet.const spacesRTopVertex.{u})).app (op ⦋0⦌) init_FL = rTopLTopInitialVertex.{u}
      have hW : SSet.const rTopLTopInitialVertex.{u} ≫
            pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} =
          𝟙 Δ[0] ≫ SSet.const spacesRTopVertex.{u} := by
        rw [SSet.const_comp, Category.id_comp]
        have h' := congrArg SSet.yonedaEquiv
          (pullback.lift_snd (f := lTopMarkedFibration.{u}.hom.hom) (g := rTopToLTopOpLocal.{u})
            (SSet.const lTopUniversalInitialVertex.{u})
            (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (by
              rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
              exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
                lTopUniversalInitialVertex_proj))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'
        exact congrArg SSet.const h'
      have h := congrArg SSet.yonedaEquiv
        (pullback.lift_fst (f := pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
          (g := SSet.const spacesRTopVertex.{u})
          (SSet.const rTopLTopInitialVertex.{u}) (𝟙 Δ[0]) hW)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : InnerFibration (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) :=
    hCartL.innerFibration
  have : F_Lop.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  rw [← hImg]
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences φ_S hφ_cat) _).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_FLop))

/-- The Cartesian section `lTopCartesianSpaceSection K` pulled back to `rTop.{u}` and transported
along `opFunctor` and `lTopToRTopUniversalEquiv` to a coCartesian section
`rTopCocartesianSpaceSection K : (rTop.{u}).op ⟶ rTopUniversalFibration.{u}`. -/
private def rTopLTopSpaceSection (K : spaces.{u} _⦋0⦌) :
    (rTop.{u} : SSet.{u + 2}) ⟶ pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} :=
  pullback.lift (rTopToLTopOpLocal.{u} ≫ lTopCartesianSpaceSection K) (𝟙 _) (by
    rw [Category.assoc, lTopCartesianSpaceSection_comp_proj, Category.comp_id, Category.id_comp])

private def rTopCocartesianSpaceSection (K : spaces.{u} _⦋0⦌) :
    (rTop.{u} : SSet.{u + 2}).op ⟶ rTopUniversalFibration.{u} :=
  SSet.opFunctor.map (rTopLTopSpaceSection K) ≫ lTopToRTopUniversalEquiv.{u}

private theorem rTopCocartesianSpaceSection_proj (K : spaces.{u} _⦋0⦌) :
    rTopCocartesianSpaceSection K ≫ rTopUniversalProjection.{u} = 𝟙 (rTop.{u} : SSet.{u + 2}).op := by
  dsimp only [rTopCocartesianSpaceSection, rTopLTopSpaceSection]
  rw [Category.assoc, lTopToRTopUniversalEquiv_proj, ← SSet.opFunctor.map_comp,
    pullback.lift_snd, SSet.opFunctor.map_id]

private theorem isCocartesianEdge_rTopCocartesianSpaceSection (K : spaces.{u} _⦋0⦌)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op) :
    IsCocartesianEdge rTopUniversalProjection.{u} (e ≫ rTopCocartesianSpaceSection K) := by
  rw [rTopCocartesianSpaceSection, ← Category.assoc]
  apply isCocartesianEdge_lTopToRTopUniversalEquiv
  rw [isCocartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
    ← isCartesianEdge_iff_shared]
  have hPb : IsPullback (pullback.fst lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
      (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
      lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} := IsPullback.of_hasPullback _ _
  have hCartOp : IsCartesianEdge (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
      (opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app rTop.{u} ≫ rTopLTopSpaceSection K) := by
    apply isCartesianEdge_of_isPullback hPb
    rw [Category.assoc, Category.assoc, rTopLTopSpaceSection, pullback.lift_fst,
      ← Category.assoc, ← Category.assoc]
    have hMark : ∀ e', e' ∈ lTopMarkedFibration.{u}.left.marked ↔
        IsCartesianEdge lTopMarkedFibration.{u}.hom.hom e' :=
      ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 rlp_lTopMarkedFibration.{u}).2
    rw [← hMark]
    exact lTopCartesianSpaceSection_map_mem K _
  have hnat : SSet.opFunctor.map (SSet.opFunctor.map
      (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) =
      SSet.opFunctorCompOpFunctorIso.hom.app _ ≫
        pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality _
  have hnatSec : SSet.opFunctor.map (SSet.opFunctor.map (rTopLTopSpaceSection K)) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app _ =
      SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) ≫ rTopLTopSpaceSection K :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality _
  have hPbOp : IsPullback (SSet.opFunctorCompOpFunctorIso.hom.app _)
      (SSet.opFunctor.map (SSet.opFunctor.map (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})))
      (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
      (SSet.opFunctorCompOpFunctorIso.hom.app rTop.{u}) :=
    IsPullback.of_horiz_isIso ⟨hnat.symm⟩
  apply isCartesianEdge_of_isPullback hPbOp
  rw [LeanFormalizations.Quasicategories.opEdgeMap_comp, Category.assoc, hnatSec]
  exact hCartOp

set_option maxHeartbeats 2400000 in
/-- Evaluation of the spaces coefficient at `K` gives the corresponding vertex of
its marked Cartesian section. -/
private theorem lTopSpacesCoefficientFunctor_apply (K : spaces.{u} _⦋0⦌)
    (sS : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌) :
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let α : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (U.obj spaces.{u}.op)
      lTopMarkedFibration.{u}).left : SSet.{u + 2}) _⦋0⦌ :=
    (lTopSpacesCoeffSection.{u}.left.app (op ⦋0⦌) sS).1
  let hα_proj : (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u}).app
      (op ⦋0⦌) α = sS :=
    ConcreteCategory.congr_hom (congr_app (Over.w lTopSpacesCoeffSection.{u}) (op ⦋0⦌)) sS
  let F_Z := pullback lTopMarkedFibration.{u}.hom.hom (SSet.const sS : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
  let F_α : U.obj spaces.{u}.op ⟶ F_Z :=
    coefficientVertexFunctor rlp_lTopMarkedFibration.{u} α ≫
      (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const t)) hα_proj)).hom
  (F_α.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm K))) =
    SSet.yonedaEquiv (pullback.lift
      (SSet.const ((lTopCartesianSpaceSection K).app (op ⦋0⦌) sS)) (𝟙 Δ[0]) (by
        rw [SSet.const_comp, Category.id_comp]
        have h := ConcreteCategory.congr_hom (congr_app (lTopCartesianSpaceSection_comp_proj K) (op ⦋0⦌)) sS
        exact congrArg SSet.const h)) := by
  intro U α hα_proj F_Z F_α
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · -- Both project to `(lTopCartesianSpaceSection K).app (op ⦋0⦌) sS` in `lTopMarkedFibration.left.obj`!
    have hPre := coefficientFiberCoreIso_natural_pre (spaceOpPoint K) lTopMarkedFibration.{u}
      rlp_lTopMarkedFibration.{u} (SSet.const sS)
    let αFib : (pullback (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u})
        (SSet.const sS)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const α) (𝟙 Δ[0]) (by
        rw [SSet.const_comp, Category.id_comp, hα_proj]))
    have h1 := ConcreteCategory.congr_hom (congr_app hPre (op ⦋0⦌)) αFib
    have hF_eval : (F_α.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm K))) =
        (pointCotensorNatIso.hom.app F_Z).app (op ⦋0⦌)
          (((MonoidalClosed.pre (spaceOpPoint K)).app F_Z).app (op ⦋0⦌)
            (functionSpaceVertexEquiv (U.obj spaces.{u}.op) F_Z F_α)) := by
      rw [functionSpaceVertexEquiv_pre]
      exact (comp_evalAtVertex_pointCotensor (ULift.up (opObjEquiv.symm K)) F_α).symm
    have hα_eq : functionSpaceVertexEquiv (U.obj spaces.{u}.op) F_Z F_α =
        ((coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u}
          rlp_lTopMarkedFibration.{u} (SSet.const sS)).hom.app (op ⦋0⦌) αFib).1 := by
      have hGen : ∀ (t : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌) (ht :
          (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u}).app (op ⦋0⦌) α = t),
          functionSpaceVertexEquiv (U.obj spaces.{u}.op)
            (pullback lTopMarkedFibration.{u}.hom.hom (SSet.const t))
            (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} α ≫
              (eqToIso (congrArg (fun x ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const x)) ht)).hom) =
          ((coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u}
            rlp_lTopMarkedFibration.{u} (SSet.const t)).hom.app (op ⦋0⦌)
            (SSet.yonedaEquiv (pullback.lift (SSet.const α) (𝟙 Δ[0]) (by
              rw [SSet.const_comp, Category.id_comp, ht])))).1 := by
        rintro _ rfl
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        exact functionSpaceVertexEquiv_coefficientVertexFunctor rlp_lTopMarkedFibration.{u} α
      exact hGen sS hα_proj
    rw [hF_eval, hα_eq]
    have hComp : (pullback.fst lTopMarkedFibration.{u}.hom.hom (SSet.const sS)).app (op ⦋0⦌)
        ((pointCotensorNatIso.hom.app F_Z).app (op ⦋0⦌)
          (((MonoidalClosed.pre (spaceOpPoint K)).app F_Z).app (op ⦋0⦌)
            ((coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u}
              rlp_lTopMarkedFibration.{u} (SSet.const sS)).hom.app (op ⦋0⦌) αFib).1)) =
        (lTopCartesianSpaceSection K).app (op ⦋0⦌) sS := by
      have h1' : (((MonoidalClosed.pre (spaceOpPoint K)).app F_Z).app (op ⦋0⦌)
          ((coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u}
            rlp_lTopMarkedFibration.{u} (SSet.const sS)).hom.app (op ⦋0⦌) αFib).1) =
          ((coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}
            rlp_lTopMarkedFibration.{u} (SSet.const sS)).hom.app (op ⦋0⦌)
            (((Over.pullback (SSet.const sS)).map (coefficientProjectionPre (spaceOpPoint K)
              lTopMarkedFibration.{u})).left.app (op ⦋0⦌) αFib)).1 :=
        congrArg Subtype.val h1.symm
      rw [h1']
      have hPtFib := ConcreteCategory.congr_hom (congr_app
        (coefficientFiberCoreIso_point_comp_pointCotensor_fst lTopMarkedFibration.{u}
          rlp_lTopMarkedFibration.{u} (SSet.const sS)) (op ⦋0⦌))
        (((Over.pullback (SSet.const sS)).map (coefficientProjectionPre (spaceOpPoint K)
          lTopMarkedFibration.{u})).left.app (op ⦋0⦌) αFib)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hPtFib
      have hFstPre : (pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2})
          lTopMarkedFibration.{u}) (SSet.const sS)).app (op ⦋0⦌)
          (((Over.pullback (SSet.const sS)).map (coefficientProjectionPre (spaceOpPoint K)
            lTopMarkedFibration.{u})).left.app (op ⦋0⦌) αFib) =
          (lTopSpaceCoeffPointSection K).left.app (op ⦋0⦌) sS := by
        have hwPre : (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left ≫
            MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u} =
            MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u} :=
          Over.w (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u})
        have hLift := ConcreteCategory.congr_hom (congr_app
          (pullback.lift_fst (f := MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2})
              lTopMarkedFibration.{u}) (g := SSet.const sS)
            (pullback.fst (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u})
                (SSet.const sS) ≫
              (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left)
            (pullback.snd (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u})
                (SSet.const sS))
            (by rw [Category.assoc, hwPre]; exact pullback.condition)) (op ⦋0⦌)) αFib
        have hαFst : (pullback.fst (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op)
            lTopMarkedFibration.{u}) (SSet.const sS)).app (op ⦋0⦌) αFib = α := by
          have h := congrArg SSet.yonedaEquiv
            (pullback.lift_fst (f := MarkedSSet.coefficientProjection (U.obj spaces.{u}.op)
              lTopMarkedFibration.{u}) (g := SSet.const sS)
              (SSet.const α) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp, hα_proj]))
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
          exact h
        change _ = ((coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left.app (op ⦋0⦌))
          ((pullback.fst (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op)
            lTopMarkedFibration.{u}) (SSet.const sS)).app (op ⦋0⦌) αFib) at hLift
        have hEval := congrArg (fun v ↦
          (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left.app (op ⦋0⦌) v)
          hαFst
        refine hLift.trans (hEval.trans ?_)
        rw [lTopSpaceCoeffPointSection_left, NatTrans.comp_app, ConcreteCategory.comp_apply]
        rfl
      exact hPtFib.trans (by rw [hFstPre]; rfl)
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, pullback.lift_fst, SSet.yonedaEquiv_const]
    exact hComp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
where
  comp_evalAtVertex_pointCotensor {A B : SSet.{u + 2}} (a : A _⦋0⦌) (f : A ⟶ B) :
      (pointCotensorNatIso.hom.app B).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) B (SSet.const a ≫ f)) =
        f.app (op ⦋0⦌) a := by
    have h0 : (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ A) ≫ f = SSet.const (f.app (op ⦋0⦌) a) :=
      SSet.const_comp a f
    rw [h0]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, pointCotensorNatIso_hom_app, ← Category.assoc]
    have hL : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) B
        (SSet.const (f.app (op ⦋0⦌) a))) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
        lift (𝟙 (Δ[0] : SSet.{u + 2})) (𝟙 _) ≫
          ((Δ[0] : SSet.{u + 2}) ◁ SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) B
            (SSet.const (f.app (op ⦋0⦌) a)))) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hL, Category.assoc]
    change lift (𝟙 (Δ[0] : SSet.{u + 2})) (𝟙 _) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) B
        (SSet.const (f.app (op ⦋0⦌) a)))) = SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) a)
    rw [uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, SSet.yonedaEquiv_symm_zero,
      lift_fst_assoc, Category.id_comp]
  uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv {A B : SSet.{u + 2}} (g : A ⟶ B) :
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g)) =
        fst A (Δ[0] : SSet.{u + 2}) ≫ g := by
    have h1 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B g) =
        curry (fst A (Δ[0] : SSet.{u + 2}) ≫ g) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; rfl
    rw [h1, MonoidalClosed.uncurry_curry]

set_option maxHeartbeats 8000000 in
/-- Over `spacesRTopOpPoint`, `rTopCocartesianSpaceSection K` lands in `rTopSpacesFiber` at a vertex
isomorphic to `rTopSpacesFiberComparison (ULift.up K)` (by HTT 6.3.4.1, essential uniqueness of
inverse image functors `𝒮 ⟶ 𝒮`). -/
private theorem nonempty_rTopCocartesianSpaceSection_spaces_iso (K : spaces.{u} _⦋0⦌) :
    let v₀ : rTopSpacesFiber.{u} _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (spacesRTopOpPoint.{u} ≫ rTopCocartesianSpaceSection K)
        (𝟙 Δ[0]) (by rw [Category.assoc, rTopCocartesianSpaceSection_proj, Category.comp_id, Category.id_comp]))
    Nonempty (HomotopyCategory.mk v₀ ≅
      HomotopyCategory.mk (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) (ULift.up K))) := by
  intro v₀
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let sS := lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}
  let α : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (U.obj spaces.{u}.op)
      lTopMarkedFibration.{u}).left : SSet.{u + 2}) _⦋0⦌ :=
    (lTopSpacesCoeffSection.{u}.left.app (op ⦋0⦌) sS).1
  have hα_proj : (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u}).app
      (op ⦋0⦌) α = sS :=
    ConcreteCategory.congr_hom (congr_app (Over.w lTopSpacesCoeffSection.{u}) (op ⦋0⦌)) sS
  have hα_inv : isInverseImageCoeffVertex spaces.{u} α := by
    have h := (lTopSpacesCoeffSection.{u}.left.app (op ⦋0⦌) sS).property (𝟙 ⦋0⦌)
    simpa only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using h
  let F_Z := lTopSpacesFiber.{u}
  let F_α : U.obj spaces.{u}.op ⟶ F_Z :=
    coefficientVertexFunctor rlp_lTopMarkedFibration.{u} α ≫
      (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const t)) hα_proj)).hom
  let eFZ := lTopSpacesPullbackFiberIso.{u}
  let eOp := lTopSpacesOppositePullbackFiberIso.{u}
  let φ_S := lTopSpacesToRTopSpacesFiber.{u}
  have hφ_cat := categoricalEquivalences_lTopSpacesToRTopSpacesFiber.{u}
  let isoDom : U.obj spaces.{u} ≅ (U.obj spaces.{u}.op).op :=
    (U.mapIso (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).symm) ≪≫ (ToposShape.uliftOpIso spaces.{u}.op).symm
  let G_U : U.obj spaces.{u} ⟶ U.obj spaces.{u} :=
    isoDom.hom ≫ SSet.opFunctor.map (F_α ≫ eFZ.inv) ≫ eOp.hom ≫ φ_S ≫ rTopSpacesFiberInverse.{u}
  let G : spaces.{u} ⟶ spaces.{u} := fullyFaithfulSSetULift.{u + 1, u + 2}.preimage G_U
  have hGU_eq : U.map G = G_U := fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage G_U
  -- `G` is an inverse image functor `spaces ⟶ spaces`, hence homotopic to `𝟙 spaces` (HTT 6.3.4.1)!
  have hG_inv : IsInverseImageFunctor G := by
    have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
      isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
    have : F_Z.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    have : F_Z.op.Quasicategory := quasicategory_op
    let sα : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
      SSet.const ((MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u}).app
        (op ⦋0⦌) α)
    have : (pullback lTopMarkedFibration.{u}.hom.hom sα).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom sα)
    have : (pullback lTopMarkedFibration.{u}.hom.hom sα).op.Quasicategory := quasicategory_op
    have : spaces.{u}.op.Quasicategory := quasicategory_op
    have : (U.obj spaces.{u}.op).Quasicategory := (quasicategory_ulift_iff spaces.{u}.op).2 quasicategory_op
    have : (U.obj spaces.{u}.op).op.Quasicategory := quasicategory_op
    have : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
    let bCat : (pullback lTopMarkedFibration.{u}.hom.hom sα).op ⟶ U.obj spaces.{u} :=
      SSet.opFunctor.map (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const t)) hα_proj)).hom ≫
        SSet.opFunctor.map eFZ.inv ≫ eOp.hom ≫ φ_S ≫ rTopSpacesFiberInverse.{u}
    have : IsIso eOp.hom := eOp.isIso_hom
    have hbCat : SSet.categoricalEquivalences bCat :=
      SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso eOp.hom)
            (SSet.categoricalEquivalences.comp_mem _ _ hφ_cat
              categoricalEquivalences_rTopSpacesFiberInverse.{u})))
    have hEqF : AreEquivalentFunctors
        (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} α)) (U.map G) :=
      ⟨isoDom.inv, bCat, SSet.categoricalEquivalences.of_isIso _, hbCat, by
        rw [hGU_eq]; dsimp only [G_U, bCat, F_α]
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc]
        exact AreHomotopic.refl _⟩
    exact ⟨(preservesSmallColimits_ulift_iff.{u, u + 1} G).1 ((hEqF.preservesSmallColimits_iff.{u}).1 hα_inv.1),
      (isLeftExact_ulift_iff G).1 (hEqF.isLeftExact_iff.1 hα_inv.2)⟩
  have hG_id : AreHomotopic G (𝟙 spaces.{u}) :=
    isInfinityTopos_spaces.{u}.areHomotopic_of_isInverseImageFunctor_from_spaces hG_inv
      ⟨fun {K} _ q hq ↦ by
        have hq' : q ≫ 𝟙 spaces.{u} = q := Category.comp_id q
        exact hq'.symm ▸ hq, isLeftExact_of_isIso (𝟙 spaces.{u})⟩
  -- Compute `G_U (ULift.up K) = rTopSpacesFiberInverse v₀`!
  have hEval : G_U.app (op ⦋0⦌) (ULift.up K) = rTopSpacesFiberInverse.{u}.app (op ⦋0⦌) v₀ := by
    let zDom : (U.obj spaces.{u}.op) _⦋0⦌ := ULift.up (opObjEquiv.symm K)
    let fPt : (Δ[0] : SSet.{u + 2}) ⟶ F_Z :=
      pullback.lift (SSet.const ((lTopCartesianSpaceSection K).app (op ⦋0⦌) sS)) (𝟙 Δ[0]) (by
        rw [SSet.const_comp, Category.id_comp]
        have h := ConcreteCategory.congr_hom (congr_app (lTopCartesianSpaceSection_comp_proj K) (op ⦋0⦌)) sS
        exact congrArg SSet.const h)
    have hPt : (F_α.app (op ⦋0⦌) zDom) =
        SSet.yonedaEquiv fPt := lTopSpacesCoefficientFunctor_apply K sS
    -- Now apply `eFZ.inv`, `op`, `eOp`, `φ_S`, `rTopSpacesFiberInverse` to `hPt`!
    have hV₀ : φ_S.app (op ⦋0⦌) (eOp.hom.app (op ⦋0⦌)
        (opObjEquiv.symm (eFZ.inv.app (op ⦋0⦌) (F_α.app (op ⦋0⦌) zDom)))) = v₀ := by
      rw [hPt]
      apply SSet.yonedaEquiv.symm.injective
      dsimp only [v₀]
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · dsimp only [φ_S, lTopSpacesToRTopSpacesFiber]
        rw [pullback.lift_fst, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
          Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc _ (pullback.fst _ _)]
        have heOpFst : eOp.hom ≫ pullback.fst _ spacesRTopOpPoint.{u} =
            SSet.opFunctor.map (pullback.fst _ (SSet.const spacesRTopVertex.{u})) := lTopSpacesOppositePullbackFiberIso_hom_fst
        rw [heOpFst]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_const]
        change lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) _ = lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) _
        congr 1; apply SSet.opObjEquiv.injective
        change (pullback.fst (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
          (SSet.const spacesRTopVertex.{u})).app (op ⦋0⦌) (eFZ.inv.app (op ⦋0⦌) _) =
          (rTopLTopSpaceSection K).app (op ⦋0⦌) spacesRTopVertex.{u}
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · dsimp only [fPt, eFZ, lTopSpacesPullbackFiberIso, rTopLTopSpaceSection, Iso.trans_inv]
          have hCast : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op} (ht : t₁ = t₂),
              (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t) ht)).inv ≫
                pullback.fst lTopMarkedFibration.{u}.hom.hom t₁ =
                pullback.fst lTopMarkedFibration.{u}.hom.hom t₂ := by rintro _ _ rfl; exact Category.id_comp _
          rw [Category.assoc, Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_inv_fst,
            hCast (by rw [SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]),
            pullback.lift_fst, SSet.yonedaEquiv_symm_zero]
          conv_rhs => rw [← SSet.const_comp]
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, SSet.const_comp,
            rTopToLTopOpLocal_app_spacesRTopVertex, SSet.const_comp]
        · rw [SSet.yonedaEquiv_symm_zero]
          conv_rhs => rw [← SSet.const_comp]
          have hSect : rTopLTopSpaceSection K ≫
              pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u} = 𝟙 _ :=
            pullback.lift_snd _ _ _
          rw [Category.assoc (SSet.const spacesRTopVertex.{u}) (rTopLTopSpaceSection K), hSect,
            Category.comp_id, Category.assoc, pullback.condition, ← Category.assoc]
          have hSnd : (fPt ≫ eFZ.inv) ≫ pullback.snd
              (pullback.snd lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
              (SSet.const spacesRTopVertex.{u}) = 𝟙 Δ[0] :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          exact (congrArg (· ≫ SSet.const spacesRTopVertex.{u}) hSnd).trans (Category.id_comp _)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let f₀ : (U.obj spaces.{u}.op).op _⦋0⦌ → lTopSpacesPullbackFiber.{u}.op _⦋0⦌ :=
      (SSet.opFunctor.map (F_α ≫ eFZ.inv)).app (op ⦋0⦌)
    let f₁ : lTopSpacesPullbackFiber.{u}.op _⦋0⦌ → (U.obj spaces.{u}) _⦋0⦌ := fun z ↦
      rTopSpacesFiberInverse.{u}.app (op ⦋0⦌) (φ_S.app (op ⦋0⦌) (eOp.hom.app (op ⦋0⦌) z))
    have hDom : isoDom.hom.app (op ⦋0⦌) (ULift.up K) = opObjEquiv.symm zDom := rfl
    have hOp : f₀ (opObjEquiv.symm zDom) =
        opObjEquiv.symm (eFZ.inv.app (op ⦋0⦌) (F_α.app (op ⦋0⦌) zDom)) := rfl
    calc
      G_U.app (op ⦋0⦌) (ULift.up K) = f₁ (f₀ (isoDom.hom.app (op ⦋0⦌) (ULift.up K))) := rfl
      _ = f₁ (f₀ (opObjEquiv.symm zDom)) := congrArg (fun z ↦ f₁ (f₀ z)) hDom
      _ = f₁ (opObjEquiv.symm (eFZ.inv.app (op ⦋0⦌) (F_α.app (op ⦋0⦌) zDom))) := congrArg f₁ hOp
      _ = rTopSpacesFiberInverse.{u}.app (op ⦋0⦌) v₀ :=
        congrArg (rTopSpacesFiberInverse.{u}.app (op ⦋0⦌)) hV₀
  have hGU_id : AreHomotopic (G_U : spacesLifted.{u} ⟶ spacesLifted.{u}) (𝟙 spacesLifted.{u}) := by
    rw [← hGU_eq]
    have h1 := areHomotopic_uliftFunctor_map hG_id
    rwa [SSet.uliftFunctor.map_id] at h1
  obtain ⟨eG⟩ := hGU_id.nonempty_iso_app (ULift.up K : spacesLifted.{u} _⦋0⦌)
  have hInvIso : HomotopyCategory.mk (rTopSpacesFiberInverse.{u}.app (op ⦋0⦌) v₀) ≅
      HomotopyCategory.mk (ULift.up K : spacesLifted.{u} _⦋0⦌) := by
    rw [← hEval]
    exact eG
  obtain ⟨eComp⟩ := areHomotopic_rTopSpacesFiberInverse_comp_comparison.{u}.symm.nonempty_iso_app v₀
  have hV_back : HomotopyCategory.mk v₀ ≅
      HomotopyCategory.mk (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌)
        (rTopSpacesFiberInverse.{u}.app (op ⦋0⦌) v₀)) := by
    simpa only [NatTrans.id_app, types_id_apply, NatTrans.comp_app, types_comp_apply] using eComp
  exact ⟨hV_back ≪≫ (mapHomotopyCategory rTopSpacesFiberComparison.{u}).mapIso hInvIso⟩
set_option maxHeartbeats 800000 in
/-- On `(RTop_{/𝒮})ᵒᵖ`, `SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ rTopCocartesianSpaceSection K`
is homotopic to the `t = 1` face of `shapeCartesianLift` restricted to `ULift.up K`. -/
private theorem areHomotopic_rTopOverSpaces_cocartesianSection_shapeLift (K : spaces.{u} _⦋0⦌) :
    let S := rTopOverSpaces.{u}.op
    let R_K : (Δ[1] : SSet.{u + 2}) ⊗ S ⟶ rTopUniversalFibration.{u} :=
      ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (ULift.up K)) (𝟙 S)) ≫ shapeCartesianLift.{u}
    AreHomotopic
      (SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ rTopCocartesianSpaceSection K)
      (leftCylinderEndpoint 1 S ≫ R_K) := by
  intro S R_K
  let L_K : (Δ[1] : SSet.{u + 2}) ⊗ S ⟶ rTopUniversalFibration.{u} :=
    ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (ULift.up K)) (𝟙 S)) ≫ shapeCocartesianLift.{u}
  let L_S : (Δ[1] : SSet.{u + 2}) ⊗ S ⟶ rTopUniversalFibration.{u} :=
    rTopOverSpacesOpCylinder.{u} ≫ rTopCocartesianSpaceSection K
  have h1_eq : leftCylinderEndpoint 1 S ≫ R_K = leftCylinderEndpoint 1 S ≫ L_K := by
    dsimp only [R_K, L_K]
    have hComm := leftCylinderEndpoint_whiskerLeft 1
      (lift (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌) : S ⟶ spacesLifted.{u}) (𝟙 S))
    rw [← Category.assoc, hComm, Category.assoc, leftCylinderEndpoint_one_shapeCartesianLift,
      ← Category.assoc, ← hComm, Category.assoc]
  rw [h1_eq]
  have hLS_1 : leftCylinderEndpoint 1 S ≫ L_S =
      SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ rTopCocartesianSpaceSection K := by
    dsimp only [L_S]
    rw [← Category.assoc, leftCylinderEndpoint_one_rTopOverSpacesOpCylinder]
  rw [← hLS_1]
  let π := rTopUniversalProjection.{u}
  have hpOp : IsCartesianFibration (SSet.opFunctor.map π) :=
    isCocartesianFibration_rTopUniversalProjection.{u}
  let opCyl : (Δ[1] : SSet.{u + 2}) ⊗ S.op ≅ ((Δ[1] : SSet.{u + 2}) ⊗ S).op :=
    (tensorIso (stdSimplex.opIso ⦋1⦌).symm (Iso.refl S.op)) ≪≫
      (prodComparisonIso SSet.opFunctor Δ[1] S).symm
  let baseOp : (Δ[1] : SSet.{u + 2}) ⊗ S.op ⟶ ((rTop.{u} : SSet.{u + 2}).op).op :=
    opCyl.hom ≫ SSet.opFunctor.map rTopOverSpacesOpCylinder.{u}
  let L₁Op := opCyl.hom ≫ SSet.opFunctor.map L_S
  let L₂Op := opCyl.hom ≫ SSet.opFunctor.map L_K
  have hLS_proj : L_S ≫ π = rTopOverSpacesOpCylinder.{u} := by
    dsimp only [L_S]; rw [Category.assoc, rTopCocartesianSpaceSection_proj, Category.comp_id]
  have hLK_proj : L_K ≫ π = rTopOverSpacesOpCylinder.{u} := by
    dsimp only [L_K]; rw [Category.assoc, shapeCocartesianLift_proj]
    dsimp only [shapeBaseCylinder]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, lift_snd,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hL₁_p : L₁Op ≫ SSet.opFunctor.map π = baseOp := by
    dsimp only [L₁Op, baseOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp, hLS_proj]
  have hL₂_p : L₂Op ≫ SSet.opFunctor.map π = baseOp := by
    dsimp only [L₂Op, baseOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp, hLK_proj]
  have hEdgeOp (a : S.op _⦋0⦌) (f : (Δ[1] : SSet.{u + 2}) ⊗ S ⟶ rTopUniversalFibration.{u}) :
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ opCyl.hom ≫ SSet.opFunctor.map f =
        opEdgeMap (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv a)) ≫ f) := by
    unfold opEdgeMap
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ SSet.opFunctor.map f) (opCyl_edge_eq a)
  have hCart₁ (a : S.op _⦋0⦌) :
      IsCartesianEdge (SSet.opFunctor.map π) (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L₁Op) := by
    dsimp only [L₁Op]; rw [hEdgeOp]
    rw [isCartesianEdge_iff_shared, ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
      ← isCocartesianEdge_iff_shared]
    dsimp only [L_S]; rw [← Category.assoc]
    exact isCocartesianEdge_rTopCocartesianSpaceSection K _
  have hCart₂ (a : S.op _⦋0⦌) :
      IsCartesianEdge (SSet.opFunctor.map π) (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L₂Op) := by
    dsimp only [L₂Op]; rw [hEdgeOp]
    rw [isCartesianEdge_iff_shared, ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
      ← isCocartesianEdge_iff_shared]
    dsimp only [L_K]
    have hEq : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv a)) ≫
        ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌)) (𝟙 S)) =
        lift (𝟙 (Δ[1] : SSet.{u + 2}))
          (SSet.const (((ULift.up K : spacesLifted.{u} _⦋0⦌), opObjEquiv a) : shapeParam.{u} _⦋0⦌)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst, lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, lift_snd_assoc, lift_snd]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst]
          apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro z; rfl
        · rw [Category.assoc, lift_snd, Category.comp_id]
          apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro z; rfl
    rw [← Category.assoc, hEq]
    exact isCocartesianEdge_shapeCocartesianLift
      (((ULift.up K : spacesLifted.{u} _⦋0⦌), opObjEquiv a) : shapeParam.{u} _⦋0⦌)
  -- Build the fiber homotopy `K_fib : S.op ⊗ coherentIso ⟶ rTopUniversalFibration.op` at `t = 1`
  -- (corresponding to `t = 0` before `.op`, where both land constantly in `rTopSpacesFiber` at isomorphic vertices)!
  obtain ⟨eV⟩ := nonempty_rTopCocartesianSpaceSection_spaces_iso K
  have := coherentIso_kanComplex.{u + 2}
  have hConstHom : AreHomotopic
      (SSet.const (SSet.yonedaEquiv (pullback.lift (spacesRTopOpPoint.{u} ≫ rTopCocartesianSpaceSection K)
        (𝟙 Δ[0]) (by rw [Category.assoc, rTopCocartesianSpaceSection_proj, Category.comp_id, Category.id_comp]))) :
        (Δ[0] : SSet.{u + 2}) ⟶ rTopSpacesFiber.{u})
      (SSet.const (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) (ULift.up K))) := by
    let α : rTopSpacesFiber.{u} ⟶ (ihom (Δ[0] : SSet.{u + 2})).obj rTopSpacesFiber.{u} :=
      curry (snd (Δ[0] : SSet.{u + 2}) rTopSpacesFiber.{u})
    have hα (z : rTopSpacesFiber.{u} _⦋0⦌) :
        α.app (op ⦋0⦌) z = functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) rTopSpacesFiber.{u} (SSet.const z) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp]
      apply MonoidalClosed.uncurry_injective
      have hUnc : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) rTopSpacesFiber.{u} (SSet.const z))) =
          fst (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ SSet.const z := by
        have h1 : SSet.yonedaEquiv.symm
            (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) rTopSpacesFiber.{u} (SSet.const z)) =
            curry (fst (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ SSet.const z) := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [h1, MonoidalClosed.uncurry_curry]
      rw [hUnc, MonoidalClosed.uncurry_natural_left]
      dsimp only [α]
      rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
    refine (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩
    exact eqToIso (congrArg HomotopyCategory.mk (hα _).symm) ≪≫
      (mapHomotopyCategory α).mapIso eV ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hα _))
  obtain ⟨H_pt, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hConstHom
  let K_fib : S.op ⊗ SSet.coherentIso.{u + 2} ⟶ rTopUniversalFibration.{u}.op :=
    (stdSimplex.isTerminalObj₀.from S.op ⊗ₘ coherentIsoOpIso.{u + 2}.inv) ≫
      ((stdSimplex.opIso ⦋0⦌).inv ▷ SSet.coherentIso.{u + 2}.op) ≫
      Functor.LaxMonoidal.μ SSet.opFunctor Δ[0] SSet.coherentIso.{u + 2} ≫
      SSet.opFunctor.map (H_pt ≫ pullback.fst π spacesRTopOpPoint.{u})
  have hOpEnd (i : Fin 2) :
      leftCylinderEndpoint i S.op ≫ opCyl.hom =
        SSet.opFunctor.map (leftCylinderEndpoint i.rev S) := by
    apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] S).hom).1
    have hCancel : opCyl.hom ≫ (prodComparisonIso SSet.opFunctor Δ[1] S).hom =
        (stdSimplex.opIso ⦋1⦌).inv ⊗ₘ 𝟙 S.op := by
      dsimp only [opCyl, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, hCancel]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, prodComparisonIso_hom,
        CartesianMonoidalCategory.prodComparison_fst, ← SSet.opFunctor.map_comp, leftCylinderEndpoint,
        lift_fst, lift_fst_assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; fin_cases i <;> rfl
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, prodComparisonIso_hom,
        CartesianMonoidalCategory.prodComparison_snd, ← SSet.opFunctor.map_comp, leftCylinderEndpoint,
        lift_snd, SSet.opFunctor.map_id]
  have hK_end (x : SSet.coherentIso.{u + 2} _⦋0⦌) :
      lift (𝟙 S.op) (SSet.const x) ≫ K_fib =
        stdSimplex.isTerminalObj₀.from S.op ≫ (stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (lift (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const x) ≫
            H_pt ≫ pullback.fst π spacesRTopOpPoint.{u}) := by
    dsimp only [K_fib]
    rw [SSet.opFunctor.map_comp (lift (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const x))
      (H_pt ≫ pullback.fst π spacesRTopOpPoint.{u})]
    simp only [← Category.assoc]
    refine congrArg (· ≫ SSet.opFunctor.map (H_pt ≫ pullback.fst π spacesRTopOpPoint.{u})) ?_
    have hProd := isLimitOfPreserves SSet.opFunctor
      (tensorProductIsBinaryProduct (Δ[0] : SSet.{u + 2}) SSet.coherentIso.{u + 2})
    refine hProd.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change _ ≫ SSet.opFunctor.map (fst _ _) = _ ≫ SSet.opFunctor.map (fst _ _)
      rw [Category.assoc, Category.assoc, Category.assoc, Functor.Monoidal.μ_fst,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
        ← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, Category.comp_id,
        tensorHom_fst_assoc, lift_fst_assoc, Category.id_comp]
    · change _ ≫ SSet.opFunctor.map (snd _ _) = _ ≫ SSet.opFunctor.map (snd _ _)
      rw [Category.assoc, Category.assoc, Category.assoc, Functor.Monoidal.μ_snd,
        CartesianMonoidalCategory.whiskerRight_snd, Category.assoc, Category.assoc,
        ← SSet.opFunctor.map_comp, lift_snd]
      rw [tensorHom_snd, lift_snd_assoc]
      apply (cancel_mono coherentIsoOpIso.{u + 2}.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply (SSet.coherentIso.homEquivVertices S.op).injective
      funext w
      have h0 : ∀ v : SSet.coherentIso.{u + 2}.op _⦋0⦌,
          (coherentIsoOpIso.{u + 2}.hom.app (op ⦋0⦌) v).obj 0 = (opObjEquiv v).obj 0 := fun v ↦
        congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply
          (fun w : SSet.coherentIso.{u + 2}.op _⦋0⦌ ↦ (opObjEquiv w).obj 0)) v
      exact ((h0 (opObjEquiv.symm x)).trans
        (congrArg (fun z : SSet.coherentIso.{u + 2} _⦋0⦌ ↦ z.obj 0) (Equiv.apply_symm_apply _ _))).symm
  have hTermOp : stdSimplex.isTerminalObj₀.from S.op ≫ (stdSimplex.opIso ⦋0⦌).inv =
      SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from S) := by
    apply (cancel_mono (stdSimplex.opIso ⦋0⦌).hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hK_p : K_fib ≫ SSet.opFunctor.map π =
      fst S.op SSet.coherentIso.{u + 2} ≫ leftCylinderEndpoint 1 S.op ≫ baseOp := by
    dsimp only [K_fib, baseOp]
    rw [Category.assoc, Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp,
      Category.assoc, pullback.condition, SSet.comp_const, ← Category.assoc (leftCylinderEndpoint 1 S.op),
      hOpEnd 1, ← SSet.opFunctor.map_comp]
    change _ = fst S.op SSet.coherentIso.{u + 2} ≫ SSet.opFunctor.map
      (leftCylinderEndpoint 0 S ≫ rTopOverSpacesOpCylinder.{u})
    rw [leftCylinderEndpoint_zero_rTopOverSpacesOpCylinder]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
  have hK0 : lift (𝟙 S.op) (SSet.const SSet.coherentIso.x₀) ≫ K_fib =
      leftCylinderEndpoint 1 S.op ≫ L₁Op := by
    dsimp only [L₁Op]
    rw [← Category.assoc (leftCylinderEndpoint 1 S.op), hOpEnd 1, ← SSet.opFunctor.map_comp]
    change _ = SSet.opFunctor.map (leftCylinderEndpoint 0 S ≫ L_S)
    dsimp only [L_S]
    rw [← Category.assoc (leftCylinderEndpoint 0 S), leftCylinderEndpoint_zero_rTopOverSpacesOpCylinder]
    have hH0' : lift (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const SSet.coherentIso.x₀) ≫
        H_pt ≫ pullback.fst π spacesRTopOpPoint.{u} =
        spacesRTopOpPoint.{u} ≫ rTopCocartesianSpaceSection K := by
      rw [← Category.assoc, hH0]
      have hV := pullback.lift_fst (spacesRTopOpPoint.{u} ≫ rTopCocartesianSpaceSection K) (𝟙 Δ[0])
        (by rw [Category.assoc, rTopCocartesianSpaceSection_proj, Category.comp_id, Category.id_comp])
      exact (congrArg (· ≫ pullback.fst π spacesRTopOpPoint.{u})
        (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const])).trans hV
    rw [hK_end, hH0', ← Category.assoc, hTermOp, ← SSet.opFunctor.map_comp]
    refine congrArg SSet.opFunctor.map ?_
    rw [← Category.assoc, SSet.comp_const]
  have hK1 : lift (𝟙 S.op) (SSet.const SSet.coherentIso.x₁) ≫ K_fib =
      leftCylinderEndpoint 1 S.op ≫ L₂Op := by
    dsimp only [L₂Op]
    rw [← Category.assoc (leftCylinderEndpoint 1 S.op), hOpEnd 1, ← SSet.opFunctor.map_comp]
    change _ = SSet.opFunctor.map (leftCylinderEndpoint 0 S ≫ L_K)
    have hLK0 : leftCylinderEndpoint 0 S ≫ L_K =
        stdSimplex.isTerminalObj₀.from S ≫
          SSet.const (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) (ULift.up K)) ≫
          pullback.fst π spacesRTopOpPoint.{u} := by
      dsimp only [L_K]
      have hComm := leftCylinderEndpoint_whiskerLeft 0
        (lift (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌) : S ⟶ spacesLifted.{u}) (𝟙 S))
      rw [← Category.assoc, hComm, Category.assoc, leftCylinderEndpoint_zero_shapeCocartesianLift,
        ← Category.assoc, lift_fst]
      have hC : (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌) : S ⟶ spacesLifted.{u}) =
          stdSimplex.isTerminalObj₀.from S ≫ SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      have hEval : (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
          rTopSpacesFiberComparison.{u} =
        SSet.const (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) (ULift.up K)) :=
        SSet.const_comp _ _
      rw [hC, Category.assoc, reassoc_of% hEval]
    rw [hLK0]
    have hH1' : lift (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const SSet.coherentIso.x₁) ≫
        H_pt ≫ pullback.fst π spacesRTopOpPoint.{u} =
        SSet.const (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) (ULift.up K)) ≫
          pullback.fst π spacesRTopOpPoint.{u} := by
      rw [← Category.assoc, hH1]
    rw [hK_end, hH1', ← Category.assoc, hTermOp, ← SSet.opFunctor.map_comp]
  obtain ⟨HOp, _, hHOp₀, hHOp₁, _⟩ :=
    exists_coherentHomotopy_of_two_cartesianCylinderLifts hpOp baseOp L₁Op L₂Op
      hL₁_p hL₂_p hCart₁ hCart₂ K_fib hK_p hK0 hK1
  -- Restrict `HOp` to `t = 0` (`leftCylinderEndpoint 0 (S.op ⊗ J) ≫ HOp`) to get `AreHomotopic` of the opposites!
  have : rTopUniversalFibration.{u}.op.Quasicategory := quasicategory_op
  have hOpHom : AreHomotopic
      (SSet.opFunctor.map (leftCylinderEndpoint 1 S ≫ L_S))
      (SSet.opFunctor.map (leftCylinderEndpoint 1 S ≫ L_K)) := by
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨leftCylinderEndpoint 0 (S.op ⊗ SSet.coherentIso.{u + 2}) ≫ HOp, ?_, ?_⟩
    · rw [← Category.assoc,
        show lift (𝟙 S.op) (SSet.const SSet.coherentIso.x₀) ≫ leftCylinderEndpoint 0 (S.op ⊗ SSet.coherentIso.{u + 2}) =
          leftCylinderEndpoint 0 S.op ≫ ((Δ[1] : SSet.{u + 2}) ◁ lift (𝟙 S.op) (SSet.const SSet.coherentIso.x₀)) by
            apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const],
        Category.assoc, hHOp₀]
      dsimp only [L₁Op]; rw [← Category.assoc, hOpEnd 0, ← SSet.opFunctor.map_comp]; rfl
    · rw [← Category.assoc,
        show lift (𝟙 S.op) (SSet.const SSet.coherentIso.x₁) ≫ leftCylinderEndpoint 0 (S.op ⊗ SSet.coherentIso.{u + 2}) =
          leftCylinderEndpoint 0 S.op ≫ ((Δ[1] : SSet.{u + 2}) ◁ lift (𝟙 S.op) (SSet.const SSet.coherentIso.x₁)) by
            apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const],
        Category.assoc, hHOp₁]
      dsimp only [L₂Op]; rw [← Category.assoc, hOpEnd 0, ← SSet.opFunctor.map_comp]; rfl
  exact AreHomotopic.of_opFunctor_map hOpHom

private abbrev corepresentableSpaceFun (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ _).symm
    (spacesCorepresentableFamily.{u}.app (op ⦋0⦌) (opObjEquiv.symm K))

private theorem areHomotopic_ulift_corepresentableSpaceFun_spacesValueUniverseLift
    (K : spaces.{u} _⦋0⦌) :
    AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map (corepresentableSpaceFun K) ≫
      spacesValueUniverseLift.{u}) (printedCovariantYonedaRestriction K) := by
  simpa only [IsCorepresentedInSmallSpaces, Equiv.apply_symm_apply] using
    spacesCorepresentableFamily_corepresented (opObjEquiv.symm K)

private theorem isProSpace_corepresentableSpaceFun (K : spaces.{u} _⦋0⦌) :
    IsProSpace (corepresentableSpaceFun K) :=
  isProSpace_of_corepresentedInSmallSpaces
    (areHomotopic_ulift_corepresentableSpaceFun_spacesValueUniverseLift K)

/-- On vertices, `presheavesValueLift spaces.{u}.op` postcomposes `U.map F` with
`spacesValueUniverseLift`. -/
private theorem presheavesValueLift_app_vertex (F : spaces.{u}.op.op ⟶ spaces.{u}) :
    (presheavesValueLift spaces.{u}.op).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv spaces.{u}.op.op spaces.{u} F)) =
      functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op.op) spaces.{u + 1}
        ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u}) := by
  unfold presheavesValueLift
  change (((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op.op)).map
      spacesValueUniverseLift.{u}).app (op ⦋0⦌)
    ((simplicialULiftExpComparison.{u + 1, u + 2} spaces.{u}.op.op spaces.{u}).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv spaces.{u}.op.op spaces.{u} F)))) = _
  rw [simplicialULiftExpComparison_vertex, functionSpaceVertexEquiv_post]

/-- Evaluating `presheavesValueLift spaces.{u}.op` at `printedYonedaEvaluationVertex (opObjEquiv.symm K)`
agrees with lifting `evalAtVertex` and postcomposing with `spacesValueUniverseLift`. -/
private theorem presheavesValueLift_evalAtVertex (K : spaces.{u} _⦋0⦌) :
    presheavesValueLift spaces.{u}.op ≫
        evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) spaces.{u + 1} =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
          (evalAtVertex (opObjEquiv.symm (opObjEquiv.symm K)) spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  unfold presheavesValueLift
  rw [Category.assoc]
  have hPost : (ihom (U.obj spaces.{u}.op.op)).map spacesValueUniverseLift.{u} ≫
      evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) spaces.{u + 1} =
      evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) (U.obj spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
    rw [comp_evalAtVertex]
    have hU : MonoidalClosed.uncurry ((ihom (U.obj spaces.{u}.op.op)).map spacesValueUniverseLift.{u}) =
        (ihom.ev (U.obj spaces.{u}.op.op)).app (U.obj spaces.{u}) ≫ spacesValueUniverseLift.{u} := by
      have h := MonoidalClosed.uncurry_natural_right
        (𝟙 ((ihom (U.obj spaces.{u}.op.op)).obj (U.obj spaces.{u}))) spacesValueUniverseLift.{u}
      simpa only [Category.id_comp, MonoidalClosed.uncurry_id_eq_ev] using h
    rw [hU, ← Category.assoc]
    rfl
  rw [hPost, ← Category.assoc]
  congr 1
  rw [comp_evalAtVertex, simplicialULiftExpComparison, MonoidalClosed.uncurry_curry, ← Category.assoc]
  have hLift : lift (SSet.const (printedYonedaEvaluationVertex (opObjEquiv.symm K)))
        (𝟙 (U.obj ((ihom spaces.{u}.op.op).obj spaces.{u}))) ≫
      Functor.LaxMonoidal.μ U spaces.{u}.op.op ((ihom spaces.{u}.op.op).obj spaces.{u}) =
      U.map (lift (SSet.const (opObjEquiv.symm (opObjEquiv.symm K))) (𝟙 _)) := by
    have hProd := isLimitOfPreserves U
      (tensorProductIsBinaryProduct spaces.{u}.op.op ((ihom spaces.{u}.op.op).obj spaces.{u}))
    refine hProd.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change _ ≫ U.map (fst _ _) = _ ≫ U.map (fst _ _)
      rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst, ← U.map_comp, lift_fst]
      rfl
    · change _ ≫ U.map (snd _ _) = _ ≫ U.map (snd _ _)
      rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd, ← U.map_comp, lift_snd, U.map_id]
  rw [hLift, ← U.map_comp]
  rfl

/-! ### Section 3: Link 6 — Yoneda evaluation on `proSpaceFunctors` -/

set_option maxHeartbeats 1000000 in
/-- Over `U.obj proSpaceFunctors.{u}`, the point undercategory of the representable pro-space
`corepresentableSpaceFun K` is covariantly equivalent to the pullback of
`spacesLifted_{ULift.up point /} ⟶ spacesLifted` along evaluation at `ULift.up K`. -/
private theorem leftFibrationCovariantZigzag_proSpaceFunctors_yoneda (K : spaces.{u} _⦋0⦌) :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let yF : (U.obj (proSpaceFunctors.{u} : SSet.{u + 1})) _⦋0⦌ :=
      ULift.up (proSpaceFunctorVertex (corepresentableSpaceFun K) (isProSpace_corepresentableSpaceFun K))
    let evK : U.obj (proSpaceFunctors.{u} : SSet.{u + 1}) ⟶ spacesLifted.{u} :=
      U.map (proSpaceFunctors.{u}.ι ≫ evalAtVertex K spaces.{u})
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u})) evK))
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const yF : (Δ[0] : SSet.{u + 2}) ⟶ U.obj (proSpaceFunctors.{u} : SSet.{u + 1})))) := by
  intro U yF evK
  let ι_op : spaces.{u}.op.op ⟶ spaces.{u} := (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom
  let pre_op : (ihom spaces.{u}).obj spaces.{u} ⟶ (ihom spaces.{u}.op.op).obj spaces.{u} :=
    (MonoidalClosed.pre ι_op).app spaces.{u}
  let j_pro : U.obj (proSpaceFunctors.{u} : SSet.{u + 1}) ⟶ printedPresheaves spaces.{u}.op :=
    U.map (proSpaceFunctors.{u}.ι ≫ pre_op) ≫ presheavesValueLift spaces.{u}.op
  have : (U.obj (proSpaceFunctors.{u} : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  -- Step 1: `j_pro` is fully faithful (so `rightMappingSpaceMap j_pro` is a geometric equivalence!).
  have hj_ff : SimplicialMap.IsFullyFaithful j_pro := by
    have hPreIso : IsIso pre_op := by
      let e : (ihom spaces.{u}).obj spaces.{u} ≅ (ihom spaces.{u}.op.op).obj spaces.{u} :=
        (MonoidalClosed.internalHom.mapIso (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).op).app spaces.{u}
      exact inferInstanceAs (IsIso e.hom)
    have hSubFF : SimplicialMap.IsFullyFaithful (U.map (proSpaceFunctors.{u}.ι ≫ pre_op)) := by
      rw [U.map_comp]
      have h1 : SimplicialMap.IsFullyFaithful (U.map proSpaceFunctors.{u}.ι) :=
        (isFullyFaithful_ulift_iff.{u + 1, u + 2} proSpaceFunctors.{u}.ι).2
          (isFullyFaithful_fullSubcategory_ι proSpaceObjects.{u})
      have h2 : SimplicialMap.IsFullyFaithful (U.map pre_op) :=
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
            (SSet.categoricalEquivalences.of_isIso _))).1
      intro x y
      have := h1 x y
      have := h2 ((coherentRealization.map (U.map proSpaceFunctors.{u}.ι)).obj x)
        ((coherentRealization.map (U.map proSpaceFunctors.{u}.ι)).obj y)
      change IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map (U.map proSpaceFunctors.{u}.ι ≫ U.map pre_op)).map x y))
      rw [coherentRealization.map_comp]
      change IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map _).map x y ≫ (coherentRealization.map _).map _ _))
      rw [Functor.map_comp]; infer_instance
    have hValFF : SimplicialMap.IsFullyFaithful (presheavesValueLift spaces.{u}.op) :=
      LargeUniverseToposSheaves.isFullyFaithful_presheavesValueLift spaces.{u}.op
    intro x y
    have h1 := hSubFF x y
    have h2 := hValFF ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).obj x)
      ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).obj y)
    have h1' : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).map x y)) := h1
    have h2' : IsIso (simplicialGeometricWeakEquivalences.Q.map
        ((coherentRealization.map (presheavesValueLift spaces.{u}.op)).map
          ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).obj x)
          ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).obj y))) := h2
    change IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map j_pro).map x y))
    have hComp : coherentRealization.map j_pro =
        coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op)) ≫
          coherentRealization.map (presheavesValueLift spaces.{u}.op) :=
      coherentRealization.map_comp _ _
    rw [hComp]
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).map x y ≫
        (coherentRealization.map (presheavesValueLift spaces.{u}.op)).map
          ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).obj x)
          ((coherentRealization.map (U.map (proSpaceFunctors.{u}.ι ≫ pre_op))).obj y)))
    rw [simplicialGeometricWeakEquivalences.Q.map_comp]
    infer_instance
  -- Step 2: `j_pro` maps `yF` to a vertex isomorphic in `Ho(printedPresheaves spaces.op)` to `printedYonedaVertex (opObjEquiv.symm K)`!
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : (U.obj spaces.{u}.op.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have hVertexIso : Nonempty (HomotopyCategory.mk (j_pro.app (op ⦋0⦌) yF) ≅
      HomotopyCategory.mk (printedYonedaVertex (opObjEquiv.symm K))) := by
    have hHom := areHomotopic_ulift_corepresentableSpaceFun_spacesValueUniverseLift K
    have hHomPre := hHom.comp_left (U.map ι_op)
    have hLeft : (functionSpaceVertexEquiv (U.obj spaces.{u}.op.op) spaces.{u + 1}).symm
        (j_pro.app (op ⦋0⦌) yF) =
        U.map ι_op ≫ U.map (corepresentableSpaceFun K) ≫ spacesValueUniverseLift.{u} := by
      apply (functionSpaceVertexEquiv _ _).injective; rw [Equiv.apply_symm_apply]
      change (presheavesValueLift spaces.{u}.op).app (op ⦋0⦌)
        (ULift.up (((MonoidalClosed.pre ι_op).app spaces.{u}).app (op ⦋0⦌)
          (proSpaceFunctorVertex (corepresentableSpaceFun K) (isProSpace_corepresentableSpaceFun K)).val)) = _
      rw [proSpaceFunctorVertex_val, functionSpaceVertexEquiv_pre, presheavesValueLift_app_vertex,
        U.map_comp, Category.assoc]
    have hRight : (functionSpaceVertexEquiv (U.obj spaces.{u}.op.op) spaces.{u + 1}).symm
        (printedYonedaVertex (opObjEquiv.symm K)) =
        U.map ι_op ≫ printedCovariantYonedaRestriction K :=
      printedYonedaVertex_eq_printedCovariantYonedaRestriction K
    have hHom2 : AreHomotopic
        ((functionSpaceVertexEquiv (U.obj spaces.{u}.op.op) spaces.{u + 1}).symm (j_pro.app (op ⦋0⦌) yF))
        ((functionSpaceVertexEquiv (U.obj spaces.{u}.op.op) spaces.{u + 1}).symm
          (printedYonedaVertex (opObjEquiv.symm K))) := by
      rw [hLeft, hRight]; exact hHomPre
    obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom2
    exact ⟨eqToIso (congrArg HomotopyCategory.mk (Equiv.apply_symm_apply _ _)).symm ≪≫ e ≪≫
      eqToIso (congrArg HomotopyCategory.mk (Equiv.apply_symm_apply _ _))⟩
  -- Step 3: `j_pro ≫ evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) spaces.{u + 1} = evK ≫ spacesValueUniverseLift.{u}`!
  have hEvEq : j_pro ≫ evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) spaces.{u + 1} =
      evK ≫ spacesValueUniverseLift.{u} := by
    have hPreEv : pre_op ≫ evalAtVertex (opObjEquiv.symm (opObjEquiv.symm K)) spaces.{u} =
        evalAtVertex K spaces.{u} :=
      pre_comp_evalAtVertex ι_op (opObjEquiv.symm (opObjEquiv.symm K))
    dsimp only [j_pro, evK]
    rw [Category.assoc, presheavesValueLift_evalAtVertex, ← Category.assoc, ← U.map_comp,
      Category.assoc, hPreEv]
  -- Step 4: Chain `pointUnderComparison_pullback_zigzag`, `leftFibrationCovariantZigzag_pointUnder_of_iso`,
  -- `printedYonedaEvaluation_corepresentable`, and `pointedSpacesValueUniverseLiftPullbackIso`!
  have h1Raw := pointUnderComparison_pullback_zigzag j_pro yF (𝟙 _) fun x ↦ by
    have hMap := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j_pro).1
      hj_ff yF x
    have hIso := rightMappingSpaceIso_naturality j_pro yF x
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).1
      (hIso.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hMap))
  have hLF_yF : leftFibrations (simplicialUndercategoryProjection
      (SSet.const yF : (Δ[0] : SSet.{u + 2}) ⟶ U.obj (proSpaceFunctors.{u} : SSet.{u + 1}))) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hLF_jF : leftFibrations (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (j_pro.app (op ⦋0⦌) yF) : (Δ[0] : SSet.{u + 2}) ⟶ printedPresheaves spaces.{u}.op)) j_pro) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  have h1 : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const yF : (Δ[0] : SSet.{u + 2}) ⟶ U.obj (proSpaceFunctors.{u} : SSet.{u + 1}))))
      ((Over.pullback j_pro).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (j_pro.app (op ⦋0⦌) yF) : (Δ[0] : SSet.{u + 2}) ⟶ printedPresheaves spaces.{u}.op)))) :=
    Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app _).symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hLF_yF))
      (Relation.EqvGen.trans _ _ _ h1Raw
        (LeftFibrationCovariantZigzag.of_iso
          (overPullbackEqIso (Category.id_comp j_pro) _) hLF_jF))
  obtain ⟨eV⟩ := hVertexIso
  have h2 := leftFibrationCovariantZigzag_pullback j_pro (leftFibrationCovariantZigzag_pointUnder_of_iso eV)
  have h3 := leftFibrationCovariantZigzag_pullback j_pro
    (printedYonedaEvaluation_corepresentable (opObjEquiv.symm K))
  have hLF_pt : leftFibrations (pullback.snd pointedSpacesProjection.{u + 1}
      (j_pro ≫ evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) spaces.{u + 1})) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have h4 := LeftFibrationCovariantZigzag.of_iso
    ((Over.pullbackComp j_pro (evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm K)) spaces.{u + 1})).app
      (Over.mk pointedSpacesProjection.{u + 1})).symm hLF_pt
  have h5 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 1} (evK ≫ spacesValueUniverseLift.{u})))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u})) evK)) := by
    -- Pull back `pointedSpacesValueUniverseLiftPullbackIso (𝟙 spaces.{u})` along `evK`!
    have hIsoId : Over.mk (pullback.snd pointedSpacesProjection.{u + 1} spacesValueUniverseLift.{u}) ≅
        Over.mk (simplicialUndercategoryProjection
          (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u})) := by
      have h1' : Over.mk (U.map (pullback.snd pointedSpacesProjection.{u} (𝟙 spaces.{u}))) ≅
          Over.mk (pullback.snd pointedSpacesProjection.{u + 1} spacesValueUniverseLift.{u}) :=
        pointedSpacesValueUniverseLiftPullbackIso (𝟙 spaces.{u}) ≪≫
          overPullbackEqIso (show SSet.uliftFunctor.map (𝟙 spaces.{u}) ≫ spacesValueUniverseLift.{u} =
            spacesValueUniverseLift.{u} by rw [SSet.uliftFunctor.map_id, Category.id_comp])
            (Over.mk pointedSpacesProjection.{u + 1})
      have h2' : Over.mk (U.map (pullback.snd pointedSpacesProjection.{u} (𝟙 spaces.{u}))) ≅
          Over.mk (U.map pointedSpacesProjection.{u}) :=
        (Over.post U).mapIso ((Over.pullbackId).app (Over.mk pointedSpacesProjection.{u}))
      have h3' : Over.mk (U.map pointedSpacesProjection.{u}) ≅
          Over.mk (simplicialUndercategoryProjection
            (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u})) := by
        exact liftedPointedSpacesProjectionIso.{u}
      exact h1'.symm ≪≫ h2' ≪≫ h3'
    have hPbIso := (Over.pullbackComp evK spacesValueUniverseLift.{u}).app
      (Over.mk pointedSpacesProjection.{u + 1}) ≪≫ (Over.pullback evK).mapIso hIsoId
    exact LeftFibrationCovariantZigzag.of_iso hPbIso
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)))
  have hLF_ev : leftFibrations (pullback.snd pointedSpacesProjection.{u + 1}
      (evK ≫ spacesValueUniverseLift.{u})) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hCh : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const yF : (Δ[0] : SSet.{u + 2}) ⟶ _)))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 1} (evK ≫ spacesValueUniverseLift.{u}))) :=
    Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h2
        (Relation.EqvGen.trans _ _ _ h3
          (Relation.EqvGen.trans _ _ _ h4
            (LeftFibrationCovariantZigzag.of_iso (overPullbackEqIso hEvEq _) hLF_ev))))
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hCh h5)

/-! ### Section 4: Assembling the full covariant zigzag over `(rTop.{u}).op` -/

set_option maxHeartbeats 600000 in
/-- Over `rTopOverSpaces.{u}.op`, the pullback of `(rTop.{u}.op)_{(spaceSliceVertex K)ᵒᵖ /}` along
`rTopOverSpacesProjection.op` is covariantly equivalent to the pullback of
`(proSpacesLifted.{u}.op)_{(spacesToProSpacesLifted K)ᵒᵖ /}` along `shapeOverSpaces.op`. -/
theorem leftFibrationCovariantZigzag_rTopOverSpaces_spaceSlice_shape (K : spaces.{u} _⦋0⦌) :
    let yK : proSpacesLifted.{u} _⦋0⦌ := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
        (SSet.opFunctor.map rTopOverSpacesProjection.{u})))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map shapeOverSpaces.{u}))) := by
  intro yK
  let S := rTopOverSpaces.{u}.op
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (LTop.{u} : SSet.{u + 2}).op.op.Quasicategory := quasicategory_op
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.op.Quasicategory := quasicategory_op
  -- Link 1 + Link 2: Base-change `rightFibrationZigzag_lTopSlice_to_universalSections K` along
  -- `rTopOverSpacesProjection ≫ rTopToLTopOpLocal` and pass to left fibrations over `S`!
  have h12_RF := (rightFibrationZigzag_lTopSlice_to_universalSections K).baseChange
    (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u})
  have h12_LF := h12_RF.to_leftFibrationCovariantZigzag_op
  -- Identify the LHS of `h12_LF` with `(Over.pullback rTopOverSpacesProjection.op).obj ((rTop.op)_{spaceSliceVertex K^op /})`!
  have hLHS : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
        (SSet.opFunctor.map rTopOverSpacesProjection.{u})))
      (Over.mk (SSet.opFunctor.map (pullback.snd
        (simplicialOvercategoryProjection
          (SSet.const (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)) :
            (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
        (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u})))) := by
    let qOp := SSet.opFunctor.map rTopToLTopOpLocal.{u}
    have hqOp_cat : SSet.categoricalEquivalences qOp :=
      (SSet.categoricalEquivalences_op_iff _).2 categoricalEquivalences_rTopToLTopOpLocal.{u}
    have hPt :=
      pointUnderComparison_pullback_zigzag qOp (opObjEquiv.symm (spaceSliceVertex K))
        (SSet.opFunctor.map rTopOverSpacesProjection.{u}) fun x ↦
          geometric_rightMap_of_categorical qOp hqOp_cat _ _
    have hVertex : qOp.app (op ⦋0⦌) (opObjEquiv.symm (spaceSliceVertex K)) =
        opObjEquiv.symm (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)) := by
      apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]
      exact rTopToLTopOpLocal_app_spaceSliceVertex K
    rw [hVertex] at hPt
    let pOver := simplicialOvercategoryProjection
      (SSet.const (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
    have hOpIso : Over.mk (SSet.opFunctor.map (pullback.snd pOver (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}))) ≅
        (Over.pullback (SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ qOp)).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K))) :
              (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op.op))) :=
      pullbackOpOverIso (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K))
        (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≪≫
      overPullbackEqIso (SSet.opFunctor.map_comp rTopOverSpacesProjection.{u} rTopToLTopOpLocal.{u})
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K))) :
            (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op.op)))
    have hLF_rhs : leftFibrations (SSet.opFunctor.map (pullback.snd pOver
        (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}))) :=
      (leftFibrations_iff_op_rightFibrations _).2 (by
        have hRF := rightFibrations.of_isPullback (IsPullback.of_hasPullback pOver
            (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}))
          ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
        have hIso : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map (pullback.snd pOver
              (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u})))) ≅
            Arrow.mk (pullback.snd pOver (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u})) :=
          Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app _) (SSet.opFunctorCompOpFunctorIso.app _)
            (SSet.opFunctorCompOpFunctorIso.hom.naturality _)
        exact (rightFibrations.arrow_mk_iso_iff hIso).2 hRF)
    exact Relation.EqvGen.trans _ _ _ hPt (LeftFibrationCovariantZigzag.of_iso hOpIso.symm hLF_rhs)
  -- Link 3: Identify the RHS of `h12_LF` with `pullback (E_{t₀ /} ⟶ E) (rTopOverSpacesProjection.op ≫ rTopCocartesianSpaceSection K)`!
  let t₀ : rTopUniversalFibration.{u} _⦋0⦌ :=
    (pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u}).app (op ⦋0⦌) rTopSpacesFinalVertex.{u}
  have hLink3 : LeftFibrationCovariantZigzag
      (Over.mk (SSet.opFunctor.map (pullback.snd
        (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K))
        (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}))))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ rTopUniversalFibration.{u}))
        (SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ rTopCocartesianSpaceSection K))) := by
    let E_L := pullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}
    have hSqId : IsPullback lTopMarkedFibration.{u}.hom.hom (𝟙 _) (𝟙 _) lTopMarkedFibration.{u}.hom.hom :=
      IsPullback.of_id_snd (f := lTopMarkedFibration.{u}.hom.hom)
    have hE_L_cat : SSet.categoricalEquivalences (pullback.fst lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}) :=
      categoricalEquivalences_of_pullbackMap
        (IsPullback.of_hasPullback lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u}).flip
        hSqId
        isCartesianFibration_lTopMarkedFibration.{u}.quasicategoryIsofibrations
        isCartesianFibration_lTopMarkedFibration.{u}.quasicategoryIsofibrations
        (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
        categoricalEquivalences_rTopToLTopOpLocal.{u}
        (SSet.categoricalEquivalences.id_mem _)
        (SSet.categoricalEquivalences.id_mem _)
        pullback.condition
        (by rw [Category.comp_id])
    have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
      isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
    have : lTopMarkedFibration.{u}.left.obj.Quasicategory :=
      quasicategory_of_innerFibration lTopMarkedFibration.{u}.hom.hom
    have : lTopMarkedFibration.{u}.left.obj.op.Quasicategory := quasicategory_op
    have : E_L.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    have : E_L.op.Quasicategory := quasicategory_op
    let fZ : E_L.op ⟶ lTopMarkedFibration.{u}.left.obj.op :=
      SSet.opFunctor.map (pullback.fst lTopMarkedFibration.{u}.hom.hom rTopToLTopOpLocal.{u})
    have hfZ_cat : SSet.categoricalEquivalences fZ := (SSet.categoricalEquivalences_op_iff _).2 hE_L_cat
    have hV_Z : fZ.app (op ⦋0⦌) (opObjEquiv.symm rTopLTopInitialVertex.{u}) =
        opObjEquiv.symm lTopUniversalInitialVertex.{u} := by
      apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]
      have h := congrArg SSet.yonedaEquiv
        (pullback.lift_fst (f := lTopMarkedFibration.{u}.hom.hom) (g := rTopToLTopOpLocal.{u})
          (SSet.const lTopUniversalInitialVertex.{u})
          (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (by
            rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
            exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
              lTopUniversalInitialVertex_proj))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    have hV_E : lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) (opObjEquiv.symm rTopLTopInitialVertex.{u}) = t₀ := by
      have hw : SSet.const (lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) (opObjEquiv.symm rTopLTopInitialVertex.{u})) ≫
            rTopUniversalProjection.{u} = 𝟙 Δ[0] ≫ spacesRTopOpPoint.{u} := by
        rw [SSet.const_comp, Category.id_comp]
        have h := ConcreteCategory.congr_hom (congr_app lTopToRTopUniversalEquiv_proj.{u} (op ⦋0⦌))
          (opObjEquiv.symm rTopLTopInitialVertex.{u})
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        change SSet.const _ = SSet.const (opObjEquiv.symm spacesRTopVertex.{u})
        rw [h]; congr 1; apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]
        have h2 := congrArg SSet.yonedaEquiv
          (pullback.lift_snd (f := lTopMarkedFibration.{u}.hom.hom) (g := rTopToLTopOpLocal.{u})
            (SSet.const lTopUniversalInitialVertex.{u})
            (SSet.const spacesRTopVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (by
              rw [SSet.const_comp, SSet.const_comp, rTopToLTopOpLocal_app_spacesRTopVertex]
              exact congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
                lTopUniversalInitialVertex_proj))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
        exact h2
      have h := congrArg SSet.yonedaEquiv
        (pullback.lift_fst (f := rTopUniversalProjection.{u}) (g := spacesRTopOpPoint.{u})
          (SSet.const (lTopToRTopUniversalEquiv.{u}.app (op ⦋0⦌) (opObjEquiv.symm rTopLTopInitialVertex.{u})))
          (𝟙 Δ[0]) hw)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h.symm
    let secS : S ⟶ E_L.op := SSet.opFunctor.map (rTopOverSpacesProjection.{u} ≫ rTopLTopSpaceSection K)
    have hZ1 := pointUnderComparison_pullback_zigzag fZ (opObjEquiv.symm rTopLTopInitialVertex.{u}) secS
      fun _ ↦ geometric_rightMap_of_categorical fZ hfZ_cat _ _
    have hZ2 := pointUnderComparison_pullback_zigzag lTopToRTopUniversalEquiv.{u}
      (opObjEquiv.symm rTopLTopInitialVertex.{u}) secS
      fun _ ↦ geometric_rightMap_of_categorical lTopToRTopUniversalEquiv.{u}
        categoricalEquivalences_lTopToRTopUniversalEquiv.{u} _ _
    have hSecZ : secS ≫ fZ = SSet.opFunctor.map
        ((rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≫ lTopCartesianSpaceSection K) := by
      dsimp only [secS, fZ, rTopLTopSpaceSection]
      rw [← SSet.opFunctor.map_comp, Category.assoc, pullback.lift_fst, Category.assoc]
    have hSecE : secS ≫ lTopToRTopUniversalEquiv.{u} =
        SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ rTopCocartesianSpaceSection K := by
      dsimp only [secS, rTopCocartesianSpaceSection]
      rw [SSet.opFunctor.map_comp, Category.assoc]
    have hLF_mid : leftFibrations (((Over.pullback (SSet.opFunctor.map
        ((rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≫ lTopCartesianSpaceSection K))).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm lTopUniversalInitialVertex.{u}) :
            (Δ[0] : SSet.{u + 2}) ⟶ lTopMarkedFibration.{u}.left.obj.op)))).hom) :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    have hLF_t₀' : leftFibrations (((Over.pullback (SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫
        rTopCocartesianSpaceSection K)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ rTopUniversalFibration.{u})))).hom) :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    have hZ1' : LeftFibrationCovariantZigzag
        ((Over.pullback secS).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm rTopLTopInitialVertex.{u}) : (Δ[0] : SSet.{u + 2}) ⟶ E_L.op))))
        ((Over.pullback (SSet.opFunctor.map
          ((rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≫ lTopCartesianSpaceSection K))).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm lTopUniversalInitialVertex.{u}) :
              (Δ[0] : SSet.{u + 2}) ⟶ lTopMarkedFibration.{u}.left.obj.op)))) :=
      Relation.EqvGen.trans _ _ _ hZ1 (LeftFibrationCovariantZigzag.of_iso
        ((Over.pullback (secS ≫ fZ)).mapIso
          (eqToIso (congrArg (fun v ↦ Over.mk (simplicialUndercategoryProjection
            (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ lTopMarkedFibration.{u}.left.obj.op))) hV_Z)) ≪≫
          overPullbackEqIso hSecZ _) hLF_mid)
    have hZ2' : LeftFibrationCovariantZigzag
        ((Over.pullback secS).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm rTopLTopInitialVertex.{u}) : (Δ[0] : SSet.{u + 2}) ⟶ E_L.op))))
        ((Over.pullback (SSet.opFunctor.map rTopOverSpacesProjection.{u} ≫ rTopCocartesianSpaceSection K)).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ rTopUniversalFibration.{u})))) :=
      Relation.EqvGen.trans _ _ _ hZ2 (LeftFibrationCovariantZigzag.of_iso
        ((Over.pullback (secS ≫ lTopToRTopUniversalEquiv.{u})).mapIso
          (eqToIso (congrArg (fun v ↦ Over.mk (simplicialUndercategoryProjection
            (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ rTopUniversalFibration.{u}))) hV_E)) ≪≫
          overPullbackEqIso hSecE _) hLF_t₀')
    have hIsoZ : Over.mk (SSet.opFunctor.map (pullback.snd
        (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K))
        (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}))) ≅
        (Over.pullback (SSet.opFunctor.map
          ((rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≫ lTopCartesianSpaceSection K))).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm lTopUniversalInitialVertex.{u}) :
              (Δ[0] : SSet.{u + 2}) ⟶ lTopMarkedFibration.{u}.left.obj.op))) := by
      let eComp : Over.mk (pullback.snd
          (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K))
          (rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u})) ≅
          Over.mk (pullback.snd lTopOverInitialProj.{u}
            ((rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≫ lTopCartesianSpaceSection K)) :=
        Over.isoMk (pullbackLeftPullbackSndIso _ _ _) (pullbackLeftPullbackSndIso_hom_snd _ _ _)
      exact (Over.post SSet.opFunctor).mapIso eComp ≪≫
        pullbackOpOverIso lTopUniversalInitialVertex.{u}
          ((rTopOverSpacesProjection.{u} ≫ rTopToLTopOpLocal.{u}) ≫ lTopCartesianSpaceSection K)
    exact Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso hIsoZ hLF_mid)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hZ1') hZ2')
  -- Link 4: Homotopy to `R_K|_1`, pass to `fixedSourceArrowsTarget t₀`, transport along `R_K` to `R_K|_0`!
  let R_K : (Δ[1] : SSet.{u + 2}) ⊗ S ⟶ rTopUniversalFibration.{u} :=
    ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (ULift.up K)) (𝟙 S)) ≫ shapeCartesianLift.{u}
  have hLF_t₀ : leftFibrations (simplicialUndercategoryProjection
      (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ rTopUniversalFibration.{u})) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have h4a := leftFibrationCovariantZigzag_pullback_of_areHomotopic hLF_t₀
    (areHomotopic_rTopOverSpaces_cocartesianSection_shapeLift K)
  have h4b := leftFibrationCovariantZigzag_pullback (leftCylinderEndpoint 1 S ≫ R_K)
    (fixedSource_zigzag_pointUnder_public t₀).symm
  have hInit_S : IsInitial (rTop.{u} : SSet.{u + 2}).op
      (rTopUniversalProjection.{u}.app (op ⦋0⦌) t₀) := by
    have hπt : rTopUniversalProjection.{u}.app (op ⦋0⦌) t₀ = opObjEquiv.symm spacesRTopVertex.{u} := by
      have h := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := rTopUniversalProjection.{u}) (g := spacesRTopOpPoint.{u}))
          (op ⦋0⦌)) rTopSpacesFinalVertex.{u}
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h.trans (by simp [spacesRTopOpPoint, spacesRTopOpVertex])
    rw [hπt, isInitial_iff_isFinal_op]
    -- `opObjEquiv.symm (opObjEquiv.symm spacesRTopVertex)` is final in `rTop.op.op ≅ rTop`!
    exact isFinal_spaces_rTop.{u}.map_iso (SSet.opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2})).symm
  have h4c := (leftFibrationCovariantZigzag_fixedSource_of_cartesianCylinder
    isCartesianFibration_rTopUniversalProjection.{u} t₀ hInit_S R_K fun s ↦ by
      dsimp only [R_K]
      have hEq : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const s) ≫
          ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌)) (𝟙 S)) =
          lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (((ULift.up K : spacesLifted.{u} _⦋0⦌), s) : shapeParam.{u} _⦋0⦌)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst, lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, lift_snd_assoc, lift_snd]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst]
            apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro z; rfl
          · rw [Category.assoc, lift_snd, Category.comp_id]
            apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro z; rfl
      rw [← Category.assoc, hEq]
      exact isCartesianEdge_shapeCartesianLift (((ULift.up K : spacesLifted.{u} _⦋0⦌), s) : shapeParam.{u} _⦋0⦌)).symm
  have h4d := leftFibrationCovariantZigzag_pullback (leftCylinderEndpoint 0 S ≫ R_K)
    (fixedSource_zigzag_pointUnder_public t₀)
  -- Link 5: Identify `leftCylinderEndpoint 0 S ≫ R_K = shapeFibK ≫ ι_S`, pass to `rTopSpacesFiber_{rTopSpacesFinalVertex /}`,
  -- transport along `rTopSpacesFiberInverse` to `spacesLifted_{ULift.up point /}`!
  let shapeFibK : S ⟶ rTopSpacesFiber.{u} :=
    lift (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌)) (𝟙 S) ≫ shapeOverSpacesFiberMap.{u}
  have hR0_eq : leftCylinderEndpoint 0 S ≫ R_K =
      shapeFibK ≫ pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u} := by
    dsimp only [R_K, shapeFibK]
    have hComm := leftCylinderEndpoint_whiskerLeft 0
      (lift (SSet.const (ULift.up K : spacesLifted.{u} _⦋0⦌) : S ⟶ spacesLifted.{u}) (𝟙 S))
    rw [← Category.assoc, hComm, Category.assoc, ← shapeOverSpacesFiberMap_fst, Category.assoc]
  have h5a : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ rTopUniversalFibration.{u}))
        (leftCylinderEndpoint 0 S ≫ R_K)))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const rTopSpacesFinalVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ rTopSpacesFiber.{u}))
        shapeFibK)) := by
    have hInit_b : IsInitial (rTop.{u} : SSet.{u + 2}).op (opObjEquiv.symm spacesRTopVertex.{u}) := by
      rw [isInitial_iff_isFinal_op]
      exact isFinal_spaces_rTop.{u}.map_iso (SSet.opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2})).symm
    have hFib := leftFibrationCovariantZigzag_pullback shapeFibK
      (leftFibrationCovariantZigzag_fiber_undercategory_of_isInitial
        isCartesianFibration_rTopUniversalProjection.{u} (opObjEquiv.symm spacesRTopVertex.{u})
        hInit_b rTopSpacesFinalVertex.{u}).symm
    have hCompIso := LeftFibrationCovariantZigzag.of_iso
      ((Over.pullbackComp shapeFibK (pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u})).app
        (Over.mk (simplicialUndercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ _)))).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hLF_t₀)
    have hEqIso := LeftFibrationCovariantZigzag.of_iso
      (overPullbackEqIso hR0_eq
        (Over.mk (simplicialUndercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 2}) ⟶ _))))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hLF_t₀)
    exact Relation.EqvGen.trans _ _ _ hEqIso
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hCompIso) hFib)
  have h5b : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const rTopSpacesFinalVertex.{u} : (Δ[0] : SSet.{u + 2}) ⟶ rTopSpacesFiber.{u}))
        shapeFibK))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u}))
        (shapeFibK ≫ rTopSpacesFiberInverse.{u}))) := by
    have hInv := pointUnderComparison_pullback_zigzag rTopSpacesFiberInverse.{u}
      rTopSpacesFinalVertex.{u} shapeFibK fun _ ↦
        geometric_rightMap_of_categorical rTopSpacesFiberInverse.{u}
          categoricalEquivalences_rTopSpacesFiberInverse.{u} _ _
    have hFinImg : IsFinal spacesLifted.{u}
        (rTopSpacesFiberInverse.{u}.app (op ⦋0⦌) rTopSpacesFinalVertex.{u}) :=
      (SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
            categoricalEquivalences_rTopSpacesFiberInverse.{u}) _).2
          ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_rTopSpacesFinalVertex.{u}))
    have hFinPt : IsFinal spacesLifted.{u} (ULift.up point) :=
      (isFinal_ulift_iff (x := point)).2 isFinal_onePointSpace.{u}
    obtain ⟨ePt⟩ := nonempty_iso_of_isFinal hFinImg hFinPt
    exact Relation.EqvGen.trans _ _ _ hInv
      (leftFibrationCovariantZigzag_pullback (shapeFibK ≫ rTopSpacesFiberInverse.{u})
        (leftFibrationCovariantZigzag_pointUnder_of_iso ePt))
  -- Link 6: Identify `shapeFibK ≫ rTopSpacesFiberInverse = shapeOverSpacesOp ≫ U.map (proSpaceFunctors.ι ≫ eval_K)`
  -- and apply `leftFibrationCovariantZigzag_proSpaceFunctors_yoneda K`!
  have hBiEq : shapeFibK ≫ rTopSpacesFiberInverse.{u} =
      shapeOverSpacesOp.{u} ≫ U.map (proSpaceFunctors.{u}.ι ≫ evalAtVertex K spaces.{u}) := by
    change (lift (SSet.const (ULift.up K)) (𝟙 S) ≫ shapeOverSpacesFiberMap.{u}) ≫
      rTopSpacesFiberInverse.{u} = _
    rw [Category.assoc]
    change lift (SSet.const (ULift.up K)) (𝟙 S) ≫ shapeOverSpacesBifunctor.{u} = _
    rw [U.map_comp, ← Category.assoc, shapeOverSpacesOp_comp_ι]
    dsimp only [shapeOverSpacesOpToFun]
    rw [Category.assoc]
    rw [uliftIhomIso_hom_evalAtVertex K]
    exact (curry_comp_evalAtVertex shapeOverSpacesBifunctor.{u}
      (ULift.up K : spacesLifted.{u} _⦋0⦌)).symm
  let : (U.obj (proSpaceFunctors.{u} : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let yF : (U.obj (proSpaceFunctors.{u} : SSet.{u + 1})) _⦋0⦌ :=
    ULift.up (proSpaceFunctorVertex (corepresentableSpaceFun K) (isProSpace_corepresentableSpaceFun K))
  have h6a := leftFibrationCovariantZigzag_pullback shapeOverSpacesOp.{u}
    (leftFibrationCovariantZigzag_proSpaceFunctors_yoneda K)
  have hLF_ptS : leftFibrations (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u}))
      (shapeOverSpacesOp.{u} ≫ U.map (proSpaceFunctors.{u}.ι ≫ evalAtVertex K spaces.{u}))) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  have h6b := LeftFibrationCovariantZigzag.of_iso
    ((Over.pullbackComp shapeOverSpacesOp.{u} (U.map (proSpaceFunctors.{u}.ι ≫ evalAtVertex K spaces.{u}))).app
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u})))).symm hLF_ptS
  -- Strict isomorphism identifying `(Over.pullback shapeOverSpacesOp).obj ((U.obj proSpaceFunctors)_{yF /})`
  -- with `(Over.pullback shapeOverSpaces.op).obj ((proSpacesLifted.op)_{yK^op /})`!
  let isoPro : U.obj (proSpaceFunctors.{u} : SSet.{u + 1}) ≅ proSpacesLifted.{u}.op :=
    (U.mapIso (SSet.opFunctorCompOpFunctorIso.app (proSpaceFunctors.{u} : SSet.{u + 1})).symm) ≪≫
      (ToposShape.uliftOpIso proSpaces.{u}).symm
  have hShapeNat : shapeOverSpacesOp.{u} ≫ isoPro.hom = SSet.opFunctor.map shapeOverSpaces.{u} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
  have hVertexPro : isoPro.hom.app (op ⦋0⦌) yF = opObjEquiv.symm yK := by
    apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]
    change ULift.up (proVertex (corepresentableSpaceFun K) (isProSpace_corepresentableSpaceFun K)) = yK
    dsimp only [yK, spacesToProSpacesLifted]
    exact congrArg ULift.up (spacesToProSpaces_vertex K).symm
  have h6c : LeftFibrationCovariantZigzag
      ((Over.pullback shapeOverSpacesOp.{u}).obj
        (Over.mk (simplicialUndercategoryProjection (SSet.const yF : (Δ[0] : SSet.{u + 2}) ⟶ _))))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map shapeOverSpaces.{u}))) := by
    have hP := pointUnderComparison_pullback_zigzag isoPro.hom yF shapeOverSpacesOp.{u} fun _ ↦
      geometric_rightMap_of_categorical isoPro.hom (SSet.categoricalEquivalences.of_isIso _) _ _
    have hLF_yK : leftFibrations (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map shapeOverSpaces.{u})) :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    have hV_iso : (Over.pullback (shapeOverSpacesOp.{u} ≫ isoPro.hom)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (isoPro.hom.app (op ⦋0⦌) yF) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))) ≅
        (Over.pullback (SSet.opFunctor.map shapeOverSpaces.{u})).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))) :=
      (Over.pullback (shapeOverSpacesOp.{u} ≫ isoPro.hom)).mapIso
        (eqToIso (congrArg (fun v ↦ Over.mk (simplicialUndercategoryProjection
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))) hVertexPro)) ≪≫
      overPullbackEqIso hShapeNat _
    exact Relation.EqvGen.trans _ _ _ hP (LeftFibrationCovariantZigzag.of_iso hV_iso hLF_yK)
  -- Chain ALL links!
  have h13 := Relation.EqvGen.trans _ _ _ hLHS (Relation.EqvGen.trans _ _ _ h12_LF hLink3)
  have h4 := Relation.EqvGen.trans _ _ _ h4a
    (Relation.EqvGen.trans _ _ _ h4b (Relation.EqvGen.trans _ _ _ h4c h4d))
  have h5 := Relation.EqvGen.trans _ _ _ h5a h5b
  have h6 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u}))
        (shapeFibK ≫ rTopSpacesFiberInverse.{u})))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map shapeOverSpaces.{u}))) := by
    have hBiIso := LeftFibrationCovariantZigzag.of_iso
      (overPullbackEqIso hBiEq (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up point) : (Δ[0] : SSet.{u + 2}) ⟶ spacesLifted.{u})))) hLF_ptS
    exact Relation.EqvGen.trans _ _ _ hBiIso
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h6b)
        (Relation.EqvGen.trans _ _ _ h6a h6c))
  exact Relation.EqvGen.trans _ _ _ h13
    (Relation.EqvGen.trans _ _ _ h4 (Relation.EqvGen.trans _ _ _ h5 h6))

/-! ### Section 5: Milestone 1 Main Theorems over `rTop.{u}` -/

/-- **Milestone 1 (Covariant zigzag over `(rTop.{u}).op`).**
For every space `K : spaces.{u} _⦋0⦌`, the opposite of the point overcategory
`(rTop.{u})_{/ spaceSliceVertex K}` is joined by a `LeftFibrationCovariantZigzag` over
`(rTop.{u}).op` to the pullback of `(proSpacesLifted.{u}.op)_{y_Kᵒᵖ /}` along
`(coherentShapeFunctor.{u})ᵒᵖ`. -/
theorem leftFibrationCovariantZigzag_op_rTopOver_spaceSlice_rightComma_coherentShape
    (K : spaces.{u} _⦋0⦌) :
    let yK : proSpacesLifted.{u} _⦋0⦌ := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)))
      (Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}))) := by
  intro yK
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.op.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have hPb := leftFibrationCovariantZigzag_pullback (SSet.opFunctor.map rTopOverSpacesSection.{u})
    (leftFibrationCovariantZigzag_rTopOverSpaces_spaceSlice_shape K)
  have hSecId : SSet.opFunctor.map rTopOverSpacesSection.{u} ≫
      SSet.opFunctor.map rTopOverSpacesProjection.{u} = 𝟙 (rTop.{u} : SSet.{u + 2}).op := by
    rw [← SSet.opFunctor.map_comp, rTopOverSpacesSection_projection, SSet.opFunctor.map_id]
  have hSecShape : AreHomotopic
      (SSet.opFunctor.map rTopOverSpacesSection.{u} ≫ SSet.opFunctor.map shapeOverSpaces.{u})
      (SSet.opFunctor.map coherentShapeFunctor.{u}) := by
    rw [← SSet.opFunctor.map_comp]
    exact (areHomotopic_coherentShapeFunctor_of_section rTopOverSpacesSection_projection).op
  have hLF_L : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hLF_R0 : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hLF_R : leftFibrations (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
      (SSet.opFunctor.map rTopOverSpacesSection.{u} ≫ SSet.opFunctor.map shapeOverSpaces.{u})) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hLF_R0
  have hIsoL : Over.mk (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)) ≅
      (Over.pullback (SSet.opFunctor.map rTopOverSpacesSection.{u})).obj
        ((Over.pullback (SSet.opFunctor.map rTopOverSpacesProjection.{u})).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)))) := by
    refine ((Over.pullbackId).app _).symm ≪≫
      overPullbackEqIso hSecId.symm _ ≪≫
      ((Over.pullbackComp (SSet.opFunctor.map rTopOverSpacesSection.{u})
        (SSet.opFunctor.map rTopOverSpacesProjection.{u})).app _)
  have hIsoR : (Over.pullback (SSet.opFunctor.map rTopOverSpacesSection.{u})).obj
        ((Over.pullback (SSet.opFunctor.map shapeOverSpaces.{u})).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op)))) ≅
      (Over.pullback (SSet.opFunctor.map rTopOverSpacesSection.{u} ≫ SSet.opFunctor.map shapeOverSpaces.{u})).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))) :=
    ((Over.pullbackComp (SSet.opFunctor.map rTopOverSpacesSection.{u})
      (SSet.opFunctor.map shapeOverSpaces.{u})).app _).symm
  have hHomR : LeftFibrationCovariantZigzag
      ((Over.pullback (SSet.opFunctor.map rTopOverSpacesSection.{u} ≫ SSet.opFunctor.map shapeOverSpaces.{u})).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))))
      ((Over.pullback (SSet.opFunctor.map coherentShapeFunctor.{u})).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op)))) :=
    leftFibrationCovariantZigzag_pullback_of_areHomotopic hLF_R0 hSecShape
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso hIsoL
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hLF_L)))
    (Relation.EqvGen.trans _ _ _ hPb
      (Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso hIsoR hLF_R) hHomR))

/-- **Milestone 1 (Single forward covariant equivalence over `(rTop.{u}).op`).** -/
theorem exists_covariantHEquivalence_op_rTopOver_spaceSlice_rightComma_coherentShape
    (K : spaces.{u} _⦋0⦌) :
    let yK : proSpacesLifted.{u} _⦋0⦌ := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    ∃ f : Over.mk (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)) ⟶
      Over.mk (pullback.snd
        (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u})),
      covariantHEquivalences (rTop.{u} : SSet.{u + 2}).op f := by
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact exists_covariantHEquivalence_of_zigzag
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    (leftFibrationCovariantZigzag_op_rTopOver_spaceSlice_rightComma_coherentShape K)

/-- **Milestone 1 (Natural mapping-space equivalence at every ∞-topos).**
For every space `K : spaces.{u} _⦋0⦌` and every ∞-topos vertex `x : rTop.{u} _⦋0⦌`, the space of
geometric morphisms `x ⟶ 𝒮_{/K}` is homotopy equivalent to the mapping space
`Map_{Pro(𝒮)}(Sh(x), y_K)` (witnessed naturally by a covariant equivalence over `(rTop.{u}).op`). -/
theorem exists_mappingSpace_equivalence_rTop_spaceSlice_proSpaces
    (K : spaces.{u} _⦋0⦌) (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    let yK : proSpacesLifted.{u} _⦋0⦌ := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    ∃ φ : rightMappingSpace x (spaceSliceVertex K) ⟶
        rightMappingSpace (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK,
      HasSimplicialHomotopyInverse φ := by
  intro yK
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.op.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  obtain ⟨f, hf⟩ := exists_covariantHEquivalence_op_rTopOver_spaceSlice_rightComma_coherentShape K
  let hp : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let hq : leftFibrations (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
      (SSet.opFunctor.map coherentShapeFunctor.{u})) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  have hFibGeom := (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf
    (SSet.const (opObjEquiv.symm x))
  have : (pullback (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
        (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex :=
    kanComplex_pullback_of_leftFibrations
      (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
      hp (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
  have : (pullback (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}))
        (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex :=
    kanComplex_pullback_of_leftFibrations
      (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}))
      hq (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
  have : ((Over.pullback (SSet.const (opObjEquiv.symm x) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).obj
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)))).left.KanComplex := by
    change (pullback (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
      (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex
    infer_instance
  have : ((Over.pullback (SSet.const (opObjEquiv.symm x) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).obj
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u})))).left.KanComplex := by
    change (pullback (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
      (SSet.opFunctor.map coherentShapeFunctor.{u}))
      (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex
    infer_instance
  have hFibInv : HasSimplicialHomotopyInverse
      (((Over.pullback (SSet.const (opObjEquiv.symm x))).map f).left) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hFibGeom)
  -- Identify the domain fiber with `(rightMappingSpace x (spaceSliceVertex K)).op`
  -- and the codomain fiber with `(rightMappingSpace (coherentShapeFunctor x) yK).op`!
  let opFiberIso {C : SSet.{u + 2}} (a b : C _⦋0⦌) :
      (rightMappingSpace a b).op ≅
        simplicialUndercategoryFiber (SSet.const (opObjEquiv.symm b) : (Δ[0] : SSet.{u + 2}) ⟶ C.op)
          (SSet.const (opObjEquiv.symm a)) := by
    let e1 : (rightMappingSpace a b).op ≅
        pullback (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm b) : (Δ[0] : SSet.{u + 2}) ⟶ C.op))
          (SSet.opFunctor.map (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ C)) :=
      (Over.forget _).mapIso (pullbackOpOverIso b (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ C))
    let pUnd := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm b) : (Δ[0] : SSet.{u + 2}) ⟶ C.op)
    have hEq : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ C) =
        SSet.const (opObjEquiv.symm a) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    have hEq2 : (stdSimplex.opIso ⦋0⦌).hom ≫ SSet.const (opObjEquiv.symm a) =
        SSet.opFunctor.map (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ C) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
    let e2 : pullback pUnd (SSet.opFunctor.map (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ C)) ≅
        pullback pUnd (SSet.const (opObjEquiv.symm a)) :=
      { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (stdSimplex.opIso ⦋0⦌).hom)
          (by rw [Category.assoc, hEq2]; exact pullback.condition)
        inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (stdSimplex.opIso ⦋0⦌).inv)
          (by rw [Category.assoc, hEq]; exact pullback.condition)
        hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
        inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
    exact e1 ≪≫ e2
  let isoDom : (rightMappingSpace x (spaceSliceVertex K)).op ≅
      pullback (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
        (SSet.const (opObjEquiv.symm x)) :=
    opFiberIso x (spaceSliceVertex K)
  let isoCod : pullback (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}))
        (SSet.const (opObjEquiv.symm x)) ≅
      (rightMappingSpace (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK).op :=
    pullbackLeftPullbackSndIso _ _ _ ≪≫
      eqToIso (congrArg (fun t ↦ pullback (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op)) t)
        (show SSet.const (opObjEquiv.symm x) ≫ SSet.opFunctor.map coherentShapeFunctor.{u} =
            SSet.const (opObjEquiv.symm (coherentShapeFunctor.{u}.app (op ⦋0⦌) x)) by
          rw [SSet.const_comp]; rfl)) ≪≫
      (opFiberIso (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK).symm
  let φOp : (rightMappingSpace x (spaceSliceVertex K)).op ⟶
      (rightMappingSpace (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK).op :=
    isoDom.hom ≫ ((Over.pullback (SSet.const (opObjEquiv.symm x))).map f).left ≫ isoCod.hom
  let φ : rightMappingSpace x (spaceSliceVertex K) ⟶
      rightMappingSpace (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage φOp
  have : (rightMappingSpace x (spaceSliceVertex K)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (rightMappingSpace (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  have : (rightMappingSpace x (spaceSliceVertex K)).op.KanComplex := kanComplex_op
  have : (rightMappingSpace (coherentShapeFunctor.{u}.app (op ⦋0⦌) x) yK).op.KanComplex := kanComplex_op
  have : (pullback (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
        (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex :=
    kanComplex_pullback_of_leftFibrations
      (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
      hp (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
  have : (pullback (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}))
        (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex :=
    kanComplex_pullback_of_leftFibrations
      (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}))
      hq (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
  have : ((Over.pullback (SSet.const (opObjEquiv.symm x) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).obj
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)))).left.KanComplex := by
    change (pullback (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op))
      (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex
    infer_instance
  have : ((Over.pullback (SSet.const (opObjEquiv.symm x) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).obj
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u})))).left.KanComplex := by
    change (pullback (pullback.snd (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
      (SSet.opFunctor.map coherentShapeFunctor.{u}))
      (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).KanComplex
    infer_instance
  have hφOp_inv : HasSimplicialHomotopyInverse φOp :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hFibInv)
          (SSet.categoricalEquivalences.of_isIso _)))
  refine ⟨φ, (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan φ).1
    ((SSet.categoricalEquivalences_op_iff φ).1 ?_)⟩
  change SSet.categoricalEquivalences (SSet.opEquivalence.functor.map φ)
  rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage φOp]
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan φOp).2 hφOp_inv

/-- **Milestone 1 (Final object in the comma category over `spaceSliceVertex K`).**
The comma quasicategory `pullback (simplicialOvercategoryProjection (SSet.const yK)) coherentShapeFunctor`
admits a final vertex whose projection to `rTop.{u}` is strictly `spaceSliceVertex K`. -/
theorem exists_final_rightComma_coherentShape_over_spaceSliceVertex (K : spaces.{u} _⦋0⦌) :
    let yK : proSpacesLifted.{u} _⦋0⦌ := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    let pK := pullback.snd
      (simplicialOvercategoryProjection (SSet.const yK : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}))
      coherentShapeFunctor.{u}
    ∃ w : (pullback
        (simplicialOvercategoryProjection (SSet.const yK : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}))
        coherentShapeFunctor.{u}) _⦋0⦌,
      pK.app (op ⦋0⦌) w = spaceSliceVertex K ∧ IsFinal _ w := by
  intro yK pK
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.op.Quasicategory := quasicategory_op
  let eUnd := (simplicialUndercategoryIsoShared
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).symm
  let iK : (simplicialUndercategory
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)) _⦋0⦌ :=
    eUnd.hom.app (op ⦋0⦌) (pointUndercategoryIdentity (opObjEquiv.symm (spaceSliceVertex K)))
  have hiK_init : IsInitial _ iK := by
    change IsFinal _ (SSet.opObjEquiv.symm iK)
    exact (isInitial_pointUndercategoryIdentity _).map_iso (SSet.opFunctor.mapIso eUnd)
  have hiK_proj : (simplicialUndercategoryProjection
      (SSet.const (opObjEquiv.symm (spaceSliceVertex K)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)).app
      (op ⦋0⦌) iK = opObjEquiv.symm (spaceSliceVertex K) := by
    have h1 := ConcreteCategory.congr_hom
      (congr_app (simplicialUndercategoryIsoShared_projection _) (op ⦋0⦌)) iK
    have h2 : (simplicialUndercategoryIsoShared _).hom.app (op ⦋0⦌) iK =
        pointUndercategoryIdentity (opObjEquiv.symm (spaceSliceVertex K)) :=
      ConcreteCategory.congr_hom (congr_app (simplicialUndercategoryIsoShared _).inv_hom_id (op ⦋0⦌)) _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h2] at h1
    rw [← h1]
    exact joinExtensionsProjection_app_identity _
  obtain ⟨wOp, hwOp_proj, hwOp_init⟩ :=
    (LeftFibrationCovariantZigzag.exists_isInitial_iff
      (leftFibrationCovariantZigzag_op_rTopOver_spaceSlice_rightComma_coherentShape K)
      (opObjEquiv.symm (spaceSliceVertex K))).1 ⟨iK, hiK_proj, hiK_init⟩
  -- Transport `wOp` across the strict isomorphism
  -- `(pullback (simplicialOvercategoryProjection (const yK)) coherentShapeFunctor).op ≅
  --   pullback (simplicialUndercategoryProjection (const yK^op)) coherentShapeFunctor.op`!
  let eComma := pullbackOpOverIso yK coherentShapeFunctor.{u}
  let isoComma : (pullback (simplicialOvercategoryProjection
        (SSet.const yK : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}))
        coherentShapeFunctor.{u}).op ≅
      pullback (simplicialUndercategoryProjection
        (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
        (SSet.opFunctor.map coherentShapeFunctor.{u}) :=
    (Over.forget _).mapIso eComma
  let w := opObjEquiv (isoComma.inv.app (op ⦋0⦌) wOp)
  refine ⟨w, ?_, ?_⟩
  · apply SSet.opObjEquiv.symm.injective
    have hSnd : isoComma.inv ≫ SSet.opFunctor.map pK =
        pullback.snd (simplicialUndercategoryProjection
          (SSet.const (opObjEquiv.symm yK) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}.op))
          (SSet.opFunctor.map coherentShapeFunctor.{u}) :=
      Over.w eComma.inv
    have hApp := ConcreteCategory.congr_hom (congr_app hSnd (op ⦋0⦌)) wOp
    exact hApp.trans hwOp_proj
  · have hFinOp : IsFinal (pullback (simplicialOvercategoryProjection
        (SSet.const yK : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}))
        coherentShapeFunctor.{u}).op.op (opObjEquiv.symm (isoComma.inv.app (op ⦋0⦌) wOp)) :=
      hwOp_init.map_iso (SSet.opFunctor.mapIso isoComma.symm)
    exact hFinOp.map_iso (SSet.opFunctorCompOpFunctorIso.app _)

/-- **Milestone 1 (Representability of the comma right fibration at representable pro-spaces).**
For every space `K : spaces.{u} _⦋0⦌`, the right fibration
`pullback.snd (simplicialOvercategoryProjection (SSet.const (spacesToProSpacesLifted K))) coherentShapeFunctor`
over `rTop.{u}` is representable (represented by `spaceSliceVertex K`). -/
theorem isRepresentableRightFibration_rightComma_coherentShape_representable
    (K : spaces.{u} _⦋0⦌) :
    let yK : proSpacesLifted.{u} _⦋0⦌ := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    IsRepresentableRightFibration (pullback.snd
      (simplicialOvercategoryProjection (SSet.const yK : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u}))
      coherentShapeFunctor.{u}) := by
  intro yK
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨w, _, hw⟩ := exists_final_rightComma_coherentShape_over_spaceSliceVertex K
  exact ⟨(isRightFibration_iff_rightFibrations _).2
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))),
    w, hw⟩

/-- The fixed-space right commas have final vertices at the actual slice topoi. -/
theorem fixedSliceRepresentability : FixedSliceRepresentability.{u} :=
  exists_final_rightComma_coherentShape_over_spaceSliceVertex

end

end HigherToposTheory.ToposShape
