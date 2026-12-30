module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter4.PointwiseKanExtensionUniqueness
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.PointOvercategoryYoneda

/-!
# Left Kan extensions along the Yoneda embedding into `Ind_κ(C)`

[HTT Lemma 5.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=423)
(April 9, 2017, printed pp. 405–406).

Let `C` be a small ∞-category, `κ` a regular cardinal, `j : C ⟶ Ind_κ(C)` the
Yoneda embedding, and `C⁰ ⊆ Ind_κ(C)` its essential image. For any ∞-category `D`
admitting small `κ`-filtered colimits:
1. Every functor `f₀ : C⁰ ⟶ D` admits a left Kan extension `f : Ind_κ(C) ⟶ D`.
2. An arbitrary functor `f : Ind_κ(C) ⟶ D` is a left Kan extension of `f | C⁰`
   if and only if `f` is `κ`-continuous.

The identification of the Yoneda slice `printedYonedaDensityIndex C F` with the
opposite of the classified left fibration of `F` (via
`printedOppositeYonedaRepresentedFamily_zigzag_of_original`) shows that
`printedYonedaDensityIndex C F` is `κ`-filtered exactly when `F ∈ Ind_κ(C)`.
In particular, every representable lies in `Ind_κ(C)` (HTT Remark 5.3.5.2),
`Ind_κ(C)` admits small `κ`-filtered colimits preserved by its inclusion into
`P(C)` (from HTT Proposition 5.3.5.3), existence follows from Lemma 4.3.2.13,
the "if" direction applies `κ`-continuity to the canonical Yoneda density cone,
and the "only if" direction embeds `D` via Lemma 5.3.5.7 and compares with the
left Kan extension to `P(C)` provided by Lemma 5.1.5.5.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension

section DensityIndexComparison

set_option backward.isDefEq.respectTransparency false

private theorem simplicialUndercategoryOpIso_projection {K X : SSet.{u}} (p : K ⟶ X) :
    (simplicialUndercategoryOpIso p).hom ≫ simplicialOvercategoryProjection (SSet.opFunctor.map p) =
      SSet.opFunctor.map (simplicialUndercategoryProjection p) := by
  unfold simplicialUndercategoryOpIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← simplicialOvercategoryIsoShared_projection (SSet.opFunctor.map p), Iso.inv_hom_id_assoc,
    joinExtensionsOpIso_projection, ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]

private def simplicialOvercategoryChangeIso {K L X Y : SSet.{u}}
    {p : K ⟶ X} {q : L ⟶ Y} (eK : L ≅ K) (eX : X ≅ Y)
    (h : eK.hom ≫ p ≫ eX.hom = q) :
    simplicialOvercategory p ≅ simplicialOvercategory q where
  hom := simplicialOvercategoryChange p eK.hom eX.hom h
  inv := simplicialOvercategoryChange q eK.inv eX.inv (by
    rw [← h, ← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange p eK.hom eX.hom h),
      simplicialOvercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  inv_hom_id := by
    apply (simplicialOvercategoryHomEquiv q _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange q eK.inv eX.inv _),
      simplicialOvercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

private def pointOverOpIso {X : SSet.{u}} (F : X _⦋0⦌) :
    (simplicialOvercategory (SSet.const F : (Δ[0] : SSet.{u}) ⟶ X)).op ≅
      simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm F) : (Δ[0] : SSet.{u}) ⟶ X.op) := by
  let p : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (SSet.opObjEquiv.symm F)
  let eOp : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso.{u} ⦋0⦌).symm
  let eX : X.op.op ≅ X := opFunctorCompOpFunctorIso.app X
  have hp : eOp.hom ≫ SSet.opFunctor.map p ≫ eX.hom = SSet.const F := by
    apply SSet.yonedaEquiv.injective
    rfl
  let e1 : (simplicialUndercategory p).op ≅ simplicialOvercategory (SSet.opFunctor.map p) :=
    simplicialUndercategoryOpIso p
  let e2 : simplicialOvercategory (SSet.opFunctor.map p) ≅
      simplicialOvercategory (SSet.const F : (Δ[0] : SSet.{u}) ⟶ X) :=
    simplicialOvercategoryChangeIso eOp eX hp
  exact (opFunctor.mapIso (e1 ≪≫ e2)).symm ≪≫ opFunctorCompOpFunctorIso.app _

private theorem pointOverOpIso_inv_projection {X : SSet.{u}} (F : X _⦋0⦌) :
    (pointOverOpIso F).inv ≫ SSet.opFunctor.map (simplicialOvercategoryProjection (SSet.const F : Δ[0] ⟶ X)) =
      simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm F) : Δ[0] ⟶ X.op) := by
  let p : (Δ[0] : SSet.{u}) ⟶ X.op := SSet.const (SSet.opObjEquiv.symm F)
  let eOp : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (stdSimplex.opIso.{u} ⦋0⦌).symm
  let eX : X.op.op ≅ X := opFunctorCompOpFunctorIso.app X
  have hp : eOp.hom ≫ SSet.opFunctor.map p ≫ eX.hom = SSet.const F := by
    apply SSet.yonedaEquiv.injective
    rfl
  have he2 :
      (simplicialOvercategoryChangeIso eOp eX hp).hom ≫
        simplicialOvercategoryProjection (SSet.const F : Δ[0] ⟶ X) =
      simplicialOvercategoryProjection (SSet.opFunctor.map p) ≫ eX.hom :=
    simplicialOvercategoryChange_projection ..
  unfold pointOverOpIso
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.trans_hom, Category.assoc]
  rw [← Functor.map_comp, Category.assoc, he2, ← Category.assoc, Functor.map_comp,
    simplicialUndercategoryOpIso_projection, ← Category.assoc]
  have hnat := opFunctorCompOpFunctorIso.inv.naturality (simplicialUndercategoryProjection p)
  change (opFunctorCompOpFunctorIso.app (simplicialUndercategory p)).inv ≫
      SSet.opFunctor.map (SSet.opFunctor.map (simplicialUndercategoryProjection p)) =
    simplicialUndercategoryProjection p ≫ (opFunctorCompOpFunctorIso.app X.op).inv at hnat
  rw [hnat, Category.assoc]
  have htri : (opFunctorCompOpFunctorIso.app X.op).inv ≫ SSet.opFunctor.map eX.hom = 𝟙 X.op := by
    ext d s; rfl
  rw [htri, Category.comp_id]

private def uliftOpIso (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj A.op ≅ ((SSet.uliftFunctor.{u + 1, u}).obj A).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

private theorem printedOppositeYonedaEmbedding_eq (A : SSet.{u}) :
    printedOppositeYonedaEmbedding A =
      (uliftOpIso A).hom ≫ SSet.opFunctor.map (printedYonedaEmbedding A) := by
  unfold printedOppositeYonedaEmbedding
  rfl

private theorem eqToIso_undercategory_projection {X : SSet.{u}} {a b : X _⦋0⦌} (h : a = b) :
    (eqToIso (congrArg (fun v : X _⦋0⦌ ↦
      simplicialUndercategory (SSet.const v : Δ[0] ⟶ X)) h)).inv ≫
      simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ X) =
    simplicialUndercategoryProjection (SSet.const b : Δ[0] ⟶ X) := by
  cases h
  exact Category.id_comp _

private def densityIndexOpIso (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    (printedYonedaDensityIndex C F).op ≅
      (printedOppositeYonedaRepresentedFamily C (printedPresheafMap C F)).left := by
  let j := printedYonedaEmbedding C
  let π := simplicialOvercategoryProjection (SSet.const F : Δ[0] ⟶ printedPresheaves C)
  let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hF : SSet.opObjEquiv.symm F =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ (printedPresheafMap C F)) :=
    congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _).symm
  let q := simplicialUndercategoryProjection
    (SSet.const (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ (printedPresheafMap C F))) :
      Δ[0] ⟶ (printedPresheaves C).op)
  let e1 : (simplicialOvercategory (SSet.const F : Δ[0] ⟶ printedPresheaves C)).op ≅
      simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm F) : Δ[0] ⟶ (printedPresheaves C).op) :=
    pointOverOpIso F
  let e2 : simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm F) : Δ[0] ⟶ (printedPresheaves C).op) ≅
      simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm
        (functionSpaceVertexEquiv _ _ (printedPresheafMap C F))) : Δ[0] ⟶ (printedPresheaves C).op) :=
    eqToIso (congrArg (fun v : (printedPresheaves C).op _⦋0⦌ ↦
      simplicialUndercategory (SSet.const v : Δ[0] ⟶ (printedPresheaves C).op)) hF)
  have he : (e1 ≪≫ e2).inv ≫ SSet.opFunctor.map π = q := by
    rw [Iso.trans_inv, Category.assoc, pointOverOpIso_inv_projection]
    exact eqToIso_undercategory_projection hF
  have sq : IsPullback (SSet.opFunctor.map (pullback.fst π j) ≫ (e1 ≪≫ e2).hom)
      (SSet.opFunctor.map (pullback.snd π j) ≫ (uliftOpIso C).inv)
      q (printedOppositeYonedaEmbedding C) := by
    have h0 := (IsPullback.of_hasPullback π j).map SSet.opFunctor
    refine h0.of_iso (Iso.refl _) (e1 ≪≫ e2) (uliftOpIso C).symm (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]
      exact he
    · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, printedOppositeYonedaEmbedding_eq,
        Iso.inv_hom_id_assoc]
      rfl
  exact sq.isoPullback

/-- The canonical Yoneda density slice over a presheaf `F` is `κ`-filtered if
and only if `F` belongs to `Ind_κ(C)`. -/
theorem isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (F : (printedPresheaves C) _⦋0⦌) :
    IsKappaFiltered (printedYonedaDensityIndex C F) κ ↔ IsIndObject C κ F := by
  let : C.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff C.op).2 inferInstance
  have hz := (printedOppositeYonedaRepresentedFamily_zigzag_of_original C
    (printedPresheafMap C F)).isKappaFiltered_op_iff κ
  let e : (printedOppositeYonedaRepresentedFamily C (printedPresheafMap C F)).left.op ≅
      printedYonedaDensityIndex C F :=
    (SSet.opFunctor.mapIso (densityIndexOpIso C F)).symm ≪≫
      opFunctorCompOpFunctorIso.app (printedYonedaDensityIndex C F)
  exact (isKappaFiltered_iff_of_iso e κ).symm.trans hz

end DensityIndexComparison

section Remark5352

private theorem isKappaFiltered_pointOvercategory {X : SSet.{u}} [X.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : X _⦋0⦌) :
    IsKappaFiltered (simplicialOvercategory (SSet.const x : Δ[0] ⟶ X)) κ := by
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let e := simplicialOvercategoryIsoShared p
  let : (leftJoinExtensions p).Quasicategory := quasicategory_leftJoinExtensions p
  apply (isKappaFiltered_iff_of_iso e κ).2
  exact isKappaFiltered_of_isFinal hκ (pointOvercategoryIdentity x)
    (isFinal_pointOvercategoryIdentity x)

private theorem castPullbackZigzag {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (P : Over Y) :
    LeftFibrationCovariantZigzag ((Over.pullback f).obj P) ((Over.pullback g).obj P) := by
  subst h
  exact Relation.EqvGen.refl _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **HTT Remark 5.3.5.2.** Every representable presheaf belongs to `Ind_κ(C)`
for every regular cardinal `κ`. -/
theorem isIndObject_printedYonedaVertex_indKanExtension {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    IsIndObject C κ (printedYonedaVertex x) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  have : U.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : U.op.Quasicategory := quasicategory_op
  have : (printedPresheaves C).op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff C.op).2 quasicategory_op
  let jOp : U.op ⟶ (printedPresheaves C).op := SSet.opFunctor.map (printedYonedaEmbedding C)
  have hjOp : SimplicialMap.IsFullyFaithful jOp :=
    SimplicialMap.isFullyFaithful_op (printedYonedaEmbedding_isFullyFaithful C)
  let a : U.op _⦋0⦌ := SSet.opObjEquiv.symm (ULift.up x)
  have hGeom (z : U.op _⦋0⦌) :
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap jOp a z) := by
    have hhi := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap jOp).1
      hjOp a z
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse hhi
  have hz0 := pointUnderComparison_pullback_zigzag jOp a (𝟙 U.op) hGeom
  have h1 : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ U.op)))
      ((Over.pullback (𝟙 U.op)).obj (Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ U.op)))) :=
    LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := U.op)).app _).symm
      (leftFibrations.pullback_snd _ _ ((isLeftFibration_iff_leftFibrations _).1
        (isLeftFibration_simplicialUndercategoryProjection _)))
  have hja : jOp.app (op ⦋0⦌) a = SSet.opObjEquiv.symm (printedYonedaVertex x) := rfl
  have h2a := castPullbackZigzag (Category.id_comp jOp)
    (Over.mk (simplicialUndercategoryProjection
      (SSet.const (jOp.app (op ⦋0⦌) a) : Δ[0] ⟶ (printedPresheaves C).op)))
  have h2b : LeftFibrationCovariantZigzag
      ((Over.pullback jOp).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (jOp.app (op ⦋0⦌) a) : Δ[0] ⟶ (printedPresheaves C).op))))
      ((Over.pullback jOp).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (SSet.opObjEquiv.symm (printedYonedaVertex x)) : Δ[0] ⟶ (printedPresheaves C).op)))) := by
    rw [hja]
    exact Relation.EqvGen.refl _
  have hz : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ U.op)))
      ((Over.pullback jOp).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (SSet.opObjEquiv.symm (printedYonedaVertex x)) : Δ[0] ⟶ (printedPresheaves C).op)))) :=
    Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ hz0 (Relation.EqvGen.trans _ _ _ h2a h2b))
  have hFilt1 : IsKappaFiltered (simplicialUndercategory (SSet.const a : Δ[0] ⟶ U.op)).op κ := by
    let e : (simplicialUndercategory (SSet.const a : Δ[0] ⟶ U.op)).op ≅
        simplicialOvercategory (SSet.const (ULift.up x) : Δ[0] ⟶ U) :=
      (SSet.opFunctor.mapIso (pointOverOpIso (X := U) (ULift.up x))).symm ≪≫
        opFunctorCompOpFunctorIso.app (simplicialOvercategory (SSet.const (ULift.up x) : Δ[0] ⟶ U))
    exact (isKappaFiltered_iff_of_iso e κ).2 (isKappaFiltered_pointOvercategory hκ (X := U) (ULift.up x))
  have hFilt2 := (hz.isKappaFiltered_op_iff κ).1 hFilt1
  apply (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension (printedYonedaVertex x)).1
  let p0 := simplicialUndercategoryProjection
    (SSet.const (SSet.opObjEquiv.symm (printedYonedaVertex x)) : Δ[0] ⟶ (printedPresheaves C).op)
  let eBack : ((Over.pullback jOp).obj (Over.mk p0)).left ≅
      (printedOppositeYonedaRepresentedFamily C (printedPresheafMap C (printedYonedaVertex x))).left := by
    have hF : SSet.opObjEquiv.symm (printedYonedaVertex x) =
        SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _
          (printedPresheafMap C (printedYonedaVertex x))) :=
      congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _).symm
    let eV : simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm (printedYonedaVertex x)) :
          Δ[0] ⟶ (printedPresheaves C).op) ≅
        simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm
          (functionSpaceVertexEquiv _ _ (printedPresheafMap C (printedYonedaVertex x)))) :
          Δ[0] ⟶ (printedPresheaves C).op) :=
      eqToIso (congrArg (fun v : (printedPresheaves C).op _⦋0⦌ ↦
        simplicialUndercategory (SSet.const v : Δ[0] ⟶ (printedPresheaves C).op)) hF)
    have sq : IsPullback (pullback.fst p0 jOp ≫ eV.hom) (pullback.snd p0 jOp ≫ (uliftOpIso C).inv)
        (simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm
          (functionSpaceVertexEquiv _ _ (printedPresheafMap C (printedYonedaVertex x)))) :
          Δ[0] ⟶ (printedPresheaves C).op))
        (printedOppositeYonedaEmbedding C) := by
      refine (IsPullback.of_hasPullback p0 jOp).of_iso (Iso.refl _) eV (uliftOpIso C).symm (Iso.refl _)
        (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
      · simp only [Iso.refl_hom, Category.comp_id]
        rw [← Iso.inv_comp_eq]
        exact eqToIso_undercategory_projection hF
      · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, printedOppositeYonedaEmbedding_eq,
          Iso.inv_hom_id_assoc]
        rfl
    exact sq.isoPullback
  let eFinal : ((Over.pullback jOp).obj (Over.mk p0)).left.op ≅
      printedYonedaDensityIndex C (printedYonedaVertex x) :=
    SSet.opFunctor.mapIso eBack ≪≫
      (SSet.opFunctor.mapIso (densityIndexOpIso C (printedYonedaVertex x))).symm ≪≫
      opFunctorCompOpFunctorIso.app _
  exact (isKappaFiltered_iff_of_iso eFinal κ).1 hFilt2

/-- The Yoneda embedding `j : C ⟶ Ind_κ(C)` factoring `printedYonedaEmbedding C`
through the full Ind-subcategory. -/
def indYonedaEmbedding (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indObjects C κ : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (printedYonedaEmbedding C)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ isIndObject_printedYonedaVertex_indKanExtension hκ x.down)

@[simp, reassoc]
theorem indYonedaEmbedding_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    indYonedaEmbedding C κ hκ ≫ (indObjects C κ).ι = printedYonedaEmbedding C :=
  SSet.Subcomplex.lift_ι _ _

set_option maxHeartbeats 600000 in
/-- The Yoneda embedding `j : C ⟶ Ind_κ(C)` is fully faithful. -/
theorem indYonedaEmbedding_isFullyFaithful (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (indYonedaEmbedding C κ hκ) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : U.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let j := indYonedaEmbedding C κ hκ
  let i := (indObjects C κ).ι
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap j).2
  intro x y
  have hcomp : rightMappingSpaceMap j x y ≫
      rightMappingSpaceMap i (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y) =
      rightMappingSpaceMap (j ≫ i) x y := (rightMappingMap_comp j i x y).symm
  have hji : HasSimplicialHomotopyInverse (rightMappingSpaceMap (j ≫ i) x y) := by
    rw [indYonedaEmbedding_ι]
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
      (printedYonedaEmbedding_isFullyFaithful C) x y
  have hi : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap i (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap i).1
      (isFullyFaithful_fullSubcategory_ι _) _ _
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (i.app (op ⦋0⦌) (j.app (op ⦋0⦌) x))
      (i.app (op ⦋0⦌) (j.app (op ⦋0⦌) y))).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((j ≫ i).app (op ⦋0⦌) x)
      ((j ≫ i).app (op ⦋0⦌) y)).KanComplex := rightMappingSpace_kanComplex _ _
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  have h1 : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap (j ≫ i) x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hji
  have h2 : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceMap i (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hi
  rw [← hcomp, Functor.map_comp] at h1
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map (rightMappingSpaceMap i (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)))

/-- The essential image of `j : C ⟶ Ind_κ(C)` as an object property of `Ho(Ind_κ(C))`. -/
abbrev indYonedaEssentialImageVertices (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    ObjectProperty (indObjects C κ : SSet.{u + 1}).HomotopyCategory :=
  (SSet.mapHomotopyCategory (indYonedaEmbedding C κ hκ)).essImage

/-- The full subcategory `C⁰ ⊆ Ind_κ(C)` spanned by the essential image of `j`. -/
abbrev indYonedaEssentialImage (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (indObjects C κ : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (indObjects C κ : SSet.{u + 1}) (indYonedaEssentialImageVertices C κ hκ)

/-- The strict vertex image of `j : C ⟶ Ind_κ(C)` as an object property of `Ho(Ind_κ(C))`. -/
abbrev indYonedaRepresentativeVertices (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    ObjectProperty (indObjects C κ : SSet.{u + 1}).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range ((indYonedaEmbedding C κ hκ).app (op ⦋0⦌))

/-- The full subcategory of `Ind_κ(C)` spanned by the literal vertices of `j`. -/
abbrev indYonedaRepresentables (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (indObjects C κ : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (indObjects C κ : SSet.{u + 1}) (indYonedaRepresentativeVertices C κ hκ)

/-- Corestriction of `j : C ⟶ Ind_κ(C)` to its essential image `C⁰`. -/
def toIndYonedaEssentialImage (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indYonedaEssentialImage C κ hκ : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (indYonedaEmbedding C κ hκ)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (SSet.mapHomotopyCategory (indYonedaEmbedding C κ hκ)).obj_mem_essImage
        (SSet.HomotopyCategory.mk x))

@[simp, reassoc]
theorem toIndYonedaEssentialImage_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    toIndYonedaEssentialImage C κ hκ ≫ (indYonedaEssentialImage C κ hκ).ι =
      indYonedaEmbedding C κ hκ :=
  SSet.Subcomplex.lift_ι _ _

/-- Corestriction of `j : C ⟶ Ind_κ(C)` to its essential image is a categorical equivalence. -/
theorem categoricalEquivalences_toIndYonedaEssentialImage (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SSet.categoricalEquivalences (toIndYonedaEssentialImage C κ hκ) := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : U.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let q := toIndYonedaEssentialImage C κ hκ
  let i := (indYonedaEssentialImage C κ hκ).ι
  have hFF : SimplicialMap.IsFullyFaithful q := by
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap q).2
    intro x y
    have hcomp : rightMappingSpaceMap q x y ≫
        rightMappingSpaceMap i (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) =
        rightMappingSpaceMap (q ≫ i) x y := (rightMappingMap_comp q i x y).symm
    have hqi : HasSimplicialHomotopyInverse (rightMappingSpaceMap (q ≫ i) x y) := by
      rw [toIndYonedaEssentialImage_ι]
      exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
        (indYonedaEmbedding_isFullyFaithful C κ hκ) x y
    have hi : HasSimplicialHomotopyInverse
        (rightMappingSpaceMap i (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)) :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap i).1
        (isFullyFaithful_fullSubcategory_ι _) _ _
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (i.app (op ⦋0⦌) (q.app (op ⦋0⦌) x))
        (i.app (op ⦋0⦌) (q.app (op ⦋0⦌) y))).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((q ≫ i).app (op ⦋0⦌) x)
        ((q ≫ i).app (op ⦋0⦌) y)).KanComplex := rightMappingSpace_kanComplex _ _
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    have h1 : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap (q ≫ i) x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hqi
    have h2 : IsIso (toKanHomotopyCategory.map
        (rightMappingSpaceMap i (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hi
    rw [← hcomp, Functor.map_comp] at h1
    exact IsIso.of_isIso_comp_right _
      (toKanHomotopyCategory.map (rightMappingSpaceMap i (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)))
  have hEss : (SSet.mapHomotopyCategory q).EssSurj := by
    refine ⟨fun y ↦ ?_⟩
    have hy : (SSet.mapHomotopyCategory (indYonedaEmbedding C κ hκ)).essImage
        (SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv y).val) :=
      (mem_fullSubcategory_obj_zero _ _).1 (SSet.HomotopyCategory.objEquiv y).property
    obtain ⟨x, ⟨e⟩⟩ := hy
    obtain ⟨hiFF⟩ := (isFullyFaithful_fullSubcategory_ι (indYonedaEssentialImageVertices C κ hκ)).ordinary
    have hobj : (SSet.mapHomotopyCategory i).obj ((SSet.mapHomotopyCategory q).obj x) =
        (SSet.mapHomotopyCategory (indYonedaEmbedding C κ hκ)).obj x := by
      change (SSet.hoFunctor.map q ≫ SSet.hoFunctor.map i).toFunctor.obj x = _
      rw [← SSet.hoFunctor.map_comp, toIndYonedaEssentialImage_ι]
      rfl
    have hyobj : (SSet.mapHomotopyCategory i).obj y =
        SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv y).val := by
      apply SSet.HomotopyCategory.objEquiv.injective
      rfl
    exact ⟨x, ⟨hiFF.preimageIso (eqToIso hobj ≪≫ e ≪≫ eqToIso hyobj.symm)⟩⟩
  have hEq : SimplicialMap.IsCategoricalEquivalence q :=
    (SimplicialMap.isGeometricEquivalence_iff q).2 ⟨hFF, hEss⟩
  exact hEq.categoricalEquivalences

end Remark5352

section IndColimits

set_option backward.isDefEq.respectTransparency false

private theorem isColimitDiagram_of_fullSubcategory_local {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl K Δ[0] ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

private theorem factor_cone_into_fullSubcategory {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : simplicialRightCone K ⟶ C)
    (hp : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι)
    (hapex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) ∈
      (fullSubcategory C P).obj (op ⦋0⦌)) :
    ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c' = p ∧ c' ≫ (fullSubcategory C P).ι = c := by
  have hrange : SSet.Subcomplex.range c ≤ fullSubcategory C P := by
    apply simplicialJoin_range_le_fullSubcategory P (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    · change SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ fullSubcategory C P
      rw [hp]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    · intro d x hx
      obtain ⟨z, rfl⟩ := hx
      change (simplicialRightConePoint.app K ≫ c).app d z ∈ (fullSubcategory C P).obj d
      have hconst : simplicialRightConePoint.app K ≫ c =
          SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [hconst]
      exact (mem_fullSubcategory_obj P _).2 fun a ↦ by
        have hmap : C.map a.op ((SSet.const (SSet.yonedaEquiv
            (simplicialRightConePoint.app K ≫ c))).app d z) =
            SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) := by
          have h1 : (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).app d z =
              C.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := rfl
          rw [h1, ← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp]
          have h0 : a ≫ SimplexCategory.const d.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
            ext i; fin_cases i; rfl
          rw [h0, op_id, C.map_id, ConcreteCategory.id_apply]
        rw [hmap]
        exact (mem_fullSubcategory_obj_zero P _).1 hapex
  let c' := SSet.Subcomplex.lift c hrange
  have hc' : c' ≫ (fullSubcategory C P).ι = c := SSet.Subcomplex.lift_ι c hrange
  refine ⟨c', (cancel_mono (fullSubcategory C P).ι).1 ?_, hc'⟩
  rw [Category.assoc, hc', hp]

/-- `Ind_κ(C)` admits all `u`-small `κ`-filtered colimits. -/
theorem hasSmallKappaFilteredColimits_indObjects_indKanExtension (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {K} _ hK p := by
    obtain ⟨c, hc, hcolim⟩ := exists_colimitDiagram_functorSpaces (p ≫ (indObjects C κ).ι)
    have hapex := mem_indObjects_colimitApex hK p c hc hcolim
    obtain ⟨c', hc', hci⟩ := factor_cone_into_fullSubcategory _ p c hc hapex
    exact ⟨c', hc', isColimitDiagram_of_fullSubcategory_local _ c' (hci.symm ▸ hcolim)⟩

/-- The full inclusion `Ind_κ(C) ↪ P(C)` preserves all `u`-small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_indObjects_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    IsSmallKappaContinuous.{u + 1, v, u} (indObjects C κ).ι κ where
  domain := hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ
  codomain := inferInstance
  preserves_colimit {K} _ hK c hc := by
    let i := (indObjects C κ).ι
    let p : K ⟶ (indObjects C κ : SSet.{u + 1}) := simplicialRightConeDiagram.app K ≫ c
    obtain ⟨q, hq, hqcolim⟩ := exists_colimitDiagram_functorSpaces (K := K) (p ≫ i)
    have hapex := mem_indObjects_colimitApex hK p q hq hqcolim
    obtain ⟨q', hq', hqi⟩ := factor_cone_into_fullSubcategory _ p q hq hapex
    have hq'colim : IsColimitDiagram q' :=
      isColimitDiagram_of_fullSubcategory_local _ q' (hqi.symm ▸ hqcolim)
    let vc := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
    let vq := (simplicialUndercategoryVertexEquiv p).symm ⟨q', hq'⟩
    have hvc : IsInitial (simplicialUndercategory p) vc :=
      (isInfinityColimit_iff_isColimitDiagram p vc).2 (by simpa [vc] using hc)
    have hvq : IsInitial (simplicialUndercategory p) vq :=
      (isInfinityColimit_iff_isColimitDiagram p vq).2 (by simpa [vq] using hq'colim)
    let f := simplicialUndercategoryPostcomp p i
    let : (simplicialUndercategory (p ≫ i)).Quasicategory := quasicategory_simplicialUndercategory _
    have hval (v : (simplicialUndercategory p) _⦋0⦌) :
        (simplicialUndercategoryVertexEquiv (p ≫ i) (f.app (op ⦋0⦌) v)).val =
          (simplicialUndercategoryVertexEquiv p v).val ≫ i := by
      have hy : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ f := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
        ← simplicialUndercategoryVertexEquiv_apply_val]
    have hfq : IsInitial (simplicialUndercategory (p ≫ i)) (f.app (op ⦋0⦌) vq) := by
      apply (isInfinityColimit_iff_isColimitDiagram (p ≫ i) (f.app (op ⦋0⦌) vq)).2
      rw [hval vq]
      have hvq' : (simplicialUndercategoryVertexEquiv p vq).val = q' := by
        dsimp only [vq]; rw [Equiv.apply_symm_apply]
      rw [hvq', hqi]
      exact hqcolim
    have hfc : IsInitial (simplicialUndercategory (p ≫ i)) (f.app (op ⦋0⦌) vc) :=
      (isInitial_app_iff_of_isInitial f hvq hvc).1 hfq
    have hres := (isInfinityColimit_iff_isColimitDiagram (p ≫ i) (f.app (op ⦋0⦌) vc)).1 hfc
    rw [hval vc] at hres
    simpa [vc] using hres

end IndColimits

section IndCommaComparison

set_option backward.isDefEq.respectTransparency false

private def indYonedaDensityConeLift (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialJoin (printedYonedaDensityIndex C X.val) (Δ[0] : SSet.{u + 1}) ⟶
      (indObjects C κ : SSet.{u + 1}) :=
  (factor_cone_into_fullSubcategory
    (fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F))
    (linkProjection (printedYonedaEmbedding C) (SSet.const X.val) ≫ indYonedaEmbedding C κ hκ)
    (printedYonedaDensityCone C X.val)
    (by rw [Category.assoc, indYonedaEmbedding_ι]; exact printedYonedaDensityCone_diagram C X.val)
    (by rw [printedYonedaDensityCone_apex C X.val, SSet.yonedaEquiv_const]; exact X.property)).choose

private theorem indYonedaDensityConeLift_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    indYonedaDensityConeLift C κ hκ X ≫ (indObjects C κ).ι = printedYonedaDensityCone C X.val :=
  (factor_cone_into_fullSubcategory
    (fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F))
    (linkProjection (printedYonedaEmbedding C) (SSet.const X.val) ≫ indYonedaEmbedding C κ hκ)
    (printedYonedaDensityCone C X.val)
    (by rw [Category.assoc, indYonedaEmbedding_ι]; exact printedYonedaDensityCone_diagram C X.val)
    (by rw [printedYonedaDensityCone_apex C X.val, SSet.yonedaEquiv_const]; exact X.property)).choose_spec.2

private theorem indObjects_const_comp {C : SSet.{u}} {κ : Cardinal.{v}}
    (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1})) ≫ (indObjects C κ).ι =
      (SSet.const X.val : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C) :=
  SSet.const_comp X (indObjects C κ).ι

/-- For any vertex `X` of `Ind_κ(C)`, the canonical Yoneda density slice over `X`
is isomorphic to the comma slice of `j : C ⟶ Ind_κ(C)` over `X`. -/
private def indYonedaDensityIso (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    relativeLink (indYonedaEmbedding C κ hκ) (SSet.const X : Δ[0] ⟶ _) ≅
      printedYonedaDensityIndex C X.val where
  hom := linkPostcomp (g := (indObjects C κ).ι) (g₀ := 𝟙 _)
    ((indYonedaEmbedding_ι C κ hκ).trans (Category.id_comp _).symm)
    (indObjects_const_comp X)
  inv := FullInclusionKanExtension.linkMapFromCone
    (linkProjection (printedYonedaEmbedding C) (SSet.const X.val))
    (indYonedaDensityConeLift C κ hκ X)
    ((cancel_mono (indObjects C κ).ι).1 (by
      rw [Category.assoc, indYonedaDensityConeLift_ι, Category.assoc, indYonedaEmbedding_ι]
      exact printedYonedaDensityCone_diagram C X.val))
    ((cancel_mono (indObjects C κ).ι).1 (by
      rw [Category.assoc, indYonedaDensityConeLift_ι, indObjects_const_comp]
      exact printedYonedaDensityCone_apex C X.val))
  hom_inv_id := by
    apply FullInclusionKanExtension.linkMap_ext
    · simp only [Category.assoc, FullInclusionKanExtension.linkMapFromCone_projection,
        linkPostcomp_projection, Category.comp_id, Category.id_comp]
    · rw [FullInclusionKanExtension.joinMap_comp, Category.assoc,
        FullInclusionKanExtension.linkMapFromCone_evaluation,
        FullInclusionKanExtension.joinMap_id]
      conv_rhs => rw [Category.id_comp]
      apply (cancel_mono (indObjects C κ).ι).1
      rw [Category.assoc, indYonedaDensityConeLift_ι]
      exact linkPostcomp_evaluation _ _
  inv_hom_id := by
    apply FullInclusionKanExtension.linkMap_ext
    · simp only [Category.assoc, linkPostcomp_projection,
        FullInclusionKanExtension.linkMapFromCone_projection, Category.comp_id, Category.id_comp]
    · rw [FullInclusionKanExtension.joinMap_comp, Category.assoc, linkPostcomp_evaluation,
        FullInclusionKanExtension.linkMapFromCone_evaluation_assoc, indYonedaDensityConeLift_ι,
        FullInclusionKanExtension.joinMap_id]
      conv_rhs => rw [Category.id_comp]

private theorem indYonedaDensityIso_inv_evaluation (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightConeFunctor.map (indYonedaDensityIso C κ hκ X).inv ≫
        linkEvaluation (indYonedaEmbedding C κ hκ) (SSet.const X : Δ[0] ⟶ _) ≫
        (indObjects C κ).ι =
      printedYonedaDensityCone C X.val := by
  change (simplicialJoinBifunctor.map ((indYonedaDensityIso C κ hκ X).inv ×ₘ 𝟙 Δ[0]) ≫
      linkEvaluation (indYonedaEmbedding C κ hκ) (SSet.const X : Δ[0] ⟶ _)) ≫
      (indObjects C κ).ι = _
  rw [indYonedaDensityIso]
  dsimp only
  rw [FullInclusionKanExtension.linkMapFromCone_evaluation, indYonedaDensityConeLift_ι]

private def indYonedaDensityCone (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightCone (printedYonedaDensityIndex C X.val) ⟶ (indObjects C κ : SSet.{u + 1}) :=
  simplicialRightConeFunctor.map (indYonedaDensityIso C κ hκ X).inv ≫
    linkEvaluation (indYonedaEmbedding C κ hκ) (SSet.const X : Δ[0] ⟶ _)

private theorem indYonedaDensityCone_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    indYonedaDensityCone C κ hκ X ≫ (indObjects C κ).ι = printedYonedaDensityCone C X.val := by
  rw [indYonedaDensityCone, Category.assoc, indYonedaDensityIso_inv_evaluation]

private theorem isColimitDiagram_indYonedaDensityCone (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (indYonedaDensityCone C κ hκ X) :=
  isColimitDiagram_of_fullSubcategory_local _ _
    ((indYonedaDensityCone_ι C κ hκ X).symm ▸ isColimitDiagram_printedYonedaDensityCone C X.val)

private def indDensityToEssentialImage (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    printedYonedaDensityIndex C X.val ⟶
      relativeLink (indYonedaEssentialImage C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) :=
  (indYonedaDensityIso C κ hκ X).inv ≫
    linkPostcomp ((Category.comp_id _).trans (toIndYonedaEssentialImage_ι C κ hκ).symm)
      (Category.comp_id _)

private theorem indDensityToEssentialImage_evaluation (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightConeFunctor.map (indDensityToEssentialImage C κ hκ X) ≫
        linkEvaluation (indYonedaEssentialImage C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) =
      indYonedaDensityCone C κ hκ X := by
  unfold indDensityToEssentialImage indYonedaDensityCone
  rw [Functor.map_comp, Category.assoc]
  congr 1
  change simplicialJoinBifunctor.map
    (linkPostcomp ((Category.comp_id _).trans (toIndYonedaEssentialImage_ι C κ hκ).symm)
      (Category.comp_id _) ×ₘ 𝟙 Δ[0]) ≫ _ = _
  rw [linkPostcomp_evaluation, Category.comp_id]

private theorem categoricalEquivalences_indDensityToEssentialImage (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    SSet.categoricalEquivalences (indDensityToEssentialImage C κ hκ X) := by
  unfold indDensityToEssentialImage
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
  exact categoricalEquivalences_linkPostcomp_over_identity
    (toIndYonedaEssentialImage C κ hκ) (indYonedaEssentialImage C κ hκ).ι
    (toIndYonedaEssentialImage_ι C κ hκ).symm
    (categoricalEquivalences_toIndYonedaEssentialImage C κ hκ)
    (SSet.const X : Δ[0] ⟶ _)

private def indDensityToRepresentables (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    printedYonedaDensityIndex C X.val ⟶
      relativeLink (indYonedaRepresentables C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) :=
  (indYonedaDensityIso C κ hκ X).inv ≫
    linkPostcomp ((Category.comp_id _).trans (toFullVertexImage_ι (indYonedaEmbedding C κ hκ)).symm)
      (Category.comp_id _)

private theorem indDensityToRepresentables_evaluation (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightConeFunctor.map (indDensityToRepresentables C κ hκ X) ≫
        linkEvaluation (indYonedaRepresentables C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) =
      indYonedaDensityCone C κ hκ X := by
  unfold indDensityToRepresentables indYonedaDensityCone
  rw [Functor.map_comp, Category.assoc]
  congr 1
  change simplicialJoinBifunctor.map
    (linkPostcomp ((Category.comp_id _).trans (toFullVertexImage_ι (indYonedaEmbedding C κ hκ)).symm)
      (Category.comp_id _) ×ₘ 𝟙 Δ[0]) ≫ _ = _
  rw [linkPostcomp_evaluation, Category.comp_id]

private theorem categoricalEquivalences_indDensityToRepresentables (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    SSet.categoricalEquivalences (indDensityToRepresentables C κ hκ X) := by
  unfold indDensityToRepresentables
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
  exact categoricalEquivalences_linkPostcomp_over_identity
    (toFullVertexImage (indYonedaEmbedding C κ hκ)) (indYonedaRepresentables C κ hκ).ι
    (toFullVertexImage_ι (indYonedaEmbedding C κ hκ)).symm
    (fullVertexImage_equivalence (indYonedaEmbedding C κ hκ)
      (indYonedaEmbedding_isFullyFaithful C κ hκ)).categoricalEquivalences
    (SSet.const X : Δ[0] ⟶ _)

/-- Pointwise left Kan extension from the essential image `C⁰ ⊆ Ind_κ(C)` is
equivalent to pointwise left Kan extension from the strict vertex image of `j`. -/
theorem isPointwiseLeftKan_indYonedaEssentialImage_iff_representables
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (indObjects C κ : SSet.{u + 1}) ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ) f ↔
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaRepresentativeVertices C κ hκ) f := by
  have hAt (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
      IsColimitDiagram (inducedCommaCone (indYonedaEssentialImageVertices C κ hκ) f X) ↔
        IsColimitDiagram (inducedCommaCone (indYonedaRepresentativeVertices C κ hκ) f X) := by
    let mE := indDensityToEssentialImage C κ hκ X
    let mR := indDensityToRepresentables C κ hκ X
    have hE := isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ (categoricalEquivalences_indDensityToEssentialImage C κ hκ X))
    have hR := isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ (categoricalEquivalences_indDensityToRepresentables C κ hκ X))
    have aux {P : ObjectProperty (indObjects C κ : SSet.{u + 1}).HomotopyCategory}
        (m : printedYonedaDensityIndex C X.val ⟶
          relativeLink (fullSubcategory (indObjects C κ : SSet.{u + 1}) P).ι (SSet.const X : Δ[0] ⟶ _))
        (hm : IsCofinal m)
        (hev : simplicialRightConeFunctor.map m ≫
          linkEvaluation (fullSubcategory (indObjects C κ : SSet.{u + 1}) P).ι (SSet.const X : Δ[0] ⟶ _) =
          indYonedaDensityCone C κ hκ X) :
        IsColimitDiagram (inducedCommaCone P f X) ↔
          IsColimitDiagram (indYonedaDensityCone C κ hκ X ≫ f) := by
      have step (v : (Δ[0] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}))
          (hv : v = SSet.const X) :
          IsColimitDiagram (linkEvaluation (fullSubcategory _ P).ι v ≫ f) ↔
            IsColimitDiagram (indYonedaDensityCone C κ hκ X ≫ f) := by
        subst v
        refine (isColimitDiagram_restrict_iff hm _).trans (Iff.of_eq ?_)
        exact congrArg (fun q : simplicialRightCone (printedYonedaDensityIndex C X.val) ⟶ D ↦
            IsColimitDiagram q)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hev))
      exact step _ (SSet.yonedaEquiv_symm_zero X)
    exact (aux mE hE (indDensityToEssentialImage_evaluation C κ hκ X)).trans
      (aux mR hR (indDensityToRepresentables_evaluation C κ hκ X)).symm
  exact forall_congr' hAt

end IndCommaComparison

section Lemma5358

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_iff_of_areHomotopic_local {K C : SSet.{u}} [C.Quasicategory]
    {p q : simplicialRightCone K ⟶ C} (h : AreHomotopic p q) :
    IsColimitDiagram p ↔ IsColimitDiagram q := by
  let T := (⊤_ SSet.{u})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  rw [← isRelativeColimitDiagram_terminal_iff, ← isRelativeColimitDiagram_terminal_iff]
  exact isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq (terminal.from C)
    ((areHomotopic_iff_functionSpaceIsoClass_eq p q).1 h)

private theorem exists_colimit_of_small_filtered_cofinal {K D : SSet.{u + 1}}
    {κ : Cardinal.{v}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L] (hL : IsKappaFiltered L κ)
    (i : L ⟶ K) (hi : IsCofinal i) (g : K ⟶ D) :
    ∃ q : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ q = g ∧
      IsColimitDiagram q := by
  let : D.Quasicategory := hD.quasicategory
  let T := (⊤_ SSet.{u + 1})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let p := terminal.from D
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
    (cocartesianFibrations_of_isTerminal p terminalIsTerminal)
  obtain ⟨s, hs, hColim⟩ := hD.exists_colimit hL (i ≫ g)
  obtain ⟨q, hq, _, hqColim⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    p hp hi g (terminal.from _) (terminalIsTerminal.hom_ext _ _)
    ⟨s, hs, terminalIsTerminal.hom_ext _ _, (isRelativeColimitDiagram_terminal_iff s).2 hColim⟩
  exact ⟨q, hq, (isRelativeColimitDiagram_terminal_iff q).1 hqColim⟩

/-- **HTT Lemma 5.3.5.8(1)** in the pointwise-extension family form: every diagram
on the essential image `C⁰ ⊆ Ind_κ(C)` into a target admitting small `κ`-filtered
colimits has a pointwise left Kan extension. -/
theorem hasPointwiseExtensions_indYonedaEssentialImage (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    HasPointwiseExtensions (indYonedaEssentialImageVertices C κ hκ)
      (terminal.from D) (terminal.from (indObjects C κ : SSet.{u + 1})) := by
  let : D.Quasicategory := hD.quasicategory
  let P := indYonedaEssentialImageVertices C κ hκ
  let p := terminal.from D
  let G := terminal.from (indObjects C κ : SSet.{u + 1})
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared p).2
        (cocartesianFibrations_of_isTerminal p terminalIsTerminal)).quasicategoryIsofibrations
  intro f₀ hf₀
  apply (exists_pointwiseRelativeLeftKanExtension_iff P f₀ p G hp hf₀).2
  intro X
  have aux (v : (Δ[0] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}))
      (hv : v = SSet.const X) :
      ∃ q : simplicialRightCone (relativeLink (indYonedaEssentialImage C κ hκ).ι v) ⟶ D,
        simplicialRightConeDiagram.app _ ≫ q =
          linkProjection (indYonedaEssentialImage C κ hκ).ι v ≫ f₀ ∧ IsColimitDiagram q := by
    subst v
    let := printedYonedaDensityIndex_degreewiseSmall C X.val
    have hK : IsKappaFiltered (printedYonedaDensityIndex C X.val) κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
        ((mem_indObjects_obj_zero C κ X.val).1 X.property)
    have hi := isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ (categoricalEquivalences_indDensityToEssentialImage C κ hκ X))
    exact exists_colimit_of_small_filtered_cofinal hD hK _ hi _
  obtain ⟨q, hq, hqColim⟩ := aux _ (SSet.yonedaEquiv_symm_zero X)
  exact ⟨q, hq, terminalIsTerminal.hom_ext _ _,
    (FullInclusionKanExtension.absolute_iff_relative q).2 hqColim⟩

/-- **HTT Lemma 5.3.5.8(1).** Every functor `f₀ : C⁰ ⟶ D` from the essential image
of the Yoneda embedding into an ∞-category admitting small `κ`-filtered colimits
admits a strict pointwise left Kan extension `f : Ind_κ(C) ⟶ D`. -/
theorem exists_isPointwiseLeftKan_indYonedaEssentialImage (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f₀ : (indYonedaEssentialImage C κ hκ : SSet.{u + 1}) ⟶ D) :
    ∃ f : (indObjects C κ : SSet.{u + 1}) ⟶ D,
      (indYonedaEssentialImage C κ hκ).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ) f := by
  let : D.Quasicategory := hD.quasicategory
  obtain ⟨f, h⟩ := hasPointwiseExtensions_indYonedaEssentialImage C hκ hD f₀
    (terminalIsTerminal.hom_ext _ _)
  exact ⟨f, h.prefix_eq, fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (h.pointwise x)⟩

/-- **HTT Lemma 5.3.5.8(1)** in the general left-Kan-extension sense of HTT §4.3.3. -/
theorem exists_leftExtension_indYonedaEssentialImage (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f₀ : (indYonedaEssentialImage C κ hκ : SSet.{u + 1}) ⟶ D) :
    ∃ e : LeftExtension (indYonedaEssentialImage C κ hκ).ι f₀, e.IsLeftKan :=
  (FullInclusionKanExtension.exists_leftExtension_isLeftKan_iff
    (indYonedaEssentialImageVertices C κ hκ) f₀).2
    (exists_isPointwiseLeftKan_indYonedaEssentialImage C hκ hD f₀)

/-- The "if" direction of **HTT Lemma 5.3.5.8(2)**: every `κ`-continuous functor
`f : Ind_κ(C) ⟶ D` is a pointwise left Kan extension of its restriction to `C⁰`. -/
theorem isPointwiseLeftKan_indYonedaEssentialImage_of_isSmallKappaContinuous
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    {f : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hf : IsSmallKappaContinuous.{u + 1, v, u} f κ) :
    FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ) f := by
  intro X
  let K := printedYonedaDensityIndex C X.val
  let m := indDensityToEssentialImage C κ hκ X
  let := printedYonedaDensityIndex_degreewiseSmall C X.val
  have hK : IsKappaFiltered K κ :=
    (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
      ((mem_indObjects_obj_zero C κ X.val).1 X.property)
  have hcol : IsColimitDiagram (indYonedaDensityCone C κ hκ X ≫ f) :=
    hf.preserves_colimit hK (indYonedaDensityCone C κ hκ X)
      (isColimitDiagram_indYonedaDensityCone C κ hκ X)
  have hm := isCofinal_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences_indDensityToEssentialImage C κ hκ X))
  have hc : IsColimitDiagram
      (linkEvaluation (indYonedaEssentialImage C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) ≫ f) := by
    apply (isColimitDiagram_restrict_iff hm _).2
    change IsColimitDiagram (simplicialRightConeFunctor.map m ≫
      linkEvaluation (indYonedaEssentialImage C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) ≫ f)
    have hcone : simplicialRightConeFunctor.map m ≫
        linkEvaluation (indYonedaEssentialImage C κ hκ).ι (SSet.const X : Δ[0] ⟶ _) ≫ f =
        indYonedaDensityCone C κ hκ X ≫ f :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (indDensityToEssentialImage_evaluation C κ hκ X))
    exact (congrArg (fun q : simplicialRightCone K ⟶ D ↦ IsColimitDiagram q) hcone).mpr hcol
  have aux (v : (Δ[0] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1})) (hv : v = SSet.const X) :
      IsColimitDiagram (linkEvaluation (indYonedaEssentialImage C κ hκ).ι v ≫ f) := by
    subst v
    exact hc
  exact aux _ (SSet.yonedaEquiv_symm_zero X)

/-! ### The "only if" direction via Lemma 5.3.5.7 and Lemma 5.1.5.5 -/

private abbrev LiftUp := IndAmbient.lift.{u + 1, u + 2}

private abbrev liftedIndYonedaRepVertices (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    ObjectProperty (LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1})).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x ∈
    Set.range ((LiftUp.{u}.map (indYonedaEmbedding C κ hκ)).app (op ⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
private def liftedIndRepIso (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    LiftUp.{u}.obj (indYonedaRepresentables C κ hκ : SSet.{u + 1}) ≅
      (fullSubcategory (LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1}))
        (liftedIndYonedaRepVertices C κ hκ) : SSet.{u + 2}) := by
  let j := indYonedaEmbedding C κ hκ
  let p := indYonedaRepresentativeVertices C κ hκ
  let p' := liftedIndYonedaRepVertices C κ hκ
  have h (d : SimplexCategoryᵒᵖ) (x : (indObjects C κ : SSet.{u + 1}).obj d) :
      x ∈ (indYonedaRepresentables C κ hκ).obj d ↔
        ULift.up.{u + 2} x ∈ (fullSubcategory _ p').obj d := by
    rw [mem_fullSubcategory_obj p, mem_fullSubcategory_obj p']
    constructor
    · intro hx a
      obtain ⟨t, ht⟩ := hx a
      exact ⟨ULift.up t, congrArg ULift.up ht⟩
    · intro hx a
      obtain ⟨t, ht⟩ := hx a
      exact ⟨t.down, congrArg ULift.down ht⟩
  exact NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, (h d _).1 x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, (h d _).2 x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem liftedIndRepIso_inclusion (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (liftedIndRepIso C κ hκ).hom ≫
        (fullSubcategory _ (liftedIndYonedaRepVertices C κ hκ)).ι =
      LiftUp.{u}.map (indYonedaRepresentables C κ hκ).ι := rfl

private def liftedIndRepToPresheafRepHom (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (fullSubcategory (LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1}))
      (liftedIndYonedaRepVertices C κ hκ) : SSet.{u + 2}) ⟶
      (PresheafAmbient.representables.{u, u + 2} C : SSet.{u + 2}) :=
  SSet.Subcomplex.lift
    ((fullSubcategory _ (liftedIndYonedaRepVertices C κ hκ)).ι ≫ LiftUp.{u}.map (indObjects C κ).ι)
    (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨t, ht⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.property
      refine ⟨t, ?_⟩
      have hι : LiftUp.{u}.map (indYonedaEmbedding C κ hκ) ≫ LiftUp.{u}.map (indObjects C κ).ι =
          PresheafAmbient.yoneda.{u, u + 2} C := by
        change LiftUp.{u}.map (indYonedaEmbedding C κ hκ) ≫ LiftUp.{u}.map (indObjects C κ).ι =
          LiftUp.{u}.map (printedYonedaEmbedding C)
        rw [← Functor.map_comp, indYonedaEmbedding_ι]
      rw [← hι]
      exact congrArg ((LiftUp.{u}.map (indObjects C κ).ι).app (op ⦋0⦌)) ht)

private def presheafRepToLiftedInd (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (PresheafAmbient.representables.{u, u + 2} C : SSet.{u + 2}) ⟶
      LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun x ↦ ULift.up ⟨x.val.down, (mem_fullSubcategory_obj _ x.val.down).2 fun a ↦ by
    obtain ⟨t, ht⟩ := (mem_fullSubcategory_obj _ x.val).1 x.property a
    have hv : (printedPresheaves C).map a.op x.val.down =
        (printedYonedaEmbedding C).app (op ⦋0⦌) t.down := congrArg ULift.down ht.symm
    change IsIndObject C κ ((printedPresheaves C).map a.op x.val.down)
    rw [hv]
    exact isIndObject_printedYonedaVertex_indKanExtension hκ t.down.down⟩
  naturality _ _ _ := by ext x; rfl

private def liftedIndRepToPresheafRepInv (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (PresheafAmbient.representables.{u, u + 2} C : SSet.{u + 2}) ⟶
      (fullSubcategory (LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1}))
        (liftedIndYonedaRepVertices C κ hκ) : SSet.{u + 2}) :=
  SSet.Subcomplex.lift (presheafRepToLiftedInd C κ hκ) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨t, ht⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.property
    refine ⟨t, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    exact congrArg ULift.down ht)

private def liftedIndRepToPresheafRepIso (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (fullSubcategory (LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1}))
      (liftedIndYonedaRepVertices C κ hκ) : SSet.{u + 2}) ≅
      (PresheafAmbient.representables.{u, u + 2} C : SSet.{u + 2}) where
  hom := liftedIndRepToPresheafRepHom C κ hκ
  inv := liftedIndRepToPresheafRepInv C κ hκ
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory _ (liftedIndYonedaRepVertices C κ hκ)).ι).1
    apply (cancel_mono (LiftUp.{u}.map (indObjects C κ).ι)).1
    ext d x; rfl
  inv_hom_id := by
    apply (cancel_mono (PresheafAmbient.representables.{u, u + 2} C).ι).1
    ext d x; rfl

private theorem liftedIndRepToPresheafRepIso_hom_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (liftedIndRepToPresheafRepIso C κ hκ).hom ≫ (PresheafAmbient.representables.{u, u + 2} C).ι =
      (fullSubcategory _ (liftedIndYonedaRepVertices C κ hκ)).ι ≫ LiftUp.{u}.map (indObjects C κ).ι := by
  dsimp only [liftedIndRepToPresheafRepIso, liftedIndRepToPresheafRepHom]
  exact SSet.Subcomplex.lift_ι _ _

private theorem liftedIndRepToPresheafRepIso_inv_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    (liftedIndRepToPresheafRepIso C κ hκ).inv ≫
        (fullSubcategory _ (liftedIndYonedaRepVertices C κ hκ)).ι ≫
        LiftUp.{u}.map (indObjects C κ).ι =
      (PresheafAmbient.representables.{u, u + 2} C).ι := by
  rw [← liftedIndRepToPresheafRepIso_hom_ι, Iso.inv_hom_id_assoc]

private def liftedCommaReindexMap {B : SSet.{u + 1}} {A : SSet.{u + 1}} {A' : SSet.{u + 2}}
    (i₀ : A ⟶ B) (i₁ : A' ⟶ LiftUp.{u}.obj B) (e : LiftUp.{u}.obj A ≅ A')
    (he : LiftUp.{u}.map i₀ = e.hom ≫ i₁) (X : B _⦋0⦌) :
    relativeLink (LiftUp.{u}.map i₀) (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B) ⟶
      relativeLink i₁ (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B) :=
  linkPostcomp ((Category.comp_id _).trans he) (Category.comp_id _)

private theorem isIso_liftedCommaReindexMap {B : SSet.{u + 1}} {A : SSet.{u + 1}} {A' : SSet.{u + 2}}
    (i₀ : A ⟶ B) (i₁ : A' ⟶ LiftUp.{u}.obj B) (e : LiftUp.{u}.obj A ≅ A')
    (he : LiftUp.{u}.map i₀ = e.hom ≫ i₁) (X : B _⦋0⦌) :
    IsIso (liftedCommaReindexMap i₀ i₁ e he X) := by
  unfold liftedCommaReindexMap
  exact (linkPostcomp_over_identity_isPullback he
    (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B)).isIso_fst_of_isIso

private def liftedCommaReindexIso {B : SSet.{u + 1}} {A : SSet.{u + 1}} {A' : SSet.{u + 2}}
    (i₀ : A ⟶ B) (i₁ : A' ⟶ LiftUp.{u}.obj B) (e : LiftUp.{u}.obj A ≅ A')
    (he : LiftUp.{u}.map i₀ = e.hom ≫ i₁) (X : B _⦋0⦌) :
    LiftUp.{u}.obj (relativeLink i₀ (SSet.const X : Δ[0] ⟶ B)) ≅
      relativeLink i₁ (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B) := by
  letI := IndAmbient.isIso_liftComma.{u + 1, u + 2} i₀ X
  letI := isIso_liftedCommaReindexMap i₀ i₁ e he X
  exact asIso (IndAmbient.liftComma.{u + 1, u + 2} i₀ X) ≪≫
    asIso (liftedCommaReindexMap i₀ i₁ e he X)

private theorem liftedCommaReindexIso_evaluation {B : SSet.{u + 1}} {A : SSet.{u + 1}} {A' : SSet.{u + 2}}
    (i₀ : A ⟶ B) (i₁ : A' ⟶ LiftUp.{u}.obj B) (e : LiftUp.{u}.obj A ≅ A')
    (he : LiftUp.{u}.map i₀ = e.hom ≫ i₁) (X : B _⦋0⦌) :
    simplicialJoinBifunctor.map ((liftedCommaReindexIso i₀ i₁ e he X).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        linkEvaluation i₁ (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B) =
      IndAmbient.liftCone.{u + 1, u + 2} (linkEvaluation i₀ (SSet.const X : Δ[0] ⟶ B)) := by
  have hhom : (liftedCommaReindexIso i₀ i₁ e he X).hom =
      IndAmbient.liftComma.{u + 1, u + 2} i₀ X ≫ liftedCommaReindexMap i₀ i₁ e he X := rfl
  rw [hhom, FullInclusionKanExtension.joinMap_comp, Category.assoc]
  have hm : simplicialJoinBifunctor.map (liftedCommaReindexMap i₀ i₁ e he X ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      linkEvaluation i₁ (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B) =
      linkEvaluation (LiftUp.{u}.map i₀) (SSet.const (ULift.up X) : Δ[0] ⟶ LiftUp.{u}.obj B) := by
    unfold liftedCommaReindexMap
    rw [linkPostcomp_evaluation, Category.comp_id]
  rw [hm]
  exact IndAmbient.liftComma_evaluation ..

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem liftedPresheafRepCone_mem_ind (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (d : SimplexCategoryᵒᵖ)
    (s : (simplicialRightCone (relativeLink (PresheafAmbient.representables.{u, u + 2} C).ι
      (SSet.const (ULift.up X.val) : Δ[0] ⟶ _))).obj d) :
    ((linkEvaluation (PresheafAmbient.representables.{u, u + 2} C).ι
      (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)).app d s).down ∈ (indObjects C κ).obj d := by
  let rP := (PresheafAmbient.representables.{u, u + 2} C).ι
  let K := relativeLink rP (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)
  let c := linkEvaluation rP (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)
  apply (mem_fullSubcategory_obj (fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F))
    (c.app d s).down).2
  intro a
  have hv : (PresheafAmbient.presheaves.{u, u + 2} C).map a.op (c.app d s) =
      c.app (op ⦋0⦌) ((simplicialRightCone K).map a.op s) :=
    (ConcreteCategory.congr_hom (c.naturality a.op) s).symm
  change IsIndObject C κ ((PresheafAmbient.presheaves.{u, u + 2} C).map a.op (c.app d s)).down
  rw [hv]
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 2})
      ((simplicialRightCone K).map a.op s) with ⟨z, hz⟩ | ⟨z, hz⟩
  · rw [← hz]
    have hbase := ConcreteCategory.congr_hom
      (congr_app (linkEvaluation_inl rP (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)) (op ⦋0⦌)) z
    change c.app (op ⦋0⦌) ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) z) =
      ((linkProjection rP _).app (op ⦋0⦌) z).val at hbase
    rw [hbase]
    obtain ⟨t, ht⟩ := (mem_fullSubcategory_obj_zero _ _).1
      ((linkProjection rP _).app (op ⦋0⦌) z).property
    have htd : (((linkProjection rP _).app (op ⦋0⦌) z).val).down =
        (printedYonedaEmbedding C).app (op ⦋0⦌) t.down := congrArg ULift.down ht.symm
    rw [htd]
    exact isIndObject_printedYonedaVertex_indKanExtension hκ t.down.down
  · rw [← hz]
    have hapex := ConcreteCategory.congr_hom
      (congr_app (linkEvaluation_inr rP (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)) (op ⦋0⦌)) z
    change c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) z) =
      (SSet.const (ULift.up X.val)).app (op ⦋0⦌) z at hapex
    rw [hapex]
    exact (mem_indObjects_obj_zero C κ X.val).1 X.property

private def liftedPresheafRepConeToInd (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialJoin (relativeLink (PresheafAmbient.representables.{u, u + 2} C).ι
        (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)) (Δ[0] : SSet.{u + 2}) ⟶
      LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun s ↦ ULift.up ⟨((linkEvaluation
      (PresheafAmbient.representables.{u, u + 2} C).ι
      (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)).app d s).down,
    liftedPresheafRepCone_mem_ind C κ hκ X d s⟩
  naturality d e' f := by
    ext s
    apply ULift.ext
    apply Subtype.ext
    exact congrArg ULift.down (ConcreteCategory.congr_hom
      ((linkEvaluation (PresheafAmbient.representables.{u, u + 2} C).ι
        (SSet.const (ULift.up X.val) : Δ[0] ⟶ _)).naturality f) s)

private theorem liftedPresheafRepConeToInd_ι (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    liftedPresheafRepConeToInd C κ hκ X ≫ LiftUp.{u}.map (indObjects C κ).ι =
      linkEvaluation (PresheafAmbient.representables.{u, u + 2} C).ι
        (SSet.const (ULift.up X.val) : Δ[0] ⟶ _) := by
  ext d s; rfl

private theorem liftedIndObjects_const_comp {C : SSet.{u}} {κ : Cardinal.{v}}
    (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    (SSet.const (ULift.up X) : (Δ[0] : SSet.{u + 2}) ⟶ LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1})) ≫
      LiftUp.{u}.map (indObjects C κ).ι =
      (SSet.const (ULift.up X.val) : (Δ[0] : SSet.{u + 2}) ⟶ PresheafAmbient.presheaves.{u, u + 2} C) :=
  SSet.const_comp (ULift.up X) (LiftUp.{u}.map (indObjects C κ).ι)

private theorem mono_liftUp_indObjects_ι (C : SSet.{u}) (κ : Cardinal.{v}) :
    Mono (LiftUp.{u}.map (indObjects C κ).ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro a b h
  exact ULift.ext (Subtype.ext (congrArg ULift.down h))

private def commaMonoLiftIso {B E A A' : SSet.{u + 2}}
    (iB : B ⟶ E) [Mono iB] (iA : A ⟶ B) (iA' : A' ⟶ E) (e : A ≅ A')
    (he : iA ≫ iB = e.hom ≫ iA')
    (v : (Δ[0] : SSet.{u + 2}) ⟶ B) (w : (Δ[0] : SSet.{u + 2}) ⟶ E) (hv : v ≫ iB = w)
    (c' : simplicialJoin (relativeLink iA' w) (Δ[0] : SSet.{u + 2}) ⟶ B)
    (hc' : c' ≫ iB = linkEvaluation iA' w) :
    relativeLink iA v ≅ relativeLink iA' w where
  hom := linkPostcomp (g := iB) (g₀ := e.hom) he hv
  inv := FullInclusionKanExtension.linkMapFromCone
    (linkProjection iA' w ≫ e.inv) c'
    ((cancel_mono iB).1 (by
      rw [Category.assoc, hc', Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc]
      exact linkEvaluation_inl iA' w))
    ((cancel_mono iB).1 (by
      rw [Category.assoc, hc', hv]
      exact linkEvaluation_inr iA' w))
  hom_inv_id := by
    apply FullInclusionKanExtension.linkMap_ext
    · simp only [Category.assoc, FullInclusionKanExtension.linkMapFromCone_projection,
        linkPostcomp_projection_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [FullInclusionKanExtension.joinMap_comp, Category.assoc,
        FullInclusionKanExtension.linkMapFromCone_evaluation,
        FullInclusionKanExtension.joinMap_id]
      conv_rhs => rw [Category.id_comp]
      apply (cancel_mono iB).1
      rw [Category.assoc, hc']
      exact linkPostcomp_evaluation he hv
  inv_hom_id := by
    apply FullInclusionKanExtension.linkMap_ext
    · simp only [Category.assoc, linkPostcomp_projection,
        FullInclusionKanExtension.linkMapFromCone_projection_assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [FullInclusionKanExtension.joinMap_comp, Category.assoc,
        linkPostcomp_evaluation, FullInclusionKanExtension.linkMapFromCone_evaluation_assoc,
        hc', FullInclusionKanExtension.joinMap_id]
      conv_rhs => rw [Category.id_comp]

private theorem commaMonoLiftIso_hom_evaluation {B E A A' : SSet.{u + 2}}
    (iB : B ⟶ E) [Mono iB] (iA : A ⟶ B) (iA' : A' ⟶ E) (e : A ≅ A')
    (he : iA ≫ iB = e.hom ≫ iA')
    (v : (Δ[0] : SSet.{u + 2}) ⟶ B) (w : (Δ[0] : SSet.{u + 2}) ⟶ E) (hv : v ≫ iB = w)
    (c' : simplicialJoin (relativeLink iA' w) (Δ[0] : SSet.{u + 2}) ⟶ B)
    (hc' : c' ≫ iB = linkEvaluation iA' w) :
    simplicialJoinBifunctor.map ((commaMonoLiftIso iB iA iA' e he v w hv c' hc').hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        linkEvaluation iA' w =
      linkEvaluation iA v ≫ iB :=
  linkPostcomp_evaluation he hv

set_option backward.isDefEq.respectTransparency false in
/-- The "only if" direction of **HTT Lemma 5.3.5.8(2)**: every pointwise left Kan
extension `f : Ind_κ(C) ⟶ D` of its restriction to `C⁰` is `κ`-continuous. -/
theorem isSmallKappaContinuous_of_isPointwiseLeftKan_indYonedaEssentialImage
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    {f : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ) f) :
    IsSmallKappaContinuous.{u + 1, v, u} f κ := by
  have hfRep : FullInclusionKanExtension.IsPointwiseLeftKan
      (indYonedaRepresentativeVertices C κ hκ) f :=
    (isPointwiseLeftKan_indYonedaEssentialImage_iff_representables C hκ f).1 hf
  let D' : SSet.{u + 2} := oppositePresheafEnlargement D
  let iD : LiftUp.{u}.obj D ⟶ D' := oppositeYonedaEnlargement D
  let : D'.Quasicategory := inferInstance
  let B : SSet.{u + 2} := LiftUp.{u}.obj (indObjects C κ : SSet.{u + 1})
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let P := liftedIndYonedaRepVertices C κ hκ
  let g : B ⟶ D' := LiftUp.{u}.map f ≫ iD
  have hD' : PresheafAmbient.AdmitsSmallColimits.{u} D' := fun {K} _ d ↦
    exists_colimitDiagram_oppositePresheafEnlargement.{u + 1, u} (D := D) d
  let eRep := liftedIndRepToPresheafRepIso C κ hκ
  let f₀' : (PresheafAmbient.representables.{u, u + 2} C : SSet.{u + 2}) ⟶ D' :=
    eRep.inv ≫ (fullSubcategory B P).ι ≫ g
  obtain ⟨F, hF0, hFKan⟩ :=
    PresheafAmbient.exists_isPointwiseLeftKan_representables.{u, u + 2} C hD' f₀'
  have hFPres : PresheafAmbient.PreservesSmallColimits.{u} F :=
    PresheafAmbient.preservesSmallColimits_of_isPointwiseLeftKan C hFKan
  let g' : B ⟶ D' := LiftUp.{u}.map (indObjects C κ).ι ≫ F
  have hAgree : (fullSubcategory B P).ι ≫ g' = (fullSubcategory B P).ι ≫ g := by
    calc
      (fullSubcategory B P).ι ≫ g'
          = ((fullSubcategory B P).ι ≫ LiftUp.{u}.map (indObjects C κ).ι) ≫ F := by
            rw [Category.assoc]
      _ = (eRep.hom ≫ (PresheafAmbient.representables.{u, u + 2} C).ι) ≫ F := by
            rw [liftedIndRepToPresheafRepIso_hom_ι]
      _ = eRep.hom ≫ f₀' := by rw [Category.assoc, hF0]
      _ = (fullSubcategory B P).ι ≫ g := by
            dsimp only [f₀']
            rw [Iso.hom_inv_id_assoc]
  have hgKan : FullInclusionKanExtension.IsPointwiseLeftKan P g := by
    intro X'
    obtain ⟨X, rfl⟩ := ULift.up_surjective X'
    have aux (v : (Δ[0] : SSet.{u + 2}) ⟶ B) (hv : v = SSet.const (ULift.up X)) :
        IsColimitDiagram (linkEvaluation (fullSubcategory B P).ι v ≫ g) := by
      subst v
      let eC := liftedCommaReindexIso (indYonedaRepresentables C κ hκ).ι
        (fullSubcategory B P).ι (liftedIndRepIso C κ hκ) (liftedIndRepIso_inclusion C κ hκ).symm X
      apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso eC.hom) _).2
      change IsColimitDiagram (simplicialJoinBifunctor.map (eC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        linkEvaluation (fullSubcategory B P).ι (SSet.const (ULift.up X)) ≫ g)
      have hEq : simplicialJoinBifunctor.map (eC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
          linkEvaluation (fullSubcategory B P).ι (SSet.const (ULift.up X)) ≫ g =
          IndAmbient.liftCone.{u + 1, u + 2}
            (linkEvaluation (indYonedaRepresentables C κ hκ).ι (SSet.const X) ≫ f) ≫ iD := by
        rw [← Category.assoc, liftedCommaReindexIso_evaluation]
        dsimp only [g]
        rw [← Category.assoc]
        congr 1
      rw [hEq]
      apply (isColimitDiagram_oppositeYonedaEnlargement_lift_iff _).2
      have hX := hfRep X
      change IsColimitDiagram (linkEvaluation (indYonedaRepresentables C κ hκ).ι
        (SSet.yonedaEquiv.symm X) ≫ f) at hX
      rwa [SSet.yonedaEquiv_symm_zero] at hX
    exact aux _ (SSet.yonedaEquiv_symm_zero (X := B) (ULift.up X))
  have hg'Kan : FullInclusionKanExtension.IsPointwiseLeftKan P g' := by
    intro X'
    obtain ⟨X, rfl⟩ := ULift.up_surjective X'
    have aux (v : (Δ[0] : SSet.{u + 2}) ⟶ B) (hv : v = SSet.const (ULift.up X)) :
        IsColimitDiagram (linkEvaluation (fullSubcategory B P).ι v ≫ g') := by
      subst v
      have : Mono (LiftUp.{u}.map (indObjects C κ).ι) := mono_liftUp_indObjects_ι C κ
      let eC := commaMonoLiftIso (LiftUp.{u}.map (indObjects C κ).ι)
        (fullSubcategory B P).ι (PresheafAmbient.representables.{u, u + 2} C).ι
        eRep (liftedIndRepToPresheafRepIso_hom_ι C κ hκ).symm
        (SSet.const (ULift.up X)) (SSet.const (ULift.up X.val))
        (liftedIndObjects_const_comp X)
        (liftedPresheafRepConeToInd C κ hκ X)
        (liftedPresheafRepConeToInd_ι C κ hκ X)
      have hEq : simplicialJoinBifunctor.map (eC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
          linkEvaluation (PresheafAmbient.representables.{u, u + 2} C).ι
            (SSet.const (ULift.up X.val)) ≫ F =
          linkEvaluation (fullSubcategory B P).ι (SSet.const (ULift.up X)) ≫ g' := by
        rw [← Category.assoc, commaMonoLiftIso_hom_evaluation, Category.assoc]
      rw [← hEq]
      apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso eC.hom) _).1
      have hF' := hFKan (ULift.up X.val)
      change IsColimitDiagram (linkEvaluation (PresheafAmbient.representables.{u, u + 2} C).ι
        (SSet.yonedaEquiv.symm (ULift.up X.val)) ≫ F) at hF'
      rwa [SSet.yonedaEquiv_symm_zero] at hF'
    exact aux _ (SSet.yonedaEquiv_symm_zero (X := B) (ULift.up X))
  have hHom : AreHomotopic g g' := by
    let T := (⊤_ SSet.{u + 2})
    let : T.Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    have hp : SSet.categoricalFibrations (terminal.from D') :=
      SSet.categoricalFibrations_of_quasicategoryIsofibrations
        ((isCocartesianFibration_iff_shared (terminal.from D')).2
          (cocartesianFibrations_of_isTerminal (terminal.from D') terminalIsTerminal)).quasicategoryIsofibrations
    have hRel (h : B ⟶ D') (heq : (fullSubcategory B P).ι ≫ h = (fullSubcategory B P).ι ≫ g)
        (hKan : FullInclusionKanExtension.IsPointwiseLeftKan P h) :
        IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ g)
          (terminal.from D') (terminal.from B) h :=
      ⟨heq, terminalIsTerminal.hom_ext _ _,
        fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (hKan x)⟩
    exact (hRel g rfl hgKan).areHomotopic hp (hRel g' hAgree hg'Kan)
  refine ⟨hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  have hci : IsColimitDiagram (c ≫ (indObjects C κ).ι) :=
    (isSmallKappaContinuous_indObjects_ι C κ hκ).preserves_colimit hK c hc
  have hLiftColim : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} (c ≫ (indObjects C κ).ι)) :=
    (IndAmbient.isColimitDiagram_liftCone_iff _).2 hci
  let := IndAmbient.small_lift.{u + 1, u + 2, u} K
  have hFColim : IsColimitDiagram
      (IndAmbient.liftCone.{u + 1, u + 2} (c ≫ (indObjects C κ).ι) ≫ F) :=
    hFPres _ hLiftColim
  have hg'Colim : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫ g') := by
    have hEq : IndAmbient.liftCone.{u + 1, u + 2} c ≫ g' =
        IndAmbient.liftCone.{u + 1, u + 2} (c ≫ (indObjects C κ).ι) ≫ F := by
      unfold IndAmbient.liftCone
      dsimp only [g']
      simp only [Category.assoc, Functor.map_comp]
    rwa [hEq]
  have hgColim : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫ g) :=
    (isColimitDiagram_iff_of_areHomotopic_local (hHom.comp_left _)).2 hg'Colim
  have hcfColim : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} (c ≫ f) ≫ iD) := by
    have hEq : IndAmbient.liftCone.{u + 1, u + 2} (c ≫ f) ≫ iD =
        IndAmbient.liftCone.{u + 1, u + 2} c ≫ g := by
      unfold IndAmbient.liftCone
      dsimp only [g]
      simp only [Category.assoc, Functor.map_comp]
    rwa [hEq]
  exact (isColimitDiagram_oppositeYonedaEnlargement_lift_iff (c ≫ f)).1 hcfColim

/-- **HTT Lemma 5.3.5.8(2).** An arbitrary functor `f : Ind_κ(C) ⟶ D` is a pointwise
left Kan extension of its restriction to the essential image `C⁰ ⊆ Ind_κ(C)` if and
only if `f` is `κ`-continuous. -/
theorem isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (indObjects C κ : SSet.{u + 1}) ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ) f ↔
      IsSmallKappaContinuous.{u + 1, v, u} f κ :=
  ⟨isSmallKappaContinuous_of_isPointwiseLeftKan_indYonedaEssentialImage C hκ,
    isPointwiseLeftKan_indYonedaEssentialImage_of_isSmallKappaContinuous C hκ⟩

/-- **HTT Lemma 5.3.5.8(2)** in the general left-Kan-extension sense of HTT §4.3.3. -/
theorem identityLeftExtension_indYonedaEssentialImage_isLeftKan_iff
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (indObjects C κ : SSet.{u + 1}) ⟶ D) :
    (FullInclusionKanExtension.identityLeftExtension
      (indYonedaEssentialImageVertices C κ hκ) f).IsLeftKan ↔
      IsSmallKappaContinuous.{u + 1, v, u} f κ :=
  (FullInclusionKanExtension.identityLeftExtension_isLeftKan_iff _ f).trans
    (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hκ f)

/-- **HTT Lemma 5.3.5.8(2)** for the literal vertex image of `j : C ⟶ Ind_κ(C)`. -/
theorem isPointwiseLeftKan_indYonedaRepresentables_iff_isSmallKappaContinuous
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (indObjects C κ : SSet.{u + 1}) ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaRepresentativeVertices C κ hκ) f ↔
      IsSmallKappaContinuous.{u + 1, v, u} f κ :=
  (isPointwiseLeftKan_indYonedaEssentialImage_iff_representables C hκ f).symm.trans
    (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hκ f)

/-- **HTT Lemma 5.3.5.8(1)** for the literal vertex image of `j : C ⟶ Ind_κ(C)`. -/
theorem exists_isPointwiseLeftKan_indYonedaRepresentables (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f₀ : (indYonedaRepresentables C κ hκ : SSet.{u + 1}) ⟶ D) :
    ∃ f : (indObjects C κ : SSet.{u + 1}) ⟶ D,
      (indYonedaRepresentables C κ hκ).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaRepresentativeVertices C κ hκ) f := by
  let : D.Quasicategory := hD.quasicategory
  let P := indYonedaRepresentativeVertices C κ hκ
  let p := terminal.from D
  let G := terminal.from (indObjects C κ : SSet.{u + 1})
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared p).2
        (cocartesianFibrations_of_isTerminal p terminalIsTerminal)).quasicategoryIsofibrations
  obtain ⟨f, h⟩ := (exists_pointwiseRelativeLeftKanExtension_iff P f₀ p G hp
    (terminalIsTerminal.hom_ext _ _)).2 (fun X ↦ by
      have aux (v : (Δ[0] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}))
          (hv : v = SSet.const X) :
          ∃ q : simplicialRightCone (relativeLink (indYonedaRepresentables C κ hκ).ι v) ⟶ D,
            simplicialRightConeDiagram.app _ ≫ q =
              linkProjection (indYonedaRepresentables C κ hκ).ι v ≫ f₀ ∧ IsColimitDiagram q := by
        subst v
        let := printedYonedaDensityIndex_degreewiseSmall C X.val
        have hK : IsKappaFiltered (printedYonedaDensityIndex C X.val) κ :=
          (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
            ((mem_indObjects_obj_zero C κ X.val).1 X.property)
        have hi := isCofinal_of_isCategoricalEquivalence
          (.of_categoricalEquivalences _ (categoricalEquivalences_indDensityToRepresentables C κ hκ X))
        exact exists_colimit_of_small_filtered_cofinal hD hK _ hi _
      obtain ⟨q, hq, hqColim⟩ := aux _ (SSet.yonedaEquiv_symm_zero X)
      exact ⟨q, hq, terminalIsTerminal.hom_ext _ _,
        (FullInclusionKanExtension.absolute_iff_relative q).2 hqColim⟩)
  exact ⟨f, h.prefix_eq, fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (h.pointwise x)⟩

end Lemma5358

end

end HigherToposTheory
