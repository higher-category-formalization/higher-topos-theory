module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalTotal
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.FibrationDuality
import all HigherToposTheory.Chapter3.LeftFibrationCotensor

/-! # Product comparison in the relative diagram cores

A right fibration over the site supplies a constant diagram factor. Its product with the
relative core of a Cartesian fibration maps to the relative core of the actual pullback
total. For the pointed presheaf diagonal the supplied total is the literal base change.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {T P Q S : SSet.{v}} {f : T ⟶ P} {g : T ⟶ Q} {p : P ⟶ S} {q : Q ⟶ S}

private abbrev productCoreSource (p : P ⟶ S) (q : Q ⟶ S) (D : SSet.{v}) :=
  pullback p (relativeDiagramCoreBase q D)

private abbrev productCoreRightDiagram (p : P ⟶ S) (q : Q ⟶ S) (D : SSet.{v}) :
    productCoreSource p q D ⟶ (ihom D).obj Q :=
  pullback.snd p (relativeDiagramCoreBase q D) ≫
    (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q D)).ι ≫ relativeDiagramForgetBase q D

private theorem productCoreRightDiagram_post (p : P ⟶ S) (q : Q ⟶ S) (D : SSet.{v}) :
    productCoreRightDiagram p q D ≫ (ihom D).map q =
      (pullback.fst p (relativeDiagramCoreBase q D) ≫ p) ≫ curry (snd D S) := by
  simp only [productCoreRightDiagram, Category.assoc, relativeDiagramForgetBase,
    pullback.condition (f := (ihom D).map q) (g := curry (snd D S))]
  have hw := congrArg (· ≫ curry (snd D S))
    (pullback.condition (f := p) (g := relativeDiagramCoreBase q D))
  simpa only [relativeDiagramCoreBase, leftFibrationCotensorProjection, Category.assoc] using hw.symm

private def productCoreTotalEval (h : IsPullback f g p q) (D : SSet.{v}) :
    D ⊗ productCoreSource p q D ⟶ T :=
  h.lift (snd D _ ≫ pullback.fst p (relativeDiagramCoreBase q D))
    (uncurry (productCoreRightDiagram p q D)) (by
      rw [Category.assoc, ← Category.id_comp (productCoreRightDiagram p q D),
        ← uncurry_natural_right, Category.id_comp, productCoreRightDiagram_post,
        ← curry_natural_left, uncurry_curry, whiskerLeft_snd])

@[reassoc]
private theorem productCoreTotalEval_f (h : IsPullback f g p q) (D : SSet.{v}) :
    productCoreTotalEval h D ≫ f = snd D _ ≫ pullback.fst p (relativeDiagramCoreBase q D) :=
  h.lift_fst _ _ _

@[reassoc]
private theorem productCoreTotalEval_g (h : IsPullback f g p q) (D : SSet.{v}) :
    productCoreTotalEval h D ≫ g = uncurry (productCoreRightDiagram p q D) :=
  h.lift_snd _ _ _

private def productCoreToCotensor (h : IsPullback f g p q) (D : SSet.{v}) :
    productCoreSource p q D ⟶ leftFibrationCotensor (g ≫ q) D :=
  pullback.lift (curry (productCoreTotalEval h D))
    (pullback.fst p (relativeDiagramCoreBase q D) ≫ p) (by
      apply uncurry_injective
      rw [← curry_natural_right, uncurry_curry, productCoreTotalEval_g_assoc,
        ← Category.id_comp (productCoreRightDiagram p q D), ← uncurry_natural_right,
        Category.id_comp, productCoreRightDiagram_post])

@[reassoc]
private theorem productCoreToCotensor_eval_g (h : IsPullback f g p q) (D : SSet.{v})
    (k : D _⦋0⦌) :
    productCoreToCotensor h D ≫ relativeDiagramForgetBase (g ≫ q) D ≫ evalAtVertex k T ≫ g =
      productCoreRightDiagram p q D ≫ evalAtVertex k Q := by
  have hFst : productCoreToCotensor h D ≫ relativeDiagramForgetBase (g ≫ q) D =
      curry (productCoreTotalEval h D) := pullback.lift_fst _ _ _
  rw [← Category.assoc (productCoreToCotensor h D), hFst, ← Category.assoc, comp_evalAtVertex,
    uncurry_curry, Category.assoc, productCoreTotalEval_g, ← comp_evalAtVertex]

private theorem relativeDiagramCoreProductProjection_cartesian (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) : IsCartesianFibration (g ≫ q) := by
  have hg : rightFibrations g := rightFibrations.of_isPullback h hp
  exact (isCartesianFibration_iff_shared _).2
    (cartesianFibrations_comp _ _ (cartesianFibrations_of_rightFibrations _ hg)
      ((isCartesianFibration_iff_shared _).1 hq))

private theorem productCoreToCotensor_cartesian (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) (D : SSet.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ productCoreSource p q D) :
    IsCartesianEdge (leftFibrationCotensorProjection (g ≫ q) D) (e ≫ productCoreToCotensor h D) := by
  have hg : rightFibrations g := rightFibrations.of_isPullback h hp
  apply (isCartesianEdge_relativeDiagrams_iff (relativeDiagramCoreProductProjection_cartesian h hp hq) D _).2
  intro k
  apply HigherToposTheory.isCartesianEdge_comp g q
  · exact (isCartesianEdge_iff_shared _ _).2 (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations _ hg _)
  · simp only [Category.assoc, productCoreToCotensor_eval_g, productCoreRightDiagram]
    apply (isCartesianEdge_relativeDiagrams_iff hq D _).1
      (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι
        (e ≫ pullback.snd p (relativeDiagramCoreBase q D))) k

/-- The product of the original right fibration and the relative core of the index maps,
over the site, to the relative core of the supplied pullback total. -/
def relativeDiagramCoreProductMap (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) (D : SSet.{v}) :
    pullback p (relativeDiagramCoreBase q D) ⟶ relativeDiagramCore (g ≫ q) D :=
  Subcomplex.lift (productCoreToCotensor h D) (by
    rintro n _ ⟨s, rfl⟩ j
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    exact productCoreToCotensor_cartesian h hp hq D (j ≫ SSet.yonedaEquiv.symm s))

@[reassoc]
private theorem relativeDiagramCoreProductMap_ι (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) (D : SSet.{v}) :
    relativeDiagramCoreProductMap h hp hq D ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) D)).ι =
      productCoreToCotensor h D :=
  Subcomplex.lift_ι _ _

/-- The comparison over the site preserves its literal projection to the site. -/
theorem relativeDiagramCoreProductMap_base (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) (D : SSet.{v}) :
    relativeDiagramCoreProductMap h hp hq D ≫ relativeDiagramCoreBase (g ≫ q) D =
      pullback.fst p (relativeDiagramCoreBase q D) ≫ p := by
  change relativeDiagramCoreProductMap h hp hq D ≫
    ((cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) D)).ι ≫ _) = _
  rw [← Category.assoc, relativeDiagramCoreProductMap_ι]
  exact pullback.lift_snd _ _ _

/-- Shape restriction acts on the index component of the product over the site. -/
def relativeDiagramCoreProductRestrict (p : P ⟶ S) (hq : IsCartesianFibration q)
    {D D' : SSet.{v}} (a : D' ⟶ D) :
    pullback p (relativeDiagramCoreBase q D) ⟶ pullback p (relativeDiagramCoreBase q D') :=
  pullback.lift (pullback.fst p (relativeDiagramCoreBase q D))
    (pullback.snd p (relativeDiagramCoreBase q D) ≫ relativeDiagramCoreRestrict hq a) (by
      rw [Category.assoc, relativeDiagramCoreRestrict_base]
      exact pullback.condition)

@[reassoc]
private theorem relativeDiagramCoreProductRestrict_fst (p : P ⟶ S) (hq : IsCartesianFibration q)
    {D D' : SSet.{v}} (a : D' ⟶ D) :
    relativeDiagramCoreProductRestrict p hq a ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem relativeDiagramCoreProductRestrict_snd (p : P ⟶ S) (hq : IsCartesianFibration q)
    {D D' : SSet.{v}} (a : D' ⟶ D) :
    relativeDiagramCoreProductRestrict p hq a ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ relativeDiagramCoreRestrict hq a :=
  pullback.lift_snd _ _ _

private theorem productCoreRightDiagram_pre (p : P ⟶ S) (hq : IsCartesianFibration q)
    {D D' : SSet.{v}} (a : D' ⟶ D) :
    relativeDiagramCoreProductRestrict p hq a ≫ productCoreRightDiagram p q D' =
      productCoreRightDiagram p q D ≫ (pre a).app Q := by
  simp only [productCoreRightDiagram, Category.assoc, relativeDiagramCoreProductRestrict_snd_assoc,
    relativeDiagramCoreRestrict_ι_assoc, relativeDiagramForgetBase, leftFibrationCotensorMap_fst]

private theorem productCoreTotalEval_pre (h : IsPullback f g p q) (hq : IsCartesianFibration q)
    {D D' : SSet.{v}} (a : D' ⟶ D) :
    (a ▷ productCoreSource p q D) ≫ productCoreTotalEval h D =
      (D' ◁ relativeDiagramCoreProductRestrict p hq a) ≫ productCoreTotalEval h D' := by
  apply h.hom_ext
  · simp only [Category.assoc, productCoreTotalEval_f, whiskerRight_snd_assoc, whiskerLeft_snd_assoc,
      relativeDiagramCoreProductRestrict_fst]
  · simp only [Category.assoc, productCoreTotalEval_g]
    rw [← uncurry_natural_left, productCoreRightDiagram_pre, uncurry_pre_app]

set_option backward.isDefEq.respectTransparency false in
/-- The over-site product comparisons commute with literal restriction of the diagram shape. -/
theorem relativeDiagramCoreProductMap_pre (h : IsPullback f g p q)
    (hp : rightFibrations p) (hq : IsCartesianFibration q) (ht : IsCartesianFibration (g ≫ q))
    {D D' : SSet.{v}} (a : D' ⟶ D) :
    relativeDiagramCoreProductRestrict p hq a ≫ relativeDiagramCoreProductMap h hp hq D' =
      relativeDiagramCoreProductMap h hp hq D ≫ relativeDiagramCoreRestrict ht a := by
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) D')).ι).1
  rw [Category.assoc, relativeDiagramCoreProductMap_ι, Category.assoc,
    relativeDiagramCoreRestrict_ι, relativeDiagramCoreProductMap_ι_assoc]
  apply pullback.hom_ext
  · simp only [Category.assoc, leftFibrationCotensorMap_fst, cotensorFst, productCoreToCotensor, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [← curry_natural_left, curry_pre_app, productCoreTotalEval_pre]
  · simp only [Category.assoc, leftFibrationCotensorMap_projection, productCoreToCotensor,
      leftFibrationCotensorProjection, pullback.lift_snd, relativeDiagramCoreProductRestrict_fst_assoc]

private theorem rightFibrations_op_presheafPointedTotal {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) :
    rightFibrations (opFunctor.map (pullback.snd pointedSpacesProjection b)) :=
  (leftFibrations_iff_op_rightFibrations _).1
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)

private theorem isPullback_op_pointedPresheafDiagonalTotalMap {S J : SSet.{u + 1}}
    (q : J ⟶ S) (b : S ⟶ spaces.{u}) :
    IsPullback (opFunctor.map (pointedPresheafDiagonalTotalMap q b))
      (opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b)))
      (opFunctor.map (pullback.snd pointedSpacesProjection b)) (opFunctor.map q) := by
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact (isPullback_pointedPresheafDiagonalTotalMap q b).map opFunctor

/-- The opposite of the original pointed diagonal is Cartesian over the opposite site. -/
theorem isCartesianFibration_pointedPresheafDiagonalRelativeProjection {S J : SSet.{u + 1}}
    (q : J ⟶ S) (b : S ⟶ spaces.{u}) (hq : IsCocartesianFibration q) :
    IsCartesianFibration (opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b)) ≫ opFunctor.map q) :=
  relativeDiagramCoreProductProjection_cartesian (isPullback_op_pointedPresheafDiagonalTotalMap q b)
    (rightFibrations_op_presheafPointedTotal b) hq

/-- The literal product with the original presheaf's pointed total gives an over-site map
to the relative core of the pointed total of precomposition along the original projection. -/
def pointedPresheafDiagonalRelativeCoreMap {S J : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (hq : IsCocartesianFibration q) (D : SSet.{u + 1}) :
    let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
    let Q := opFunctor.map q
    let g := opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b))
    pullback p (relativeDiagramCoreBase Q D) ⟶ relativeDiagramCore (g ≫ Q) D :=
  relativeDiagramCoreProductMap
    (isPullback_op_pointedPresheafDiagonalTotalMap q b)
    (rightFibrations_op_presheafPointedTotal b) hq D

theorem pointedPresheafDiagonalRelativeCoreMap_base {S J : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (hq : IsCocartesianFibration q) (D : SSet.{u + 1}) :
    let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
    let Q := opFunctor.map q
    let g := opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b))
    pointedPresheafDiagonalRelativeCoreMap q b hq D ≫ relativeDiagramCoreBase (g ≫ Q) D =
      pullback.fst p (relativeDiagramCoreBase Q D) ≫ p :=
  relativeDiagramCoreProductMap_base
    (isPullback_op_pointedPresheafDiagonalTotalMap q b)
    (rightFibrations_op_presheafPointedTotal b) hq D

/-- The comparisons into the same total over the site commute with all shape restrictions. -/
theorem pointedPresheafDiagonalRelativeCoreMap_pre {S J D D' : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (hq : IsCocartesianFibration q) (a : D' ⟶ D) :
    let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
    let ht := isCartesianFibration_pointedPresheafDiagonalRelativeProjection q b hq
    relativeDiagramCoreProductRestrict p hq a ≫ pointedPresheafDiagonalRelativeCoreMap q b hq D' =
      pointedPresheafDiagonalRelativeCoreMap q b hq D ≫ relativeDiagramCoreRestrict ht a :=
  relativeDiagramCoreProductMap_pre (isPullback_op_pointedPresheafDiagonalTotalMap q b)
    (rightFibrations_op_presheafPointedTotal b) hq
    (isCartesianFibration_pointedPresheafDiagonalRelativeProjection q b hq) a

end
end HigherToposTheory
